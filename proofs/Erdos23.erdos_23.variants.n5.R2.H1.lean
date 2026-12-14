import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2

-- Step Erdos23.erdos_23.variants.n5.R2.H1: hypothesis H1 of reduction Erdos23.erdos_23.variants.n5.R2
-- Credit: @lastguru-net

/-!
## A cut of cost at most 25 for triangle-free graphs on 25 vertices with at least 100 edges

Assume every cut loses at least 26 edges. Fix an ordered induced copy of a
six-vertex graph. Color its vertices individually, and give every remaining
vertex a color determined by its neighbors in the copy. Averaging over the
19 × 18 ordered pairs of remaining vertices recovers the full cost of this
cut. For exactly 100 edges use the edge count as an equality, and for
101 or more edges use the lower bound. A third
family comes from squaring a sum of arbitrary integer functions of the
neighbor sets, including the diagonal contribution.

Sum over the copies of each six-vertex graph. Each resulting inequality is
linear in the numbers of ordered induced copies of graphs on eight vertices.
The coefficients below give a positive combination with every resulting
coefficient strictly negative. At least one such graph occurs.

Two further families of squares use a four-vertex root with one edge
or two incident edges. Sum a function over ordered pairs outside the root
and expand its square, retaining intersections of size zero, one and two.
The corresponding multiplicities are 342, 38 and 2. Compute the Gram
matrix of the weighted functions by packed integer arithmetic. We verify
that relabeling the root changes each function by at most a global sign
and that the resulting orbits cover the contributions exactly once.

The two cases share the extension tables. An even ordered edge count
of at least 200 belongs to one of these cases. For the final step,
give each vertex of a fiber the color of the base vertex.

The proof checks all changes of labeling, all integer weights and all signs.
Graphs are numbered by adjoining one vertex at a time. An extension either
has two adjacent neighbors of the new vertex, or is explicitly identified
with a representative by a permutation checked on every pair. Roots and
the two added vertices are distinct throughout.
-/

open scoped BigOperators Classical
open Finset
namespace E23Certificate
variable {gate : ℤ → Prop}

abbrev Mat (n : ℕ) := Fin n → Fin n → Bool

noncomputable def sample {V : Type} (G : SimpleGraph V) {n : ℕ} (a : Fin n → V) : Mat n :=
  fun i j => decide (G.Adj (a i) (a j))

def on {n m : ℕ} (A : Mat n) (p : Fin m → Fin n) : Mat m := fun i j => A (p i) (p j)

noncomputable def loss {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) : ℤ :=
  ∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0

noncomputable def edges {V : Type} [Fintype V] (G : SimpleGraph V) : ℤ :=
  ∑ u, ∑ v, if G.Adj u v then 1 else 0

lemma sum_append {V : Type} [Fintype V] {k r : ℕ} (f : (Fin (k+r) → V) → ℤ) :
    ∑ a, f a = ∑ p : Fin k → V, ∑ q : Fin r → V, f (Fin.append p q) := by
  rw [← (Fin.appendEquiv k r).sum_comp f, Fintype.sum_prod_type]
  rfl

lemma sum_two {V : Type} [Fintype V] (f : V → V → ℤ) :
    ∑ q : Fin 2 → V, f (q 0) (q 1) = ∑ u, ∑ v, f u v := by
  rw [← Fintype.sum_prod_type (f := fun z : V × V => f z.1 z.2)]
  exact (finTwoArrowEquiv V).sum_comp (fun z : V × V => f z.1 z.2)

def Good {n : ℕ} (a : Mat n) : Prop :=
  (∀ i, a i i = false) ∧ (∀ i j, a i j = a j i) ∧
  (∀ i j k, a i j = true → a i k = true → a j k = false)

def Reindex {n : ℕ} (a b : Mat n) := ∃ σ : Equiv.Perm (Fin n), on a σ = b

lemma reindex_trans {n : ℕ} {a b c : Mat n} (ab : Reindex a b) (bc : Reindex b c) : Reindex a c := by
  obtain ⟨p,hp⟩ := ab
  obtain ⟨q,hq⟩ := bc
  refine ⟨q.trans p, ?_⟩
  change on (on a p) q = c
  rwa [hp]

lemma good_on {n k : ℕ} {A : Mat n} (h : Good A) (p : Fin k → Fin n) : Good (on A p) :=
  ⟨fun i => h.1 (p i), fun i j => h.2.1 (p i) (p j),
    fun i j k => h.2.2 (p i) (p j) (p k)⟩

lemma good_sample {V : Type} {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {n : ℕ} (a : Fin n → V) : Good (sample G a) := by
  classical
  refine ⟨fun i => by simp [sample], fun i j => by rw [sample, sample, SimpleGraph.adj_comm], ?_⟩
  intro i j k hij hik
  simp only [sample, decide_eq_true_eq] at hij hik
  simp only [sample, decide_eq_false_iff_not]
  intro hjk
  exact hG {a i,a j,a k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hij,hik,hjk⟩)

def fastBit (e i : ℕ) : Bool := decide (e / 2^i % 2 = 1)

lemma fastBit_eq (e i : ℕ) : fastBit e i = e.testBit i :=
  Nat.testBit_eq_decide_div_mod_eq.symm

def traceCode {n : ℕ} (a : Fin n → Bool) : ℕ :=
  (List.finRange n).foldr (fun i z => z * 2 + (if a i then 1 else 0)) 0

def newVertex {n : ℕ} (A : Mat n) (nb : Fin n → Bool) : Mat (n+1) :=
  fun i j => Fin.lastCases (Fin.lastCases false nb j)
    (fun u => Fin.lastCases (nb u) (A u) j) i

@[simp] lemma newVertex_org_org {n : ℕ} (A : Mat n) (nb : Fin n → Bool) (x y : Fin n) :
    newVertex A nb x.castSucc y.castSucc = A x y := by simp [newVertex]

@[simp] lemma newVertex_last_org {n : ℕ} (A : Mat n) (nb : Fin n → Bool) (x : Fin n) :
    newVertex A nb (Fin.last n) x.castSucc = nb x := by simp [newVertex]

@[simp] lemma newVertex_org_last {n : ℕ} (A : Mat n) (nb : Fin n → Bool) (x : Fin n) :
    newVertex A nb x.castSucc (Fin.last n) = nb x := by simp [newVertex]

@[simp] lemma newVertex_last_last {n : ℕ} (A : Mat n) (nb : Fin n → Bool) :
    newVertex A nb (Fin.last n) (Fin.last n) = false := by simp [newVertex]

def freezeLast {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun u => (p u).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun u => (p.symm u).castSucc)
  left_inv := Fin.lastCases (by simp) (fun i => by simp)
  right_inv := Fin.lastCases (by simp) (fun i => by simp)

lemma extend_reindex {n : ℕ} {A : Mat (n+1)} (hA : Good A) {x : Mat n}
    (hi : Reindex (on A Fin.castSucc) x) :
    ∃ b : Fin n → Bool, Reindex A (newVertex x b) ∧ Good (newVertex x b) := by
  obtain ⟨p, hp⟩ := hi
  let b (u : Fin n) : Bool := A (p u).castSucc (Fin.last n)
  have he : on A (freezeLast p) = newVertex x b := by
    funext u v
    refine Fin.lastCases (motive := fun u => on A (freezeLast p) u v = newVertex x b u v) ?_ (fun u => ?_) u
    · refine Fin.lastCases (motive := fun v => on A (freezeLast p) (Fin.last n) v = newVertex x b (Fin.last n) v) ?_ (fun v => ?_) v
      · simpa [on,freezeLast] using hA.1 (Fin.last n)
      · simpa [on,freezeLast,b] using hA.2.1 (Fin.last n) (p v).castSucc
    · refine Fin.lastCases (motive := fun v => on A (freezeLast p) u.castSucc v = newVertex x b u.castSucc v) ?_ (fun v => ?_) v
      · simp [on,freezeLast,b]
      · have hv := congrFun (congrFun hp u) v
        simpa [on,freezeLast] using hv
  exact ⟨b, ⟨freezeLast p, he⟩, he ▸ good_on hA (freezeLast p)⟩

/-- Checked transition tables encode images of the vertices, not unverified
    claims that two graph numbers are isomorphic. -/
def jumpAt (n : ℕ) (js : Array ℕ) (i s : ℕ) : ℕ :=
  let r := js[i]?.getD 0
  if n < 7 then (r / 2 ^ (s * (4*n + 16))) % (2 ^ (4*n + 16))
  else
    -- A byte below 128 gives a forbidden edge. Otherwise it indexes
    -- a permutation and target stored after the row of mask bytes.
    let d := r / 2^(8*s) % 256
    if d < 128 then d else
      let w := if n = 7 then 35 else 41
      (r / 2^((if n = 7 then 512 else 1024) + (d-128)*w)) % 2^w

def targetAt (n : ℕ) (j : ℕ) : ℕ := j / 2 ^ (4*n)

def imageAt {n : ℕ} (j : ℕ) [NeZero n] (i : Fin n) : Fin n :=
  Fin.ofNat n ((j / 2 ^ (4*i.val)) % 16)

def injTest {n : ℕ} (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => (f i != f j) || i == j))

lemma injTest_sound {n : ℕ} {f : Fin n → Fin n}
    (h : injTest f = true) : Function.Injective f := by
  simp only [injTest, List.all_eq_true, List.mem_finRange, forall_const] at h
  intro i j eq
  simpa [eq] using h i j

def independenceTest {n : ℕ} (a : Mat n) (s : Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => !(s i && s j && a i j)))

lemma independence_of_good {n : ℕ} {a : Mat n} {s : Fin n → Bool}
    (h : Good (newVertex a s)) : independenceTest a s = true := by
  simp only [independenceTest,List.all_eq_true,List.mem_finRange,forall_const]
  intro i j
  have hno : s i = true → s j = true → a i j = false := by
    simpa using h.2.2 (Fin.last n) i.castSucc j.castSucc
  grind

lemma traceCode_cons {n : ℕ} (b : Bool) (a : Fin n → Bool) :
    traceCode (Fin.cons b a) = Nat.bit b (traceCode a) := by
  cases b <;> simp [traceCode, List.finRange_succ, List.foldr_map, Nat.bit, Nat.mul_comm]

lemma traceCode_lt {n : ℕ} (a : Fin n → Bool) : traceCode a < 2 ^ n := by
  induction n with
  | zero => simp [traceCode]
  | succ n ih =>
    rw [← Fin.cons_self_tail a, traceCode_cons]
    exact Nat.bit_lt_two_pow_succ_iff.mpr (ih (Fin.tail a))

lemma traceCode_testBit {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    (traceCode a).testBit i = a i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [← Fin.cons_self_tail a, traceCode_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · exact (Nat.testBit_bit_succ j.val (a 0) (traceCode (Fin.tail a))).trans (ih _ _)

def scan (test : ℕ → Bool) (start len : ℕ) : Bool :=
  (List.range len).all (fun j => test (start+j))

lemma scan_cat {t : ℕ → Bool} {s m n : ℕ}
    (h₁ : scan t s m = true) (h₂ : scan t (s+m) n = true) : scan t s (m+n) = true := by
  simp only [scan,List.all_eq_true,List.mem_range] at *
  intro j hj
  by_cases h : j < m
  · exact h₁ j h
  · rw [show s+j = s+m+(j-m) by omega]
    exact h₂ (j-m) (by omega)

def tri (n : ℕ) : ℕ := n.choose 2

def pos (i j : ℕ) : ℕ := tri (max i j) + min i j

def colex (n e : ℕ) : Mat n := fun i j =>
  if i = j then false else fastBit e (pos i.val j.val)

lemma pos_lt {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) : pos i j < tri n := by
  have hw : max i j + 1 ≤ n := by omega
  have ht := Nat.choose_le_choose 2 hw
  rw [Nat.choose_succ_succ, Nat.choose_one_right] at ht
  have hm : min i j < max i j := by omega
  have hh : (max i j).choose 2 + max i j ≤ n.choose 2 := by
    simpa only [Nat.add_comm,Nat.reduceSucc] using ht
  exact lt_of_lt_of_le (Nat.add_lt_add_left hm ((max i j).choose 2)) hh

def appendCode (n e s : ℕ) : ℕ := e + 2^(tri n)*s

lemma read_append {n e : ℕ} (he : e < 2^(tri n)) (s : ℕ) :
    colex (n+1) (appendCode n e s) = newVertex (colex n e) (fun u => fastBit s u) := by
  have hP : appendCode n e s = (s <<< tri n) ||| e := by
    rw [←Nat.shiftLeft_add_eq_or_of_lt he, Nat.shiftLeft_eq]
    unfold appendCode
    ac_rfl
  funext u v
  refine Fin.lastCases (motive := fun u => colex (n+1) (appendCode n e s) u v =
      newVertex (colex n e) (fun u => fastBit s u) u v) ?_ (fun u => ?_) u
  · refine Fin.lastCases (motive := fun v => colex (n+1) (appendCode n e s) (Fin.last n) v =
      newVertex (colex n e) (fun u => fastBit s u) (Fin.last n) v) ?_ (fun v => ?_) v
    · simp [colex]
    · have hne : Fin.last n ≠ v.castSucc := (Fin.castSucc_ne_last _).symm
      simp only [colex, hne, if_false, newVertex_last_org, Fin.val_last, Fin.val_castSucc]
      rw [fastBit_eq,fastBit_eq,hP, Nat.testBit_or,Nat.testBit_shiftLeft]
      have hp : pos n v.val = tri n + v.val := by simp [pos]
      rw [hp, Nat.add_sub_cancel_left]
      have hev : e.testBit (tri n + v.val) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt]
        · rfl
        · exact he.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
      simp [hev]
  · refine Fin.lastCases (motive := fun v => colex (n+1) (appendCode n e s) u.castSucc v =
      newVertex (colex n e) (fun u => fastBit s u) u.castSucc v) ?_ (fun v => ?_) v
    · have hne : u.castSucc ≠ Fin.last n := Fin.castSucc_ne_last _
      simp only [colex, hne, if_false, newVertex_org_last, Fin.val_last, Fin.val_castSucc]
      rw [fastBit_eq,fastBit_eq,hP,Nat.testBit_or,Nat.testBit_shiftLeft]
      have hp : pos u.val n = tri n + u.val := by simp [pos]
      rw [hp,Nat.add_sub_cancel_left]
      have hev : e.testBit (tri n+u.val) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt]
        · rfl
        · exact he.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
      simp [hev]
    · by_cases h : u=v
      · subst v; simp [colex]
      · have hh := pos_lt u.isLt v.isLt (fun h' => h (Fin.ext h'))
        simp only [colex,Fin.castSucc_inj,h,if_false,newVertex_org_org,Fin.val_castSucc]
        rw [fastBit_eq,fastBit_eq,hP,Nat.testBit_or,Nat.testBit_shiftLeft]
        simp [show ¬tri n ≤ pos u.val v.val by omega]

def checkUpper (n a b : ℕ) (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j =>
    if i < j then colex n a (f i) (f j) == colex n b i j else true))

lemma checkUpper_sound {n a b : ℕ} {f : Fin n → Fin n} (h : checkUpper n a b f = true) :
    on (colex n a) f = colex n b := by
  have hsym (x : ℕ) (i j : Fin n) : colex n x i j = colex n x j i := by
    simp [colex,pos,min_comm,max_comm,eq_comm]
  funext i j
  change colex n a (f i) (f j) = colex n b i j
  simp only [checkUpper,List.all_eq_true,List.mem_finRange,forall_const] at h
  by_cases hh : i < j
  · simpa only [hh,if_true,beq_iff_eq] using h i j
  · by_cases hw : i = j
    · subst j; simp [colex]
    · have hq : j < i := lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm hw)
      rw [hsym a,hsym b]
      simpa only [hq,if_true,beq_iff_eq] using h j i

def fastChecked (n : ℕ) (ar arr js : Array ℕ) (i s : ℕ) : Bool :=
  if h : i < ar.size then
   let a := ar[i]'h
   if independenceTest (colex n a) (fun u => fastBit s u) then
     let j := jumpAt (n+1) js i s
     let t := targetAt (n+1) j
     let f := imageAt (n := n+1) j
     (t < arr.size) && injTest f && checkUpper (n+1) (appendCode n a s) arr[t]! f
   else true
  else true

lemma colex_cover_step {n : ℕ} (ar arr js : Array ℕ)
    (hr : ∀ i : Fin ar.size, ar[i] < 2^(tri n))
    (old : ∀ A : Mat n, Good A → ∃ i : Fin ar.size, Reindex A (colex n ar[i]))
    (ch : scan (fun i => scan (fastChecked n ar arr js i) 0 (2^n)) 0 ar.size = true) :
    ∀ A : Mat (n+1), Good A → ∃ i : Fin arr.size, Reindex A (colex (n+1) arr[i]) := by
  intro A hA
  obtain ⟨i,hi⟩ := old (on A Fin.castSucc) (good_on hA Fin.castSucc)
  obtain ⟨s,hs,hg⟩ := extend_reindex hA hi
  simp only [scan,List.all_eq_true,List.mem_range,zero_add] at ch
  have hcheck := ch i.val i.isLt (traceCode s) (traceCode_lt s)
  have he (u : Fin n) : fastBit (traceCode s) u = s u :=
    (fastBit_eq _ _).trans (traceCode_testBit s u)
  have ha : independenceTest (colex n ar[i.val]) s = true := independence_of_good hg
  simp only [fastChecked,dif_pos i.isLt] at hcheck
  rw [show (fun u : Fin n => fastBit (traceCode s) u) = s from funext he, ha] at hcheck
  let j := jumpAt (n+1) js i.val (traceCode s)
  change ((decide (targetAt (n+1) j < arr.size) && injTest (imageAt (n := n+1) j)) &&
    checkUpper (n+1) (appendCode n ar[i.val] (traceCode s)) arr[targetAt (n+1) j]! (imageAt j)) = true at hcheck
  have hpair := Bool.and_eq_true_iff.mp hcheck
  have hinj := Bool.and_eq_true_iff.mp hpair.1
  have ht := of_decide_eq_true hinj.1
  have hp := hinj.2
  have heq := hpair.2
  let p := Equiv.ofBijective (imageAt (n := n+1) j)
    ⟨injTest_sound hp,Finite.surjective_of_injective (injTest_sound hp)⟩
  refine ⟨⟨targetAt (n+1) j,ht⟩, reindex_trans hs ⟨p,?_⟩⟩
  have hq := checkUpper_sound heq
  have hh : ar[i.val] < 2 ^ tri n := hr i
  rw [read_append hh (traceCode s)] at hq
  simp only [he] at hq
  exact hq.trans (congrArg (colex (n+1)) (getElem!_pos arr (targetAt (n+1) j) ht))

def cr0 : Array ℕ := #[
  0
]

def cr1 : Array ℕ := #[
  0
]

def cj1 : Array ℕ := #[
  0x0
]

def cr2 : Array ℕ := #[
  0, 1
]

def cj2 : Array ℕ := #[
  0x110000010
]

def cr3 : Array ℕ := #[
  0, 4, 6
]

def cj3 : Array ℕ := #[
  0x2210000121000012010000210,
  0x212000020210001102
]

def cr4 : Array ℕ := #[
  0, 32, 48, 56, 12, 44, 30
]

def cj4 : Array ℕ := #[
  0x3321000023210000232010001321000023102000131200001302100003210,
  0x532100002231000053120000213200004321000012130,
  0x3231000063210000521300005203100022103
]

def cr5 : Array ℕ := #[
  0, 512, 768, 896, 960, 224, 672, 736, 160, 504, 432, 496, 368, 236
]

def cj5 : Array ℕ := #[
  0x443210000343210000343201000243210000343102000243120000243021000143210000342103000242130000242031000142310000241032000141320000140321000043210,
  0x743210000643210000643201000234210000742310000642310000642301000224310000543210000843210000843201000132410,
  0x734021000334210000b43210000a43210000c43210000632410000c43120000631420000534021000232140,
  0x434210000943210000b34210000b34201000732410000b34102000731420000730421000332104,
  0xc32410000000000000c31420000000000000532140000000000000000000000c20431000523041000c10432000513042000502143000832104,
  0xb31420000000000000732140000000000000000000000b20431000723041000d43210000c31240000c20341000632104,
  0x932410000000000000000000000000000000b32104000000000000000000000000000000b23104000910432000b10324000b01324000a32104
]

def cr6 : Array ℕ := #[
  0, 16384, 24576, 28672, 30720, 31744, 6656, 24064, 7680, 20992, 23040, 4608, 13056, 11008, 15104, 14208,
  15232, 20224, 3840, 12032, 16128, 16256, 16320, 12000, 22176, 2272, 10464, 7904, 18080, 3296, 11488, 7840,
  6816, 7672, 5616, 6648, 3440, 1184
]

def cj6 : Array ℕ := #[
  0x55432100004543210000454320100035432100004543102000354312000035430210002543210000454210300035421300003542031000254231000035410320002541320000254032100015432100004532104000353214000035320410002532410000353104200025314200002530421000153421000035210430002521430000252043100015243100002510432000151432000015043210000543210,
  0x7543210000a543210000a5432010009543210000a5431020009543120000954302100024532100007534210000a534210000a5342010009534210000a534102000953412000095340210002354210000854321000065432100006543201000b5432100006543102000b543120000b5430210001435210,
  0x11543210000a451320000a45032100034532100014543210000e543210000e543201000c5432100013543210000d543210000d54320100094352100013542310000d542310000d54230100094253100012543210000645132000064503210002432510,
  0x7450321000445321000155432100010543210000f543210000e453210000f543120000e4531200013453021000a435210000f542130000e4521300013452031000a4253100013451032000a41532000084503210003432150,
  0x54532100016543210001545321000154532010014453210001545310200144531200014453021000743521000154521030014452130001445203100074253100014451032000741532000074053210004432105,
  0x13435210000000000000000000000000000000001342531000000000000000000000000000000000084325100000000000000000000000000000000000000000001e543210001a543210001a5432010012435210001e542310001a542310001a5423010012425310001d543210001954321000195432010006432105,
  0x18543210000e42531000000000000000000000001c543210000a43251000000000000000000000000000000000000000000018534120000e315420001c534120000a341520001f5432100020543210001a354120000d423510001a453210000d31452000192450310009432150,
  0x14425310000000000000000000000000000000000743251000000000000000000000000000000000000000000017543210001843512000184350210011435210001b543210001f452310001f4523010013423510001e453210001c341502001c340512000a432105,
  0x1c453201000d43521000000000000000000000001c452301000d42531000000000000000000000001915324000064325100000000000000000000000000000000000000000001c351402000d31542000192541300006341520001c251403000d21543000193541200006241530001945321000061325400025543210000b432150,
  0x16435210000000000000000000000000000000000000000000000000000000000000000000000000154321050000000000000000000000000000000000000000000000000000000000000000000000001534210500215432100023543210002354320100174325100023543102001743152000174305210010432105,
  0x174350210010435210000000000000000000000000000000000000000000000000000000000000001e435021000e432150000000000000000000000000000000000000000000000000000000000000001e345021000e34215000172150430010215430001e215043000e214350001e125043000e124350001d435021000c432150,
  0x1543521000000000000000000000000000000000000000000000000000000000000000000000000014432150000000000000000000000000000000000000000000000000000000000000001b435021000f432150002335421000172140530022543210001842315000225431200018413250001e430521000e432105,
  0xf43521000000000000000000000000000000000000000000000000000001f43152000000000000013432150000000000000000000000000000000000000000000000000000000000000001f34052100133420510022453210001e214053001e203154001c4231500024543210001a341520001a430521000d432105,
  0x1b432150000000000000000000000000000000001b423051000000000000000000000000000000001f43210500000000000000000000000000000000000000000000000000001b3140520000000000001f34120500000000000000000000001b204153001f240315001b103254001f130425001f0214350020432105
]

lemma ccover0 : ∀ A : Mat 0, Good A → ∃ i : Fin cr0.size, Reindex A (colex 0 cr0[i]) := by
  intro A _
  exact ⟨⟨0,by decide +kernel⟩, Equiv.refl _, funext fun i => i.elim0⟩

def CVerify1 (i : ℕ) : Bool := scan (fastChecked 0 cr0 cr1 cj1 i) 0 (2^0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked1 : scan CVerify1 0 cr0.size = true := by
  have cblock1_0 : scan CVerify1 0 1 = true := by decide +kernel
  change scan CVerify1 0 1 = true
  exact cblock1_0

lemma ccover1 : ∀ A : Mat 1, Good A → ∃ i : Fin cr1.size, Reindex A (colex 1 cr1[i]) := by
  exact colex_cover_step cr0 cr1 cj1 (by decide +kernel) ccover0 cchecked1

def CVerify2 (i : ℕ) : Bool := scan (fastChecked 1 cr1 cr2 cj2 i) 0 (2^1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked2 : scan CVerify2 0 cr1.size = true := by
  have cblock2_0 : scan CVerify2 0 1 = true := by decide +kernel
  change scan CVerify2 0 1 = true
  exact cblock2_0

lemma ccover2 : ∀ A : Mat 2, Good A → ∃ i : Fin cr2.size, Reindex A (colex 2 cr2[i]) := by
  exact colex_cover_step cr1 cr2 cj2 (by decide +kernel) ccover1 cchecked2

def CVerify3 (i : ℕ) : Bool := scan (fastChecked 2 cr2 cr3 cj3 i) 0 (2^2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked3 : scan CVerify3 0 cr2.size = true := by
  have cblock3_0 : scan CVerify3 0 1 = true := by decide +kernel
  have cblock3_1 : scan CVerify3 1 1 = true := by decide +kernel
  change scan CVerify3 0 2 = true
  exact scan_cat (m := 1) (n := 1) cblock3_0 (cblock3_1)

lemma ccover3 : ∀ A : Mat 3, Good A → ∃ i : Fin cr3.size, Reindex A (colex 3 cr3[i]) := by
  exact colex_cover_step cr2 cr3 cj3 (by decide +kernel) ccover2 cchecked3

def CVerify4 (i : ℕ) : Bool := scan (fastChecked 3 cr3 cr4 cj4 i) 0 (2^3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked4 : scan CVerify4 0 cr3.size = true := by
  have cblock4_0 : scan CVerify4 0 1 = true := by decide +kernel
  have cblock4_1 : scan CVerify4 1 1 = true := by decide +kernel
  have cblock4_2 : scan CVerify4 2 1 = true := by decide +kernel
  change scan CVerify4 0 3 = true
  exact scan_cat (m := 1) (n := 2) cblock4_0 (scan_cat (m := 1) (n := 1) cblock4_1 (cblock4_2))

lemma ccover4 : ∀ A : Mat 4, Good A → ∃ i : Fin cr4.size, Reindex A (colex 4 cr4[i]) := by
  exact colex_cover_step cr3 cr4 cj4 (by decide +kernel) ccover3 cchecked4

def CVerify5 (i : ℕ) : Bool := scan (fastChecked 4 cr4 cr5 cj5 i) 0 (2^4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked5 : scan CVerify5 0 cr4.size = true := by
  have cblock5_0 : scan CVerify5 0 1 = true := by decide +kernel
  have cblock5_1 : scan CVerify5 1 1 = true := by decide +kernel
  have cblock5_2 : scan CVerify5 2 1 = true := by decide +kernel
  have cblock5_3 : scan CVerify5 3 1 = true := by decide +kernel
  have cblock5_4 : scan CVerify5 4 1 = true := by decide +kernel
  have cblock5_5 : scan CVerify5 5 1 = true := by decide +kernel
  have cblock5_6 : scan CVerify5 6 1 = true := by decide +kernel
  change scan CVerify5 0 7 = true
  exact scan_cat (m := 1) (n := 6) cblock5_0 (scan_cat (m := 1) (n := 5) cblock5_1 (scan_cat (m := 1) (n := 4) cblock5_2 (scan_cat (m := 1) (n := 3) cblock5_3 (scan_cat (m := 1) (n := 2) cblock5_4 (scan_cat (m := 1) (n := 1) cblock5_5 (cblock5_6))))))

lemma ccover5 : ∀ A : Mat 5, Good A → ∃ i : Fin cr5.size, Reindex A (colex 5 cr5[i]) := by
  exact colex_cover_step cr4 cr5 cj5 (by decide +kernel) ccover4 cchecked5

def CVerify6 (i : ℕ) : Bool := scan (fastChecked 5 cr5 cr6 cj6 i) 0 (2^5)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked6 : scan CVerify6 0 cr5.size = true := by
  have cblock6_0 : scan CVerify6 0 1 = true := by decide +kernel
  have cblock6_1 : scan CVerify6 1 1 = true := by decide +kernel
  have cblock6_2 : scan CVerify6 2 1 = true := by decide +kernel
  have cblock6_3 : scan CVerify6 3 1 = true := by decide +kernel
  have cblock6_4 : scan CVerify6 4 1 = true := by decide +kernel
  have cblock6_5 : scan CVerify6 5 1 = true := by decide +kernel
  have cblock6_6 : scan CVerify6 6 1 = true := by decide +kernel
  have cblock6_7 : scan CVerify6 7 1 = true := by decide +kernel
  have cblock6_8 : scan CVerify6 8 1 = true := by decide +kernel
  have cblock6_9 : scan CVerify6 9 1 = true := by decide +kernel
  have cblock6_10 : scan CVerify6 10 1 = true := by decide +kernel
  have cblock6_11 : scan CVerify6 11 1 = true := by decide +kernel
  have cblock6_12 : scan CVerify6 12 1 = true := by decide +kernel
  have cblock6_13 : scan CVerify6 13 1 = true := by decide +kernel
  change scan CVerify6 0 14 = true
  exact scan_cat (m := 1) (n := 13) cblock6_0 (scan_cat (m := 1) (n := 12) cblock6_1 (scan_cat (m := 1) (n := 11) cblock6_2 (scan_cat (m := 1) (n := 10) cblock6_3 (scan_cat (m := 1) (n := 9) cblock6_4 (scan_cat (m := 1) (n := 8) cblock6_5 (scan_cat (m := 1) (n := 7) cblock6_6 (scan_cat (m := 1) (n := 6) cblock6_7 (scan_cat (m := 1) (n := 5) cblock6_8 (scan_cat (m := 1) (n := 4) cblock6_9 (scan_cat (m := 1) (n := 3) cblock6_10 (scan_cat (m := 1) (n := 2) cblock6_11 (scan_cat (m := 1) (n := 1) cblock6_12 (cblock6_13)))))))))))))

lemma ccover6 : ∀ A : Mat 6, Good A → ∃ i : Fin cr6.size, Reindex A (colex 6 cr6[i]) := by
  exact colex_cover_step cr5 cr6 cj6 (by decide +kernel) ccover5 cchecked6

end E23Certificate

/- Splitting and symmetrising the sum over ordered tuples of distinct vertices. -/
open scoped Classical BigOperators
open Finset
namespace E23Certificate
variable {gate : ℤ → Prop}

lemma inj_append_pair {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (p : Fin k → V) (u v : V) :
    Function.Injective (Fin.append p ![u,v]) ↔
    Function.Injective p ∧ u ∈ (univ \ univ.image p) ∧ v ∈ (univ \ univ.image p).erase u := by
  have two : Function.Injective ![u,v] ↔ v ≠ u := by
    constructor
    · exact fun h => h.ne (show (1 : Fin 2) ≠ 0 by decide)
    · intro h i j e
      fin_cases i <;> fin_cases j
      · rfl
      · exact (h e.symm).elim
      · exact (h e).elim
      · rfl
  simp only [Fin.append_injective_iff,two, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_erase, mem_sdiff, mem_univ, mem_image, true_and,
    not_exists, ← ne_eq, forall_and]
  tauto

lemma sum_append_distinct {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (f : (Fin (k+2) → V) → ℤ) :
    (∑ a : Fin (k+2) → V with Function.Injective a, f a) =
      ∑ p : Fin k → V with Function.Injective p, ∑ u ∈ (univ \ univ.image p),
        ∑ v ∈ (univ \ univ.image p).erase u, f (Fin.append p ![u,v]) := by
  have split (g : (Fin 2 → V) → ℤ) : ∑ q, g q = ∑ u, ∑ v, g ![u,v] := by
    rw [← sum_two (fun u v => g ![u,v])]
    refine sum_congr rfl fun q _ => congrArg g ?_
    funext i
    fin_cases i <;> rfl
  have full (s : Finset V) (g : V → ℤ) :
      ∑ x ∈ s, g x = ∑ x, if x ∈ s then g x else 0 := by
    rw [← sum_filter]
    simp
  rw [sum_filter, sum_append, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [split, full (univ \ univ.image p)]
  simp only [inj_append_pair, ite_and]
  by_cases hp : Function.Injective p
  · rw [if_pos hp]
    refine sum_congr rfl fun u _ => ?_
    rw [full ((univ \ univ.image p).erase u)]
    by_cases hu : u ∈ (univ \ univ.image p) <;> simp [hp,hu]
  · simp [hp]

end E23Certificate

/- Rooted cuts, density bounds and squares on ordered pairs of distinct outside vertices. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical BigOperators
open Finset

inductive Rule (gate : ℤ → Prop) where
  | cut (c : Fin 6 → Bool) (f : ℕ → Bool)
  | density (bound : ∀ t, gate t → t = 200)
  | lower (n : ℤ) (bound : ∀ t, gate t → n ≤ t)
  | square (z : ℕ → ℤ)

/-- Count ordered pairs in the root, and scale the other two pieces so that
the average over all 19 ⋅ 18 choices outside the root is the full total. -/
def pairScore (r : Fin 6 → Fin 6 → ℤ) (a : Fin 6 → ℤ) (b : ℤ) : ℤ :=
  (∑ i, ∑ j, r i j) + 38 * (∑ i, a i) + 342 * b

def score (R : Mat 6) (a b : Fin 6 → Bool) (e : Bool) : Rule gate → ℤ
  | .cut c f =>
      pairScore (fun i j => if R i j ∧ c i = c j then 1 else 0)
        (fun i => if a i ∧ c i = f (traceCode a) then 1 else 0)
        (if e ∧ f (traceCode a) = f (traceCode b) then 1 else 0) - 52
  | .density _ =>
      200 - pairScore (fun i j => if R i j then 1 else 0)
        (fun i => if a i then 1 else 0) (if e then 1 else 0)
  | .lower n _ =>
      pairScore (fun i j => if R i j then 1 else 0)
        (fun i => if a i then 1 else 0) (if e then 1 else 0) - n
  | .square z => z (traceCode a)^2 + 18 * z (traceCode a) * z (traceCode b)

variable {V : Type} [DecidableEq V]

lemma outside_const (s : Finset V) (hs : s.card = 19) (z : V → ℤ) :
    (∑ u ∈ s, ∑ _v ∈ s.erase u, z u) = 18 * ∑ u ∈ s, z u := by
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  simp [card_erase_of_mem hu, hs]

lemma outside_square (s : Finset V) (hs : s.card = 19) (z : V → ℤ) :
    0 ≤ ∑ u ∈ s, ∑ v ∈ s.erase u, (z u ^ 2 + 18 * z u * z v) := by
  have hw : (∑ u ∈ s, ∑ v ∈ s.erase u, (z u ^ 2 + 18 * z u * z v)) =
      18 * (∑ u ∈ s, z u) * (∑ u ∈ s, z u) := by
    rw [show 18 * (∑ u ∈ s, z u) = ∑ u ∈ s, 18 * z u from mul_sum _ _ _, sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_add_distrib, sum_const, card_erase_of_mem hu, hs, ← mul_sum,
      ← sum_erase_add s z hu]
    norm_num
    ring
  rw [hw, mul_assoc]
  exact mul_nonneg (by decide) (mul_self_nonneg _)

variable [Fintype V]

lemma pairScore_sum (p : Fin 6 → V) (hp : Function.Injective p)
    (hs : (univ \ univ.image p).card = 19) (w : V → V → ℤ)
    (ws : ∀ u v, w u v = w v u) (wd : ∀ u, w u u = 0) :
    (∑ u ∈ (univ \ univ.image p), ∑ v ∈ (univ \ univ.image p).erase u,
      pairScore (fun i j => w (p i) (p j)) (fun i => w (p i) u) (w u v)) =
    342 * ∑ u, ∑ v, w u v := by
  let s := univ \ univ.image p
  have split (g : V → ℤ) : (∑ u, g u) = (∑ i, g (p i)) + ∑ u ∈ s, g u := by
    rw [← sum_image (f := g) hp.injOn]
    rw [add_comm]
    exact (sum_sdiff (subset_univ (univ.image p))).symm
  have diag (u : V) (hu : u ∈ s) : (∑ v ∈ s.erase u, w u v) = ∑ v ∈ s, w u v :=
    by simpa [wd u] using sum_erase_add s (w u) hu
  have total : (∑ u, ∑ v, w u v) =
      (∑ i, ∑ j, w (p i) (p j)) + 2 * (∑ u ∈ s, ∑ i, w (p i) u) +
        ∑ u ∈ s, ∑ v ∈ s.erase u, w u v := by
    rw [split (fun u => ∑ v, w u v)]
    simp_rw [split (w _)]
    rw [sum_add_distrib, sum_add_distrib, sum_comm (s := univ) (t := s)]
    have cr : (∑ u ∈ s, ∑ i, w u (p i)) = ∑ u ∈ s, ∑ i, w (p i) u :=
      sum_congr rfl fun u _ => sum_congr rfl fun i _ => ws _ _
    rw [cr, sum_congr rfl diag]
    ring
  rw [total]
  simp only [pairScore, sum_add_distrib, ← mul_sum]
  rw [outside_const s hs (fun _ => ∑ i, ∑ j, w (p i) (p j)),
    outside_const s hs (fun u => ∑ i, w (p i) u)]
  rw [sum_const, show s.card = 19 from hs]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

lemma score_sum (G : SimpleGraph V) (card : Fintype.card V = 25) (hi : gate (edges G))
    (no : ∀ c, 52 ≤ loss G c) (p : Fin 6 → V) (hp : Function.Injective p) (r : Rule gate) :
    0 ≤ ∑ u ∈ (univ \ univ.image p), ∑ v ∈ (univ \ univ.image p).erase u,
      score (sample G p) (fun i => decide (G.Adj (p i) u))
        (fun i => decide (G.Adj (p i) v)) (decide (G.Adj u v)) r := by
  let s := univ \ univ.image p
  have hs : s.card = 19 := by
    rw [show s = univ \ univ.image p from rfl, card_sdiff_of_subset (subset_univ _),
      card_image_of_injective _ hp, card_univ, card_univ, card, Fintype.card_fin]
  let a (u : V) (i : Fin 6) := decide (G.Adj (p i) u)
  have hc (z : ℤ) : (∑ u ∈ s, ∑ _v ∈ s.erase u, z) = 342 * z := by
    rw [outside_const s hs (fun _ => z), sum_const, hs, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  cases r with
  | square z => exact outside_square s hs (fun u => z (traceCode (a u)))
  | density bd =>
    let w (u v : V) : ℤ := if G.Adj u v then 1 else 0
    have ws (u v : V) : w u v = w v u := by simp only [w, SimpleGraph.adj_comm]
    have wd (u : V) : w u u = 0 := by simp [w]
    simp only [score, sample, decide_eq_true_eq, sum_sub_distrib]
    rw [hc 200, pairScore_sum p hp hs w ws wd, show (∑ u, ∑ v, w u v) = 200 from bd _ hi]
    exact sub_nonneg.mpr le_rfl
  | lower n bd =>
    let w (u v : V) : ℤ := if G.Adj u v then 1 else 0
    have ws (u v : V) : w u v = w v u := by simp only [w, SimpleGraph.adj_comm]
    have wd (u : V) : w u u = 0 := by simp [w]
    simp only [score, sample, decide_eq_true_eq, sum_sub_distrib]
    rw [hc n, pairScore_sum p hp hs w ws wd]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (bd _ hi) (by decide))
  | cut b f =>
    let c (u : V) := if h : ∃ i, p i = u then b h.choose else f (traceCode (a u))
    have cr (i : Fin 6) : c (p i) = b i := by
      have h : ∃ j, p j = p i := ⟨i,rfl⟩
      simp only [c, dif_pos h, hp h.choose_spec]
    have co (u : V) (hu : u ∈ s) : c u = f (traceCode (a u)) := by
      have h : ¬∃ i, p i = u := by simpa [s] using hu
      exact dif_neg h
    let w (u v : V) : ℤ := if G.Adj u v ∧ c u = c v then 1 else 0
    have ws (u v : V) : w u v = w v u := by
      simp only [w, SimpleGraph.adj_comm, eq_comm]
    have wd (u : V) : w u u = 0 := by simp [w]
    have h : (∑ u ∈ s, ∑ v ∈ s.erase u,
        score (gate := gate) (sample G p) (a u) (a v) (decide (G.Adj u v)) (.cut b f)) =
        ∑ u ∈ s, ∑ v ∈ s.erase u,
          (pairScore (fun i j => w (p i) (p j)) (fun i => w (p i) u) (w u v) - 52) := by
      refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
      simp only [score, w, cr, co u hu, co v (mem_of_mem_erase hv),
        a, sample, decide_eq_true_eq]
    rw [h]
    simp only [sum_sub_distrib]
    rw [hc 52, pairScore_sum p hp hs w ws wd]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (no c) (by decide))

end E23Certificate

/- Evaluate the rules directly on the two encoded traces.
The root counts are independent of both traces, and the counts between
the root and the first outside vertex do not depend on the second. -/
namespace E23Certificate
variable {gate : ℤ → Prop}

lemma traceCode_fastBit {n s : ℕ} (hs : s < 2^n) :
    traceCode (fun u : Fin n => fastBit s u) = s := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [show (traceCode (fun u : Fin n => fastBit s u)).testBit i = fastBit s i from
      traceCode_testBit _ ⟨i,hi⟩,fastBit_eq]
  · have hn := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (le_of_not_gt hi)
    rw [Nat.testBit_eq_false_of_lt ((traceCode_lt _).trans_le hn),
      Nat.testBit_eq_false_of_lt (hs.trans_le hn)]

def sumSix (f : Fin 6 → ℕ) : ℕ :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5))))

lemma sumSix_eq (f : Fin 6 → ℕ) : (sumSix f : ℤ) = ∑ i, (f i : ℤ) := by
  rw [← Nat.cast_sum]
  congr 1

def octRootCut (R : Mat 6) (c : Fin 6 → Bool) : ℕ :=
  sumSix fun i => sumSix fun j => (R i j && (c i == c j)).toNat

def octCrossCut (a : ℕ) (c : Fin 6 → Bool) (d : Bool) : ℕ :=
  sumSix fun i => (fastBit a i && (c i == d)).toNat

def octRootEdges (R : Mat 6) : ℕ := sumSix fun i => sumSix fun j => (R i j).toNat

def octDegree (a : ℕ) : ℕ := sumSix fun i => (fastBit a i).toNat

def quickScore (R : Mat 6) (a b : ℕ) (e : Bool) : Rule gate → ℤ
  | .cut c f =>
      ((octRootCut R c + 38 * octCrossCut a c (f a) +
        342 * (e && (f a == f b)).toNat : ℕ) : ℤ) - 52
  | .density _ =>
      200 - ((octRootEdges R + 38 * octDegree a + 342 * e.toNat : ℕ) : ℤ)
  | .lower n _ =>
      ((octRootEdges R + 38 * octDegree a + 342 * e.toNat : ℕ) : ℤ) - n
  | .square z => z a * (z a + 18 * z b)

def tally (R : Mat 6) (a b : ℕ) (e : Bool) : List (ℕ × Rule gate) → ℤ
  | [] => 0
  | (w,r) :: rs => (w : ℤ) * quickScore R a b e r + tally R a b e rs

lemma quickScore_eq {a b : ℕ} (ha : a < 64) (hb : b < 64)
    (R : Mat 6) (e : Bool) (r : Rule gate) :
    quickScore R a b e r = score R (fun i => fastBit a i) (fun i => fastBit b i) e r := by
  have ht (x : Bool) : (x.toNat : ℤ) = if x then 1 else 0 := by cases x <;> rfl
  have hc (x y z : Bool) : ((x && (y == z)).toNat : ℤ) =
      if x ∧ y = z then 1 else 0 := by cases x <;> cases y <;> cases z <;> rfl
  cases r with
  | cut c f =>
    simp only [quickScore, score, pairScore, octRootCut, octCrossCut,
      traceCode_fastBit (n := 6) ha, traceCode_fastBit (n := 6) hb,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sumSix_eq, hc]
  | density _ =>
    simp only [quickScore, score, pairScore, octRootEdges, octDegree,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sumSix_eq, ht]
  | lower _ _ =>
    simp only [quickScore, score, pairScore, octRootEdges, octDegree,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sumSix_eq, ht]
  | square z =>
    simp only [quickScore, score, traceCode_fastBit (n := 6) ha, traceCode_fastBit (n := 6) hb]
    ring

lemma tally_eq {a b : ℕ} (ha : a < 64) (hb : b < 64) (R : Mat 6) (e : Bool)
    (rules : List (ℕ × Rule gate)) : tally R a b e rules =
    (rules.map (fun q => (q.1 : ℤ) * score R (fun i => fastBit a i)
      (fun i => fastBit b i) e q.2)).sum := by
  induction rules with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨w,r⟩ := q
    simp only [tally, List.map_cons, List.sum_cons, quickScore_eq ha hb, ih]

end E23Certificate

/- A signed positional encoding of integer coefficients.
The sum of absolute weights bounds the absolute value of every digit. -/

namespace E23Certificate
variable {gate : ℤ → Prop}

def packAdd (a b : ℤ × ℕ) : ℤ × ℕ :=
  (a.1 + b.1, a.2 + b.2)

def pack (bits : ℕ) : List (ℕ × ℤ) → ℤ × ℕ
  | [] => (0,0)
  | (t,w) :: L =>
      let r := pack bits L
      (w * ((2 ^ (bits*t) : ℕ) : ℤ) + r.1, w.natAbs + r.2)

lemma pack_append (bits : ℕ) (L R : List (ℕ × ℤ)) :
    pack bits (L ++ R) = packAdd (pack bits L) (pack bits R) := by
  induction L with
  | nil => simp [pack, packAdd]
  | cons p L ih =>
    obtain ⟨t,w⟩ := p
    simp [pack, packAdd, ih, add_assoc]

def negDigits (b : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n+1, z => decide (b < 2 * (z % b)) && negDigits b n (z / b + 1)

def packCheck (bits m : ℕ) (z : ℤ × ℕ) : Bool :=
  let b := 2 ^ bits
  decide (2 * z.2 < b) && negDigits (b : ℤ) m z.1

def packZero : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (0,w) :: L => w + packZero L
  | (_+1,_) :: L => packZero L

def packTail : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | (0,_) :: L => packTail L
  | (t+1,w) :: L => (t,w) :: packTail L

lemma pack_split (bits : ℕ) (L : List (ℕ × ℤ)) :
    (pack bits L).1 = packZero L + ((2 ^ bits : ℕ) : ℤ) * (pack bits (packTail L)).1 := by
  induction L with
  | nil => simp [pack, packZero, packTail]
  | cons p L ih =>
    obtain ⟨t,w⟩ := p
    cases t <;> simp only [pack, packZero, packTail, ih, Nat.mul_succ, Nat.mul_zero,
      pow_zero, pow_add, Nat.cast_mul, Nat.cast_one] <;> ring

lemma pack_bounds (bits : ℕ) (L : List (ℕ × ℤ)) :
    (pack bits (packTail L)).2 ≤ (pack bits L).2 ∧
    -((pack bits L).2 : ℤ) ≤ packZero L ∧ packZero L ≤ ((pack bits L).2 : ℤ) := by
  induction L with
  | nil => simp [pack, packZero, packTail]
  | cons p L ih =>
    obtain ⟨t,w⟩ := p
    cases t <;> simp only [pack, packZero, packTail] <;> omega

lemma pack_eval (L : List (ℕ × ℤ)) (F : ℕ → ℤ) :
    (L.map (fun p => p.2 * F p.1)).sum =
      packZero L * F 0 + ((packTail L).map (fun p => p.2 * F (p.1+1))).sum := by
  induction L with
  | nil => simp [packZero, packTail]
  | cons p L ih =>
    obtain ⟨t,w⟩ := p
    cases t <;> simp only [List.map_cons, List.sum_cons, packZero, packTail, ih] <;> ring

lemma negDigits_step {bits n : ℕ} {L : List (ℕ × ℤ)}
    (check : packCheck bits (n+1) (pack bits L) = true) :
    packZero L < 0 ∧ packCheck bits n (pack bits (packTail L)) = true := by
  simp only [packCheck, negDigits, Bool.and_eq_true_iff, decide_eq_true_eq] at check ⊢
  obtain ⟨small, sign, rest⟩ := check
  obtain ⟨tail, lo, hi⟩ := pack_bounds bits L
  rw [pack_split, Int.add_mul_emod_self_left] at sign
  have neg : packZero L < 0 := by
    by_contra! h
    rw [Int.emod_eq_of_lt h (by omega)] at sign
    omega
  rw [pack_split, Int.add_mul_ediv_left _ _ (by omega),
    Int.ediv_eq_neg_one_of_neg_of_le neg (by omega),
    show (-1 : ℤ) + (pack bits (packTail L)).1 + 1 = (pack bits (packTail L)).1 by omega] at rest
  exact ⟨neg, by omega, rest⟩

lemma pack_nonpos {bits m : ℕ} {L : List (ℕ × ℤ)}
    (check : packCheck bits m (pack bits L) = true)
    (F : ℕ → ℤ) (nn : ∀ i, i < m → 0 ≤ F i) (stop : ∀ i, m ≤ i → F i = 0) :
    (L.map (fun p => p.2 * F p.1)).sum ≤ 0 ∧
    ∀ i, 0 < F i → (L.map (fun p => p.2 * F p.1)).sum < 0 := by
  induction m generalizing L F with
  | zero =>
    have zero (i) := stop i (Nat.zero_le _)
    simp [zero]
  | succ n ih =>
    obtain ⟨neg, rest⟩ := negDigits_step check
    obtain ⟨le, lt⟩ := ih rest (fun i => F (i+1))
      (fun i hi => nn _ (by omega)) (fun i hi => stop _ (by omega))
    rw [pack_eval]
    have first := mul_nonpos_of_nonpos_of_nonneg neg.le (nn 0 (by omega))
    refine ⟨add_nonpos first le, ?_⟩
    rintro (_|i) pos
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos neg pos) le
    · exact add_neg_of_nonpos_of_neg first (lt i pos)

lemma pack_negative {bits m : ℕ} {L : List (ℕ × ℤ)}
    (check : packCheck bits m (pack bits L) = true)
    (F : ℕ → ℤ) (nn : ∀ i, i < m → 0 ≤ F i) (stop : ∀ i, m ≤ i → F i = 0)
    (pos : ∃ i, 0 < F i) : (L.map (fun p => p.2 * F p.1)).sum < 0 := by
  obtain ⟨i,hi⟩ := pos
  exact (pack_nonpos check F nn stop).2 i hi

end E23Certificate

/- Labeled induced copies on distinct vertices. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical BigOperators
open Finset

noncomputable def copies {V : Type} [Fintype V] (G : SimpleGraph V) {n : ℕ} (R : Mat n) : ℤ :=
  ((univ.filter (fun a : Fin n → V => Function.Injective a ∧ sample G a = R)).card : ℤ)

lemma copies_reindex {V : Type} [Fintype V] (G : SimpleGraph V) {n : ℕ} {A B : Mat n}
    (h : Reindex A B) : copies G A = copies G B := by
  obtain ⟨σ,rfl⟩ := h
  unfold copies
  apply congrArg Nat.cast
  apply card_bij' (fun a _ => a ∘ σ) (fun a _ => a ∘ σ.symm)
  · intro a ha
    obtain ⟨hi,hs⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _, hi.comp σ.injective, congrArg (fun M => on M σ) hs⟩
  · intro a ha
    obtain ⟨hi,hs⟩ := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _, hi.comp σ.symm.injective, ?_⟩
    change on (sample G a) σ.symm = A
    rw [hs]
    funext i j
    simp [on]
  · exact fun a _ => funext fun i => congrArg a (σ.apply_symm_apply i)
  · exact fun a _ => funext fun i => congrArg a (σ.symm_apply_apply i)

lemma copies_bad {V : Type} [Fintype V] (G : SimpleGraph V) (tri : G.CliqueFree 3)
    {n : ℕ} {A : Mat n} (h : ¬ Good A) : copies G A = 0 := by
  unfold copies
  simp only [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro a _ ha
  exact h (ha.2 ▸ good_sample tri a)

def pattern (R : Mat 6) (a b : ℕ) (e : Bool) : Mat 8 :=
  newVertex (newVertex R (fun i => fastBit a i)) (Fin.lastCases e (fun i => fastBit b i))

end E23Certificate

/- Average a rooted inequality over all distinct labeled copies of each extension. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical BigOperators
open Finset

lemma sum_copies_mul {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {n : ℕ} (T : Mat n) (w : ℤ) :
    w * copies G T = ∑ a : Fin n → V with Function.Injective a,
      if sample G a = T then w else 0 := by
  rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_comm]
  unfold copies
  congr 3
  ext a
  simp

lemma sixBits {a b : ℕ} (ha : a < 64) (hb : b < 64)
    (h : ∀ i : Fin 6, fastBit a i = fastBit b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · simpa only [fastBit_eq] using h ⟨i,hi⟩
  have pow : 64 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (ha.trans_le pow), Nat.testBit_lt_two_pow (hb.trans_le pow)]

lemma pattern_injective {R S : Mat 6} {a b c d : ℕ} {e f : Bool}
    (ha : a < 64) (hb : b < 64) (hc : c < 64) (hd : d < 64)
    (h : pattern R a b e = pattern S c d f) :
    R = S ∧ a = c ∧ b = d ∧ e = f := by
  have get (i j) := congrFun (congrFun h i) j
  refine ⟨?_, sixBits ha hc ?_, sixBits hb hd ?_, ?_⟩
  · funext i j
    simpa only [pattern, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc j.castSucc.castSucc
  · intro i
    simpa only [pattern, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc (Fin.last 6).castSucc
  · intro i
    simpa only [pattern, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc (Fin.last 7)
  · simpa only [pattern, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get (Fin.last 6).castSucc (Fin.last 7)

lemma sample_snoc {V : Type} (G : SimpleGraph V) {n : ℕ} (p : Fin n → V) (u : V) :
    sample G (Fin.snoc p u : Fin (n+1) → V) =
      newVertex (sample G p) (fun i => decide (G.Adj (p i) u)) := by
  funext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [sample, SimpleGraph.adj_comm]

lemma sample_pattern {V : Type} (G : SimpleGraph V) (p : Fin 6 → V) (u v : V) :
    sample G (Fin.append p ![u,v]) =
      pattern (sample G p) (traceCode (fun i => decide (G.Adj (p i) u)))
        (traceCode (fun i => decide (G.Adj (p i) v))) (decide (G.Adj u v)) := by
  have pair : ![u,v] = (Fin.snoc (Fin.cons u Fin.elim0) v : Fin 2 → V) := by
    funext i
    fin_cases i <;> rfl
  rw [pair, Fin.append_snoc, ← Fin.snoc_eq_append, sample_snoc, sample_snoc]
  unfold pattern
  simp only [fastBit_eq, traceCode_testBit]
  congr 1
  funext i
  induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma sum_pattern_score (R S : Mat 6) (c d : ℕ) (f : Bool) (hc : c < 64) (hd : d < 64)
    (r : Rule gate) :
    (∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      if pattern S c d f = pattern R a b e then
        score R (fun i => fastBit a i) (fun i => fastBit b i) e r else 0) =
      if S = R then score S (fun i => fastBit c i) (fun i => fastBit d i) f r else 0 := by
  rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
  · rw [sum_eq_single_of_mem d (mem_range.mpr hd)]
    · rw [sum_eq_single_of_mem f (mem_univ f)]
      · by_cases eq : S = R
        · subst S; simp
        · rw [if_neg eq, if_neg (fun h => eq (pattern_injective hc hd hc hd h).1)]
      · intro e _ ne
        exact if_neg (fun h => ne (pattern_injective hc hd hc hd h).2.2.2.symm)
    · intro b hb ne
      refine sum_eq_zero fun e _ => if_neg ?_
      exact fun h => ne (pattern_injective hc hd hc (mem_range.mp hb) h).2.2.1.symm
  · intro a ha ne
    refine sum_eq_zero fun b hb => sum_eq_zero fun e _ => if_neg ?_
    exact fun h => ne (pattern_injective hc hd (mem_range.mp ha) (mem_range.mp hb) h).2.1.symm

lemma sum_extensions {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (card : Fintype.card V = 25) (hi : gate (edges G)) (no : ∀ c, 52 ≤ loss G c)
    (R : Mat 6) (r : Rule gate) :
    0 ≤ ∑ a ∈ Finset.range 64, ∑ b ∈ Finset.range 64, ∑ e : Bool,
      score R (fun i => fastBit a i) (fun i => fastBit b i) e r * copies G (pattern R a b e) := by
  simp_rw [sum_copies_mul, sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset (Fin 8 → V)).filter Function.Injective),
    sum_comm (s := range 64) (t := (univ : Finset (Fin 8 → V)).filter Function.Injective)]
  rw [sum_append_distinct (k := 6)]
  refine sum_nonneg fun p hp => ?_
  have reduce (u v : V) :
      (∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
        if sample G (Fin.append p ![u,v]) = pattern R a b e then
          score R (fun i => fastBit a i) (fun i => fastBit b i) e r else 0) =
      if sample G p = R then score (sample G p) (fun i => decide (G.Adj (p i) u))
          (fun i => decide (G.Adj (p i) v)) (decide (G.Adj u v)) r else 0 := by
    rw [sample_pattern, sum_pattern_score _ _ _ _ _ (traceCode_lt _) (traceCode_lt _)]
    simp only [fastBit_eq, traceCode_testBit]
  simp_rw [reduce]
  by_cases eq : sample G p = R
  · simp only [if_pos eq]
    exact score_sum G card hi no p (mem_filter.mp hp).2 r
  · simp [eq]

end E23Certificate

/- Nonvanishing of the copy counts and conversion to an undirected cut. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset SimpleGraph

lemma copies_of_sample {V : Type} [Fintype V] (G : SimpleGraph V)
    {n : ℕ} (a : Fin n → V) (ha : Function.Injective a) : 0 < copies G (sample G a) := by
  rw [copies, Nat.cast_pos, card_pos]
  exact ⟨a, mem_filter.mpr ⟨mem_univ _,ha,rfl⟩⟩

/-- The first eight vertices give a positive count for some representative. -/
lemma copies_pos (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (ar : Array ℕ)
    (cover : ∀ A : Mat 8, Good A → ∃ i : Fin ar.size, Reindex A (colex 8 ar[i])) :
    ∃ i : Fin ar.size, 0 < copies G (colex 8 ar[i]) := by
  let a : Fin 8 → Fin 25 := Fin.castLE (by decide)
  have ha : Function.Injective a := fun _ _ h => Fin.ext (congrArg (fun x : Fin 25 => x.val) h)
  obtain ⟨i,hi⟩ := cover _ (good_sample tri a)
  refine ⟨i, ?_⟩
  rw [← copies_reindex G hi]
  exact copies_of_sample G a ha

/-- Each undirected edge contributes twice to the ordered count. -/
lemma ordered_edges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] :
    edges G = 2 * (G.edgeFinset.card : ℤ) := by
  have count : (∑ i, ∑ j, if G.Adj i j then (1:ℕ) else 0) = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    apply sum_congr rfl
    intro i _
    simp [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, sum_boole]
  have h := congrArg (fun n : ℕ => (n : ℤ)) count
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
  refine Eq.trans ?_ h
  unfold edges
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : G.Adj i j <;> simp [e]

lemma loss_double (G : SimpleGraph (Fin 25)) (c : Fin 25 → Bool) :
    ∃ k : ℕ, loss G c = 2 * k := by
  let M : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ c i = c j
    symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.symm⟩⟩
    loopless := ⟨fun i e => G.loopless.irrefl i e.1⟩ }
  refine ⟨M.edgeFinset.card, ?_⟩
  have cost : loss G c = edges M := by
    unfold loss edges
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : M.Adj i j
    · exact (if_pos (show G.Adj i j ∧ c i = c j from e)).trans (if_pos e).symm
    · exact (if_neg (show ¬(G.Adj i j ∧ c i = c j) from e)).trans (if_neg e).symm
  rw [cost, ordered_edges]

def Solves (gate : ℤ → Prop) : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 → gate (edges G) → (∀ c, 52 ≤ loss G c) → False

def atHundred (m : ℤ) := m = 200
def aboveHundred (m : ℤ) := 202 ≤ m

lemma wide_cut (a : Solves atHundred) (b : Solves aboveHundred)
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3) (high : 200 ≤ edges G) :
    ∃ c, loss G c ≤ 50 := by
  by_contra! no
  have h (c : Fin 25 → Bool) : 52 ≤ loss G c := by
    obtain ⟨k,hk⟩ := loss_double G c
    have := no c
    omega
  by_cases eq : edges G = 200
  · exact a G tf eq h
  · apply b G tf _ h
    unfold aboveHundred
    rw [ordered_edges] at high eq ⊢
    omega

end E23Certificate

/- Verified single-vertex extensions through eight positions. -/
open scoped BigOperators Classical
open Finset
namespace E23Certificate
variable {gate : ℤ → Prop}

/-- A valid witness packs the permutation and target class. Invalid traces
    instead store the two endpoints of an edge inside the trace. -/
def valid (j : ℕ) : Bool := decide (256 ≤ j)

def octPos (u v : ℕ) : ℕ := v * (v-1) / 2 + u

def octIndex (u v : ℕ) : ℕ :=
  if u < v then octPos u v else octPos v u

def octImage (n j u : ℕ) : ℕ := (j / 2^(4*u) % 16) % (n+1)

def octPairs (n a b j : ℕ) : Bool :=
  scan (fun v =>
    let y := octImage n j v
    scan (fun u =>
      let x := octImage n j u
      (x != y) && (fastBit a (octIndex x y) == fastBit b (octPos u v))) 0 v)
  0 (n+1)

def octIndependent (n a s : ℕ) : Bool :=
  scan (fun v => !fastBit s v ||
    scan (fun u => !(fastBit s u && fastBit a (octPos u v))) 0 v) 0 n

def octBad (n a s j : ℕ) : Bool :=
  let u := j%16
  let v := j/16
  (u < v) && (v < n) && fastBit s u && fastBit s v && fastBit a (octPos u v)

def octChecked (n : ℕ) (ar arr js : Array ℕ) (i s : ℕ) : Bool :=
  let a := ar[i]!
  let j := jumpAt (n+1) js i s
  if valid j then
    let t := targetAt (n+1) j
    octIndependent n a s && (t < arr.size) && octPairs n (appendCode n a s) arr[t]! j
  else octBad n a s j

lemma oct_pos {u v : ℕ} (h : u < v) : pos u v = octPos u v := by
  simp [pos, min_eq_left h.le, max_eq_right h.le, tri, Nat.choose_two_right, octPos]

lemma oct_index (u v : ℕ) : octIndex u v = pos u v := by
  unfold octIndex
  split
  · exact (oct_pos ‹_›).symm
  · have h : v ≤ u := by omega
    simp [pos,min_eq_right h,max_eq_left h,tri,Nat.choose_two_right,octPos]

lemma oct_in {n a s : ℕ} (h : octIndependent n a s = true) :
    independenceTest (colex n a) (fun u => fastBit s u) = true := by
  simp only [octIndependent,scan,List.all_eq_true,List.mem_range,zero_add,Bool.or_eq_true,
    Bool.not_eq_true',Bool.and_eq_false_iff] at h
  have aux (u v : Fin n) (hu : fastBit s u = true) (hv : fastBit s v = true)
      (hlt : u < v) : colex n a u v = false := by
    have hh := h v v.isLt
    simp only [hv, Bool.true_eq_false, false_or] at hh
    have he := hh u hlt
    simp [hu] at he
    simpa [colex,ne_of_lt hlt,oct_pos (show u.val < v.val from hlt)] using he
  simp only [independenceTest,List.all_eq_true,List.mem_finRange,forall_const]
  intro u v
  by_cases hu : fastBit s u = true
  · by_cases hv : fastBit s v = true
    · rcases lt_trichotomy u v with hlt | hlt | hlt
      · simp [aux u v hu hv hlt]
      · subst v; simp [colex]
      · have sym : colex n a u v = colex n a v u := by
          simp [colex,pos,min_comm,max_comm,eq_comm]
        simp [sym,aux v u hv hu hlt]
    · simp [hv]
  · simp [hu]

lemma oct_out {n a s j : ℕ} (h : octBad n a s j = true) :
    independenceTest (colex n a) (fun u => fastBit s u) ≠ true := by
  simp only [octBad,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨lt,lt'⟩,hu⟩,hv⟩,he⟩ := h
  intro hi
  simp only [independenceTest,List.all_eq_true,List.mem_finRange,forall_const] at hi
  let u : Fin n := ⟨j%16, lt_trans lt lt'⟩
  let v : Fin n := ⟨j/16, lt'⟩
  have ne : u ≠ v := ne_of_lt (show u < v from lt)
  have hc : colex n a u v = true := by
    simp only [colex, ne, if_false, u, v, oct_pos lt, he]
  have hu' : fastBit s u = true := hu
  have hv' : fastBit s v = true := hv
  simpa [hu',hv',hc] using hi u v

lemma oct_pairs {n a b j : ℕ} (h : octPairs n a b j = true) :
    injTest (imageAt (n := n+1) j) = true ∧ checkUpper (n+1) a b (imageAt j) = true := by
  simp only [octPairs,scan,List.all_eq_true,List.mem_range,zero_add,
    Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  let f := imageAt (n := n+1) j
  have aux (u v : Fin (n+1)) (h' : u < v) :
      f u ≠ f v ∧ colex (n+1) a (f u) (f v) = colex (n+1) b u v := by
    obtain ⟨hne,he⟩ := h v v.isLt u h'
    have hne' : f u ≠ f v := fun eq => hne (congrArg Fin.val eq)
    rw [oct_index] at he
    refine ⟨hne', ?_⟩
    simp only [colex,hne',ne_of_lt h',if_false,oct_pos (show u.val < v.val from h')]
    exact he
  constructor
  · simp only [injTest,List.all_eq_true,List.mem_finRange,forall_const,
      Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
    intro u v
    rcases lt_trichotomy u v with h' | h' | h'
    · exact .inl (aux u v h').1
    · exact .inr h'
    · exact .inl (aux v u h').1.symm
  · simp only [checkUpper,List.all_eq_true,List.mem_finRange,forall_const]
    intro u v
    split
    · exact beq_iff_eq.mpr (aux u v ‹_›).2
    · rfl

lemma jump_ok {n : ℕ} {ar arr js : Array ℕ}
    (ch : scan (fun i => scan (octChecked n ar arr js i) 0 (2^n)) 0 ar.size = true)
    (i : Fin ar.size) {s : ℕ} (hs : s < 2^n) :
    let j := jumpAt (n+1) js i.val s
    (valid j = true ↔ independenceTest (colex n ar[i]) (fun u => fastBit s u) = true) ∧
    (valid j = true → (targetAt (n+1) j < arr.size ∧
      injTest (imageAt (n := n+1) j) = true ∧
      checkUpper (n+1) (appendCode n ar[i] s) arr[targetAt (n+1) j]! (imageAt j) = true)) := by
  simp only [scan,List.all_eq_true,List.mem_range,zero_add] at ch
  have hc := ch i i.isLt s hs
  simp only [octChecked,getElem!_pos ar i.val i.isLt] at hc
  dsimp only
  split at hc
  next hv =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    exact ⟨iff_of_true hv (oct_in hc.1.1), fun _ => ⟨hc.1.2,oct_pairs hc.2⟩⟩
  next hv => exact ⟨iff_of_false hv (oct_out hc),fun h => False.elim (hv h)⟩

lemma oct_cover_step {n : ℕ} (ar arr js : Array ℕ)
    (hr : ∀ i : Fin ar.size, ar[i] < 2^(tri n))
    (old : ∀ A : Mat n, Good A → ∃ i : Fin ar.size, Reindex A (colex n ar[i]))
    (ch : scan (fun i => scan (octChecked n ar arr js i) 0 (2^n)) 0 ar.size = true) :
    ∀ A : Mat (n+1), Good A → ∃ i : Fin arr.size, Reindex A (colex (n+1) arr[i]) := by
  apply colex_cover_step ar arr js hr old
  simp only [scan,List.all_eq_true,List.mem_range,zero_add]
  intro i hi s hs
  have ok := jump_ok ch ⟨i,hi⟩ hs
  simp only [fastChecked,dif_pos hi]
  split
  next ht =>
    have hh := ok.2 (ok.1.mpr ht)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hh.1, hh.2.1⟩, hh.2.2⟩
  next => rfl

def cr7 : Array ℕ := #[
  0, 1048576, 1572864, 1835008, 1966080, 2031616, 2064384, 1556480, 1327104, 278528, 507904, 409600, 475136, 1458176, 1523712,
  1040384, 946176, 1011712, 651264, 1269760, 1007616, 1302528, 942080, 679936, 778240, 1044480, 811008, 253952, 913408, 880640,
  745472, 221184, 482816, 777728, 515584, 417280, 679424, 1013760, 727552, 1088000, 203264, 39424, 694784, 170496, 662016,
  1047552, 1612288, 236032, 155136, 744960, 1046528, 137728, 253440, 980992, 563712, 760320, 506624, 472960, 441088, 743936,
  1223424, 436992, 112512, 469760, 479744, 70144, 1135104, 305920, 414208, 240384, 374656, 1397248, 728576, 473856, 1159936,
  111360, 113408, 174848, 481792, 637696, 1684224, 207616, 375552, 237056, 505728, 711168, 663040, 502528, 449024, 507840,
  208608, 247456, 241376, 506752, 310144, 174304, 1083616, 473984, 507648, 218784, 120480, 507776, 382624, 511744, 503552,
  495360, 1345760
]

def cj7 : Array ℕ := #[
  0xcca8642015950c8402b2a19008465432100aca8620411950c480232a18108365432100aca842061195084c0232a101883654231008ca820640d9504c801b2a01908265432100aca642081194c85002329902083653241008ca620840d94c50801b29821082653421008ca420860d94850c01b29021882652431006ca20864099450c80132821908165432100ac86420a1190c85402321902883643251008c8620a40d90c54801b21829082643521008c8420a60d90854c01b21029882642531006c820a64099054c801320299081645321008c6420a80d8c855001b1902a082632541006c620a84098c5508013182a1081635421006c420a860988550c013102a1881625431004c20a864058550c800b02a190806543210bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xeca8642039950c840732a19008d65432101cca8620435950c4806b2a18108865432101cca842063595084c06b2a10188865423101aca82064219504c80432a01908256432100ec8a642039914c840732299008d64532101cc8a620435914c4806b2298108864532101cc8a42063591484c06b2290188864523101ac8a2064219144c804322819082465321014ca8642031950c840632a19008b654321018ca862042d950c4805b2a181089654321018ca842062d95084c05b2a101889654231016ca82064259504c804b2a019081546321054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2aca864204d950c8409b2a19008d562431026ca86204355850c806ab021908356432101eca8642051950c840a32a190096654321028ca8620459950c480b32a18109a654321030ca8642079950c840f32a19009765432103cca862045d950c480bb2a181088546321030ca684207994d0840f329a1009765342103cca682045d94d0480bb29a01088536421036ca864207d950c840fb2a19008b56243103eca862042d5850c805ab02190825436210535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2aac20864395850c8072b0219084564321032ca8642045950c8408b2a190090654321038ca8642075950c840eb2a190096564321038ca84620759508c40eb2a118096564231024ca86420795904c80f2b201908d546321038ca648207594c9040eb29920096563241024ca684207958c5080f2b182108d536421024ca486207958850c0f2b102188d526431036ac20864315850c8062b0219083543261052525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x3ab0219085564321064ca8642095950c841ab2a19081156432106aca8624045590c480e2b218109456432106aca842604559084c0e2b2101894564231038ac82064515904c80c2b201908e54632106aca642804558c8500e2b1902094563241038ac620845158c5080c2b182108e536421038ac420865158850c0c2b102188e526431030ac20864394590c8052b02190845432160515152525151535351515252515154545151525251515353515152525151a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x656432105aca86420c9590c84192b2190099564321064ac8620465590c480cab218108f564321064ac842066559084c0cab210188f564231032ac820643d5904c807ab2019087546321064ac642086558c8500cab190208f563241032ac620843d58c50807ab1821087536421032ac420863d58850c07ab102188752643101eac208641d4590c803a83219085543210650515052505150535051505250515054505150525051505350515052505150a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x1732a19081e54632105cca68420794d908413b2a19080c54362106eca8642099950c841532a19082c654321054ca86240b1950c481b32a19081f54632106eca684209994d08415329a1082c653421054ca68240b194d0481b329a1081f53642105eca86420a1950c8415b2a190833654321056ca86240cd950c4814b2a19080b543216043434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x7a9b210807543621042ca86420c5950c8418b2a1900a4654321062ca8620491950c481232a181095546321044ca8642081950c841032a1900a3654321040ca862048d950c4811b2a181098534621068ca86420dd590c841bab21900b065432106eac86204c1950c481832a18108e54321064343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x61518c840c29b21080a543621068ac8642121950c842432a1900d6654321090ca8620559950c482b32a18109b546321068ac684212194d08424329a100d6653421090ca682055994d0482b329a0109b5364210a6ca86420bd590c8417ab21900a725431065eac862049c550c819382a190b0c54321064343434343434343505150525051509a50515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x488ca46211d950c8423b2a19009653642105cac8620509950c842132a19008d543621048ac864211d9148c423b2291809642653105c8ca4207099148c42132291808d452631046ac6842101950c842032a1900c46543210ac8ca4620b11948c4162329180975346210acac86420b1590c84162b219009742563106cac86204ccd58508199ab021088543261043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x486ac0842514d9084181ab02108e543621062ac86420ed950c842ab2a1908475462310aaca862411d5184c81722b010993546321040ac6842139950c842c32a1908405634210b0ca862410158d0482b1ab02109e534621090ac8642099590c84152b21900c2452613054ac862050914588c13a2b01098d5432160434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x606ca482109590c48212b21810975463210608ca46210958d048212b1a0109753642104eac86204cc990d44199321a808b543621060ac864210918944c2123128189742653104e8ca4206ccd94904199b292008b452631060ac6842108d89450211b128209732654104e6ca4208cd1948c419a3291808b35264104e4c8620acd590c8419ab219008b243651052ac8620505950c8420b2a1900895432610434343434343434352525252a3a2a1a0525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xa0ca86420ed5184c81daa3019090546321094ca86420995184c8132a3019096543261094c8a6420991584c81322b0190964532610a0c64a820ecc985501d99302a090326541094c64a82098c985501319302a096325461094c46a820988d85501311b02a096235461096ca86420a15184c8142a301909a54326104242424243434343424242429b9a999852525252535353535252525297969594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x2aaa301909d546321078ca86421015098c4152a301909e543261078c8a6241011458c81522b01891e4531620aeca86420fd950c841eb2a19082632516407ac8a624098c5099421b2a19084253426108aca8642145950c8426b2a19082c45263109ac8a6240b15058c815aa301909754321604242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x628ac064245518c841baa301909454326109eca86421395184c82422b01909d543261070ca8642125950c841d32a19083b3251640a4ca86420fd590c841eab21900c75342610a4ca84620fd5908c41eab21180c7524361098ca86420995058c817aa301909654321604242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x355463210408ac26407150c858102a301909c4532061a8ca86420e5950c841cb229900ba54632108cca8642149518c482922b1810d554362108cca846214951884c2922b1018d554263107cca86421211458c8242a031909d54321064141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x10aa30190a55463210688ac06424550c8581a2a30190914532160baca8642185950c841cab2190849546321072ac8624125518c482f32a19083b543621072ac842612551884c2f32a11883b5426310bcca82640ed5058c829aa301909054321604141424241414343414142424141959451515252515153535151525251519392414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0xa0ac8642090d509841212a1b08155432610a08ca20649051418c920228b19154510632ceca864213d590c8427ab21900ca54632109e8ca2064f1518c481e2a31810ae45361029e8ca2046f151884c1e2a31018ae4526103948ac2064b95058c8172a031909354321064242424243434343424242425051505450515097505150965051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x12546321094ac8642158d509842b12a1b081b5432610948ca20655851418cab0228b191b4510632d2ca8642131590c84262b21900cb5643210988ca206535518c4826aa31810b64536102988ca20473551884c26aa31018b64526103968ca2064d95058c81b2a031909f54321064242424243434343424242425051509850515097505150965051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x71518c8411a2b11881854326109e8ac2065615184c82c2a30190925436210d0ca8642149590c84292b21900ca5326410bc8ca6204f5518c481eaa31810ae35421067c8ca2065155908c422ab21180d64526310988ac2064a95058c8152a031909e54321064242424243434343424242425051509650515053505150535051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0xcaa319080f5432610ceac86420811458c81022831909c5432610c4ca86420e1590c841c2b21900d05326410d0ac864215d590c842bab21900a44536210d0ac846215d5908c42bab21180a44526310d2ac86420dd5058c81baa031909454321064242424243434343424242425051509550515052505150535051505250515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x64a8c64206550c858112a30190b55432160caca8642175590c842a2b21908385463210a8ac86240e1518c48342a31810b14536210a8ac84260e151884c342a31018b14526310d0a8c2064c51458c81a22831909154321064141424241414343414142424141509350515052505150535051505250515092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0xb5518c84192a19083324532106b2ca8642195518c8432aa31900e25463210caa8c620589518c48312a31810a15436210caa8c42078951884c312a31018a15426310c4a8c2064855058c810aa03190a554321064041404240414043404140424041409250515052505150535051505250515091404140424041404340414042404140908f8e8d8c8b8a89888786858483828180,
  0x312a13188215432610d0a846c20c514c841b42291b08315432106ba620ca84e0c415189c180aa31503541062b8ca8642169950c842d32a1900de254310672260a8c4e8c415189d180aa313b54321063232323240414043404140914041409032323232505150535051508f5051508e32323232404140434041408d4041408c323232328b8a89888786858483828180,
  0x70a62c840c4d505882ba98a31024354126070840ca62c491418c6ba102b18a42450361ccca86421494c518831b229180d55341260ccc8a46038d950c84292102b18d54250361c8ca86420f544d0981ea0129b0c754321063232323241414343414150524141505432323232509350925052505250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x7a86ac240f509584c17a2993086a65432109a86ac241a99508c426a12b098606543210568a642c0a90c558815210ab182714326057a260c84aa84d01896698823293643156207a240c86aa849018d669082329b642156305e2064c8a9d04c994158819232b35432106323232324041409740414096404140953232323251519493515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x52452631090a864c2191194c842622931886a564320154a86420d610d458822a291b08565432160a4620c8a5204d0194a29882329561340562c86c280a5a858d0096fb2a19084d425316098620c8a4a84d0149a6980a2b12c5432106323232324041405340414094404140933232323251515353515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x225432610cea86c42081148c41b3a293188205432106b8ac86421994d0580b329a03094f3541026b88ca462199094580f32128309cf2451036b4620a48d8cc54109b19828a134e543210632323232404140434041405240414090323232325051508f505150525051508e32323232404140434041408d4041408c323232328b8a89888786858483828180,
  0x1d298b210555341620c66ac2840f1508d841ea98a3102e4532601ae840ca62dd09418c5ba019328b02450361c6a6c2804f4d451809e2183290ae4350621b6ca86421a90d940862a103298aa4250361d48ac64030d4c51881520192b0c254321063232323241414343414150544141505432323232509550945093509250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x5e3546102bc4a8c2074d50c984261aa08314c25410635ea86420d30d14418a61228831af4532106bc620ca8530c41518a6180aa314b3541062bc420ca8730841518e6100aa31cb2541063a62064ca8bc40c9519780992a3285432106323232324041409440414093404140923232323250515091505150905051508f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x1a15098c41a22993086954263106ea86420d3cd144189f12a0831c8543210672260ca8548c41518a9180aa314a3541062b4620c4a990945018f212820b1cc2541036bc620ac84f44c15099e818aa13265432106323232324041405340414092404140913232323250515053505150905051508f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x81148d84101a8a310234523160cca8c46033d5098c42dab21908585432160cca6c28053d4c59082dab1a090585341260b48ca46218d14984c322293018bc5243160c86a2c084f144d098352920318c054321063232323241414343414150524141509232323232505150915051505250515090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x319b28a104e5432610c68ca4621394d0588352923018c05432160c6ac864213909458c3521ab010c04523160c6ac6824138c54990351a2b009403514260c68c4a26138850d943512a3009c02415360d42a6c049004c9518302923018c454321603232323241414343414152524141959432323232515193925151525251519190323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x16550d88432aa19083655342106baa86420d950d4841aea2990835d3542106b2420ca879484150db2900aa1b5d2105436ca204a86d7448150dae810aa1b615432106303130323031308e404140424041408d303130323031308c505150525051508b303130323031308a404140424041408930313032303130888786858483828180,
  0x544536210d08a642c11914c9843328a1183525432106d086a40c35d14c841b3182128b523452016a8420c8a7a0841158f4100a1b2d721045368c4208ca74848114da9010a1ab3f45321063131323231314090404140424041408f313132323131508e50525052508d508c313132323131408b404140424041408a31313232313189888786858483828180,
  0xca86ac421510d48582a1a290b05c5430621728a6420d890d48581c21a9083383452106ca420c86b888410d96a10821b2b82104356a824086cae04810d59c900a1ab494352106303130323031308f404140424041408e303130323031308d5151525251518c8b303130323031308a404140424041408930313032303130888786858483828180,
  0x232a1b1083e35460217c8a6c2416d508c5822aa190833e5436210b68a264c11514c481ad9a82130c535402168c420ca86f80858d51f0903229c521054367c420ca871448114da28109aa351543210631313232313140914042404240514090313132323131508f5051508e5051508d313132323131408c40424042408b408a31313232313189888786858483828180,
  0x10d50d88421aa131882b543261086a62c840ad4d058821a90b2182b524163056a264c80a514c98061a183290ab435062186840ca62ad09418c55a019328a9543261086620ca84acc54190959820b2929534162086420ca86ac854190d59020b29a95241630562064ca8a544c99014a019328c15432106323232324141509a414150994141509832323232509750965095509450935092323232324141919041418f8e41418d8c323232328b8a89888786858483828180
]

def CVerify7 (i : ℕ) : Bool := scan (octChecked 6 cr6 cr7 cj7 i) 0 (2^6)

def cr8 : Array ℕ := #[
  0, 2097152, 6291456, 14680064, 2167296, 4233728, 6330880, 2300416, 6461952, 14850560, 14916096, 14917120, 6402816, 6403968, 6466304,
  14792576, 14793472, 14921440, 6728448, 2570112, 6732544, 4667264, 6764416, 6798080, 6798208, 6799296, 14985984, 15054720, 15117056, 15149824,
  10992384, 15121152, 15153024, 15186688, 15187904, 31457280, 23108096, 19012096, 19044864, 19077632, 31627776, 31660544, 31693312, 17151872, 23505664,
  31763200, 31831936, 27735936, 27769600, 31930240, 31963008, 31963904, 31965120, 2252288, 14933504, 2375680, 6569984, 6701056, 6799360, 14958592,
  10895360, 15089664, 15155200, 15187968, 2514432, 2579968, 2612736, 6708736, 4677120, 6774272, 6807040, 15062688, 10903040, 15097344, 13065728,
  15162880, 15195648, 23316128, 19093152, 23322624, 23347200, 31735808, 25575424, 27672576, 29835264, 31965184, 19291648, 19357184, 19389952, 21454336,
  23551488, 25645568, 27742720, 29842944, 31940096, 2824704, 6986240, 7019008, 9083392, 15374848, 15407616, 15317760, 19438080, 19569152, 19601920,
  19602944, 21633536, 21666304, 23763456, 21699072, 23796224, 23797248, 25827840, 25860608, 27957760, 30087680, 2776576, 2874880, 6970880, 7069184,
  11165184, 15359488, 15425024, 15457792, 6942720, 6971392, 7036928, 11137024, 15331328, 11165696, 15360000, 7102464, 7233536, 7299072, 7331840,
  7237632, 7303168, 15491072, 13463552, 11427840, 13590528, 15687680, 15720448, 11431936, 11497472, 15626240, 13594624, 15691776, 19618304, 19652096,
  23812608, 30104064, 32235008, 23846912, 32108544, 25845760, 27942912, 32137216, 32235520, 19755008, 19816448, 19881984, 19914752, 21979136, 24076288,
  24109056, 28176384, 30240768, 32370688, 26107904, 28205056, 32399360, 32464896, 32497664, 26112000, 28209152, 26177536, 28274688, 28307456, 32403456,
  32438272, 30371840, 32468992, 32501760, 32471040, 32503808, 32504832, 38185728, 38218496, 36092672, 40286976, 40319744, 40352512, 65011712, 44195328,
  40255488, 40321024, 40353792, 44449792, 48644096, 46612480, 48709632, 48742400, 36134400, 38228480, 38231552, 40328704, 42360320, 44457472, 46620160,
  48717312, 56901632, 59129856, 61227008, 63389696, 36346368, 36379136, 38443520, 40540672, 40573440, 48929280, 48962048, 36331008, 36429312, 40525312,
  40590848, 40623616, 44719616, 46882304, 49012224, 36302848, 36331520, 40525824, 44691456, 49012736, 65662976, 53309440, 57536512, 53370880, 51372032,
  53436416, 53469184, 57630720, 57663488, 63922176, 66052096, 59666432, 61763584, 61829120, 65957888, 63926272, 66023424, 66056192, 63928320, 66025472,
  66059264, 3145728, 7340032, 15728640, 5282304, 7379456, 15768064, 7451392, 7514880, 15840000, 13806336, 15903488, 32505856, 22059520, 24156672,
  32617216, 28486400, 32680704, 7561216, 7593984, 13852672, 15949824, 3424256, 7618560, 3653632, 7847936, 16007168, 16236544, 16077312, 24203776,
  20176896, 22241280, 24338432, 24371200, 30629888, 32727040, 20201472, 24395776, 32784384, 33013760, 24465920, 7864320, 16252928, 16292352, 16515072,
  33030144, 20486656, 33141504, 24903680, 33292288, 33423360, 41069312, 66060288, 37208064, 41304064, 41402368, 45498368, 49692672, 49758208, 49790976,
  51634176, 64184320, 51658752, 53755904, 57950208, 60178432, 62275584, 64438272, 66568192, 37224448, 41418752, 49807360, 66584576, 54263808, 58458112,
  66846720, 62783488, 66977792, 67043328, 69933568, 86678016, 86710784, 74051584, 74440704, 74346496, 74412032, 82796544, 82829312, 103197440, 132120576,
  103422464, 103455232, 103488000, 70254592, 74448896, 82837504, 74560256, 99614720, 74670080, 80961536, 83058688, 70533120, 74727424, 70762496, 74858496,
  74956800, 83116032, 79052800, 83247104, 83312640, 83345408, 87310336, 91504640, 93732864, 95830016, 97992704, 100122624, 108114688, 133169152, 102236160,
  104333312, 108527616, 116916224, 108638976, 133693440, 119275520, 121372672, 125566976, 133955584, 127795200, 129892352, 134086656, 132055040, 134152192, 134184960,
  138549760, 142718848, 140918784, 136797696, 137042432, 141188608, 174473216, 170352128, 139500032, 147888640, 156277248, 142082048, 150470656, 150732800, 167247872,
  171004416, 175521792, 204151296, 208564224, 266338304
]

def cj8 : Array ℕ := #[
  0xccbb2a1908561c1950c86b0e2ca8640c171065432ac3932a188305c81950c582e42ca8602372106543ac39b2a108305cc19508582e62ca840237310654260b9932a0808dcc81950446e642ca800373210654ac3a329908305d0194c8582e82ca640237410653260ba13298808dd08194c446e842ca60037421065360ba1b290808dd0c1948446e862ca40037431065211ba19328800dd0c8194406e8642ca00274321065ac3ab21908305d4190c8582ea2c8640237510643260ba93218808dd48190c446ea42c860037521064360ba9b210808dd4c1908446ea62c840037531064211ba99320800dd4c8190406ea642c80027532106460baa3190808dd5018c8446ea82c640037541063211baa1318800dd50818c406ea842c60027542106311baa1b10800dd50c188406ea862c40027543106201baa19308009d50c818404ea8642c00175432106ac3b2a1908305d8150c8582ec2a8640237610543260bb12a18808dd88150c446ec42a860037621054360bb1aa10808dd8c1508446ec62a840037631054211bb192a0800dd8c8150406ec642a80027632105460bb22990808dd9014c8446ec82a640037641053211bb21298800dd90814c406ec842a60027642105311bb21a90800dd90c148406ec862a40027643105201bb219288009d90c814404ec8642a0017643210560bb2a190808dd9410c8446eca28640037651043211bb29218800dd94810c406eca42860027652104311bb29a10800dd94c108406eca62840027653104201bb299208009d94c810404eca64280017653210411bb2a190800dd9500c8406eca82640027654103201bb2a1188009d95080c404eca84260017654210301bb2a1908009d950c08404eca862400176543102013b2a1908005d950c80402eca864200076543210fffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xbabab21908581d5810c86c0eac286415e75610432b03ab12188579d58810c6bceac428615d75621043b03ab1a108579d58c1086bceac628415d75631042af3ab19208575d58c8106baeac642815c75632104b03ab21908579d5900c86bceac826415d75641032af3ab21188575d59080c6baeac842615c75642103af3ab21908575d590c086baeac862415c75643102aebab21908571d590c806b8eac864200264321075babb2a1908581d9410c86c0eca286415e76510432b03b292188579d94810c6bceca428615d76521043b03b29a108579d94c1086bceca628415d76531042af3b299208575d94c8106baeca642815c76532104b03b2a1908579d9500c86bceca826415d76541032af3b2a1188575d95080c6baeca842615c76542103af3b2a1908575d950c086baeca862415c76543102aebb2a1908571d950c806b8eca86420025432107699bb2a190842dd9410c8616eca28641027651043285bb292188409d94810c604eca42861017652104385bb29a108409d94c108604eca628410176531042813b299208405d94c810602eca64281007653210485bb2a1908409d9500c8604eca826410176541032813b2a1188405d95080c602eca842610076542103813b2a1908405d950c08602eca86241007654310280bb2a1908401d950c80600eca8642001674321056565656565656565656565656565656565656565656565656565656565656565dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xca3b2a1908649d9500c8724eca826419176541032c93b2a1188645d95080c722eca842615d63721054c93b2a1908645d950c08722eca862415d62731054c8bb2a190857585cc8152bac0e642a80363210754bdbb2a19085e5d9500c86f2eca826417876541032bcbb2a11885e1d95080c6f0eca842617776542103bcbb2a19085e1d950c086f0eca862417776543102bc3b2a19085ddd950c806eeeca864217676543210a3bb229908519d9140c868cec8a26414576451032a33b229188515d91480c68aec8a42614476452103a33b229908515d914c0868aec8a62414476453102a2bb229908511d914c80688ec8a64215c67532104a3bb2a1908519d9500c868ceca826414576541032a33b2a1188515d95080c68aeca842614476542103a33b2a1908515d950c0868aeca862414476543102a2bb2a1908511d950c80688eca864215c67432105963b2a19084a5d9500c8652eca82641287654103294bb2a11884a1d95080c650eca84261016732105494bb2a19084a1d950c08650eca862410167231054943b2a19084059c4c815202ce0642a80267321054646464646464646464646464646464646565656565656565656565656565656564646464646464646464646464646464cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xc9bb2a19086499c84150f24ce402a875e62710543c9338812a1d7985c8150ebcc0e42a862362107543bfbb2a19085f9d950c086fceca862417d76543102bf3b2a19085f5d950c806faeca864217c76543210a53b1aa108525d8d5008692ec6a82414876354102a4bb1aa108521d8d5080690ec6a84217767542103a53b229908525d914c08692ec8a62414876453102a4bb229908521d914c80690ec8a64217767532104983b21a9084bdd90d40865eec86a241456725104397bb21a9085159c54810e8ace0a42875d67521043a53b2a1908525d950c08692eca862414876543102a4bb2a1908521d950c80690eca864217767432105983b29a1084bdd94d00865eeca68241456724105397bb29a1085159c50814e8ace0842a75d67421053983b2a19084bdd950c0865eeca86241456723105497bb2a19085159c4c81528ace0642a95d6732105495bb2a19084a59c84150e52ce402a87026721054394b38812a1c099c48150e04ce042a8603672105436363636363636363646464646464646463636363636363636565656565656565636363636363636364646464646464646363636363636363c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xca33882a1958185c150cac0c0e2a864c161075432c13b2a1908605d950c80702eca864218076543210a63b12a18852dd8950c0696ec4a86217d67543102a63b1aa10852dd8d5080696ec6a84217d6754210398bb192a085259c5500ca92ce0a82657867541032a63b22990852dd914c80696ec8a64217d6753210498bb2129885259c54c10a92ce0a6285786753104298bb21a9085259c54810e92ce0a428778675210439833882a195199c5410ca8cce0a28655e67510432a63b2a190852dd950c80696eca864217d6743210598bb2921885259c50c14a92ce0862a5786743105298bb29a1085259c50814e92ce0842a7786742105398338822995199c5014ca8cce082a655e6741053298bb2a19085259c4c815292ce0642a978673210549833881aa15199c4c150a8cce062a855e6731054298338812a1d199c48150e8cce042a875e672105439633882a1942d9c4150ca16ce02a8642367105432626262626363636362626262646464646262626263636363626262626565656562626262636363636262626264646464626262626363636362626262c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2eac0ea86435860754321c23b2a190860dd950c8429aec2a86418167543201a6bb12a1886059d50c40a98ce0a86437e67543021a6bb1aa1086059d50840e98ce0a84637e67542031a63382a0995f99d5040ca94ce0a86437967540321a6bb2299086059d4c841298ce0a64837e67532041a6338298a15f99d4c410a94ce0a68437967530421a6338290a1df99d48410e94ce0a48637967520431a533828a195e59d4410ca8ece0a86436067504321a6bb2a19086059d0c841698ce0864a37e67432051a6338218a95f99d0c414a94ce086a437967430521a6338210a9df99d08414e94ce084a637967420531a533820a995e59d0414ca8ece08a6436067405321a6338190aa5f99cc8415294ce064a837967320541a533818aa15e59cc4150a8ece06a8436067305421a533810aa1de59c84150e8ece04a8636067205431a3b380aa195819c4150ca66ce0a8642c1670543216161626261616363616162626161646461616262616163636161626261616565616162626161636361616262616164646161626261616363616162626161c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x19967543210c2bb2a19086119d50c84308cea864038267543210c233aa18816099d50c48304cea860437f67543210c233aa1081e099d5084c304cea840637f67542310c133aa08195fd9d504c82fecea806437b67543210c233a990826099d4c850304cea640837f67532410c133a988215fd9d4c5082fecea608437b67534210c133a90821dfd9d4850c2fecea408637b67524310bfb3a882195ed9d450c82f6cea086437567543210c233a19082e099d0c854304ce8640a37f67432510c133a188295fd9d0c5482fece860a437b67435210c133a10829dfd9d0854c2fece840a637b67425310bfb3a082995ed9d054c82f6ce80a6437567453210c13399082a5fd9cc85502fece640a837b67325410bfb39882a15ed9cc55082f6ce60a8437567354210bfb39082a1ded9c8550c2f6ce40a8637567254310bdb3882a195d59c550c82eace0a86435867543210606160626061606360616062606160646061606260616063606160626061606560616062606160636061606260616064606160626061606360616062606160c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2f6c8ea64217564573210b9bb2a19085b5d9500c86daeca826416876541032b6bb2a11885a1d95080c6d0eca842616676542103b6bb2a19085a1d950c086d0eca862416676543102b43b2a1908599d950c806cceca864219465743210a1bb2a19084e9d9500c8674eca8264136765410329d3b2a11884d9d95080c66ceca8426134765421039d3b2a19084d9d950c0866ceca8624134765431029b3b2a19084d1d950c80668eca864214764753210933b2a1908469d9500c8634eca8264118765410328d3b2a1188461d95080c630eca8426117765421038d3b2a1908461d950c08630eca8624117765431028c3b2a190845dd950c8062eeca8642160645732105454545454545454545454545454545460616062606160636061606260616065606160626061606360616062606160b1606160626061606360616062606160b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb32bb190825bdd58d0086deeac682416e75634102b7bab1a1085b9d58d0806dceac684217764752103b4bab1a108595d58d0086caeac682416475634102b2bab1a108591d58d0806c8eac684215d64521073b333aa1081dbdd950c086deeca862416e76543102b7bb2a19085b9d950c806dceca864217753762104b4bb2a1908595d950c086caeca862416476543102b2bb2a1908591d950c806c8eca864215d536210749a33a29081cfdd950c0867eeca862413e765431029fbb2a19084f9d950c8067ceca864213d7654321092bab1a108491d58d008648eac682412375634102923ab1a10848dd58d080646eac68421446475210392bb2a1908491d950c08648eca862412376543102923b2a190848dd950c80646eca8642144537621048cbb2a1908459d950c0862ceca8624115765431028b3b2a1908455d950c8062aeca864215c6457210354545454545454545454545454545454636363636363636365656565656565656363636363636363bfbebdbcbbbab9b86363636363636363b7b6b5b4b3b2b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x8ba3b19082b4dd0d94085a6e86ca241646572410369ba1b290859195c5080ec8cae0842744654721038babb1908234dd4d90085a6ea6c8241646472510369ba9b210859191c5480ec8c8e0a427446457210328b9aa3108141cd518084a0e6a8c24115576321042839aa31084555d8c48122aaec6042901654210738bb3aa1081b4dd914c085a6ec8a6241645372610469bb2299085914dc58812c8a6e0c429445367210428ba31a908141d18d4084a0e8c6a2411567542103283a31a9084559d50480e2acea8042701563210748bb3a29081b4dd950c085a6eca86241644372610569bb2a19085910dc58816c886e0c42b444367210528bab1a108141d58d0084a0eac682411567452103283ab1a1084559d14480e2ace8a0427014632107528bb2a1908141d950c084a0eca862411557362104283b2a19084555cd848122aae6c042901354210761dbb2a19080e1d950c08470eca8624037765431021c3b2a19080ddd950c8046eeca864210065472103545454545454545454545454545454546363636363636363c7c6c5c4c3c2c1c06363636363636363bfbebdbcbbbab9b86363636363636363b7b6b5b4b3b2b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x51d951cc8428ec8ae642133654732109333aa1908329d9140c8594ec8a2640c576451032653b229188315d91480c58aec8a42612567543210653b229908315d914c0858aec8a6241256754231062bb2299084959d504c824acea806432c657432109333a29908329d9500c8594eca82640c576541032653b2a1188315d95080c58aeca842612567453210653b2a1908315d950c0858aeca86241256745231062bb2a19084959d144c824ace8a06432c647532102abb2a19080fdd9500c847eeca826403a765410321fbb2a11880e9d95080c474eca8426051675432101fbb2a19080e9d950c08474eca8624051675423101d3b2a19081459d504c80a2cea806430b6547321054545454545454545454545454545454606160626061606360616062606160b2606160626061606360616062606160b1606160626061606360616062606160b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xc63b22990859595c500cacacae082654565471032c63b2a190859591c540cacac8e0a2654564571032c43b2a19081418551c0c8a0c0a8e26502654107328c33aa0819355d914c805aaec8a6420d47645321063bb229188319d9148c058cec8a4621236754310263bb229908319d914c8058cec8a6421236754210361bb2299084599d5040ca2ccea8026528657410328c33a28819355d950c805aaeca86420d47654321063bb2a1188319d9508c058ceca84621236745310263bb2a1908319d950c8058ceca86421236745210361bb2a19084599d1440ca2cce8a026528647510321d33aa081914dd950c804a6eca8642052765432101ebb2a11880f1d9508c0478eca8462115563721041ebb2a19080f1d950c80478eca8642115562731041cbb2a19080e19d5040c870cea80265016547103254545454545454545454545454545454626262626363636362626262bbbab9b8626262626363636362626262b7b6b5b4626262626363636362626262b3b2b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2d2cae086434665470321b4b2382990d19915c0c84a2c0a8e6430b654073218d33aa0190b59d914c84192ec8a2640c87645132064bb229188321d9148c4188ec8a4261246754302164bb229908321d914c84188ec8a62412467542031623b2299084919d5040ca32cea8064329657403218d33a28190b59d950c84192eca82640c87654132064bb2a1188321d9508c4188eca84261246745302164bb2a1908321d950c84188eca862412467452031623b2a19084919d1440ca32ce8a064329647503211fb3aa0190951d950c8407ceca8264053675432011f3b2a118814d9d50c4087acea8064250675430211f3b2a190814d9d50840c7acea8046250675420311eb3aa00991419d5040c876cea806430265470321545454545454545454545454545454546161626261616363616162626161b5b46161626261616363616162626161b3b26161626261616363616162626161b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xcb3b2a19085bd91c540cadec8e0a2657864751032c633a2881934d905d40c9a6c80ea2655e64510732b433aa08195c5d950c806e2eca864217076543210b5bb2a11885a9d9508c06d4eca846216e67543102b5bb2a19085a9d950c806d4eca864216e67542103b3bb2a19085959d5040cacacea8026591657410329b33a28819505d950c80682eca8642140765432109c3b2a11884ddd9508c066eeca846213e674531029c3b2a19084ddd950c8066eeca864213e674521039abb2a190849191c540ca48c8e0a265456475103262b3a288193219d144c8190ce8a0642d4674532106233a288193199d144c098cce8a062564536271046233a28811b199d14480d8cce8a0427645263710461b3a2881914191c540c8a0c8e0a2655d645710325454545454545454545454545454545462626262636363636262626265656565626262626363636362626262b7b6b5b4626262626363636362626262b3b2b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb32338190ade591d40c862e8ce0642b6064507321b6b3aa0190dc9d950c842d8eca826417167543201b63b2a11885c59d50c40ad6cea806436f67543021b63b2a19085c59d50840ed6cea804636f67542031b5b3aa00995bd9d5040cad2cea8064392657403219d33a28190d09d950c84272eca8264141674532019cbb2a11885059d14c40a70ce8a06433f674530219cbb2a19085059d14840e70ce8a04633f674520319c33a280994fd9d1440ca4ac8e0a64346647503216533a28190b599d14c84192ce8a0642d56745320164b3a281893559d14c4098ece8a0642d36745302164b3a28109b559d14840d8ece8a0462d36745203163b3a2809934d9d1440c8a2c8e0a6435e6457032154545454545454545454545454545454616162626161636361616262616165656161626261616363616162626161b3b26161626261616363616162626161b1b054545454545454545454545454545454afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2fecae864217b65437210ab3b2a1908549d950c086a4eca862413656271043a93b2a19084d9585c810e6cac0e42874a657432107abb2a19083cdd950c085e6eca86240f17654310279bb2a19083c5d950c805e2eca86420ef7654321056bb29a108295d94d00854aeca68240a27653410252bb29a108289d94d080544eca68421665647210356bb2a1908295d950c0854aeca86240a27654310252bb2a1908289d950c80544eca864216656372104473b2a1908219d950c0850ceca862411856271043433b2a1908461585c810e30ac0e4287796543721053535353535353535454545454545454535353535353535360616062606160a960616062606160636061606260616064606160626061606360616062606160a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xcc3b2a19085c995c50c82e4cae086438065743210a9bab21908359945d0c81acca0e86437d65432107a9bb2a1908359585d0c81acac0e86437d564321077cbb2a19083ddd950c805eeeca86420f67654321059bb2921882bdd9490c055eeca48620ae7652431059bb29a1082bdd94d08055eeca68420ae7653421048bb29920823dd94c90051eeca64821706547321059bb2a19082bdd950c8055eeca86420ae7654321048bb2a118823dd9508c051eeca84621706537421048bb2a190823dd950c8051eeca86421706527431043bb2a190815195c50c80a8cae086437c6543271052525252535353535252525254545454525252525353535352525252abaaa9a862626262636363636262626264646464626262626363636362626262a7a6a5a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb6ab380a1960595d0c80634ace028657e65432071aa3b2a190850995c50c8194ac0e28654b657432017dbb2a19083e9d950c841f0eca86420f7675432015b3b2921882d5d9490c4162eca48620b0765243105b3b29a1082d5d94d084162eca68420b07653421049bb299208249d94c904120eca6482171654732015b3b2a19082d5d950c84162eca86420b07654321049bb2a1188249d9508c4120eca84621716537420149bb2a1908249d950c84120eca864217165274301443b2a190835995c50c807eace028657d65432701525252525353535352525252545454545252525253535353525252526161a7a6616162626161636361616262616164646161626261616363616162626161a5a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x13165327410a8bab208194e194dc904270ca4e68213065324710a8bb2a19084e1585c10ca70ac0e2865305610473275bb2a190824d9d4c904126cea64802916753241049abb082193a5d9508c05d2eca84620e67564102349abb08211ba5d950c805d2eca86420e67564103248abb08219399d950c805cceca8642167654732104d3b2a1908201d59004c900eac820647c75641032403b2a11881fdd9508c04feeca84620c456731042403b2a19081fdd950c804feeca86420c4567210433e3b2a190831195c4c90188cae064832f6532471052525252535353535252525254545454525252525353535352525252606160a860616064606160646061606460616064606160a7606160a6606160a5606160a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb1bab10a18589d58850c2c2eac426816f64537021b0bab10a185bd8d51c08718ca0e86439265430721b1bb2a1908589d950c842c2eca862416f52617043b0bb2a19085bd4589c10f18ac0e42879256210743a933aa1810cf1d950c84244eac248612175612430913ab10a18485d58850c228eac428611375621430913b29a108485d94d08423eeca682411e765341208fbb29a108479d94d084222eac426816564537021913b2a1908485d950c8423eeca862411e765431208fbb2a1908479d950c84222eac4286165635470218a3b2a190844dd950c84222eca86241655261704388bb2a19085954589c10f10cae0864391654370215353535353535353545454545454545453535353535353536161626261616565616162626161afae616162626161adac616162626161abaa616162626161a9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb42b3810a1df995d0c08630ace042877965430721aabb2a19084f19d50c84244cae0486341657243019132b80a1950595c50c098aac0e4287496574302179b3aa1810bd1d950c841e4eca86240b056724310793b2a19082c159c50c81e0eca864216243621750563b29a10824959c850c148eca68240a376534120523b29a10828dd94d084142eca684216f65473021563b2a190824959c84d0148eca86240a376543120523b2a190828dd950c84142eca864216f6537402146bb2a1908231d950c8410aeca86240d56572430142bb2a190835595c50c0874ace042877865437021535353535353535354545454545454545353535353535353616162626161abaa616162626161636361616262616164646161626261616363616162626161a9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x77a31ba908599194c841ecc6ca8420f9465437210cc2bb10821d8d9d50c842c6cea864039665724310b1b3aa188165995c50c832ccae086439365743210ab33aa19085559d50c842aacea864035157621043aab3aa18815455d84810ea2aec042873b76543210aa2bb10821c81d94d008640eca682411d76534102903b29a108475d94d08063aeca684216964537210aa2bb1081a481d950c08640eca862411d76543102903b2a1908475d950c8063aeca864216963547210a9abb10821c49d950c08624eca862418c65724310893b2a190863195c50c8318cae086439265437210535353535353535354545454545454545353535353535353606160626061606560616062606160ab60616062606160aa60616062606160a960616062606160a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb1b2b882195c595c50c0ae2cae086257d65743102892b388121b55945d0c09aaca0e86257865431072a8ab390821c8595c490c242cae0486340657243108a32b88219321585c90c190ac0e4863486574310278b3aa18812c15d890c4160aec48602ae576243107833aa18813b9d950c805dceca86421704362751055bb29a1082a9d94d080554eca68420a976534210732b3a0811a81d94d080540eca684216e6547310255bb2a19082a9d950c80554eca86420a976543210732b398812281d950c80540eca864216e653741023e2b390821a2dd950c80516eca86420d465724310423b2a190814d95c50c08a6cae08625776543710253535353535353535454545454545454535353535353535362626262afaeadac62626262636363636262626264646464626262626363636362626262abaaa9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0xb0b2b881a15a995c4d00ad4cae0682548653741028eabb12081c795d8904c23caec480633e6537410288ab388121b19945cd0098cca0e682545653410728eb3a9a0814799d4d04823ccea680433e5627410388b2b881a1319585c900d8cac0e482745562410735133a9a08128d9d4d048146cea68042a96753421050b3a9a0812819d4d040940cea68024d44326751050abb12081a815d89040d40aec48026d442357610743b2a190839dd950c805ceeca8642164654731024ebb2a1908271d950c80538eca864209b76543210413ab21188205d5908c0502eac846212365374102413b2a1908205d950c80502eca8642123562741033ebb2a19080f195c4d00878cae06825446534710253535353535353535454545454545454535353535353535362626262b3b2b1b06262626264646464626262626464646462626262afaeadac62626262abaaa9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x52994dd084268ace642094765347210aa2b390821c899d4d084244cea6840338657234109133a9a0814e195c4d08270cae06843306573421056b3a9a1082b19d4d084158cea68402ab675342105633a9a0812ad9d4d048156cea680433b36475210753b2a190824159c8500d20ace40826a156724103482b388211a8559c5080d42ace0842769654732104f3b2a1908265d950c08532eca862409d675342104cbb2a19082759d4d04813acea680432565374210442b390821a1559c8410d0aace40286c76572341042ab388121b1d95c4d0818ecae06843466534721053535353535353535454545454545454535353535353535360616062606160aa6061606260616064606160626061606460616062606160a960616062606160a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x304cae864217f65432710ab2b3882194e9585c10ca74ac0e28654c657432107e3b2a19083ed9d50c841f6cea86402f9675432105bbb2921882c9d9490c0564eca48620f1567431025bbb29a1082c9d94d080564eca68420f15674210375b3aa190829559c500c94aace0826568564710325bbb2a19082c9d950c80564eca86420f15673210475b3a9a10829559c4c1094aace06285685637104275b3a9218829559c4810d4aace042876856271043472b388219469585c10ca34ac0e28657e6543271052525252535353535252525254545454525252525353535352525252606160a560616062606160636061606260616064606160626061606360616062606160a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x77a39b290858995c850c2c4cae408637065724310b132b882195c195c50c82e0cae086437c657432109dabb2190844d59c850c226ace40862d46527431089ab388219351945d0c81a8ca0e864377654321079db3aa190844d95c850c226cae40862d45627431089b2b88219351585d0c81a8ac0e8643775643210777b3aa19085890dc85942c486e40ca37043726510b121b883295c10dc59482e086e0ca437c437652109d9ba3290844cd1c859422668e40ca2d443276510899a3883293510c5d9481a8860eca4377436521079da39b290844d0dc859422686e40ca2d43427651089a1b88329350d05d9481a8680eca43773465210744bb2a190820dd950c08506eca86240526572431041bb2a190814995c50c80a4cae086437665437210535353535353535354545454545454545353535353535353b7b6b5b4b3b2b1b0636363636363636364646464646464646363636363636363afaeadacabaaa9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x130654372109dab3a1908495914dc8424ac6a8e4212c65437210a9ab390821c519d50c84228cea8640335657243108a33aa18814d595c50c826acae086432b657432104733aa19082359d50c8411acea864027c5762104346b3aa18811f15d84810cf8aec042868967543210442bb1082193dd94d00849eeca68240826754321027bb29a1082099d50c48104cea860431965473210442bb1081a13dd950c0849eeca86240826753421027bb2a19082099d4d048104cea68043196537421043abb10821a1159c8410d08ace40286c365724310422b388121b0d95c50c8186cae08643296543721053535353535353535454545454545454535353535353535360616062606160ac60616062606160ab60616062606160aa60616062606160a960616062606160a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x531949d0c426cace420874a65243710aaab3882194e595c490c272cae0486331657243105bb3a921882d99d490c416ccea48602b36752431076bb2a19082c559c50c0962ace08624f056743102543b29a108299d94d08054ceca68420ab6572431049ab38821929159c500c948ace082656b65472310543b2a1908299d950c8054ceca86420ab6572341049ab3881a129159c4c10948ace062856b653724104d33a9218826559c4810d32ace04286c55672104346ab38821932595c490c192cae04863496524371052525252535353535252525254545454525252525353535352525252606160a6606160636061606360616064606160646061606360616063606160a5606160a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2d8cae048634b65274301902b3810a1d05949d0c0592ca0e486349652430719032b80921d05585d0c0992ac0e286549561430725933a92180ad59d490c4162cea48602af6752430158abb0a1812bd5d850c09d8eca86420ee657432015333a92180a9dd94d0841d2aec82604aa6572430174b3aa1180aa959c50c093eeca684216a654723015333a91a00a9dd950c841d2aec62804aa6572340174b3a99200aa959c4d0093eeca864216a653724014032b900a1a29d950c8409eace04286c85672143027b2b80921b2195c490c07ccae048634865243701525252525353535352525252545454545252525253535353525252526161a9a86161636361616363616164646161646461616363616163636161a7a66161a5a452525252535353535252525254545454525252525353535352525252a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2d6cae0684349653740218eab38190a4fd94dd00858eca0e684346653407219033a9a010c859d4d08423ecea6804337657234018fb3a9a0094dd95c4d00988ac0e42872f6573402152b3a9a010a495d8850c148cea68042aa675342015233a9a0092a99d4d0409ccaec842071334621750482bb10a01a3d5d88500d3eaec48206a0567241034fabb0a101a8159c5080dd0cea8604365654730214cb3a9a010a295d8850c0feaec428069c675342013fabb09201a719d4d040904cae60843246537402127b3a9a010a2d59c8500cfceca86240c6657234013f3b2a190831995c4d0087acae068434565347021535353535353535354545454545454545353535353535353616162626161adac61616262616164646161626261616464616162626161abaa616162626161a9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x2cecae086432f65437021892bb10821c4d5d8850c222aec42087246453702188abb1081a4918d51c08586ca0e864329654307218933aa1810c4d9d50c84222cea86043245261704388b3aa18094914589c10d86ac0e428729562107434333aa1810a319d50c8410acea860428b6754320142b3aa180922d9d50c40908cea86042836754302142abb10821a2d5d88500cfccea8604281675432013f33aa18092059d50c408facea86043166547302142abb1081a22d5d884c10fccea6804281675342013f33a9a0092059d4d0408facea680431665374021422bb10821a0d5d88410cfaaec4208716562710433eabb09021c59585c810c72cae086432865437021535353535353535354545454545454545353535353535353616162626161b1b0616162626161afae616162626161adac616162626161abaa616162626161a9a8535353535353535354545454545454545353535353535353a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x4e9950c1c871aeca864215556473210c4bb2a19084e5950c085ea4ca6e80433665437021693b2a1908345d950c8419ceca86240cd76543120673b2a1908335d950c84196eca8642120654730212f3b2a1908175d950c840b4eca8624059765431202d3b2a1908165d950c840aeeca86421225637421025bb2a1908129d950c8408aeca86240447654312022bb2a1908111d950c84082eca864214156342170434343434343434350515052505150545051505250515063505150525051509e43434343434343436161626261619d9c61616262616163636161626261619b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x1eaca6e8421736543721056ab1ba1085b5590dc8415aca6e84216d6543721072bb2a1908389d950c085c4eca86240df76543102713b2a190837dd950c805beeca8642198465210734c3b2a19083499d50c841a4cea8640295765431026933aa1881255d950c8052aeca86420ea653472103dbb2a19081ddd950c084eeeca8624075765431023bbb2a19081d5d950c804eaeca86421726543210743434343434343435051505250515054505150525051509d505150525051509c43434343434343436061606260616064606160626061609b606160626061609a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x14365437210ab2b2399084e958d1c842acca6e84213a654372104c33aa19081795d8d0840bcaec6840258756341022f2bb1a081161d58d0804b0eac6842154465210374c2bb1a1081799d50c840bccea8640258765431022f33aa1881161d950c804b0eca864215435621047263b2a1908119d950c0848ceca862404276543102233b2a1908109d950c80484eca864214265432107434343434343434350515052505150545051505250515063505150525051509c4343434343434343606160626061609b6061606260616063606160626061609a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x4d9950c41c8b06ea4c20859375261402c9ba93020d45194841ccae6ea4c20856735264012b39a932084e158d1c8426c6a4c20e934654371024ab3aa1881341d950c805a0eca86420cf7654321024b9a93208121cd49900490e6a4c8211d654731022c33aa18811659d50c480b2cea8604351235410762bb3aa1881159d950c804aceca86421385362741024bb2a1908121d950c80490eca864211d3527610421bb2a1908101d950c80480eca864213f5634271043434343434343435051505250515054505150525051506350515052505150a2434343434343434362626262a1a09f9e6262626263636363626262629d9c9b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x78b29ba0815a1950c41cb1acea8620459365172402c9b283920aad58dd084316eca864204436517240221b283920dad590dc84144ca6e820566654371026fb3aa188138dd950c805c6eca864216342510763703b2a1908379d950c805bceca8642196546273102c32b9a0813359d50c4819acea86042cf6754321065b3aa18811218d45d00890c6a0e824a1356241073cbb2a19081e1d950c804f0eca8642161425107633b3b2a19081d1d950c804e8eca864216f564327104343434343434343505150525051505450515052505150a350515052505150a24343434343434343626262626464646462626262a1a09f9e626262629d9c9b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x2e6cae086438365743210932b382190e05950c841e4ccae0864381564321077f3b2a19083f5d950c84170eca28640fa657432105c3b2921883e995d0c481dacae86042f4657432105c3b29a1083e995d084c1dacae84062f46574231076b2ba08193d195d04c81d4cae8064372654732105c3b2a19083e995cc8501dacae64082f46573241076b2b988213d195cc5081d4cae60843726537421076b2b90821bd195c850c1d4cae4086372652743107532b882195c9945d0c80aacae086438065432170515152525151535351515252515154545151525251515353515152525151a5a4616162626161636361616262616164646161626261616363616162626161a3a2515152525151535351515252515154545151525251515353515152525151a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x1c0a6ce08429236521740cbbb2a190835994d1c840eca6ce08428c56374210c53b2a190835594d0841eb6eca864212156437210a83b2a1908228d9485d029ceca86420c8653472106ebb2a19082bd0855d80db6eca86240aa421567036dbb2a19082a904959c0db0eca864211356473210252b39a1081cdd950c840dceca862406d76543120373b2a19081b5d950c840d0eca864208b36521407323b2a190823d085d580cc2eca86240a04215670330bb2a190828104959c0cbeeca86420d46534217043434343434343435151525251516464515152525151a5a4515152525151a3a243434343434343436161626261616464616162626161a1a06161626261619f9e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x32ecea864219076534120c83b29a108445194841cf2ecea684219076543120c83b2a1908444d94841d31eeca864218e76543120c73b2a1908621950c85c1428a0ce426c754063721509a83390a31d4c191c84740a8642ec5150436721209ab8310a5399d50c8421aeca682410c7653412086bb29a108431d94d084104a08e6c42c35406732120a2b83109d399d4d08421aeca862410c7654312086bb2a1908431d950c84104a06e8c42c35306742182bb2a190817d15d8084e08eca862410376543120823b2a190840dd950c8407aa086ec4250504367214343434343434343515152525151606551515252515160655151525251516065434343434343434360a960a860a760a660a560a460a360a260a160a0609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x52e4268ca08f4652170314b90a1b2823cd9485c131ecea8642054654372106c232b8109a2d19485c0db06cae04288b365217042fa32b810994d950c841db08ace04268b456217036c1ab3810a22cd5885c10be8ace0426535643210714bb29a10823d08595c0db0842e0ca68b421657036c20938329a2d04995c0c4eeca68420834652107314bb2a190823cc8595c11b0642e0ca88b321657046c1893832a22cc4995c104eeca864208336521074c7938a1b28150850dd940be842e0ca653214365072fa093832994c490d941c0eeca8642052654321704343434343434343515152525151a9a8515152525151a7a6515152525151a5a44343434343434343616162626161a3a2616162626161a1a06161626261619f9e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xe856473021742b1ba0108f5590c1c8714cea8642024735061241239a8310a1f5591cc08714cea684202474506123123a2831099f558dd0084be8eac04260621643075030932183a8e5950c85c1d0a80ec6423d54603721742983b2108f54d811c847aa086ce423b56430721c523a8310997d9d50c84048eca682400673560124123b29a108019cd580850faa80ec6423954607321c51ba8310a17d9d4d084048eca862400674560123123b2a1908019d158084cfaa60ec84239536074212fa3a8310981d9d50c8400ceca862400576543120033b2a1908015d950c84072a086ec423856430721434343434343434351515252515160ac51515252515160ab51515252515160aa434343434343434360a960a860a760a660a560a460a360a260a160a0609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x522b1a3810b2594d05c809062c4ae088556374021201ab3890231d94d049c2b4eca864211f56437021a7bb2a19081fcd9485c121acea68240c4653471206e3b2a190836d9d50c480c8840a2ec790264153706d3b2a1908365d950c841aeeca86421115647302122ab39a0109b99d4d0480e4eca864207176543210363b2a19081add950c840ceeca864207e5634702131bb2a190836108581d4cc2ace860426276543210303b2a1908431519c408c48cea68240c6653412704343434343434343515152525151606451515252515160a351515252515160a2434343434343434360626062606460646062606260a160a060626062609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x27d1949c40d3e6ca4e2083e65431720388b212b981f9591cc084e22c64ae807e56374021822bb218108f5950c49c0e20a84ce627e6547312038829933a09f994dd048208cea862403d56430271143b29a1081859d50c480c2aec8604224214063753033aa1890099d58d08044ceca684207d46521073143b2a19081859d4d0480c2aec6804224213064753033a9a090099d590c8044ceca864207d3652107404bb2a190817d08581d4cbe840a2ec70316243750043b2a19080195d90c0840ccea862403c65431270434343434343434351515252515160a651515252515160a551515252515160a443434343434343436062606260a360a26062606260a160a060626062609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xf084ea2c06aa56347201c833a9a09032194d05c809084e2ac066d274153606b9b2b810a22d58dd0804e24e82ac6070724516301231a8389231994d0481eb2eca8642137546237016c9ab38120a7158d1c80618cea6824124564320713c2b3a1900aa90855d80f204e82a6c0c8241537606cb3aa18902710855d80e184e82a6c12442516073242b39a1009b59d4d0480e2cea68420707654321035b3a9a0901a9d950c8404c6ca0e42881563472016b8923831aa2d085d580c484280e6cac6241536071332b9a0812050855d80c0cc6ae0249235643270143434343434343435151525251516464515152525151a9a8515152525151a7a64343434343434343626262626464646462626262a5a4a3a262626262a1a09f9e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x61595d0c84308ca86420f84564321077fbb2a19082e9d9410c8574eca28640fc657432105d3b2921883f195d0c481f8cae86042f5657432105d3b29a1083f195d084c1f8cae84062f5657423107e32ba08193d595d04c81eacae8064373654732105d3b2a19083f195cc8501f8cae64082f5657324107e32b988213d595cc5081eacae6084373653742107e32b90821bd595c850c1eacae4086373652743107ab2b882195cd945d0c82e6ca0e8643836543210750515052505150535051505250515054505150525051505350515052505150a260616062606160636061606260616064606160626061606360616062606160a150515052505150535051505250515054505150525051505350515052505150a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x1c0a8ec064278326517043c18b29382448d94841d052c4268ea074326517043a18b2938263194d085c1e08a0ec4276b5460372167822b9b10c74d581085d428a0ec4276954603721c5ab3a1810d6d9d50c842b4cea864215967543210ad33aa18905659d50c481cc08ac426f67546073212ba2b83109d419d4d08429ecea68420d945760231a7b3a9a09036515d804ca5aeca864211136521047953b2a190836115d8084ce20a84ec6262054276313882a0bb191881505d8c9d0a80ce643655460372143434343434343435151525251516064515152525151606551515252515160654343434343434343606460646064606460a560a460a360a260a160a0609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x4823290b81a40d9485c107eac860e428546521073429b29083a0e9590dc08654cea864204f564370219533a9a10813d58d1c0860acea864203e65437210153b29a1081919d50c840c6cea86420d71246073531b3aa189035c85181cd4d08ca0e4268446521073153b2a19081919d4d0840c6cea68420d71236074531b3a9a09035c84d81d14d06ca0e4288436521074053b2a190863c9850dd4012cea864218e1624375004b3aa18906389850dd40be8ca0e4265365432170434343434343434351515252515160a351515252515160a251515252515160a1434343434343434360616062606160a0606160626061609f606160626061609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x51329a3881461950c41c8846aec42084437526140221ba93020c75950dc40b12cea8620456635174022b31a83a0927558dd0840826ea4c2084037526104201ba9300a31d58d1c842306a4c20e917654371023ab3aa1881309d950c80584eca864216142510673cba2b930819d19d50c408e8cea860258c546273102133aa18811119d50c48088cea860431d3526710420b3aa18811019d50c40880cea86024c753627410cb92ba18831d0dd498410e86ea4c0298c52347610c522b930818d5d950c8046aeca86420d3563427104343434343434343505150525051505450515052505150a750515052505150a6434343434343434362626262a5a4a3a262626262a1a09f9e626262629d9c9b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x79b29ba010db5950c1c84b06ca0e428ac56374210211ab3810a5b1590dc8414aca6e804368654370217133aa1810b91d950c841c2eca86240e36754320170bb2a190838d9d50c409c0cea8604363564732102f2b39a1083459d50c8419ccea86042d0675432016733aa18093419d50c40892c6a0e84290356214073d3b2a190837559d0c841b8ace86402c2675432016e2b3a18813099d50c40b2e8ac0e427715643217043434343434343435051505250515054505150525051509f505150525051509e434343434343434361616262616164646161626261619d9c6161626261619b9a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xc232ba1908609950c85c286cae086434d657432105d2bb02190bf99d50c84172eca28640fb657432105cbb2921883ed95d0c4816eace08642f3567430215cbb29a1083ed95d084c16eace08462f3567420315bab3820993cd59d040c95aace086436d564703215cbb2a19083ed95cc85016eace06482f3567320415bab3818a13cd59cc41095aace068436d563704215bab3810a1bcd59c8410d5aace048636d5627043156ab380a195b5585c10ca4cac0e8643816543217051515252515153535151525251515454515152525151535351515252515160a360616062606160636061606260616064606160626061606360616062606160a2515152525151535351515252515154545151525251515353515152525151a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x3a193a8b022811589c40ce884ea2c06a035627104c733aa189014d590dc804806aec42087061452730861238a831a05591cc804808aec420670613527408611b8a83220558dd080608ace8602586765432100310ba18328f1590dc804c40a84ce62c65462370131029933a0b194d891c0606cea8624050564320713a1ab930822810855d80cc4cea86420c624153706862a3b1009a0504959c0c4aeca6842116452610733a22b93081a80c855d810c4cea68420c6231547068629bb100a204c4959c104aeca864211635261074c70b921b2814c850dd41a062e486ca05021435076032b3a18090f0850dd4180acea8624115452617034343434343434343515152525151afae515152525151adac515152525151abaa434343434343434362626262a9a8a7a662626262a5a4a3a262626262a1a09f9e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x2b594d1c8424cca86e42154465210734f2b1ba10832958d1c8411cca6e84211a654372103db3aa19081e99d50c840f4cea8640279675432103d33aa18811e59d50c480f2cea8604353465210732633aa190812d9d50c84096cea86402496754321025b3aa18811259d50c48092cea8604288356210471b3b2a19080a959cd084054ace684039725643107152b39a08165c5590c81f2e0ac8642ed65634210743434343434343435051505250515054505150525051509e505150525051509d4343434343434343606160626061609c606160626061609b606160626061609a4343434343434343505150525051505450515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x14d651743209d2b3882195319450c9c274cae028654c560432715cb3a8a1902e19d450c8170aec08642f8657432105a3b2921882d995c50c816cace08642f2657431205a3b29a1082d995c508c16cace08462f2657421305432b8a0192b195c50c8158ace086436c654713205a3b2a19082d995c4c9016cace06482f2657321405432b898212b195c4d08158ace068436c653714205432b89021ab195c490c158ace048636c652714304f32b8821932959c410c994cae028654b6514327051515252515153535151525251515454515152525151535351515252515160a46062606260636063606260626064606460626062606360636062606260a360a2515152525151535351515252515154545151525251515353515152525151a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a89888786858483828180,
  0x731b2b908231194d085c0eca8ec0642d7475602136ba3ab0091a1158dd0085b08eac04270c24615073860a312839b0d94d085c1cc08ae426cc44506217396b3a9a1082094d901c8504a08c6e4319564307213b2b3a1810b619d50c841aecea864210c264153706bb3aa189043059094dc108a80ec642c34506217321ab39a0109a19d4d0840cecea68420264750621333b3a9a0900991d41848ccceca864207d563470213423a8310989d9d4d08404ccea6842025675342101333a9a0900959d4d0480faa80ce64316564307214343434343434343515152525151606451515252515160a751515252515160a64343434343434343606460646064606460a560a460a360a260a160a0609f609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x14aac68e0431a56430721432b1ba010c61590dc08716aec8604320564370212b9ab0390a26558d1c084826ac0e428c9653472103babb21810b759d50c841b8cea8642078576432016e33aa18901e15d90c408ecaec860431256473021232bb218109295d90c8408aaec86042485764320122abb218091215d90c40886aec8604285365210471533a9a1080a59d4d084050cea6842074356271041433a9a0901d0d585c813148ca0e426d5653421704343434343434343515152525151606451515252515160a151515252515160a043434343434343436061606260616064606160626061609f606160626061609e43434343434343435151525251519d9c5151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x7db2a399083cd590c81c564ac8e6402f1564327012f2a303990ad9951cc8408c8cae0264f265432710603b2a19083455185cc8096a8c0e642b14651320719bb2a19083884c9811d460eca86420df1326074510bb2a118838484d81d503ceca84620e35463720110bb2a1908384c4981d503ceca86420e3546273010bbb2a19083759505cc8054ca8e0642b0465132074242424243434343424242425151609b5151525251515353515152525151609a42424242434343434242424260616099606160626061606360616062606160984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x2e15905cc816cac8264e0d26547032176b229903892d159c0c8562ac8264e0b6546132702eb22b89902cd5904c9c096ca8e0642b15461327018bb2a19081ec4c941d905eeca864207713250764103b2a11881e848d4191c2e0642c8aedd32150647103b2a19081e84c94191c2e0462c8aedd231506470b3b2a1908055d950c84026eca86420af564132704141424241414343414142424141509a5052505250535053505250525061509941414242414143434141424241419897616162626161636361616262616196954141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x1f0ca8e6420f26543217068a2b389902c5591cc804948ace2640f05643270168a32b8190ac5951cc840948cae0642f0654327105f3b2a19082f5d590c8057aeca86420ec654327101833aa19081dc4c9811d4ee064a28ec75132607450fbb2a1188370c85815d1b8640a2ce8c2213605740fbb2a19083708c5815d1b8460a2ce8c2312605740a3b2a19081919505cc80c8ac80e642ee654321704242424243434343424242425151609d5151525251515353515152525151609c424242424343434342424242609b609a606260626063606360626062609960984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x6f9b2b810a3d194dd0840ea6cae042972654372103ca9b38210a48d94851c32e8cae042771654321073cb1ab8210a48d58851c32e8ace042771564321077232ba19083dd085d940dba842e0ca6b0142765306ea0938329ac0905d94c0528420eca762654732102eb2b9a10825dd950c8412ceca8624073421736504b3b2a19081cd049cd94128eca864208f365214070a9b3a90a02bd085d940cc8842e0ca6ee421657033220938329bb904995c0f1ec8ae0427706543217043434343434343435151525251515454515152525151a3a2515152525151a1a0434343434343434361616262616164646161626261619f9e6161626261619d9c434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x668a3299384811944c1c89426c48ea044136247502409b12283c751944dc099a08ac46e32045602173250129a3b0910094d1d849004a68c2f1d45602713993b2a190853d519c480e9ec8ae06251f46513027883b2a190843dd5908c061eeca864215b63251740853ab211809b98c509d4212eac846035954637201853b2a1908425d950c840dca4086ec3596452731083bb2a19081c4d84915c0e24a068ce31e465130274242424243434343424242425151606551515353515153535151606251516065424242424343434342424242609f609e60626062609d609c60626062609b609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x58ab213980a915908c1c5a08ace260490564723012422b389812855908dc06aeeca86420e94653170287b3aa1908568c9581c50dcac80e462e64653710285323a89812edd950c840e4c8ae06249f564237010f2bb21180b70c8581d50546402aec99763251740163b2a19081d848d811d4506402ace874123604750e3b2a1908368c8581d50c6460a2ce99036215740093b2a190835c8c5815d0c2ac80e462a0564230714242424243434343424242425151609f5151535351515353515160625151609e424242424343434342424242609d609c606260626063606360626062609b609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x542a30b8192695904c9c1348ca064e2be65473210c3bb2a118861dd950c84100a8c2e0649e546107322bb22b899026515805cc8aeca8e064299546107321009812ba30599d50c8402cce8a6402146547321007bb2a1188071519c4c08388ace0624da5463710207bb2a1908071519c480c388ace0426da5462710306bb2a190854055018c9ea008a2c64e8a654321074141424241414343414142424141509b5052505250535053505250525061509a41414242414143434141424241416099606160986061609760616096606160954141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x1c2a8ce0462b5564273106e32a38190a49195c4c81b8c8ae062492564723101432a03990a8d5908dc403ae642ca80a76547321087b2ba1180af1d914c480c6ca8e0642aa5642310787b23a89812f1d950c840c6c8ae0624aa4651320770909b82b22d48c55d901b8642e0ca892132746506e18938322a488c5d5900506420eca8a3231567400ebb2a190829cc85d9500c6642e0ca8aa231564073198938322aa84c91941c12ca8e0642a9564231704242424243434343424242425151a1a051515353515153535151626251519f9e42424242434343434242424261619d9c61616262616163636161626261619b9a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x880ac684e3416543720122023129b8d059149cc04800ac6842f3f6543207166a33a90982f09d18c542b46ace04292153612740a7ab39a081331d9148c421aa6c0e249376543720166ab3a18902f0dd588502b448ce062b2142613750a7a3392881b31d950c8421a84c0e26b37645273016832b9a1009ccc8551d80b8eca864205b765432105d93a318a81b519c944c0e28ce4a6031e563741205d9bab10a01b559cd0480e2ace684031e4627513033ab39a0811c0c85519c208a6ce02493e65432701434343434343434352525252545454545252525261616363525252526161a5a44343434343434343616162626161a3a26161626261616363616162626161a1a043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x6a64ec2a08e7654732011aa13b0a81b9d94dd0806064ce860a23c654327011aa9bb0a0139d909d4c06066cea40823c645237011aaa3b098139d8c9d5006068cea40623c6352470181ab3a18108f1890d5c040a2ae860c438654320711ab1ba9200b9d505d8c0a066aec20843c546137021ab23a9180b9d4c5d900a068aec20643c5361470281b2ba18090f1450d9c080a4ce860a238564310721ab2ba1900b9d085d940e06a8ec20463c4261570381b23a90098f105499c0c0a6cea408238465210731ab2b9a100b9cc85d941206a6ec20483c3261570481b1ba900a0f0c5499c100a8cea4062383652107481b13a180a8f0850d9c140aace86042382643107502b2ba18090e0550c81d808eca8642037654327014343434343434343525252526161b5b4525252526161b3b2525252526161b1b043434343434343436161afae6161adac6161abaa6161a9a86161a7a66161a5a4434343434343434352525252a3a2a1a0525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x6129bb0a013b9909d4c072aeca864216a64523701220ab9a13016c990dd442b2c8ea46031e36524170c82b39a010a81189d440cc42ae86c0565645230716f323a9180a8cd459c900e826ae084cd5531674023a18ab831235544d1d8086a62ae0c48d353164072221ab8b12016c9185d4c320a8e2c046a064275301aca33a9081c78550dc980c46aec280565465210732b32392980b319d148c421aa6e2c04870426735108e3b2a19082714c5d900a186ca0e482c65316740286a8b9a0131c1891c54c048a6e2c048e764257301860a283931b1944d1d80a066cae04836464523701434343434343434352525252545454545252525261616565525252526161656543434343434343436161abaa6161a9a86161a7a66161a5a46161a3a26161a1a043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x3b1951cc840b8ca84e6209f465731022e3228b99027d591cc80612ace84620714657231038ab2389903a1950c85c0b8a8c0e6429f6547321084b2ba11809c5159c8c04e2ca8e0642e85643207184b23a89811c5519c4c08e2c8ae0624e84653107216bb2a19080a0c8419d50506402aec98a6325174014188123b2e298c509d4314a6084ec235213605740d3b2a19081808c5815d0c0460a2ce82431206745300982133a890c8419d50486402aec8e765432170424242424343434342424242515160a25151535351515353515160a1515160a0424242424343434342424242609f609e6063606360636063609d609c609b609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x67923b1a8816c9d0d9440b64e86ca034065437210679abb120816cdd499040b66ea4c803406452731096ab39a0811c0c9d51840e064ea8c033e6543210767a33a918816d1d894c40b68ec4a603405362741096b2ba18811c109d8d440e084ec6a033e5634210767ab3a190816d5d8d0840b6aec68403404263751096b23a90819c14dd89040e0a6ec48033e4625310767b2b9a10816d9d50c840b6cea86403403254761096a9bb10821c191d48c40e0c8ea46033e3526410796a13b18829c195d0c840e0cae864033e243651073332ba18816198d5c50830cc6ae08433d6543271043434343434343435252525254545454525252526363636352525252abaaa9a8434343434343434362626262a7a6a5a4626262626363636362626262a3a2a1a043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x2995909cc0532ac8460e299465130722b2a339900a75950c85c30e0ca86e4280546201738533aa190853c958d041cd8ca8e06427f465173028533a2989053c518d481cd8c8ae06247f564273010f990833aa0759d50c84038cea8642150632517400e33a298905418c509d4034cea864211c653427100a19083b2a36884d8151c24ac8e4062d94652713009232b88193655905c8c0c0ac80e4629c654321704242424243434343424242425151609e5151535351515353515160625151609d4242424243434343424242426061609c606160626061609b606160626061609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x168ca84e620a8654231705432291838969519c84c14cac8264e0a8546130722d322b89182999508c5c0b4ca8e0462a664523071173b2a19080819d508c4040ce8a46021f65472310102ba3098107d591c4c803e8cae06422b765432100dbb2a190803d1d940c841eaec826401d2310654707b3aa11880744c81591c3a06428caea765423107414142424141434341414242414150995052505250535053505250525061509841414242414143434141424241416097606160636061606360616096606160954141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x71a9bb0a012c0990dd4418484ce0a2771645273013c21338289a8d189d44c0e808ca462f6f6452307171b23a9180ac054d1d8818462ae0c4971536174023c18ab831228cd45d8900e806ac284f6f536140722c9ab8b1202f054dd09824eeac68240aa64275301ad233a908196cd5c59083208ac0e2656a645273012ca33928982f0991cc542b46aec24085b4672531093bb2a19082a94c5d900b206ca0e4836a536174028dbb2a19081b49905cd41ae6aec2408a0264351076ba33a9081a8054d1881f1c6cae04836e64523701434343434343434352525252545454545252525261616363525252526161656543434343434343436161a7a66161a5a461616363616163636161a3a26161a1a043434343434343435252525254545454525252529f9e9d9c525252529b9a9998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xac5634721065329a0390b2cd59c08511aac6e8420413567021464b29a010bc89590dc84132ca6e8042c5653470213d2b3a1908054dd5885003a8420aec727564723100ea0902bb1c9d591c4c82a08ac0e427145647321025ab39a1082f51d58840cdeeca86240bb4576213037bb2a19082ed15d848c0d2eca864204f65374021099bb2908219159d0c840c6ace86403906253401731ab3a1881641854d009e9c8ac0e426c8653402174343434343434343505150525051506450515052505150a0505150525051509f434343434343434361616262616164646161626261619e9d6161626261619c9b4343434343434343505150525051509a50515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x71232b80993e9951cc840ee8cae0264f4654327103d2a338190ad5591cc84054ca80e642b0465132703d322b8190ad5951cc84054ac80e642b0456132705fbb2a190825d1945cc80260c8a642eaf465132077109938232be8c85d9500ee264e08caf4321657403d109b832a2d48c5d9500546420eca8b0132465703d1893832a2d4c85d9500544620eca8b01234657009818932a3abc4c91941c14ca8e0642ae4651327042424242434343434242424251519f9e51515252515153535151525251519d9c42424242434343434242424261619b9a616162626161636361616262616199984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x1515467103259b1923a882ad8c915c4156c468ae213b46532710ba3b2a19081e505581cc8f280ac2e655364573210afbb2a19081d905581cc8ec80ac2e65124561073206993b082a541915c4c82a0c8ae06431445610327873b2a19082598c9c51412cc64e08a29163274510843b2a11881b98c9c5140dcc64e08a2e623651074843b2a19081b988dc5140dcc46e08a2e632651074833b2a190836055180c9db00a8c264f13456103274242424243434343424242426061606552525252535353535252525260616065424242424343434342424242606160a06061609f6061609e6061609d6061609c4242424243434343424242429b9a999852525252535353535252525297969594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x245950c9c40f88ace20647c5467103248b192a3881f08d9c4150f864ce20a88965432710afaa3b0819251951c4c8128ca8e064287654732108333aa19081a1951c4c80d0ca8e064284654327108333a299081a1915c4c80d0c8ae06428464532710af993b082a2518c9c550128c64e0a8287632754108333992a081a18c9c5500d0c64e0a828463254710833391aa081a188dc5500d0c46e0a828462354710063b2a190809d951c4c804eca8e06428365432710424242424343434342424242606160a2525252525353535352525252606160a1424242424343434342424242606160a06061609f6061609e6061609d6061609c4242424243434343424242429b9a999852525252535353535252525297969594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x24d950c9c411aca864e2080546701324b31928a3846d94d09c4236ca486e207c4561703224a028b399221951cc840868cae02648565432710842a3b00994a905580c9cd2c8ae06424f546017320bb3aa190804c0c49d51828cea864209463251740083b2a118818cc498151c24cae86402d745637102083b2a190818c84d8151c24cae84602d7456271038322883b193619505cc80d00a82c64e8b654321704242424243434343424242425151609e5151525251515353515152525151609d4242424243434343424242426061609c6061609b6061609a60616099606160984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x1d28cae26047f465713025d9b0a392813d1944c1c8dcc6284ae10d3261507435ab238918209914c49c1764a08e6c24f456021733729021b38c348d4185d0d6ca8e0642825462037183b3a2989019d519c480ccec8ae06247e645317201619083b2a18cc8581d50c6460a2ec94e632517400933a298901a18c509d40c0460a2ec90c25306741092ba31018980c8581d50d0a4086ec30c36215740073b2a1908099519c480c4cc8ae06248164531270424242424343434342424242515160a1515153535151535351516062515160a0424242424343434342424242609f609e60626062609d609c60626062609b609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x840ca8642f4265437210c5aa338190cf1951cc840820ac6842f4165432107c5b1ab8210cf158dd0840820ca8642f415634210768ab3a190825d9d50c842ae8cea4206bc35762140aba33a8901af0d5d8490254c8ae0427216547321068b2b9a10825d5d8d0842ae6aec4208bc46752130ab9abb09022f119d448c254a6ce042921563742105ea33a90819cd95d0c840e4cae864025b124365703932ba188116c850d95c20ac8ae04274065432170434343434343434351515252515154545151525251516363515152525151a1a043434343434343436161626261619f9e61616262616163636161626261619d9c434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x155654327102e9930aba01648d855d00b264c2ae8151456170322c0228b193d51951cc840ae08a2c64f22546013278722883b1962d45181cc9960a8c264f20546017326033aa19082fd9d50c8417ccea86420966325174032bb2a118843d519c4c0a14a8ce06255a4563710232bb2a190843d519c480e14a8ce04275a45627103842a33809956d9505cc8254ac80e6432154601327424242424343434342424242515160645151525251515353515152525151609c424242424343434342424242606160646061609b6061609a60616099606160984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x7cb193aa083c4d895041de24c6a820eef36254710bd3b2a190837c55180c9dbe0a8c264f9865473210ba33aa190838105581cc9c080ac2e656354610327ba33a2990838145181cc9c0a08c2e656345610327973b2a1908174c985d500ba64c0ea82b3632754108733992a081288d85d5009446c0ea82f036254107873391aa08128c985d5009464c0ea82f026354107afaa3388190a58c9c550052c64e0a8362546103274242424243434343424242426061606452525252535353535252525260616065424242424343434342424242606160646061609f6061609e6061609d6061609c4242424243434343424242429b9a999852525252535353535252525297969594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x15832a3990a9d950dc841b4ca8e06428a465713206d322b8189229591c8c4212aec84620cc56437210302b238118a71950c841db4a8ce04268a6547321084b3aa19083319509cc40c0ca8e06429c5642310784b3a298903319145cc80c0c8ae06249c46513207158190bb2a29cc859d501b4642e0ca88a132746506d18938322a288c5d5900c0462e0ac89c321654076d109b82a3228c85d9500c0642e0ca89c231564073018938322a704c91941c10ca8e06429b654321704242424243434343424242425151a3a25151535351515353515162625151a1a042424242434343434242424261619f9e6161626261619d9c6161626261619b9a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0xb6654273105632a11b88299591cc804b28ace4260ab6542317067232b809924d951c8c408a8cae0264a46542371032b3aa118855c5194c81cdec8ae0462e95643720110b3aa11881e884d81d503ecea8462079213605740b91883b2a370c498151c58cae86402782136057407aa3b009907595d08c4038cae8460327652437100833aa118836d9505c8c0c6ac80e642aa654231704242424243434343424242425151609c5151525251515353515152525151609b4242424243434343424242426061609a606160636061606360616099606160984242424243434343424242425151979651515252515153535151525251519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0xea6547321075329ba108155950dc841108ca420e688365210741fab21b908221158841cd106ac420e83f654372101b32ba190804cd9d48410266cea40289446527103099b3a88122511945c80d288ca0e42687465210731b32b9a10804d19d4840c268cea4026943652710409a33a8811a50d945c811286ca0e428873652107405bb2a190802995d0c84014cae864038f625431070532ba188163d8550c81f1ec0a8642e5465432107434343434343434350515052505150a0505150525051509f505150525051509e4343434343434343606160626061609d606160626061609c606160626061609b4343434343434343505150525051509a50515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xb9564173205bab2099382dd1940c9c564ac8264e0b4654732102f322b89902d95904c81cbcca8e0642b646503217193b2a19080c59d50c84062ce8a640230564732101733aa1908085591c4c80428cae0642e1546371201733aa1188085591c48c0428cae0462e1546271301009812b239e95185cc80f48ac0e642b556413207414142424141434341414242414150985052505250535053505250525061509741414242414143434141424241416096606160626061606360616062606160954141424241414343414142424141509450525052505350535052505250935092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x1e4ca6e82416c65431720669ab3892029158dd0084886ace24816b65431270669b2b8120a9194dd0480886cae04836b5643027170b2ba189037508581d4dba840a2ec6c221460537159bb2a1081e0491814dcf0048a2c6f61654731202d32b9a09055d1d94840eae8eac40265c65734210c39bb292082ec58d509c1760a6c84e29f365241070ea1083b29b6d95d0c481b6ace8604395645271306d32ba1881641519c408f20c8ae02476a654312704343434343434343515152525151545451515252515160a151515252515160a04343434343434343606260626064606460626062609f609e60626062609d609c434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0xab5634721062b29a083932d15d8840e36aec864211b576432013e1b29083a4a959d0c40a1ac2a6804f0d6053412762329a0813ce15188dc413aac68e42125564327103cab3a190849d5d188c424eae8c46031442510763a822b93081c715d188c4238ae8c4603355462731024ab39a1082ecd59c8501766ace40832d4257310634b3a9a0811ad15c984c0d68ae4c06282563472104a23a93081b5c491418ddae048a2c6f11425107633422b93081c31854d009e18c0a6824f24564327104343434343434343505150525051506450515052505150a450515052505150a34343434343434343626262626464646462626262a2a1a09f626262629e9d9c9b4343434343434343505150525051509a50515052505150995051505250515098434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x164ac84e602a55642307152a32898392895908dc04b4a8c0e462a6564237018833aa19083351589c4c08a8ac0e264a4564230178833a298903355185c8c08aa8c0e462a4465130271811883b2a38484d815d03cace84602e0213605740f233a898138048d811d45acea86420de546372010f99083b2a0ac0c859d50586420cea8785462730116189033a29e11585cc0850ca8e0642a3564230174242424243434343424242425151609d5151535351515353515160625151609c4242424243434343424242426061609b6061606260616063606160626061609a4242424243434343424242425151999851515353515153535151979651519594424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x139654317202c8a3129b848991449cc0ac82c4ae0738654312702c81a93238c894d809d04ac60a4ce293856340271672b3a1810a599d50c482ae8cae40275a24651307c39b3a8a1046d951c4c829e8ca0e4271f654731206732b9a09055cd59c84112caec680435a23560417c3a2bb0190d3cd585c81236ac6e08431f5637402137b2ba18901b995d0c480dcace6804359246513073632ba18814354d9c40921ac8ae0247376543127043434343434343435151525251515454515152525151606351515252515160a0434343434343434360626062609f609e606260626063606360626062609d609c434343434343434351515252515154545151525251519b9a5151525251519998434343434343434397969594939291908f8e8d8c8b8a89888786858483828180,
  0x3fd951cc841748cae6420ba564732107f32a19083ae9951cc841fcac86420efe465321071a3b2a1908089d9500c8444eca826401976541032113b2a1188065d95080c432eca84260e565437210113b2a1908065d950c08432eca86240e5654273100cbb2a19083959505cc81caca80e642fd65432107404140424041404340414042404140965051505250515053505150525051509540414042404140434041404240414094606160626061606360616062606160934041404240414043404140424041409250515052505150535051505250515091404140424041404340414042404140908f8e8d8c8b8a89888786858483828180,
  0xd2564327106723299388339590c9c4180c602a8e50e361054725f3180aa39259950c805da4a482ce609565432701672128b398341194c85c19ca482ce60d05643217026018b13aa1180c589d50960264ca8e4a01326547601081aa3b43848c151d97c4206a8ec962541603725818b12a39280c58951d7ac602a8e47331062547323232324041404340414062404140983232323250515053505150625051509732323232404140434041406240414096323232326161959461616262616193923232323240414043404140914041409032323232505150535051508f5051508e32323232404140434041408d4041408c323232328b8a89888786858483828180,
  0x1694d8509c0ae6ac28e0589546237102ba9b0a3901594d8509c17cca62e841871653742026bb1a28094c99508dc4214a2c6480f4f465230712d1020b2b995c09059cd4ae4082cea6562041657326bb2a1908428c594109e64c860ea434f463052715f2100bb29c28850158df0e2840eca74f642503718500a11b2bc25458c901e9ec8064ae2cc5634120732323232414143434141505441415054323232325061509a506150625061509932323232414143434141606241416098323232326061609760616062606160963232323241414343414150544141505432323232509550945093509250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x261950c9c40bca8c4620e5e456231079731aa08391755188c41c22e620c4a8d2564321076012a3081bb45194c841d8048ac206ed1564321074c188313aa17840c9951cbc0264ca8e5d1032654708bb2a1908300840d519d804026a8cebf2546103769098312a3b440c58951da2260c4a8e9765432107323232324041404340414062404140963232323250515053505150625051509532323232404140434041406240414094323232326061609360616062606160923232323240414043404140914041409032323232505150535051508f5051508e32323232404140434041408d4041408c323232328b8a89888786858483828180,
  0x1fcca8e6420fb654321707db22990b83e5950c85c130ca8e0642b86547321026232b8190be1950c85c098ac8e0642f8645321700c8190aa3b394c8581d5062cae86420e21326075418b2ba18903888c581d5030eca84260e45463721018b2ba1098388c8581d5030eca86240e4546273100c3b2a19083915185cc806ca8c0e642f765432170414142424141434341414242414160995151525251515353515152525151609841414242414143434141424241416097606160626061606360616062606160964141424241414343414142424141959451515252515153535151525251519392414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0xed5467302149b2a109b824d91484dc17eca8e426096654271304b32a0b91824595084dc12aca8e0426ea5463072124a32b8190a4195084dc092ac8e064290645213700c33aa10980d884d81d502e0642a8ec2a321065470b81892a3b0a8c481951ebea860ec4229321065470b32ba109804c08c551d8280642a8ec64231605470a01892a3b1904c98151d280a86c42e8f654213704141424241414343414142424141609c5151525251515353515152525151609b4141424241414343414142424141609a606360636063606360996098609760964141424241414343414142424141959451515252515153535151525251519392414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x6f654321703632a190839bd0d9449c0d2ac846e026f6134057234a1b28b901b184d0149cd6ac84602e6f4256037134b2a193881bd409059ccd284ac0e626c5024163735b2a190839b10d94481cd884ac062e6b3461502737980b123a9a584d01d48d8602c48ae6b436512073790829a3b1b08414d19cd2a0482ec66b4256031734980b13a29ad84d0149cd6a0482c6e6a654321073232323240414053404140624041409c3232323251515353515160625151609b323232324041409a404140624041409932323232609860976062606260966095323232324041405340414094404140933232323251515353515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x72463517203923128b98415158c9c04e4c2680e4a6746351720393092039a99d18945cc20ac8264ea1044563270139229b03909c914981cc60a8ca64e20725034172633a29b03909c940905cd8ce8a4c0e630554032761822329938819d90c55c80cec842ae61046143270539081b2b9219c04d59c90ce206cae4866643157203908132b9a19c04959cd0ce204cae686664215730828b0193a2c10144c9d1a082c064e8b8665432107323232324041406540414065404140653232323251516065515160655151606532323232404140a04041409f4041409e32323232609d609c609b609a60996098323232324041409740414096404140953232323251519493515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180,
  0x1caca8e0642fd654732103da32b8190be9950c85c0f6ac8e0642fa645321701b2a338190bdd950c841cf6ca8e0642fa546321701b322b8190bdd590c841c6cca8e0642f74653210772990b832a3f4c85d9500f6264e0ca8fa321654703d918b832a3e8c49951c06c426e0ca8f7321654073d990b832a3e884d951c06c624e0ca8f7231654071b190b832a3dc4c99501c16ca8e0642f66543217041414242414143434141424241419d9c51515252515153535151525251519b9a41414242414143434141424241419998616162626161636361616262616197964141424241414343414142424141959451515252515153535151525251519392414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x1f8ca8e6420f5654327105bab2399083cd590c9c416eca8e6420f3654327100899083a32b499145cc81a4c8a0e642ed654327100ca3b288190cd95d0c84066cae864037a6532741018989032ba0c08c4195d0604602cae8df4653710218909832ba0c0c84195d0606402cae8df4652710317989032ba1dd1945c0c8ee8ca0e264f465432107424242424343434342424242505150995051505250515053505150525051509842424242434343434242424260616097606160626061606360616062606160964242424243434343424242425051509550515052505150535051505250515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x689b2a0b90334d9505c82208c40ae638b62450371269a8b381255d194c9c061484c0ea275a246501736898a933a0340d950481d9a62a4ce80cf3654127023021309ba90810985cd48a0482c6ae440241635726a3b12818d5c854d1c189ceca864205c536142708812083ab1e2c50940dd88a084c26ae44042613578512083ab1d69085419cce4840c2ae65b3561420732323232414143434141505241415054323232325061509b505250525061509a32323232414143434141626241419998323232326161979661616262616195943232323241414343414150524141505432323232509350925052505250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x338d95041c9966ca82e04ce264501736593228389e1c594c91c30e0c846ae31b654321072598a833a1124c54191c88a62a0ce844831506472259020b3a9924810595cc8a4082cea64820416573329a8833a11bd44d81d0a146a02c8e4bb03154267329200b3a9c28904195ccde804c2ea6bb12045367840829923b1b854c1891cdc0842c6ae6d1530624732323232414143434141505241415054323232325061509a505250525061509932323232414143434141609841416097323232326061609660616095606160943232323241414343414150524141505432323232509350925052505250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x5d23283990bf1950c85c172ac8e6420fb654321075cb2a399083ed590c841d308ca0e642b8465032171123b281908640c85d19464cae8642033654732101932ba18900cd951cc480626402ca8ee2465370211932ba10980cd951c84c0624602ca8ee24652703118898132a3b891945c0c8f68ca0e642fa65432107414142424141434341414242414150975051505250515053505150525051509641414242414143434141424241416095606160626061606360616062606160944141424241414343414142424141509350515052505150535051505250515092414142424141434341414242414191908f8e8d8c8b8a89888786858483828180,
  0x18d456327012f21302b9896091815c4cb484c0ae6259246051372f18a833a11604d419c90b462a0ce8459135062476032103a98b38991404de208c04a6e2cd264501376029883b2133854d8091e206a02c8e4cd1536024723bb2a190813519c940c4ca8c40ea635756243170329a883b2155d944d09c21e8c04a6e2bc04263157323232324141434341415052414150543232323250615063505250525061509832323232414143434141609741416096323232326061606360616095606160943232323241414343414150524141505432323232509350925052505250915090323232324141434341418f8e41418d8c323232328b8a89888786858483828180,
  0x559590c9c42ac8ca20e6552564327109732ba1908635158dc40b1a8ac4e207555643210797323a88196355185cc831aa8c0e64355465103270899082a3b30159d0c84180ace864030e6547321060233a8819441951cc48220ca8e60438b5463721060233a8811c41951c84c220ca8e40638b5462731087322b881962d1585c0cb168ac0e2653c65432107424242424343434342424242505150545051506250515063505150625051509a42424242434343434242424260616099606160626061606360616062606160984242424243434343424242425051505450515097505150965051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x2dd5909cc415aac846e20eb6543721052ab211b882a1951cc840b08cae4206ac5642310760232b88193395185c8c19ca8c0e46293465103271898903b2a08559d08c4042ace8460374653274100c233a8819079195c4c083c8cae0624e0546372101018903b2a07c8c4159d03e4602ace879546273100ba32b88193719505cc81b8ca80e64292465103274242424243434343424242425051509a5051505350515053505150625051509942424242434343434242424260616098606160626061606360616062606160974242424243434343424242425051509650515053505150535051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0xeb65473210472b21938823919441cc90cac864e209a654732108732ba190832d158dc409968ac4e2068d5643210787323a881932d5185cc8196a8c0e6428d465103271798903b2a05d59d0c8402eace864035f326510740ba33a88190b0c481951c586042ca8e76546372100ba33a88118b084c1951c584062ca8e7654627310af8832193a9d91585c0c8ec8ac0e2648c564321074242424243434343424242425051509c5051506250515063505150625051509b4242424243434343424242426061609a606160626061606360616062606160994242424243434343424242425051509850515097505150965051509550515094424242424343434342424242939291908f8e8d8c8b8a89888786858483828180,
  0x8a48ca20e641246517032290b022b990c919441cc8242c08ea64024651073abb21ab8904291588dc06548ca64e20bd453076215d8982b3a11390d5c18860e8ca4e6207250341627388298a313d3d90c55c80d8c842ae610d61423705abb0983a12d3d84d01c957686a0ce252d463517208508311baa1b184901cd60e4c028ae66746251370950b0193a2c359048dd40e2a0682c4e7050341627323232324041406340414065404140653232323251516063515160655151606532323232404140634041409d4041409c3232323260636063609b609a60996098323232324041409740414096404140953232323251519493515192915151908f323232324041408e4041408d4041408c323232328b8a89888786858483828180
]

def CVerify8 (i : ℕ) : Bool := scan (octChecked 7 cr7 cr8 cj8 i) 0 (2^7)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked7 : scan CVerify7 0 cr6.size = true := by
  have cblock7_0 : scan CVerify7 0 1 = true := by decide +kernel
  have cblock7_1 : scan CVerify7 1 1 = true := by decide +kernel
  have cblock7_2 : scan CVerify7 2 1 = true := by decide +kernel
  have cblock7_3 : scan CVerify7 3 1 = true := by decide +kernel
  have cblock7_4 : scan CVerify7 4 1 = true := by decide +kernel
  have cblock7_5 : scan CVerify7 5 1 = true := by decide +kernel
  have cblock7_6 : scan CVerify7 6 1 = true := by decide +kernel
  have cblock7_7 : scan CVerify7 7 1 = true := by decide +kernel
  have cblock7_8 : scan CVerify7 8 1 = true := by decide +kernel
  have cblock7_9 : scan CVerify7 9 1 = true := by decide +kernel
  have cblock7_10 : scan CVerify7 10 1 = true := by decide +kernel
  have cblock7_11 : scan CVerify7 11 1 = true := by decide +kernel
  have cblock7_12 : scan CVerify7 12 1 = true := by decide +kernel
  have cblock7_13 : scan CVerify7 13 1 = true := by decide +kernel
  have cblock7_14 : scan CVerify7 14 1 = true := by decide +kernel
  have cblock7_15 : scan CVerify7 15 1 = true := by decide +kernel
  have cblock7_16 : scan CVerify7 16 1 = true := by decide +kernel
  have cblock7_17 : scan CVerify7 17 1 = true := by decide +kernel
  have cblock7_18 : scan CVerify7 18 1 = true := by decide +kernel
  have cblock7_19 : scan CVerify7 19 1 = true := by decide +kernel
  have cblock7_20 : scan CVerify7 20 1 = true := by decide +kernel
  have cblock7_21 : scan CVerify7 21 1 = true := by decide +kernel
  have cblock7_22 : scan CVerify7 22 1 = true := by decide +kernel
  have cblock7_23 : scan CVerify7 23 1 = true := by decide +kernel
  have cblock7_24 : scan CVerify7 24 1 = true := by decide +kernel
  have cblock7_25 : scan CVerify7 25 1 = true := by decide +kernel
  have cblock7_26 : scan CVerify7 26 1 = true := by decide +kernel
  have cblock7_27 : scan CVerify7 27 1 = true := by decide +kernel
  have cblock7_28 : scan CVerify7 28 1 = true := by decide +kernel
  have cblock7_29 : scan CVerify7 29 1 = true := by decide +kernel
  have cblock7_30 : scan CVerify7 30 1 = true := by decide +kernel
  have cblock7_31 : scan CVerify7 31 1 = true := by decide +kernel
  have cblock7_32 : scan CVerify7 32 1 = true := by decide +kernel
  have cblock7_33 : scan CVerify7 33 1 = true := by decide +kernel
  have cblock7_34 : scan CVerify7 34 1 = true := by decide +kernel
  have cblock7_35 : scan CVerify7 35 1 = true := by decide +kernel
  have cblock7_36 : scan CVerify7 36 1 = true := by decide +kernel
  have cblock7_37 : scan CVerify7 37 1 = true := by decide +kernel
  change scan CVerify7 0 38 = true
  exact scan_cat (m := 1) (n := 37) cblock7_0 (scan_cat (m := 1) (n := 36) cblock7_1 (scan_cat (m := 1) (n := 35) cblock7_2 (scan_cat (m := 1) (n := 34) cblock7_3 (scan_cat (m := 1) (n := 33) cblock7_4 (scan_cat (m := 1) (n := 32) cblock7_5 (scan_cat (m := 1) (n := 31) cblock7_6 (scan_cat (m := 1) (n := 30) cblock7_7 (scan_cat (m := 1) (n := 29) cblock7_8 (scan_cat (m := 1) (n := 28) cblock7_9 (scan_cat (m := 1) (n := 27) cblock7_10 (scan_cat (m := 1) (n := 26) cblock7_11 (scan_cat (m := 1) (n := 25) cblock7_12 (scan_cat (m := 1) (n := 24) cblock7_13 (scan_cat (m := 1) (n := 23) cblock7_14 (scan_cat (m := 1) (n := 22) cblock7_15 (scan_cat (m := 1) (n := 21) cblock7_16 (scan_cat (m := 1) (n := 20) cblock7_17 (scan_cat (m := 1) (n := 19) cblock7_18 (scan_cat (m := 1) (n := 18) cblock7_19 (scan_cat (m := 1) (n := 17) cblock7_20 (scan_cat (m := 1) (n := 16) cblock7_21 (scan_cat (m := 1) (n := 15) cblock7_22 (scan_cat (m := 1) (n := 14) cblock7_23 (scan_cat (m := 1) (n := 13) cblock7_24 (scan_cat (m := 1) (n := 12) cblock7_25 (scan_cat (m := 1) (n := 11) cblock7_26 (scan_cat (m := 1) (n := 10) cblock7_27 (scan_cat (m := 1) (n := 9) cblock7_28 (scan_cat (m := 1) (n := 8) cblock7_29 (scan_cat (m := 1) (n := 7) cblock7_30 (scan_cat (m := 1) (n := 6) cblock7_31 (scan_cat (m := 1) (n := 5) cblock7_32 (scan_cat (m := 1) (n := 4) cblock7_33 (scan_cat (m := 1) (n := 3) cblock7_34 (scan_cat (m := 1) (n := 2) cblock7_35 (scan_cat (m := 1) (n := 1) cblock7_36 (cblock7_37)))))))))))))))))))))))))))))))))))))

lemma ccover7 : ∀ A : Mat 7, Good A → ∃ i : Fin cr7.size, Reindex A (colex 7 cr7[i]) := by
  exact oct_cover_step cr6 cr7 cj7 (by decide +kernel) ccover6 cchecked7

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma cchecked8 : scan CVerify8 0 cr7.size = true := by
  have cblock8_0 : scan CVerify8 0 1 = true := by decide +kernel
  have cblock8_1 : scan CVerify8 1 1 = true := by decide +kernel
  have cblock8_2 : scan CVerify8 2 1 = true := by decide +kernel
  have cblock8_3 : scan CVerify8 3 1 = true := by decide +kernel
  have cblock8_4 : scan CVerify8 4 1 = true := by decide +kernel
  have cblock8_5 : scan CVerify8 5 1 = true := by decide +kernel
  have cblock8_6 : scan CVerify8 6 1 = true := by decide +kernel
  have cblock8_7 : scan CVerify8 7 1 = true := by decide +kernel
  have cblock8_8 : scan CVerify8 8 1 = true := by decide +kernel
  have cblock8_9 : scan CVerify8 9 1 = true := by decide +kernel
  have cblock8_10 : scan CVerify8 10 1 = true := by decide +kernel
  have cblock8_11 : scan CVerify8 11 1 = true := by decide +kernel
  have cblock8_12 : scan CVerify8 12 1 = true := by decide +kernel
  have cblock8_13 : scan CVerify8 13 1 = true := by decide +kernel
  have cblock8_14 : scan CVerify8 14 1 = true := by decide +kernel
  have cblock8_15 : scan CVerify8 15 1 = true := by decide +kernel
  have cblock8_16 : scan CVerify8 16 1 = true := by decide +kernel
  have cblock8_17 : scan CVerify8 17 1 = true := by decide +kernel
  have cblock8_18 : scan CVerify8 18 1 = true := by decide +kernel
  have cblock8_19 : scan CVerify8 19 1 = true := by decide +kernel
  have cblock8_20 : scan CVerify8 20 1 = true := by decide +kernel
  have cblock8_21 : scan CVerify8 21 1 = true := by decide +kernel
  have cblock8_22 : scan CVerify8 22 1 = true := by decide +kernel
  have cblock8_23 : scan CVerify8 23 1 = true := by decide +kernel
  have cblock8_24 : scan CVerify8 24 1 = true := by decide +kernel
  have cblock8_25 : scan CVerify8 25 1 = true := by decide +kernel
  have cblock8_26 : scan CVerify8 26 1 = true := by decide +kernel
  have cblock8_27 : scan CVerify8 27 1 = true := by decide +kernel
  have cblock8_28 : scan CVerify8 28 1 = true := by decide +kernel
  have cblock8_29 : scan CVerify8 29 1 = true := by decide +kernel
  have cblock8_30 : scan CVerify8 30 1 = true := by decide +kernel
  have cblock8_31 : scan CVerify8 31 1 = true := by decide +kernel
  have cblock8_32 : scan CVerify8 32 1 = true := by decide +kernel
  have cblock8_33 : scan CVerify8 33 1 = true := by decide +kernel
  have cblock8_34 : scan CVerify8 34 1 = true := by decide +kernel
  have cblock8_35 : scan CVerify8 35 1 = true := by decide +kernel
  have cblock8_36 : scan CVerify8 36 1 = true := by decide +kernel
  have cblock8_37 : scan CVerify8 37 1 = true := by decide +kernel
  have cblock8_38 : scan CVerify8 38 1 = true := by decide +kernel
  have cblock8_39 : scan CVerify8 39 1 = true := by decide +kernel
  have cblock8_40 : scan CVerify8 40 1 = true := by decide +kernel
  have cblock8_41 : scan CVerify8 41 1 = true := by decide +kernel
  have cblock8_42 : scan CVerify8 42 1 = true := by decide +kernel
  have cblock8_43 : scan CVerify8 43 1 = true := by decide +kernel
  have cblock8_44 : scan CVerify8 44 1 = true := by decide +kernel
  have cblock8_45 : scan CVerify8 45 1 = true := by decide +kernel
  have cblock8_46 : scan CVerify8 46 1 = true := by decide +kernel
  have cblock8_47 : scan CVerify8 47 1 = true := by decide +kernel
  have cblock8_48 : scan CVerify8 48 1 = true := by decide +kernel
  have cblock8_49 : scan CVerify8 49 1 = true := by decide +kernel
  have cblock8_50 : scan CVerify8 50 1 = true := by decide +kernel
  have cblock8_51 : scan CVerify8 51 1 = true := by decide +kernel
  have cblock8_52 : scan CVerify8 52 1 = true := by decide +kernel
  have cblock8_53 : scan CVerify8 53 1 = true := by decide +kernel
  have cblock8_54 : scan CVerify8 54 1 = true := by decide +kernel
  have cblock8_55 : scan CVerify8 55 1 = true := by decide +kernel
  have cblock8_56 : scan CVerify8 56 1 = true := by decide +kernel
  have cblock8_57 : scan CVerify8 57 1 = true := by decide +kernel
  have cblock8_58 : scan CVerify8 58 1 = true := by decide +kernel
  have cblock8_59 : scan CVerify8 59 1 = true := by decide +kernel
  have cblock8_60 : scan CVerify8 60 1 = true := by decide +kernel
  have cblock8_61 : scan CVerify8 61 1 = true := by decide +kernel
  have cblock8_62 : scan CVerify8 62 1 = true := by decide +kernel
  have cblock8_63 : scan CVerify8 63 1 = true := by decide +kernel
  have cblock8_64 : scan CVerify8 64 1 = true := by decide +kernel
  have cblock8_65 : scan CVerify8 65 1 = true := by decide +kernel
  have cblock8_66 : scan CVerify8 66 1 = true := by decide +kernel
  have cblock8_67 : scan CVerify8 67 1 = true := by decide +kernel
  have cblock8_68 : scan CVerify8 68 1 = true := by decide +kernel
  have cblock8_69 : scan CVerify8 69 1 = true := by decide +kernel
  have cblock8_70 : scan CVerify8 70 1 = true := by decide +kernel
  have cblock8_71 : scan CVerify8 71 1 = true := by decide +kernel
  have cblock8_72 : scan CVerify8 72 1 = true := by decide +kernel
  have cblock8_73 : scan CVerify8 73 1 = true := by decide +kernel
  have cblock8_74 : scan CVerify8 74 1 = true := by decide +kernel
  have cblock8_75 : scan CVerify8 75 1 = true := by decide +kernel
  have cblock8_76 : scan CVerify8 76 1 = true := by decide +kernel
  have cblock8_77 : scan CVerify8 77 1 = true := by decide +kernel
  have cblock8_78 : scan CVerify8 78 1 = true := by decide +kernel
  have cblock8_79 : scan CVerify8 79 1 = true := by decide +kernel
  have cblock8_80 : scan CVerify8 80 1 = true := by decide +kernel
  have cblock8_81 : scan CVerify8 81 1 = true := by decide +kernel
  have cblock8_82 : scan CVerify8 82 1 = true := by decide +kernel
  have cblock8_83 : scan CVerify8 83 1 = true := by decide +kernel
  have cblock8_84 : scan CVerify8 84 1 = true := by decide +kernel
  have cblock8_85 : scan CVerify8 85 1 = true := by decide +kernel
  have cblock8_86 : scan CVerify8 86 1 = true := by decide +kernel
  have cblock8_87 : scan CVerify8 87 1 = true := by decide +kernel
  have cblock8_88 : scan CVerify8 88 1 = true := by decide +kernel
  have cblock8_89 : scan CVerify8 89 1 = true := by decide +kernel
  have cblock8_90 : scan CVerify8 90 1 = true := by decide +kernel
  have cblock8_91 : scan CVerify8 91 1 = true := by decide +kernel
  have cblock8_92 : scan CVerify8 92 1 = true := by decide +kernel
  have cblock8_93 : scan CVerify8 93 1 = true := by decide +kernel
  have cblock8_94 : scan CVerify8 94 1 = true := by decide +kernel
  have cblock8_95 : scan CVerify8 95 1 = true := by decide +kernel
  have cblock8_96 : scan CVerify8 96 1 = true := by decide +kernel
  have cblock8_97 : scan CVerify8 97 1 = true := by decide +kernel
  have cblock8_98 : scan CVerify8 98 1 = true := by decide +kernel
  have cblock8_99 : scan CVerify8 99 1 = true := by decide +kernel
  have cblock8_100 : scan CVerify8 100 1 = true := by decide +kernel
  have cblock8_101 : scan CVerify8 101 1 = true := by decide +kernel
  have cblock8_102 : scan CVerify8 102 1 = true := by decide +kernel
  have cblock8_103 : scan CVerify8 103 1 = true := by decide +kernel
  have cblock8_104 : scan CVerify8 104 1 = true := by decide +kernel
  have cblock8_105 : scan CVerify8 105 1 = true := by decide +kernel
  have cblock8_106 : scan CVerify8 106 1 = true := by decide +kernel
  change scan CVerify8 0 107 = true
  exact scan_cat (m := 1) (n := 106) cblock8_0 (scan_cat (m := 1) (n := 105) cblock8_1 (scan_cat (m := 1) (n := 104) cblock8_2 (scan_cat (m := 1) (n := 103) cblock8_3 (scan_cat (m := 1) (n := 102) cblock8_4 (scan_cat (m := 1) (n := 101) cblock8_5 (scan_cat (m := 1) (n := 100) cblock8_6 (scan_cat (m := 1) (n := 99) cblock8_7 (scan_cat (m := 1) (n := 98) cblock8_8 (scan_cat (m := 1) (n := 97) cblock8_9 (scan_cat (m := 1) (n := 96) cblock8_10 (scan_cat (m := 1) (n := 95) cblock8_11 (scan_cat (m := 1) (n := 94) cblock8_12 (scan_cat (m := 1) (n := 93) cblock8_13 (scan_cat (m := 1) (n := 92) cblock8_14 (scan_cat (m := 1) (n := 91) cblock8_15 (scan_cat (m := 1) (n := 90) cblock8_16 (scan_cat (m := 1) (n := 89) cblock8_17 (scan_cat (m := 1) (n := 88) cblock8_18 (scan_cat (m := 1) (n := 87) cblock8_19 (scan_cat (m := 1) (n := 86) cblock8_20 (scan_cat (m := 1) (n := 85) cblock8_21 (scan_cat (m := 1) (n := 84) cblock8_22 (scan_cat (m := 1) (n := 83) cblock8_23 (scan_cat (m := 1) (n := 82) cblock8_24 (scan_cat (m := 1) (n := 81) cblock8_25 (scan_cat (m := 1) (n := 80) cblock8_26 (scan_cat (m := 1) (n := 79) cblock8_27 (scan_cat (m := 1) (n := 78) cblock8_28 (scan_cat (m := 1) (n := 77) cblock8_29 (scan_cat (m := 1) (n := 76) cblock8_30 (scan_cat (m := 1) (n := 75) cblock8_31 (scan_cat (m := 1) (n := 74) cblock8_32 (scan_cat (m := 1) (n := 73) cblock8_33 (scan_cat (m := 1) (n := 72) cblock8_34 (scan_cat (m := 1) (n := 71) cblock8_35 (scan_cat (m := 1) (n := 70) cblock8_36 (scan_cat (m := 1) (n := 69) cblock8_37 (scan_cat (m := 1) (n := 68) cblock8_38 (scan_cat (m := 1) (n := 67) cblock8_39 (scan_cat (m := 1) (n := 66) cblock8_40 (scan_cat (m := 1) (n := 65) cblock8_41 (scan_cat (m := 1) (n := 64) cblock8_42 (scan_cat (m := 1) (n := 63) cblock8_43 (scan_cat (m := 1) (n := 62) cblock8_44 (scan_cat (m := 1) (n := 61) cblock8_45 (scan_cat (m := 1) (n := 60) cblock8_46 (scan_cat (m := 1) (n := 59) cblock8_47 (scan_cat (m := 1) (n := 58) cblock8_48 (scan_cat (m := 1) (n := 57) cblock8_49 (scan_cat (m := 1) (n := 56) cblock8_50 (scan_cat (m := 1) (n := 55) cblock8_51 (scan_cat (m := 1) (n := 54) cblock8_52 (scan_cat (m := 1) (n := 53) cblock8_53 (scan_cat (m := 1) (n := 52) cblock8_54 (scan_cat (m := 1) (n := 51) cblock8_55 (scan_cat (m := 1) (n := 50) cblock8_56 (scan_cat (m := 1) (n := 49) cblock8_57 (scan_cat (m := 1) (n := 48) cblock8_58 (scan_cat (m := 1) (n := 47) cblock8_59 (scan_cat (m := 1) (n := 46) cblock8_60 (scan_cat (m := 1) (n := 45) cblock8_61 (scan_cat (m := 1) (n := 44) cblock8_62 (scan_cat (m := 1) (n := 43) cblock8_63 (scan_cat (m := 1) (n := 42) cblock8_64 (scan_cat (m := 1) (n := 41) cblock8_65 (scan_cat (m := 1) (n := 40) cblock8_66 (scan_cat (m := 1) (n := 39) cblock8_67 (scan_cat (m := 1) (n := 38) cblock8_68 (scan_cat (m := 1) (n := 37) cblock8_69 (scan_cat (m := 1) (n := 36) cblock8_70 (scan_cat (m := 1) (n := 35) cblock8_71 (scan_cat (m := 1) (n := 34) cblock8_72 (scan_cat (m := 1) (n := 33) cblock8_73 (scan_cat (m := 1) (n := 32) cblock8_74 (scan_cat (m := 1) (n := 31) cblock8_75 (scan_cat (m := 1) (n := 30) cblock8_76 (scan_cat (m := 1) (n := 29) cblock8_77 (scan_cat (m := 1) (n := 28) cblock8_78 (scan_cat (m := 1) (n := 27) cblock8_79 (scan_cat (m := 1) (n := 26) cblock8_80 (scan_cat (m := 1) (n := 25) cblock8_81 (scan_cat (m := 1) (n := 24) cblock8_82 (scan_cat (m := 1) (n := 23) cblock8_83 (scan_cat (m := 1) (n := 22) cblock8_84 (scan_cat (m := 1) (n := 21) cblock8_85 (scan_cat (m := 1) (n := 20) cblock8_86 (scan_cat (m := 1) (n := 19) cblock8_87 (scan_cat (m := 1) (n := 18) cblock8_88 (scan_cat (m := 1) (n := 17) cblock8_89 (scan_cat (m := 1) (n := 16) cblock8_90 (scan_cat (m := 1) (n := 15) cblock8_91 (scan_cat (m := 1) (n := 14) cblock8_92 (scan_cat (m := 1) (n := 13) cblock8_93 (scan_cat (m := 1) (n := 12) cblock8_94 (scan_cat (m := 1) (n := 11) cblock8_95 (scan_cat (m := 1) (n := 10) cblock8_96 (scan_cat (m := 1) (n := 9) cblock8_97 (scan_cat (m := 1) (n := 8) cblock8_98 (scan_cat (m := 1) (n := 7) cblock8_99 (scan_cat (m := 1) (n := 6) cblock8_100 (scan_cat (m := 1) (n := 5) cblock8_101 (scan_cat (m := 1) (n := 4) cblock8_102 (scan_cat (m := 1) (n := 3) cblock8_103 (scan_cat (m := 1) (n := 2) cblock8_104 (scan_cat (m := 1) (n := 1) cblock8_105 (cblock8_106))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

lemma ccover8 : ∀ A : Mat 8, Good A → ∃ i : Fin cr8.size, Reindex A (colex 8 cr8[i]) := by
  exact oct_cover_step cr7 cr8 cj8 (by decide +kernel) ccover7 cchecked8

end E23Certificate

/- Splitting extensions over admissible masks. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def useMasks (js : Array ℕ) (i : ℕ) : List ℕ :=
  (List.range 64).filter fun a => valid (jumpAt 7 js i a)

def nextMask (j b : ℕ) (e : Bool) : ℕ :=
  let v (k : ℕ) := if k = 6 then e.toNat else (b / 2^k) % 2
  let w (k : ℕ) := v ((j / 2^(4*k)) % 16 % 7)
  w 0 + 2*w 1 + 4*w 2 + 8*w 3 + 16*w 4 + 32*w 5 + 64*w 6

lemma nextMask_eq (j b : ℕ) (e : Bool) :
    nextMask j b e = traceCode (fun u : Fin 7 =>
      Fin.lastCases e (fun i : Fin 6 => fastBit b i) (imageAt (n := 7) j u)) := by
  let v (k : ℕ) := if k = 6 then e.toNat else (b / 2^k) % 2
  have bit (a : ℕ) : (fastBit b a).toNat = b / 2^a % 2 := by
    unfold fastBit
    by_cases h : b / 2^a % 2 = 1 <;> simp [h]
    omega
  have hv (i : Fin 7) :
      (Fin.lastCases (motive := fun _ => Bool) e (fun i : Fin 6 => fastBit b i) i).toNat =
        v i.val := by
    refine Fin.lastCases ?_ (fun u => ?_) i
    · rfl
    · have h : u.val ≠ 6 := by omega
      simp [v,h,bit]
  have code (s : Fin 7 → Bool) : traceCode s =
      (s 0).toNat + 2*(s 1).toNat + 4*(s 2).toNat + 8*(s 3).toNat +
      16*(s 4).toNat + 32*(s 5).toNat + 64*(s 6).toNat := by
    change (((((((0*2 + (if s 6 then 1 else 0))*2 + (if s 5 then 1 else 0))*2 +
      (if s 4 then 1 else 0))*2 + (if s 3 then 1 else 0))*2 + (if s 2 then 1 else 0))*2 +
      (if s 1 then 1 else 0))*2 + (if s 0 then 1 else 0)) = _
    have hb (x : Bool) : (if x then (1:ℕ) else 0) = x.toNat := by cases x <;> rfl
    simp only [hb]
    ring
  rw [code]
  simp only [hv]
  rfl

def octType (js ks : Array ℕ) (i a b : ℕ) (e : Bool) : ℕ :=
  let j := jumpAt 7 js i a
  targetAt 8 (jumpAt 8 ks (targetAt 7 j) (nextMask j b e))

def options (a b : ℕ) : List Bool :=
  if a &&& b = 0 then [false,true] else [false]

lemma valid_overlap {a b : ℕ} (ha : a < 64) (_hb : b < 64) :
    (a &&& b = 0) ↔ ∀ i : Fin 6, ¬ (fastBit a i = true ∧ fastBit b i = true) := by
  constructor
  · intro h i
    have hh := congrArg (fun x : ℕ => x.testBit i.val) h
    change (a &&& b).testBit i = (0:ℕ).testBit i at hh
    simp [Nat.testBit_and] at hh
    simp [fastBit_eq]
    exact hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 6
    · have ht := h ⟨i,hi⟩
      simp [fastBit_eq] at ht
      simp
      grind
    · have ht : a < 2 ^ i := ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 6 ≤ i))
      simp [Nat.testBit_eq_false_of_lt ht]

end E23Certificate

/- Attach the contribution of each extension to its eight-vertex graph. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def foldPack {α : Type} (f : α → ℤ × ℕ) : List α → ℤ × ℕ
  | [] => (0,0)
  | a :: l => packAdd (f a) (foldPack f l)

lemma pack_flatMap {α : Type} (bits : ℕ) (f : α → List (ℕ × ℤ)) (l : List α) :
    pack bits (l.flatMap f) = foldPack (fun a => pack bits (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,pack_append,ih]; rfl

def sqDigit (z a : ℕ) : ℤ := ((z / 2^(11*a) % 2048 : ℕ) : ℤ) - 1024

end E23Certificate

/- Two consecutive verified extensions identify a labeled pair of traces. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def Jumps (n : ℕ) (ar arr js : Array ℕ) : Prop :=
  ∀ (i : Fin ar.size) (s : ℕ), s < 2 ^ n →
    let j := jumpAt (n+1) js i.val s
    (valid j = true ↔ independenceTest (colex n ar[i]) (fun u => fastBit s u) = true) ∧
    (valid j = true → (targetAt (n+1) j < arr.size ∧ injTest (imageAt (n := n+1) j) = true ∧
      checkUpper (n+1) (appendCode n ar[i] s) arr[targetAt (n+1) j]! (imageAt j) = true))

lemma independent_iff {n : ℕ} (R : Mat n) (s : Fin n → Bool) :
    independenceTest R s = true ↔ ∀ i j, s i = true → s j = true → R i j = false := by
  simp only [independenceTest, List.all_eq_true, List.mem_finRange, forall_const]
  grind

lemma pattern_legal (R : Mat 6) {a b : ℕ} (ha : a < 64) (hb : b < 64) {e : Bool}
    (h : Good (pattern R a b e)) :
    independenceTest R (fun i => fastBit a i) = true ∧
    independenceTest R (fun i => fastBit b i) = true ∧ (e = true → a &&& b = 0) := by
  have h₇ := good_on h (Fin.castSucc : Fin 7 → Fin 8)
  have he : on (pattern R a b e) Fin.castSucc = newVertex R (fun i => fastBit a i) := by
    funext i j
    simp [pattern,on]
  rw [he] at h₇
  have ho := (independent_iff _ _).mp (independence_of_good h)
  refine ⟨independence_of_good h₇,(independent_iff _ _).mpr ?_, fun ee => (valid_overlap ha hb).mpr ?_⟩
  · intro i j hi hj
    simpa using ho i.castSucc j.castSucc (by simpa using hi) (by simpa using hj)
  · intro i hi
    have hu := ho i.castSucc (Fin.last 6) (by simpa using hi.2) (by rw [Fin.lastCases_last]; exact ee)
    rw [newVertex_org_last] at hu
    exact Bool.noConfusion (hi.1.symm.trans hu)

lemma next_independent (R : Mat 6) {a b : ℕ} (ha : a < 64) (hb : b < 64) {e : Bool}
    (h : independenceTest R (fun i => fastBit b i) = true)
    (he : e = true → a &&& b = 0) :
    independenceTest (newVertex R (fun i => fastBit a i))
      (Fin.lastCases e (fun i => fastBit b i)) = true := by
  have hv := (independent_iff _ _).mp h
  have hm (i : Fin 6) (u : e = true) (v : fastBit b i = true) : fastBit a i = false := by
    have ht := (valid_overlap ha hb).mp (he u) i
    grind
  apply (independent_iff _ _).mpr
  intro i j
  refine Fin.lastCases ?_ (fun u => ?_) i <;> refine Fin.lastCases ?_ (fun w => ?_) j
  · simp only [newVertex_last_last, implies_true]
  · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, newVertex_last_org]
    exact hm _
  · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, newVertex_org_last]
    exact fun a b => hm _ b a
  · simp only [Fin.lastCases_castSucc, newVertex_org_org]
    exact hv _ _

lemma on_freezeLast {n : ℕ} (R : Mat n) (s : Fin n → Bool) (p : Equiv.Perm (Fin n)) :
    on (newVertex R s) (freezeLast p) = newVertex (on R p) (s ∘ p) := by
  funext i j
  refine Fin.lastCases ?_ (fun u => ?_) i <;> refine Fin.lastCases ?_ (fun w => ?_) j <;>
    simp [on,freezeLast]

lemma jump_apply {n : ℕ} {ar arr js : Array ℕ} (ch : Jumps n ar arr js)
    (i : Fin ar.size) (hr : ar[i] < 2^(tri n)) (s : Fin n → Bool)
    (hi : independenceTest (colex n ar[i]) s = true) :
    let j := jumpAt (n+1) js i.val (traceCode s)
    targetAt (n+1) j < arr.size ∧ Function.Injective (imageAt (n := n+1) j) ∧
      on (newVertex (colex n ar[i]) s) (imageAt j) = colex (n+1) arr[targetAt (n+1) j]! := by
  have h := ch i (traceCode s) (traceCode_lt s)
  have hp : (fun u : Fin n => fastBit (traceCode s) u) = s :=
    funext fun u => (fastBit_eq _ _).trans (traceCode_testBit s u)
  dsimp only at h
  rw [hp] at h
  obtain ⟨ht,hf,he⟩ := h.2 (h.1.mpr hi)
  have he' := checkUpper_sound he
  rw [read_append hr, hp] at he'
  exact ⟨ht, injTest_sound hf, he'⟩
lemma sixBound : ∀ i : Fin cr6.size, cr6[i] < 2^(tri 6) := by decide +kernel

lemma type_sound {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (i : Fin cr6.size) {a b : ℕ} (ha : a < 64) (hb : b < 64) (e : Bool)
    (ia : valid (jumpAt 7 js i a) = true) (ib : valid (jumpAt 7 js i b) = true)
    (he : e = true → a &&& b = 0) :
    let k := octType js ks i a b e
    k < arr.size ∧ Reindex (pattern (colex 6 cr6[i]) a b e) (colex 8 arr[k]!) := by
  let R := colex 6 cr6[i]
  let S := newVertex R (fun u => fastBit a u)
  let t : Fin 7 → Bool := Fin.lastCases e (fun i => fastBit b i)
  let j := jumpAt 7 js i a
  have hr : ∀ i : Fin cr6.size, cr6[i] < 2^(tri 6) := sixBound
  have hd := jump_apply h₇ i (hr i) _ ((h₇ i a ha).1.mp ia)
  dsimp only at hd
  rw [traceCode_fastBit (n := 6) ha] at hd
  let p := Equiv.ofBijective (imageAt (n := 7) j)
    ⟨hd.2.1,Finite.surjective_of_injective hd.2.1⟩
  let k : Fin ar.size := ⟨targetAt 7 j,hd.1⟩
  have hx : on S p = colex 7 ar[k] := hd.2.2.trans
    (congrArg (colex 7) (getElem!_pos ar _ hd.1))
  have hg : independenceTest S t = true := next_independent R ha hb ((h₇ i b hb).1.mp ib) he
  have hw : independenceTest (colex 7 ar[k]) (t ∘ p) = true := by
    rw [← hx,independent_iff]
    exact fun u v => (independent_iff _ _).mp hg (p u) (p v)
  have hd' := jump_apply h₈ k (bound k) (t ∘ p) hw
  have hs : Reindex (pattern R a b e) (newVertex (colex 7 ar[k]) (t ∘ p)) :=
    ⟨freezeLast p, (on_freezeLast S t p).trans (by rw [hx])⟩
  let l := jumpAt 8 ks k.val (traceCode (t ∘ p))
  let q := Equiv.ofBijective (imageAt (n := 8) l)
    ⟨hd'.2.1,Finite.surjective_of_injective hd'.2.1⟩
  have hty : octType js ks i a b e = targetAt 8 l := by
    unfold octType
    dsimp only
    rw [nextMask_eq]
    rfl
  dsimp only
  rw [hty]
  exact ⟨hd'.1,reindex_trans hs ⟨q,hd'.2.2⟩⟩

end E23Certificate

/- The sum of the weights against induced copy counts is nonnegative
under the assumption that all cuts fail. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

abbrev Bundle (gate : ℤ → Prop) := Fin cr6.size × List (ℕ × Rule gate)

def evalCounts {α : Type} (f : α → ℤ) (L : List α) : ℤ := (L.map f).sum

lemma eval_flatMap {α β : Type} (f : β → ℤ) (g : α → List β) (L : List α) :
    evalCounts f (L.flatMap g) = evalCounts (fun a => evalCounts f (g a)) L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [evalCounts] at ih ⊢; exact ih

lemma eval_masks (js : Array ℕ) (i : ℕ) (f : ℕ → ℤ)
    (h : ∀ a, a < 64 → valid (jumpAt 7 js i a) ≠ true → f a = 0) :
    evalCounts f (useMasks js i) = ∑ a ∈ range 64, f a := by
  unfold evalCounts useMasks
  rw [← List.sum_toFinset f (List.nodup_range.filter _)]
  apply sum_subset
  · intro a ha
    simpa only [List.mem_toFinset,List.mem_filter,List.mem_range,mem_range] using
      (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
  · intro a ha hm
    exact h a (mem_range.mp ha) fun e =>
      hm (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp ha),e⟩))

lemma eval_masks_eq (js : Array ℕ) (i : ℕ) (f g : ℕ → ℤ)
    (eq : ∀ a, a < 64 → valid (jumpAt 7 js i a) = true → f a = g a)
    (z : ∀ a, a < 64 → valid (jumpAt 7 js i a) ≠ true → g a = 0) :
    evalCounts f (useMasks js i) = ∑ a ∈ range 64, g a := by
  rw [← eval_masks js i g z]
  apply congrArg List.sum
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨u,v⟩ := List.mem_filter.mp ha
  exact eq a (List.mem_range.mp u) v

lemma eval_options (a b : ℕ) (f g : Bool → ℤ)
    (eq : ∀ e, (e = true → a &&& b = 0) → f e = g e)
    (z : a &&& b ≠ 0 → g true = 0) :
    evalCounts f (options a b) = ∑ e, g e := by
  have hf := eq false (by simp)
  by_cases hab : a &&& b = 0
  · simp [evalCounts,options,hab,hf,eq true (fun _ => hab),add_comm]
  · simp [evalCounts,options,hab,hf,z hab]

noncomputable def freq (G : SimpleGraph (Fin 25)) (arr : Array ℕ) (k : ℕ) : ℤ :=
  if k < arr.size then copies G (colex 8 arr[k]!) else 0

lemma weighted_nonneg (G : SimpleGraph (Fin 25)) (high : gate (edges G))
    (no : ∀ c, 52 ≤ loss G c) (R : Mat 6) (rs : List (ℕ × Rule gate)) :
    0 ≤ ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      tally R a b e rs * copies G (pattern R a b e) := by
  induction rs with
  | nil => simp [tally]
  | cons q qs ih =>
    obtain ⟨w,r⟩ := q
    have st := mul_nonneg (Int.natCast_nonneg w)
      (sum_extensions G (by simp) high no R r)
    simp only [tally,add_mul,mul_assoc,sum_add_distrib]
    apply add_nonneg _ ih
    simp only [mul_sum] at st
    refine le_trans st (le_of_eq ?_)
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun e _ => ?_
    rw [quickScore_eq (mem_range.mp ha) (mem_range.mp hb)]

end E23Certificate

/- Expand a square of an ordered pair sum according to how many of the
two indices are repeated in the second pair. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open Finset

lemma double_nonneg {V : Type} [DecidableEq V] (S : Finset V) (size : S.card = 21)
    (Z : V → V → ℤ) (sym : ∀ a b, Z a b = Z b a) :
    0 ≤ ∑ a ∈ S, ∑ b ∈ S.erase a, ∑ x ∈ (S.erase a).erase b,
      ∑ y ∈ ((S.erase a).erase b).erase x,
        Z a b * (342 * Z x y + 38 * (Z a x + Z b x) + 2 * Z a b) := by
  let F (T : Finset V) := ∑ x ∈ T, ∑ y ∈ T.erase x, Z x y
  have remove (T : Finset V) (a : V) (ha : a ∈ T) :
      F T = F (T.erase a) + 2 * ∑ x ∈ T.erase a, Z a x := by
    have split (x : V) (hx : x ∈ T.erase a) :
        (∑ y ∈ T.erase x, Z x y) = (∑ y ∈ (T.erase a).erase x, Z x y) + Z a x := by
      rw [erase_right_comm, sym a x]
      exact (sum_erase_add _ _ (mem_erase.mpr ⟨(mem_erase.mp hx).1.symm, ha⟩)).symm
    unfold F
    rw [← sum_erase_add T _ ha, sum_congr rfl split, sum_add_distrib]
    ring
  refine le_trans (show 0 ≤ F S * (342 * F S) by
    rw [← mul_assoc, mul_comm (F S) 342, mul_assoc]
    exact mul_nonneg (by decide) (mul_self_nonneg _)) (le_of_eq ?_)
  rw [show F S = ∑ a ∈ S, ∑ b ∈ S.erase a, Z a b from rfl, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b hb => ?_
  let U := (S.erase a).erase b
  have hu : U.card = 19 := by
    rw [show U = (S.erase a).erase b from rfl, card_erase_of_mem hb, card_erase_of_mem ha, size]
  simp only [← mul_sum]
  apply congrArg (Z a b * ·)
  change 342 * F S = _
  rw [remove S a ha, remove _ b hb, ← sum_erase_add _ (Z a) hb]
  simp only [sum_add_distrib, ← mul_sum]
  rw [outside_const U hu (Z a), outside_const U hu (Z b),
    outside_const U hu (fun _ => Z a b), sum_const, hu, nsmul_eq_mul, Nat.cast_ofNat]
  unfold F
  ring

end E23Certificate

/- A square of a rooted pair sum, including overlapping ordered pairs. -/

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical BigOperators
open Finset

def pat4 (R : Mat 4) (a b : ℕ) (e : Bool) : Mat 6 :=
  newVertex (newVertex R (fun i => fastBit a i)) (Fin.lastCases e (fun i => fastBit b i))

def doubleScore (Z : ℕ → ℕ → Bool → ℤ) (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) : ℤ :=
  Z a b e * (342 * Z (x%16) (y%16) h + 38 * (Z a (x%16) (fastBit x 4) +
    Z b (x%16) (fastBit x 5)) + 2 * Z a b e)

lemma fourBits {a b : ℕ} (ha : a < 16) (hb : b < 16)
    (h : ∀ i : Fin 4, fastBit a i = fastBit b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 4
  · simpa only [fastBit_eq] using h ⟨i,hi⟩
  have pow : 16 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (ha.trans_le pow), Nat.testBit_lt_two_pow (hb.trans_le pow)]

lemma pat4_injective {R S : Mat 4} {a b c d : ℕ} {e f : Bool}
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16)
    (h : pat4 R a b e = pat4 S c d f) :
    R = S ∧ a = c ∧ b = d ∧ e = f := by
  have get (i j) := congrFun (congrFun h i) j
  refine ⟨?_, fourBits ha hc ?_, fourBits hb hd ?_, ?_⟩
  · funext i j
    simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc j.castSucc.castSucc
  · intro i
    simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc (Fin.last 4).castSucc
  · intro i
    simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get i.castSucc.castSucc (Fin.last 5)
  · simpa only [pat4, newVertex_org_org, newVertex_org_last, Fin.lastCases_castSucc, Fin.lastCases_last] using get (Fin.last 4).castSucc (Fin.last 5)

lemma sample_pat4 {V : Type} (G : SimpleGraph V) (p : Fin 4 → V) (u v : V) :
    sample G (Fin.append p ![u,v]) =
      pat4 (sample G p) (traceCode (fun i => decide (G.Adj (p i) u)))
        (traceCode (fun i => decide (G.Adj (p i) v))) (decide (G.Adj u v)) := by
  have pair : ![u,v] = (Fin.snoc (Fin.cons u Fin.elim0) v : Fin 2 → V) := by
    funext i
    fin_cases i <;> rfl
  rw [pair, Fin.append_snoc, ← Fin.snoc_eq_append, sample_snoc, sample_snoc]
  unfold pat4
  simp only [fastBit_eq, traceCode_testBit]
  congr 1
  funext i
  induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma pickPattern {m k n : ℕ} (T : Mat k → ℕ → ℕ → Bool → Mat n)
    (inj : ∀ {R S : Mat k} {a b c d : ℕ} {e f : Bool},
      a < m → b < m → c < m → d < m → T R a b e = T S c d f →
      R = S ∧ a = c ∧ b = d ∧ e = f)
    (R S : Mat k) (c d : ℕ) (f : Bool) (hc : c < m) (hd : d < m)
    (z : ℕ → ℕ → Bool → ℤ) :
    (∑ a ∈ range m, ∑ b ∈ range m, ∑ e : Bool,
      if T S c d f = T R a b e then z a b e else 0) =
      if S = R then z c d f else 0 := by
  rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
  · rw [sum_eq_single_of_mem d (mem_range.mpr hd)]
    · rw [sum_eq_single_of_mem f (mem_univ f)]
      · by_cases eq : S = R
        · subst S; simp
        · rw [if_neg eq, if_neg (fun h => eq (inj hc hd hc hd h).1)]
      · intro e _ ne
        exact if_neg (fun h => ne (inj hc hd hc hd h).2.2.2.symm)
    · intro b hb ne
      refine sum_eq_zero fun e _ => if_neg ?_
      exact fun h => ne (inj hc hd hc (mem_range.mp hb) h).2.2.1.symm
  · intro a ha ne
    refine sum_eq_zero fun b hb => sum_eq_zero fun e _ => if_neg ?_
    exact fun h => ne (inj hc hd (mem_range.mp ha) (mem_range.mp hb) h).2.1.symm

lemma octOutside (p : Fin 4 → Fin 25) (u v : Fin 25) :
    univ \ univ.image (Fin.append p ![u,v]) = ((univ \ univ.image p).erase u).erase v := by
  ext i
  simp only [mem_sdiff,mem_erase,mem_image,mem_univ,true_and,not_exists]
  rw [Fin.forall_fin_add (m := 4) (n := 2)]
  simp only [Fin.forall_fin_two, Fin.append_left, Fin.append_right,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← ne_eq, ne_comm]
  tauto

noncomputable def octTrace (G : SimpleGraph (Fin 25)) {k : ℕ} (p : Fin k → Fin 25)
    (u : Fin 25) : ℕ := traceCode (fun i => decide (G.Adj (p i) u))

lemma octTrace_pair (G : SimpleGraph (Fin 25)) (p : Fin 4 → Fin 25) (u v w : Fin 25) :
    octTrace G (Fin.append p ![u,v]) w % 16 = octTrace G p w ∧
    fastBit (octTrace G (Fin.append p ![u,v]) w) 4 = decide (G.Adj u w) ∧
    fastBit (octTrace G (Fin.append p ![u,v]) w) 5 = decide (G.Adj v w) := by
  let a := fun i => decide (G.Adj (Fin.append p ![u,v] i) w)
  let b := fun i => decide (G.Adj (p i) w)
  have last (i : Fin 2) : fastBit (traceCode a) (Fin.natAdd 4 i).val =
      decide (G.Adj (![u,v] i) w) := by
    rw [fastBit_eq, traceCode_testBit]
    simp only [a, Fin.append_right]
  refine ⟨?_, last 0, last 1⟩
  apply Nat.eq_of_testBit_eq
  intro i
  change (traceCode a % 2^4).testBit i = (traceCode b).testBit i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < 4
  · have eq := traceCode_testBit a (Fin.castAdd 2 ⟨i,hi⟩)
    simp only [a, Fin.append_left] at eq
    simp only [decide_eq_true hi, Bool.true_and]
    exact eq.trans (traceCode_testBit b ⟨i,hi⟩).symm
  · have small := (traceCode_lt b).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 4 ≤ i by omega))
    simp [hi,Nat.testBit_lt_two_pow small]

lemma double_sum (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (sym : ∀ a b e, Z a b e = Z b a e) :
    0 ≤ ∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool,
      ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
        doubleScore Z a b e x y h * copies G (pattern (pat4 R a b e) x y h) := by
  simp only [sum_copies_mul,
    sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset (Fin 8 → Fin 25)).filter Function.Injective),
    sum_comm (s := range 64) (t := (univ : Finset (Fin 8 → Fin 25)).filter Function.Injective),
    sum_comm (s := range 16) (t := (univ : Finset (Fin 8 → Fin 25)).filter Function.Injective)]
  rw [sum_append_distinct (k := 6), sum_append_distinct (k := 4)]
  refine sum_nonneg fun p hp => ?_
  let g (u v : Fin 25) := Z (octTrace G p u) (octTrace G p v) (decide (G.Adj u v))
  have gs (u v) : g u v = g v u := by
    unfold g
    rw [SimpleGraph.adj_comm, sym]
  have size : (univ \ univ.image p).card = 21 := by
    rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ (mem_filter.mp hp).2,
      card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  have cell (u v w z : Fin 25) :
      (∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool,
        ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
          if sample G (Fin.append (Fin.append p ![u,v]) ![w,z]) = pattern (pat4 R a b e) x y h
          then doubleScore Z a b e x y h else 0) =
      if sample G p = R then
        g u v * (342 * g w z + 38 * (g u w + g v w) + 2 * g u v) else 0 := by
    let q : Fin 6 → Fin 25 := Fin.append p ![u,v]
    rw [sample_pattern]
    have first (a b e) := pickPattern pattern pattern_injective (pat4 R a b e) (sample G q)
      (octTrace G q w) (octTrace G q z) (decide (G.Adj w z))
      (traceCode_lt _) (traceCode_lt _) (doubleScore Z a b e)
    simp only [octTrace, q] at first
    conv_lhs =>
      arg 2; ext a; arg 2; ext b; arg 2; ext e
      erw [first a b e]
    rw [sample_pat4]
    have second := pickPattern pat4 pat4_injective R (sample G p) (octTrace G p u)
      (octTrace G p v) (decide (G.Adj u v)) (traceCode_lt _) (traceCode_lt _)
      (fun a b e => doubleScore Z a b e (octTrace G q w) (octTrace G q z) (decide (G.Adj w z)))
    unfold octTrace q at second
    erw [second]
    obtain ⟨hw, hu, hv⟩ := octTrace_pair G p u v w
    have hz := (octTrace_pair G p u v z).1
    unfold octTrace at hw hu hv hz
    simp only [doubleScore, hw, hu, hv, hz, g, octTrace]
  simp_rw [octOutside, cell]
  by_cases eq : sample G p = R
  · simp only [if_pos eq]
    exact double_nonneg _ size g gs
  · simp [eq]

end E23Certificate

/- Permute the six labeled roots while keeping both outside vertices fixed. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open Finset

def reorder (p : Fin 6 → Fin 6) (a : ℕ) := traceCode (fun i => fastBit a (p i))

lemma reorder_bits (p : Fin 6 → Fin 6) (a : ℕ) (i : Fin 6) :
    fastBit (reorder p a) i = fastBit a (p i) :=
  (fastBit_eq _ _).trans (traceCode_testBit _ i)

lemma reorder_inv (p : Equiv.Perm (Fin 6)) {a : ℕ} (ha : a < 64) :
    reorder p.symm (reorder p a) = a := by
  rw [reorder]
  simp only [reorder_bits, Equiv.apply_symm_apply]
  exact traceCode_fastBit (n := 6) ha

lemma reorder_sum (p : Equiv.Perm (Fin 6)) (f : ℕ → ℤ) :
    ∑ a ∈ range 64, f a = ∑ a ∈ range 64, f (reorder p a) := by
  symm
  apply sum_bij' (fun a _ => reorder p a) (fun a _ => reorder p.symm a)
  · exact fun _ _ => mem_range.mpr (traceCode_lt (n := 6) _)
  · exact fun _ _ => mem_range.mpr (traceCode_lt (n := 6) _)
  · exact fun _ h => reorder_inv p (mem_range.mp h)
  · exact fun _ h => reorder_inv p.symm (mem_range.mp h)
  · exact fun _ _ => rfl

lemma pattern_on (p : Equiv.Perm (Fin 6)) (R : Mat 6) (x y : ℕ) (h : Bool) :
    on (pattern R x y h) (freezeLast (freezeLast p)) =
      pattern (on R p) (reorder p x) (reorder p y) h := by
  unfold pattern
  rw [on_freezeLast, on_freezeLast]
  simp only [reorder_bits]
  apply congrArg (newVertex _)
  funext i
  refine Fin.lastCases ?_ (fun u => ?_) i <;>
    simp only [Function.comp_apply, freezeLast, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma change_root (G : SimpleGraph (Fin 25)) (p : Equiv.Perm (Fin 6)) (R : Mat 6)
    (f : ℕ → ℕ → Bool → ℤ) :
    (∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
      f x y h * copies G (pattern (on R p) x y h)) =
    ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
      f (reorder p x) (reorder p y) h * copies G (pattern R x y h) := by
  rw [reorder_sum p]
  refine sum_congr rfl fun x _ => ?_
  rw [reorder_sum p]
  refine sum_congr rfl fun y _ => sum_congr rfl fun h _ => ?_
  rw [copies_reindex G (show Reindex (pattern R x y h) _ from
    ⟨freezeLast (freezeLast p), pattern_on p R x y h⟩)]

def shuffle (j a : ℕ) : ℕ :=
  let w (k : ℕ) := (a / 2^((j / 2^(4*k)) % 16 % 6)) % 2
  w 0 + 2*w 1 + 4*w 2 + 8*w 3 + 16*w 4 + 32*w 5

lemma reorder_fast (j a : ℕ) : reorder (imageAt (n := 6) j) a = shuffle j a := by
  have bit (b : ℕ) : (fastBit a b).toNat = a / 2^b % 2 := by
    unfold fastBit
    by_cases h : a / 2^b % 2 = 1 <;> simp [h]
    omega
  have code (s : Fin 6 → Bool) : traceCode s =
      (s 0).toNat + 2*(s 1).toNat + 4*(s 2).toNat + 8*(s 3).toNat +
      16*(s 4).toNat + 32*(s 5).toNat := by
    change ((((((0*2 + (if s 5 then 1 else 0))*2 + (if s 4 then 1 else 0))*2 +
      (if s 3 then 1 else 0))*2 + (if s 2 then 1 else 0))*2 +
      (if s 1 then 1 else 0))*2 + (if s 0 then 1 else 0)) = _
    have hb (x : Bool) : (if x then (1:ℕ) else 0) = x.toNat := by cases x <;> rfl
    simp only [hb]
    ring
  simp only [reorder, code, bit]
  rfl

end E23Certificate

/- Exchange the two vertices added to a four-vertex root. This lets us
evaluate one contribution for each unordered pair of traces. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open Finset

def orient (a b : ℕ) : ℤ := if a < b then 2 else if a = b then 1 else 0

lemma orient_sum (S : Finset ℕ) (L : ℕ → ℕ → ℤ) (sym : ∀ a b, L a b = L b a) :
    (∑ a ∈ S, ∑ b ∈ S, orient a b * L a b) = ∑ a ∈ S, ∑ b ∈ S, L a b := by
  have pair (a b : ℕ) :
      orient a b * L a b + orient b a * L b a = 2 * L a b := by
    rw [sym b a, ← add_mul]
    have h : orient a b + orient b a = 2 := by unfold orient; split_ifs <;> omega
    rw [h]
  have h := sum_congr (s₁ := S) rfl (fun a _ => sum_congr (s₁ := S) rfl (fun b _ => pair a b))
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [sum_comm (f := fun a b => orient b a * L b a)] at h
  omega

def swap45 : Equiv.Perm (Fin 6) := Equiv.swap 4 5

lemma swap45_pat4 (R : Mat 4) (a b : ℕ) (e : Bool) :
    on (pat4 R a b e) swap45 = pat4 R b a e := by
  have fix (k : Fin 4) : swap45 k.castSucc.castSucc = k.castSucc.castSucc := by
    fin_cases k <;> rfl
  have x : swap45 (Fin.last 5) = (Fin.last 4).castSucc := rfl
  have y : swap45 (Fin.last 4).castSucc = Fin.last 5 := rfl
  funext i j
  refine Fin.lastCases ?_ (fun u => Fin.lastCases ?_ (fun i => ?_) u) i <;>
    refine Fin.lastCases ?_ (fun v => Fin.lastCases ?_ (fun j => ?_) v) j <;>
    simp only [on, x, y, fix, pat4, newVertex_org_org, newVertex_org_last,
      newVertex_last_org, newVertex_last_last, Fin.lastCases_castSucc, Fin.lastCases_last]

lemma swap45_low (x : ℕ) : reorder swap45 x % 16 = x % 16 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (reorder swap45 x % 2^4).testBit i = (x % 2^4).testBit i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 4
  · have fix (k : Fin 4) : swap45 k.castSucc.castSucc = k.castSucc.castSucc := by
      fin_cases k <;> rfl
    have eq := reorder_bits swap45 x (⟨i,hi⟩ : Fin 4).castSucc.castSucc
    rw [fix, fastBit_eq, fastBit_eq] at eq
    exact congrArg (fun z => decide (i < 4) && z) eq
  · simp [hi]

lemma double_swap (Z : ℕ → ℕ → Bool → ℤ) (sym : ∀ a b e, Z a b e = Z b a e)
    (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) :
    doubleScore Z a b e (reorder swap45 x) (reorder swap45 y) h =
    doubleScore Z b a e x y h := by
  have s4 : fastBit (reorder swap45 x) 4 = fastBit x 5 := reorder_bits swap45 x 4
  have s5 : fastBit (reorder swap45 x) 5 = fastBit x 4 := reorder_bits swap45 x 5
  unfold doubleScore
  rw [swap45_low, swap45_low, s4, s5, sym a b e, add_comm (Z a (x % 16) _)]

lemma double_half (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (sym : ∀ a b e, Z a b e = Z b a e) :
    0 ≤ ∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool,
      ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
        (orient a b * doubleScore Z a b e x y h) * copies G (pattern (pat4 R a b e) x y h) := by
  let L (a b : ℕ) := ∑ e : Bool, ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
    doubleScore Z a b e x y h * copies G (pattern (pat4 R a b e) x y h)
  have flip (a b : ℕ) : L a b = L b a := by
    refine sum_congr rfl fun e _ => ?_
    have eq := change_root G swap45 (pat4 R b a e) (doubleScore Z a b e)
    simp only [swap45_pat4, double_swap Z sym] at eq
    exact eq
  simp only [mul_assoc, ← mul_sum]
  rw [orient_sum (range 16) L flip]
  exact double_sum G R Z sym

end E23Certificate

/- Form the Gram matrix using one signed positional encoding per input vector.
Bounding the total weight ensures that its offset entries never carry. -/

namespace E23Certificate
variable {gate : ℤ → Prop}

abbrev ScaleData := List (ℕ × ℕ)

def vecWidth : ℕ := 12
def gramWidth : ℕ := 64
def vecCap : ℕ := 2 ^ (vecWidth-1)
def gramOffset : ℕ := 2 ^ (gramWidth-1)
def gramBase : ℕ := 2 ^ gramWidth

def vecEntry (u i : ℕ) : ℤ :=
  ((u / 2^(vecWidth*i) % (2*vecCap) : ℕ) : ℤ) - vecCap

def index4 (codes a b : ℕ) (e : Bool) : ℕ :=
  if a < 16 ∧ b < 16 then codes / 2^(7*(min a b + 16*max a b + 256*e.toNat)) % 128 else 0

def vector4 (codes u a b : ℕ) (e : Bool) : ℤ :=
  vecEntry u (index4 codes a b e)

lemma vector4_symm (codes u a b : ℕ) (e : Bool) :
    vector4 codes u a b e = vector4 codes u b a e := by
  unfold vector4 index4
  simp only [min_comm, max_comm, and_comm]

def gram (g : Array ℕ) (i j : ℕ) : ℤ :=
  ((g[i]! / 2^(gramWidth*j) % gramBase : ℕ) : ℤ) - gramOffset

def gramDot (i j : ℕ) : ScaleData → ℤ
  | [] => 0
  | (r,u) :: t => (r : ℤ) * (vecEntry u i * vecEntry u j) + gramDot i j t

def gramMass : ScaleData → ℕ
  | [] => 0
  | (r,_) :: t => r + gramMass t

def gramDigits (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, k => f k + (gramBase : ℤ) * gramDigits f n (k+1)

def gramRow (n i : ℕ) : ScaleData → ℤ
  | [] => gramDigits (fun _ => (gramOffset : ℤ)) n 0
  | (r,u) :: t => (r : ℤ) * vecEntry u i * gramDigits (vecEntry u) n 0 + gramRow n i t

def makeGram (n : ℕ) (w : ScaleData) : Array ℕ :=
  Array.ofFn (fun i : Fin n => (gramRow n i.val w).toNat)

def gramOK (g : Array ℕ) (w : ScaleData) : Bool :=
  decide (gramMass w * (vecCap*vecCap) < gramOffset) && (g == makeGram g.size w)

lemma vecEntry_bound (u i : ℕ) : (vecEntry u i).natAbs ≤ vecCap := by
  have h := Nat.mod_lt (u / 2^(vecWidth*i)) (show 0 < 2*vecCap by decide)
  unfold vecEntry
  omega

lemma gramDot_bound (w : ScaleData) (i j : ℕ) :
    (gramDot i j w).natAbs ≤ gramMass w * (vecCap*vecCap) := by
  induction w with
  | nil => simp [gramDot, gramMass]
  | cons q t ih =>
    obtain ⟨r,u⟩ := q
    rw [gramDot, gramMass, Nat.add_mul]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (vecEntry_bound u i) (vecEntry_bound u j))

lemma gramDigits_linear (a : ℤ) (f g : ℕ → ℤ) (n k : ℕ) :
    a * gramDigits f n k + gramDigits g n k =
      gramDigits (fun j => a * f j + g j) n k := by
  induction n generalizing k with
  | zero => simp [gramDigits]
  | succ n ih =>
    simp only [gramDigits, ← ih]
    ring

lemma gramRow_eq (n i : ℕ) (w : ScaleData) :
    gramRow n i w = gramDigits (fun j => gramDot i j w + gramOffset) n 0 := by
  induction w with
  | nil => simp [gramRow, gramDot]
  | cons q t ih =>
    obtain ⟨r,u⟩ := q
    rw [gramRow, ih, gramDigits_linear]
    simp only [gramDot, mul_assoc, add_assoc]

lemma gramDigits_pos (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i) (n k : ℕ) :
    0 ≤ gramDigits f n k := by
  induction n generalizing k with
  | zero => exact le_rfl
  | succ n ih =>
    rw [gramDigits]
    exact add_nonneg (hf _) (mul_nonneg (by positivity) (ih _))

lemma gramDigit (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i ∧ f i < (gramBase : ℤ))
    (n k j : ℕ) (hj : j < n) :
    (((gramDigits f n k).toNat / gramBase ^ j % gramBase : ℕ) : ℤ) = f (k+j) := by
  induction n generalizing k j with
  | zero => omega
  | succ n ih =>
    have pos := gramDigits_pos f (fun i => (hf i).1) n (k+1)
    have small : (f k).toNat < gramBase := (Int.toNat_lt (hf k).1).mpr (hf k).2
    rw [gramDigits, Int.toNat_add (hf k).1 (mul_nonneg (by positivity) pos),
      Int.toNat_mul (by positivity) pos, Int.toNat_natCast]
    cases j with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small,
        Int.toNat_of_nonneg (hf k).1, Nat.add_zero]
    | succ j =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < gramBase), Nat.div_eq_of_lt small, zero_add,
        ih (k+1) j (by omega), show k+1+j = k+j.succ by omega]

lemma gram_checked {g : Array ℕ} {w : ScaleData} (ok : gramOK g w = true)
    {i j : ℕ} (hi : i < g.size) (hj : j < g.size) :
    gram g i j = gramDot i j w := by
  simp only [gramOK, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at ok
  have eq : g[i]! = (makeGram g.size w)[i]! := congrArg (fun z : Array ℕ => z[i]!) ok.2
  have bound (v : ℕ) : 0 ≤ gramDot i v w + (gramOffset : ℤ) ∧
      gramDot i v w + (gramOffset : ℤ) < (gramBase : ℤ) := by
    have h := (gramDot_bound w i v).trans_lt ok.1
    have h' : gramBase = 2 * gramOffset := by decide
    omega
  unfold gram
  rw [eq, getElem!_pos _ _ (by simpa only [makeGram, Array.size_ofFn] using hi)]
  unfold makeGram
  rw [Array.getElem_ofFn, gramRow_eq, Nat.pow_mul]
  change (((gramDigits _ g.size 0).toNat / gramBase ^ j % gramBase : ℕ) : ℤ) - gramOffset = _
  rw [gramDigit _ bound g.size 0 j hj, zero_add, add_sub_cancel_right]
def fastDouble (codes : ℕ) (g : Array ℕ) (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) : ℤ :=
  let i := index4 codes a b e
  342 * gram g i (index4 codes (x%16) (y%16) h) +
    38 * (gram g i (index4 codes a (x%16) (fastBit x 4)) +
          gram g i (index4 codes b (x%16) (fastBit x 5))) + 2 * gram g i i

lemma fastDouble_eq {g : Array ℕ} {w : ScaleData} (ok : gramOK g w = true)
    (codes : ℕ) (hi : ∀ a b e, index4 codes a b e < g.size)
    (a b : ℕ) (e : Bool) (x y : ℕ) (h : Bool) :
    fastDouble codes g a b e x y h =
      (w.map (fun q => (q.1 : ℤ) * doubleScore (vector4 codes q.2) a b e x y h)).sum := by
  simp only [fastDouble, gram_checked ok (hi _ _ _) (hi _ _ _)]
  clear ok
  induction w with
  | nil => simp [gramDot]
  | cons q t ih =>
    obtain ⟨r,u⟩ := q
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [gramDot, doubleScore, vector4]
    ring

end E23Certificate

/- Classify extensions with arbitrary integer weights. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def reroute (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) : List (ℕ × ℤ) :=
  (useMasks js i).flatMap fun a => (useMasks js i).flatMap fun b =>
    (options a b).map fun e => (octType js ks i a b e, f a b e)

lemma reroute_eq {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (i : Fin cr6.size) (f : ℕ → ℕ → Bool → ℤ) :
    evalCounts (fun p => p.2 * freq G arr p.1) (reroute js ks i f) =
    ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      f a b e * copies G (pattern (colex 6 cr6[i]) a b e) := by
  rw [reroute,eval_flatMap]
  refine eval_masks_eq js i _ _ ?_ ?_
  · intro a ha ia
    rw [eval_flatMap]
    refine eval_masks_eq js i _ _ ?_ ?_
    · intro b hb ib
      rw [evalCounts,List.map_map]
      refine eval_options a b _ _ ?_ ?_
      · intro e he
        have h := type_sound h₇ h₈ bound i ha hb e ia ib he
        simp only [Function.comp_apply,freq,if_pos h.1]
        exact congrArg (fun n => f a b e * n) (copies_reindex G h.2).symm
      · intro h
        rw [copies_bad G tf (fun p => h ((pattern_legal _ ha hb p).2.2 rfl)),mul_zero]
    · intro b hb ib
      refine sum_eq_zero fun e _ => ?_
      rw [copies_bad G tf (fun p => ib ((h₇ i b hb).1.mpr (pattern_legal _ ha hb p).2.1)),mul_zero]
  · intro a ha ia
    refine sum_eq_zero fun b hb => sum_eq_zero fun e _ => ?_
    rw [copies_bad G tf (fun p => ia ((h₇ i a ha).1.mpr
      (pattern_legal _ ha (mem_range.mp hb) p).1)),mul_zero]

end E23Certificate

/- The two outside vertices can be exchanged without changing the number
of labeled copies. Compute the graph type once for each unordered mask pair
and combine the two weights before packing the coefficients. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def symweight (f : ℕ → ℕ → Bool → ℤ) (a b : ℕ) (e : Bool) : ℤ :=
  if a = b then f a b e else f a b e + f b a e

def symrow (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) (a : ℕ) :
    List (ℕ × ℤ) :=
  ((useMasks js i).filter (fun b => decide (a ≤ b))).flatMap fun b =>
    (options a b).map fun e => (octType js ks i a b e, symweight f a b e)

def symroute (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) : List (ℕ × ℤ) :=
  (useMasks js i).flatMap (symrow js ks i f)

def sympack (bits : ℕ) (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) : ℤ × ℕ :=
  foldPack (fun a => pack bits (symrow js ks i f a)) (useMasks js i)

lemma sympack_eq (bits : ℕ) (js ks : Array ℕ) (i : ℕ) (f : ℕ → ℕ → Bool → ℤ) :
    pack bits (symroute js ks i f) = sympack bits js ks i f :=
  pack_flatMap _ _ _

lemma symcopies (G : SimpleGraph (Fin 25)) (R : Mat 6) (a b : ℕ) (e : Bool) :
    copies G (pattern R a b e) = copies G (pattern R b a e) := by
  let p := Equiv.swap (6 : Fin 8) 7
  have fix (k : Fin 6) : p k.castSucc.castSucc = k.castSucc.castSucc := by
    fin_cases k <;> rfl
  have x : p (Fin.last 7) = (Fin.last 6).castSucc := rfl
  have y : p (Fin.last 6).castSucc = Fin.last 7 := rfl
  refine copies_reindex G ⟨p, ?_⟩
  funext i j
  refine Fin.lastCases ?_ (fun u => Fin.lastCases ?_ (fun i => ?_) u) i <;>
    refine Fin.lastCases ?_ (fun v => Fin.lastCases ?_ (fun j => ?_) v) j <;>
    simp only [on, x, y, fix, pattern, newVertex_org_org, newVertex_org_last,
      newVertex_last_org, newVertex_last_last, Fin.lastCases_castSucc, Fin.lastCases_last]

lemma symweight_sum (G : SimpleGraph (Fin 25)) (R : Mat 6) (f : ℕ → ℕ → Bool → ℤ) :
    (∑ a ∈ range 64, ∑ b ∈ range 64, if a ≤ b then
      ∑ e : Bool, symweight f a b e * copies G (pattern R a b e) else 0) =
    ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool, f a b e * copies G (pattern R a b e) := by
  let F (a b : ℕ) := ∑ e : Bool, f a b e * copies G (pattern R a b e)
  let H (a b : ℕ) := if a ≤ b then
    ∑ e : Bool, symweight f a b e * copies G (pattern R a b e) else 0
  have pair (a b : ℕ) : H a b + H b a = F a b + F b a := by
    rcases lt_trichotomy a b with h|h|h
    · simp only [H, F, if_pos h.le, if_neg (not_le_of_gt h), add_zero, symweight,
        if_neg h.ne, add_mul, sum_add_distrib, symcopies G R b a]
    · subst b
      simp only [H, F, le_refl, if_true, symweight]
    · simp only [H, F, if_pos h.le, if_neg (not_le_of_gt h), zero_add, symweight,
        if_neg h.ne, add_mul, sum_add_distrib, symcopies G R a b]
      exact add_comm _ _
  have both := sum_congr (s₁ := range 64) rfl (fun a _ =>
    sum_congr (s₁ := range 64) rfl (fun b _ => pair a b))
  simp only [sum_add_distrib] at both
  rw [sum_comm (f := fun a b => H b a), sum_comm (f := fun a b => F b a)] at both
  change (∑ a ∈ range 64, ∑ b ∈ range 64, H a b) = ∑ a ∈ range 64, ∑ b ∈ range 64, F a b
  omega

lemma symfilter (g : ℕ → ℤ) (a : ℕ) (L : List ℕ) :
    evalCounts g (L.filter (fun b => decide (a ≤ b))) =
      evalCounts (fun b => if a ≤ b then g b else 0) L := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    unfold evalCounts at *
    by_cases h : a ≤ b <;> simp [h, ih]

lemma symroute_eq {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (i : Fin cr6.size) (f : ℕ → ℕ → Bool → ℤ) :
    evalCounts (fun p => p.2 * freq G arr p.1) (symroute js ks i f) =
    ∑ a ∈ range 64, ∑ b ∈ range 64, ∑ e : Bool,
      f a b e * copies G (pattern (colex 6 cr6[i]) a b e) := by
  rw [← symweight_sum, symroute, eval_flatMap]
  refine eval_masks_eq js i _ _ ?_ ?_
  · intro a ha ia
    rw [symrow, eval_flatMap, symfilter]
    refine eval_masks_eq js i _ _ ?_ ?_
    · intro b hb ib
      by_cases hle : a ≤ b
      · rw [if_pos hle, if_pos hle, evalCounts, List.map_map]
        refine eval_options a b _ _ ?_ ?_
        · intro e he
          have h := type_sound h₇ h₈ bound i ha hb e ia ib he
          simp only [Function.comp_apply, freq, if_pos h.1]
          exact congrArg (fun n => symweight f a b e * n) (copies_reindex G h.2).symm
        · intro h
          rw [copies_bad G tf (fun p => h ((pattern_legal _ ha hb p).2.2 rfl)),mul_zero]
      · simp [hle]
    · intro b hb ib
      split
      · refine sum_eq_zero fun e _ => ?_
        rw [copies_bad G tf (fun p => ib ((h₇ i b hb).1.mpr (pattern_legal _ ha hb p).2.1)),mul_zero]
      · rfl
  · intro a ha ia
    refine sum_eq_zero fun b hb => ?_
    split
    · refine sum_eq_zero fun e _ => ?_
      rw [copies_bad G tf (fun p => ia ((h₇ i a ha).1.mpr
        (pattern_legal _ ha (mem_range.mp hb) p).1)),mul_zero]
    · rfl

end E23Certificate

/- Symmetries of a four-vertex root. The same change of sign occurs in
both factors of the square and thus leaves the contribution unchanged. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open Finset

noncomputable def bareBill (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (a b : ℕ) (e : Bool) : ℤ :=
  ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
    doubleScore Z a b e x y h * copies G (pattern (pat4 R a b e) x y h)

def roll (p : Fin 4 → Fin 4) (x : ℕ) := traceCode (fun i => fastBit x (p i))

lemma roll_bits (p : Fin 4 → Fin 4) (a : ℕ) (i : Fin 4) :
    fastBit (roll p a) i = fastBit a (p i) :=
  (fastBit_eq _ _).trans (traceCode_testBit _ i)

lemma roll_pat4 (p : Equiv.Perm (Fin 4)) (R : Mat 4) (a b : ℕ) (e : Bool) :
    on (pat4 R a b e) (freezeLast (freezeLast p)) =
      pat4 (on R p) (roll p a) (roll p b) e := by
  unfold pat4
  rw [on_freezeLast, on_freezeLast]
  simp only [roll_bits]
  apply congrArg (newVertex _)
  funext i
  refine Fin.lastCases ?_ (fun u => ?_) i <;>
    simp only [Function.comp_apply, freezeLast, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc]

lemma roll_low (p : Equiv.Perm (Fin 4)) (x : ℕ) :
    reorder (freezeLast (freezeLast p)) x % 16 = roll p (x % 16) := by
  have bit (a : ℕ) (i : Fin 4) : fastBit (a % 16) i = fastBit a i := by
    rw [fastBit_eq, fastBit_eq]
    change (a % 2^4).testBit i = _
    rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
  apply fourBits (Nat.mod_lt _ (by decide)) (traceCode_lt _)
  intro i
  rw [bit, roll_bits, bit]
  have eq := reorder_bits (freezeLast (freezeLast p)) x i.castSucc.castSucc
  simp only [freezeLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc] at eq
  exact eq

lemma double_roll (Z : ℕ → ℕ → Bool → ℤ) (p : Equiv.Perm (Fin 4))
    (hs : ∃ s : ℤ, s*s=1 ∧ ∀ x < 16, ∀ y < 16, ∀ h, Z (roll p x) (roll p y) h = s * Z x y h)
    {a b : ℕ} (ha : a < 16) (hb : b < 16) (e : Bool) (x y : ℕ) (h : Bool) :
    doubleScore Z (roll p a) (roll p b) e (reorder (freezeLast (freezeLast p)) x)
      (reorder (freezeLast (freezeLast p)) y) h = doubleScore Z a b e x y h := by
  obtain ⟨s, sq, hz⟩ := hs
  have bit (i : Fin 6) (hi : freezeLast (freezeLast p) i = i) :
      fastBit (reorder (freezeLast (freezeLast p)) x) i = fastBit x i := by
    rw [reorder_bits, hi]
  have h4 := bit (Fin.last 4).castSucc (by
    simp only [freezeLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Fin.lastCases_last])
  have h5 := bit (Fin.last 5) (by
    simp only [freezeLast, Equiv.coe_fn_mk, Fin.lastCases_last])
  have hx : x % 16 < 16 := Nat.mod_lt _ (by decide)
  have hy : y % 16 < 16 := Nat.mod_lt _ (by decide)
  unfold doubleScore
  rw [roll_low, roll_low, show fastBit _ 4 = fastBit x 4 from h4, show fastBit _ 5 = fastBit x 5 from h5,
    hz a ha b hb, hz _ hx _ hy, hz a ha _ hx, hz b hb _ hx]
  calc
    _ = (s*s) * (Z a b e * (342 * Z (x%16) (y%16) h + 38 * (Z a (x%16) (fastBit x 4) +
        Z b (x%16) (fastBit x 5)) + 2 * Z a b e)) := by ring
    _ = _ := by rw [sq, one_mul]

lemma bareBill_roll (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (p : Equiv.Perm (Fin 4)) (hr : on R p = R)
    (hs : ∃ s : ℤ, s*s=1 ∧ ∀ x < 16, ∀ y < 16, ∀ h, Z (roll p x) (roll p y) h = s * Z x y h)
    {a b : ℕ} (ha : a < 16) (hb : b < 16) (e : Bool) :
    bareBill G R Z a b e = bareBill G R Z (roll p a) (roll p b) e := by
  have eq := change_root G (freezeLast (freezeLast p)) (pat4 R a b e)
    (doubleScore Z (roll p a) (roll p b) e)
  simp only [roll_pat4, hr, double_roll Z p hs ha hb] at eq
  exact eq.symm

lemma bareBill_swap (G : SimpleGraph (Fin 25)) (R : Mat 4) (Z : ℕ → ℕ → Bool → ℤ)
    (sym : ∀ a b e, Z a b e = Z b a e) (a b : ℕ) (e : Bool) :
    bareBill G R Z a b e = bareBill G R Z b a e := by
  have eq := change_root G swap45 (pat4 R b a e) (doubleScore Z a b e)
  simp only [swap45_pat4, double_swap Z sym] at eq
  exact eq

end E23Certificate

/- Initial six-vertex labelings for the pair inequalities. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

abbrev Key := ℕ × ℕ × Bool

def keyList (c : ℕ) : List Key :=
  (List.range 16).flatMap fun a => (List.range 16).flatMap fun b =>
    ([true,false].filter fun e => decide (a ≤ b ∧ index4 c a b e ≠ 0)).map fun e => (a,b,e)

def flagPerm (c : ℕ) (ps : Array ℕ) (k : Key) : ℕ :=
  ps[index4 c k.1 k.2.1 k.2.2]!

def fits (r c : ℕ) (ps : Array ℕ) (k : Key) : Bool :=
  let j := flagPerm c ps k
  let t := targetAt 6 j
  let R := pat4 (colex 4 r) k.1 k.2.1 k.2.2
  let P := on (colex 6 cr6[t]!) (imageAt (n := 6) j)
  (t < cr6.size) && injTest (imageAt (n := 6) j) &&
    (List.finRange 6).all (fun u => (List.finRange 6).all fun v => P u v == R u v)

def pairCost (c : ℕ) (g : Array ℕ) (k : Key) (x y : ℕ) (h : Bool) : ℤ :=
  orient k.1 k.2.1 * fastDouble c g k.1 k.2.1 k.2.2 x y h

end E23Certificate

/- Sum the verified pair terms against the induced graph counts. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def keyOK (c : ℕ) (g : Array ℕ) (w : ScaleData) : Bool :=
  (0 < g.size) && w.all (fun p => vecEntry p.2 0 == 0) &&
  scan (fun a => scan (fun b =>
    (index4 c a b true < g.size) && (index4 c a b false < g.size)) 0 16) 0 16

lemma indexBound {c : ℕ} {g : Array ℕ} {w : ScaleData} (ok : keyOK c g w = true)
    (a b : ℕ) (e : Bool) : index4 c a b e < g.size := by
  simp only [keyOK,Bool.and_eq_true_iff,decide_eq_true_eq,scan,List.all_eq_true,List.mem_range,
    zero_add] at ok
  by_cases h : a < 16 ∧ b < 16
  · cases e
    · exact (ok.2 a h.1 b h.2).2
    · exact (ok.2 a h.1 b h.2).1
  · rw [index4,if_neg h]
    exact ok.1.1

noncomputable def bill (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (k : Key) : ℤ :=
  ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
      pairCost c g k x y h * copies G (pattern (pat4 (colex 4 r) k.1 k.2.1 k.2.2) x y h)

lemma bill_total (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true) :
    0 ≤ ∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool, bill G r c g (a,b,e) := by
  simp only [bill,pairCost,fastDouble_eq hg c (indexBound hk)]
  clear hk hg
  induction w with
  | nil => simp
  | cons q w ih =>
    have h := mul_nonneg (Int.natCast_nonneg q.1)
      (double_half G (colex 4 r) (vector4 c q.2) (vector4_symm c q.2))
    simp only [List.map_cons,List.sum_cons,mul_add,add_mul,sum_add_distrib]
    apply add_nonneg _ ih
    simp only [mul_sum] at h
    refine le_trans h (le_of_eq ?_)
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun e _ =>
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun h _ => ?_
    ring

lemma bill_keys (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true) :
    0 ≤ evalCounts (bill G r c g) (keyList c) := by
  refine (bill_total G r c g w hk hg).trans (le_of_eq (Eq.symm ?_))
  have hz : ∀ q ∈ w, vecEntry q.2 0 = 0 := by
    simp only [keyOK,Bool.and_eq_true_iff,List.all_eq_true,beq_iff_eq] at hk
    exact hk.1.2
  have zero (a b : ℕ) (e : Bool) (bad : ¬ (a ≤ b ∧ index4 c a b e ≠ 0)) :
      bill G r c g (a,b,e) = 0 := by
    unfold bill
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun h _ => ?_
    by_cases hab : a ≤ b
    · have h0 : index4 c a b e = 0 := by grind
      have z (q : ℕ × ℕ) (hq : q ∈ w) :
          (q.1 : ℤ) * doubleScore (vector4 c q.2) a b e x y h = 0 := by
        simp [doubleScore,vector4,h0,hz q hq]
      have em := List.map_congr_left (l := w) z
      simp only [pairCost,fastDouble_eq hg c (indexBound hk),em,List.map_const',
        List.sum_replicate_int,mul_zero,zero_mul]
    · have ha : ¬a < b := fun h => hab h.le
      simp [pairCost,orient,ha,ne_of_gt (lt_of_not_ge hab)]
  have sum16 (f : ℕ → ℤ) : evalCounts f (List.range 16) = ∑ a ∈ range 16, f a := by
    rw [evalCounts,← List.sum_toFinset f List.nodup_range,List.toFinset_range]
  rw [keyList,eval_flatMap,sum16]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_flatMap,sum16]
  refine sum_congr rfl fun b _ => ?_
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
  by_cases h : a ≤ b ∧ index4 c a b true ≠ 0 <;>
    by_cases k : a ≤ b ∧ index4 c a b false ≠ 0
  · simp only [if_pos h,if_pos k]; simp [evalCounts]
  · simp only [if_pos h,if_neg k]; simp [evalCounts,zero a b false k]
  · simp only [if_neg h,if_pos k]; simp [evalCounts,zero a b true h]
  · simp only [if_neg h,if_neg k]; simp [evalCounts,zero a b true h,zero a b false k]

end E23Certificate

/- Certify relabelings by checking how they act on the packed vector indices. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

abbrev RootAct := ℕ × ℕ

def rperm (d : RootAct) := imageAt (n := 4) d.1

def actSlot (d : RootAct) (i : ℕ) := d.2 / 2^(7*i) % 128

def checkAct (r c n : ℕ) (w : ScaleData) (d : RootAct) : Bool :=
  let p := rperm d
  let R := colex 4 r
  let test (x y : ℕ) (e : Bool) :=
    index4 c (roll p x) (roll p y) e == actSlot d (index4 c x y e)
  injTest p &&
    (List.finRange 4).all (fun u => (List.finRange 4).all fun v => R (p u) (p v) == R u v) &&
    scan (fun x => scan (fun y => test x y false && test x y true) 0 16) 0 16 &&
    w.all (fun q => [1,-1].any fun s : ℤ =>
      scan (fun i => vecEntry q.2 (actSlot d i) == s * vecEntry q.2 i) 0 n)

def moveKey (k : Key) (d : RootAct) : Key :=
  let a := roll (rperm d) k.1
  let b := roll (rperm d) k.2.1
  (min a b, max a b, k.2.2)

def orbitKeys (D : List RootAct) (k : Key) : List Key :=
  (k :: D.map (moveKey k)).eraseDups

def orbitOK (D : List RootAct) (k : Key) : Bool :=
  decide (k.1 < 16 ∧ k.2.1 < 16) &&
    (orbitKeys D k).all (fun j => orient j.1 j.2.1 == orient k.1 k.2.1)

lemma act_sound (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (d : RootAct) (hd : checkAct r c g.size w d = true)
    (q : ℕ × ℕ) (hq : q ∈ w) (a b : ℕ) (ha : a < 16) (hb : b < 16) (e : Bool) :
    let k := moveKey (a,b,e) d
    let B := bareBill G (colex 4 r) (vector4 c q.2)
    B a b e = B k.1 k.2.1 k.2.2 := by
  simp only [checkAct,Bool.and_eq_true_iff,List.all_eq_true,List.mem_finRange,forall_const,
    beq_iff_eq,scan,List.mem_range,zero_add,List.any_eq_true] at hd
  let p := Equiv.ofBijective (rperm d)
    ⟨injTest_sound hd.1.1.1,Finite.surjective_of_injective (injTest_sound hd.1.1.1)⟩
  have hr : on (colex 4 r) p = colex 4 r := funext fun u => funext (hd.1.1.2 u)
  have he : ∃ s : ℤ, s*s=1 ∧ ∀ x < 16, ∀ y < 16, ∀ h,
      vector4 c q.2 (roll p x) (roll p y) h = s * vector4 c q.2 x y h := by
    obtain ⟨s,hs,eq⟩ := hd.2 q hq
    refine ⟨s, ?_, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> decide
    intro x hx y hy h
    have hh : index4 c (roll p x) (roll p y) h = actSlot d (index4 c x y h) := by
      cases h
      · exact (hd.1.2 x hx y hy).1
      · exact (hd.1.2 x hx y hy).2
    rw [vector4, hh]
    exact eq _ (indexBound hk x y h)
  refine (bareBill_roll G _ _ p hr he ha hb e).trans ?_
  dsimp only [moveKey]
  rcases le_total (roll (rperm d) a) (roll (rperm d) b) with h|h
  · rw [min_eq_left h,max_eq_right h]; rfl
  · rw [min_eq_right h,max_eq_left h]
    exact bareBill_swap G _ _ (vector4_symm _ _) _ _ _

end E23Certificate

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def flagRows (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (D : List RootAct) (k : Key) : List (ℕ × ℤ) :=
  let j := flagPerm c ps k
  symroute js ks (targetAt 6 j) (fun x y h => (orbitKeys D k).length * pairCost c g k (shuffle j x) (shuffle j y) h)

lemma flag_sum {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (r c : ℕ) (ps g : Array ℕ) (D : List RootAct) (k : Key) (ok : fits r c ps k = true) :
    evalCounts (fun p => p.2 * freq G arr p.1) (flagRows js ks c ps g D k) =
    (orbitKeys D k).length * bill G r c g k := by
  simp only [bill,mul_sum,← mul_assoc]
  simp only [fits,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const,beq_iff_eq] at ok
  let j := flagPerm c ps k
  let i : Fin cr6.size := ⟨targetAt 6 j,ok.1.1⟩
  let p := Equiv.ofBijective (imageAt (n := 6) j)
    ⟨injTest_sound ok.1.2,Finite.surjective_of_injective (injTest_sound ok.1.2)⟩
  have he : on (colex 6 cr6[i]) p = pat4 (colex 4 r) k.1 k.2.1 k.2.2 := by
    have e : on (colex 6 cr6[targetAt 6 j]!) p = pat4 (colex 4 r) k.1 k.2.1 k.2.2 :=
      funext fun u => funext (ok.2 u)
    rw [getElem!_pos cr6 _ ok.1.1] at e
    exact e
  rw [← he,change_root]
  have h := symroute_eq h₇ h₈ bound G tf i (fun x y h => (orbitKeys D k).length * pairCost c g k (shuffle j x) (shuffle j y) h)
  have hs : reorder p = shuffle j := funext (reorder_fast j)
  simp only [hs]
  exact h

end E23Certificate

namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def flagPack (bits : ℕ) (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (D : List RootAct)
    (L : List Key) : ℤ × ℕ :=
  foldPack (fun k =>
    let j := flagPerm c ps k
    sympack bits js ks (targetAt 6 j) (fun x y h =>
      (orbitKeys D k).length * pairCost c g k (shuffle j x) (shuffle j y) h)) L

lemma flagPack_eq (bits : ℕ) (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (D : List RootAct)
    (L : List Key) :
    pack bits (L.flatMap (flagRows js ks c ps g D)) = flagPack bits js ks c ps g D L := by
  rw [pack_flatMap]
  unfold flagPack
  apply congrArg (fun f => foldPack f L)
  funext k
  exact sympack_eq _ _ _ _ _

lemma combine_flags {bits : ℕ} {js ks ps g : Array ℕ} {c : ℕ} {D : List RootAct}
    {a b : List Key} {u v : ℤ × ℕ}
    (hu : flagPack bits js ks c ps g D a = u) (hv : flagPack bits js ks c ps g D b = v) :
    flagPack bits js ks c ps g D (a ++ b) = packAdd u v := by
  rw [← flagPack_eq, ← hu, ← hv, ← flagPack_eq, ← flagPack_eq, List.flatMap_append, pack_append]

end E23Certificate

/- Each representative contributes with multiplicity equal to its orbit size. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

lemma split_bill (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true) (k : Key) :
    bill G r c g k = orient k.1 k.2.1 *
      (w.map fun q => (q.1 : ℤ) * bareBill G (colex 4 r) (vector4 c q.2) k.1 k.2.1 k.2.2).sum := by
  simp only [bill,pairCost,fastDouble_eq hg c (indexBound hk)]
  clear hg hk
  induction w with
  | nil => simp
  | cons q w ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,add_mul,sum_add_distrib,ih]
    simp only [bareBill,mul_sum,mul_assoc]

lemma orbit_bill (G : SimpleGraph (Fin 25)) (r c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true)
    (D : List RootAct) (hd : D.all (checkAct r c g.size w) = true)
    (k : Key) (ho : orbitOK D k = true) :
    evalCounts (bill G r c g) (orbitKeys D k) = (orbitKeys D k).length * bill G r c g k := by
  have eq (j : Key) (hj : j ∈ orbitKeys D k) : bill G r c g j = bill G r c g k := by
    simp only [orbitOK,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ho
    rw [split_bill G r c g w hk hg j, split_bill G r c g w hk hg k,ho.2 j hj]
    congr 2
    apply List.map_congr_left
    intro q hq
    simp only [orbitKeys,List.mem_eraseDups,List.mem_cons,List.mem_map] at hj
    rcases hj with rfl|⟨d,hmem,rfl⟩
    · rfl
    · exact congrArg (fun n => (q.1 : ℤ) * n)
        (act_sound G r c g w hk d (List.all_eq_true.mp hd d hmem) q hq
          k.1 k.2.1 ho.1.1 ho.1.2 k.2.2).symm
  rw [evalCounts, List.map_congr_left eq, List.map_const', List.sum_replicate_int]

end E23Certificate

/- Add independent inequalities by concatenating their coefficient lists. -/
namespace E23Certificate
variable {gate : ℤ → Prop}
open scoped Classical
open Finset

def entries (js ks : Array ℕ) (B : List (Bundle gate)) : List (ℕ × ℤ) :=
  B.flatMap fun p => symroute js ks p.1 (fun a b e => tally (colex 6 cr6[p.1]) a b e p.2)

def partialPack (bits : ℕ) (js ks : Array ℕ) (B : List (Bundle gate)) : ℤ × ℕ :=
  foldPack (fun p => sympack bits js ks p.1 (fun a b e => tally (colex 6 cr6[p.1]) a b e p.2)) B

lemma pack_entries (bits : ℕ) (js ks : Array ℕ) (B : List (Bundle gate)) :
    pack bits (entries js ks B) = partialPack bits js ks B := by
  simp only [entries,partialPack,pack_flatMap,sympack_eq]

def Certified (gate : ℤ → Prop) (bits : ℕ) (arr : Array ℕ) (v : ℤ × ℕ) : Prop :=
  ∃ L, pack bits L = v ∧ ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    gate (edges G) → (∀ c, 52 ≤ loss G c) →
    0 ≤ evalCounts (fun p => p.2 * freq G arr p.1) L

lemma Certified.add {bits : ℕ} {arr : Array ℕ} {v u : ℤ × ℕ}
    (hv : Certified gate bits arr v) (hu : Certified gate bits arr u) :
    Certified gate bits arr (packAdd v u) := by
  obtain ⟨L, rfl, h⟩ := hv
  obtain ⟨K, rfl, j⟩ := hu
  refine ⟨L ++ K,pack_append _ _ _,fun G tf high no => ?_⟩
  rw [evalCounts,List.map_append,List.sum_append]
  exact add_nonneg (h G tf high no) (j G tf high no)

lemma simple_cert {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    {bits : ℕ} {B : List (Bundle gate)} {v : ℤ × ℕ} (h : partialPack bits js ks B = v) :
    Certified gate bits arr v := by
  refine ⟨entries js ks B,(pack_entries _ _ _ _).trans h,fun G tf high no => ?_⟩
  clear h
  rw [entries,eval_flatMap]
  induction B with
  | nil => exact le_rfl
  | cons q qs ih =>
    apply add_nonneg _ ih
    dsimp only
    rw [symroute_eq h₇ h₈ bound G tf q.1]
    exact weighted_nonneg G high no _ _

lemma pair_cert {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (r : ℕ) {c : ℕ} {ps g : Array ℕ} {w : ScaleData} {D : List RootAct} {K : List Key}
    (hk : keyOK c g w = true) (hg : gramOK g w = true)
    (hd : D.all (checkAct r c g.size w) = true)
    (he : (K.flatMap (orbitKeys D)).Perm (keyList c))
    (ho : K.all (orbitOK D) = true) (hf : K.all (fits r c ps) = true)
    {bits : ℕ} {v : ℤ × ℕ} (h : flagPack bits js ks c ps g D K = v) :
    Certified gate bits arr v := by
  refine ⟨K.flatMap (flagRows js ks c ps g D),(flagPack_eq _ _ _ _ _ _ _ _).trans h,
    fun G tf _ _ => ?_⟩
  have b : 0 ≤ evalCounts (bill G r c g) (K.flatMap (orbitKeys D)) :=
    (bill_keys G r c g w hk hg).trans (le_of_eq (he.map _).sum_eq.symm)
  rw [eval_flatMap] at b ⊢
  apply b.trans
  apply le_of_eq
  apply congrArg List.sum
  refine List.map_congr_left fun k hmem => ?_
  rw [orbit_bill G r c g w hk hg D hd k (List.all_eq_true.mp ho k hmem)]
  exact (flag_sum h₇ h₈ bound G tf r c ps g D k (List.all_eq_true.mp hf k hmem)).symm

lemma conclude {arr : Array ℕ} {bits : ℕ} {v : ℤ × ℕ}
    (cover : ∀ A : Mat 8, Good A → ∃ i : Fin arr.size, Reindex A (colex 8 arr[i]))
    (cert : Certified gate bits arr v) (ok : packCheck bits arr.size v = true) :
    Solves gate := by
  intro G tf high no
  obtain ⟨L,rfl,good⟩ := cert
  have neg := pack_negative ok (freq G arr)
    (fun i hi => by rw [freq,if_pos hi]; exact Int.natCast_nonneg _)
    (fun i hi => if_neg (not_lt.mpr hi))
    (by
      obtain ⟨i,hi⟩ := copies_pos G tf arr cover
      exact ⟨i.val,by simpa only [freq,if_pos i.isLt,getElem!_pos arr i.val i.isLt,
        Fin.getElem_fin] using hi⟩)
  exact (not_lt_of_ge (good G tf high no) neg)

end E23Certificate

namespace E23Certificate
variable {gate : ℤ → Prop}

/-- Concatenating lists of roots adds their signed coefficient vectors. -/
lemma add_verified {bits : ℕ} {a b : List (Bundle gate)} {u v : ℤ × ℕ}
    (hu : partialPack bits cj7 cj8 a = u) (hv : partialPack bits cj7 cj8 b = v) :
    partialPack bits cj7 cj8 (a ++ b) = packAdd u v := by
  rw [← pack_entries, ← hu, ← hv, ← pack_entries, ← pack_entries]
  simp only [entries,List.flatMap_append,pack_append]

/-
The two cut masks encode the colors on the six roots and on the 64
possible neighbor sets, low bit first. For a square, each consecutive
eleven-bit field encodes the value plus 1024. Each list item has a natural
multiplier. The checks are split to bound the space used by the kernel.
-/
namespace EqualCase

def group0 : List (Bundle atHundred) := [
  (⟨0, by decide +kernel⟩, [
  (170,.square (sqDigit 0xb0ee79cf42773d09e13be573d09e13be584ef95f2cc173d09e13be584ef95f2cc184ef95f2cc17cb30660c1473d09e13be584ef95f2cc184ef95f2cc17cb30660c1484ef95f2cc17cb30660c147cb30660c149830520a192)),
  (8461695,.cut (fun u => fastBit 63 u) (fastBit 0x40004055f)),
  (10436523905,.cut (fun u => fastBit 63 u) (fastBit 0x1000101170117)),
  (2709424017,.density (fun _ h => h)),
  (270,.square (sqDigit 0x800fc6ab5825b0a461bc2751c8e5efbcb1dc2e138a63857086e3dc95acada37c5b4fc96a09c002003d9552a3a5152f78f00800fb6d358f750e46a553446e8a9ef3cdb2163fa472c86b08aeb5b57b2f1ebdd5d4e29b209400)),
  (690,.square (sqDigit 0x80108092b43cf12cdf2c13e2f37a083e6b009a99fb7c748fc1914dd924d821ac1d97acd204c0051ac21c9ced310d7948573800fde6647f856f2e50462646da9fac2267b306cb50383502e4b2d87dafba3cb13703449fa400))]),
  (⟨1, by decide +kernel⟩, [
  (2728,.square (sqDigit 0x8010020040080100200400801002004008010020040080173ec042856f01a01c023f6ff5fd4017b0ff9ff40080173ec042856f01a01c023f6ff5fd4017b0ff9ff400800530e12a5bdaf25f564ce0d05a1bd76ab6930f9400)),
  (608,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004db80172cad40080056ae5c009b700200400801002003258008d753400801a991ac0064b0020040080100200400801002004008010020040080100200400)),
  (65618598015,.cut (fun u => fastBit 63 u) (fastBit 0xffff000100010117)),
  (5664648540,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (1244,.square (sqDigit 0x80100200400801002004008010020040080100200400df6cb9973f165cfc5f8dfa65cfc5f8dfa7e37eafd455df6cb9973f165cfc5f8dfa65cfc5f8dfa7e37eafd455fc2754ea9453aa514a2ac03aa514a2ac028ab01601c4)),
  (1108,.square (sqDigit 0x8010020040080100200400801002004008010020040084c9212437e490df9bf538490df9bf5386fd4e29c7d47b56e2dc482b7120a412c8b7120a412c8904b216402c80100200400801002004008010020040080100200400)),
  (440,.square (sqDigit 0x80100200400801002004008010020040080100200400ed68b516db545b6d6daa1d45b6d6daa1db6a8750ec5e12b74ee9a4bba692d25de3ba692d25de349778ef1ba280100200400801002004008010020040080100200400))])]
def value0 : ℤ × ℕ := (-0x1201dc6520efffffffffffffffffffffffffffffffffffc7be95df6b67ffffffffffffffffffffe648ee7a994fffffab16fe49334ffffe5540365825e0000109d6c278587ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe403112499a5ffffffffffffffffffffffffffffffffffffffffffffffffffff90967f8813a000000000000000000000000000000000000004801039bcf0000063196f096b000000594ae0a3fc80000384f7ce210900000ca37af4cbd80000059e0d2064ca000021ccc898ff100000b471ee5018a000013b7300b77dc0000059ca1defe700000137746c72ab800000000000000000001165372141b800002e31c4a1d96800006f35761a218fffff57dfb7c179680000a15318feec0000000000000000000000c0701278e88000066975ae69a800004fa4a9048ef8000028f2fd7b2277fffa48d9f80ece9ffffbad3caa73d6000001907a00fba2800004d34f50d03c000013e9f61ae08e000028fe0c2e4bb7ffff8620fec1dfb000004d3b161c0dd0000051e647fefdeffffc23b8051dbcbfffe971f1fc8f9200000f4a422fc3030000000000000000000000000000000000000000000000000000678e4e314b0000000000000000000003540d2e53f8a000039fdaf1e5e4bffff98d97ec1b58c0000000000000000000000000000000000000000000000000000d7f65325efe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070c63c3115a000032c09d6e646000005a155a4869c00000b4133b4a6ca00003b2fb315afa4000032ac5be011100000302b9807bf80000160f3da10d3000003c2a6db342c3ffff021d978d8b4000000c125a4eef08000066eaa10b36800004f9f589373f80000290bf7d72ff80001481228cc21400002a256dfeb36400000e70ecfbab20000000000000000000000000000000000000c7d29d47994000026b9b4d43c6000009f450ff4ce70000148087d4319c00001356f52547b4000014860f2dc63c000034eb51552030000009ec6462cf60000000000000000000010edda79f94a0000277be405fa78000065ae0dc947a0000000000000000000000000000000000000e5fe0ecc05c00000b55b5c30ee000000000000000000001ac4409c85b40000392c1be1c9340000000000000000000031b4b79504a00003695dc093be800015184c1064970000208bbe5fd38600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce9ea7b45e400001c27b204f63000004fe4ddb1ef7000005d3704850a200002b6e0a87b6e3ffffe0ffeb49a7a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003432a1cfa9700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc20528bca3ffffcf0194d796fbfffffbfd523803e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4f98134060000051f78d5ddd78000054573c8e0c10000128d18b4708e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce5a7d5cbf400004f78aa37e1200000a3f9ec1f13b00001476f9eac13e00005455ee49b210000027d26d11cbc80000a3f0643fa4300000a8a9400ab020000000000000000000010e099e9ff13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019992749c0100000d900ead5fb00000a81d0158f3b000005666e0e036300001f70d89c4dc40000c5cf1ad267c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003542f409ef100000a3ee9a1c1a000002a1beedc502c00005672365e21300000275bfd6b16600000a4a3e38755600000acfb17b818600003da6229fe268000024fd488d5c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a0b8cd699fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017a4c7e918bffffa91afeb2017800000001bed47a80000000000496ec0,15606626167869904)

def group1 : List (Bundle atHundred) := [
  (⟨2, by decide +kernel⟩, [
  (8720,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080090366b705e76018840080170099c90a1aa02784008010020040080100200400)),
  (73146505,.cut (fun u => fastBit 55 u) (fastBit 0xffffff0001007f17)),
  (47136449196,.cut (fun u => fastBit 39 u) (fastBit 0xffffff007f171701)),
  (134812852626,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (1342,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400a451722e4278b909e13d3277572ae5478b951e23c242432798f34323cd0ca194aa432798f34323cd0ca194aaf48bfd7fa315fe8c518bdb)),
  (770,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004006f6c45889c362270ce1b334c518a3131d8c4c758ea3248904a094f98253e67cd4748904a094f98253e67cd47fb3d9fb3e5fecf97f2fe1e))]),
  (⟨3, by decide +kernel⟩, [
  (7800,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004002b8cf59eaa185ec1983613a14ced9dd1da14ced9dd1d7b93d27a49ca14ced9dd1d7b93d27a49c7b93d27a49c4d7756eacd8)),
  (4162,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801904dfc00801898ed400801998cd400801998cd400801a3cb8c00801998cd400801a3cb8c00801a3cb8c00801b3899400)),
  (103163664165,.cut (fun u => fastBit 31 u) (fastBit 0xfffffff700010111)),
  (20508633,.cut (fun u => fastBit 43 u) (fastBit 0xfffffff071f71071)),
  (25029811,.cut (fun u => fastBit 35 u) (fastBit 0xfffffff0f7717111)),
  (247061001521,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (70,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040088661cc38a0ba7aeb5d4f7af5556aaab2af5556aaab2f6f61ec3ba3af5556aaab2f6f61ec3ba3f6f61ec3ba3e6311622b3a))]),
  (⟨4, by decide +kernel⟩, [
  (4636,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100289e6b887260f22498230991a28a6f6e52acc5553235e42c6cb995d9f83fcc396dddfbf05f0efe00400)),
  (41496507,.cut (fun u => fastBit 33 u) (fastBit 0xfffffffcfdd5d555)),
  (78671494,.cut (fun u => fastBit 33 u) (fastBit 0xfffffffcfdd5d554)),
  (94181192143,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (566,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801001a926bfb3bf6e6d8ab9b62a923eeb9b62a923eea48fb9c7b03b9b62a923eea48fb9c7b03a48fb9c7b0371ec0d8618e)),
  (900,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010022c4a4ea379988353620d4d7eb56620d4d7eb565fad59edca1620d4d7eb565fad59edca15fad59edca17b728546b64))]),
  (⟨5, by decide +kernel⟩, [
  (35730483,.cut (fun u => fastBit 29 u) (fastBit 0xffffffff044c4ccc)),
  (32691574,.cut (fun u => fastBit 31 u) (fastBit 0xffffffff00010117)),
  (11800783769,.density (fun _ h => h)),
  (34556,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002007e83272ca5942696509a1334496509a1334484cd11a222096509a1334484cd11a222084cd11a222068888110283)),
  (1500,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020001fcc90520a45f82917e2fcb282917e2fcb28bf2ca5953d82917e2fcb28bf2ca5953d8bf2ca5953d9654f69ecc3))]),
  (⟨6, by decide +kernel⟩, [
  (932346,.square (sqDigit 0x8010020040080100200400801002004008010016c45e801002004008010016c45e801002004008010023252280100200400801002004006db1a57b4915ed245a14b76db1a57b4915ed245a14b75a35bd80d0d60343476c85)),
  (7564,.square (sqDigit 0x801002004008010020040080100200400801002bc4a480100200400801002bc4a4801002004008010029249b80100200400801002004009f3005e8b607a2d81cbb099f3005e8b607a2d81cbb0988cf322332288cc889a98e)),
  (26110,.square (sqDigit 0x801002004008010020040080100200400801001bcb5d80100200400801001bcb5d8010020040080100334ae18010020040080100200400c18f25ea4097a90261bbbac18f25ea4097a90261bbba525379594f65653dac9aab)),
  (1827946,.square (sqDigit 0x801002004008010020040080100200400801001e8389801002004008010021847780100200400801002004008010020040080100200400a5db10fa1c83e8723413645a44f306638c198e0bf49c8010020040080100200400)),
  (6722,.square (sqDigit 0x801002004008010020040080100200400801000c7d398010020040080100338ac78010020040080100200400801002004008010020040078641e96a5ba5a96f39c0587bbe569da55a7694c6bfb8010020040080100200400)),
  (98884643,.cut (fun u => fastBit 23 u) (fastBit 0xfffdfffdff005711)),
  (269979748352,.cut (fun u => fastBit 63 u) (fastBit 0xfffcfcfdff03037f)),
  (311775073812,.cut (fun u => fastBit 41 u) (fastBit 0xfffdfcfcfffd40d5)),
  (40899539287,.cut (fun u => fastBit 31 u) (fastBit 0xfffdfdffff010115)),
  (95770154679,.cut (fun u => fastBit 23 u) (fastBit 0xfffdffffff001501)),
  (192753876219,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (1158,.square (sqDigit 0x8010020040080100200400801002004008010019ba44801002004008010019ba4480100200400801003edc4a801002004008010020040073895aa6b21a9ac8783d2f73895aa6b21a9ac8783d2f5bb46ef64dcbd93713ad9d)),
  (1680,.square (sqDigit 0x8010020040080100200400801002004008010028628e801002004008010028628e8010020040080100209677801002004008010020040095c5d627c3089f0c0cb74795c5d627c3089f0c0cb747c2fd29cdab4736ad28ba9b)),
  (35424,.square (sqDigit 0x801002004008010020040080100200400801002a2d23801002004008010015dadd8010020040080100200400801002004008010020040093b682c758ab1d62b914da6c6981392764e49d86f3268010020040080100200400)),
  (1295688,.square (sqDigit 0x801002004008010020040080100200400801001de35880100200400801002224a880100200400801002004008010020040080100200400b57fa08e0dd238377c5b234aa06372723dc9c8c3acdd8010020040080100200400)),
  (10304,.square (sqDigit 0x8010020040080100200400801002004008010031a62d801002004008010031a62d801002004008010032bde680100200400801002004004586a9793215e4c8637c404586a9793215e4c8637c4027050d45b29516ca734c5f)),
  (8072,.square (sqDigit 0x801002004008010020040080100200400801001e237b801002004008010021e48580100200400801002004008010020040080100200400b65dc0b21452c851761b6a49c2434e6bbd39aec9ec968010020040080100200400))])]
def value1 : ℤ × ℕ := (0x1201dbd3a1f0000a8034d4511b800032938a2950fac000371559e36f44800000000000000000001fe7b22559120000715675a3792c00028ba89df94637fffcc97b3441016000479d167d9c7e7ffffba508ddbd277fffecebc8780b59fffffffffffffffffffff320950f5689ffff1556dd7b2f00000178acd530ffb7ffffffffffffffffffff4abaaa4e554000000000000000000075cc31d419267ffffccc8bac94bd00000fcc1425dd7e00005890cfb68d340001c4a8e6f512e8000b986ead0c5df000046f7089cbd86000153a106b2d62000073bf1beece3a000065b4b6cd84baffffd514a322e7920000675ac0efa9a000000000000000000005ec1e1919f0c00008a5b4a8074a1fffd8acaedbaf8a3ffff532600eba5ffffff93fdea1a6af000000000000000000006e5f36ae293000022dced29395e0000b4ef0e0d3d41ffff3365c675926c0004ca48bec6b70ffffadfb12c526f80000bc2c18acc8a80001a25e801b3c8c0002f0b1e7497e17fffe92ebe92ed5affff5a61a74e47d500016e8c8ce18cabffff2216ae92c3900002b6615935486ffff3ffd39668e71fffd60f7d41621920004e1336558e70800000e02879dbb4000084003e6f5226ffff24fcdab37ff9fffffffffffffffffff86697a2f9aa1ffff111ba6706a19ffffa0450a1ac80ffffec292f4e46bf3fffc10158f7ef8dffff6398576c33d7fffff610f11e7c25fffffffffffffffffffeaab006c46cb80003964a618dcbb0000496a9ec09f2e0000cadca08377affffe4e3eeb13c5b00009acd23b3166dffff73f8c6ca13d9fffdcbe4aded3eeffffd5348d606f42800040dd742c5b61000210d27d2ecbf00003e704e98b700800065704a861a7e80018fa1b86bb865ffffeaa0f0c5a09c0000056fe936d8b7fffa1ece31586d57fff91f8d63852b9ffff5e08602ee955ffffb601b6502bf800011bb0170d88a000118c9d06b35460000af1c0f357f2e00007278dfa57a98000aee1eab00373000022fddfef8b7400004256c14f2fffffff2babe726af53ffff3555baf9b19000069cfdec7545a000226929b29b85e0002ffbfd6ba6f300000715563503c200005503bf95c6a8fffffb5bb6485ff1ffffc8296887527c0000000000000000000a183910196f50001264d9b31cd6800009e3e1317dfbffffffffffffffffffffc802e44b57bdfffff5d609ef998c00004fd8636fb8abfffdd682b393799ffff51376be77326fffec4b71360585e0000000000000000000063b92418ca4ffffed530d6e9fdcfffede95075d985bfffafd9ce5b456500003fc001a545328000e9d4d7f43e1d0001db2c045276080002f58d5a75b4c0000290c970c4955ffff7e20c6bf2e52000000000000000000000000000000000007e2b6653b28dffff8dfc9ed6a2d200014f7b6635b4efffff1e4bcb218037fffbbcc598a46c9ffff0c0ba134e9890001429e6d9e4037fffcb0d2eed4c4e40000b1f1c882ca1ffffb93c23ecae37fffffffffffffffffffffffffffffffffffffffffffffffffff5bc93eb96e8bffff8ab5c9db5d47fffe3cd99ef80593ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd561de6917d200018f7a54849f25fffd534bcd5c3087fffa5a165a8ebcd7fffa65e8775479a000000000000000000000079e24a116ffffffa2ef22c67bfffffe49e8f9759b0000023b9e37e66fffffa9ed50771c07fffeebe3f80064afffff5c3617cc2feffffbafbdb70a253ffff35e14baf5cafffffa4b9fb72d27800006ff8669af5bffffa2a935282cf7ffffcd964d6e036ffffd1555bebae21ffffd7238a5dc3c2fffea12b38ed4646000047b0b433082bfff9e9fbf1ec710ffffcc36d4232383ffff76c0cd178b4fffff851d43720b63fffefa261e0dc517ffe6482b7b1ad03fffefa2bc4f1ed5dfffe9054d11709e7fff6b728475956b00000000000000000000000000000000000000000000000000000000000000000000000000000000002222a219f0afdfffffffffffffffffffffffffffffffffffe3bd17989da0fffecf91ae81e567fffc1adb59e77ff7ffff43bc026e083ffff0c002e3fd2140000c5bbb60e15160002130fb4506fa000015ba5bf725bc7fff8a0f72075f56fffd0a495e7cb187fffaf5890cc13da7fffffffffffffffffffffffffffffffffffffffffffffffffff73967a939d17fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff05dcf53555a0000dc12c0d3049000014fcf9eb514a1ffffbf905b98619bffe6a8dc69d2019ffffc2c2cda99ea200011c07a396499bfffeb398640d20f3fffffffffffffffffffde47f9460ce9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053fcac41e07ffffd0d66091703ffffd6e4e1bad077ffff7ef7d6b5db77fff985be4044ed0ffff68874a2b7381ffffd6e37ae2687ffffed13e9d62c7a3fffe1470b71ad13fffed0934a2ec0a9fffdcbcfe9576f87fffcc6b53d410a43fffcf59f37d2378fffff5fcb57f0416fffe8110854c0189fffb84ea8a91815bffec9d507ce1888ffff53ef0058021affff310d571f3167fffddc3ed854e03ffff686595f78c2000009091aa23e4cdfffeba2ea56788bffffc4a8399f53467ffffc1a9c6c85bc7ffeb83d4e79b7bafffb9f6ef3b2a11bfffe87d687ec6d4ffffefa1d3e0470b7fff846bdf0cad19fffb7138adaa1fd3ffff4819e7bb04f3fffda162d4275a27ffea3c7ef74da52ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb43bcdbad7df800010bb2e7780157fff992575fefa27000021857a85f059fffe07aee75fc5b3ffff8c6dd4c96157fff7087ecea87170000e610fd1b3443fffb645bc64dc7e3fff7bda31b028037fffe1af46961888ffff3d722ea214ddffff7ae2ba065c4000027691951adf27fffd104b55975a90000b988ef354b9bffff344aa24c988ffff0e0d238ea7f90000056719ebfff3fffe64a150cea677fff72f5e162bb44ffffff85b772132dffff8ba4561a9ae8fffe75ae7b73b7f40000000000000000000000000000000000000000000000000039fed3a2ab14fffffc630ee0fd8980001c75d9b038067fffffffffffffffffffd962cfb62717fffed993878f2e7bfffcc3f5799517c00002dff18fdccf400015918a4d4cb5bfffffffffffffffffffee942d3407cf0000824e148abe75ffff30fd5e6545effffc2f7bbcfddbeffffbc136167cc39fffffffffffffffffffe851edf085509ffffba6d2cb4c77ffffe44e2115e90fffffffffffffffffffff3d583ebd0f29fffdf0ad0785616ffff54409e1e9683ffff17d46f51c005ffff2691f032ec77fffe3a32d950c0b3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff25a61eaef1bfffffffffffffffffffff7ae76419c1a000030a893f34477fffed0d9b7aa2d2bfffca408a2615617fff566c1396901afffcbbf82ead52c9fff8916df9ef905fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd2c551a8b42880000000000000000002cbb2f874bda7ffffffffffffffffffff223346a42eeffffc3524ed595d3fffffffffffffffffffed53c74b632c7fffffffffffffffffffb9cb85cfc4e8000301fefd8d63e3fffec61fc35d37f40005652b357d3437fff6a27d2dab5510000414a792faaf7fffe89b35b16905fffff27d615c88d27fff9f109786b297ffffe050b14d7f87ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe411efe1d06c00002bc3a26e27cbffff4f65a1308c7fffff0730c75a02effff77e4620e909fffff679624e173de0000703a2e0aa0d7ffff030ca2048da3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff77d40174c0a7fffc752f50a6c43ffffd2e3b691650bffff45c1e29f861ffffcfc197e910efffff96b89008efe2ffffffffffffffffffff3f5244cabab7ffff96f53c250aa00000000000000000000000000000000,198914542333260148)

def group2 : List (Bundle atHundred) := [
  (⟨7, by decide +kernel⟩, [
  (3770,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002003fb801002004008010020053280100200400801002004007873a674e159d38570aec025c670ce27f3389fd3fb973b8a9552ba354ae8dd1c8b)),
  (20328,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020032a801002004008010020025d8010020040080100200400d66f01e04a87812a2544d9886fa5f4d797d35e6bcc558dcb2564c0a59302a05378)),
  (86036641997,.cut (fun u => fastBit 23 u) (fastBit 0xffffffffff007f01)),
  (60748279904,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (3044,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002007ae801002004008010020049b8010020040080100200400338ff9ff4377fd0de1babac373a27444b9d112e25d3e4ce63cc790b31e42c8598a))]),
  (⟨8, by decide +kernel⟩, [
  (926,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008014856740f822b9a85c008014856740f822b9a85c008006b33b3de7bd9acdbc00)),
  (3323470,.square (sqDigit 0x801002004008010020040080100200400801002003968010020040080100200396801002004008010020049d801002004008010020040088f59eb3ad9aceb656cab688f59eb3ad9aceb656cab658fcd39a3e0e68f81f027c)),
  (1820606,.square (sqDigit 0x801002004008010020040080100200400801002004338010020040080100200433801002004008010020062080100200400801002004005f6aad55c705571c2383745f6aad55c705571c2383741994e29c4e9a713a674dff)),
  (4212,.square (sqDigit 0x8010020040080100200400801002004008010020067f801002004008010020067f80100200400801002006f680100200400801002004004e4ea9d523c7548f11e3924e4ea9d523c7548f11e392884b696d36d5b4db5b6ad0)),
  (328,.square (sqDigit 0x8010020040080100200400801002004008010020026f8010020040080100200591801002004008010020040080100200400801002004004d125a4b38c92ce31c66bab30da9b54746d51d23a1468010020040080100200400)),
  (47324423,.cut (fun u => fastBit 23 u) (fastBit 0xffffffffff001701)),
  (162263231603,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffff7f0000)),
  (85104429093,.cut (fun u => fastBit 23 u) (fastBit 0xfffeffffff001717)),
  (158835642621,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (784672,.square (sqDigit 0x80100200400801002004008010020040080100200384801002004008010020038480100200400801002004b880100200400801002004008a769ad32a6b4ca995327d8a769ad32a6b4ca995327d521f0fe1bdaf86f69ed239)),
  (2458,.square (sqDigit 0x80100200400801002004008010020040080100200062801002004008010020079e8010020040080100200400801002004008010020040009e3e87d0f41f43d07a03bf63c1b8370ce0dc33867c58010020040080100200400))]),
  (⟨9, by decide +kernel⟩, [
  (2388,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400dab3de7bafb80100200400a28fe9fd27a8010020040080100200400dab3de7bafba28fe9fd27abe523a473afb4cf01e026fb4cf01e026f932c658c910)),
  (13686,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080fcaf95d9a801002004008f347a8f41a80100200400801002004007f23546aa6670eb89713e6801002004009dbb9b734a96264688d35780100200400)),
  (90729,.cut (fun u => fastBit 23 u) (fastBit 0xfffffff7ff001701)),
  (80672931,.cut (fun u => fastBit 51 u) (fastBit 0xfffff1f0ff10f773)),
  (52131754,.cut (fun u => fastBit 63 u) (fastBit 0xfffff0f1ff010117)),
  (386229822727,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (7110,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400aaaff9ff1be8010020040049cc2584cdc8010020040080100200400aaaff9ff1be49cc2584cdc17112624edbc533aa75424c533aa754249f10d61ad19)),
  (3428,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801761144008010020040080091edcc0080100200400801002004008017611440080091edcc008001afcac008013319a4008013319a400800bee82c00)),
  (9372,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040005ce59cb1b18010020040045ab556a96b8010020040080100200400fa51aa3564fba74ae95e958010020040076d696d2b1989496d2dce780100200400)),
  (1924,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400aa716a2d309801002004009514de9bdaf8010020040080100200400aa716a2d3099514de9bdaf10e514a2aab5eaa81502da5eaa81502da92708e11bc0)),
  (2096,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400608b616c33980100200400b5749e93b978010020040080100200400608b616c339b5749e93b97aaac819019fd5f2fe5fbe0d5f2fe5fbe0efbb1762d72)),
  (96,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400bc7042083718010020040054aa19434fa801002004008010020040043afc1f848fab75eabd3068010020040008f4768edf6f72b8d71a0a80100200400)),
  (2596,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400b29562ac0568010020040096ce39c742880100200400801002004004d8aa1547aa6951ca393d8801002004009b8e85d0b0364917e2fcfd80100200400))]),
  (⟨10, by decide +kernel⟩, [
  (8032,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801000e695b801002004008010013e1f38010020040080100200400e0dba6d7da1b5f686734d39611be013b9804ee55f26ab294be4ac5192b145b333f)),
  (8816,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100105177beda2600400801000c59daceb89a00400801000ac1ddd5188e00400)),
  (122700786,.cut (fun u => fastBit 23 u) (fastBit 0xffffffffff001701)),
  (27008327,.cut (fun u => fastBit 41 u) (fastBit 0xfffffcfcffd554d5)),
  (531363544684,.cut (fun u => fastBit 31 u) (fastBit 0xfffffdffff010015)),
  (140035450467,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (4860,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801001dea4e8010020040080100228413801002004008010020040077b29a9d250a74943365f01307d2d5b80b56e01acc7d3fcd6b603bed80efb37db0))]),
  (⟨11, by decide +kernel⟩, [
  (1368100,.square (sqDigit 0x801002004008010020040080100200400540b8d71dad80100200400540b8d71dad8010020040027d2ce59dfe8010020040080100200400540b8d71dad27d2ce59dfe540b8d71dad27d2ce59dfe27d2ce59dfe5f96f6deb03)),
  (1388,.square (sqDigit 0x80100200400801002004008010020040094ed85b0b1c8010020040094ed85b0b1c801002004009c539a7343f801002004008010020040094ed85b0b1c9c539a7343f94ed85b0b1c9c539a7343f9c539a7343fe03a03402e2)),
  (1334,.square (sqDigit 0x8010020040080100200400801002004006db1be37cec801002004006db1be37cec80100200400aa310a2150180100200400801002004006db1be37cecaa310a215016db1be37cecaa310a21501aa310a21501870c41880e5)),
  (2260,.square (sqDigit 0x80100200400801002004008010020040080136194400801002004008013619440080100200400800f0a1f400801002004008010020040080136194400800f0a1f40080136194400800f0a1f400800f0a1f400801cd066400)),
  (304673568166,.cut (fun u => fastBit 15 u) (fastBit 0xfffff1f7ff170001)),
  (266932413,.cut (fun u => fastBit 63 u) (fastBit 0xfff0f0f1ff010117)),
  (2339484709,.cut (fun u => fastBit 63 u) (fastBit 0xfff0f0f5ff050557)),
  (10861371663,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (1462,.square (sqDigit 0x80100200400801002004008010020040013acb596ec380100200400ec734e6993d80100200400801002004008010020040080100200400ec734e6993d8010020040013acb596ec3801002004008010020040080100200400)),
  (78,.square (sqDigit 0x8010020040080100200400801002004001e8a614c33e801002004006c0ed9db3d880100200400e8541282144801002004008010020040094112a25428c4f2b256232e195a2b44c23b2d51aa5ce17cbf17e6bc80100200400)),
  (1135378,.square (sqDigit 0x80100200400801002004008010020040041c9b1366608010020040041c9b136660801002004000313fa7f6d2801002004008010020040041c9b1366600313fa7f6d241c9b1366600313fa7f6d20313fa7f6d251f9df3ba99)),
  (856,.square (sqDigit 0x8010020040080100200400801002004008007eb03400801002004008007eb034008010020040080016bd340080100200400801002004008007eb0340080016bd34008007eb0340080016bd340080016bd34008014117e400))]),
  (⟨12, by decide +kernel⟩, [
  (4632,.square (sqDigit 0x8010020040080100200400801002004009711f63eb8b8010020040080100200400801002004009fefe5fcb668010020040080100200400801002004009fefe5fcb669711f63eb8b9fefe5fcb669fefe5fcb66cc8cad95b45)),
  (2782,.square (sqDigit 0x801002004008010020040080100200400c1710a213258010020040080100200400801002004005a8ea1d43e98010020040080100200400801002004005a8ea1d43e9c1710a213255a8ea1d43e95a8ea1d43e98cf4e69ca50)),
  (1964,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400e68a8550c9480100200400801002004008010020040019957eafb6c8010020040053126a4d3bfad0d99b344180100200400)),
  (151018782,.cut (fun u => fastBit 15 u) (fastBit 0xfffffff7fff70001)),
  (170982443673,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (2514,.square (sqDigit 0x80100200400801002004008010020040048ab7d6fed68010020040080100200400801002004006090c2185568010020040080100200400801002004006090c218556b774869092a9f8f41e82aa9f8f41e82aa80100200400)),
  (12790,.square (sqDigit 0x8010020040080100200400801002004006e12fe5fe358010020040080100200400801002004003acd61ac4e48010020040080100200400801002004003acd61ac4e46e12fe5fe353acd61ac4e43acd61ac4e40f263cc7b5f)),
  (4994,.square (sqDigit 0x8010020040080100200400801002004008019f8c1400801002004008010020040080100200400801df441c00801002004008010020040080100200400801df441c008019f8c1400801df441c00801df441c00801e7831400))]),
  (⟨13, by decide +kernel⟩, [
  (592498,.square (sqDigit 0x8010020040080100200400801002004008010018c69480100200400801002004008010021ac7c80100238b3580100200400801002004008010020040086b1f238b3588394cd39ef34e7bd5250f5f85f758ce0d6338067ce5)),
  (304542971,.cut (fun u => fastBit 15 u) (fastBit 0xffffffdffff70011)),
  (312300539,.cut (fun u => fastBit 55 u) (fastBit 0xfffcffcdfff11703)),
  (406174869,.cut (fun u => fastBit 27 u) (fastBit 0xfffdfffffff01071)),
  (41428726898,.density (fun _ h => h)),
  (6798,.square (sqDigit 0x801002004008010020040080100200400801003103758010020040080100200400801002a13a88010027824c801002004008010020040080100200400a84ea27824cec105a832d5a0cb56dca57c8a962b6a51ada9463e14f)),
  (100096,.square (sqDigit 0x80100200400801002004008010020040080100188ea680100200400801002004008010021e47180100227b688010020040080100200400801002004008791c627b687c19c0cf1fe33c7f972d0b5ca5674f4e1d3d3846acfe)),
  (13032,.square (sqDigit 0x80100200400801002004008010020040080100279a61801002004008010020040080100089dc9801001c7c42801002004008010020040080100200400227725c7c42f2e7e963b4658ed1a2259c77092a0a504829412fe40e))])]
def value2 : ℤ × ℕ := (-0x432e1ea56f360001ee2783acc3c40002e0668614a81ffffa3a61a08ede8000018f76e053dfc000018d341a060780001e68d5ff7ece00005bdb51fd4d5500012f9e2b8ff5a00001edf4b29e45640011d91c1bcf6a1ffffffc45e96b52600016be4c3fdef8bfffcb74b46ed017400044d2da970b73ffffefa993f2a7ad0001a6da2036e10e00018ae3c693dde800040c92a91aed38000000000000000000000000000000000000000000000000000000000000000000000000000000000023e5fa1eb1600000149c08dbc56c00005200dea472400007d1b08788b1e00005fdc8e3093f400002d81d3f6e9140000318bcbc721e00002c9e21d38ccd0001653c202e1eb40003651c25389c20000077636ff6b2380000632f18294b40000494206231f1fffffda121566b064000210d8944cde1000070d5f730a5a400000de97a20b8adfffdafa21dac34080008a2602cf0586ffffe047739d70ae000005d9db278f5bffffc216b9901cc40009b621f40140fffff5a3ed30ef873fffed72353cf75c400014cf271d2f9e7fffc34210b0dcc000013d1d4fe73c4d0000eb77a03a844000029ddd4897e53ffff839d64150452800046299eba3071000046bdb6669eb00000c10a3b0d24d00003615d4bf92c300009337bfeec6aa0000441d685a9131fffb7b4e6a2cd357fff6af16e90df1bffff759b35799081000000000000000000030cfcfb6db053ffff07b6510c7e37ffff67c7c5e8b1c000026de2b9de9c60001daae3e10a10c0000161101e8605ffff9ba0678425fc0001946958924c05fffe669839ee27140000789d2972dfdffffffffffffffffffffffffffffffffffffecbb2cef311c000114b213e01b7800018ac625eff5f00010bfa3d0b61ac00011a8fbb015d48000350e8ddc4bcc8000c1d1fc32376b00018a31b0b9b279ffffd3cdec74b1440000225e483be657fff521d4a1b6ecfffff8cce80b5e3f800000eac7326f05c00051a63f6ef834800036c83b305d7900001b007d681a31fffc6210cc4ad27ffffc205cc41dcc0ffffabaaec52a1b000004cc24bfd15e0000076c11454c19bfff8b545ae45be48000d76e7e501e85ffff8ab538a7c10400002d713b9f0de7ffffe754f446c99800000000000000000007653f22eb27800003e83144802f4000031ace108f42000096eb9a2352d400009db4c0bf32580000640348b0641ffffb44e8f94055d000039aeb1e07d79fffffcec598f97a00003c37050eb6eeffffe501a9462356800002194bb3bc3c00016f0f7a2d6a01fffee72a2ba8ce5c000640358e5d71cffffdb4b7251d73dffffba167194a86c0001e7eea22e6a97fffef773763bee1800018a3d093e0130001c1a2675392e8000105cbdfc96c07fffb5bc3f013b09ffff61a6471ca3fd00003370cb2d305bffff318382020b3400035fde45bed2680006f20779c99bb00032060a3a60337fffdd1692796fca800061bce953622a8002a8fc6b1476aefffff77fccb61c55ffffce5e4e1cc854000125535f74507fffd53a77c47d71f00085858171c5f7600007ffff2a5ed3bffffa7921a2a8fd7ffff80f8936e9e200006077d68abc5fffffde5e542ae1f80001def0c799c93ffff248fe31e16be000001eab1fcdf9e0006b8dbdf8858b8000048e3df8d55880005d9aafda105000000c66935576cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffadea6c1373cffffffffffffffffffffde205a61797cbfffee678bb2aeb4fffff5719a42990a0000100c8ea1bce1ffff42b3256f17dbfffeeeac64d78d97ffe9e01b1e329dcffff07c7bb24a9cffffec8f1886cf383fffd00247aafbf60000000000000000000015db58999ea7fffffffffffffffffffdba8ac529c9880000727f7295cd80000acb0e8b4778e000288d545a1d9dffffc2dde4dd0b05000002fd8bdc6536ffffb3e7080ed8edfffabb000cb29f70000122364afc2e8800060b7b65e491100001e082e910441fffe504161338deffffcc397c9177b77fff833c8e5851e600011cb3addad4f7fffe03e4b96b75b40001fb212e12479000043083ce77def00003468abea9c240010cef19bbbb44000068b1dddb590d0000459098299277fffef3486ea25cf2000081edca75b8880000dabe52c27ee80004f3583b4a27800016396027315a9ffff7e82854d70a40004f4a80fe3063ffffa003f0ba1f580001450c224ce177fffeab43a0859d9ffff81eab23553657fff40e86c3ca89a00027bcb3070e84200055a6b2aa262280000077209544f47ffebe09961b3e1dfffca500faf79c50000914cb064a2667fffc54de47dde2c00000000000000000000000000000000000000000000000000000000000000000002961af4b3cc1ffffcca826fc9a80000a905d316b729c000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8ac806744fffffffffffffffffffe00187cae191000004b8c5f31c1280001ad2eed228c4fffbed98b99e8ed3fffd807c41b0565ffffa1434e11eb56ffff9f17e92ba694fffcd34552feb377fff4ecd791b9ac4fffe6e0a23367ff6fffeb453791746df0000000000000000000013b64555554000003d1f62f34a67fff68bcebb11909fffd8f957b0ace3bfffa5e1aa2bf5203fffd3e3ef55143effff31b2d61b85bf00027838c555535a0001544c5bc346bc0000f53ab8234d5800037107b869954ffffdb07ccfb563ffffee02f1627a8b7fffffffffffffffffffd939584fc8bc00000c7de4c3ae5e00012d462e587fac00063b8777601ab00001b613ecff1b20001daaa80748ee5ffffffffffffffffffff77d719adb90fffff67525e0fb17ffff23d45ecdfed000027d6425d5a6b3fffc4b0b0b9f3f1ffff6056dfc36cd20000bbeba34e903200039acd52297227fffcbab8e04be417fffca6c89554168ffffadcd9c2a2e2a00011601e0b471c00000f8e95617ac000011166a8be9b340003aa7495cadd43ffffec7e3899725bfffadcb68343da380010ade4ceaab74fffffc64c0f0624ffffad37983411140000265ac1e3e61a0000aeec4cd14054fffe6990c8f66adc0000473385fa4d78000390b00856b058000914b6adbfad700013ab3a9ccca6c000063c03f26c6700006e36cb7cf71e80001d3486c7f452ffffb638ae4bcaa6000451750c8f73640002185f5ab5dc00001b396016887850003f6760a03733c00014b6e82c61ac0000c326e122229d00025b9bc5257f96000084d4bb121ee60005041951797c080002cc6a6f2dec38000ea570d3f01960003d058141bfc560001f80ad50d6e9400014b9ef29ac19000000000000000000020d81315c95d4000131c9372e8787fffdb68bd29adbf8000c78b393619100000204f68f2be9200045484b7d43d6c0001b5099cf6ef3000047d92382fc5d0000e4a583968d580002d3b100b2a39800022084a5087da7fffa9b49e60cef800006e463778d6040000f5db77adc4e400038c62c79068efffffad70fbef6a80000ebe11e92c66a000950a755241c7c0001077cec1124b00003fa585d6643400007637c5fa3f5e0000061c0b7ef6940000000000000000000000000000000000020d45d27f50c0001a5bc1534895c00052e17dee407f0000f900b165abdf00033d431d1dc18800000000000000000000a2e08793b140000644c25c88e52fffdc6a615a0b6900000db63e617bbeffffd480ec5bfe477ffdf9724afb4bed000139072462ceedfffe0d22e8e49c53fffb5d8dc491cac7fff129f0ba47185ffff9afacbc1f8c7ffff4d06278ebecffffbd16ab342aba00005ce915790f540000830a5247c7620000070ff977b48c0000e8c8b4ff0847fff7d513779f331ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe310c3683c7ffffffffffffffffffffffffffffffffffffd3172145b74ffffe36b78cbd6ec00009b8f251393d40003efe1e7666a97fffffd90898203a000036baffff5e84000084ab2d4539780007f4b08072da2000061a3b4f98abe0002bb37207560f1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff78505d65113ffffe0fc9c85fd580004fce32cb3eddffffec888228c509ffffffffffffffffffffda43a58ce890000000000000000000000000000000000000000000000000000000000000000000418ceb5ac72cfffffc38d5b0d5720001f66b62272bd7fffff06dc39d4897fffffffffffffffffffffffffffffffffffffffffffffffffffb020ce858cf80001821e26cd198000011d5d771c16ffffff4b41de6c3500004a83a189387effffb388745301a2ffffe95090a2bb640000768e6d618da4000ab95295fd5ea8000442934dfaca300000706e532d698000000000000000000000000000000000000000000000000000000000000000,240430939409588368)

def group3 : List (Bundle atHundred) := [
  (⟨14, by decide +kernel⟩, [
  (39030,.square (sqDigit 0x8010020040080100200400801002004008010028c3cb801002004008010020040080100200400801002124ac8010020040080100200400801002004009f322255c794c6c49b1aa3994ea21b2fd994ea21b2fdd52f5e2c47b)),
  (7462,.square (sqDigit 0x801002004008010020040080100200400801002a14fb80100200400801002004008010020040080100367f1c8010020040080100200400801002004004f6920aa23b650c6dc735f8f116db82ff8f116db82ff4bd09a5bbbc)),
  (14578,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004001e6624c793be1b9df38ec580100200400)),
  (156701311,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70001)),
  (122049521,.cut (fun u => fastBit 51 u) (fastBit 0xfffcfffdfff07551)),
  (150628823,.cut (fun u => fastBit 49 u) (fastBit 0xfffcfffcfff4ddd5)),
  (295172919836,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffdfff70001)),
  (245195711158,.density (fun _ h => h)),
  (2870,.square (sqDigit 0x801002004008010020040080100200400801001c011880100200400801002004008010020040080100186ad2801002004008010020040080100200400972eb9401c5c9994ef94d9f9f8ca2f299f9f8ca2f299a5aefde7a5b)),
  (1700,.square (sqDigit 0x801002004008010020040080100200400801000cebef801002004008010020040080100200400801001d1b1b801002004008010020040080100200400490c7d6bb66bf35ee6563658f26df9de958f26df9de9111291df407)),
  (4976,.square (sqDigit 0x801002004008010020040080100200400801002f8a43801002004008010020040080100200400801000fac6580100200400801002004008010020040071b78c1dda79157750337f6d2aca89bce6d2aca89bce72f292a5ad9)),
  (8658,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400089baf7faf3f7845480d0d80100200400)),
  (6698,.square (sqDigit 0x801002004008010020040080100200400801003a554180100200400801002004008010020040080100209bba801002004008010020040080100200400ab929a94c5d940d5a442eb824d2d9d261824d2d9d2617167ed831a5))]),
  (⟨15, by decide +kernel⟩, [
  (632,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040080185200719801002004008010020040080100200400801000f60e780054757c008014d1664008014d16640080077b11400)),
  (21788,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400cc29d53ad0533f62ec5afb80100200400)),
  (352469577,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0001)),
  (591495174645,.density (fun _ h => h)),
  (24600,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400ca9a534a6593585b0b61a780100200400))]),
  (⟨16, by decide +kernel⟩, [
  (703136,.square (sqDigit 0x80100200400801002004008010020040080100275a9e801002004008010020040080100200400801001b7bd0801002004008010020040080100200400801001b7bd092bcd18a2356288d6e24b16288d6e24b1b892c685c1a)),
  (14408,.square (sqDigit 0x8010020040080100200400801002004008010031cd8e8010020040080100200400801002004008010014f4808010020040080100200400801002004008010014f480ac1715973e065cf80f8b7465cf80f8b743e2dd2c0a09)),
  (7380,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801000770e38010020040080100200400801002004008010038971d80100200400801002004008010020040080100200400)),
  (226039654,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0001)),
  (232163463389,.cut (fun u => fastBit 49 u) (fastBit 0xfffcfffcfffcd555)),
  (112671764,.cut (fun u => fastBit 15 u) (fastBit 0xfffdfffdfffd0115)),
  (190312459428,.density (fun _ h => h)),
  (7764,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801003417402b2241e63d784b0c3df6f20ec4de00400)),
  (19378,.square (sqDigit 0x80100200400801002004008010020040080100285a53801002004008010020040080100200400801001c73b9801002004008010020040080100200400801001c73b9977d91869df61a77f0d4c561a77f0d4c5c35316b5421))]),
  (⟨17, by decide +kernel⟩, [
  (2208,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004da801002003bb801002003bb801002004bc8010020040080100200400801002004009b4eedddcbc32d2024041790114e29afd90114e29afd82ebf57ec31)),
  (27660004,.cut (fun u => fastBit 19 u) (fastBit 0xfffffffffff07551)),
  (304944267070,.cut (fun u => fastBit 15 u) (fastBit 0xffffeffffff70001)),
  (106606912984,.density (fun _ h => h))]),
  (⟨18, by decide +kernel⟩, [
  (12930,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200693801002005c0801002005c0801002004e98010020040080100200400801002004002da9012031780141a835f35f50020051f5f50020051f41ab8570c00)),
  (921400,.square (sqDigit 0x801002004008010020040080100200400801002004698010020020e801002004ef801002004ef8010020052a80100200400801002004008010020040041d3be77d2a3f6af95f12357ce51ca73457ce51ca734247cd39a70a)),
  (5372,.square (sqDigit 0x8010020040080100200400801002004008010020071d8010020046a801002004a5801002004a5801002005528010020040080100200400801002004008d529652d52410a414837b520a514a267520a514a2676f699d33b92)),
  (862,.square (sqDigit 0x80100200400801002004008010020040080100200436801002002e680100200486801002004868010020042e8010020040080100200400801002004005cd21a4342e65eac95971e56546a8d41d56546a8d41de3d0760ed17)),
  (13960,.square (sqDigit 0x801002004008010020040080100200400801002000d38010020043080100200492801002004928010020047b80100200400801002004008010020040086124a4947b8dae75ceb0473b182302c273b182302c2608b09616d9)),
  (150006935,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0000)),
  (570417686,.cut (fun u => fastBit 15 u) (fastBit 0xffffefeffff30103)),
  (160154488691,.cut (fun u => fastBit 63 u) (fastBit 0xfffeeeeffff1111f)),
  (306076187,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff10001)),
  (109347022099,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (4712,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020054b801002002b58010020040080100200400801002004008010020040080078b0f400800dba494008b2c7bd3ce374e1667131d800a32ba400)),
  (263128,.square (sqDigit 0x80100200400801002004008010020040080100200480801002001a180100200523801002005238010020056c80100200400801002004008010020040034348e91d6c3129dd3b8824eedf1be7e84eedf1be7e8105fa3f47b5)),
  (3892,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200671801002002c4801002002c48010020050e80100200400801002004008010020040031f4f29e2f280123a4703c6e5002005d56e5002005d5f888ad15c00)),
  (85034,.square (sqDigit 0x80100200400801002004008010020040080100200445801002001e3801002004f5801002004f58010020053c8010020040080100200400801002004003c73d67ad3c3eebb9770bd5dce3dc7f755dce3dc7f7517bdd7baf5b))]),
  (⟨19, by decide +kernel⟩, [
  (1061248,.square (sqDigit 0x801002004008010020040080100200400801002003a48010020040080100200400801002002bb80100200479801002004008010020040080100200400d7c9e13c5631bf9ff3fb6984772ae545b4cd00e01b3e800e35c6c6b)),
  (10588,.square (sqDigit 0x801002004008010020040080100200400801002003a08010020040080100200400801002001f4801002003428010020040080100200400801002004003c54de9bdacb2affdffe44b4d6a2d46f74be710e233721eced9dc28)),
  (24208,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008005874fc0080041b7d4008006972dc008006bf28c008004bf68c00)),
  (324354976,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70011)),
  (344449842956,.density (fun _ h => h)),
  (24568,.square (sqDigit 0x801002004008010020040080100200400801002003c0801002004008010020040080100200278801002004c0801002004008010020040080100200400e3a941285db031aeb5d33f80985f0bc833d8f69ed33f7f4df5beca1)),
  (14738,.square (sqDigit 0x8010020040080100200400801002004008010020024080100200400801002004008010020013e801002003ff801002004008010020040080100200400e00cad95eb810b90f21b7c8bb71ae34ab5f93e27c429a5727e4fdbe))]),
  (⟨20, by decide +kernel⟩, [
  (271437602,.cut (fun u => fastBit 49 u) (fastBit 0xfffefffefff4ddd5)),
  (191729877429,.density (fun _ h => h))]),
  (⟨21, by decide +kernel⟩, [
  (7664,.square (sqDigit 0x801002004008010020040080100200400801002003af801002004008010020040080100200400801002002f5801002004008010020040080100200400801002d8464bca5522ebec8bafb1aa3e08bafb1aa3e06a8f82a639e)),
  (648917318926,.density (fun _ h => h)),
  (1156,.square (sqDigit 0x801002004008010020040080100200400801002003c4801002004008010020040080100200400801002000c38010020040080100200400801002004008010030b6ce6ff889f53d07d4f4252bd37d4f4252bd394af4d6939d)),
  (6228,.square (sqDigit 0x801002004008010020040080100200400801002004fc80100200400801002004008010020040080100200423801002004008010020040080100200400801001d8bc5fb7499372884dca221a4dc4dca221a4dc8693716e2e5)),
  (1418,.square (sqDigit 0x801002004008010020040080100200400801002007338010020040080100200400801002004008010020048b8010020040080100200400801002004008010022334b9b51f69c45ca711716e9f4a711716e9f45ba7d0b68bb))]),
  (⟨22, by decide +kernel⟩, [
  (1212,.square (sqDigit 0x801002004008010020040080100200400801002006ee801002004008010020040080100200400801002004ed801002004008010020040080100200400801002004ed36b282503b7940edddb9fd940edddb9fd76e7f4fea8b)),
  (30967258,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffff7f00)),
  (70797213396,.density (fun _ h => h)),
  (196,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008008cd410eca90e11e6a00c070ce3e2bae295f2e5400))]),
  (⟨23, by decide +kernel⟩, [
  (16610,.square (sqDigit 0x801002004008010020040080100200453801002005a9801002004008010020040080100200431801002004a4801002004008010020040080100200431801002004a4801002004007e7522a46442507d8fb2e73b0b49693ff)),
  (91578550527,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffffff071)),
  (84357882,.cut (fun u => fastBit 39 u) (fastBit 0xffefffeefffff701)),
  (117500874511,.density (fun _ h => h)),
  (2958,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002006ad801002006a98010020040080100200400801002001538010020015780100200400801002004008010020040080100200400))]),
  (⟨24, by decide +kernel⟩, [
  (159730291245,.cut (fun u => fastBit 21 u) (fastBit 0xffffffffffccfd45)),
  (452992006212,.cut (fun u => fastBit 15 u) (fastBit 0xfffffbffffdff001)),
  (26026956999,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (2778,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008005ee006678010020040080068e002648010020040080100200400801003429998010032ed9c80100200400fbf17fc96170421b9d09e980053759c00)),
  (16282,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080150a0030180100200400801076001568010020040080100200400801002a13018010020e95680100200400ef54be7428def53a297a8dc16e85d0922)),
  (4322,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008002be001c4801002004008009b6002cb8010020040080100200400801003a8e3c801002c9d35801002004005ea8e1a6a8da172cee4573800ce663c00))])]
def value3 : ℤ × ℕ := (-0x8d7373bc7737fffa218859cc98dbfffda6fa8b5cf5effffce589dccaf25fffffe4252f3d457fffffc84a5e7a8afffffd49ce78eed3fffffdb922d9691dfffcb99ab5f7aca3fffef79ebfbad753fffc252e91265560000738daeac528dfffec78d823ea16e0001b32b504b1ec7fffe8898d33fefa7fffb03ba19aae3bffffbdbed8d67f600000307c98a5683fffffffffffffffffffffc848ac0d74fffff9e55d0245b35ffffc66524aae753fffd0595024e20affff75cae8230c85ffffd671317cf4dffffef5eecc344817fffb2400f74a404ffff90b83382131effffea623d27492dffffcbb62485e92bfffdccf28d7e3c37fffd8870bd59acaffffaee0cc8eef63ffffc71474c2466fffffffffffffffffffffffffffffffffffd9af2487cdbd5ffff8fed37d2cadffffe1eaa41934287ffe1ad5dd7c5a26ffff5a92aecffe75fffebc0a191fb3f7fffefba5d3ff990ffff21532624931cfffdca861a528a3ffffb999494558053fffa67ce1cd3279ffffccbc8a4442fffffdde99d88b2ca1fffefd2ea570916ffffeca184f2e5b1ffffbf62ca800808fffffffffffffffffff9b794de3e879ffffd47f0fdd7adafffec345203d389bfffffffffffffffffffdf6ddf693991ffffffffffffffffffffffffffffffffffffffffffffffffffff6d323dbde703ffff1021a04ca6fffffb5846fe5d0cc0000000000000000000750b4ba757038000605a925783b4000198a7b28035f900017bff020d5b5a0000fdcc25909bb80000edcc3487c6a00009f6ced258e1cfffc9d91bd753e23fffb5b94c38ab4fffffdef19e8c3579ffff8c5a7ce2280ffffd8e93c0fff9bbfffcb89f6acd2d1bfffb5d9f9384ebb7ffedf749f6dec36ffff6a8c6ab8f8f9ffffa036a689ef73fffe518e5c117e97fffe21c4d74deabffffffffffffffffffff2ec74680b7a3fffbe0a29f8cefcfffedd2db3d54e07ffffcdf5fdeeadc9ffff44256906f72ffffffffffffffffffffffffffffffffffff798391b0e39dfffff569f30def9ffff9d5d0da02485ffff63b99b500587ffff1ab14f41ccebfffe88a449e55d07fff97bdb0e1ae21ffffdf3fe8286b9cffffadf349fa222dfffffffffffffffffffc51f2f1d7b3fffff81f44f606e9bffffae4eca55a25dffff7518b58df08c0001526039553bd7fff66f07182078600001c163ccd13740000384d85cac70800044368573628f00001e207934134a00000a9adb5ea6cbfff7a728eb6d2d1ffffdc527d0c4b4f00000e220b0e99c800001dabb71bf02a000000000000000000020c5e0633c0c7fff865017782b120004472acb91b72a00028fb13dd22037ffffe42b091c8c000009be6212dfe10ffffde1edf2bb0b400026f946e1270affffdcfea126b6568000286353e1884bffffaa0de372053400000000000000000000aaf5a1cf7abfffffffffffffffffffeed4f95b22be7fffff6089d79326c000338a90b0b93e7fffd5dc422f072c00012b42aa7ffe5fffff15f11fc565780004b4b76491eb57fffe92819c910d800012d397aa827b7fffffffffffffffffffcea80324a6c900000b41a087a6100000ce50103e8997fffe03297339cc6ffffca9a7a6874047fffeb348213246200000000000000000000000000000000000000000000000000000000000000000000000000000000000461799dd6cf000065fa5d2e470800002d253053193f0002094f54ac2be8000c41d1d4efa7600006ad03563f1687fffc24828fb2ba00001b92eb76829b5fffe5982ba71f9cbffff9f2a6fde04780003268645e7b7f000089719cdeb4420004008f3cf1b6800002f84e634b6a87fff92143d7be632ffff888ba29387cbffff79df7043a67bfffbf9906f8f91f000104108d763be10000a0c2ca8f75f800061c0b5cc7b080000157772e5ad7a800162296fb8053200006740bdb4eb3200000000000000000004ceebaeb9608800025683cad3a88fffdcd1b200b3a6ffff1002a426d64affffd9f06393668ffffc09ed501537edfff98a8f80f7b1d20000702a6f8bf4b7fff9e6455bcdef7fffdd8db099c65edfff8ea732c2bf063fff943609c8a7fcfffef524a8ff07a2fffe5ed0c6c8ffe40000542b530ba1bdfffb23839c85550ffffe0c196fd3436ffff705028074d24ffffcfa17e0433f00000000000000000000af799fc574538002326520f959d500030ecbaa9f1a140004390f9a6042f40028434859c1af10003121b0f6de6a400000000000000000005d0910b718933fffad8539435e1dffff670ce1eea2b6fffdeaf090e48d27ffff59ea7d8d1d6bfffcaa1c9162838ffff5f188f8ea36a000026e848b0b035fffe77ea00dccda7ffe8364462b055b00000000000000000003a131414b8f5a0001dad0a5795d6c0004ae968aa54048000b08fe4231e3b00008dc99edbcb6ffffb780d9ed134500007e449940e38180032eb44245315d000274a0b2b8598c00140aba05d66c78002965ec0341c570000862df78a729e0004fdc8ae0420e600019de6e1c322ec001059ecbd37115000365326af0045ffffe2536e311a6dffffb7930fa74d18ffffe1d1a44e3c730000a6c201b1a0a200034f0f3d707b6e0000cf1db66eac2ffff845665644789ffffd8250790ac9c0007f763e37bf3ddffff83f77b5b4b50001a71cb8111803000129d34ea0202d0004c76608f4a07fffffdd26d76fb62800002af7908f36900002f22b11d0879ffffeb088c60243c000535dd5e2e90a80003aef832f018c80000982b4624701ffff416f3a610b200000000000000000000a14367ba35bb0000c9d06b4c21b400017730ffed5965ffff736a8e3e2ba800092fbbb9b36f0000066c3cebaf011ffffa7d13b90bc4800096ae812d8645c0000c5f867b2bcd80006dd637b8f89f0003455760594de7fffc8457d0efdb1c0002c1d37e63da38000c58f11d7f07d000071bcbe87b79c0001540b333f002ffffdf5c40ef3ab180002079da5a37ca000018a915bf127dfffe4d58ac6a456c0000ce7ee7d968d00007a3a7041cc15fffe3067f98e5f940000e6494e256a5ffffe6b52ea6417c80005d2b4af372bc000313eeafab630a000393e1457ab128000203d3c346966fffec50894b32aa00000c9b698e1381dffffdacb4965a2fffff43be14618a9e7ffece1dbeb67605fffbac4dc0bc5713fffb8715a0faa947fffc272f603ec5c7fff712d20a871affffbee739ee43a87fffd825694455f6c0004d7fc78fe95d00007f096033826c00000000000000000006c287f15cbf480003df233b20853ffffd50639836490000077c0f83c7f0800042a0c4e9d67300000000000000000000df02fbbe26daffff36c279d18191fffefca7a9540db7fffabc9d1f183b4000125d60a7cacbffffd2fdc10555323fff9b1b835b9e56ffffced7a86201e5ffffae2c4fe80ab7ffffe7711bcccab3ffffb04234b515340017df373a3b3c680005576217cc7ce00013d94e6f9b7dbffffacdb404f370000001483ede62acffff4057d9c3ee220003f2bdf67b98abfffb87c7935a2467fffa2dcd4dd220ffffffa6f9da1f072ffffb89e7c8e7181ffff47098930778800000000000000000000000000000000000000000000000000333e8d55ad9380000c3de6f9413fffffb3783874c35a000074681ec6d47e00065052ad748ab7fffa57624e59a0280008d0ee8c7d472000124282bf99e5c00005d8a8c5850bffffccae9bf2041b000050b048b9ea97fffd5ffb14fdb0fffffedc97a7fb8863fff96bdae2c93ac7fff1a1e8aa9eb6affff567407e2a0340000029c830d3ad00000ab99fb36b69000017a1541a8fcfffffffffffffffffffffffffffffffffffffcb7ba903617ffffdb3a9d88804bfffffffffffffffffffffffffffffffffffd0668e8803e5fffffffffffffffffffffdeebe8aedaffffb8870f269eccbfffbec32eb17d4afffe5db49bb42017fffdbeaa08df9287fffe5c8826b4fc9bfffa2a648a5dad2ffffe74e76c78af5fffe72b54797c0e3fffdf443052e59d7fff1043849e95357fff6d53765b05fefffee3cfa4a8d76c00018b6ffd3f729ffffa26103e10e97ffffff41028748cfffffa0a84c906b7bffffffffffffffffffff4627576da4cfffc1c5552cc32d1fffc9a9a0416d83bfff80c22519ba6f7ffe24c3dadc9b02fffd5e6d2ce37773ffface28a5ccbe33ffff61dec4fa3d77fffee2dbaf9dc6bffffd8e65333265cfffe65013a721211fff7e4e33e862e03fffb10a9870ddb27fffac94d994a6a1fffee756aedca6f1fffea6d37160112bfffaeeb733fb1a80000206e8d40f6dfffff14860ebfe5bffff8ce6951a57a4000011ba6692f63dffff904cc26f86f6fffff3943f01aaf7ffffd2cde92406bffffead43a044926ffffe0a3fe4c80760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,290482318484663158)

def group4 : List (Bundle atHundred) := [
  (⟨25, by decide +kernel⟩, [
  (14304912,.square (sqDigit 0x80100200400801002004ab801002004ab801002003ab8010020040080100228302801002283028010025659280100200400801002003f2801002003f28010020043380100200400956fc98136e956fc98136e7570cec9124)),
  (3649378,.square (sqDigit 0x801002004008010020033880100200338801002002e880100200400801000b4347801000b434780100116d32801002004008010020054380100200543801002007348010020040067150da3e3367150da3e335d1cd299451)),
  (12976,.square (sqDigit 0x801002004008010020035180100200351801002001f88010020040080100291db780100291db78010034bdfd801002004008010020030c8010020030c80100200451801002004006a2c32dbd976a2c32dbd973f1146febfb)),
  (9321926,.square (sqDigit 0x801002004008010020056f8010020056f8010020034b8010020040080100200595801002005958010020038280100200400801002004c4801002004c48010020069280100200400522cf135c00522cf135c0096a5ba3f400)),
  (2736894,.square (sqDigit 0x80100200400801002005c9801002005c98010020031e80100200400801002005f9801002005f98010020036380100200400801002004f4801002004f4801002007348010020040046ec3103c0046ec3103c009c43324ec00)),
  (8854102,.square (sqDigit 0x801002004008010020016f801002006918010020040080100200400801002004d18010020032f80100200400801002004008010020065c801002001a48010020040080100200400d2269197c002df97268c0080100200400)),
  (98642,.square (sqDigit 0x80100200400801002004df80100200321801002004008010020040080100200632801002001ce801002004008010020040080100200430801002003d08010020040080100200400642f40e74009bf0c31940080100200400)),
  (228516,.square (sqDigit 0x80100200400801002006c9801002001378010020040080100200400801002eedf680100111a0a80100200400801002004008010020052d801002002d38010020040080100200400d934b6fb73426eb4d050cc80100200400)),
  (964,.square (sqDigit 0x801002004008010020060a801002001f68010020040080100200400801000eab1e80100315ce28010020040080100200400801002000e28010020071e8010020040080100200400c143898f5163edc7a712ea80100200400)),
  (1564,.square (sqDigit 0x8010020040080100200551801002002af8010020040080100200400801002329ae801001cde52801002004008010020040080100200546801002002ba8010020040080100200400aa3518d736355eaeb2949d80100200400)),
  (6289012,.cut (fun u => fastBit 11 u) (fastBit 0xfffffcfffefff011)),
  (1128844736208,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (48020,.square (sqDigit 0x801002004008010020037e8010020037e8010020052f80100200400801002af5cb801002af5cb8010021b949801002004008010020033380100200333801002001a3801002004006fcccee5b8b6fcccee5b8ba5e68ca4fe0)),
  (10564,.square (sqDigit 0x80100200400801002003b9801002003b9801002004ca80100200400801002ee378801002ee3788010002c52a801002004008010020046680100200466801002001ef80100200400773199bc65f773199bc65f9947be9533e)),
  (65216,.square (sqDigit 0x8010020040080100200018801002007e8801002004008010020040080100200520801002002e080100200400801002004008010020079f801002000618010020040080100200400fd018570400031e7e9040080100200400)),
  (27578,.square (sqDigit 0x8010020040080100200760801002000a0801002004008010020040080100314642801000ec1be801002004008010020040080100200545801002002bb8010020040080100200400ec1517217e8140aecdf01880100200400)),
  (2744316,.square (sqDigit 0x80100200400801002004a2801002004a280100200164801002004008010020065180100200651801002007e880100200400801002001d2801002001d2801002001c6801002004006bd8b8d7c006bd8b8d7c00d398e80c400)),
  (23550,.square (sqDigit 0x80100200400801002003e4801002003e48010020077080100200400801002006108010020061080100200260801002004008010020035d8010020035d801002002998010020040083928cf840083928cf840012159ed0400)),
  (119322,.square (sqDigit 0x801002004008010020054b8010020054b801002004708010020040080100322b8e80100322b8e80100339cd880100200400801002002e2801002002e2801002001e780100200400a96b89c7192a96b89c71928e079e6c0cc)),
  (139384,.square (sqDigit 0x80100200400801002003c5801002003c580100200503801002004008010025b51a8010025b51a801001f41d2801002004008010020039580100200395801002002668010020040078ae568d37378ae568d373a06998e9699)),
  (25634,.square (sqDigit 0x801002004008010020025b8010020025b8010020011b80100200400801002004f9801002004f98010020014480100200400801002002f6801002002f68010020055580100200400b4b42983c00b4b42983c00dcaaaf5e400)),
  (44096,.square (sqDigit 0x80100200400801002000e18010020071f8010020040080100200400801000f81b28010030864e8010020040080100200400801002002b98010020054780100200400801002004001c2ae4d904ae3f51f277b680100200400))]),
  (⟨26, by decide +kernel⟩, [
  (10141948,.square (sqDigit 0x8010020040080100200400801002002c8801002003328010020040080100200400801000843cf801001f2baf8010020040080100200662801002004868010020073480100200400590cca43734210f966867379eebf39eb8)),
  (10552724,.square (sqDigit 0x80100200400801002004008010020022d801002004dc801002004008010020040080100392494801002885d08010020040080100200400801002003cf801002003a280100200400ba6c9218c5e1b8bc2001596d88c353c00)),
  (1673614,.square (sqDigit 0x8010020040080100200400801002001cb8010020040a80100200400801002004008010025ba278010020a16a8010020040080100200400801002003ae8010020010d80100200400c6afda296f3692fb2004aabb3a59ab400)),
  (126889421,.cut (fun u => fastBit 37 u) (fastBit 0xffeeffccfffffd45)),
  (75315690738,.cut (fun u => fastBit 39 u) (fastBit 0xffefffccfffff701)),
  (1139158168192,.density (fun _ h => h)),
  (218,.square (sqDigit 0x8010020040080100200400801002004da801002006018010020040080100200400801001081b98010019b47880100200400801002006838010020031c801002004ac801002004009b58058e4ac420cd83b1c93731e0e4ace)),
  (22314,.square (sqDigit 0x8010020040080100200400801002001a38010020046e8010020040080100200400801003a74808010027960980100200400801002004008010020038e8010020038380100200400cbae4a3947d164c3a0011d7007df71c00)),
  (4055900,.square (sqDigit 0x80100200400801002004008010020028480100200305801002004008010020040080100030bc4801001efb9d80100200400801002006e8801002004a4801002007e880100200400508c16527e80c2f7e7eefc788e777e750)),
  (86932,.square (sqDigit 0x8010020040080100200400801002002a9801002002ee80100200400801002004008010004b3b1801001e7b6f80100200400801002006ed801002004bf801002007a380100200400552bba5ffa312cf3e8e6e6762dbf73713)),
  (4458,.square (sqDigit 0x8010020040080100200400801002005f0801002002c9801002004008010020040080100137ded8010027eaea8010020040080100200400801002004e880100200108801002004004214dd8c6f8b22c0e000cc42745b9a400))]),
  (⟨27, by decide +kernel⟩, [
  (35740012984,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (8010,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801f201c400801f201c400801f4018400)),
  (4484,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020035b80100200400801002002688010020040080100200400801002004a58010020059880100200400f607fcffd8c0a180700a7480100200400))]),
  (⟨28, by decide +kernel⟩, [
  (31412993,.cut (fun u => fastBit 21 u) (fastBit 0xffffffefffccfd4d)),
  (52109032,.cut (fun u => fastBit 25 u) (fastBit 0xfffffeffffdcf0fd)),
  (375101807553,.cut (fun u => fastBit 47 u) (fastBit 0xfffffaabffdff105)),
  (304492689,.cut (fun u => fastBit 47 u) (fastBit 0xfffffaabffdff117)),
  (240028408212,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (24820,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400800576001178007fe002648010020040080100200400801002002c58010029dc0080100200400d4780774d9c80096e002c8b4b0029c400)),
  (6810,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008015a2005aa801386006528004ea004fb8010020040080100200400801002309e1801000f0841801002004009c24eb294fb954fb351ce27d8cc671256)),
  (14356,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080165e003f6800b1e006908010020040080100200400801002003f380100206c00801002004004d34e605170800122003fbf7100202c00))]),
  (⟨29, by decide +kernel⟩, [
  (634,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200448801002004488010020048e80100200400801002003b8801002003b880100200372801002004008016852fc008016852fc00801cd066400)),
  (3662636,.square (sqDigit 0x8010020040080100200289801002002898010020024780100200400801002004a5801002004a5801002004e180100200400801002004a5801002004a5801002004e18010020040051329652d5e51329652d5e48f38670f34)),
  (4446,.square (sqDigit 0x80100200400801002006b48010020014c801002004008010020040080100200102801002006fe801002004008010020040080100200102801002006fe8010020040080100200400299bfb7f400d684088140080100200400)),
  (13980,.square (sqDigit 0x80100200400801002003838010020047d80100200400801002004008010020067c8010020018480100200400801002004008010020067c8010020018480100200400801002004007079f33e4718fa610c238f80100200400)),
  (7882,.square (sqDigit 0x801002004008010020029a801002005668010020040080100200400801002003b9801002004478010020040080100200400801002003b9801002004478010020040080100200400534ee5dcf2bacd11e238d580100200400)),
  (7882,.square (sqDigit 0x80100200400801002004f1801002004f18010020028780100200400801002002e6801002002e68010020070a80100200400801002002e6801002002e68010020070a8010020040061f46a8d40061f46a8d400af23d87b400)),
  (121157326,.cut (fun u => fastBit 7 u) (fastBit 0xffffffefffeff701)),
  (19620856,.cut (fun u => fastBit 11 u) (fastBit 0xfefffefffefff071)),
  (34515,.cut (fun u => fastBit 11 u) (fastBit 0xfffffefffefff011)),
  (170948362542,.density (fun _ h => h)),
  (80902,.square (sqDigit 0x801002004008010020028e8010020028e8010020025d80100200400801002004a1801002004a1801002004e980100200400801002004a1801002004a1801002004e98010020040051d28650d3951d28650d394bb3a674f3a)),
  (2873618,.square (sqDigit 0x80100200400801002005c9801002005c9801002007e88010020040080100200528801002005288010020053c8010020040080100200528801002005288010020053c8010020040046eb616c40046eb616c400030b1162400)),
  (4844,.square (sqDigit 0x8010020040080100200103801002006fd80100200400801002004008010020050a801002002f680100200400801002004008010020050a801002002f6801002004008010020040020742a85185dfabd97b67b80100200400)),
  (9262,.square (sqDigit 0x801002004008010020056180100200561801002007ae80100200400801002004e7801002004e78010020053e80100200400801002004e7801002004e78010020053e8010020040053ec658cc0053ec658cc000a4b0961400))]),
  (⟨30, by decide +kernel⟩, [
  (110902880,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffffff070)),
  (249958956,.cut (fun u => fastBit 7 u) (fastBit 0xffffffefffeff700)),
  (486333522,.cut (fun u => fastBit 39 u) (fastBit 0xffefffeefffff701)),
  (14072456,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffefff033)),
  (30645415198,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (9146,.square (sqDigit 0x801002004008010020040080100200550801002004d88010020040080100200400801002007788010020059c8010020040080100200154801002003ea801002002a9801002004000f2ec9d9275cdd09612df7788e2dc5bf3)),
  (22682,.square (sqDigit 0x8010020040080100200400801002002f68010020070b8010020040080100200400801002001648010020031380100200400801002002b1801002004e4801002007dd8010020040051093927083e14bd57a9f7ee7c2784c63)),
  (4162,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080010fdec00800083f040080008feec00)),
  (2686,.square (sqDigit 0x801002004008010020040080100200433801002005748010020040080100200400801002003688010020042b801002004008010020055b801002002d78010020039280100200400a0b682d044d706770ee01a858cb1962a2)),
  (3518,.square (sqDigit 0x8010020040080100200400801002005cb8010020052280100200400801002004008010020078e801002005af801002004008010020017e8010020032a801002001e3801002004002b511a23235d48e99d33f1832bfd7fad8)),
  (368,.square (sqDigit 0x8010020040080100200400801002004b3801002002838010020040080100200400801002003128010020033580100200400801002003b280100200395801002003ac80100200400f26a8d51b3973b8630c297a890c618ac7))]),
  (⟨31, by decide +kernel⟩, [
  (12724,.square (sqDigit 0x80100200400801002004008010020040080100200266801002004008010020026680100200400801002001bb801002004008010020040080100322bec80100253ac380100200400c8afb253ac3ccd41ae335eb8cd7a0ca33)),
  (552148983,.cut (fun u => fastBit 57 u) (fastBit 0xfffefeffffdcf4fd)),
  (264474524551,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (6858,.square (sqDigit 0x801002004008010020040080100200400801002001898010020040080100200677801002004008010020040080100200400801002004008010001981b8010010819280100200400f9bf96f866e8010014da3facb70600400))]),
  (⟨32, by decide +kernel⟩, [
  (797255265,.cut (fun u => fastBit 57 u) (fastBit 0xfffcfcfcffdcf4fd)),
  (245857668180,.density (fun _ h => h)),
  (1566,.square (sqDigit 0x8010020040080100200400801002004008010001f77580100200400801003271e2801002004008010027b3838010020040080100200400801003e3886801001fec0280100200400810fe53b4c834b8a987c7ab10ce600400)),
  (2314,.square (sqDigit 0x801002004008010020040080100200400801003befa48010020040080100318648801002004008010033ce248010020040080100200400801001fc3f8801002c154e801002004003ba71602c050fc15d3aaaa31477e00400)),
  (2556,.square (sqDigit 0x8010020040080100200400801002004008010033de20801002004008010013dab380100200400801003316698010020040080100200400801000c11dd801001fc3f8801002004007f6fec17022b1b554d59a4f9bf6600400))]),
  (⟨33, by decide +kernel⟩, [
  (251290,.square (sqDigit 0x80100200400801002000cc80100200400801002006a580100200400801002006a5801002004008010020024f80100200400801002006a5801002004008010020024f801002004008010020024fe6856caddb12b76c6d8c00)),
  (252520145068,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffffff00)),
  (40899497041,.density (fun _ h => h)),
  (6604,.square (sqDigit 0x80100200400801002007b3801002004008010020014f801002004008010020014f80100200400801002005f5801002004008010020014f80100200400801002005f580100200400801002005f509bac758a0bd6282d05c00)),
  (2337910,.square (sqDigit 0x801002004008010020010180100200400801002003198010020040080100200319801002004008010020055a8010020040080100200319801002004008010020055a801002004008010020055a202c658cd5a63356aad7e8)),
  (8762,.square (sqDigit 0x8010020040080100200251801002004008010020035c801002004008010020035c80100200400801002004e0801002004008010020035c80100200400801002004e080100200400801002004e04a2d71ae4e06b938270683))]),
  (⟨34, by decide +kernel⟩, [
  (1113206,.square (sqDigit 0x801002004008010020011b8010020040080100200566801002004008010020056180100200400800b8e00488801002004008010020056680100200400801002004638010020040080100171c8823759ab3463ac322244670)),
  (4294024,.square (sqDigit 0x8010020040080100200734801002004008010020063380100200400801002006a48010020040080100200524801002004008010020063380100200400801002004ca8010020040080100200524198734e6b362b8b716e400)),
  (248950415776,.cut (fun u => fastBit 43 u) (fastBit 0xfefffefafffffc71)),
  (623228829548,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (135562,.square (sqDigit 0x801002004008010020078d801002004008010020067780100200400801002006cc8010020040080100200532801002004008010020067780100200400801002004fc80100200400801002005320e6624c4b04268b3967400)),
  (3303400,.square (sqDigit 0x80100200400801002007e880100200400801002006ae8010020040080100200739801002004008010020056480100200400801002006ae80100200400801002004f78010020040080100200564030548a930918ea714e400)),
  (15972,.square (sqDigit 0x80100200400801002006e680100200400801002005f48010020040080100200677801002004008010020051680100200400801002005f480100200400801002004a380100200400801002005162348310635d312ba975400))]),
  (⟨35, by decide +kernel⟩, [
  (860,.square (sqDigit 0x80100200400801002005da801002004008010020050b801002004008010020050b801002004008010022e2b080100200400801002004a1801002004008010020029b801002004008010020029bbb528685a9ba16a6d5810e)),
  (213472512,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffffff00)),
  (107046626,.cut (fun u => fastBit 49 u) (fastBit 0xfefefffcfffeffd5)),
  (328611894,.cut (fun u => fastBit 37 u) (fastBit 0xfffefefcffffff4c)),
  (380568044990,.lower 200 (fun _ h => le_of_eq (Eq.symm h))),
  (848,.square (sqDigit 0x80100200400801002003f380100200400801002004aa80100200400801002004aa80100200400801003cc60880100200400801002001cb80100200400801002002e780100200400801002002e77e672e552e7954b9f043c5)),
  (210,.square (sqDigit 0x80100200400801002007d9801002004008010020015680100200400801002001568010020040080100225549801002004008010020028680100200400801002005618010020040080100200561fb2a18ab5612ad586a48cf))]),
  (⟨36, by decide +kernel⟩, [
  (91101887196,.density (fun _ h => h)),
  (588,.square (sqDigit 0x80100200400801002004008010020040080100200528801002004008010020045f80100200131801002004f78010020040080100200279801002004008012be003c480100200400801003103458014a22fcf74f2f11a2c00))]),
  (⟨37, by decide +kernel⟩, [
  (8568,.square (sqDigit 0x80100200400801002001538010020022a8010020018680100200400800c7a0020c800fd6002f8800dfa001c08010020040080100205a8e8010027137a8010024128480100200400bad21a8434ed5b5cafa4b2cf55f320400)),
  (982254,.square (sqDigit 0x80100200400801002005df8010020049e8010020010c8010020040080085a0040d800db6003f3801bd20040080100200400801001b6a768010010b58a8010037a4008010020040093d629f9c00bbe9da06c0021900200400)),
  (77800748790,.density (fun _ h => h))])]
def value4 : ℤ × ℕ := (0xc424b83c399e400000000000000000001913b1eb49d9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0365b4519e2c000532c859e626b0000b743da524f90ffff88145b4c2badffff5392c07a50800002a8877e6d791bfff6e778d7f94437fffffb703d960b7fffe4b1da470b7dc0001d85fee8a54fbfffad541939a1d47ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed4d39ddeed5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe5e5e464ea627ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd6be72ccdb9bfffec8a0b4cfeab7fffe734189ddd65ffffdb96267060e5ffffffffffffffffffff6cfc3784ef97fffffffffffffffffffa1842cd1abedffffc626a75dad3bfffffffffffffffffffffffffffffffffffd2882171d398fffffffffffffffffffd5eee837c9a5000000000000000000000000000000000000000000000000000023058715e5c7ffeed3160b96dd4ffffd9261caa5ad8fffffffffffffffffff111afc5029a3fffffaa34215c94fffffb7f389fdda19ffffb30c512b6185fffff03b09d6d5a3fffee53cbb6f17cffffb8ae3ceb47f60000d8de2d9b51a7fff04ae6b5028dd8001cc2eccc22ae7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8d94c6dc5e00001d7991fd281c8000d63e8878111600014d89c410f4f00000b1672715576400054341451581100001539769993b30000eb58ba3c2733fffff84336215727fffee5df5d0e2bf00002a0680116d3a000377d0090b6c3c0005a8103451c12bfffde213902c0770001470ba7ebbd25ffffdbfd0c8f6e3c00000000000000000000e10d4535751ffffffffffffffffffffffffffffffffffffffffffffffffffff77464ed50affffec7b214f4eebaffffffffffffffffffffffffffffffffffee946a8b69f12fffffffffffffffffffffffffffffffffff8606559c72faffffff475156b4128001696e12be3e4600053b89c2b28e580002934c19eea48c000100b9b46943f0000d1bdc5a50739fffe0cad167aa8e9fffb104559e57eefffffaa312527571fffeeb3eb69c24bc000315ca9fcc6ffdfffc7959ad9aff53ffff006d99abdbcffff7feea2497a81ffff6055dda32df5ffff9d111e937753fff6f2e1d8ee10bffffe18270ba373f000188793eafa82fffffecf165a233fffffdd81f5569beb7ffe40a886fa7cee0006a8ed30ca81580005636d50cd9617ffff1e41c21ed620003231bd1f01b3e000cfaa642b0a54ffffffffffffffffffff7d2cf3069cb9fffff797455b1ef00000526ef06bb98dfff60ac154634567fffc55d32166fc20000e1eed560bd9e00018800a386a15a000165266f46e75c000000000000000000000000000000000000000000000000000459db6d4681ffffd0970d90f384ffffba29f61961b7ffff6df0b1af2617fffb8938b88fff5ffffa93685040544fffffd4d696992cdffffd43e3312dc540000ce5ced4a142800008d28f983078ffffda9a73bbddabffff35c417bd454bfffd404cf6d8f5affffbae29c931167ffff9ae1c8f3341bffff74e5a18dc51bfffffffffffffffffffe94764bdb281ffffe4207aa1f0b3fffff96dae887b25ffffa3a27ac264680006072e44b9eacfffed7b0aaebbfc80000dd4d5bc580b600007b2d4c5535abffeda39399f6192ffff7e4d8962477dffffd31212c83ba3fffcd70e4799a0dffffb0001a8a147dffff63fe0bf1962cfffdd0fe6e9af0cffffd404cf6d8f5affffdfd163fc9f667fff883f494d95ed0008121355f6a15c000ec47b1d3d975fffe3c3cd4cd59247fff8db89b6ceb6c000824db11b6ff9ffff669a88703bda7ffffde843f7af5a7fffa51e51f4fc4cfffffabcb1d40a73ffff294e3601fb6400063e71beb41b5fffd2c4124dd333ffffc582df5055779fffab41095f82093fffe7b476a1e6f5fffc2035b6ecf653fffdb75a4b683f9dfff71f7c93c22ae80004358c5374d458000aed0b4e316d50001db94aa2af60ffffd23825aeb7a9ffff45af7c18a8f00000b7c2ccbb25bbfffe1e50fe85ac97fff818f4a006d1000000891b9909e6e00000000000000000007427e9614cf10000246a4ae9db8ebfffd33f7ad03a677ffc821ec2d97021fffb2f1b190a860bffde20c0844b4e8ffffe986017ffb1dffffbaf36d1fdfaffffee07350edeb5ffffd8e91f3b64407fff5eb7a245966cfffe8d23d736e4cbffffe613b34f30d3ffff2a07140ce3affff7a19f8f9ee3c7fff26e15463c81ffffe36ea8b220beffffe2833bd78f587ffff012ec3f64ad7fffe8b7db7735b0ffffe6529b744fc7ffffb732aaa4f86ffff814a4eb076a9ffffc9d2abf3016400003c532e6e83a1fffd962ec8009da7fffc930b228cf26fffedec2a0cf162afff9269cdc2398f3fffc27a819430f23fffc2e02967b9cafffe949bfaefcea9fffa0eb01c74f08ffff9b68536f61bf40000c624ada22200001521636de9d10000324eaa9537f8e00001f2773f4732000019760aaee566000189bc952de22f00022e9f397fb8dbfffb18ed59ebed33fff31e7fbc51e12000071af4a03e68efffb7b93c7be607c0001f3685800f327fff5584671991d2000025b7f0f1829bfffd487660c84c800000272356b0bb6fffffda89b3bd281800152969b1f347dfffff782e81b6b440008baa8e27f2f380002330f7c696ed80001fa47596b3a40002c4ca07eead7a0000d1870b6d79bfffff013bcd5c3938000060db80daee2fffd50ebff60217800016be5504ecb300001522c92b35a90000a29ee90d02e40002db82b33d837800032f47ae58e1e7ffe4369c95d4a4dfffe72ceb07b00780003a7fbbad1d754000016bf33f2a263ffe8e0d6c53a5cb7ffbe8848426dcbcfffa00e8dc3113e4000239393626d47c001947c4e1870be80002158bb0de15100093ae589a20e53fffbb8865081db23fffa8dfa9f02e1a00033db73aadc6e1fffec40d68c8fcd600045041a1188c8400162e2d508ddb1fffee3b0d4711da70002b394997d0cfa00007b69a47b9aa0000624742d2994100010602471af2650005ebfbb9c80193ffea3b8913ad453bfff55bbf04d3d3f800566a14460f63c000318b1df7e939800146a200a01b26000231c7518f45e2ffffc463f804b24200034c01ec1af743fffe2790f063aee0000259cac089ce5000005ce6aa8d0a000018807f1f87b73ffff2dc7ce7a69d400060f7e6ad26207fff1771d554af81fffe4939382532040001bf49c72fccd4000a50dae11e545800050173fd1b234000011155d461607fffe14f08acd50680001242e3bba75600000359bffaa54dfffd44e6d94274c7ffff7024cedbce97fffa0dd369e683bffffce5ddf69560a000316d28fc9e94c0003c993c31f9814000179e6e2f5d6a7ffeea044185e016fffbbfc65bcc22d00003144616248e00000825f6db6862100072f3812c98798000133349f4f67f4000c74620cc5e18c0004eb0b7058fa780057999ca4100b100044c9299e5d0b20000aac0669f9cfffff97e31bb28cdaffff524973db6ff9fffd4913a0f11970000084c326c4b75ffff81b5be7e30e50000847a34d2e4600000949a434f58b800001b7462f74cd80000d711df889797fffeb1d55c48f78fffffde98a18b644000449e1730e5f200008e41ff5809a70001032538c76b0a000409ff2963f68200026f7cc80d25b8000d701e54883250000981169fffa900003752c3f26c727fffbcb91b66ff4ac0021513f9b745fa0000736dca588b870008d4edba1dca3800039f8f88270b5ffff9ee4fef412810001154d4117f4a1fff944f538b9e25200000000000000000001282adc2be220002b27dd1891aca000171c8cf02baa1fff8b903badc63380036130fa8e7fdeffff4cbf107249a10002e3763245dd180002331ad41f0b38000468d5f3a79ddfffff97b3113118a0000e42210f555bffffd58f57ad02cdfffff656e77f98bcfffef8ad3c8e9fb5fffb8060590f8863fff44b804dc05307ffe70fb5896deb60000aff09ae3c91000003cc3ac8ab8080008e67953d16817fff28d09cac02ba000021ca0c61af3affffd475b25a0ecfffffbc538cd57acc00009c4c6b50aa48000cc0ff784c84600020ce4ba51689bffff89a0bb75d2440004638fc6ef29900006b3942f25886fffff58711ac39c8000000000000000000000000000000000000000000000000000000000000000,484413855930614114)

/- The packed code assigns each occupied unordered pair of traces an index.
Zero is reserved for absent terms. We store the weighted vectors, the
six-vertex relabeling witnesses and the action on indices of each
nonidentity automorphism. The Gram entries are computed from the vectors. -/

def pc32 : ℕ := 0x480000015000000000000000002846000119300000000000000015804400c001100000000000000b5526c272b900f000000000000000000000000000d0000000000000000000000000e8b00000000000000000000000a800900000000000000000000068a0d07000000000000000000000000000000000000000000000000000000040000000000000000000000000002000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d19f2e2bd628c97acd2960000000019b261bb5c04778c9214000000000031e0b8027c576c51120000000000005fb75674374bd09000000000000000b34e64170b4f8e00000000000000014a5c06eb0f0c00000000000000000253f6cace0a00000000000000000003e6aa4d88000000000000000000000009cc860000000000000000000000098c050000000000000000000000000b830000000000000000000000000000
def pz32 : ScaleData := [(24354,0x8df6314d86315ff4d88a77527523ba33268168174ad1a8df68197fc1581da226314d8681c1597f81da226315ff4d874ad1a81da2281da223bb8d18a77527523ba5c57c67c6ab7dc05c57c67c6ab7dc062154b6a2975869b1862154b6a2975869b183605c76216a297554b869b186216a297554b869b18360afb5c77a1b0458dc3958dc394afa3b7a1b0458dc3958dc394afa3b505707ad9707ad9892800), (26124,0x9fb8157268155a972641d7d57d5850d7a8ce8ce860a6c9fb8ce794639770a2b8157268ce639794770a2b8155a9726860a6c770a2b770a2bbff35841d7d57d5850672672672b77642672672672b776426458cc6eb7a88947be6458cc6eb7a88947be818a146456eb7a88cc8947be6456eb7a88cc8947be8181cba1459f8317599557599558768b659f8317599557599558768b687d8b174b8b174b7ef800), (16084,0xe33a8e7e8a8eada7e880f8d68d69336239079075a0686e339075b280f8946d6a8e7e890780f5b28946d6a8eada7e85a06868946d68946d68b258b80f8d68d693397768f68f7609d597768f68f7609d54e66d5abc792a976874e66d5abc792a976876e62774e6abc7926d5a976874e6abc7926d5a976876e65ab2777eb6be63872d63872d8848677eb6be63872d63872d88486759abeabb8beabb88d5800), (13514,0x7a39a27cd9a27037cd68369b69b8e186e6f96f953c7f67a36f98188db6339b49a27cd6f98db8186339b49a27037cd53c7f66339b46339b48fead668369b69b8e18c89ec9ec8bf6748c89ec9ec8bf674815784a2471b7e5796815784a2471b7e57965ef82b815a2471b7847e5796815a2471b7847e57965ef8f982bb7e8d47878f57878f56607c1b7e8d47878f57878f56607c198ebc44f2bc44f224f800), (2084,0x1ed60a87060a47f87098554d54d96a6119f09f07b88561ed9f0b098b4c27a3360a8709f08b4b09c27a3360a47f8707b8856c27a33c27a3386f86898554d54d96a88e7ce7ce5b482688e7ce7ce5b48264669a667977882974d4669a667977882974d7f75a44666797789a682974d4666797789a682974d7f72185a4adf9128855d08855d07d15a1adf9128855d08855d07d15a17a9b27c1bb27c1b45f800), (11074,0x800c47b6b3b98004958008e571b8008005a1a5f8008008005a1663800ab95f8c47b6ba5f80099d547a083b9800495800800ab95f8547a088008008008e571b80080067198f80080080067198f800800c622dcbfdbea7388eac622dcbfdbea7388ea44e2e039e403416d248c871639e403416d248c8716bb2800d208008004a88eeb587128008008008004a88eeb587128008008005ca6b7a36949800800), (9500,0x8008ef6387118009c8800af350d8008008467ba8008008008467c48006ea9d28ef6387ba80083c91662e7118009c88008006ea9d291662e800800800af350d800800698968800800800698968800800b60ae555187577b838b60ae555187577b8384c19bf4a0aaf78b51b8857c84a0aaf78b51b8857c8b3f8006418008006a34c495db3c8008008008006a34c495db3c8008008002ab216d55dea800800), (2012,0x80062c63c9d48009c4800b264da80080087678a800800800876349800aa8cc662c63c78a800cb755833a9d48009c4800800aa8cc655833a800800800b264da8008006eb9158008008006eb9158008008b26c8a3f758e569c38b26c8a3f758e569c3a1046574e5c18a89381aa63d74e5c18a89381aa63d5f0800b9b800800b247144dc8ec800800800800b247144dc8ec8008008002c4ce4d3c31c800800), (8656,0x800a6382e59d8007d28009066fa80080079a8668008008008668008b5b881cf59d7d279a74b800478e31a6380082e800800478e31b881cf8008008006fa90680080047bb85800800800b8547b80080057870747fa4b8196f3a888f9b815b57e790d800800a88b815b58f97e790d57847fa4b7078196f38008008008008005de882a2277e800800800800a2277e5de882800800800800800800800800800), (50908,0xe518bf6368bf68463684787087093c800a5ca5c8446311af5a48008008ab6d57419ca5a48008008ab6d574197c9ca7bc9cf75592b75592b8008007b97907906c448082a82a657716b807d67d69a98ea77470b95379f71f73788c8f56ad8618e18c980080077495379f70b71f73788c6ad8618f58e18c98008008003a271796078196078181c7e7c5e8e96a087f6a087f7e4819800800800800800800800), (12264,0xe3b55a73955a3a07396df7997994ce800463463c7a7381c5b9d80080080f4d8aa68c7b9d80080080f4d8aa6c608c73868c87f1b287f1b28800800921867867b32e37361361c8ba741c9c9fc9f37558c7f99c59a89cda8ea4880763b6586335725b88008007f99a89cd9c5a8ea4880765863363b5725b88008008007cb475a89aa2a89aa289e970835b8b57755e57755e762690800800800800800800800), (8292,0x5cc661e346611ffe34e027187189e0800b9cb9c723546a344648008008e459099f1cc4648008008e459099fe011cc8ddaba71ca7071ca708008001fe8e88e862067b4d94d95dc2e9985b27b27a24d17a518eb88e858704d2d5af7157727a88fc2d3800800a5188e8588eb704d2d5af7727a87158fc2d380080080090d3b65d06055d06053a77e66f3c4aa309fba309fbc5981a800800800800800800800), (5616,0xa99923a0c923838a0c47e98f98f92d800719719b3288e5678e78008006904c76dd5f48e78008006904c76dd7c85f44ce772970b39970b39800800b826716716d388f26a26a7817db771d96d9687f82569c3fa2464265915ab964c06dbabdaa6fa5580080069c2464263fa5915ab964dbabdac06a6fa5580080080083e9ee37d85437d8547f081b7c2612c837acc837ac8107e5800800800800800800800)]
def pg32 : Array ℕ := makeGram 105 pz32
def pp32 : Array ℕ := #[
  0x0,
  0xb435210,
  0x6524301,
  0xb514302,
  0x0,
  0x0,
  0x6504321,
  0x9523410,
  0x2423510,
  0xa523401,
  0x9513402,
  0x0,
  0x0,
  0x7523410,
  0xa503421,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x6214305,
  0x25453210,
  0x19453201,
  0xd352401,
  0x6241503,
  0xd321504,
  0x1c452310,
  0x19435102,
  0x1c420513,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x13352410,
  0x12352410,
  0x1a542301,
  0x0,
  0x1e542310,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x3432510,
  0xa421503,
  0x0,
  0x11532410,
  0xc354210,
  0x9235410,
  0xe532401,
  0xd523401,
  0x0,
  0x0,
  0x14532410,
  0x13523410,
  0xe321504,
  0x1c351420,
  0x18531402,
  0x0,
  0x0,
  0x20453201,
  0x18453210,
  0x1f542301,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x17542310,
  0x0,
  0x0,
  0x0,
  0x0,
  0x1b453210,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0]
def pd32 : List RootAct := [(0x2310,0x59a74a64b950603f7d7ac51932345daf423c6cf9ae569f16265c98eddaab5274d870b161c17dc376cd5a3d78edd395ab15aa52a19b262c17ae4e98f9e3a70d9a4a911a24280c982e3868c16284880e58a9426488901e182840608080), (0x3201,0x68cb8f3e4cd8b061bf7ae5db76acd19f4274d992ac56af56a53974a4c88b123c6870a0bf80f9ebb78e9cb86cddab44a892234280f9c3c74d9a325d9b160c97ae5aad52c52a13984c58a9222509901e3868a12305880e181820a10080), (0x2301,0x59992a9cba505fc07d7a8d8932345c9f5a2c4cb8eed0af1e367c99adda9d36ad4870b160c37dc366ed5a3d76f1d393e70f1d36692a2488d0a0325d6ab54b14a866c58325eb93984c3868a12305880e58a9222509901e181820a10080)]
def pool32_0 : List Key := [(0,0,true), (0,1,true), (0,1,false), (0,3,false), (0,4,true)]
def amount32_0 : ℤ × ℕ := (0x193b5effd313fffff8dc5ca68a6c00004867414c8c0fffffffffffffffffffffffffffffffffffffffffffffffffffff2d1f3927e30000178c075f1b91fffffdbc4579ad41000002efac6de223fffff3d2fd8c3a67fffebfd9f1758b4fffffa7fccbdb80dfffffee1490177e3fffff6c68d30fe18000085e10b35b1e0000000000000000000041fbcfc5c91bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebd096059717fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffae62933fa18fffff8b1db530c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000382d798cc77000000bf3563bdb3000007ec9cd909adffffe96e61f82c380000000000000000000000000000000000013fa31a73cae00004b21288e738fffffd9b94d3a3d180000426345002b10000110d5976e0da00000c43de038efbffffc8e118b4e14000002e3ffc082a8fffffe4ea5c5fe94000000000000000000002ccd627b37cfffffffffffffffffffffffffffffffffffff97e812f459bfffff190286975bffffffebe34d6f78ffffff4d2ead9d91ffffdef35eb35760000016b40194b8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037d63acb3e7ffffd83b7c327d7fffffa7f7154e177ffffe8b03ff2b0cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5c65e11b2efffffee3dd53aa0400000000000000000000007d947a2013ffffe8d2462e91c0000022682bce733000000000000000000000000000000000000304b536334bfffffc00a0f0580900000255a0bbadb3ffffd319682336c3fffff0e94b9c7030000000000000000000000000000000000000000000000000000000000000000000052380da8478fffff8d6ea77f04c0000158870f7095000001040ed7c5a6800002266fb751b0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbb54d52f0b60000000000000000000034387411fefffffffffffffffffffffffffffffffffffffde9ad316fcdffffffd527956ad08000067e1b02a9edfffffaa947ef29fc0000000000000000000010968335b1a7ffffd99f89a1c5a0000042b7dadd6e7ffffffffffffffffffffdfc081791d88000020511b38a9000000d3a29515b30000005dc2c1939a000004971c0b2a47fffff44d8b961ab9fffffc36f55fb2280000054a9e4abf43ffffd56bcb88d82fffff86c308ee2b8fffff2bc4497c5d000003c81af3afae00000eea3d8029ad000002f85968e7fbfffff5fa09b8038e00000c15857e3bd40000c982a37c23fffffffffffffffffffffffffffffffffffffffffffffffffffff85d1a2e209ffffff7141677b92800000131a931483cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffae7f93353d2ffffe6e234d61546fffff25a810a37d600000c5ec7e3dcf200006c4039995d0400000863a44442ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000324c29ca0d5000004ecff5f1ec90000000000000000000033e83c5eea27fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa42787a6318fffffee91d4d35d000001381974f98500000000000000000000000000000000000002af01cb03bc000000000000000000000000000000000000235a94cb76000000373a57cbc09ffffd3b0cbd94c9fffffc78e778620c8000089451aa3b3bfffffdd90846e354000002c933e5fe4800001f51d4374a9fffff59acdc1bd42fffff2301b3b42380000194af4e36a5fffff819ff91fff57ffff44c01b792d6ffffef2eb3596b4bffffffffffffffffffffffffffffffffffffff38f689a3800000b46f828bd26000000000000000000000377a385ddefffffb705feabc9bfffff7a805779483fffffffffffffffffffff2e7264dfc280000cb7c71e8673ffffef47aa1696c600001fe014f61f800000194069aea93800003a54e6161d400001bde2bef750800003259b39ce407fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef4000872f8000001747fdb4cb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019022eee141fffffa1d532ddf07fffffc63ea0c97bc0000000000000000000000000000000000009973afc1d6bffffd84bed46ba57ffffdc73162297e000000000000000000000000000000000000000000000000000008b3c66d761000002f1709ebc67ffffe897c8516a77fffffd6e4de76177fffff9a8d167267000004ee9a61a5060000169c7790ebfffffffffffffffffffffffbf5dcdb07bfffff2bf818e1941fffffd5edb6a4747fffffffffffffffffffff452fa0dee90000000000000000000000000000000000000000000000000000042abc0441d00000085d4e27d44fffffffffffffffffffff13d772b83b4000000000000000000006b0c7a5411afffff171e26388edffffffffffffffffffffffffffffffffffffcb86cefec8c000009c690920c96000014ea8a40275400000000000000000000000000000000000000000000000000005fe1fcae98400004e86a0cf4e880000370986f8de2000009a1d1ad609e000033570525e6d000009e01bc8cd03fffffffffffffffffffffc0ed52eca980000291647ac603000006a2bf3d8118800001b11f23fb4400000000000000000000000000000000000006e7489fac700000580a5e618d20000037aad2107b9fffffd4fa294ad9800001a9537594f4ffffd3c8094c60a2000001dd32ddbc61ffffe4eb24a527c7ffffeca4db27818000001e0f890a39200000000000000000000051e297ff117ffffca130d19fc8fffffee8577c1e73fffff8775e9862e0000004ee5b342047ffffeacd185217a7ffff79f81eb458afffffb0c0592343000000b39caba9558000000000000000000002be397a2795fffff5da49c4c4ebffff4d6783da8940000007bc4cc7110fffff93a56ebf15ffffff2398a42d3bbfffffffffffffffffffffffffffffffffffffb9c074ffe000000c782b3e4f1bffffffffffffffffffffd8c44632ad0ffffff850eb297c0fffff63d283da7bfffffd216a4b822280000000000000000000084ccb54fbb780004cded0b94492000024d6520a89d3ffffc0584533d8480000ca7bedbb642fffffef819a302420000000000000000000000000000000000000000000000000000000000000000000151ccd717acbfffff322905a9b47ffffec9107af879fffffffffffffffffffff0a7773f00ffffff9a364b013f4000006b39368909dfffffa0a180164080000118486d31423ffffa009bcfc29b7ffff9f3a0a610f800000135850cae79fffff326914d350bffff88e3b8ab8ca8000293cce7cb540fffff72863a9bea60000045ff021f2e20000161f49fd7bdc00006cd823eea8a8000015a63ed6be5ffffffffffffffffffff9f7f5718de6fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcecf0ad2dbbffff8fcc0e22b79000000e601d39858000002a91edf992bffffb825704e8f9fffffb4e26c4c5e800000d25038694ee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b7b6cc79ffffed440b7edf77ffff94bda14ca93000001e98cdd17c97fff9d83aa0a4febffffc766ea82e42c00001462ad612c40000000000000000000000000000000000000000000000000000000000000000,70117712750356816)

def pool32_1 : List Key := [(0,4,false), (0,5,true), (0,5,false), (0,7,true), (0,7,false), (1,1,false)]
def amount32_1 : ℤ × ℕ := (-0x17dea17e594fffff80d9f0c693e0000153ef9ea5fa00000637c71a7ff0000002c6a6784dae000008e229c4e69c00005a0989eb4d440000077a8be2ff800001b018fbb54e9fffff40c4fbcfc4e00005b323799153fffffb42a6b4ef7480000c3d262213e4ffffe3f5eecc5e91ffffe82d99f1c2700000304b3d0ed2bfffffe68d87557ba0000130b983ce3f8000007a4c762ed24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0bcab8fdb200001c497af272c00000143f148bd047fffff87b6fae74c00000fa223f265f600000000000000000000cccde117d6a00000e428f29e7aaffffc5ae23350261fffff8c211092923fffffd000d55dbffffffffffffffffffffff2458dd72c5fffffacb07859ee2fffff508c1eb6bbe7ffff870dcc998700000b47a60db2221fffffc16241c2d87fffeff27af6f1817fffd12b1ab0e474fffff62e3faa9060000015c800269ae80000628385d783700000958e972a157ffffeef432c530a400007d2020dff3abffffd6cbc8a37a17fffd1dc76c0b5cf00001b6c4e759c5600001a8c393b04780000d462f9ebba6fffffe74826b427effffffffffffffffffffd7076cea839bfffeff0e6ddcd56fffffcc32b5bc766fffff59c4e3b366bffff6cc2101383400000546b21ae128000000000000000000001c595643533fffffd05441281df3ffff290d87547117ffff58798fe5205fffff88d7bd12107ffffb7f0fc29bf9fffff6c480e02c7b7fffff5e2671be1400000bd87f702c1000001e0ce41efe740000000000000000000000000000000000000000000000000001c3a9ca936f400008260c58073d7ffff8220478d16000000edd7829bfa8000044545a39a08bffff8fd77d609b1fffff457c0f85f47000001e7d395fd0fffffe0a5601476ac0000cb7e77d3d5700000c00522292f10000275b639367d6000016f6f0592acc000003fb30339da7ffffc60f038ccea00000e7690fa8943ffffd3f33373406fffffb9e441d3513ffffeab307312f590000002b69adfbcbfffff42fad2501d8000015cfb504674000009fae8084d83000000000000000000000000000000000000000000000000000029f84b873e0000010c7bed64e51ffffffffffffffffffffffe30616a877fffffc1b3251f700000012d85d549f8000001fba94457abfffffb8f0157bd57ffff9f70cd9f2ceffffb107938bb707fffffef76a9b3330000099c07f024b18000185e9f5adb25ffffe3cb8e81b0abffff36c1806ae92bffff610369105e07ffff56f5f385ea6ffffd91d7f91ff140000256d999270b000009b969d51d79800005e30b35f77e0000224ae58ce647fffffff3cd9822080000647c94b19918000095ca961fc8d00000a0e9bdf6c0fffffe82564a566fffffff419efacd9a7fffdc3289d10cd6fffff03186d425ce0000564fd045f7ffffff885f9220c8d7fffffffffffffffffffffffffffffffffffffffffffffffffff1ac68bfb3810000211f0d89bf2dfffff9376fbf5398000000000000000000000000000000000000000000000000000000000000000000000000000000000005a5ffc94837fffffb13d0e256e1fffffdd023c1e19bffffe37311b7c6bfffffeab72c0a07b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016ce2affdaabfffffffffffffffffffff922eef713efffffc4c15f42a85fffff769e98ee269ffffca91c1974d90000047940a38ad4fffff124871cdae8000005f6674b62e2000002da5a6d932ffffffffffffffffffffffffffffffffffffffffffffffffffffffc740bc4f5c000000000000000000002f956e722fdfffff2a1cb11113bffffb8395b4e0bdc000014d443e5a7000001b5179746bcb0000166541ba69000000319e210917bc0000185b409270effffff8a2a286e2dfffff05d5838d2d9ffffffae8a1aa6e8000081978de31177ffffeb247585d4e000004607ea7773800001aef44307bf80000761bbe1ffee000000c496d808ebffffe1b92066f383ffffe5213c54d40000007972d4c39a3ffffe61df0f4ea81fffff24900f70923fffff4bb26af4f5fffffb83d551029f800009c855536d1bfffffa2a2738bd75fffff9655993d2b7fffe99b778e147cffffeb52f4f1d6c0000013c937778bcdfffff9fdf681edbc0000453b01cf5ab7fffe9bb8017d40b0000007d448df061ffff25edd5eb3d98000015bee1dedc300000b6b08093907fffff69e6ebd780800004ee9b8751ea800000000000000000000000000000000000000000000000000000000000000000001660dd7bc50fffff8e19d7e965bffffc4b1131866a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ebadd84d51fffff7f6cadd7cc5ffffeb7bc8cd348bffffe37b27f66f10000049746f55a1000002b772f7795dfffffa0e626d001c7ffff88027fee6a37fffffffffffffffffffffffffffffffffffffffffffffffffff6db3079757ffffff59fff6e860dfffff2a108c14b43ffffff380b7972e8000007406d295777fffcf31ae673401fffff6ac4107d493fffff4fdb9ecd4a800004f36fbc85c9000006756494320dfffff8697fa6d491ffffffffffffffffffff6e0d7f9abe500000149a0d14c1bfffff4ad5cf9b10c00001c823abbee80000040d7ff73a4cfffffa52425b0d3affffffffffffffffffffb21b7d02571bffffffffffffffffffffac7b20c1f71fffffb2880af4b39fffff40182bc8404000022f4b2db2a10000035cea35317bffffe760f84f1cb1ffffe1d6569fc24c000018f851bacdc7ffffcf0d8cd4ed2000000148127a067ffffe7bca4df99efffffa27175b5a08fffffa5a3ec2c9fc000005131725c5fc00002d448bf0a55fffffd4c1f27989bfffffffffffffffffffff0d13f430963ffffdadd1297a2f8000075943f4670b80000e0011ff455b000004f383e9e8a7ffffce7efff133e7ffff59b797e8c3800002fcf32849b4a000008830968c3720000140665abb513ffffe081cdbcd0300005b8b40c06e42000005ed9105a4ac000015e9c4d7743fffffafe96f252d5ffffe437972f54ce00000b5f316e91d000004e8e78ace5afffffaea5e3b43effffff9a2885c73e000002cbef5da00cffffff9e4b83149400000279e591e0c100000523dfd57f8cffffe3ce6f30c4ac00000bacea8c648c00000000000000000000a2794e99c4700001bac8b87f50c00007265bb253ee00000670e22900e000000a00b10b6b13fffffe724d08df6c000050a5ae3c1474000058ac97da700fffffff6256d5281ffffc79560fb2dd0000098b8661e974fffffdd53dae7a08fffffadca521016e00000cf28a91e17fffff4d16113399c00000000000000000000032552315464ffffe56e8c3679f1fffffe3941e8819400000484710e5297ffffa247924de88fffff5b2a5bc46480000000000000000000000000000000000001c8fa3e8cb4000030e0f707dd56000031f4122eca17ffffc407df1035600000f8dc2311e42000000000000000000000ca25cd591540000af5e7aa9a0800000fec517cb325ffffe41ac0e43fefffffcd433911d810000103b361fa9ba7ffff07b82010cf5fffffeb539db4cdffffffe1fb3bdadf00000511eecfc084000008d3005de5a0000001a566283d3800000e19d376212400004a7c430f0998000044907d0b2e380000000000000000000007763f04530000005b67dc7190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000414a34192380000219d1f1bdad000002d3a869ddc20000071878e66837fffffe15ee4012b8000063997b983fc000003e324a27199ffffee34b15ec3bffffffc8f5eebd67fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9f6a610d06fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc4ec93b534d7fffffffffffffffffffff1a47c7c647fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf0dd6df02fffffe0b3c9f4ae6fffffe1e0a879db600000463aab3539c00003be6fd2606a800003a49fcbaba2fffffffffffffffffffff4e2f1762527fffffeddca453cf000000000000000000000000000000000,168108076203361160)

def pool32_2 : List Key := [(1,2,false), (1,3,false), (1,4,true), (1,4,false), (1,5,false), (1,6,true), (1,6,false), (1,7,false), (3,4,true)]
def amount32_2 : ℤ × ℕ := (-0x4bacdcca785c000000000000000000001b8f13d7e14000000000000000000000000000000000000000000000000000000000000000000001f127179dda000004f842c3a8cdffffd59b56b429b800000000000000000000a46826d5dd3ffffdc80c3af4a9fffffaa67e57b4227fffff1a34ee59cffffff81bcedb2cedfffffb2e97c920ac00000dbe2fffd8abffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9b5cad79bd2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067fcb9e2028000010d4e572652c00000891abdc9a60000010086928a7d0000000000000000000019ad397eab1c000000000000000000004886cdc210d000000c1e6b06396000000000000000000000000000000000000091e38f00a10000000000000000000000aa5a77618bfffffffffffffffffffffffffffffffffffffffffffffffffffda6e1547ee8fffff8b185267196800004cf220b102affffffffffffffffffff9b12ed3b2f67fffffffffffffffffffffbfe01cff4ffffffb1aa551e29000000385142495e0000000000000000000000e7886be6380000087e7a32bd55ffffa30f9245a3dc00006944c3c309b0000000000000000000003eae447b9a4000005cdddfa35b0000008ea1388807000001f48edd4e5fffffff1756d91f32000000317f755d0bfffffc9dca78a51800000eba42130f900000038a6ca146e0000000000000000000000000000000000004d4b5e6eba9fffffffffffffffffffffe9f4801ddb3fffff1c1534ed6a0000000000000000000000000000000000000cf00218d00000000000000000000000001fd9cf71600000f38c504a15e00001a8536dcecc400002643ac2f17f00000127e7cce99f000006979ceb6582000000000000000000001be435c984f0000042594098e3c0000071028312c2000000a1af2e2c31fffffffffffffffffffffebc234f97ddffffffffffffffffffffffffffffffffffffce1d321b7cafffffc15a3a0fb01fffffc244c0bb810000002f349eab15000000000000000000000382a349f826fffff6ec8be0c846000005532ef79533ffffdd23c7a1288fffffa15953ad014fffff93a3365ce11ffffe5d714180efc0000138780aa1540000029688366df30000092b3a3da606000000227fe90b10000008e2714c1207ffffa7e0ab078470000068d79626f2e0000017fc45df6d7ffff72637be077b7fffff90aa405e688000041259ac1e2e00000b47c5965b2c00005766c7888dcfffff60841186a7b00000bf5da382adc000045e1a72121afffffef4de84c27000000db0f81ad581000017a5aba0b9c600000316c53bdee7ffffbfd45403681000004cd35aae422fffffbbfcd6547c9ffffe7c9c95e31cc0000032a32fd67d800005a0d4ce6df600001fd36bb21d70ffffe640f6dde6fdfffffa2571a39be7fffffe2203e3196000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a5d8dcfb14000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec8759704fffffffffffffffffffffe05304b00f8fffffffffffffffffffffdd5c0ae08927ffff8d297a910acffffe83726dd61cafffff114f321cb53fffffd483ca9aa57fffd988a729f910ffffecc26451c22c000000ac472a444bffff614ef84d699800000000000000000000000000000000000000000000000000000000000000000004e60f9571c800000862be0720d2000000000000000000001f722d6c97900000198f80c3368000032f9dab8c186000034b7d534ba84000019494f1df7b000016d7d99fe4830000241b0a19026c000005f9525c8d44000006ba37eaddd8000099a82e9af58000005dfa07bdece00000292442a95280000000000000000000052528007b23ffffe1f7bd6832d9ffffe3723214a183fffff85bab5af2ffffff58d56c1dc29ffffedf51dedc997fffff8c17f35241bffffffffffffffffffff92398bf8cdcfffffc80abed4309ffffc93802bb0a5bffff8d8b4db7dac8000040e3761842afffff51faea21b97ffffbf7569370957ffffe586c1d9a270000000000000000000009cd26acbfddfffffa15c6fbfe4400002314d49bef4fffffa208c211ad5ffffec3e4bcf6c8fffff38171d95d97fffffffffffffffffffffffffffffffffffffffffffffffffffff02a341a78f3ffffec8d4ce6c8cffffff98c1fde699fffffffffffffffffffffb408b67d517fffff75378fcb80fffff2e8aed9f203ffffffffffffffffffffe80ddb43a6d3ffffffffffffffffffffec0c5b40832fffffb8d28532baa0000194e83e59cfbffffbfe186cd8bdffffff929b1f3285fffff7cc8d3e215a00000745239fca5fffffd23a8d6e7bd7ffffde63ce998a7ffffd517f527e77a00000cbb4169b0bffffff524514f0787fffffb14bd77d14fffff5493251eee3ffff2cb358f6760bfffff7a19eb53ca0000024af8a226a3000002f7046e989dfffffed0c7126b2bffffe2a3241c252fffffc57347cf99effffffffffffffffffffffffffffffffffffee30e37f2b77ffffc5f6da075f80000009121b69e53ffffb3de19dfdf5ffffff5aecd835fafffffc3875a7a1d2ffffea2facd2170a00000a96af51ffdfffffffffffffffffffffd2da30bd7f500000189d935ed61fffff0cb392d5f8000001348a9181807fffffffffffffffffffffc76eae13c6000000000000000000000e522d3dfdc7ffff753635dd675ffffe29c3c94bcb5fffff2cf2ff24177ffffb3250a3fee17ffff787da10849effffebe641231f37ffffced2ae01cf5fffff21d02a3bd5d8000084b5783cb7efffff973905a75240000000000000000000007093ccb099fffffd511522b6160000204245e23a3bfffff9cbff7ead800000b6b682f1797000000410c21a82700003e4b965fae2000000f0a5d385323ffffa150abe7229fffff343e88dbe92ffffe1337f62d749ffffff8328cdf3f00000cab422ec50e800006aa3461897400000b6f5822f1e6000015a6ebaf500000001d2da5d49737ffffcd0f2368ff600003153204d83c5ffffbb9fedd3de2400001317eac3f3dfffffdeb52931b660000162015cf63dc0000cde2b43eab840000a9fce3a08de8000050aeb27adc00000788c158b16a7fffff7261ff4e565fffffffffffffffffffff66d8358aebfffff340816325ecfffffa5c229c20b3fffff9519ee6338000002399c606f75fffff5c87ca8a095ffffcb5b0c356067ffffb6a0e4547af8000000000000000000001651712086bffffe50005d15322000003da34b12a47ffffd4f2e07646d7ffff2ebe759cf9bffff99905bf821d3ffffeb2d63818e380000196ae9361f3ffffffffffffffffffffffffffffffffffffe54d81fe1af7ffff96ac4645d1200000997ed797d15ffffffffffffffffffffdbb243060610000134d88a3cbe900000d08d5409b3c0000075b35c20c5400000d2bb204567800019ce3f86a7a70000162a39a923c7fffffe55f71a6179ffffa7ae7b3e18cc00006a3af20fcb480000a6cb43abc42fffffd89831d15f9ffffcdc52909b73c000021465606676000002afe27f75c200000051c8f17cf7fffffce53dbef03fffffd5ac11d0c78fffffffffffffffffffffffffffffffffffffffffffffffffffff594fdf8012fffffdf3f053a4320000000000000000000000000000000000005d458b63349000044e9c8fc555dfffff28a47cc6e0800006007ddc020080000587da534963000041f787a2b3c200000962bdba3e480001b667f4856a67ffffd5c7515ff4cffffc8c15218979200000000000000000000000000000000000017f7296a1abfffffdcc1bc33f0dfffff6a87e977884000097dd7fc70a40000058eaa4965cd00001ef6c2f2bfec0000000000000000000052ddab106b00000000000000000000005867c2e1f80000009c0e818b0600000141b51de74a7ffffffffffffffffffffd41c6c27225fffffdcffcc642a00000f25b78e1167ffffffffffffffffffffffcf5761e1e0000007993b6f81b80000211a5f3d09b7ffffd0e538e6d49ffffffffffffffffffffffffffffffffffffe74b13a6b88c0000cdf0f257d3400001406cb3b4becfffff9135ced7d1600008de966d4001c0000296ac3de4058000002ee2a245748000000000000000000000000000000000000000000000000000000000000000,210051289606610296)

def pool32_3 : List Key := [(3,4,false), (3,5,false), (3,7,false), (4,4,false), (4,5,false), (4,7,false), (4,8,true), (4,8,false)]
def amount32_3 : ℤ × ℕ := (0x5e33766cbd7000008b7902f2eefffffb6656422b42fffffddfeec9a1ef000000e6b0d049b2fffff7f1d83ddb2fffffe629e805a2c8000031ce402ab8e80000e1812a4503a00000460c01b7e4800001b429e4ef80000004d5e2e08f6d7ffff699476d8c110000125a96b391b800002cd27a0607840000105be025af70000043c82b5fed900000916bc021b2000000ab8fe04b53fffffffffffffffffffffffffffffffffffffffffffffffffffff2c24316de3ffffff3fc38790cbffffff5e2145009ffffffc007886c9c5fffffa2f346181d400001857ea102598000005933eccbc9fffffffffffffffffffff8eef485b91800003768df1fef3000009b3d3eeb98500000c4a1da751abffffff95466249d200000000000000000000a51cc4ccecfffffffffffffffffffffeea9c686b96ffffff8080df7752fffffc733d1887697fffd9eab0908b0400003734318ad243ffffc84cbca6d98ffffedf6f2f08e07ffffe96caf56348a0000612f1c5bdf57ffffd6f14fdc61a800003bd2800a72d00000a68018b0e80000006c9e0fbaab7fffffe8a8e2964680000ef61ff89a7cfffff055de6be36e0000131c03113c4fffffd35a385788600000365dd236cbfffffdc57d1f3c208000037dcf44dc9d0000040f9b7fe13e80000039fba6f22b7ffff89eaea9b6140000238aa833dd07ffffca6698d81be00000000000000000000185e9e493404000001dab2f83758000001de225fb567ffffd4ff55993d400000caa3743d97ffffffb8be8eda317ffff7c44c1ade2c000011bfe5fef447fffff2361d6043a7fffffdac2c825d5bffffffffffffffffffff4ae3a4e7ce3fffff44f45e624f7ffffeff0aedd182bffff9c2b40129d2800008341e54ae3efffffffffffffffffffff1d1cc4863980000392be7ff8548000009a5177df6fffffffffffffffffffffee866066ac7fffff23d386508bfffffff11f280179a7ffffb67006662a5fffffeb0763fffa400000132d14fd8c7ffffac71c028ce7ffffe5a50911b9bc0000098962881310000050761084b8bfffff2d0f681f9abffffcf1dc1ad4ec3ffffbd00e94ee5bbfffffd3d5c25c48ffffffcc4cc01bd600000000000000000000034bae3e5d5fffff6b6b13cfd94ffffeca02219c639fffff56ee11ed11dffffd8b58d20ced400004536a8a0b2efffffa5e6e8e3c24fffffe23b30d0e53fffff46917022043fffff336ad26eb5ffffffe937bee35a000023bc5f053a2fffffff9e7c2917d3ffffd1576c80056fffff54351b992b200000bd858e29211ffffff89361441d3ffffbfb7544fd8d00000e1c7fcf21bd000011ec4287c8b7ffffdc49b45c7a30000051188881b827ffff3125c5050d5ffffb5ab5dde6cdbfffffc9d0bf2915400003adae7f8cf1000003da862b0a10000002813cd09f67fffff5cf2c26e7e8000019533c9552cc0001658ccd907a80000064bcff2db3000001c7e82ea1ebc0000f755dfc086d7ffffe033c76d80bffffede8a48e23e3ffffda77af1abaafffff5225a0bc416fffff24133eb3869fffffdc0aeb8bea80000402db7f185380000448e6ef0ec3ffffffe8d5a15d700000089f7b362f2c00000871f0abbd7800000737253a978fffff5e88f6c07e800000da4696b836400000989876e7b23ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5961da7bf800000089d5e8c4f400000510a28b5357ffffd86b8e2bd6d000000fd05b354f1fffffcec18227d88000013e39c93fb5c00000000000000000000106e86a7cf1fffffc7f2171aefbffffee76fbea27efffffd15243f60cb0000018aff31cabb000018e76b93ba760000110c551c561000006c0bd3286173fffffae0c634d140000247e366214dc000003357b5056500000cb3ed2b8834000001f3034a11bf00000998c05d89bc000015777ac172040000000000000000000017a7359ebe5ffffe2063c3be6b80000052a9e26d3b800001c05e7325b00000022621ea38f4ffffef5b0e282aac00000411df502d98000070a344cdd1d800003ede3d70242000010942228a20fffffeffe2af5e8cffffffe7f79f7872fffff9b9c94e3e3d00000b456bec2197ffffedfef1d3039ffffff685cd0daa780000690f854a3ad00001792856a8ae8000008779d81ddb000000bd2954876500000622e78509abfffff5d72e7edcb7fffff2a71266362000003102b27e3840000062460936735ffffea4f5c7857e5fffff2dfd13e16540000084b77c29270000086f0636051effffff76b5afc9d400008e4547632067ffffa022f49c85a80000eb76e6a1c2a00001a06cae21657ffffc2f77f96c4b800001224ad0555580000022a0d35ec1fffffeef17e7c35600002f138b19061000000996e12973200000765c642bb5000007ca5452abdefffffffffffffffffffffffffffffffffffffd5d2a493fa20000076a73f22b4fffffd3d3d87ceff80000465d02b02a9fffffffffffffffffffff59fa2c487dc0000033ef992da78000076830037d6a000000c76c811e20000022c6a8f7e9d400001b582dd4e9e3ffffff8a953eb38ffffff732c316d88ffffdae5e0e064d800004ec29bf2c15000004edaff4d38280000b8251d74a9a000013fc99b61b480000129928c6a99000001068379b7db80000cd6a08a9913fffffa4f19dd2493fffff8007826e487ffffe7295f71d16800003d86b343d59ffffff1e374cb68400000085eeaf762fffffc6386875d5900000627b0307d3dfffffee87cded7ba0000543cae6ac3e800003b2490caed40000000000000000000009872cd61b48000078e9ab31eb07ffffb6a70c8d00e3fffffd6021ab5f0000017e57acd80a400002b927c8dd558000033a705e956200000d0b0272ad1000000b1b8166cb9600003ff8141c1fa400014a9174629af7ffffa6e1cd76277fffff61314f757f800002afdbdaa88d0000035abcc807864000080348cd4addfffff5d9e229a966000009f60c9b01c4000043752c4761b7ffff9cbe6204c16fffff3bf134a0486000007b8038614efffffd91ce3cd26f00001c28056a3ceb000011378f678b68000021336b2100effffffeb204fcbdd00000ef5415fc3fafffffbdaa3fb6f18000012b3406236cc0000fac5c0b8726fffffbddaca53387fffffbf817571b05ffffa93c27c0e733ffffe654e685beb0000001aa95464160000062aabc6c3c6000014e298bfe4f7ffffe85060ba53e00000dcc4a76a0abfffff6edb8ad25a000002d1773fa11200000efa9cc41644fffff74139bc646fffffeee930296d7c00000ef214cc9e4fffffaaf90b1222afffff418c144c02800001b7e6809917000000d87b8887c37ffffa09b33f2e13ffffffcb1188d94effffe462f7b56eb40000063458ab93a800004e21e3555d8fffff10841d5309200002a9ef312194dfffffb494ada9167ffffba138d5fb52fffffae604881299fffff3e6f2f37e0ffffff1740913fa300000190789b812800000be1422b213a000004c87ef7187bffffe9e37f1728f7ffffffffffffffffffffeba3613de67ffffff858da8162bfffff7286105362e00000ca5800cf6c00000ed7185e1b7c000019129e9be115fffffe21050d54afffffffffffffffffffffdfa07d6d44d000002a406c5dfc1ffffff18ef26fa540000b0a9b07e8ee000008afeaf0ea9dfffffffffffffffffffff8230612a90fffff0fda7f6d7be000000044b06459fffffe6e8ce8aa52dfffff7b8d87dabaffffff6c2cb32726fffffec61169a8b4000003a8dee9f4e7fffffc59a0fc675fffffbf653f3fa51000005f7b94a2d1bfffffb7310b103800000053a55187daffffffe9ba2ba48280000000000000000000000000000000000002d3f7796e24000016837c206ecffffffffffffffffffffffffffffffffffffffffffffffffffffc41c846481cfffffffffffffffffffff40c29d5943bffffffffffffffffffffffffffffffffffff3d466cb8a54000001d6dba5c308000005d55f5bd364000075c52ddbb757fffff11078f085ffffff62668b5b5c4ffffabd91aac9e90000009e8b8cd8007ffff5f4bc92fb08000003bcb30645efffffffffffffffffffffacbcce5b173fffff49a2c65a761fffff453552709afffffd86e153c4727ffffd50d476ba08fffff926461af399fffffffffffffffffffff98efc77da1fffffffffffffffffffff9aeecd6f6e2ffffa876ec7af353ffffd7d6c6d05494000033c358975b17fffe06d5f109997ffffe7e17722f50bffffc863ece767a7fffffa574f292790000052e8597867bffffff693dbb76480000087deec3930800002c71bee53eb0000012a1f1f80358000000000000000000000000000000000000000000000000000000000000000000093bbb562d8bffffaad18309c52fffffd8d1e965f0100000000000000000000004f14f110bf000000000000000000000000000000000000000000000000,112846020905694304)

def pool32_4 : List Key := [(4,9,true), (4,9,false), (4,11,true), (4,11,false), (5,5,false), (5,6,false), (5,7,false), (5,9,false), (5,10,true), (5,11,false), (7,7,false), (7,11,false)]
def amount32_4 : ℤ × ℕ := (-0x1ac1ad4788afffff63bc4c34f71fffffb1001881d4000000ef5aa3813ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd748c774e0000004cde6d1ad81000004d8fca92af3ffffbe157b566a9fffff7d0e744c1e2000011b29e0fc55fffffe403886433e000000f5307ab10e000000000000000000000640e4da031000000b9819c957380000000000000000000000000000000000000000000000000000c7142153a4fffffd9af0a05c8e0000000000000000000005eb4a1c01e0000010961a5f8ae000001b09424b90600000000000000000000001178a3b87c00000518a9e87743fffff3fb5c4fc0180000099792e8824000000e65a7e22b7fffffffffffffffffffffffffffffffffffff4de8e5aa840000007e8ad49e3600000dcc052ad5340000ff0e7f05329800006dabbdc7cfe000015cca018dc8400001c36d47180c8000010676c563b880000fa4442e57fb00002aa90426cb58000035990956ae1ffffffd6980a98ec00000bbe2509e058ffffff0378096c2c000004dc90476c98000000d8dd03feeffffff0e1224ad94000018c803e440c200002ad6150c3ee000003430e67ba3cfffffffffffffffffffffa18f271b405ffffffffffffffffffffffffffffffffffffffffffffffffffff6d6db466c6bffffd015e7fffdffffff690392e3240ffffffffffffffffffffa1790ba013c3ffffdd59d7f8623fffff7fa651d7012000001e699aaa3c9fffffe58a279cd53ffffb71b5847e07fffff6139a9694c100000652a00eb6e4000006f61fffc86c0000123112501ff0000000000000000000007b9bfbd17ec000004cdfad655240000072bf9f48808000048f99f4e2df80000361cb687b65ffffffa7fb73727bfffffbde969117affffffc9a15ec7ac0000000f85fed6d40000004884f340ec000014d505e80d500000860e34a92e0fffffea09a5c9f3dfffffc24fc75d77e0000108b6315b9cfffffffc3e8a21900000023b99719ff1fffffebf931d525ffffffb40666bf45fffffcf04243eb8ffffff14006c74c50000009a3ff156b0800001426341c4cf80000000133aefe9ffffff8d3931741000000000000000000000208ddb608b0000002960e2a563ffffffe7194f66c9dfffffb0641bf63d0000027997b9fbb27ffffd2e532f94d2ffffffffffffffffffffffffffffffffffffd68f3921a61ffffffffffffffffffffffffffffffffffffc40ff6f7569ffffffffffffffffffffffea1217cc89000002861d3627ec000003fb94e1781bffff899f2667cb8fffffb2e4467c03e0000074115cc16900000077aef258b73ffffe9cf51872b67ffff71256c61b8c0000052eac182d9c0000396f8746c8c7ffffe5df35a99aafffffffffffffffffffffbff8099a917fffffd752c2e1e8dffffffffffffffffffffffffffffffffffff82cee404341ffffe4630915ebd2000010cfa86f4bbfffffde1529b4f10000018d25606703400002e1c06e68a3c0000042829a1e95800008169da82497000003a0d38d3909fffffffffffffffffffff7395a0bedb7ffffe81beeaed610000004a0aee59e0000000b4b16830c00000134a0d90f50000004d8710db1338000036ce7b2f891fffffeeba6938fa5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd56787edbd17ffffffffffffffffffff3cad1b2bbec7fffb83e1f9a380fffffaf0d96aa1e2c00000918e640a1c000000fa3248230500001648702e3dd3ffffffffffffffffffffecb282e713f7ffff94aa7cab63fffffe6fdf8a20315ffffe0196648e3f8000037026468ecc0000023573f899b60000095d55d2d408fffffeec07cd5ae8000009f819e22a77ffffd4ee88532e7ffffe2e39cc84a4a000000a06c45da2bffffbf39e4da934000002fab77190bb000002b6de933583ffffffa6c10375b80000079a213380c00000f007adc1f63fffffb1d69d52a90000038e58706a5580000d1ce2849dc5000004cfc6fa8f14ffffef66ab730fe3fffff6bb483b22b80000959bdee765580002099ad5b001a000001eeb7be6607ffff990798c0158fffffbc123521e290000063324c213e3ffffb9d63e9ca6efffffe2f71c411a78000034eb75cc1ddfffffc90b44092f1fffff9bb88e7218c000025b73cf7c803ffff1d1960bbb4d8000011c3ef90713ffffe86f82d2e9440000a04d92e454f7fffdfe8bbe063fa0000039bb03380a800000363ad5d979000000ade526c6bc0000006d144cfd14000008f824580e12000003bb054c855ffffff090d83d5b580000387f9c88aeffffffaf77625ea420000000000000000000070cf970668bfffffffffffffffffffff66d7b30c6a9fffff7a01cf260efffffbf9de9cb87ffffffb0ff2d4e645ffffefbce403574dffff93c82eb4a624000000000000000000000000000000000000168f1df4ca9ffffc356bf6a34c3ffffe8856749a007ffff14e38f0224200000000000000000000058cf031d361ffffa22619ec6f60000034581dc6002fffffa8a9ba0e5de00002517707f6b45fffff512bf771867fffff56be8900da0000079a09a2c73d000023662c5a135fffffeb8d6adc8c6fffffe9b509b3328ffffe9aa20b539d0ffffdd671b22bd03ffff607f19a0cfc7ffff4ac981d86f47ffff47b885c1eabfffff34977af6394000008b31e60afdfffffeaed2664ba3fffff089087097d5fffffc1751810d200000000ab37738b8000030819b245b0000007457041c9b2000003aaf52d7f37ffffda3a1e0cbbdfffffa75f2260cf4fffffd7f0ee0dd25fffff06e0e80ba8c000023fb51ab4720000047bef18caa9fffff415e6cf713effffe199327a25f3ffffedacaf396d17ffffdcdc6c7b8f23ffffda90750ab82fffff7003c901fcbffffe133202e0d4fffffcd141fb1c70000002754c071817fffff1d01f549f60000008d1e23ad42fffffffffffffffffffff733551fb691ffffffffffffffffffffbd1fc5287f07ffffbf8adce5ef6000000e51bfd8aa8fffffffffffffffffffffea979ca21cfffffee6ab95af41fffffa9548092189ffffed12b3e7755bffffe74037ea6b77ffffee659ea7b1e0000015c5291c860000001149ece35560000287fa447fe4bffff79791cdb419fffffdbe5b118248000037345b894669ffffe9a33b35cc180000147e48cf0f60000097cd9ad2449ffffd8cc7829cd2fffffde4675cc68d7ffff95b041d2bc10000032ba84fe21c00000feec6a6ed24000002a961a9091fffffa53c3a2499e000009d1184a2329fffffd2969bf896fffffefb59e3844a7ffffdb02a9249a000000f36735c2db7ffffe73af7fbe750000000d6943e412c0000636dfff247e0000036e29e55cf2000053588fbe09f7fffff84d8f46444800006c231581e49fffffbf872adc426000014e877648727ffffe65f76d34d9400004ebe0505ed7000004f07ad1944bffffd95246c665c4000001a6b45314bfffffc7d51a38edbffffe02ae86d991700003906434befe4000014df5a1c3f3000000000000000000000000000000000000000406d3023dffffffffffffffffffffffffffffffffffffffffffffffffffff3e7eebd7b33ffffff2a97395f2800007b1dfc460460000023abe3cbf4fffffde493892f7c800001718180d601fffff703dffa7e0d7ffff060a82f50c8000034870a8c5cb000002a26323fe774000138431a07c1b00000907433bdefc00000b5ef78e5458000010253d7cbf100000d84ee5c37b900001416f3937d880000025baf262ee000000d85994e421ffffffdebfef92c3ffffff62fcb10e61fffffffffffffffffffff82163dc49f00000000000000000000000000000000000000000000000000001695b544d5200000047c8c8098effffffffffffffffffffed3189f2ca03ffffffffffffffffffffb842e6d763280001f044c2d2b7e00000878873d70860000000000000000000062c4b5457d600001c70aaafee51fffff5535251521c00005c9967c643b8000033858e2e22f0000115f70b54d5dfffffffffffffffffffffbf014db282fffffffffffffffffffff8996a1e114dffffffffffffffffffffffffffffffffffffcba81267ae0000009554838f81a00001243319b4f0000010a23e85113680000979e80bcbe5fffffe7d2d1718320000000000000000000013359a6dc2bfffffae6ab9d6444000001fe872eff84000016c0dc74088400000eeed9239bf3ffffeb94c6fee210000012703a539d600001d468a7f829a000046162c804f07fffff969baaed870000073b32d39f8c000005677cc8954ffffffa94fde1c2100000153713712ceffffffffffffffffffffffffffffffffffffeb8743dcf41000003db83429b1500000082c637326000000000000000000000044730f4399800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,165282721508893536)

def pool32 : List Key := (List.append pool32_0 (List.append pool32_1 (List.append pool32_2 (List.append pool32_3 pool32_4))))

def pc48 : ℕ := 0x11c03b00a801200000000000000951603964a0e90000000000000000000000000000e0000000000000000000000000d8c000000000000000000000009000a0000000000000000000005a88c0800000000000000000000000000060000000000000000000000000a8400000000000000000000000000020000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027ce992213c68acf930000000000004d971a0ba66a4f11000000000000009311fb8629ce0f00000000000000010df37609800d000000000000000001eb65e94d0b0000000000000000000355c8cc890000000000000000000005884b870000000000000000000000080b050000000000000000000000000a030000000000000000000000000000
def pz48 : ScaleData := [(62066,0x99c6bb4c169f8bfe021be356be95e8ce37657075255a5b5361b760549722b155d8e1b5b951b64a3565255a5b5361b76081cabebad549722b155d8e1b5b951babebad5f5bc764a3569f8680b42557c498fb43daee8fb43daee6ed79b8564bc97d8dac2d58ab1284fa8476792f84fa8476792f52c8995d3800), (88552,0x56367a7f1bbf82f7a4882b5b5d17c77019675a37a97219c66c28baa5ba438b895488d62168668d85a7a97219c66c28ba56e563867a5ba438b895488d6216865638676039a868d85a65c929c0d4ae8e15b27fa84a5b27fa84a2485d99ada508355516be6ae9b978f6f787973878f6f7879738720c9ba4e800), (39096,0xe13a159229d0b003f26b45ad68284b2c57fe9c245e9c073d5b6b772e48be4716cb88484890eb8493645e9c073d5b6b773dfb088f92e48be4716cb88484890eb088f99a76aab8493685ca84c403daa2e7d893837b7d893837b4f75835f976a7fc6b699393c882bca9d085b632bca9d085b6324afa2e72b800), (33270,0x6bf7a78138079d7e2ad0771f7bf8c763259e9bba1dba57705727563fc7cf772abc56444d7f851b67ca1dba577057275656f71892e3fc7cf772abc56444d7f871892e9c8a2351b67ca4f7105d34f55f36d28707076d2870707d716fea6d7bc5243e98257a7bbd8349c27c4a2b8349c27c4a2b803900911800), (93946,0x87e70b84b7d06cf61acb781e99d9527678c05f387e73a75b9727638c086b794750a3986c86c8bd72c87e73a75b9727637de7bf8398c086b794750a3986c86c7bf8398588168bd72c8b77567c157d93a9c771574c9c771574c9c37d38097efa404bb7de7e67aa7c795f65c7f67c795f65c7f679f8669c0800), (11876,0xc6a4c36156d05657a63e9a27d0bbddb8c8e84aba90a995bd990a6080661b8d58e78198154387dca68a90a995bd990a608065f76ae80661b8d58e78198154385f76ae9299b47dca684795ce9899a77e1677e084d6677e084d6926592a2e6b2a9ca32a874677a87ec9a03d2b527ec9a03d2b524b7d2541a800), (8782,0x2a67b35cc7a5a5f8c02a9b6dc17ad6624495c63a15a2c93e6d464372ac745139449f76328039509caa15a2c93e6d46435095184be72ac745139449f76328035184be62a4669509ca4544eb6493d3cfacb26c38facb26c38fa93eb5b6039586e7952bbe71b36d7b99248586cb7b99248586cb8b5929540800), (10314,0x87568db71b038916952227e593f89d4ef6f37af9f56a966786d6949bb6fb6de8cc738785a6e5fe6af9f56a966786d6948f87bf8b09bb6fb6de8cc738785a6e7bf8b0cfb9465fe6af8838d57df7627c67a85e67b77a85e67b77044f77057b482595195198e7bd699a667c7898699a667c7898747846917800), (4018,0x7ac82d6158479396aca5f7a9cbc6e590752272a71f9de8d66e05b275965b7c67526639599368b29cf71f9de8d66e05b26c772486375965b7c67526639599367248638d17808b29cf4df8048ecbe0ad177a6df98977a6df9895a361882a8cf8bb725707774a8376c94b81f84476c94b81f8446687139d7800), (35938,0x80080080080080080080080080080080080080044659362c52a78482244e6a25af353af086bca3c7fbbaa6d9d4ad687c8006287387debb295ea51cad5107959d88c880080035d381800800800800800a8f6f2a0757190e5f9800800800800800800800800800aa88d175756d55872f8a9a93800800800800), (15932,0x800800800800800800800800800800800800800643a9979cc437c07be8725697169fc7f6606a75afe9bd5678643bd84080083b88384278ea978ea60480a9fa7c577d80080058b50280080080080080076560d5ed89b9f3a138008008008008008008008008002e05c99892c6d20a37677d3a800800800800), (12870,0x8008008008008008008008008008008008008006095b28605ee8a7e5e6f781d99d89d42780fb8f66e9f7a4e7a0a127598009a19841a29097e3663763bd97f165f67c8008004719928008008008008006166966189ea96a9e88008008008008008008008008006cd7664f184b93389ab0f7b5800800800800)]
def pg48 : Array ℕ := makeGram 80 pz48
def pp48 : Array ℕ := #[
  0x0,
  0x6435210,
  0x12514320,
  0x6405213,
  0xd425130,
  0x9315240,
  0x13514230,
  0xd504231,
  0x0,
  0x0,
  0x0,
  0x0,
  0xe514320,
  0xc514320,
  0x14514320,
  0xe504321,
  0xa435210,
  0x3415320,
  0x11514320,
  0xa405213,
  0x12325104,
  0x1a143250,
  0x19534012,
  0x1a524013,
  0x0,
  0x0,
  0x0,
  0x1e534102,
  0x1e524103,
  0x13345102,
  0x8245103,
  0x13325104,
  0xa214350,
  0x1c513240,
  0x20345210,
  0xd123540,
  0x1f524130,
  0x1a425130,
  0xe312450,
  0x18513240,
  0xe345120,
  0xa235140,
  0x18524130,
  0x1c524130,
  0x1e103254,
  0x0,
  0x0,
  0x24453210,
  0x1e130452,
  0x22453120,
  0xf354120,
  0x13145032,
  0x1f245013,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x10321540,
  0x17310542,
  0x10354210,
  0xe145320,
  0x17354102,
  0x1e345102,
  0x23435210,
  0x15354210,
  0xf154320,
  0x1b354102,
  0x4435210,
  0x7425103,
  0x14325104]
def pd48 : List RootAct := [(0x3120,0x9f3a6cc972a4c88f1a2c486d19b262c162b54a54274c850428301fbe5e9523d78edd3970dd72d4689b353e78e9c365cb153464c1426488901e3868c0e1828416284880608080)]
def pool48_0 : List Key := [(0,0,true), (0,1,true), (0,1,false), (0,2,true), (0,2,false), (0,3,true), (0,3,false), (0,6,true)]
def amount48_0 : ℤ × ℕ := (-0x55039a55c1acffffee7e7a6dc2cc00002a79094ce647fffffffffffffffffffffffffffffffffffffffffffffffffffeeed025d9047ffff741ae57005c000002e522bcebf100001fe816be56dbffffe862575210d000002d828f3b67e7fffee8e9a8e746d00003ef4a6caa62e0000000000000000000014800181e0ffffff3271ad16f5dfffffdc019c16c5400000000000000000000000000000000000000000000000000000000000000000000a52ea11f968000000000000000000000000000000000000503dd490ebdfffff4870afa4b03ffffffffffffffffffffffffffffffffffffffffffffffffffffc5130c71b3fffffbc7f676bb58fffff3616a48209c00000000000000000000000000000000000058d3e1bdc5380000000000000000000052e99e86a5c00005bd5cf66c9980000a4caa8b4e8e800001e6d74fe2f3fffffb33e922d03c00001159a352a0000000492ba69b72d800000dcbd1aa2f7ffffffdc56fe00340000374aa64a4174000047c809670ce7ffff9cbd5eb2e3900000d9d1bb8616000004acde19c8c6fffff685a9d0f5eafffff4c84fa6d70900000c6637e8ca4dffffe7fcfab31cf00000000000000000000103db80fb716fffff3f9bcdd2103ffffa35929698187fffff97966f98ac0000226ccec270b3ffff937fb015b00fffffa9111627b9afffffffffffffffffffff3f00c9c3573fffffffffffffffffffff32abc4c297400002a0a6666e83fffffc90d2cff3c9ffffffffffffffffffffb8f99e1ce8f7fffee6c3e7a6da0fffff297fdc74cf9ffffeca121e376c00000000000000000000023a35dc36b6000009053930e86b00001f92193c75980000a3e44d504da4000032e16d813f0fffffeacea7b2177ffffdef399e7d3c5ffffa77b7c2e7773ffffb2eb9182b07000000000000000000000b35e07fa2a6000057d0ab272b6000004142bf1ecb80000032009c39dd9000001526671412fffffe08cdd8f6748000018ee533672d8000112a3275c17e000000000000000000003184c128ee5000016794c25db8280000f104ddaf33000001eb2d1b1b183ffffd1667c073af8000067967f57781fffffffffffffffffffff9622e3bb4f00000212f09f7f7f400004e6f47bf7af8000052460eacb10fffffffffffffffffffeff8359014af7fffff5113f106c07ffff6ca9a8700dcffffd128702ff53fffff7f2765c94163ffff8dae27067997ffff0199a45d8a6000000000000000000005b13ecc846bbfffef4e54e39574ffffeecad9900c61ffffea9b7a69612e0000446abfd7017fffff99ea6f2b0d07fffe85dbd21dc7200001c7442a162b7ffffcf319a6aab47ffff4f2f6f3ed6d00000d9440d3298e00001f8eaab6229fffffad6701f2dd7000011db2bedf7f37fffffffffffffffffffa2b7af22849fffffba35ee845fb7ffff396ec4e314a80000cf7b3afd135ffffd6dfb9d0d421ffffc8df6ad0fd8000007f119efef700000155ef0699635ffffae081fc69eac0000f3a8944ef25800004cf52e81c6cfffffb3c6cfbe8c70000097cb10317ebffffe5a261a53497fffecf9038cd0b7ffffef1c88aaa177fffff0a0b911f1b7ffffefbbcec5e35400006e40178f06dffffdb1445830e25ffffe881484679bdfffffd2950a1f483ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed4364ad98b7fffff5d0a6a92513ffffffffffffffffffff6fb4110905cfffffacbda54940bffffffffffffffffffffffffffffffffffff94ab72956517ffff9e929b063e9ffffff0b1a1d917c00002ba89bd3d7bc00003c8598ead13000000000000000000003954daa5237dfffffc97ed33aab80000174ac6806b77ffff1d41f69a21bffffcffed685f7f3fffee38a7e47bcafffff63acc8b77f1ffffd79c57325b3dffffd1fb811c6757fffffffffffffffffffff97d3429d22000024f47bd0d9b3fffffc526c50830800003e02dbc5a5300002191bdedb6010000093ab89be7480000105cd5fbfdc3ffffa0f5303a7b0c0002d92052c61c7fffffd4e1f0a39780000022b3dfdd4c3ffff7018bd38426800015349594667c00001e9bfce8f09c000047d923e5fb3a0000563b5ab516a3ffff58e9e83303bfffffb8f8cbde39bffffffffffffffffffff9c5f3154a33ffffe4a42151d7b7fffffae4957650a6ffffcf070187be7c0000ca58ee7e655fffffef4ac159556000009537452c100000009a1d2d8e46e00016c54ecdcdec4000176a3631f2bd000026ea3f810058ffffde1d418d629c00002acc996700cc0000352dde208c3ffffe23ba65ba58100003e15ad3d2cc40000000000000000000020a612392ea00000ef8ecece3a800000675b88948bfffffe775b42216bfffffe9006772283ffffdf9cf72083fdffffffffffffffffffffffffffffffffffffffffffffffffffff0aeffeb28bfffffacb9471398b7ffffe80f34938584000000000000000000001eea645a242ffffbd682f799b35fffee811d674a61000008a6477f3efbfffff8c9f63e73f300001a717ad41385ffffa805c4109a9ffffebd420fee54a7fffee4bb428c0b6fffff31b2b98c0f400006e9faeebe82fffffbb7d62173defffff53da543b903ffff97a3e82041b3ffff6dedd135afabfffe52c0508cda3000011bfa438de0dfffff2893c5a809fffff63e17be3da33fffc090932fa924fffff2badf08fb71ffffd716417aaaa400002b0292e9a4bbffff9f14c2c5b970000094edf4628f5ffffeda59edc4ea3ffff2c14c197379000000000000000000000013c02789c7ffffe4f08d6ae2e3ffffb98e6072ff000000d0599798fa47fffd149a1ee5ef000005a1a342f1f5ffffff8d0cbdd82fbfffcf28628ad5387fffe1f64d079f7a0000036083a533b1ffffc05d35e87d900000b78c28bffb90000086dd6218d55ffffff79e4dc76ba0000065918a4167c0000033c9454320fffffbcce35ba8b300004acef857e0b60000fd09372179a7ffff91f5750a6c4000009fc11c37137ffffb8f1f4a838dc0000587319a6578ffffdb61ec5f0b2a7fffc2e4c114111a0000136975fa7063fffef6b6a22c89c7ffff31005586eb9800000000000000000000ebe47861e4a00009e083ee11a7c0000db4fe912fb9ffffec34cec0948b00006ce3bbb01d7e0000089e042b17c80002667cb2b96c9ffffd4c6cbb6f512ffffad28107463b4000085ca0d92efc7ffff3c1b92257c900001ea1655652fbffff99ef6451b90fffffa4ff75b330d7ffff9e377e35b1800004ae3f83098ac000043a4b020f96800003108b07c58b00000e58bae1e145fffff9d988c40469ffffae42f6a8a86a0000ad3eae83c5f7fffe6b404f04b1f000049eac5ad686a00000aac11478cbbfffdede1503950f000014b2d9544b96ffffbffc97b9754ffffff885cccc107fffffd6c086223bcfffffc0b7de99772fffff1243e5b88340000017a4b31bb37ffff084eabe69aa80000db25473db34ffffefedfd57998100004e7cade860b0000000000000000000002aaed3ec394400001d7a6ca24c4fffff167a8468fa7fffff050dc6580c7fffe2a6abc47c7f7fffb7cc9388d181ffffffffffffffffffffffffffffffffffffffffffffffffffffcbd66fdd276ffffd39c996c0db1ffff8b042959ea7c00003b176a2e1bb0000000000000000000007021b20b757ffff95ca85e659a7ffff45a0be5baba0000134385b95f720000098fc816f93e000005adcb9d72240001d35285db92b00000772aa1d670300004e59739014ddffffc8376cbfe717ffff8d7f4f184ea7ffff699a0f666d100002ae911ac6651ffff86621fcfac8dffffb19f8f7a8a700000000000000000000174852760168000040fc21008468000000000000000000001bfe1dd74aa000000000000000000001118d5f19f3000005093ec03ed8000001ab2b1c733affffffffffffffffffffedcb41b1ea400001f76ae4208cbfffff9efee733d4c0000221a6b5a746800004d0a00248e43ffff89f2095157b000003abc61e32ee00007d2311ae767fffffe166320fb1700001732dc4a657300000000000000000000000000000000000084e4e4560f77ffffff4d434d8e100001d2a6b91fc8400007b4dad5b3abbffffe19882957f080000b90dfb675f9ffffffffffffffffffffe193138f1e24000000000000000000004cb792a56190000400426f25e1400001b613af953d7fffffea89c7411ec00006c6c5d935dafffffcb424e42daf0000162d8ca2d4bc0000000000000000000100474e1fc39000006f8c02e5222000016598dc5868fffffd281d39d6554000001827063d4ffffffffffffffffffffff2bc5e66a068000008157b06d23800003fe3a09cfc7fffff948f2134c36fffff76ab3b1eed7ffffc496dfacb3980000000000000000000000000000000000000000000000000000000000000000000000000000000,194391516352980704)

def pool48_1 : List Key := [(0,6,false), (0,7,true), (0,7,false), (0,8,true), (0,8,false), (0,9,true), (0,9,false), (1,1,false)]
def amount48_1 : ℤ × ℕ := (0x1cdec465a77000029c95602c6d1ffffe82350736c6e00000f5c1539cb300000002de1700798000062cbe1ea4e7fffffb2ea01679b2000030153e6262080000bba1292479b00000cf862aa13fe0000049084ab1e9fffffe1a7f2d3c2b800008806072945e7fffd1d58af4a83700001d0a9d797acdffffe7617500b063ffffebfbae84094000012b882f2a24ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffde44692fc67dffff9a22ee2f222fffffe29d11f1cf87fffe9390ea34194ffffa9a1d19a6ff1ffffd16c5eb75310000073cbcd6fa33000000eb4e7a3e7ffffffc6e16c9a5effffffe565233706c0000a453a74214e800015ff27dc4888000000ee8ce9fcc0000000000000000000005f63151db6a0000000000000000000014a5299ad8e5ffffe575e78b33540001352fc4050b2ffffef19979fc846000059d9e9d451f3ffff8902f7704f93fffe71beb405e7d7fffdda8b2d3e48e0000240dce79c80fffffdf87eb7efb3ffffea73818c09d480000326c84ea915ffffc86b2947379c00003257ec4a459fffffed0be4f496ffffffc39201061e0ffffd813fd032ed800004785db03db6400002cb3c247c0d800013f4a336b6d80000482dd09f1b7a000026663818795ffffffffffffffffffffd4dfb6d3a784ffff99e36c202e87ffffa4dacc7558e00000000000000000000207d49c90c0e0000192e064bdb5e0000017daad6c38400014d7da5baede0000180dc3d3232100000967c1c81fd7ffff276e940b98540000bd5df5153c900002bcbe201d4e8000007305bfb6e6fffffffffffffffffffff2fd17e0126a7fffcf1dae48fa95ffffb27cc29dd7c7fffeef2bce75e9d3ffffc0caef91e9600000000000000000000584b23f2affc00005f1f7eb52f8400000000000000000000000000000000000308c5dd25e8c000042a6aed982afffffaa00a1da00d80000f549f7708a9ffffca47a7fddd2bffffffffffffffffffff704767f6c687fffeb175f41e55bfffff3a3b5bafc18000008f5243701d7ffff45dd2081f02ffffbe16fff154f7ffffc5cd1d012595ffffb21db274e2580000000000000000000000000000000000008411d3aabcc0000028c043dfb5a0000961b110c03200000daab12ce96000002aaa67d287a6000025037b6cc1600000a886d2b5471800004cb789e909300000bc6e5adc89400006c5629aaced4000004dc10bc382800008cb9fc7db0800000000000000000000221c1e857567ffff5b02d082fff00000000000000000000146045c69929fffe816ecd21aad4000045ab96056297ffff165b3d627a1ffffc569322794940000363274b104980000e096a85cd70000016781430c107ffff995bb3db091200000e7887e7686fffff74c5ef28d4c7ffff9b7b4186264fffff7d578c560fffffffffffffffffffffe7b5bc7dcbe1fffff6a6aa665c8b000065c108747210000053abcb5b8bcfffff49bd83c0276ffffe445111d6e80000010a624a8557a00000e1d8e34082fffff1e501d0856c0000151ce161e05dffffa5f5d3353317ffffb109d77106b80000332fc5bb5f1ffffee1ddbd985c00000221cb382187000003f22edac57c7ffff939f03a4f26fffff7fa492cf7de00001c5a0bc28336000000000000000000000000000000000000000000000000000000000000000000000000000000000009e01d33d0de800027e03d3ddfadfffff19d2638dc6fffffcb04cba1e32800006d159c095b7ffffe1cd732c49cdffffe83c811180460000414958288c500000fcf2f759b8f80002eeb38d6fd20000057d0c53c00abffffc9d63ae96cafffff948208f0a9c7fffe14f37dae3950000298404597874000050c57dcbf74fffffe1a26a27c5a0000074a252c150dffffffffffffffffffffdb1b29ac546000003248c9cd08afffffb9167b84720000038fcdbcdc62800000000000000000000155c568b39580000c14f3a1cd49ffffb8e1c7c4cc71ffffe2177978db680000567c9cc8c8d00001267c7c6558dffffefba341cd4bfffff4256783f4a34000077ae2c5688cffffe74f2d6bd5fc000007d9abda7b3000005628e00e177fffff9d569b323038000066a4532fe900000805fe2ce8dc600014bee58e612080000bdace2f578200001e09547e420afffff77ce2d86739ffffbcfbba6c511bffff8546c1372bd000026b55743ae17ffffefb595cce3800000820e3d92654000000f688193294fffffa8d7365249f000015aeaf353089fffef9ea941b0cf7fffecbf2d61d016000000f413a37a8fffffe7fc7c7b6e67ffff51a0577a83cbffff54df272e1120000148b15abb1b000001144ba1f4fd800001087e0410dbffffe7d3b2c934d1fffff978c0ada1c1ffffed65bc4d03a3ffffcd7058264fbc00003297bd5bd03ffffe2d7e5ad1f6a000000000000000000000000000000000000000000000000000293ce8134f37000047a55d526188000050a9fc52498fffffffffffffffffffff1074ea2ffe2800075cc0f5553880000a4518fe356d00000bc46ae6d42f0000027f719065e7fffff51448bf604200005a1ea5c069e8000029377c481e0ffffd22669f317efffffba75d404fdafffffb87f7c119740000031eb266e42400000acca8d438cc00000e1407f6535c00003ed1e7038ca80000dc67a684055000019923dc04318000017022076d3420000636e047cfc000002b17ebeba416fffffe1eb32738c800000000000000000000041fc390bef3fffffc98ebb6375ffffffffffffffffffffe74a66b47e73ffff5903ba4d5647fffffffffffffffffffebecbd6a19c2ffffcc99a1a6551000000000000000000000914adf97071000007948ebc614a0000550eefee1911ffffdf0b05c56dcfffff358b825781b800017fe830f823cffffee222e163487ffff33c7ab8692dbffffdefee5e47147fffd899e1e30c60fffff05acbd0e20dffffc11d12902b4800001c7da352932fffffc7129ac79757fffd294e14586abffff7685c69d471bfffffbeb30b6d32000007a6403343ed000003920c916747ffffd94a6f71f457fffd7a5519c2c6cffffceb71b156f320000085f1acee6fc000030c342dbcc67fffccbbb1db6e698000000000000000000013f78a8a1b200000a648c6b5dad80001d2b7bf1ec72000002cdf4c4c24bfffffc5c0cb37964000069fb028ca653ffff590b0ec5994ffffefe652606b72fffff33e411482b7ffff836cbec7300fffffc1fa6d9e03afffff893b18e67e4000038096f64d05400002ec369e09428000033d02a816c000000dedf90f4f78000000000000000000000bd08812253c0001116a412db0880000db41f26c227fffff4134394dc4dffffd61fc595b5380000611abdef072000021c8d6d28c1bfffff20717dd133800006ed6eba64738000052f490f2be0000026989fbc757700002ad5047f8fd2000080180f028af800003f5a26cbc75ffffe706deedceba00004a5ce3cc63000000a30417f9b4d80000dd57e971ebd80000bfee325be50ffffe9b33e4597ec00000000000000000000a0afbec5c65000033902dab6d42000010d6e41d04f80000011b0ffcfb840000d08ddb9f50f7fffbf62474df510fffffffffffffffffffffffffffffffffffffffffffffffffffec1a379c288f000002f02c5be6cbffffdf54641ec013ffff9c40ab7140f0000000000000000000063624c74d96200006c3378e6852fffff462ae0e282bfffff4dbc69267d5000019388c3099fa00001f9bad4ccc07ffff94fca89bf2ffffff30e3453ac64fffffb6d05886dd2000071373929f7340000000000000000000073e6ecf9f9c000009035ad557c5fffffccce067eb2dfffffffffffffffffffffffffffffffffffffffffffffffffffe8153dd47de7fffffffffffffffffffd4c3a3429592ffffffffffffffffffffd6d004479697ffff0a53160d426fffffa98aae838937ffffffffffffffffffff908b4c4402000011b7c9fa0cbe0000000340117e040000915000a59e89ffffad5c8f48ca93ffffcbde86b0fd3000000703c4a481a00003fad1d942847ffffcbe5a024a360000006d70e55f9e00000de75fbeebdfffffffffffffffffffffdf7cffc229d8000002b5bbae6e70000132dd2e1232dffffcaf0bf888260000096465733a81000007fb250876c6ffffffffffffffffffffffffffffffffffffd24c76abef1fffff9a451b15628000026268b0232e80000000000000000000059cd772384ac00005988a72dcbf800017ea25ffbd6000005a67cd4dbcafffffec84ea3753700000a78c0e17c3300000c502a33923600001a54355b4693fffff298e85e40b000001f3d7669e348000000000000000000031ed52a3e0e8000002467857e6b000000000000000000000606d719259d00000000000000000000000000000000000000000000000000000b5c4684758000000000000000000000000000000000000000000000000,148494045232778028)

def pool48_2 : List Key := [(1,2,true), (1,2,false), (1,3,false), (1,6,true), (1,7,false), (1,8,true), (1,8,false), (1,9,false), (2,2,false), (2,3,false), (2,4,true)]
def amount48_2 : ℤ × ℕ := (-0x9a65bd26d823000011d42d9a78affffffb3d6f1a18c7fffffffffffffffffffffffffffffffffffeecaeca39b9dffffd4e16052a2b0000155f2a38e46700001cc3e36489f5ffffd4c187edc007ffffe529bc23d248000034e0a1380580000392258508289fffff6cf5eeea1c20000207cc7737b47ffff02d114fe85f00002da90c65297c00001050e32fd04bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaf400d64f4bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd62eec7924cfffffc47e8e2e6ff00000000000000000000000000000000000000000000000000014cb7252cc9000000000000000000000305e928d95700000b65190c6c967ffffc0838cc1999000000007f4cac31ffffda919359b7bc00003006a9b1c3a00000a5b749a1efafffffc379f742067fffff449fe7143cc000017e2ddca036ffffff367158b08c000002419899366effffdc2f203fb89fffff9652cd3ae54ffffffb3bb9dde0800001066a379427e00000f8693c0ea1c00003bcb17848b7fffff7e6c4a52a1500000521cbb6d0cefffff3e40fd32cc7fffffe80f4016a8c000000000000000000010d4d417e2a100009e0bb61cd0a8000067d74a24e987fffffffffffffffffff6a92014bb16a0000000000000000000023765e76597fffff8b96bd573cc000015cc957c91b100000dd92d1e1628000068d9b08b88580003a1c9835dd9fffff936306e8a4260000ac9307b213c3ffffffffffffffffffffe92230b4e10fffffffffffffffffffff960907c7645ffffcec3d28535f3ffffffffffffffffffff87d01df9c7efffffc39152369bffffff6b1b4fca3f8000000000000000000000000000000000004504abf605d40001349e816e7f980000b482160f38d0000233b655025e600000fb24e08de54000000ce5691e4d80001089331c1210fffff2684fd6c45b000017816e563c480000b4e18b6b3ae000027094d344bc8fffffd70871b4d500000123a414c3f820000eccc9e51f5fc000014ed7bd6729fffffc96da696095ffffeb3ca043706fffffc045beebf5f7ffff99ca4af647cfffffb2e80600282ffffffffffffffffffffb3e83814f7b7ffff8e945b956b38000057a299bee04ffff4e5cfd82ee77ffffff743f14ea84000000000000000000043be4c41090a0000313ec931eb45ffffaaaa390a3790000097360ae7071ffffff01e1c371da0000129b5bde5dbe0000d43e608ea4c3ffff5b64348130cfffff8b092c9876dffffe8f37e9aa6a800002e3f3714c6e00001ef388932bd500000376d26c945800000b4e810b95f7ffffccba5d4189bffffd629e5618665ffffd72283f0c80fffffebf6fcc4dcbffffffe0c0b8085300002631b1bd8765000000fb93534c7effffec39a8473933ffff55296d42e6f0000153e7182d872ffffeec4aa65b0cdffffd95f60c201840003300054218d57fffec771efe0d96fffff9ffd986bfd6ffff6c54fdbfa5cbfffff6cfb719da37fffdfb9f8bc5b5cffff8cabf749beea00000f05e48aa97400006bcfe63a0b93ffff3feabdc9611ffffd76874f0e43fffffff7a85448d17ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffecdaf58e83bfffffe7f45b1f6d900000000000000000000000000000000000083a78c1ce3400000c6a20cb4d42000025475040aaebffffe486e6820637fffffe5df39ae367fffffffffffffffffffe534bbb1d8d7fffff0092b9c2fd800000f44fa09920fffff67487cbd3030000218010d3d86400006d5142480f9fffffcfce9f107070000007ca50e0487ffffcb637dc4fcaffffffffffffffffffffffd3dafeb6af0000267d79f99a08000004ea58e45a080000b97cd2275df8000201e65aed5b68000166f2082ea2c000025c87968d35800005d5cfb163fe40003eb9c24406c60000776abc23b4ffffffb276ab38a133ffffcfab81f6f02800038d2e615acb07fffe16ab3d9cba400001fc603753205ffff7e37007e145bffffff2098b3774fffff7dadd56dcb2000009386d406897fffdfae53a232bfffffcdd75513bf0cffffce6a4e09dd5bffff70997431adf7fffe4fd5378e729ffffe953201e9831ffff9db5c43af2eb0000822b706a8ad5fffffd15f332f2c3ffffbaa88bb668effff9e09a5c481e9ffffae673d3be483ffff97777730d4b400021daf02ea233ffffa8f186e5f22d00005e6bcad9f2ebffffffffffffffffffffe499e60ff93000005b696b7d2f4fffff5f70e0793f5fffe052452642faffffcd967284b1e2ffff29380e0dd5580000000000000000000000000000000000000b794e899c6fffff55d7bf187abffffc0cbd10a6a8ffffffffffffffffffffffffffffffffffffc05772da6c9efffff6312abcf017fffebe56dec5c7380000a9b6363ff93ffffe87f86c97cf90000000000000000000052fa1b4b2ad800005cbe8392bf57fffe073d14dd9c600002200ca2520c3ffffffffffffffffffffce17bb05dd07fffffffffffffffffffdc1db5508cb7ffffe03d44988987fffd68802b7aef3fffffc1216392fa9ffffb79706916077ffff715d313207effffe63003234df5ffffd944c9ef8f79fffff3adcf0f5dedffff767dd1437edfffff85e890e45d0fffffffffffffffffffff9d3f945346600003736923c53e3fffffffffffffffffffb39dfba2a881ffffe48eda80654bffffe6543911280ffffebf33cef59170000148a6c4817cc00003b6263de778dffffe37d3c17572bfffea3478554fa9000000e44f5e0151000026a237cd2dca00019db67717a7cc00002ca9459c99580001489501eca350000162e79158e97ffffede4e0bbac2c00002c81f8eb3f4fffffd1dfdbf3468ffffffd14a92761ffffe7f88ed2ef017fffe6d272bcf95d800000000000000000004d1960e50adbffffe6a01e663e9800005c4233b86ca80002e92297c249bffff2c02c8fc50bfffff4ba140ae544000012c91a3e27b3fffff9e43ce5dbf0ffff8b297c88dfa20000b9e1c3ef569fffffc052964e0fa0000247a1391ffd800009f87cc796b260000720e6065b5f00001e43c3bf7ae8ffffbe586e8e1b33ffff6f4c6c40533bffffa1b15a98e1480000a05f787e978ffff967ae8cc93e40000192714d9fc2bffff19b429951d280002189a9fb25770000af2e31c1a6de00003251ee06bab7ffff7dcda3a6e6b3ffffc4fd8fc476f7fff51d237164b79ffffb8af9207e8b3ffff74593c8cf5c0000171008d4005f0000200b34347ed2000012f30c0f1bb400008720f66eb957ffff72974f374a0fffffc97990958d5ffffecdc1b29e4c000002ade2a07a5b3ffff9437eacdbbefffff73ba0a03543ffffc7abf23495c4000136261ebd9ebfffff386b598348effffe6637fb6e3c0000077972992c17800002a07eb43d217ffffe4da8b96dbd7fffe03737273a6effffffffffffffffffff42d24fde493ffffed9ee02a1ac57fffe667d7dd7f3cffffc41f470f0f33ffffd210d5f76967ffff8b3394fbd3f7fffa95221156e81000009f8e77fccd1fffeb922f88e44fffffc74f9a9f1160000000000000000000002b163d1b17100001b38d88f37a680004a7abe59a504000045d0ed1b62670000b03d6c0cdf4c0003321f9216740c0002812729ad96300000db389d59446ffffe7e3982d07f1ffff028abea62a23ffffe6ebeabb711fffffdb29f4301e2ffffd99e0d3a12adfffffffffffffffffffffffffffffffffffffffffffffffffffe4290c69c070000025250a23ed67ffffffffffffffffffffffffffffffffffffffffffffffffffffb7febfa65d800012f8eccd84b5fffff175361c293e0000000000000000000001fcceca74d800006ad967d324a00000277a161dcfe0000e44b3ee84a88000059b0b90f12fc0002118916d92c6fffff78635864e03ffffc896cb3760b7ffffb2347c4d4c2fffff8d6494467310000000000000000000000000000000000003414702805000000bfbb94b839f7ffff648510924760000fae949362bf40000394e0e4179780001c850b2bc8750000000000000000000014e9e12cd057ffffffffffffffffffff1fea6c886eb7fffa146ad630ff5fffffe497d221db5ffffe543279f3f8ffffd424f88636fe7fff75dfb1999c23ffff2450e3e6e153ffffffffffffffffffffb353babf73e000028ec0e434c51ffff90e7b5b346bc0000ae9b7834b16c00000000000000000000043eb32573d000020ed878b7f700000651213e0ee40000020803c77fbe000000000000000000000a5058bfd503fffffc22e1d5b2800000000000000000000000000000000000000000000000000000000000000000000000000000000,266040350223137504)

def pool48_3 : List Key := [(2,4,false), (2,5,true), (2,5,false), (2,6,false), (2,7,false), (2,8,true), (2,8,false), (2,9,true), (2,9,false), (3,3,false), (3,5,false), (3,6,false)]
def amount48_3 : ℤ × ℕ := (-0x56f1757cec27fffff58137fbf9500000363be7b64077fffffffffffffffffffffffffffffffffffc9830d70303bffffebd2a429c67800056dae76da65b000018f11a95709000003c60a164af7800004bf0a58a106ffffeba17d22e045ffffffb9a01377100000118e756672c0000029527eba221fffff80a56d07e48ffffd7109ad2c65c00000000000000000000000000000000000000000000000000000000000000000000000000000000000033568fd04cfffffffffffffffffffffffffffffffffffff4672abbb48c0000002a32ce82c7ffffffffffffffffffffffffffffffffffffffffffffffffffff520a306153000002a7771176a600000047d57f03fc00000000000000000000000000000000000069912f9530f0000000000000000000037b1e4a2e6200000c257ac33c4bffffffa3eeeaeb29000016bc63deda05fffffb37bf4e3b6c00005d36976f19a80000135a1916ee7fffffec9f29cb1f1fffffc240299a067ffffc42e4e91056000007496a7d506c000000405b3b229bfffff1ed149d7473ffff5f13f09a47ffffffd353a69cf85000020da9dab8494000030742ca3200c00003f0a75d04df7ffffd61529f2a57fffffc270f49e695ffffdd8e3ad68d57fffffbede27b0e900000000000000000000196f63c399be0000673281d345740000018f4dfb06d00000000000000000000073b8a66cdd2000000000000000000002dd99f0aa4a80000e42119974320000040ff6322ada00001b1ae815c50c00001bb579cfa4c0000048cef9c4e0a00001190698ff4a400005dc2816e2117ffffffffffffffffffffffffffffffffffff8e0a46e0096ffffffffffffffffffff658a5d09ff2fffff948930c3d89ffffffffffffffffffffd0810c5461cffffffa8a8dd59738000000ddbd32970800000000000000000004a55b837646c00001ad576bb84c800002c834bd3eafffffde99773eb197fffff84d348f9747ffffffffffffffffffff122de56e8e9fffffed9725222c000003479340742580000d772863d9fe800017b03d820ff9ffffe83322b690e800002da42a6470dfffffd0e08929613ffffffa17649fc13000000000000000000001f9cd939b33fffffffffffffffffffffffffffffffffffff14afe66778e0000000000000000000090ea21eeb7d7ffffffffffffffffffffffffffffffffffffa0c07b62d33fffffffffffffffffffffffffffffffffffe85478ee1957ffffd5eb755f020400001574cc288607ffff3b57f29cbffffffff2e9fb1db140000bf47fe9e7a94000056f15261458fffffc72e99017a50000354c8415037bffffafa9b526e1e7ffff36e55e10694ffffedf122f2a065ffffac63989f9e6000000fdf73a1f034000000000000000000000c211ed30ac7ffffe49e3391a82000000000000000000000000000000000000d162bd2a7bdfffff1e039d4e097ffff944bfee1af5000002279b5a06e1fffff8db7f113f9fffffd139a49f0c5a000059f8cc818183ffffbc4ce7e1c3effffe84552deca17ffffffffffffffffffff6772f8e0bfd4000011c9f62573880001dda71ddd6870000057eb80ac3effffffe364323baf0000054651b95dc37ffff02e89360d2fffffe2aa58baa439ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef85e21e42efffffeb333480db4bffffffffffffffffffff49bf05a0f4effffc21b8fca83d40000000000000000000000000000000000007ca88a78d48fffff0cba4a698ffffffdb69d13e88ffffffa6ea297fd6d80000898829997ba000000000000000000001a4fa8b0c153ffffc9db5318b6c0000043597684be5fffffc2f864a5f5dffffff245271f09a00003bb45c4ec8b8000072ae0da1ebffffffe3bb8be1a6e00000a79f0ea633fffffffffffffffffffff85555e6098f0000346b9126a3bbffff93427ae2f4a3ffff6bee11a3601fffffd0ebb92b670000008c92434e413ffffe9089cd43f13ffff3fdc8a53390fffff208486a160d00004e6c19f8bc1400001e1a191a67c8000019441ff626700000385f1fd5ca5ffffaf7120ffac5a00004d98bd24d553ffffb626c066cd5000007c22dfe75487fffd9a92c258afbffff8fc54c781cd9ffff210e94e251ffffff4906df6841c0000148b0049b093fffebb408c0465000000833f984cecafffffcc06836bf7dffffcda6a14fcb2c00001b83ca8447dc00000ef7abb7d4500001ce7607896baffffe4f265de30d3ffffef6b568913f800009b752aed16dc0000317ad33feeffffff2bb17688a58000040bed1650894000000000000000000007be6d92aaa6ffffef96969b8ddbfffff3788b2314dbffff1e5d5059b2e800008780cd26b9a0000202b5c8b8c41ffffffffffffffffffffffffffffffffffffe599bec04ccfffffc72602049c9ffff8fd1711a2afbffffc7aacc9fe26000000cc15ea97237ffffaaa470a0224000012d7821ae62bfffedccf99c517e7fffdb473a14fdb4000030eb93b29ab8000020055c8a76d7ffffb63a9127276fffff320836e14ca00000c33524db3cc0000bbe3c9c1fdf00000800560e67b97ffff4eb8833830e000016fdbcb04be1ffffe041a532081c0000e43d07e6f0900000de256fa21a2fffffdb17562c954000017058eefbba40000787962027188000143cedcc242100003eaf6a4345e9ffffbd860a704bc7fffff1311e6c8ddfffff64e040b86ed000000849cf2c34d00001cece94aaec000009f318758a998000000000000000000003cef345fa9ffffefd738a3fefc3ffffb194dc21d727fffd4a7a10f17f4fffffe089fa06557ffffffda5e49418bffffceeab080728000004dc3384b234000016cad493aa25fffff0fd8bc0fe5200000fb08c02a437fffdf68fc8c7fd8ffffeb00e4c6d94800003492956bb65e000000000000000000020653a304b57ffffffffffffffffffffddae4a9eab23ffff838cc5d4d0180000501df8f0c25ffffffffffffffffffffe702160dc3d0000015f72dcd0b280001288a606dbc00000114d7e6bd55a00002c70dfc989dffffffa543b249a3bffff80160e61b5e80000b43e093ea6dffffa4d0faebc67bfffedf3730220c8ffffc595c121963400000e9e506a1adbffffb953dc664b2800008e1573c62197fffe44de79ad7ed0000022f08b7336200000d152ba6f7380002234accc4f16000003aa1efd9687fffff2d222898d65ffffdd8d8724ef33ffff6d0c4fd03aaffffe3d9c57b48760000403f8273e702000014cc1657a78bffffbe0c5fa371c7fffd4c88809f191ffffddc21882394c00000000000000000001b50419c4d6fffffffb5a9a17d8cffffbf4d06efab4600001778d559b617ffffca86c73d7a48000099daf6439a700000a214450494dffff6d52ab2b3313ffff37cfaf89dca80000fcd6798e8b6000026958d76d67dfffffa1362c02d17ffffa5e72986b40fffffd7bae1385ed0000315fcb79e81c000037e403bf062c00000000000000000000000000000000000114a85c0ea83ffffffffffffffffffffeb4a23c26d1fffff77f8ccf48b2000019ff74f385e7ffffd416f24eeac3ffff6dbbe47a75200000e17cf9542cf00000e5eada9f9e7ffffea1050eb8dc00000b65632c70e8fffff0ff62302712fffffcdbece0470c000044e7696948a4000050df0fe6e6800001119855bb6540000144ed0bb86f40000523b9f5efc280000d467d85f53700000077cd3274a200000825b24625600000228ecdfdbe1fffff9ad7dac22c47ffffeda46d7a2d500000000000000000000040afb1a7cbc0000000000000000000000000000000000000000000000000002f01e1eb75ffffffee32732c66b0000000000000000000026ce876172540000000000000000000075a98e42c6b7ffffd7e97cad2ba000000e984e76c4dfffff95bb3fa0f5c00000af7f2cc7b77fffce267e6cfb10ffffdc613ef402a2000096f5a3d4bd57ffff6c0203e0bf50000205912c8efe700000000000000000000311e2a576ab8000000000000000000003048d525cb9000000000000000000000000000000000001f1e1d335ce5fffffc452c291a8affffd2431761eac00000792a56e144abffff3c582a9e5f580002237366dba6900000699460cd80bfffff5d0a6d9513800000000000000000000f5d41dd7ccd00001bb39c7f8d43fffff899215f60e3fffffe72b76d33d7ffff22f7b4099167fffe5310a0305dfffff324bc6f5c253ffffffffffffffffffffc2de08d4bcc0000247de9efd9f800000804e04b563400002315d12271efffffffffffffffffffffffffffffffffffffa2a04f6c304000054568df5dd30000000e47ddb01380000000000000000000066de43b55e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,330590570098200312)

def pool48_4 : List Key := [(3,7,false), (3,8,true), (3,8,false), (3,9,false), (6,6,false), (6,7,false), (6,8,true), (6,8,false), (6,9,true), (6,9,false), (7,7,false), (7,8,true), (7,8,false), (7,9,false)]
def amount48_4 : ℤ × ℕ := (-0x4673f010f4e80001d7611e3d997fffffffffffffffffffff2e409fa09680000000000000000000000000000000000000000000000000000000000000000000a596c1ba5a100001927e8951bdcffffe4983b55bfa3ffffa3253ed80197ffffcf3b28849e700000c74ec5afcca0000036f72b23767ffffae271dd4ed90000000000000000000011454645a2760000000000000000000000000000000000002d0ff6951590000017447d82a09000014cdbcd83d7a00006614588ac66000003931a101ffeffffffc42d042eee000003f15218c102000017c1f3b7bb7c0000061cd5898364000000000000000000000130470215dfffff6176542e177ffffde08dd54e1affffffb3b4cbcd26ffffffffffffffffffffffffffffffffffffe75a987241a000010272b04875200001a7d7363cf2a0000784c9c115374000056079a7f5027ffff0cb5588f4fa00000a799be48e5800008aa2b9b4dad40001230f6e8321d7fffffa2857ce897fffff1a781ac19fbffffbdfb8625cad000001de8e175881fffff9dbe9bf0c0fffffffffffffffffffffe746dc73bb58000000000000000000025686f0098ea0000111d5fd624c900003b1525353727fffffffffffffffffffce13028b3ba97fffffffffffffffffffffffffffffffffffffffffffffffffff90ad24f9a7dffff8df2a3fbdb63ffff7ac4e39c3847fffffffffffffffffffe5792f5f4bc5ffffee88a780f795fffef28f87f70fefffff573cfa9a89f7ffff7501faeeb7a00001ec968d06fcbffff684683ce2ccc00001823fd73b7a00001061d0457d10000017fc0d7de838000052acfdb36ecc00012ef3d7eb404000018fbef9ffe40fffffdd81e40714ffffffd70913777c80000029c74ec450fffff9cf92e873d3fffff1af0509238bffffff1a5e0674b00000000000000000000036e7ed79b7affffe306d7fce55bffff98e3091af730000007a92823a61fffff3984286ccba000000c995fd8c24000000000000000000004ef006b91097fffdc6e3194d4fb000020a5c55811dfffffe03c4bc1658fffff6238006f252fffff30b5324754dffffdc9479232705ffffd921e81e2577ffff7ab16f9928f00000000000000000000155bb08ef56400000864f1b6d49bffffc593fa534b2ffffff9761a55791ffffbe41b326c02300002d7c477d7ebffffffffffffffffffffffffffffffffffffecbb487335d00000000000000000000000000000000000062956d8e37f000002ad9db5807bdffffefb82a6c856fffffe0a7fd71ef500000000000000000000551e2f7e3968000056028f2fcc47ffff509138d0cdfffffcca54e187752000005af0b0c74e3ffff560d1140f797ffff6c9683e52530000305b1fe30e3a00001c2c9b973c5dffffffffffffffffffffdf3ef1f56390000000000000000000000000000000000000000000000000000d8cc178dad5000000a1dcfa6128ffffddd6bbc101ffffff8815238456500001302ba0d40f0fffff0c4b2fa9365ffffa8d5a56027d9ffffd1a43480bedfffff58df0db5bb40000000000000000000105e834348663ffffc6b322e979f80000ebeff42287600000f8bb0c1880dfffff35dfec62219ffffea9b2b30a173ffffdf8679cbb66fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9348676693a1ffff8a738222f53dfffeea9f993c97bffff814600f5874affff9eca7b072a54000013394b46c437ffff259de4bad2880003633a4a1ca7a000016e4283881fbffffffe461b21a19ffffe7839eeccdf3fffee1d9ada9155000015b913d7036200006562dd6c7e9c00017bb5ce2842c8000009f81cb149100004ec8ecc6e23400001d6981cbe093ffffd3c96c63e227ffff8a7494d3dfe0000720c36cc838fffff94f3853946d7ffffe836c445162ffffffffffffffffffffd6cd20ed05cfffff47b543f9510c0000954a551e8c380007c99b9458ed7ffffa142dfc8d3b20001746586924e500002238201fdda0fffff13dfa2ff9a60000037482584b380001481313bccc380003e562068ec830000311245088d4fffff7648e0749f23ffff732c0768e31fffff2aa313aa19cffffc75a2204aa7dffffe5f6b741972dffff9fa913160c97fffffc323ce594580000000000000000000033c62953c63fffed9d7338d3447ffff2aebd2baa81fffff324a27d4487fffeab353c70f3c7ffff4032115e1d0000007c598ebc5a8ffff91dfd3b47856000018eb03bf0e0600000942aaa51c8800004c62e6c732dfffff9ee766f3e66000006fb604b1d07fffff9ac4e5ac250000008b1999aa5d0000000000000000000072cee2c4c90800000000000000000001b1355de1be1000009299605936cffffd238086dc759ffff0ad45e2b990c0000d528e81acc8000028e902971941ffff70a4d8de0958fffcb892ac56af8ffffc410fe35e4587fff3ae1e811b423fffdc03f79532f19ffff85c25afc440bfffaf22f21a3de50000144b3f8bac2affff55fb3d0adaedffffeca5091075dc000488e41fe4dd280002766088f862d00002e2326bc1d8800004f2dd469d867ffff39c42f1d3ceffffc050f198066200001cf7290dc1d000001b976e24359ffffbcba82cc26c37fffeb8e1b9964cffffefc14f1bbc0b400001eb34e041da7ffffaf24701b698fffff7c8786f026bfffffd291ea2b853ffff569d3b228e6fffff88bb14f39b5000004f6a44535e8000036a11c2ddca3ffffda00dd1f4a27ffff6fcbb599334ffffffffffffffffffffd185dfe51819ffffc1151cc217000000a5f4a838a8f8000005b9cb0831fffff8b1843b2e5980000157a568d05affffec838a77ef8fffffdedc69d61eb0fffff9aeb8c1048e000021a7a2309d1c00021024b14ee54800010f8a46b0706000027ca1011b58fffffbe7bbc4d192fffffff218a6aecb7ffff9822bb2bfe7ffffdc21d7369fa0000000000000000000013d0c6f438e7800007ee5a53806f000004cc1037f24c0000a81b8d7d7557ffffd25cea469a980000000000000000000014e8930ecebffffffffffffffffffffca034a58a13ffffebf73f097d63ffffffaf53ea76c0000000000000000000005654d1b3c8f7ffff7222c54bbb700001cfcdb2a078fffff92d288a0fb680000fd8d89a490400001d8344b382e1ffffbdbfdc3febc800003b4d97a22fd3fffe44abf97b051000000c0953726170000341acd0dabffffffcd0f84baac10000042f7e285b18fffff0e8157c60aa00000e0d2f0dcc94000033b6499093e7ffff9bccbc4996b00000fa920ed7a5bffffffffffffffffffffa270d29282cffffee7312c521850000043bafc9c1d6000000000000000000019ed11c2e004000018f641d515ac00000d965822a1e1ffffd7a299a8ad9fffffc7d1576b1a07ffff075ac86b0fefffff80abb0fc780ffff365ab86a1603ffffd34094ee562bffff7aefa76b9fb0000080aaf2954c400002f073cc77c840000dbf17031f43ffffea0ca6048e200000340a631ad01200003b4a3f3780b4000025036062a19c000048c141c8f75fffffc8f0ca04eecfffffffffffffffffffffffffffffffffffffffffffffffffffe88e1ea78ae800001039ea9b5b8c000046902aa2e37000019c2c5f3d01b7ffff7f511b3e67a00003331ccff8230000050c6d695374fffff246f3fd02cafffffa09613485540000651f6683a2440001541a1ae8efeffffedb8cea781dc0000327e22f23259fffffd140630314400007131a837ec58000022406413427000011c22022b6850000028f2e1516ce000002b571ae26c800000000000000000000000000000000000005e2dccec1dffffffffffffffffffffffffffffffffffffffffffffffffffffa2bb99b7d8e000000000000000000000000000000000004cd9747e69450000cf8089b4048200021e991a15f55c000264dc9c7655500003468160820d300013b096c90b14000000bd17f5de08000003e42eaec27b00000d91186c87d60000f25cdde84788000021530002891c0000619e6d1d56f00000000000000000000000000000000000000000000000000001f840912a16000000000000000000001e2039ad63b8000396922b8b81d0000336cf3c670b2000024a2e3f488be00016bae36d4a7640001c8e577bd9ff00001bed7f9f9e8100002686abded18c00000203b8db23d400004976eb976ae60000e24a192c8158000080cc7b309fbffffe7d517ad50a20000055538dd03e3fffe450f89bbd7c7fffc8ba1899810dffffd9a12b384c1c00007c8bbbcf60b800013de22721e320000abde9a3e6294000000000000000000000e17152be11ffffffffffffffffffffff0d252990e00000214818e49529ffffc8a5ac00fae80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,238527571897065972)

def pool48_5 : List Key := [(8,8,false), (8,9,false), (9,9,false)]
def amount48_5 : ℤ × ℕ := (0x26a040bd16d80001c4a40a77946000007db8e74ed05fffffffffffffffffffffb6c28ba0baffffffb5171862b00000094b14f31b25ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff74658deac2800004c792561db7fffff221f2f77c0400001ff695844d43ffffdae202cabf4ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc1cb29d09cefffff8aad2f95f04000007cc0b1dfedfffff880465caff28000019b0a89da470000080d1d54096fffffd03e0a8f9630000021fa4f9130740000000000000000000091d85c41636800002694d2cd7b20000008a9937c7340000413e5432dc70000000000000000000000000000000000001408504adfa0000007f8744b32efffff365b3d20dc40000256e7bd8fe040000ad1910bbcd2000000000000000000002168f3c576d9ffffffffffffffffffff45eeeef06a2fffffed88b07968f8000002cb4c6e3c800000000000000000000283eb6892e2bfffe8e13af33c947fffffffffffffffffffc8f60802be40000000000000000000000000000000000000c0c8db5981f00000eece1d43b6600001ad25f0a91ec000062050580878ffffffa00516f6fa000007d74e70c83e00000000000000000000000000000000000000000000000000000000000000000000000000000000000176e4cfbb6a7fffffffffffffffffffecb5b811876dffff762c35249a43ffff9d7312ce59580000546c2743691ffffeedc37416641ffffc228b3933057fffffffffffffffffffffffffffffffffffffffffffffffffffa536679fe5d7ffff2bd038d48f9fffff38856f1fded00000da1ef15895dffffe2d7d3026c1c00000000000000000000e088f42e5ac00001dd904d38371ffffffffffffffffffffffffffffffffffffb9b9f82fccbffffeb68b1c6600bffffd81bfa126668000000000000000000005099f49a902ffffffffffffffffffffffffffffffffffffb6835e077dc7ffffb7c9acee810ffffc8d373eaac33ffff6ff74d857a07ffff0b5389d6c4780000000000000000000229b1b8b588a000000000000000000006a57ea99415000003896178077dffffffffffffffffffffd8fb5858e239fffff59532fb0670000000000000000000003479bfe059300000000000000000000039b8e08fbf3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff04994758271ffffc758f3ae70f3fffffffffffffffffffffffffffffffffffd034d2733aca000000000000000000003d5bc26c6960000000000000000000000000000000000003af505b558fffffffffffffffffffffffffffffffffffffdbcdd3c0f0c7ffffffffffffffffffff6eaae2a56d87ffffcb08ce72cd3000000000000000000000000000000000000000000000000000000000000000000012134ce885fc000000000000000000002d42e389e22fffffffffffffffffffffe4ab41d77720000000000000000000000000000000000004f0804f9cf87fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe6f88e19263ffffff24aec0e29600002cd7bfe476dfffffeccc7d02b4d00000b0978978435fffff6032255f530000012f4ca4e7c48000035feedbcfd4ffffffffffffffffffffeaaf9aeefb780000899a4b72dcb7ffffb8fd52a4ca300001ad894c0425bffff8baed21bcbbbfffff9300a98db0fffff56e9eb600980000000000000000000001e54943b04fffffffffffffffffffff4840330d203fffffe348e7f64a600000000000000000000000000000000000000000000000000000000000000000000e31416e89280000375e061312e80000b70d721a60600001e48de9d7dd4000018e70fd3ad47fffff46f5d6ce1b80000c4063d0438dfffffbcd82ebaab800002c900bc407b40000d4916ee809f000000000000000000000000000000000000000000000000000000000000000000000000000000000002577c7563250000086de6f1af0c000000000000000000000f9ca63d3eb600000ff65c0aa5b40000465e4847773400009cf07b176a60000083566539cbd0000419273d1ca140000aa18c3af73e000000000000000000000fbeb13435bfffffc5264f137f5bffffd727c5e83d880000000000000000000131db72dc908ffffffffffffffffffffa5df972a95b4000000000000000000000000000000000002ec8e11e546800000fec12e8ac700000155359e93c900000000000000000000000000000000000000000000000000000000000000000000000000000000000050d35a7702a00002f460e9bfca8000030271de4c250000100d581f8fd90000167aa1aa196a00003decf1884a8000003f93ab5f6aa8000058dc19264ab7fffebd12421ee000000406bedb05ca40000c72bdf870cc7fffffffffffffffffffffffffffffffffffd2d7198ec1efffff9c3687d627efffff4c034648a850000000000000000000000000000000000005b31f8f974bffffffffffffffffffffdb4f729eb8cbffffb348e229439c0000d908aae475e0000160953f32821ffffc6861b15e50a0000615303b76f33ffffffffffffffffffffffffffffffffffff94e0ec29183ffffb4dd78b784c80000000000000000000000000000000000004d6b77360c1ffff8b7a3be43a63ffffe78f266a16c8000000000000000000000000000000000000b22c394f7d3ffffffffffffffffffffbf1853e5d07000050357f3a19d600000000000000000000aba24c9044b7fffffffffffffffffffe4430645bf59ffffd37d4caebc5c00004e416163f41ffffffffffffffffffffffffffffffffffffffffffffffffffffd8d190fb7b58000000000000000000002b4b5d720ee00002b79cfc3d37c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072bc028f9a9000021ce3fa375280000410f3eb8917c00002ccbab26c02000012c9d8178c16000014adcf4f400c00003f438d68b7cc000102a1e86c6ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d9d697e73e6000007dc39a33ef4000000000000000000000000000000000000c7914e03d37ffffc6da5950519000001d200d1cffe7fffff95e4881eafffffe2bff96bb95bfffffe259788d9980000000000000000000000000000000000000000000000000002f1c2aa0a003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7dfd2b838d00000f96d85ea52b00001fff2bec09f000002eb4c8ee21d800013efb262f4860000000000000000000004c71118d0ae0000b6e82125827000007bfb7dd6d86000007ccbd4ec511ffffedc8edb15214000020103c339e3000004a4ccf46be20000058ca03b45b700000000000000000000000000000000000000000000000000000000000000000001a35f67c09b4000000000000000000000000000000000000000000000000000073edf9aaebe0000284a34b7f6f8000000000000000000001bcf0d2fab8000000000000000000000e54c1e91740000034eeaaeaae08000011578eb6a3e000000000000000000001a0066e59358000020c67437860fffffcb52959a2f600002ffd233b734e0000085a697896000000d46f8222d920000000000000000000000000000000000000000000000000000000000000000000005b30cada62800000000000000000000295917c4b20000008abc75b51f0000006d32146e9400001b4b2fa3b8e8000000000000000000000000000000000000000000000000000000000000000000004ff6f1db724000008abc75b51effffffa926bf7b37fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff957bc5f4ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36438050957405824)

def pool48 : List Key := (List.append pool48_0 (List.append pool48_1 (List.append pool48_2 (List.append pool48_3 (List.append pool48_4 pool48_5)))))

/-- The second field bounds all absolute coefficients, so signed
coefficient columns cannot overlap in the positional representation. -/
def total : ℤ × ℕ := packAdd (packAdd value0 (packAdd value1 (packAdd value2 (packAdd value3 value4)))) (packAdd (packAdd amount32_0 (packAdd amount32_1 (packAdd amount32_2 (packAdd amount32_3 amount32_4)))) (packAdd amount48_0 (packAdd amount48_1 (packAdd amount48_2 (packAdd amount48_3 (packAdd amount48_4 amount48_5))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma total_checked : packCheck 63 cr8.size total = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma exact_case : Solves atHundred := by
  have h₇ : Jumps 6 cr6 cr7 cj7 := fun i _ hs => jump_ok cchecked7 i hs
  have h₈ : Jumps 7 cr7 cr8 cj8 := fun i _ hs => jump_ok cchecked8 i hs
  have hi : ∀ i : Fin cr7.size, cr7[i] < 2^(tri 7) := by decide +kernel
  have hk32 : keyOK pc32 pg32 pz32 = true := by decide +kernel
  have hg32 : gramOK pg32 pz32 = true := by decide +kernel
  have hd32 : pd32.all (checkAct 32 pc32 pg32.size pz32) = true := by decide +kernel
  have he32 : (pool32.flatMap (orbitKeys pd32)).Perm (keyList pc32) := by decide +kernel
  have ho32 : pool32.all (orbitOK pd32) = true := by decide +kernel
  have hf32 : pool32.all (fits 32 pc32 pp32) = true := by decide +kernel
  have proof32_0 : flagPack 63 cj7 cj8 pc32 pp32 pg32 pd32 pool32_0 = amount32_0 := by decide +kernel
  have proof32_1 : flagPack 63 cj7 cj8 pc32 pp32 pg32 pd32 pool32_1 = amount32_1 := by decide +kernel
  have proof32_2 : flagPack 63 cj7 cj8 pc32 pp32 pg32 pd32 pool32_2 = amount32_2 := by decide +kernel
  have proof32_3 : flagPack 63 cj7 cj8 pc32 pp32 pg32 pd32 pool32_3 = amount32_3 := by decide +kernel
  have proof32_4 : flagPack 63 cj7 cj8 pc32 pp32 pg32 pd32 pool32_4 = amount32_4 := by decide +kernel
  have hk48 : keyOK pc48 pg48 pz48 = true := by decide +kernel
  have hg48 : gramOK pg48 pz48 = true := by decide +kernel
  have hd48 : pd48.all (checkAct 48 pc48 pg48.size pz48) = true := by decide +kernel
  have he48 : (pool48.flatMap (orbitKeys pd48)).Perm (keyList pc48) := by decide +kernel
  have ho48 : pool48.all (orbitOK pd48) = true := by decide +kernel
  have hf48 : pool48.all (fits 48 pc48 pp48) = true := by decide +kernel
  have proof48_0 : flagPack 63 cj7 cj8 pc48 pp48 pg48 pd48 pool48_0 = amount48_0 := by decide +kernel
  have proof48_1 : flagPack 63 cj7 cj8 pc48 pp48 pg48 pd48 pool48_1 = amount48_1 := by decide +kernel
  have proof48_2 : flagPack 63 cj7 cj8 pc48 pp48 pg48 pd48 pool48_2 = amount48_2 := by decide +kernel
  have proof48_3 : flagPack 63 cj7 cj8 pc48 pp48 pg48 pd48 pool48_3 = amount48_3 := by decide +kernel
  have proof48_4 : flagPack 63 cj7 cj8 pc48 pp48 pg48 pd48 pool48_4 = amount48_4 := by decide +kernel
  have proof48_5 : flagPack 63 cj7 cj8 pc48 pp48 pg48 pd48 pool48_5 = amount48_5 := by decide +kernel
  have verified0 : partialPack 63 cj7 cj8 group0 = value0 := by decide +kernel
  have verified1 : partialPack 63 cj7 cj8 group1 = value1 := by decide +kernel
  have verified2 : partialPack 63 cj7 cj8 group2 = value2 := by decide +kernel
  have verified3 : partialPack 63 cj7 cj8 group3 = value3 := by decide +kernel
  have verified4 : partialPack 63 cj7 cj8 group4 = value4 := by decide +kernel
  have h := (add_verified verified0 (add_verified verified1 (add_verified verified2 (add_verified verified3 verified4))))
  have a := simple_cert h₇ h₈ hi h
  have b32 := pair_cert (gate := atHundred) h₇ h₈ hi 32 hk32 hg32 hd32 he32 ho32 hf32 (combine_flags proof32_0 (combine_flags proof32_1 (combine_flags proof32_2 (combine_flags proof32_3 proof32_4))))
  have b48 := pair_cert (gate := atHundred) h₇ h₈ hi 48 hk48 hg48 hd48 he48 ho48 hf48 (combine_flags proof48_0 (combine_flags proof48_1 (combine_flags proof48_2 (combine_flags proof48_3 (combine_flags proof48_4 proof48_5)))))
  exact conclude ccover8 (a.add (b32.add b48)) total_checked

end EqualCase

namespace LargerCase

def group0 : List (Bundle aboveHundred) := [
  (⟨0, by decide +kernel⟩, [
  (20,.square (sqDigit 0x8010020036f8008fa313a58011e6414138e6f661fc4a80134a8143b886f82273eb4d8fcdfeba07af301b5c0080142155bd7954ff5f9ce484d139f03da876dbdc54006fb0fdecbbf826eddde40074af267f4008a500200400)),
  (26,.square (sqDigit 0x8010298d44598eefa054159f2ebdfd3e46e68f9953377c701a28cf5796d3e1dc2c776c7a054004c8a15acbfb6730ee43d9c800fda714c37e0f1658c96616c6df7bff89135ae158c83904672c077d6f925cc0567afea00400)),
  (96,.square (sqDigit 0x78cc41882da620b696d35f620b696d35f5b4d7dafc03620b696d35f5b4d7dafc035b4d7dafc036bf00e01cfa620b696d35f5b4d7dafc035b4d7dafc036bf00e01cfa5b4d7dafc036bf00e01cfa6bf00e01cfa8073ea7d5c2)),
  (2,.square (sqDigit 0x55d2e25c444971112223fb971112223fb888fedfdbf7971112223fb888fedfdbf7888fedfdbf77f6fddfbdc2971112223fb888fedfdbf7888fedfdbf77f6fddfbdc2888fedfdbf77f6fddfbdc27f6fddfbdc27ef70ae12b9)),
  (109079,.cut (fun u => fastBit 63 u) (fastBit 0x100010117)),
  (7122226,.cut (fun u => fastBit 63 u) (fastBit 0x1000101170117))]),
  (⟨1, by decide +kernel⟩, [
  (60148501,.lower 202 (fun _ h => h)),
  (9148,.square (sqDigit 0x801002004008010020040080100200400801002004008009b959367a3cfa1fb2dbb8502a0c346933366834008009b959367a3cfa1fb2dbb8502a0c34693336683400800be192b7e978fb1fc27ba4f0220a308905486ae400)),
  (10002,.square (sqDigit 0x8010020040080100200400801002004008010020040047cc8d91b74646dd1ba373646dd1ba3736e8dcdb9ab4b853766ec8c9bb2324648d9bb2324648d91923646d4c80100200400801002004008010020040080100200400)),
  (10,.square (sqDigit 0x8010020040080100200400801002004008010020040047cf49e95007a5402804ae7a5402804aea012ba5732fb850ba1730085cc018035285cc0180352600d49a94d180100200400801002004008010020040080100200400)),
  (48,.square (sqDigit 0x80100200400801002004008010020040080100200400718d71ae3a06b8e81d04e56b8e81d04e574139672dc28e9292524609491823031b9491823031b8c0c6d8da3e80100200400801002004008010020040080100200400)),
  (28,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004918014c51f4008008fa98c00923002004008010020036f800b3ee140080170967c006df0020040080100200400801002004008010020040080100200400)),
  (5972,.square (sqDigit 0x80100200400801002004008010020040080100200400a61242484549211522a3e49211522a3e48a8f91f2389a61242484549211522a3e49211522a3e48a8f91f2389b85202403b2900ec9d9363900ec9d9363764d8db1a7a)),
  (2,.square (sqDigit 0x8010020040080100200400801002004008010020040067f556aac1eaab07a0f24baab07a0f24b83c92d25b0f67f556aac1eaab07a0f24baab07a0f24b83c92d25b0f47d2fe5fd4297f50aa147d97f50aa147da851f63ed47)),
  (68,.square (sqDigit 0x801002004008010020040080100200400801002004008e706a0d40c835032064118350320641181904608bf08e706a0d40c835032064118350320641181904608bf047cf91f23cf7c8f3de7bc67c8f3de7bc679ef19e338c)),
  (20,.square (sqDigit 0x8010020040080100200400801002004008010020040065cec1d844b76112e25c0e76112e25c0e89703a0744065cec1d844b76112e25c0e76112e25c0e89703a074406a770ae136cb84db1b63dbb84db1b63db6d8f6dedcd4)),
  (146410842,.cut (fun u => fastBit 63 u) (fastBit 0xffff000100010117)),
  (233323,.cut (fun u => fastBit 31 u) (fastBit 0xffff177f00000003))])]
def value0 : ℤ × ℕ := (-0xc2185d37ffffffffffffffffffffffffffffff6849e370b7fffffffffffffffffe86278635bffffd8813872bffffd29e4dc968000023394e1c5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffeca5db275a7ffffffffffffffffffffffffffffffffffffffffffffb222b00be8000000000000000000000000000000000572770f000000fada06980000016ace880000002643323b800000df134262000000aeecb2b400000d51dbc02000008bf01fe8800001f4e411bc0000016567766800004af61427f0000000000000000005776eeede00000c264b8dac00001edca1e13ffffed1d1aa586000015fda098a7fffffffffffffffffb365f5d6f7fffd02d3c1ed8000008a012f2a000012269cb2effff729f50c33dffff4033419c3fffff148d308ec00001b81fc9888000124f04bb2a00005844e1c0bffffe742453fd9ffffe257597a7400006626dd3ebffff6d7bf696cffff88283a4f60000088496e98a8000000000000000000000000000000000000000000001c606c10fa0000000000000000050e51b837000015aec6fe8bfffffd16cf12100000000000000000000000000000000000000000000001bb2e254a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007989c9b8000006cf93ecc0000018b6fcc640000083eaa21c8000060c75511200000d5943ba6800008b9a78dc980004cdcbb9ee800016118176a9ffff6480788ae800003b6430b4f7ffff1058cc2180001fbad449aa00002646ce87700002223abd4400000a5ce3643d800003a879fcd200000000000000000000000000000004ab00806b00001f82bba0920000c5ff5f56a800029bf4d66f0000060fa0a2c740000b6a7a490c000051ebf68f0000001a0496614800000000000000000120671f2e000008243517c000003859f082a0000000000000000000000000000000106fc1699a00000691e90ca000000000000000000df0eab8bc00004498db19f3ffffffffffffffffff90712e3be00029eb499ae200014492bb59a00003fafe88dc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109b16c648000158bd586c60000463f6fba4400016639603040000b1b1f8d2b8000115a635d070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fdd63f6d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a52f7dfbbffff2a0f1c025fffffe7a380117fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe627c818080001bfad9b7b2000048cb6f10f000000177e42580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065ef3163800024b672d606000061efd63cb00002b114dbdb200013c448031c00000921b0fc2800009093bdf0300001555b441fc00000000000000000016acd9bd37fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3db758eb00000020b53f580001199df84a2000012458b31d0000282c47463f0000b76674df9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fa85cfba000025314b5cc8000168d1cecc200004e698f5a400000c4246191b80002b8f2bf638000053bcf1ed400004bd14c8802000096aca134080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022bcd6d6c7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffee3c5382f000003d0af99fc00000007d65d28000000027be0e,47209177798022)

def group1 : List (Bundle aboveHundred) := [
  (⟨2, by decide +kernel⟩, [
  (30,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801671263f98311e9c6c00800d8e533ee7ef52d63c0080149964be78237092bc0080149964be78237092bc0080162d2f3f882f269b7400)),
  (12,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400800ff2023f98011edc64008012b9a3bee81553562c00800e1a40c0c7f2c9667c00800e1a40c0c7f2c9667c008016a51f401832fb209c00)),
  (25708,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008caf71ee4be7b92fa5f5516c0cd99b3f666cfd9fb38047cb196341958d0660cca147cb196341958d0660cca17ccd05a0c4168310620c35)),
  (146,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400b8532264404991012024a95af1b2363fd8d8ff5fea9773f04608bc5822f15e2b4a73f04608bc5822f15e2b4a9f519e33b558ced55aabf8)),
  (24,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008b51d63ac348eb0d21a3cf812b2564a545929512a3268a102e05bf0816fc1f83a18a102e05bf0816fc1f83a186158eb1dc2ac770ae1464)),
  (272,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400800b9ee13a36af3ddb34008014651f45d952c264d4008010020040080100200400)),
  (6,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004004a69092123e4848f91f254b5b6fadf5c2b7d70ae15ac8010020040080100200400)),
  (427412,.cut (fun u => fastBit 31 u) (fastBit 0xffffff7f00000101)),
  (237266155,.cut (fun u => fastBit 39 u) (fastBit 0xffffff007f171701)),
  (1115,.cut (fun u => fastBit 33 u) (fastBit 0xffffff40fffdfdd4)),
  (88558051,.cut (fun u => fastBit 31 u) (fastBit 0xffffff7f00000001))]),
  (⟨3, by decide +kernel⟩, [
  (106,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008008fae1400801249b74008013219c4008014c168400801181d0400800b629440080100200400)),
  (17620,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040048ce05c0aefb851b636d2fa7513226519a7513226519776f15e2c09a7513226519776f15e2c09776f15e2c0959ee8dd1b77)),
  (20,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801211be40080144577c008010e9e34008010e9e340080109decc008010e9e340080109decc0080109decc008008fae1400)),
  (328248028,.cut (fun u => fastBit 31 u) (fastBit 0xfffffff700010111)),
  (283575,.cut (fun u => fastBit 35 u) (fastBit 0xfffffff0f7717111))]),
  (⟨4, by decide +kernel⟩, [
  (9724,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002564e147c905e13a5784e95ecbf8784e95ecbf87b2fe1f83dc784e95ecbf87b2fe1f83dc7b2fe1f83dc7e0f7251cc6)),
  (162,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010026c435aacfddd1ba6746e99fbb8b746e99fbb8b7eee2ddcbfc746e99fbb8b7eee2ddcbfc7eee2ddcbfc772ff2e1332)),
  (63424,.cut (fun u => fastBit 41 u) (fastBit 0xfffffffcc0ff00fd)),
  (243096,.cut (fun u => fastBit 31 u) (fastBit 0xffffffff00010107))]),
  (⟨5, by decide +kernel⟩, [
  (108,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801242325a47e538249da77691da14d376cb192094ee6ccfc1d1ca65bcf51c0c754ead8d8841647cd9990400)),
  (28,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200583800d4998bfd801141f7af277718658400800b6daf429b85029e840080b1f23440063100200400)),
  (1088,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200346b84f49e93407a4d01a04297a4d01a04296810a614cc87a4d01a04296810a614cc86810a614cc88533226449a)),
  (168,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020023eaeb30660c8398320e41c4098320e41c409071022041f98320e41c409071022041f9071022041f88107e0fbb0)),
  (198211,.cut (fun u => fastBit 29 u) (fastBit 0xffffffff044c4ccc)),
  (10442895,.cut (fun u => fastBit 31 u) (fastBit 0xffffffff00010117))]),
  (⟨6, by decide +kernel⟩, [
  (72695765,.lower 202 (fun _ h => h)),
  (160376,.square (sqDigit 0x801002004008010020040080100200400801001cf2be80100200400801001cf2be8010020040080100170a9a8010020040080100200400a854ea913f4a44fd1f2b50a854ea913f4a44fd1f2b50b85272d63ccb58f31d7333)),
  (191376,.square (sqDigit 0x80100200400801002004008010020040080100150c068010020040080100150c06801002004008010020e3b280100200400801002004008593c5d649775925dacbf88593c5d649775925dacbf86875a9ac4de6b13791f441)),
  (24060,.square (sqDigit 0x801002004008010020040080100200400801002134fc80100200400801002134fc80100200400801001913aa80100200400801002004007ab301a740469d0115ea3e7ab301a740469d0115ea3ea5ac25ea4557a9156a8c36)),
  (61160,.square (sqDigit 0x801002004008010020040080100200400801001b1bbd80100200400801001b1bbd80100200400801001db34a8010020040080100200400706f22243f7890fde453f3706f22243f7890fde453f38f0dc1e648779921e2c5c2)),
  (52,.square (sqDigit 0x801002004008010020040080100200400801001fe47380100200400801001fe47380100200400801002e139d80100200400801002004007dd0562d3608b4d820f2fd7dd0562d3608b4d820f2fd630ec22bc1f8af07d94425)),
  (114,.square (sqDigit 0x8010020040080100200400801002004008010020541a801002004008010020541a80100200400801002042a680100200400801002004009ab0c642c5490b152373b29ab0c642c5490b152373b26bcd5d1f36847cda25233a)),
  (458,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801001922e09b948200400801001922e09b9482004008010011f31ab8539a00400)),
  (200,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002e133547d32e004008010011f4cbb84cd6004008010020040080100200400)),
  (308,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010019aa3e99770a0040080100265dc266a8fa004008010020040080100200400)),
  (352748,.square (sqDigit 0x801002004008010020040080100200400801001d9c428010020040080100226bbe801002004008010020040080100200400801002004006e28fa77cad9df2b58444391f70988b53622d4e7c3bd8010020040080100200400)),
  (122684,.square (sqDigit 0x8010020040080100200400801002004008010020cb2a80100200400801001f3cd68010020040080100200400801002004008010020040047cec9e0c1f78307e5aadfb8513a1fbe187ef85a5d218010020040080100200400)),
  (10,.square (sqDigit 0x8010020040080100200400801002004008010011f2f980100200400801002e150780100200400801002004008010020040080100200400a631d638c7a8e31e9ed27359ee2dc7b8671ee1a1358d8010020040080100200400)),
  (1628885800,.cut (fun u => fastBit 23 u) (fastBit 0xfffdffffff001701)),
  (1216518239,.cut (fun u => fastBit 63 u) (fastBit 0xfffcfcfdff03037f)),
  (1706825981,.cut (fun u => fastBit 41 u) (fastBit 0xfffdfcfcfffd40d5)),
  (593717164,.cut (fun u => fastBit 31 u) (fastBit 0xfffdfdffff010115))]),
  (⟨7, by decide +kernel⟩, [
  (26360,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002003f780100200400801002004dc801002004008010020040079f67ecfcfbb3f3ee7dc6b73edd5baa3e6ea8f91f2b87cb012022ed808bb576b40)),
  (1898,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020044080100200400801002003bc80100200400801002004006f311622b9c88ae71ce280b853ce79be99e6fa5f4baaa331da3b3868ece19c335b)),
  (16,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020047a801002004008010020055780100200400801002004007dcf09e1334784cd19a44447d09a1342c84d0b2162cba8f0da1b38286ce09c145e)),
  (343435879,.cut (fun u => fastBit 23 u) (fastBit 0xffffffffff007f01)),
  (484868,.cut (fun u => fastBit 15 u) (fastBit 0xfffffeffff7f0001))])]
def value1 : ℤ × ℕ := (0xc0c97af80001240ebdd73fffefb00be5cb7ffff0bbc442d000000000000000000097d4167ba000010f8e4c7e00005542bbb7020000143d4879400068d3b344abffffce85c9c27dffff0a753f1db7ffff8a532243a800029bfc5b4c1ffff92fba43bdffff9f3502efcc00004cfd883468001355a215f8c0000000000000000343a5c80257fffffb45aa25d7ffff62efa40a1ffffe309aea5a7fffdf2e726d77ffff2c47683b27fffe5d5d17445ffffff50237ec7fff9bf62d07b1fffdf00b2f1caffffdfe2dedaa9ffffd742e2fea8000000000000000013baeb42088000a6ae9c16e3ffff0f91f4c79fffff6c1c7209600000e723871effffffffffffffffffcedde52f8ffffecd5d15a3bfffd03fc29b1fffffc56743ec9400018c351554a7fffc15391ec1000001e9172ef1ffff91c935892fffff2b54f189c7fff97b41ec467ffffc6ab503e9fffffc0bc6e0e7fffec124f6582000040cd2453f2000acacc979ebffffdc3d2c1ad800012eef068477ffff01d0a93b3fffe52129ddf8fffff51e52c38a00000000000000000335e304c39ffffd1dae5c95fffff43a533837fffc2f890c53efffe3ced0adc73fff3ede9d85d0000001bb226c86000000000000000000e0db71395fffe3942fa2c0fffff307a9bb71ffffd73b104d680000df344a9bc00021bef130cdfffd7a1fb59a3bfffff4db38bfcfffe98b6bcf3a1ffffcb072eef97fff9b2b00511ffffe7c1c1f6adffffbd1601b0e5ffff5082e0435ffff7ab7317443ffff8dee8a523000020af6c66f000045a236a3e680001cf518fdebffffbcab4d772fffff14268d4b7fffe1ac82f278ffffe379e8c9cc00008a491833300019af4c2c1900000c7b37c3b0ffffff47b66a8e000039419ad56000057e48034740001c404ca161000071d6139665fff8f23ca3f400000063054d4efffff63ab7df96ffffda162152980000102545c12fffffffffffffffffecac29c63f7fffbe8c04084bfffeee350fdb2ffffffffffffffffff491a9ed6a000000d6438dc5ffffd67fc0365ffffce7df95421ffffd90e05574ffff489d762215fffffffffffffffffe4c5a0cc68000080ae55c7880001e9b6446ddfffa7c5788b8900001ab376f061fffb916b476b900000dcfcbf419fffaf3891cbb30000edacf936c00002def0ee689fffffffffffffffffffffffffffffff85286c619bffff25fe94c457fff3db5f4c9b9ffffa48d5c29b8001b598aef8e9fffe6f5813c09000042759ac4ebfffd38589f39c0000600a67831800075975da5db7fffffffffffffffffffffffffffffffffffffffffff4b7ef2a06ffffcde60950d600000c948f83bf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbaf6901ea90000a5ba749c8ffff92f733cb2affffca347be1ea000067a1ee98180000000000000000003cde29e2000010e1bbd13c0000225e4da6e800002c4d1d6a0000034fe483c50000090b08cd540000396b1726bfffffbdd81b483fffff08da0fab0000032dbba35fffffec1303bd28000132ac8ccebfffff19fce37980001e2327a1bffffffacb846608000c8fd6903900000276f99d2f7fffda5b7ced60000059723e17bffffea9577add3ffff79f2599bd80002a9a783469fffdb775a5d8a00022d3c7301ffffffa9cf2faf20002a55f4c973bfffff118325e280002fe7c4f9f6000181068798effffdc6116fed400017f3e27cfb00010566201139ffff831de54e9800013a5099788000a3f23241b07fffc0579582bfffee1884e0b1d0001e80a91cb97fff9f884dca7f0000b2d5969f87fffaee4cfb0b5fffe47141e74f1fffcddd2dc9377ffe64dd448c620000179d543087ffffcb696f46fffff5dcc93e91fffef6683732840000fff2d07307fffaee649f48fffff14a644874ffffffffffffffffff8a532243a7fffe339f4cef7fff75adb2966e000195aab4c8aa0003a4971ace0fffe8e46554453ffff3f09db675800055d1ccf0d600059109b308bffff3f2d0f3a3c0000168b1cc9d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000760f38946000023eab097000000b89a77b380000c7335f803fffff9bf7aa4dbffff71ac53b6a00000206b96e4800005415e7baefffff7caa57b23ffff0f37e0cecffffe956154728000baaecc0e8180000a8a06f9a2000025666402f8000081794d1adffff397d9e0eeffff16f1b25d7fffffdad7c5ae4000018bc0f63cfffff55d2610f9ffffd1967e8877fffd06d09e3657fff2f31d8085bffff8b2e20db9ffffbbff42e05bfffcdba1a22248001f3ad1b0bbffffa485eb0565000024bfd6103200002690b4d1efffe545928eaa3ffffd4de4c54affffe03429ead9fff91979ad9edfffffca85fd04200000000000000000000000000000000ad484c6a7ffffffffffffffffe358d5ae310001e554a6d0efffff550574ca70000af0fa5f2440004995ee640effffd6b7c2aebbfffee56dc741f80017d8f90f85ffffe140858e5fffff25e9cd3f1bfffff05909824ffffdd74cb68c1ffff9d499d8e17fff29d11195f7fff8f1066d22d800245c2b483200000184a86be67fff74be537e4600135cdd36efdffffb64da1ff5bffefcb3877fd4fffe659277e6dc0005a51527238ffffc20710982bffffddb5bfed2ffffe3d494527bffff89dad8eb380028ba16b9fb800058ae77b972fffde13bc12167ffffc8ebb7c597ffd1931f54b67fff979fc16daf7fff34e55ed578000265f49d0790002b003374668000000000000000054da3c29a340012a5e2ecba8ffff35efa960b7fff23274f940efffee6fa2e0d63ffffffffffffffffc3df97e65d6000a6d09beec2ffff5111970e7a000000000000000026bf792147a0007edc65a92ffffaf0891545e4000d75400027d0002311bd86d57fffbf59e20e6e7fffebfbb809e4000037f2dc78080000000000000000000000000000001bf96e3c03fffed0158b998ffff74927f2749fffc9bced41d980011649ff5cffffffea492754c800062b43c187600047054ab327ffff5decbc60b600013ca63dba20000c6dc4683dbfff5c291ece547fffffffffffffffffffffffffffffffd78344743fffffe377cae5ffff155109f64dfffddbbef35150002f425636a5bfffffffffffffffff55f3b1309c000875d1d4b960000e71c7370fbfffd09573ca29000044bea00f1ffffd0678ebc520005bc8ec52253fffb3df31b3c500007931fc3ebbfffb26eeffb15800236a0a9d617ffffc8951902d00004e861e128400007aa566d6780013e3f7272efffffffffffffffffffc9784eaa2000072bf1bb620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce49eb427800002a2152c940002175ec3af53fffb5eb6a80047ffe76bec8416ffff8c122f7f3b00003f6d2961d800002298887e980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008cdc3296a20007cdcd1503d0001019a8c198ffffa1a21f19cf7ffda7b712e54bfff8d5cc7ae9fffffffffffffffffffe884332327ffffc5edcc380000000000000000000000000000,541624559926214)

def group2 : List (Bundle aboveHundred) := [
  (⟨8, by decide +kernel⟩, [
  (538,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008014ad623e78237092bc008014ad623e78237092bc00801681243f28313f588400)),
  (57312,.square (sqDigit 0x801002004008010020040080100200400801002004a080100200400801002004a080100200400801002004c280100200400801002004007b2a4548c0552301602bcf7b2a4548c0552301602bcf6471e63cdc28f370ae134d)),
  (15528,.square (sqDigit 0x801002004008010020040080100200400801002003ac80100200400801002003ac801002004008010020041b80100200400801002004009451da3b39e8ece79cf2cf9451da3b39e8ece79cf2cf6ad70ae1415b850560ab27)),
  (327061810,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffff7f0000)),
  (697393,.cut (fun u => fastBit 31 u) (fastBit 0xffffffffff010005)),
  (65413499,.cut (fun u => fastBit 31 u) (fastBit 0xffffffffff010101)),
  (197926658,.cut (fun u => fastBit 23 u) (fastBit 0xfffeffffff001717))]),
  (⟨9, by decide +kernel⟩, [
  (1297087136,.lower 202 (fun _ h => h)),
  (146522,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004009c30ca193b08010020040092efa1f42f380100200400801002004009c30ca193b092efa1f42f3b8527e4fb9c9990d21a3999990d21a3998e302a052be)),
  (70308,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040047cf01e054980100200400846e49c937d801002004008010020040047cf01e0549846e49c937db5d542a83ee75f1a634ca775f1a634ca7722e7dcfccd)),
  (780,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400662e85d0c0780100200400a6d28e51c3a8010020040080100200400662e85d0c07a6d28e51c3a810e61cc23e90efa9f53d790efa9f53d7b3d31e63cb9)),
  (70,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004007cce41c82ec80100200400628dbdb7c0e80100200400801002004007cce41c82ec628dbdb7c0e5f72ce59d7fb85442884eab85442884eab533be77d1b)),
  (17292,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080167d30c00801002004008015215c400801002004008010020040080167d30c008015215c400801441784008017091f4008017091f40080154957400)),
  (196,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008014517640080100200400800ce264400801002004008010020040080145176400800ce2644008008fae140080112ddac0080112ddac00800e0a3f400)),
  (54302,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040051f6dedbc1e8010020040068725e4bb688010020040080100200400ae292524be297ada5b4c98801002004008a970ae14247588f91f3dc80100200400)),
  (31162,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400b8532e65d59801002004009ab23a47514801002004008010020040047ccd59aaa7656dc9b92ec801002004008a900e01caf758ff5feb5180100200400)),
  (208,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040091f01602bca8010020040047ce31c644280100200400801002004006e2fedfdc36b851d23a3be801002004008c0fd9fb53e74102a052c280100200400)),
  (1242058,.cut (fun u => fastBit 51 u) (fastBit 0xfffff1f0ff10f771))]),
  (⟨10, by decide +kernel⟩, [
  (562019213,.lower 202 (fun _ h => h)),
  (34976,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010023a3b880100200400801002162648010020040080100200400b85375d6ba375ae8e6b3d6a4ecbea1c84a872125fb5d982c8214b81852e05e9ae3)),
  (1862,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100214b1d80100200400801001ddca58010020040080100200400b852b5fac3b7eb0edf2bab7c301d6dc365b70d933b3f94b1edf7c297df0a5fdb2b)),
  (312,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100190b19801002004008010020bbd380100200400801002004008c13ae9434ba50d2db34855591caaeb9fabae7d9e34f79970aa6befa9afbe29c7e)),
  (76,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002e14c5801002004008010024b50d80100200400801002004007babfa4db2f936cbd68a8e80b4a206398818e623db24adafa61fb0a87ec2964b79)),
  (146,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002c7412801002004008010028551b8010020040080100200400880c8de1aae786abaa7c3654a901ecbed7b2fb57746f582b0a58392960e4ae13cb)),
  (136,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010023044c80100200400801001c941e801002004008010020040082eef13f2d14fcb451f36487943a58db29636c9a8d086814f5d3c8274f20a443a1)),
  (656,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801001ffc7d8010020040080100207bab80100200400801002004006bf0c23f42a8fd0aa36b45acd072253a5894e951f492651101efb927bee49f0358)),
  (496,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801001ed49a8010020040080100211c4580100200400801002004006f72a1b43eb6d0fae1947f62cd2a3e4358f90d54fbb2976e3dc8bce722f391f4de)),
  (2,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010011f457b84ea6004008010022e2e77494660040080100206b167e73aa00400)),
  (373812,.cut (fun u => fastBit 15 u) (fastBit 0xfffffcffff3f0001)),
  (430175,.cut (fun u => fastBit 41 u) (fastBit 0xfffffcfcffd554d5)),
  (3367553,.cut (fun u => fastBit 15 u) (fastBit 0xfffffdffff170001)),
  (1867629414,.cut (fun u => fastBit 31 u) (fastBit 0xfffffdffff010015)),
  (368535587,.cut (fun u => fastBit 49 u) (fastBit 0xfffffdfcff40fdfd))]),
  (⟨11, by decide +kernel⟩, [
  (35868,.square (sqDigit 0x80100200400801002004008010020040075d2524a4f3801002004007df07a0f43280100200400b854fa9f3848010020040080100200400822f89f13cea5334a693ae8a4db1b630d5aecb99745247cb096147c80100200400)),
  (40376,.square (sqDigit 0x801002004008010020040080100200400ae91ea3d2fc80100200400ae91ea3d2fc80100200400b46ff9ff23e8010020040080100200400ae91ea3d2fcb46ff9ff23eae91ea3d2fcb46ff9ff23eb46ff9ff23e8b8cf99f3e0)),
  (20398,.square (sqDigit 0x8010020040080100200400801002004006bd122243d8801002004006bd122243d880100200400882e21c441780100200400801002004006bd122243d8882e21c44176bd122243d8882e21c4417882e21c44177bcce59cdc2)),
  (60,.square (sqDigit 0x8010020040080100200400801002004006defd1fa50b801002004006defd1fa50b8010020040097132a653f680100200400801002004006defd1fa50b97132a653f66defd1fa50b97132a653f697132a653f68248f91f359)),
  (20,.square (sqDigit 0x801002004008010020040080100200400806e65ccbc080100200400806e65ccbc08010020040071f1ea3d3828010020040080100200400806e65ccbc071f1ea3d382806e65ccbc071f1ea3d38271f1ea3d382820fb9f75c2)),
  (36,.square (sqDigit 0x801002004008010020040080100200400b851aa352a18010020040047ce59cb55f8010020040080100200400801002004008010020040047ce59cb55f80100200400b851aa352a1801002004008010020040080100200400)),
  (214,.square (sqDigit 0x8010020040080100200400801002004008008fae1400801002004008017091f400801002004008010020040080100200400801002004008017091f400801002004008008fae1400801002004008010020040080100200400)),
  (5296,.square (sqDigit 0x801002004008010020040080100200400801301a040080100200400801301a040080100200400801145d7c008010020040080100200400801301a0400801145d7c00801301a0400801145d7c00801145d7c008017091f400)),
  (1366942716,.cut (fun u => fastBit 15 u) (fastBit 0xfffff1f7ff170001)),
  (301655135,.cut (fun u => fastBit 23 u) (fastBit 0xfff1fff7ff001707))]),
  (⟨12, by decide +kernel⟩, [
  (66,.square (sqDigit 0x801002004008010020040080100200400b8540a815bc801002004008010020040080100200400a3b2564accf801002004008010020040080100200400a3b2564accf47cbf97f2445c6dadb5b315c6dadb5b3180100200400)),
  (38,.square (sqDigit 0x80100200400801002004008010020040071d70ae13528010020040080100200400801002004004852ba574728010020040080100200400801002004004852ba574728e48f91f4aeb7cd49a938eb7cd49a938e80100200400)),
  (25512,.square (sqDigit 0x8010020040080100200400801002004007552424850f8010020040080100200400801002004006a6eb1d645c8010020040080100200400801002004006a6eb1d645c7552424850f6a6eb1d645c6a6eb1d645c55a8f91f388)),
  (52,.square (sqDigit 0x801002004008010020040080100200400aef2825023e8010020040080100200400801002004007c2c21844418010020040080100200400801002004007c2c2184441aef2825023e7c2c21844417c2c218444148730260323)),
  (16,.square (sqDigit 0x8010020040080100200400801002004009d11662cc628010020040080100200400801002004007051be37b8c8010020040080100200400801002004007051be37b8c9d11662cc627051be37b8c7051be37b8c89711a2323e)),
  (470,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400b84df5bec6b80100200400801002004008010020040047d20e41b95801002004006750ea1d3d198cf19e342f80100200400)),
  (80,.square (sqDigit 0x8010020040080100200400801002004008013c587c008010020040080100200400801002004008017091f4008010020040080100200400801002004008017091f4008013c587c008017091f4008017091f4008017051fc00)),
  (2329961,.cut (fun u => fastBit 51 u) (fastBit 0xfff0fff0fff17711)),
  (411135,.cut (fun u => fastBit 13 u) (fastBit 0xfffdfffdfffd0445)),
  (2360874,.cut (fun u => fastBit 59 u) (fastBit 0xfff0fff0fff110f7))]),
  (⟨13, by decide +kernel⟩, [
  (1097728709,.lower 202 (fun _ h => h)),
  (392176,.square (sqDigit 0x8010020040080100200400801002004008010015b37f8010020040080100200400801001e8c6980100165b978010020040080100200400801002004007a31a565b979df709e3c4678f119cdc487433663acd08eb3418fbb8)),
  (109516,.square (sqDigit 0x801002004008010020040080100200400801001d1d648010020040080100200400801002593ff80100298b65801002004008010020040080100200400964ffe98b657fb0f91f29847ca61cac4575ec82a4485a912156e4b7)),
  (77050,.square (sqDigit 0x801002004008010020040080100200400801001ee4588010020040080100200400801001e531b8010020041c801002004008010020040080100200400794c6e0041c5950c29942aa650a91f5a16dd2369d363a74d8dd3503)),
  (25726,.square (sqDigit 0x801002004008010020040080100200400801001c5557801002004008010020040080100273ba0801001f04218010020040080100200400801002004009cee81f042147d55de6cb779b2dde231b92101d943ba650ee986bc7)),
  (106,.square (sqDigit 0x8010020040080100200400801002004008010020d3a080100200400801002004008010023e494801001b24be8010020040080100200400801002004008f9251b24be54ad99ef3907bce41c623ea9157ea0c94a83252a0c41)),
  (272,.square (sqDigit 0x8010020040080100200400801002004008010022fbfc801002004008010020040080100232bda8010023ab7c8010020040080100200400801002004008caf6a3ab7ca0aeea21387884e1d1f39690356db0bf86c2fe1dd36a)),
  (203272,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002e14bd8010020b4bb80100200400801002004008010020040047cd0df5345801001a5db996a91e00400801002814705fce4200400)),
  (10286941,.cut (fun u => fastBit 27 u) (fastBit 0xfffdfffffff01071))]),
  (⟨14, by decide +kernel⟩, [
  (137770,.square (sqDigit 0x801002004008010020040080100200400801001f1cd180100200400801002004008010020040080100222b3e8010020040080100200400801002004006defe203c14ab4f95fec91510f09b44e2510f09b44e247d089f2b4f)),
  (54252,.square (sqDigit 0x801002004008010020040080100200400801002a8b26801002004008010020040080100200400801001b6b8c801002004008010020040080100200400724f95b7380ad118e894d9a27301c8b3ea27301c8b3e674be9d9a3e)),
  (102,.square (sqDigit 0x801002004008010020040080100200400801001b8b7f801002004008010020040080100200400801002374f880100200400801002004008010020040047cc9193b6872cf2a1cd1c8bd07624c8a8bd07624c8a6c6fd61fcda)),
  (74,.square (sqDigit 0x8010020040080100200400801002004008010023e541801002004008010020040080100200400801002e150a801002004008010020040080100200400908f1178ba968ab29a62ce875345812de875345812de4a93f2b73bd)),
  (12,.square (sqDigit 0x801002004008010020040080100200400801001e6c0c8010020040080100200400801002004008010025444c801002004008010020040080100200400846c097b33e9c31569b3276890c6024326890c602432b84eca7eb8c)),
  (1042,.square (sqDigit 0x80100200400801002004008010020040080100194c7a801002004008010020040080100200400801001f7ba5801002004008010020040080100200400a7ec31f548b603202e13ef7871ee613c77871ee613c753ad05c7c49)),
  (3484,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400b8537a70d5f47cc898faa180100200400)),
  (4634523,.cut (fun u => fastBit 51 u) (fastBit 0xfffcfffdfff07551)),
  (3877235,.cut (fun u => fastBit 49 u) (fastBit 0xfffcfffcfff4ddd5)),
  (974310,.cut (fun u => fastBit 51 u) (fastBit 0xfffcfffdfff07331)),
  (1823188315,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffdfff70001)),
  (335833964,.cut (fun u => fastBit 45 u) (fastBit 0xfffdfffcffff444d))]),
  (⟨15, by decide +kernel⟩, [
  (20196,.square (sqDigit 0x8010020040080100200400801002004008010020059980100200400801002004008010020040080116e005198010020040080100200400801002004008010022dd1947c9cd39ba85c4d39a74175c4d39a741764f11622cd0)),
  (394,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008008fa002ee801002004008010020040080100200400801002e1512800acea6c00800e323a400800e323a400800bbe88c00)),
  (34,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008011520048c801002004008010020040080100200400801001d6374801229bb4008008fae14008008fae1400800efa21400)),
  (270,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400b84fb1f651b47d0520a2e580100200400)),
  (226191,.cut (fun u => fastBit 17 u) (fastBit 0xfffffffffffcf550))])]
def value2 : ℤ × ℕ := (-0x90a65b4dfffff33a894032800031a1833a7400011430e888d80000000000000000000000000000006389c05328000180ed885d7000728819ba1d800029d51b5dcd8002623351be27ffffa1d24ae198002749003af4ffffe714519a5b80009684945e25ffff6ce539f838001609a2582f800018de302eda000154b70bd7efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc3523181affffef4d28be24000000000000000006526d5ccedffffb7b9da34980000cfe29b37bffffffffffffffffffe2f76512c0000e8c29bfbb800098dca51cca0000061d2f5d57ffffe68a8d683ffffffffffffffffff23aa2bc73fffffffffffffffffed3362f70ffff7a5515a2b800000cbe04bd78000284f045abe800133e996f5f00000a0f9ed7bbffffb92fea790c000272919129f000126ca2f14fdffff51ef569da7ffff14ea45e620004efb724e640000457aa97d220010ceda780167fff45e1d7f167ffffdb665c9b8ffff56e45e5e8a000071ff143a2800013e54aafffffff8f0660c07000014c1f1c0d20000dd14a29397fffeac9739429fff4a4e4a42f77ffce5ff9aa4afffffc9396677b000000000000000006a3f4b882980000000000000000098bf5ad0300004d329f2b1600011901392147fffe20cfd2f3dfffee7d6450e1ffff6221764c57fffefcd484a3d7fffe9d4cf70d1ffffc4388395a7fffd6c402f08bffff060734d49ffffec1d5b74200003bce5b836880000ec0c4ea31ffffded9b2f0200004672309d840005dd7d53d108000d07565b8e9ffffffffffffffffffce2c803b5ffff566cbcfe4ffffb3f8332ca80003cff07ce740001d2c973c5f40000d7cf6b5feffff218d46ead3fffee3550b4cf800004d26f716400023639c7ab20001cb262f31d6000ab12817c16fffff6879c9c7e0004e2d543e847fffe4148123cbfffff6226ce7c00013a5b899da1ffffc88a8fd76000014eac424fe0001cf02f4cccfffffe6af01a2c0004962d0b6cf800024dea323b5fffffc5c50795800035d70ef99dffffff01b945d7fff7f21077bd00003e85c0f5e600001cbfac7e980000ccbec513f800285fbd410f5fffa1fb6bbcde00002a5b0efb4dfffa468144a4580003e9eb1e48e00050a3273ef800009f80bfafd1fffd4f10d7cff8001a2338c16ae00024e0da90a1ffffafc1d84e4ffffd6f35168818000e42dfa0989ffff81cb99462800211bbd3f229ffff83d77ff517fff7be1220cb9fffcbfc11a16f00009e1b81ae500007f17635ebc80007a4f4327aa000266784f6337fffe971dc6331fffb2eab4e81b8006a89214a34200007a5f8074fffffcd427bf7d200039e17e13eeffffa71d45464e0006b4c769c5dffff5c1c35f7b3fffe197d625cc0001ed8a86cec00004e69f41f4effffb4b01961b80001ecc70283e000001b89119afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd78b2aeae0000148ffdc7980000230b3a26700004dd9ca5ce200005694d1d83ffffef89eefde3fffffffffffffffffefecc0613e000078fabcc237fff9bb986a5d2000274b9e31ccffffa17d079035ffffee1293277ffff9a0fd8d294000090616bc637fffde2c10fcca00000000000000000132d1a588000028eaead9b00000b651014e180000bd3aaa92b7ffede0a0e9a8ffffffffffffffffffdc35021207fff767ae2b2cf0000212fc49a1800038b903fd9cfffe8f2dce9ec3fff5797d6ded37ffe783a05e78dfffe4d649dfe700022fead36c580009f5315e3528002e3b2037c34000bb245e7b808001c372be02980019ffde256a0fffe70bd5af12ffff5f3390a7e7fffe41ca94098bfffe881f95ec1000019af98dcb60003a369a7b40fffe82e45d122e0000520ff2930000028d9d75b03fffb1b9c3a38c00006fc9a7bbfdfffe376253f05800087802d1d63fff7c1480b1947ffdd1baf086bc0005f47fe61b57ffeb52ebe3cc5ffff1c98d80637fff635369c3600011868ce3267ffff9d3078d3a20000000000000000063e9ad59b2000067462c576000027440dc33fffffb02053f317ffda0b6ffa1f800107ab18328880000000000000000075878f181000033d44c66f60000a07b07e400001d9eb1ea1affffd484d0cd11000042a6cb18e4000146329ed4d80004baefa42dc000569b8547297fff423bb550200004531e02ac57fff5c5d65e8afffffec619e931ffff573e0f85b80002d92437339fffcd088198467fffc13d1a0a530000667f5aa6f7ffff7b8ad94d600010c1da27a43fffa975048e87fffa6b3f49b15ffff9c83284b5d80003d2b13d829fffc40311124a80027e6e15dc05fff7e38929b5e800028a2332113ffffe7799d74d7fff2a19c3ed5e00005a220d2088000136a40beb7fff8e045c56a4000000000000000002adc9b37bc800049577e9021fffd41f966a6c800114ff7a963e00067fba82cbeffff470db69ec800012a0d4e710fffee17435dbea00059088d79f9ffffcd08d8b0b1fffe96ee193d000013cd18736ae0005500c46e63fffdb4f9278efbffffad1d9b58a00007f369f5c3800009909258f7800001a5610edffffbf2f966a078001dcdee991ebfffeba3a8900680002d2655aa7a000aa02927d6e80001480d14c07ffebd6cb23766ffffed088691300002f32c33fb28000965505101dffffa2b680c767fffee29d6c8b7fffe187f9868d00021c684d26affffc7331435ee7ffd0a1cbc4eabfffe46643e7977ffe73b31ab2c5ffff5ae707aac8001920a39aa0c0009692e3b89180030962b1a197fffd16d9e49bb0002f16c3a7068000326981c4bb00003f7310d41e0003dc63253d97fffe86b7244040001ec300ea4080012ab79be6e2000abce4b6925800055467850c5ffff04e5f06dc000181e83254ca00139ef54ea7bffffa42417280600029a965fa590004d11f320e3600019c4902dba800002ee900a4ffffd73d8b93d1fffed8bf6944dbffffd8c7f1a88000196746671bbffeaad62f717300002c51644907ffff2004dd0030000d052db0d4e000088bc41dea0000574e21f1200008b50a497fd7fffaac54c8f2000016d9979bea80005b2fc09bc20003b2415dcce0000000000000000000000000000000053ad981980001688bab759000034a061ab3400003157a3d077ffeca927483c400000000000000000173c300164000ca7dc39c767ffeecccda2e100000d2846f5377fff76acae0ef1fffded106c6de00027052b2a0f60000430b4267e00004b9b9ae1ddfffe42cdf13a37fff6886851549ffffdea21f026fffed5a4439a8000034772c925a00006375622e5bffff7c8bc8af580001500e23ae7fffb0463e94467ffffffffffffffffeb9cb9b986ffffede89be3e5ffff007373d597fff6784235c45ffff90c4366f47fffd1b9e019b400002d738e862fffef67eaed64c000071906bda1fffec40042be0a00018624a2a2380038e15465ccdfffe91ddb78de0004ea046df75000037da3e1c720005765de3c530000000000000000000000000000000372bcd05b8ffff8db7beeae40000c0fc50b070001d79166dc4a000637af402deffffea6fb7ed5dffffc741a8831ffffdc76bc293c000000000000000000000000000000061bd38438ffffe0e440fdddfffe7fda6ee54800035a37d79d1fffee183800fa80010fc5b1eabdffffffffffffffffee196eea693fffc9eb556b49ffffc1d896c0b5ffffbc5a8729d7ffff30a40e681ffffe307cbe2a00009a845964d20006ff2bd2acc0000a5e7fc74adffff9442a90db000540a25f0dbc000270307aa0a000016db57e5f0000000000000000000000000000000000000000000000000000000,1069124115160368)

def group3 : List (Bundle aboveHundred) := [
  (⟨16, by decide +kernel⟩, [
  (37550,.square (sqDigit 0x8010020040080100200400801002004008010026fce5801002004008010020040080100200400801002844a0801002004008010020040080100200400801002844a05cc8f981b67606d9db73fb606d9db73fb6dcfee4c487)),
  (936,.square (sqDigit 0x801002004008010020040080100200400801001f539e8010020040080100200400801002004008010022bbc58010020040080100200400801002004008010022bbc58aadce304088c1022213e88c1022213e8884fa2e13ed)),
  (160,.square (sqDigit 0x8010020040080100200400801002004008010011f38980100200400801002004008010020040080100264b5f80100200400801002004008010020040080100264b5fa89051a13ed684fb5f6563684fb5f65637d958df24a7)),
  (110336713,.cut (fun u => fastBit 49 u) (fastBit 0xfffcfffcfffcd555)),
  (1049194,.cut (fun u => fastBit 57 u) (fastBit 0xfffcfffcfffd40fd))]),
  (⟨17, by decide +kernel⟩, [
  (316,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020044a801002003b680100200400801002004008010020040080100200400800e1e3cc008008fae1400a27109774715db449df38f800d225c400)),
  (16464,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004418010020046b8010020046b801002005188010020040080100200400801002004008831ae35d1847cc9192382648dfdbfba3648dfdbfba3704e8dd1c25)),
  (4,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004ae80100200422801002004228010020041080100200400801002004008010020040095d08a114106994ae95cada56f65eca3ea56f65eca3e95a8f91f324)),
  (1358378485,.cut (fun u => fastBit 15 u) (fastBit 0xffffeffffff70001))]),
  (⟨18, by decide +kernel⟩, [
  (132612,.square (sqDigit 0x80100200400801002004008010020040080100200400801002005c28010020045680100200456801002003fe80100200400801002004008010020040047cea9d5402800e9dd3c498b30020044e8b30020044e76eec9d9400)),
  (11748,.square (sqDigit 0x801002004008010020040080100200400801002004008010020039f801002003a1801002003a1801002005c28010020040080100200400801002004008c317e2fa3e800f39e7554865002004b1865002004b1558d3da7c00)),
  (90,.square (sqDigit 0x80100200400801002004008010020040080100200400801002003c980100200435801002004358010020052280100200400801002004008010020040086ef2de5ade8008f91f374b85002002a7b85002002a7919566acc00)),
  (308540,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200353801002004ad80100200400801002004008010020040080100200400801471724008011edc2c0076b1b51f375897709c9c8b8013918e400)),
  (163236,.square (sqDigit 0x8010020040080100200400801002004008010020031c801002003e68010020044280100200442801002003228010020040080100200400801002004007cd10a21322b8511a2349a88d0b21641888d0b2164189350620c32a)),
  (40762,.square (sqDigit 0x801002004008010020040080100200400801002005c280100200427801002003d1801002003d18010020040b80100200400801002004008010020040084ef45e8c0b95509e13c4184eeb9d727c84eeb9d727c8829f13e2ca)),
  (114,.square (sqDigit 0x8010020040080100200400801002004008010020023e8010020043580100200459801002004598010020043780100200400801002004008010020040086b1662cc378b6f79ef37b7bd0ae15b217bd0ae15b216f6c8590d63)),
  (2471885,.cut (fun u => fastBit 19 u) (fastBit 0xfffffffffff0f550)),
  (99499,.cut (fun u => fastBit 63 u) (fastBit 0xfffeeeeffff10117)),
  (1381964,.cut (fun u => fastBit 15 u) (fastBit 0xffffefeffff30103)),
  (728877449,.cut (fun u => fastBit 63 u) (fastBit 0xfffeeeeffff1111f)),
  (839529955,.cut (fun u => fastBit 19 u) (fastBit 0xfffffffffff07111)),
  (777743605,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff10001))]),
  (⟨19, by decide +kernel⟩, [
  (105716,.square (sqDigit 0x801002004008010020040080100200400801002004e78010020040080100200400801002004bc8010020053580100200400801002004008010020040096292524b6a47d5d6babc163d556aabcc718c39873646c2bb9773a8)),
  (57566,.square (sqDigit 0x801002004008010020040080100200400801002002c08010020040080100200400801002003f28010020039580100200400801002004008010020040080cde5bcae0b853a674c0f9b9232463dfa510d21a3fa8bd05e0bb53)),
  (11534,.square (sqDigit 0x801002004008010020040080100200400801002004e78010020040080100200400801002005c28010020036a8010020040080100200400801002004007ef05e0bae0a94e39c734b58ac218430b81ee19c344d644dadb5a99)),
  (8774,.square (sqDigit 0x801002004008010020040080100200400801002003f68010020040080100200400801002003f4801002004d080100200400801002004008010020040047d05e0bc559c6f69ed49d83d0da1b4ef818d19a33c364cea5d4c31)),
  (953881,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70001)),
  (728531,.cut (fun u => fastBit 55 u) (fastBit 0xfffeffeffff11f07)),
  (2619461,.cut (fun u => fastBit 19 u) (fastBit 0xfffefffffff07711)),
  (3500428,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70011))]),
  (⟨20, by decide +kernel⟩, [
  (116,.square (sqDigit 0x80100200400801002004008010020040080100200517801002004008010020040080100200400801002004de801002004008010020040080100200400976f01e044a47cf41e833c784fadf5b43784fadf5b43902ed1da415)),
  (426,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040098d70ae15426748f91f2be80100200400)),
  (4183630,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70011)),
  (2201697,.cut (fun u => fastBit 49 u) (fastBit 0xfffefffefff4ddd5))]),
  (⟨21, by decide +kernel⟩, [
  (124,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010011f4f28a2f526eb78ae2cea18be25e529a00400)),
  (50012,.square (sqDigit 0x80100200400801002004008010020040080100200369801002004008010020040080100200400801002003408010020040080100200400801002004008010027f49ab5e8f9b43956d0e55d6cab6d0e55d6cab75b2ae9c45d)),
  (146,.square (sqDigit 0x801002004008010020040080100200400801002003d980100200400801002004008010020040080100200314801002004008010020040080100200400801001b0cc097f4adbb57a6ed5e91f4be6ed5e91f4be47d2f920bfa)),
  (12,.square (sqDigit 0x8010020040080100200400801002004008010020029a801002004008010020040080100200400801002004408010020040080100200400801002004008010016525eb851ea4a45f92917e40c8292917e40c8290320a29bfd)),
  (723512,.cut (fun u => fastBit 49 u) (fastBit 0xfffefffefffdd555)),
  (473972,.cut (fun u => fastBit 49 u) (fastBit 0xfffefffefffcfdd5))]),
  (⟨22, by decide +kernel⟩, [
  (112,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400800bd190a3e97eee5f1ad3a5907623b40b8538286c00)),
  (44,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080151e87a3e62eee5f1c8a52507623c58b84e69c2c00)),
  (142,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020040080100200400801002005c28010020040080100200400801002004008010020023e80100200400801002004008010020040080100200400)),
  (4136,.square (sqDigit 0x801002004008010020040080100200400801002004a78010020040080100200400801002004008010020046380100200400801002004008010020040080100200463b84b716e36a5b8da9b54805b8da9b54806d520240425)),
  (1884,.square (sqDigit 0x8010020040080100200400801002004008010020052f801002004008010020040080100200400801002004a3801002004008010020040080100200400801002004a347ce7dcfbb873eee1dc39073eee1dc390770e41c83ee)),
  (262543,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffff7f00)),
  (466750,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0005))]),
  (⟨23, by decide +kernel⟩, [
  (13998,.square (sqDigit 0x80100200400801002004008010020031f801002005728010020040080100200400801002004048010020044a8010020040080100200400801002004048010020044a801002004009f71c23854d47cb416824967906a0d438)),
  (2647126308,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffffff071)),
  (10482,.cut (fun u => fastBit 7 u) (fastBit 0xffffffefffeff700)),
  (1789677,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffffff070))]),
  (⟨24, by decide +kernel⟩, [
  (435235433,.lower 202 (fun _ h => h)),
  (56966,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400800d3a003ad80100200400800eba004ff8010020040080100200400801001a73ad801001d74ff8010020040058ce9210cf958d085d24f987b322645c2)),
  (2262,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400800f8a004e580100200400800e66003c48010020040080100200400801001f14e5801001ccbc48010020040076d111fccc476cfe6224c447cdc1b83f5)),
  (166,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008008fa003fb80100200400800e8a002818010020040080100200400801002e14058010022f57f80100200400afb391ef3fd5070898e403800f5a15400)),
  (186,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080130600370801002004008014f60039980100200400801002004008010019fc9080100161c67801002004007877096435d87b4e11f4a380154957400)),
  (1611210630,.cut (fun u => fastBit 21 u) (fastBit 0xffffffffffccfd45)),
  (1295578860,.cut (fun u => fastBit 15 u) (fastBit 0xfffffbffffdff001))]),
  (⟨25, by decide +kernel⟩, [
  (1223792600,.lower 202 (fun _ h => h)),
  (396332,.square (sqDigit 0x801002004008010020044680100200446801002003af801002004008010026143280100261432801002e14f0801002004008010020036980100200369801002003bf8010020040088cda61938e88cda61938e75eefe782b9)),
  (77814,.square (sqDigit 0x801002004008010020033d8010020033d801002003608010020040080100235d4480100235d448010022045e80100200400801002003ac801002003ac801002004a48010020040067aeb2a25c267aeb2a25c26c12922f4f0)),
  (45442,.square (sqDigit 0x801002004008010020041880100200418801002002c0801002004008010014435d8010014435d8010023850d801002004008010020049a8010020049a801002005c280100200400831269aeca5831269aeca558170a86a76)),
  (258,.square (sqDigit 0x80100200400801002003f1801002003f18010020033880100200400801001d4c7e801001d4c7e80100128dc2801002004008010020042d8010020042d80100200395801002004007e30b63f2b17e30b63f2b1670e56e153d)),
  (196668,.square (sqDigit 0x801002004008010020026080100200260801002003d9801002004008010020023e8010020023e8010020028080100200400801002003f0801002003f0801002003df80100200400b41042e1400b41042e140084f086c0400)),
  (65520,.square (sqDigit 0x801002004008010020042180100200421801002005ad801002004008010020034f8010020034f80100200552801002004008010020041b8010020041b8010020023e801002004007bef9658c007bef9658c004a770957400)),
  (4176,.square (sqDigit 0x8010020040080100200348801002003488010020023e801002004008010020048380100200483801002004cb80100200400801002002ce801002002ce80100200245801002004009714c9bec009714c9bec00b856ed9ac00)),
  (42330,.square (sqDigit 0x80100200400801002005b78010020024980100200400801002004008010020032e801002004d280100200400801002004008010020023e801002005c2801002004008010020040049370a69400b6e8f99740080100200400)),
  (11902,.square (sqDigit 0x801002004008010020023e801002005c28010020040080100200400801001eec2a80100211bd68010020040080100200400801002005a68010020025a801002004008010020040047d69a15344b84969eb4bc80100200400)),
  (96,.square (sqDigit 0x801002004008010020030b801002004f580100200400801002004008010017faa280100280d5e8010020040080100200400801002002af801002005518010020040080100200400616abd5123e9eb546af5c280100200400)),
  (214,.square (sqDigit 0x80100200400801002005828010020027e801002004008010020040080100158b61801002a7c9f801002004008010020040080100200539801002002c78010020040080100200400b054e5b0a3e4fcb1e4fdc280100200400)),
  (302,.square (sqDigit 0x8010020040080100200424801002003dc8010020040080100200400801002e141c8010011f3e48010020040080100200400801002003f0801002004108010020040080100200400848fc20e2c47b9041f253c80100200400))]),
  (⟨26, by decide +kernel⟩, [
  (310182,.square (sqDigit 0x8010020040080100200400801002004b2801002004468010020040080100200400801002bdc1280100237c25801002004008010020023e8010020034c801002002a280100200400965119a62a2af71bec242782509613abd)),
  (161004,.square (sqDigit 0x801002004008010020040080100200415801002003b08010020040080100200400801001cb4c980100241389801002004008010020039f801002003fe801002004ac8010020040082aec1ff4ac72d20ae14d1992e2668cb2)),
  (192,.square (sqDigit 0x8010020040080100200400801002004fb8010020049880100200400801002004008010018623e80100209c2980100200400801002004b2801002002fd8010020047d801002004009f72617ec7d61904e26d5447d0a6aa2c5)),
  (204,.square (sqDigit 0x8010020040080100200400801002004dc80100200584801002004008010020040080100155d0280100292d0f801002004008010020028a8010020023e80100200473801002004009b96111f47355749591a6ba0543d35d3a)),
  (290194,.square (sqDigit 0x8010020040080100200400801002003aa801002004e38010020040080100200400801002e14718010021bc85801002004008010020040080100200488801002003aa801002004008acc75bc45647cf260039471edee36400)),
  (165048,.square (sqDigit 0x80100200400801002004008010020057a8010020040a8010020040080100200400801001c5dc2801001bfce680100200400801002004008010020047e801002004868010020040050cfd9c137a8eb206003e847cc6a0c400)),
  (56120,.square (sqDigit 0x801002004008010020040080100200572801002005c28010020040080100200400801001fc33b8010026aa77801002004008010020040080100200560801002004ba8010020040051c8f950346810cae0054c98b6255a400)),
  (72,.square (sqDigit 0x8010020040080100200400801002003e98010020023e801002004008010020040080100269429801002ccc5b8010020040080100200400801002004768010020053b8010020040082f709c52c565c99e004d07aee9598400)),
  (493077234,.cut (fun u => fastBit 39 u) (fastBit 0xffefffccfffff701)),
  (7369600,.cut (fun u => fastBit 53 u) (fastBit 0xffeeffccffeefd4d))]),
  (⟨27, by decide +kernel⟩, [
  (656,.square (sqDigit 0x8010020040080100200400801002004008010020031f801002004008010020030a801002004008010020038080100200400801002004008010020030a8010020038080100200400ac31ae35b4fac31ae35b4fb853566abce)),
  (318,.square (sqDigit 0x8010020040080100200400801002004008010020036d80100200400801002003c8801002004008010020042c8010020040080100200400801002003c88010020042c80100200400822e31c6490822e31c649058f70ae14f0)),
  (5273246,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffeff701))]),
  (⟨28, by decide +kernel⟩, [
  (161352,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008013820042580133e0033180170a003bb80100200400801002004008010015938f801001c7b398010020040099f70998bbba15201e7355901371aabf6)),
  (26972,.square (sqDigit 0x801002004008010020040080100200400801002004008010020040080116a0050880106e004558012e2003f08010020040080100200400801001f9c6080100230407801002004008372e22abf067c8f93c3c647cde5e32ee)),
  (302,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008009be00429801002002db8012ee0037a801002004008010020040080100242540801002a048a801002004008012ed6db7a88ee9ed337074e8f9b848a)),
  (530,.square (sqDigit 0x8010020040080100200400801002004008010020040080100200400801002004008008fa00271800dba002c280100200400801002004008010020030e8010027940080100200400b8524ac7d3e800efe0030d88300279c00)),
  (1210024,.cut (fun u => fastBit 21 u) (fastBit 0xffffffefffccfd4d)),
  (2053370,.cut (fun u => fastBit 25 u) (fastBit 0xfffffeffffdcf0fd)),
  (2716655873,.cut (fun u => fastBit 47 u) (fastBit 0xfffffaabffdff105)),
  (5773000,.cut (fun u => fastBit 47 u) (fastBit 0xfffffaabffdff117))])]
def value3 : ℤ × ℕ := (-0x497d3a462bfff42e889b7817fffba39575a2c00023d90b094e80001434fbc3b4000050d3ef0ed00003bc89de34800003eda27a2a7fff7a5a117b63fff7fdfc935c6fffce74d1c6abdfffaec02681da7fff314122340600081f5b6f7117fff09e4b11f6e0001fdba1b641fffffae37e84d00000c2775c57d8002295b38fefffffffaeeba7e6fffff81996293dffffe1a0f07b37ffff22a8547c7ffffc8a79ae087ffff85618630bffffdfa4a5cea0000013d56b237ffffd4ab3f747fffffe4c87ebd200000034376967fff741e025ebc00000096360440000001378760dffffffffffffffffffffffffffffffffffffffffffff59cc14e53200001f699e0f700003563d6c7d400051ddb11623000027daa21be80002936085c86000002354405cc000322ee4bd3b0000e88c7a1e360005c298860460000a80fda87a200024da1998e380012bec132a6ffffd01b171a8600007e8ad62b380002ce1d0090000001568c8848bfff90dd2ba91400006801d14703fff6d67306bfa7ffffffffffffffffed28781ba58000000000000000000000000000000000000000000036c914c9348003ffe1f2e9b7fff7a83c8af7d7ffffffffffffffff84e86a440b0000639e62336800035b81d0ec980000963966859fffef8fdfb29500001f97146db400051ecd8d4007ffd9e9a5bcd3dfffef57df462dfffd21cde78070000022a6f27727fffd0eef0fe93ffffcf05f78c2ffffae8a6a5abfffffef93947737fffffffffffffffff36c25c9d2000005ca512609ffffb8b809ba0800000000000000000391e9a2317fffddf4b381e800000145eccc87ffffff91d5a1c00006bc083ae80000000000000000000000000000000215720dee200021990cc90780000dbbb161a1fffd8bafaa9f47ffe3af581b8a3fff8b1aabbc347fffadafd10085fffa26088a2c9ffffce949eba25fffffffffffffffff97114df1c3fffef6dbe4acf7fffa257a27b47ffff921ffde6afffec15ab8315dfffcf43b5cafe7fffccf269f95fffffd3da6b2e80000cc0fc50759ffff56658db14ffffe8a1f1809600048ba7b9043ffffef674f1c37fffd9a6cdeb1dfffe1f2acda1e5fffd7fb63dd408000da5048f53600023f1be34938001cd20f29f57fffea593ed7c20000fb82c257180007ee3fd3066fffdb68afe1d48000d5fac97a39ffffffcd80272600007c60c177c0000080b8cbbe0000008aa1f573ffff6c62f6e3abfffd229b4645f8000a866d66c3a0001cea7ecb03000009c5b9b427fffecdd5bcf267fffb075f766cbffffef1cb0be90001376553b635fffb6aee75378fff6da9ac1017800000000000000000a988b172a000040005c43440000a391e46217fffa84f821c6b0000c733a63261fffe724a30b857fff483c3d5857fff86958eb4bc7fffffffffffffffffffffffffffffffffffffffffffffcd8dfe1880000f891a3607fffffdaf2ef4100004c152f97300001f7fb865ba00002527423932000044f3376418000bf3c52a95e00022d38cf2ba000013d87e00660001202bcd6bf000069c6ce9988000515af40720000183f4765f4c0004f6db60aba000186d96f44220000ebd4b34d28000caa8df5472000321b0cfef8000020a11b372c0000ee7d83980000090753fcf01ffef8d4fc898f00004966e15ef6000074c0394d58003ed4f8e6697ffffcb391f0f300003f41eb5d03fff369a5a2e8e00006fa58dea79fff45bef37a09fffce6f8eaf9f1ffffa43940e87000017fad9d666000943f460725fffdf7ace53e43ffee99cf08850ffff120905dc35ffea7a701e8130000529d4651e2000794109963dffffd6dd9ae1960001421d2f7a6000000000000000000e2a003a38fffdf09e1164ddfff17a535e78a7ffc86b2fc3f3000059e5abbc41fffd643fdfce5bffffc8baf71d5000031154c8e46000021d64ecc87ffed04ec851d9fffd9dc9fafd600008b61dc5d78000078c816dbc7fffc3c3ab5d3bfffed747a262200009f49f1301dfff3a031a8a0100003157e22b0e00000000000000001672c2e487c0001422f1521400006cd7277841fffc3588756bd80012107bc5287ffe73e3837d7300001ea9e9850dffff928efb5190000587d60990e000301fa3f432ffff572280f7440000f29989cc100001bea0379f7ffff4bd9d5e9800002481aa923dfff7bb951bfd90001c14a391690000138670257a00001a7da5688c00039a4eeeedc800026a8aa2adc000223f9e5902000240bc20bea0000000000000000011f7c219bc4000000000000000007bd840184200040cf38a0388004363ab1a0d800039e2397fa680008a023f46460006ce9085ef18003c00ab1ebabffef555307fde000000fd1fa1f20002238645aabfffebd944d3d1800000000000000000dd550d7e2ffffe641c80f068000857b3eb83dfffff56419bfe7ffe5492d0799bfffd9123ed39b7ffe46ca8af801fff80bd4284fb00009e04b4fd1e00008481a4cc1ffffedf260822600007b2fc48af0000b9637e822200007cbc82f880000b287a0b6620002b8c3fcc6a80000dda45e4ba0001f54137edfffff2f47dbe729fffebe2b66eef8000aac49b7ad1fffe33ae0320b0000e8991bc11c0002c9e16547cfffedcc55d4c4e0004a1e60ce05fffff4036b955c000551621c859000022a0debb5bfffe271e3319bffff60bb1e925400003202e61f3000043ab351c91fffcc8ea08fae7ffdb3a151fc50000750f1a9dd20000e3a52d859bfffe395de7bcf7ff905d98bb25400009f436d5e77fff00af99062bfff3f208ebca600024841ba829c00006ab6a3d020004f05ad5ae74000b1f4adcc080000328c15f43400224bd375e938000ca58f6905600006981d4c41fffbedc3d2dbf3ffff275bbeab1ffff1da2130b83fff98638ad015fffeb20be8b177fff74cd40c194fffa18c72d60e800195ec97131b0001dd82be0a4e00022b210a64100013046b512fdfffd15740344180007f80b91d1400044ede434c3fffe33819f4f600005ec44d3e04fffe392b1a3e6bfff83ea5e3464ffff37203c7b5bffffdd2fd93f2fffff1553cb021fffec24092ec8fffffffffffffffffd9e5f3620500006848dcde7ffff9b2439345e7fff8b18b6fcf3fffe117d8f9440000f6984236e3fffcbc915caccffff807fe7ca75fff7209007aea80012831f54c70000014cf2793a00017d34c0f735fffc596900d910001b9c47c441ffffec8c62c1de7fffc7d13dea67fffdf1027ad6180023986590487fffdc04ccdda50000809bd7102bfffc5c98703e40002cce090861000000000000000001b33f24c04ffffcb5fe4094a00000000000000000000000000000008c2599b6a3fffb905008aba7ffffa9d0b18fdfffef3d2e3fa5800037b43952d5ffff0f75721dd7fffa1592b5af7fffe2cef5bb8bffffe16410d7f00002a4b42d5b000043a7cef9410000186ffe53f90000df7fb50be5fff5cdf00a301ffff66c7f07753fffe26b2104a40002cce955a5abfff4f69aaf3f500020ab860f335fffffffffffffffffe4e3ce678e000164c29664bffffb27f1f4793fffffcf60f5d67ffe833e90ef97fffa047d489a17fff39467fee900000000000000000008658c441600022248af6f0ffffe40dc7b3260005b5d51e83cffffb8ec21624a0002bafae5fa9000129b3f087820001a70692e21800912d9175304000058ead173780031b7a336517ffffd9abfcb5900045c1433d64c0000c169ba6f9800008f6203b3000005ac46266affffb38fbde6260003a4b483f96ffffca93019ad4000000000000000010ca21f2479fffb9cd042dbb80000000000000000000000000000000000000000000000000000000000000000000,1177174522432014)

def group4 : List (Bundle aboveHundred) := [
  (⟨29, by decide +kernel⟩, [
  (90370,.square (sqDigit 0x8010020040080100200340801002003408010020037b801002004008010020043f8010020043f801002004b7801002004008010020043f8010020043f801002004b7801002004006810fe1fc3d6810fe1fc3d6f72de5bdc2)),
  (170,.square (sqDigit 0x80100200400801002004008010020040080100200400801002004008010020036b801002004958010020040080100200400801002004958010020036b80100200400801002004008017091f4008008fae140080100200400)),
  (37368,.square (sqDigit 0x80100200400801002005c28010020023e801002004008010020040080100200508801002002f8801002004008010020040080100200508801002002f8801002004008010020040047cbe17c400b854228440080100200400)),
  (35592,.square (sqDigit 0x801002004008010020023e801002005c28010020040080100200400801002003fb801002004058010020040080100200400801002003fb80100200405801002004008010020040047cfedfdb5fb8501602ca180100200400)),
  (118,.square (sqDigit 0x80100200400801002003a7801002004598010020040080100200400801002005868010020027a8010020040080100200400801002005868010020027a801002004008010020040074f61ac35c28b29e93d23e80100200400)),
  (414,.square (sqDigit 0x80100200400801002003b38010020044d8010020040080100200400801002003758010020048b8010020040080100200400801002003758010020048b8010020040080100200400766dd5badc289b22e45a3e80100200400)),
  (7292,.square (sqDigit 0x801002004008010020042a8010020042a801002005c2801002004008010020040b8010020040b801002004ab801002004008010020040b8010020040b801002004ab801002004007acfd5fac007acfd5fac0047cd55aac00)),
  (624573,.cut (fun u => fastBit 1 u) (fastBit 0xfffffffefffefcc4))]),
  (⟨30, by decide +kernel⟩, [
  (63772,.square (sqDigit 0x80100200400801002004008010020047f8010020050780100200400801002004008010020050a801002004d480100200400801002003e98010020038e801002002cb80100200400565582b044d8e28f91f2f674cd05a0b6b)),
  (105196,.square (sqDigit 0x8010020040080100200400801002005c2801002004498010020040080100200400801002004948010020040c8010020040080100200468801002004328010020042b80100200400862ce19c3346e3102203b970cca995300)),
  (1058,.square (sqDigit 0x80100200400801002004008010020041f8010020045d80100200400801002004008010020048d8010020039b80100200400801002003d6801002004ce801002004508010020040083b1d23a40e68104608c43b84f05e0bfa)),
  (806236,.cut (fun u => fastBit 7 u) (fastBit 0xffffffefffeff700)),
  (3064226,.cut (fun u => fastBit 39 u) (fastBit 0xffefffeefffff701)),
  (2204870,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffefff071)),
  (123891,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffefff033))]),
  (⟨31, by decide +kernel⟩, [
  (69220,.square (sqDigit 0x8010020040080100200400801002004008010020047980100200400801002004798010020040080100200504801002004008010020040080100144bf2801001ddd1980100200400512fc9ddd19592e6998cf96633e6905c2)),
  (102,.square (sqDigit 0x8010020040080100200400801002004008010020058c8010020040080100200274801002004008010020040080100200400801002004008010022641d801002415c080100200400768f8dbf2408010011f354b852b200400)),
  (766506,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffdff001)),
  (4211756,.cut (fun u => fastBit 57 u) (fastBit 0xfffefeffffdcf4fd))]),
  (⟨32, by decide +kernel⟩, [
  (116,.square (sqDigit 0x801002004008010020040080100200400801001acdc080100200400801002332ee801002004008010027447d80100200400801002004008010025423e801001febfe80100200400802ff14633872f4618eb86ae531e00400)),
  (41688,.square (sqDigit 0x8010020040080100200400801002004008010019830f80100200400801001bf3698010020040080100281a3e8010020040080100200400801002014028010024f2ee801002004008ff252013fc9a33c9afd185fd70200400)),
  (36,.square (sqDigit 0x80100200400801002004008010020040080100294513801002004008010025ccad80100200400801002e13e48010020040080100200400801001febfe801002893ef80100200400696d5e024005aebad7441148107200400)),
  (10344,.square (sqDigit 0x8010020040080100200400801002004008010019f43d801002004008010019f43d8010020040080100221c6980100200400801002004008010019f43d80100221c698010020040067d0f621c6967d0f621c698871a591dc2)),
  (1331705,.cut (fun u => fastBit 57 u) (fastBit 0xfffcfcfcffdcf4fd))]),
  (⟨33, by decide +kernel⟩, [
  (1632,.square (sqDigit 0x801002004008010020023e801002004008010020047a801002004008010020047a80100200400801002002a2801002004008010020047a80100200400801002002a280100200400801002002a2b84e19c355e70d57aaf400)),
  (192194072,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffffff00)),
  (386724,.cut (fun u => fastBit 7 u) (fastBit 0xfffffefffefffe03))]),
  (⟨34, by decide +kernel⟩, [
  (23892,.square (sqDigit 0x80100200400801002002e180100200400801002005c2801002004008010020053080100200400800b820035180100200400801002005c280100200400801002003d380100200400801001703515c370ae13d3a60d45a8c7c)),
  (168,.square (sqDigit 0x801002004008010020039f801002004008010020041a80100200400801002002fc80100200400800bf600486801002004008010020041a80100200400801002005c2801002004008010017ec8673f06a0d5c25f921a43550)),
  (22628,.square (sqDigit 0x801002004008010020023e801002004008010020044080100200400801002002b480100200400801002002c78010020040080100200440801002004008010020044880100200400801002002c7b84f01e03b8a994e69cc00)),
  (5288,.square (sqDigit 0x8010020040080100200276801002004008010020023e80100200400801002004158010020040080100200480801002004008010020023e801002004008010020023e8010020040080100200480b1570ae15c27d6e01c0400)),
  (174,.square (sqDigit 0x80100200400801002002f5801002004008010020050680100200400801002005c280100200400801002003e6801002004008010020050680100200400801002002e480100200400801002003e6a16be97d51c47d06a0d400)),
  (106,.square (sqDigit 0x801002004008010020040080100200400801002002928010020040080100200400801002004008010020023e801002004008010020056e801002004008010020040080100200400801002005c28015b9494008017091f400)),
  (5910508,.cut (fun u => fastBit 7 u) (fastBit 0xfffffffffffffd01)),
  (588622168,.cut (fun u => fastBit 43 u) (fastBit 0xfefffefafffffc71))]),
  (⟨35, by decide +kernel⟩, [
  (38,.square (sqDigit 0x8010020040080100200512801002004008010020023e801002004008010020023e80100200400801001fec9b801002004008010020033c801002004008010020053b801002004008010020053ba24cf11f53b47d4ee4dc2e)),
  (354,.square (sqDigit 0x80100200400801002004bf80100200400801002004038010020040080100200403801002004008010020b3d8801002004008010020040080100200400801002003cc80100200400801002003cc97f00201bcc806f31ec23e)),
  (1228035,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffffff00)),
  (836471,.cut (fun u => fastBit 37 u) (fastBit 0xfffefefcffffff4c))]),
  (⟨36, by decide +kernel⟩, [
  (7130,.square (sqDigit 0x801002004008010020059680100200400801002002de80100200400801002002de80100200400801002005c280100200400801002002de80100200400801002005c280100200400801002005c24d548a9123ea448f91f400)),
  (44,.square (sqDigit 0x80100200400801002005c2801002004008010020057e801002004008010020057e801002004008010020046f801002004008010020057e801002004008010020046f801002004008010020046f47ca0941391504e45c8c00)),
  (2654233,.cut (fun u => fastBit 7 u) (fastBit 0xfffffffffffbfd01))]),
  (⟨37, by decide +kernel⟩, [
  (223285977,.lower 202 (fun _ h => h)),
  (32508,.square (sqDigit 0x80100200400801002005c28010020053580100200571801002004008012560052380101e0049a801132005a480100200400801001fccd7801001b5c4e801001da51580100200400596ec9b348247cca56eb7e51ebad2e400)),
  (6310,.square (sqDigit 0x80100200400801002005148010020045b8010020023e80100200400800b9a00408800eae003f880170a0040080100200400801001d5b16801001734ea801002e1400801002004008b73a9fc400a28c5a0440047d00200400)),
  (88,.square (sqDigit 0x8010020040080100200400801002004008010020054980100200400801002002dc801002002dc8015260043280100200400801002003db801002003db801002a4d9080100200400800f6d6e23e800f6d6e23ea9364219400)),
  (82,.square (sqDigit 0x801002004008010020040080100200400801002002cc801002004008010020051280100200512800b3200432801002004008010020042280100200422801001665908010020040080108a8923e80108a8923e59964219400)),
  (16442,.square (sqDigit 0x80100200400801002004ef801002004ef8010020031a801002004008013be0031a8013be0031a800c6a004e48010020040080100277b1a80100277b1a8010018d4e4801002004009dec698d4e49dec698d4e46353927223e))])]
def value4 : ℤ × ℕ := (-0x1b620c922bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcb401de25200029d61be17c7fff9bad9662280000aaf49d1c5ffffffffffffffffff90c9f45f5fffe487e5be0c6000024cfabd347ffffffffffffffffec340a4c7cfffffeb0fdd358000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ff9212000000000000000000000000000000000000000000000000000000000000000000000000747d630c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000239b85977d00000000000000000000000000000000000000000000054f7491d880007a55422841fffe120b39fac000000000000000004913b38b687ffffffffffffffffff1d38608f7ffffb25921d700000009386b237ffff743e842140000520839ed47fffba93d676600000ba7726aa3ffffecfc4cee77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1206c9575fffbf342f1aeefffff02a5152effffd3aaff84f47fffa5bdd408bfffffdaff29ef07fffea3c20739bffffac206beb7fffff6ff435f13ffff55b38b208ffff7635e73f07fffc62bbdb1ceffffd8fa7b5c7bfffffffffffffffffeb5192ff2c000000000000000000f2bbdc5b40000000000000000000000000000000000000000000000031fafd1ffff53fb87ebcfffffffffffffffffffffffffffffff82f3bb9ff40000000000000000000000000000002b0f502885ffffea02c41111ffffffffffffffffffffffffffffffffffffffffffffced45508fa000107d862ce47fffddba556daffffdea1a7cd7c0000034ff1c4bbfffe2bd816c020000227ea40870000062ded3362ffffdfca849387ffffffffffffffffff3471b74d6000000000000000000000000000000000000000000001203b6ad7bffff54bf3a687fffff7ceeab8320000000000000000038546d95880002aa70fd2777fffcc25f4a88dfffcc9254e65dfffffffffffffffffffffffffffffffa1cf4b57820000f78fac4b9800076d8cd0927ffff5ae2e3414ffffde04409579ffff2966c9da0000028441c8543fff97599a4a3600000000000000000000000000000000000000000000006f5068d800000e4dfd4390000024b0b397000000d6e3835860000f9cd1eb6a00001c79381bf0000022b4a745c0000115a53a2e000006ec5dd62400000254e496300000001bfe4848000000f3ecace000000feadf1100000002fb6c700000000bedb1bffffffffffffffffffffffffffffffffffffffffffffac995b0cdaffff9b3445efeffffd1be560b7cffff9035dba913ffff5f677262e7fff0c2baf23a000037394f6d03ffffbd7e9210fa00004aa5366c00000383129805000000017db638000048c92855f000008ccd053090000b6c80e7836000000feadf110000158a07418800003fddc958f7fff1141b8547200001074d3c7bffffc545e3a9ce000113f520437fffefd23651a01fffc2235bed97800022739fe0ce0000447e86fb47fffdb4f7309a00000000000000000032d4016d820001813e4b3cc0000bdc7e26f4c0000bf96b31d2800174a551489c00059fa4d5e66ffffd153224582000077f80053b8000261925840a0000828dbe34f7fffedd82b999bfffffffffffffffffffffffffffffff90fad184500000000000000000000000000000000000000000000000000000000001affd225d7ffff1750b38b57ffffb2fe41e0e00001625371a08001351c7bae57fffba991819da80001fde8e7d6bffff6fb498d8f7ffffeaf941b81ffffe170dea17800010e7b018e0000067cde7ce57fffea3ee2a38600004f83a29fe800002b127e3f5ffff1f85f12337fffffd2bc3957ffffb37a90c937fffffb4d3811dfffd938b2f011ffffffc94e64edfffddb0e3f8980000156bff5ea0000012aaca37fffffb097dd7e7a00001f5830d57ffff7dfa8da94fffff9eab5e43b00003759a61bea00006a2323db600000162ed5d87ffff0397c305c7fff7a0bc8137a000095c9ac2f47ffffb670c028dffff676bf2be3fffffe5e2c7a7800000020e8144ffffe2e4ff0e12000136caa3df77fff6767cc3e200000a24bdfc4b0001836b98e39c000340988ed8880008f1b08adddfffde38a33a070000541f5ac451fffe9efb0e2d4000065a6a911f20002fb954fef3ffffb02333341dffff94ca1dba280003335d53dd9fffc11bc0e6347fffffaaa95f97ffffcfa552c8500004cc9067c90000051dc4f412ffffde49c92a03ffff2b997ed08ffffb3d0cf4cb7ffff35171280dfffffffffffffffffffffffffffffffb47e026521fffeced7e57c7ffffb662f434c0000788a787867ffffc8c84fdffdffffa47b11cfaffffe8432dea120000bef498d74ffffbaef8113b400008a3c7b84800009f918f19f8000000000000000002b50a5916e00024543ee86a7fff7c732f10dc000443150d2d3ffff8259b8c3d3fffd73ceac4a2ffffdd54b9408a0002f47e4e489ffff338fecbe5400000000000000000000000000000006735178887fff6cbaf79045fffedf7c86b2e000005d42b8565fffacc90d89cb00007f26797d63fffeae66828f07ffffffffffffffff492514265d80030841d92233fffa43fc4b08b7fffaaf0cba1ffffffdc699718100001729f7b3a600021da5a892c8000aae1811974000387beffa510000b13151cecc00006ec4141b6ffffcb46e13573ffff9333279b4800050bcb52515fffbc9e204baeffffaf0d432d5dffffffffffffffffffffffffffffffe07741d7f17fffde10421ef9ffff77ffdac3effff33b245bbd3fffe59eb65e84800008e89e64f20007827b41f1c0000333ca49a1dfffd1cbd7c8f8ffffbf7480d7d40005f1cad936effff2154f98ac400004a2f02c757fffce5cec59d600012e5004f3d7fffeebd1c7ec80000c453c1435ffff6f0d3541dc0002a927bf3780000081db57667ffff3189405caffffc6b0aa695400016bdcb8fbc0000b94ca43b83ffffedd7a96baffff7594b161e1ffff01ac2b56c0000074785cf600000aeacafe9dffffe916b4825e0002c5ca1b3de00000987ca23a20000955fd1b1f7fffcd3db08873fffdcd19fc3d200003b1081f8ce00004582d1cbb0001189e22d9f60003baee500347fff3e27849d81ffff4907226450001003deb92000000000000000000019e78d51e0000000000000000001e037fe86bfffaa7a6f5f52ffffb1102f03c8000203ac32408ffff4df9ec94220005948b094f7ffff5ea2657695fffee36acdf3e00006c3615bc800000fbdca4f387fff1f7f17f789fffcfe4f4b510ffffb4640a69adffff0facdc5657ffeb444e5b049fffe4482fa540ffff1d59cd5819ffffff7a5654a7ffee7e564b1f3fffd4ee3054a600000000000000000069fb663ea000005157aa5d7ffffc233e29568000538156f757fffba2f13ed6e00004d1c256ad5fffe8f72323020001c9b05bcbc000010deb57751ffffe9ae472d06000000000000000000000000000000000000000000000000000000,209170297756614)

def pc48 : ℕ := 0xb4027006800e000000000000005e015253e6000d000000000000000000000000000b00000000000000000000000000090000000000000000000000054000000000000000000000000384c0060000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b262b95a8406c00f00000000000000600002600640000000000000000000b14a43c5c80c000000000000000000023005800a0000000000000000000223a0000800000000000000000002100500070000000000000000000000048005000000000000000000000004400400000000000000000000000000020000000000000000000000000001
def pz48 : ScaleData := [(3254,0x79889787f70688297466e72c92a8897cd8dc7f58437927e484d63e7767858c47bc7627ef8ab7948847ec6c56bd7af7329148308397f779a7c17568418fe84582f8837c395172f88b7198607f6800), (1702,0x8d87bf72876d8ad77170a7cc94d7fe7cd6d974c9447d263e88065075183064584599197a77b7756bb6d99a78eb8df8fa8cb70b9337c477693a83d84f7eb8cf7ce6d47f796680f7a07fb8227c2800), (2132,0x8047f58208368487f98da74f7c27659c28dd68c81b8c67bd8127687978b777371b78580a8a976a8956bd7838598df8d976790d7137f378078e7728287ce82289e79b8968228b582676380e86d800), (738,0x7707f37f671688a88d82689a9c27c48aa9528278907158448328447f881280a8667a37486668397df7be8bd8507fd7c56a89097546928f469e8328af7d689667c6c891785c6686d39648ef810800), (672,0x8157da7b863e85b71785f77f8ae7698e58758557788ec7af7de8647e48ae7698e580085e8758557788ec7af7de85e6848228647e482080185184e7a28707818b285067c83585067c83587d8ba800), (186,0x8839387bd87291889c7e086076b7a07097ee8e37da78b8d97c37d76ad76b7a07098a58be7ee8e37da78b8d97c38be7a48a27d76ad63e7f679d6838a469c7677cd92a7567b592a7567b5949936800), (130,0x9c27cc76a8a37558b76f87ee7a47c08a67a27ff7e88607f089d8987d67a47c08a67a687e7a27ff7e88607f089d87e6e87e28987d670973f7c88247789618b87897dc8656d97dc8656d98ea775800)]
def pg48 : Array ℕ := makeGram 52 pz48
def pp48 : Array ℕ := #[
  0x0,
  0x2215430,
  0x6405213,
  0xd425130,
  0x9315240,
  0xd504231,
  0xd425310,
  0x9315420,
  0xd504321,
  0xe514320,
  0xc514320,
  0x14514320,
  0xe504321,
  0xa435210,
  0x11514320,
  0xa405213,
  0x1e524103,
  0xa214350,
  0x1c513240,
  0x20345210,
  0xd123540,
  0x1f524130,
  0xe312450,
  0x18513240,
  0xe345120,
  0xa235140,
  0x18524130,
  0x1c524130,
  0x1f254310,
  0x24453210,
  0x22453120,
  0xf354120,
  0x1f245013,
  0xa214530,
  0x1c513420,
  0xe312540,
  0x18513420,
  0xe345210,
  0xa235410,
  0x18524310,
  0x1c524310,
  0x22453210,
  0xf354210,
  0x1f245103,
  0x17310542,
  0x17354102,
  0x1e345102,
  0x15354210,
  0xf154320,
  0x1b354102,
  0x7425103,
  0x14325104]
def pd48 : List RootAct := []
def pool48_0 : List Key := [(0,0,false), (0,1,false), (0,2,true), (0,2,false), (0,3,false), (0,4,true), (0,4,false)]
def amount48_0 : ℤ × ℕ := (-0x267be16b4000360f357e500000390262bcf800019b218a7b00000088d2b601ffffffb285f65e000014ede0511ffffef9c53c025fffffda7ae068fffffff1f5567800002a25d7115fffff89fd9d47000000a9337594000001e062288c0000afb9056eb0000000000000000001367253b500000c0da79f19ffffd496286137ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff10b6ed25fffff6de385aa7fffff3e65a06e000001654a0f2c0000105403803ffffffffffffffffffebfb2fc4c00001c4443300bffff6a0244ad600000617e226c00000000000000000000000000000000000000000000000000000000000f2cb82233fffffd14090ef80002f49643d5fffffabddf6c4b000000000000000000039d89ec4ffffe00ad23b37fffeeca372526fffff90a01d8820000343925f177fffea884e67b80000309d7de550000052b2c17cfffffa90ca725cfffffcc7ba3f2ffffff4a2aeb30bffffae6080a4dfffffffffffffffffffffffffffffffecd9680cf7fffd6875f94ee00000c5affba2000008ad0bb019fffee60386adaffffe27c2ef031fffffffffffffffffd8e0a1c405fffffef48a679000000203b7943ffffff154a4020000003b42aff20000015ee168a00000322e878dffffff6bbb1c5100002371dda85a000031c8f7937000000000000000000000000000000000c73c4176000010185b87f8000026418e865ffffd67ec70b07fffff4abfe24fffffc0f3400867fffe9cd3551f5fffff3ebf453800000000000000000000000000000000bfe82e6f200001a1bbbc77ffffdbfb769f73ffff7028878a37ffffb5036b305fffffc2e91461000001bdf30ff6000000000000000000000000000000015f954a25ffffc053c2af1a00001560d5c21fffffc7e711f1dfffff64dbd29a0000000000000000006765eac717fffffffffffffffffffc99ff717ffffb474ef69c0000000000000000007668f309bfffffe957fc49fffffffb77ff41ffffdd957a39a7ffffa7cbb2875ffff9c41c2441bfffee34580477ffffffffffffffffffc6ccb34c3fffef3561d5eefffffc9696c4de000007e4abb33ffffd8e887e44fffffab5e894fdffffd3974aafbc0000c4cba7cd78000127376f42400003ac59cf3d8000034caa55cfffffe2323e1b37ffffe1ba08931fffffdd08de9c7fffffffffffffffff85cc87a7100000b406011a600000d7a5f99cffffeeb39f595000001d23c43158000001e82907400006552aa6f17fffd54031d5d1fffffffffffffffffecb148de39ffff3d44aab177ffffff94ebbb400009f7057f797fff9bf00ade5a000000000000000001bf4c25520000000000000000000068d3d7c3ffff9582416210000145575a0bbfffffb31bc4b3fffff50cc2c8e1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020ec06b6ffffff68f128ac00001b813593800000b23b88e500000b4bfe9efdffffefeaa1a0efffffe076e0f4200002bb6525ec800000000000000000241b5a85a7fffffffffffffffffffeddffd0800018ae5d563800006924bd6de7fffa44ee43771ffffb79da76cf800000000000000000000000000000016a23543c8000000000000000001f59d6b52200001ea69392000000509f37848000040d6c3d1f8000231a4481480000c54cf503affffff6962904200001746d6e7180001a0d9fd7be00002ad5b1f2c800000a45756b3ffffee53cad277fffe2c88b39c400000b5938a620000002550d50bfffffffffffffffffffffffffffffff47dde6247000002df44aaae0000000000000000069aabc9f43ffffaa55c13b6000002b91b3cf00000000000000000011ab0182500001792541bba7fffd140db06f7fffef1637a9327ffff90e6361e7ffffacd05ff4afffff466bbbb98000071af395f6000000000000000000000000000000000000000000000000000000000000000000000000c77758ecb00005e700c7746000000000000000000000000000000000000000000000000000000000000000000000000593cd04a5fffffffffffffffffffffffffffffffe210b21c7800002a4c674ea00004653303f700000dbadd5a260000014c8aeaf3ffffd15002e6fffffe55903566ffffd5eebe6623ffff0e21bf0d400000668d2d3f0000000000000000001952e7ae2c000077381dc9efffffb2435e533ffffc1faadba900001aaea089120000444ff687f7fffe9facca8f7fffd4d74bc4a78000044f8682b8000008cd5f05c800002c6e75e920000dbb8555497ffff3c46492ea000000000000000001a453f95ac00000000000000000000000000000000000000000000008c358cbbffffff1a36e82ffffffffffffffffffd2c9b1233ffffffffffffffffffca060120dffffb80ab47ea400000360bb286800001467dd091ffff5add906bbffffe2c147ed3800012f3fcfbff0000002b8741b5ffffffdbbffa0fffffffdbbffa0ffffef7d04d977ffff53f97dd6fffffe208436f47ffffadceae14c000098084889c80003d6dc72299fffffffe7b5798000225793fd87ffff409dcbbedffffd70ef9941400000331acddb80000000000000000000000000000000e73ba976bffffd5bbe2b590000004ce5980dffffe85dafcfb8000000000000000016ede9c30a7fffd017d710ebffffc7c9f4562000011098980a9fffdf439a84777fffffffffffffffff5c0c1b41500004421db959c00002d7c833127ffffa89e4efd000007f71fd3387fffffc68dba0bffffcd87e30de0000311ee7202bffffdae5fc17780000000000000000062736c765fffffc848868a800006c6c55e737fffc47d1c6c57ffff614e339ab7fffd9bb931f8dfffffffffffffffffffffffffffffff9500b1048000009aa1f7901ffffd472e26af7fffe3e0f4f40c0000463b19fad00001285021aebffffe0d6aed597ffffffffffffffffffe09c0e9a0000008de3585dfffffb4e572e980000037508a05ffff48e89bb837ffff525958ff9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff889cef9ee800000def8d38400003b59d5268000000000000000000120a0d7d980000902265d21ffff3a133bf28fffffc4f0ec5a4000000000000000000ce60a7f91ffffb6ea579cf0000002420c52600001338083927fffd1f72bcdafffffaefe0c1d57fffff737565c400000a093988cffffebe0efde17ffffd5ac58b16000000000000000000000000000000047cd8f8fce0000000000000000000000000000000000000000000000000000000000023b0b18dffffffffffffffffffffffffffffffff07d367c18000021f9325cf00000ad4dff4e200001a9332c9c000010406ea6180000220baf53f7ffffba9aa14ce0001317e008c400000570a6f5a80000cb806ef3bfffffffdbbffa0fffffffffffffffffffffffffffffffffffffffffffffb6ab6e4a7fffff3c32bde67fffdaabe7ec35ffffc18abb3fb7fffffffffffffffffcf66a2680fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffce18a51bffffffffffffffffffb6de02487800000000000000000000000000000000000000000000086d1e8d680000000000000000000000000000000000000000000000ab4825c80000562a2dfb00000202a8dee9fffffb895bab160000356ab8a278000069a3de045fffffffffffffffffffa55ff127fffff890dec848000000000000000000000000000,338400178404060)

def pool48_1 : List Key := [(0,5,false), (0,6,true), (0,6,false), (0,7,true), (0,7,false), (0,8,true), (0,9,true), (0,9,false), (1,7,false), (2,2,false)]
def amount48_1 : ℤ × ℕ := (0x5b9b31bd17fffd7159da991fffffafd86a697ffffb0a0d2b53fffffadc6d187800000f53b7c4dffffc434b71be3ffff904b8735c000068b5e89a3800002a6405b82000001f26b03d7fffdc34a2f4abffffff19efb9cffffcc8c8f5d0fffff729716ca280000b7a09a395ffffe8115780480002e54979d680000000000000000000000000000000000000000000000000000000000017b5ed750000006ae3ab960000027c499d5800001782daf5e00000502181d2c0000b6787bfda00002e322f31c7fffffdca5b9c3ffffb63e796a4000002d4200a6c0000573ef45ef00000730a5ece5fffffadb9a953ffffffffffffffffffb7027ec36fffffffffffffffffff9eabd90efffff250de816e00005987c653e7ffff7f468e390000013f15da9e7ffffa75592596000005689ec0f800027e05b795c00002557baafefffff1141bde51ffffe0732fe3d80000e3bb5abd3ffffc4a056a1effffb8f1c0e3ebffff724e1e0e1000012f252fe720000211262239000014c6e0f5d40000207101062ffffea1ca1625200000a1f2dd59fffffc4378414cfffffffffffffffffd9c5692d3400009c463cb4c7ffffb25b687920000000000000000013d18783b0000018d0030c5fffff48c2c67d4000014881322e000002cc0783b9ffff8ed0157680000187102ca37ffffdd73fc4ca000034af15910dffff3ccc9340bfffffffffffffffffffd97805c7000000a94e768800000081796b48000054cd13750000024372756b8000000000000000000c88da59bfffffddf0e756400000afeaaf2e0000000000000000002701891d8000018971eea29fffff9c0c313a00002476e553c7ffffde1677f317fffffffffffffffff82eb88a6100000a445daa9fffffeb353e32c80000a4b6b5a9600001059bd044fffffdac66261dffff93912e04b000000b765db840000000000000000000000000000000a06a2b9cf7fffff07086147ffffffffffffffffffdba63ab74ffff4be76a51580001292432823fffffffffffffffffffffffffffffff68df5b9137fffffffffffffffffffffffffffffffbb2a714d3fffffec89e7318000018ffbb35c00003366dee6e00000e2c3dc16dffff47fa149feffffdf96b604ca000013dfa473dffffdb6c06db000000198875370800008d9d6bcbbfffff41bd5f597fffff78d0e7480000047e26d1e7fffffffffffffffffe85aefb5fbfffec09926d7dfffffffffffffffffffffffffffffffde226e5807fffe360a5b6c9ffff7d2b5ddd5ffffe9fad89a29ffffff3748f677fffd865efc0b0000034fccdde3ffffdb004be901ffff9242a522f800000000000000000f73c12c5bffffdbae5ff4b0000074e402fba80000cf3077fa800000164894847ffffe8f41db16000027e7c24737fffed60896db000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca6a5fb300000c822450a60000251faa9548000025852cab9fffffd5aafad17ffffa9ac067310000027c499d58000177a6904da00008a7e0df3f800033c0f3fe1c00003cf53a8b2000025a1b04ac0ffffc59e1b65f80000d75ee875e00007e71c503e7fffeb699e7393fffffb0e2153b8000011052bea1ffffff83d6e5f00000596c2e965ffff4a9985c537fffeb8080e971ffffd4f59f0860000000000000000001c82bc6977fffd2f9d65cb4000002ddf4edeffffc8d9cd5501fffebbea997a47fffd8527d6369ffffdfefd512c7ffff2038e75bfffffa1ebb014780000cccb6ba0e000032046479afffff0fc487931ffff711d2043100001abc092806000032f1d113d7ffff63c00160400004882a23788000084032771dffffcf805b7a3400011bc6805edffff8ba36ade780004b6d426e020000528cf1f58000035852997ffffffa23ba06f57fffe52c19af65ffffec6c3b8eb800004459a2dd5ffff56e177eaf00000be3cc8a61ffff7411ded837fffdfa22e8bb5ffffccc7ccb8f800001628e7f310000b078749ed000000000000000000a68f5848f800002d8fdbec8000074532d9bc8000213c579b1800005edc9108d00002cd325f0e8000000000000000000000000000000002d44a96c00000db5093f45ffffe9da2a8a27ffffe16a5e1d3ffffffffffffffffff997c6b54600001c8bb8558ffffd9681f6f220000c5ff2713b7fffcd317bae29ffffbaa679ead8000017fa090b800001a984c3747fffecfbce28d9ffffd5ae272cdffffedbc57f06600005a0c121ef00001824376ec800009b5f7813c000007cfa3ce760000d2f8da5fe7ffffa2dec57c4000072562ca2f000050944fb2540001462e730bbffffef13e79047fffffffac516200000995e544c600001658d90287fffff02551a0fffffffe4693c5000006bfc922da0000000000000000008db382aa5000027585e9cf7fffffc1eb72f7ffffd4fede5947ffffe183eaf87ffff5a9ffb791800007f8e4cecfffffc6793f62080001678170d3d0000048b2f03c7fffff26a20134000015ddb77858000246dfa1df60000323a1a4d08000006f0324e1fffffe5f603e5000000ae38ba5200001f8e2c84dfffff991eda2500000141c383b0000004ea564b4a00000b44b2dc600000632d1580dfffffc97e1e407ffff06e66ed3000001fc554eba000005c32ebf07ffffff63107613ffffa4b0c19aa00002677e463a7fffe1a00193b9fffe88fd46dcdfffffc3be9ceadffff1d9a8defafffff39f031b89fffdf662bb8a9000035a70df9940000d26e4e3fc80000715bfdb7600000aeed5899000009a8f6277000004076d62c08000314fbad7e800004d61d104280000a0b0d64d4000002de36514800001b891aa84000008cf88ec580001c1c0b36c7ffffffffffffffffffa79ad33580000494993007ffffeb02dc7701ffff478adae4a80002893800d1dffffad9e430cc8000021831ede7ffffe6c7a3739fffff5db7dc41800006425f71228000490b441d660000dbb4c56db7fffed33175d83ffffdb7f367468000184e59f91fffffbfec7091880000000000000000034117c118000007e0e576e800000979a5a02000001f5276c6bffffed7612d41c00017d478e55bffffffffffffffffffffffffffffffffe4c7559080000fa0b38cb40000697898723800000551e4bcc00000f0d2c4ac800000000000000000b0ad4ccc380000e3f5a7e7a000050986fd610000041f8c7b4200000e72294e47fffdf11866f95ffff9d83599b2000000913ae19a0000079a10087800000bfa4695200001c045dea60000000000000000002f68bd241ffffffffffffffffffffffffffffffffffffffffffffffe4c755907fffd28c5350c7ffffffffffffffffff3c3e0ccdfffffffffffffffffff8cea08791ffff50acb6308800006cca8105fffffffffffffffffff8e7e22b11ffff8f81ab3cf800000de34357a0000b7377b0d4ffffe96132bc85ffffb6432ea658000056c22d8b0000014dc927d7ffffffffffffffffff770c637888000000000000000000000000000000009562fecfffffd1f3c96eeffffe2fa0bd437ffff214ed1f1affffeffa1952f5ffffc11438c82fffffffffffffffffffc765a7c88000013c86009ffffffdef0ae9680000cccc6727e000017b7497e7000011286931f80000400688abefffff01eb3bcccffffdac1c1c54000008ff6a782bfffffb9e5cf66000000bce4be1bfffffe0df4afc800007661f7e840000001e4ca5f80000000000000000019cc480cdfffff06a6840bdfffffb8a2a83a000004892c2204000037b2a33c78000000000000000000000000000000000000000000000000000000000000000000000000000000000,362183624635032)

def pool48_2 : List Key := [(2,3,false), (2,4,true), (2,4,false), (2,5,true), (2,6,false), (2,7,false), (2,8,true), (2,8,false), (2,9,true), (2,9,false), (3,4,true), (3,5,false)]
def amount48_2 : ℤ × ℕ := (-0x15ec9f3536000090a0ecf84fffff34e1dd977fffffffffffffffffffffffffffffffb9cd112f07ffff150443c88000032fd73f247fffffa897296c00002c94b06d1fffffbb49879fbffff0b4f86741ffff71542bc2d7ffff70142056e800009e0cc9d9ffffffdec77a967fffd9a0a0bf05fffff24ed60ef7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbebbaac1ffffffffffffffffffffffffffffffff52a94309f7ffff9cb9df919fffffffffffffffffffffffffffffffffffffffffffffb84394de000002e827a962800001a08bb57bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff79dd5cc8ffffdddd6a2d0c00001ce51ff2200002fa01a54440000057d977647fffe9ac5e4215ffff61274251bffffa10e22f393ffff73fc3eb81fffff72e4678e5fffe765cc118effffed56b09fd3ffffbe59114d77fffd6ee3aad35ffffbebecd107000050af232d3a00007549a387a80000412d76d55fffffa75fac5bfffffffffffffffffff73387f7d7ffffd5fd6d9f60000000000000000028b3679e5600004f51222b080004c0446c266000000000000000000cac187555fffffffffffffffffceb4cf6a0bffffed67d2ea5800000000000000000046a8fac17ffff3f22e75140000d32348c8fffffdf1af2eb98000065487d76f7fffffffffffffffffffffffffffffff9729c1b4bfffffffffffffffffb660463b5bffffb71aa40e6ffffffffffffffffffedee5c8447fffe72f37b517ffffff12912a78000000000000000001194669018000066cb8c6b7ffffed4de26138000123642def7ffffd65e1f23e00000257978a80000072bd0f0c800000000000000000009124b166000005a8743dae0000367ce7babffffbb796b9156000030870d2ba7fffff1da9a231fffffcfa5f5c97ffffffffffffffffeec0fac836fffffffffffffffffffffffffffffffd64aafeb69fffffffffffffffffee26851eb5fffffffffffffffffffffffffffffff0de0fb65680000000000000000000000000000000cd99d5b9bffffffffffffffffffe8bc5071bffffaa632c5427fffffe758d3dfffff500d4e2f2800033315fa30ffffd8220cdc077fffaa5aa329b3ffffd9d4d5e4affffe1f3f34788000041a81a662800029e4d7107dffffe9fc0576bffffffffffffffffff74b5f8adc7fffff3564d9c7ffffffffffffffffffffffffffffffffce0123c280000bdb7606f9ffff98bd0a66effffec1e7138d5fffeb88ae9759000013223d4f33ffffeab1c0add80000b8b13375c00005fa0d2355ffffffffffffffffff07c407c9f7fffda1d0ba643ffffff759dbebffffdb648775f7ffffff2f25559fffffced466707ffffed7c5c7297fffffc11ff69fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe68e34eb83fffff9ad957f3ffffffffffffffffff1f4b09c527fffdab5694870000000000000000000000000000000067c73e7537fffeda65bf47bffffc715a53627fffc18209208dfffff5eb9daf77fffffffffffffffffc67873efb0000000000000000001bfb2fb9180000000000000000000000000000003f6a757e5a00004f9e4669afffffaa7fb649a00005c9917d4a7fffffffffffffffffa93b8d84880006f119fea8fffffd85b3968200002083225bf40000593846c1b0000355df6c43000002862ac43fffffaff5b0887dffff9d8c211047fffb4241d4360000112ed45c3900004a484ae83fffffde5c79f280000168663e0760000237dd9dd880000e2cf16a32000023a45d9d280000fc1f40255ffffd5ee08442000074249dc0e400012c85e98258000108abac7b9ffff966579621ffffc23fbf40c3ffff07137ddf6800007c1e398bfffffe005f33c8ffffd24d03461c000037177a5a27ffffc47e82a79ffff08787cffdfffffc1415582bffffe7d5f114a7fffff0beff7ddfffe9e4207149000000000000000000039615bf2800000ae0f684dffff4cdab6c5180003e23bd3cbdffffe679679c080000dec99a4ee0000000000000000000000000000000000000000000000000000000000139e8f30b800004e04332ec000006b2181b37fffffffffffffffffa0cc73062ffffe9f3a9399bffffbf0030a507ffff9758fb07e00003842213137fffffffffffffffffa232012177ffff83f07680a0001bd7ddc06900001cc0ac3681ffffedfe0d76b000022b2ba3addffff5bcb1dc7e00002958598d1e00007b166cc5d8000278083e1b00000b9d26fee1800011f8dda7aa00011d97ff45680007401c5c4c7ffffff8ae1fa07ffffa33cd0d2a000046ce564ac800002f71c1aa7ffff6e09f01b0000000341d79e5fffffffffffffffffda261a1ace0000820f4e55e7ffffe2997e555fffffea25ca5b0000126f8d85940000e14cc51e5800000000000000000e09abbc9100002ed0f67ec9ffffffffffffffffff675ed4f21fffff1226382efffffdf678fd24000083568471f7fffffffffffffffffeede10061ffffffffffffffffffe58ff22ea8000047a18a7e0000000afec80f7fffffffffffffffffe7b466e1780000b46b2e473ffffef3afc84f7fffdd3cc7404fffffae6225803fffffed9f80a5e00000139e08208000000000000000000388caa2980001074515aba0001e89b6510e00002263bc2f01fffef97edbe4c000012eb23140dffff8ccc8c1c28000232dd15fdc000007d4534aa7fffd2af9f06c3ffff4490d1f8700002dc50abb62000022c519722800010f5b99031ffff8d0d37fce8000000b8998cffffffbd5f6a7effffff55b645a8000003e493ccd7fffe621821407ffffff9c0b12800006c06ac58e00000bddca17aa80000e69dec2b200004d958804a00001881019c25ffffff4530f2c0000075abc09be00003452aa6ac000032b73e28fe00010c3a43c1c80001b28835678000112ec3abcf800042ab3aaa0bffffde3e55c4e80003beb4995c8000091cac904280000000000000000000000000000000906de6ecbffffffffffffffffffe8bc5071bfffff71c177d2ffffd18db3efba00005be5f81b50000034e9c72b5fffff67c6c3a0000035710e96ce0000b4e48bbab8000080de2fb8600008a1f9737580001e1a51f9a60000c9c852e6d8000208b1582f800014297e79c9fffffb0e3d328a00013c3f9247e0000052f25fbcc0000f3feb6b6efffffbb7840187fffff8279e4657ffffba032f2f2000017e649f7a7ffffffffffffffffff4535319e8000000000000000000000000000000000000000000000000000000000063538b711fffffffffffffffffe8c13b42a400000000000000000000000000000001428e97237ffffffffffffffffffc08664b67ffff9c4be3879ffff823858870800041b56b9a22000031bd1a85fffffff71a8da15ffff7e6756b7000000000000000000033e62db37ffffffffffffffffffc7b8534c07fffffffffffffffffffffffffffffff71caa05d80000a22466b0300002b39e79f8fffff6d61a4dcb80001e782052340000efa6247aa7fffff26664ad1ffffd104b50d9000000000000000000000000000000005d606bb3000006c309c71e00000d6f9743380000449dbac4f000001e71aa3ac00002a70678ca80000000000000000054a86ded200003e6076e329ffffff2674284fffff7514bcb720000000000000000000000000000000042e7abd000000824f15b120000207cad0370000000000000000003a9cda92a0000000000000000000000000000000000000000000000000000000000000000000000000000000000,514794366068416)

def pool48_3 : List Key := [(3,7,false), (3,8,true), (3,9,false), (4,4,false), (4,5,false), (4,6,false), (4,7,false), (4,8,true), (4,8,false), (4,9,true), (4,9,false), (5,7,false)]
def amount48_3 : ℤ × ℕ := (-0x262fce7dd3ffffdb60e3f2fffffc9a2370277fffffffffffffffffffffffffffffffdb7acc0807ffffb376eac7a0000f252f6df37ffffdc2261638000006acd43b400000f3e1424260000adc2a3d907fffd8ee3ca6c00000920c0bc227fffebc6172ade0000000922bea80002ed26dfb91ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec6a16a47fffffffffffffffffffffffffffffffeddc4330bfffff83944c228000000000000000000000000000000000000000000000519e0deea00000bbb26dbffffffd9a9e8d55fffffffffffffffffffffffffffffffef16622c07fffffffffffffffffe9512eec4000010ffaa21c1ffffc7f39cbb07ffff04c2d629dffffae4fef7b97ffff3ce21d8c1ffffaa96520bc00000ab3af359dffff5ce626037ffffffc8ec9fda000069c8572f2fffffcf9502ea9ffffc4c6ac2f97fffc7907244fe0000032d79a62000048b8cad961fffff41e5335680007ff2f6917bffffec3940404fffffffffffffffffff57cde6be000001fa2c9863fffffffffffffffffd8b1da440dfffebc09258f37fffb8b9c1f0de0000000000000000028076a63260000000000000000017e5fb0b0fffffecfbab76ffffffffffffffffffff9aa887587fffff0251b047ffffaff5f404600002786049cc80000180d16bcbfffffd953e5d17ffffebb272412ffffff47675c2600000181bb184fffffaa1562e85ffffea1b9dcca7ffffffffffffffffff680b3eeb0000031027a5d600000000000000000000000000000005362e0744000022089eeac800000e56eea7800000ba5368db600000ae373b2d7fffffffffffffffffe616c6a4800000000000000000048ceb02a9000027c7157bd3fffff149d910a7ffff59628411e00000202cc846ffffff8e1ed23c00000152af0c18000000000000000006e92ecf967fffffc21fd61c00000000000000000017432e888000000000000000000bf9c9878ffffffffffffffffffffffffffffffffe43b40e4100000000000000000000000000000001eeedbe14bffffffffffffffffffe2a84fde5ffffcb91eeccaffffffffffffffffff48e0ac4357fffa786e3b5f800006c12cb3e0fffffcf321184dfffea3e91a74e800014f2545f9bfffffd54b7c5b7ffffbdfa75d6200001ed44b0157ffffffffffffffffec95f13e3e7fffd961ec0f63fffffffffffffffffffffffffffffffe9439eb757fffdc2de1ee43ffff9d491596040000760c3b94400010d771db077fffcbecc7fb1ffffff4ae1103efffff2cb099913ffff59b32cf8b0000000000000000003f170a70b7fffdd5be64ab8000004e881e3900001ad2260819ffffffc1537ba800000ed9b0319ffffea72a952d8000020091e16000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000103c096b63fffffd7fc1f78ffffffffffffffffffe9bb9d5c5ffffec108ec6e200000000000000000000000000000001800682627fffeea2b4ca7fffff3bd7c852d7fffe4d35f0cfbffff2b9cd0d66ffffffffffffffffffc2404aa3c7ffffd386e1e420000888c2bec07ffffc763d394600000000000000000282c283ed60000b7289532f7ffffd86a57d5000002708dff0800000000000000000059f4f49da00007365f59c53ffff5c9100ff53fffec5442b03400023c37202b880001583c9f4cc0000b09c88bf00000431761b2fbffff3c96480907fffdf16374b7bffff0fec40694ffffb827f0cfd3ffff2d9a9099bffffebbe7c1f9e00003fd6e48938000416f0b705c000015c24ec558000083269414200003d6cd480380001b9544f91a00011f50779bf7fffe7d218ff6fffff27f42ee4effffe8b2b89ee3fffff4b61b8e7ffffeae362b970000061a00e3bf00001304ce508200007cff7457f7fffecd9e7be20000053567c81700000459a86661fffffad0dc754ffffff7c12894800005f5a3eeb2ffffffffffffffffffba78863857fffff04c6b5ca0000634e4e85500001cb157e16e00000543d21d380006b72773982000000000000000000209a6c1dbffff3d303c1c27fffb93a471dcdfffee7b0668bd7ffff7783d301600003a8d5999c800005bf83a5a600002f2bf3950000036997ec1b3ffff8e34cc634800022d3a65c7600001513ce0d67ffff94ded5b060000c13d01ca68000157ef4e2cc000024613e2f4000005da7a9b5fffff8ff180492ffffdef2e87b7dfffef5df935aaffffe5a5890bf80000d30a6953e7fffcc41163b67fffe877b8ceb40000003f1dc289ffff64f4260bd80007d2f3e9c09fffffc60e5a48fffff8c946fee3ffff6228ddaa57fffffffffffffffffda8507b18ffffe836dab8adffffffffffffffffffdc0e2b555ffffd87bcb1fb7fffff3a33279dfffff7089858dfffffdd46546f40000256dec0b30000000000000000005b1d923c2ffffe22fb7805600000000000000000151286dba4000019a093a607fffedde6142ddffffaf587c83b7ffffffffffffffffffadbd924c7fffffffffffffffffba56957befffffb79c95e4ffffffe0612f04fffffffffffffffffffa357aecb8000000000000000000aa4fa8aa7fffee2b673f07ffffd2100875afffffffffffffffffffdfc8e50d7ffffd764e4825ffff712ffd21a7ffff308c5583600007023ccb9c0000030cf7baa5ffff8b471c679fffff32cde908e00025eb035d797fffe2cddb65ac00002af696a28000047796d8fc00000959b586068000113ea80861ffff4784f1bc57ffff67f8f032200000a5f12d577ffffe75a7138c000000000000000000135f34f0ffffff9263feaa8000188db89c5e000000000000000002ef333da04000092ac3023b7fffe1a714ea01ffffc163d770000001fffb6130dffff81e46f3617fffffd0ebcdc9ffff45c77872080001ef268b67c0000b29135bb9ffffc4915ad07bfffe89eecc9c080004ca48782bbffff7cd9b6ba47ffff437d9eb4e00001217a71bb800000000000000000000000000000000a076e8adffffffffffffffffffe2a84fde5fffff96f1f9e67ffffc581794ca000097fc1da7280002e1b5c340dfffffb961d92600000f5d4f0b940000091791d407ffff641af5a2e00014e7aa77727ffff841d36241ffff23da586027fff868d1115dc00013717cf260ffffd747929de60000321547170ffffc2082d71700000217be2fbe7ffffeb6f64932000017a142f70fffffa9999136e0000000000000000000000000000000038d981e680000000000000000000000000000000000000000000000000000000002d6a668fb8000000000000000000f9a987523fffff45f4b0b6000012772375600000252b0ad557ffffd764e48260000692d6e2c080000eee19d157fffe0cda8e76b7fffa61f5126a000005b882a6378000186b87032dffffc90c7d5ab800000000000000000000000000000000000000000000d348e8ac3ffffffffffffffffffffffffffffffff266c1c7500001507ec09eaffffc720844147ffffc781a0bc57fffab5d63107c000075839525f80001986e2754200000af8cfd4c7ffffffffffffffffff1d8f4e51800002f31360100000777b32c86800004881a1962000003cc276c2ffffff579cf3c5ffffcae0773a98000000000000000006e07ef407000021a792d50a000000000000000000182fb0c0c000000000000000000000000000000000f3f1a2dfffffd02d30b8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,427513627477448)

def pool48_4 : List Key := [(5,8,true), (5,9,false), (6,7,false), (6,9,true), (6,9,false), (7,8,true), (7,8,false), (7,9,false), (8,9,false), (9,9,false)]
def amount48_4 : ℤ × ℕ := (-0x18ee3dbb4c00003159eb89bfffff292a8f79ffffef4b963277ffffff351aa99ffffffbd2c7ffbfffffd51558517fffffffffffffffff64e45550380000046866fb0000000000000000001dbae58801fffff505fc53d8000178317a9ea000079e9100b2800001ac76000a00000000000000000093816e727ffffffffffffffffffffffffffffffffd1cf6c97ffffffffffffffffffec1ca9ee27ffffee2cbe14a00000000000000000038d14b6e9fffffb545bb0a7ffffe8d9d15b7ffffffffffffffffff798f227eb000043ea1144c800003244d5e3400000256a3b4cbffffffffffffffffffffffffffffffff875d70d80000749de8ca1ffffffc0e7c3f60000130d54fdcfffff7caa0c74dfffff64fad0effffffd5df13c37ffffffffffffffffff15e46ae99ffffca9ad0aa37ffff92e411d1bffffd8693a5bffffffc425d2977ffffc89138b94800000000000000000203112d7b0000000000000000000000000000000011e29e70ffffff43ed8158000006758cc37bfffffe9d0c2ed7fffe0684dbee8fffffe5ca385280000000000000000000000000000000c4500cd99ffff87a51d2de7ffffa945fde2ffffffffffffffffffce03f581bdffffc44b21f2a7fffb3042b38e5ffffddb7e2223fffffee2803db5ffffa467a72a97ffffecd09010a000022701c8fc80001f1ddad78c00002e3196be680000034529e77fffffe8f4747c0000004bbca33800000920bed4a8000061d98a21800000c5525d57ffffff81555015ffffeeda2ad95ffffffffffffffffffffffffffffffff4828ad94e000006d9306ddfffff169c11689fffffd3c7fd917ffff9bbb73cf20000094c2324c0000000000000000000010a088c8000018a2ac8a3ffff9cfbca197ffffe81fc304ba00000224bdc72fffff55826f503ffff73ac0c4dc7ffffffffffffffffff5985f9977ffffffffffffffffffdca3fe157ffffedb976e82ffffffe7df7cf8000000000000000008c1ef0d39bffff7b6f0779dfffffffffffffffffffffffffffffffe39450eedfffffffffffffffffffffffffffffffdf0520e20ffffff45daa1c380000019dd7a1bfffffffffffffffffffffffffffffffee6150f8300000c3843bf9c00009f85929abfffff621bc42b60000265cdb4097ffff6dd0f8c6800000000000000000036d86b597ffffff033f7667fffffffffffffffffc46c0d2467ffffeb030779dffffffffffffffffffffffffffffffff6aed4d44000001f953b751ffffea6506cc27fffffffffffffffff70c9f10c87fffd416c2ae49ffff68a05850d8000070c26272c0000000000000000000000000000000f86117e217ffffeeac549e9ffffaf2a8261dfffff18830979200000166fa45e7ffffff070136a0000031197821fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff30acffcaffffffffffffffffffc5e825806ffffec72f6297dffffe1e44e9b37ffffd43d9b983ffffd1d536035000003b49f03220000000000000000004164b7ecbffffc4b6874dffffffbdf7d959400002d9269a827ffffcf3e8b616000054d4f7f23800004470b0ca400003fa72049100000c0e2617e9ffff82ff9ba8900001b932e32bffffff65956a560000494472e6ddfffffffffffffffffffffffffffffffb6409a2bf7ffffdb5009fe9fffff5971a963000044de526393ffffd0ba1289a00002d58f630900000e04d77e2980002ead71f41c000034007fbea000002bc3cd6ee00008ac9878357fffd1bb1a4160000024f135eb57fffffffffffffffffd9fc02f8efffffec61c134dffffd8275e73afffffe1cc0751a000002bc281defffffaec1c6b6e00017bbbe65f080000df0a781d2000126faeb3917ffff53061251600024161644b3000009f396082c00008b464ea307ffffb605c44c0000009bfc3eaa800000287421140000155bb15567ffff9e5502fc3ffffffffffffffffff8a765a03c0000000000000000000000000000000b1d5a64f2ffffffffffffffffff026ddd0207ffff71ad9d4fa000034e032af4800006aa82ae25ffffb4cdcb3d600001f21a6a645ffffc8dc69a24000008bff8074a0000463ead2b5000028b14dced9ffffa725554a4800009be443bc9ffff77f7c17977fffeb00b03223ffffef6bf93f0ffffe2dd60f35c0000187bad0a780000a4fcee491ffffffffffffffffffbcf72fa9000005c391ca25ffffcf67520553fffed5f493f6affffffffffffffffffbe94674397ffff8db8b9d4000009e43cef30ffffe9ec2d19c40000197d8c3aa800007e3d042dbffffe028897d4800000f75cb4a1ffffb1669ce92800021abbdb035fffffb2e1efcc7fffff162d21c9fffffffffffffffffffffffffffffffc3e8f363580000df666f2a400000fc584c3b7ffffc9cbe54ebffffab785effb00002143e5fbd3fffff6236882f80000b2d11a90800002d3f7b633fffff8718926f000003b95739fb00000690308e35ffffa156df755fffff643ba6a4800000b64f357c7ffff58a840f6c000033c85b95e7ffffffffffffffffff6f756b03ffffffffffffffffff2f6da894cfffffe4b0c79edfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcf9154937ffffffffffffffffffffffffffffffffffffffffffffff7e00e848000032ca75af400007be1e2ff300000e57ef1a31ffff5b57b3327ffffea473217d400000462b898400002219b7abc80000108c51aab7fffd33e6ac1f5fffffe9888263ffffe9e988ebcc0000188f1713280001b53e4efc7ffff08aaac8637ffffc72de9db4000018faffc44fffffffffffffffffffffffffffffffff6fc5efbdfffffef9fba48000006e6fb196a000000000000000002a082b8a20000055ebc04987fffe6825037a5ffffffffffffffffffa524f8201fffffffffffffffffffdefeaf0dffff7a8429ab480000155bfaaa9ffffa0f26d8bafffffb824010e400011189c4d6a000024edcd2ebc00009817989770000228dc0cacc00007eca70f8c0000000000000000000000000000000000000000000000000000000000001fe59addffffffffffffffffffa34e314e1ffffa2f68d5247ffff5fed04d8bffffda4d6a30280000320e3afcdffff7a290509bfffff19fdd64b20000c9676eaef800016992a43a3fffeb312d061b7ffff65321259fffffbc0da428d000007b8a8046fffffd8020bf4f80000a95c8ee21fffff5191c4ec7fffff9b8e2ee9ffffff0c6620d80000000000000000000000000000000000000000000000e5005f5bffffffffffffffffffffffffffffffffffffffffffffe49c649e7800004e5ed74d00000000000000000015a547918ffffffdac8f05d7fffd901d4725c000002c45be1580002443631ff200001a82d8503fffff5efb7b90ffffe726a734637fffea54f2b188000028de10e3e800012f599d2840000312fbaa827ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd1cf6c9800001f2df1d1a7fffeef89a9c6d7fffc91b4c51ec00004ffe506247fffee6e0d33180000195626c5e7ffffd0559e74bfffffffffffffffffcf5b526a43000108b02c2307fffd31ffc4a95ffffe5d90c0b9fffffa88a4de57ffffe74a488658000021428a305fffffb18704d3800003792009edfffffccc29d4d00000446a45e1c000000000000000000015e9e76e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,327964732683016)

def pool48 : List Key := (List.append pool48_0 (List.append pool48_1 (List.append pool48_2 (List.append pool48_3 pool48_4))))

def total : ℤ × ℕ := packAdd (packAdd value0 (packAdd value1 (packAdd value2 (packAdd value3 value4)))) (packAdd amount48_0 (packAdd amount48_1 (packAdd amount48_2 (packAdd amount48_3 amount48_4))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma total_checked : packCheck 54 cr8.size total = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma large_case : Solves aboveHundred := by
  have h₇ : Jumps 6 cr6 cr7 cj7 := fun i _ hs => jump_ok cchecked7 i hs
  have h₈ : Jumps 7 cr7 cr8 cj8 := fun i _ hs => jump_ok cchecked8 i hs
  have hi : ∀ i : Fin cr7.size, cr7[i] < 2^(tri 7) := by decide +kernel
  have hk48 : keyOK pc48 pg48 pz48 = true := by decide +kernel
  have hg48 : gramOK pg48 pz48 = true := by decide +kernel
  have hd48 : pd48.all (checkAct 48 pc48 pg48.size pz48) = true := by decide +kernel
  have he48 : (pool48.flatMap (orbitKeys pd48)).Perm (keyList pc48) := by decide +kernel
  have ho48 : pool48.all (orbitOK pd48) = true := by decide +kernel
  have hf48 : pool48.all (fits 48 pc48 pp48) = true := by decide +kernel
  have proof48_0 : flagPack 54 cj7 cj8 pc48 pp48 pg48 pd48 pool48_0 = amount48_0 := by decide +kernel
  have proof48_1 : flagPack 54 cj7 cj8 pc48 pp48 pg48 pd48 pool48_1 = amount48_1 := by decide +kernel
  have proof48_2 : flagPack 54 cj7 cj8 pc48 pp48 pg48 pd48 pool48_2 = amount48_2 := by decide +kernel
  have proof48_3 : flagPack 54 cj7 cj8 pc48 pp48 pg48 pd48 pool48_3 = amount48_3 := by decide +kernel
  have proof48_4 : flagPack 54 cj7 cj8 pc48 pp48 pg48 pd48 pool48_4 = amount48_4 := by decide +kernel
  have verified0 : partialPack 54 cj7 cj8 group0 = value0 := by decide +kernel
  have verified1 : partialPack 54 cj7 cj8 group1 = value1 := by decide +kernel
  have verified2 : partialPack 54 cj7 cj8 group2 = value2 := by decide +kernel
  have verified3 : partialPack 54 cj7 cj8 group3 = value3 := by decide +kernel
  have verified4 : partialPack 54 cj7 cj8 group4 = value4 := by decide +kernel
  have h := (add_verified verified0 (add_verified verified1 (add_verified verified2 (add_verified verified3 verified4))))
  have a := simple_cert h₇ h₈ hi h
  have b := pair_cert (gate := aboveHundred) h₇ h₈ hi 48 hk48 hg48 hd48 he48 ho48 hf48 (combine_flags proof48_0 (combine_flags proof48_1 (combine_flags proof48_2 (combine_flags proof48_3 proof48_4))))
  exact conclude ccover8 (a.add b) total_checked

end LargerCase

lemma wide : ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 → 200 ≤ edges G → ∃ c, loss G c ≤ 50 :=
  wide_cut EqualCase.exact_case LargerCase.large_case

end E23Certificate

/- A cut of the base graph lifts by giving all vertices of a fiber the
same color. The finite density threshold forces at least 100 edges as
soon as each fiber has at least ten vertices. -/

namespace E23Certificate
open scoped Classical
open Filter Finset

lemma wide_end (cuts : ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    200 ≤ edges G → ∃ c, loss G c ≤ 50) :
    OMA.R_Erdos23_erdos_23_variants_n5_R2.H1 := by
  refine eventually_atTop.2 ⟨10, ?_⟩
  intro r hr G tri density
  have strict : 10000*r^2*199 < 3197*(25*r)*(25*r-1) := by
    rw [Nat.mul_sub, mul_one]
    apply Nat.lt_sub_of_add_lt
    nlinarith [Nat.mul_le_mul_right r hr]
  have count : 200 ≤ (∑ i, ∑ j, if G.Adj i j then (1:ℕ) else 0) := by
    by_contra! h
    exact strict.not_ge (density.trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ h)))
  have high : 200 ≤ edges G := by
    unfold edges
    exact_mod_cast count
  obtain ⟨c, hc⟩ := cuts G tri high
  have cost : (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 50 := by
    unfold loss at hc
    exact_mod_cast hc
  refine ⟨fun i _ => c i, ?_⟩
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  exact (Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left r (Nat.mul_le_mul_left r cost))).trans
    (by apply le_of_eq; ring)

end E23Certificate

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2.H1 := by
  exact E23Certificate.wide_end E23Certificate.wide
