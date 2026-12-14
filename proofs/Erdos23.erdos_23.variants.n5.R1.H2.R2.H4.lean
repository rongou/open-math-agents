import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2

-- Step Erdos23.erdos_23.variants.n5.R1.H2.R2.H4: hypothesis H4 of reduction Erdos23.erdos_23.variants.n5.R1.H2.R2
-- Credit: @lastguru-net

/-!
## A cut of cost at most 25 for triangle-free graphs on 25 vertices with at least 101 edges

Assume every cut loses at least 26 edges. Fix an ordered induced copy of a
six-vertex graph. Color its vertices individually, and give every remaining
vertex a color determined by its neighbors in the copy. Averaging over the
19 × 18 ordered pairs of remaining vertices recovers the full cost of this
cut. The edge lower bound gives another inequality on the same pairs. A third
family comes from squaring a sum of arbitrary integer functions of the
neighbor sets, including the diagonal contribution.

Sum over the copies of each six-vertex graph. Each resulting inequality is
linear in the numbers of ordered induced copies of graphs on eight vertices.
The coefficients below give a positive combination with every resulting
coefficient strictly negative. At least one such graph occurs.

For the additional pair squares, fix four roots inducing two incident
edges and an isolated vertex. Sum a symmetric function over ordered
pairs outside these roots, and expand its square. The two pairs may
have zero, one or two vertices in common. Keeping those three cases
gives the factors 342, 38 and 2 below. A verified Gram matrix lets the
checker combine the pair squares by simple table lookups.

The proof checks all changes of labeling, all integer weights and all signs.
Graphs are numbered by adjoining one vertex at a time. An extension either
has two adjacent neighbors of the new vertex, or is explicitly identified
with a representative by a permutation checked on every pair. Roots and
the two added vertices are distinct throughout.
-/

open scoped BigOperators Classical
open Finset
namespace E23Certificate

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
  ((js[i]?.getD 0) / 2 ^ (s * (4*n + 16))) % (2 ^ (4*n + 16))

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
open scoped Classical BigOperators
open Finset

inductive Rule where
  | cut (c : Fin 6 → Bool) (f : ℕ → Bool)
  | density
  | square (z : ℕ → ℤ)

/-- Count ordered pairs in the root, and scale the other two pieces so that
the average over all 19 ⋅ 18 choices outside the root is the full total. -/
def pairScore (r : Fin 6 → Fin 6 → ℤ) (a : Fin 6 → ℤ) (b : ℤ) : ℤ :=
  (∑ i, ∑ j, r i j) + 38 * (∑ i, a i) + 342 * b

def score (R : Mat 6) (a b : Fin 6 → Bool) (e : Bool) : Rule → ℤ
  | .cut c f =>
      pairScore (fun i j => if R i j ∧ c i = c j then 1 else 0)
        (fun i => if a i ∧ c i = f (traceCode a) then 1 else 0)
        (if e ∧ f (traceCode a) = f (traceCode b) then 1 else 0) - 52
  | .density =>
      pairScore (fun i j => if R i j then 1 else 0)
        (fun i => if a i then 1 else 0) (if e then 1 else 0) - 202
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

lemma score_sum (G : SimpleGraph V) (card : Fintype.card V = 25) (hi : 202 ≤ edges G)
    (no : ∀ c, 52 ≤ loss G c) (p : Fin 6 → V) (hp : Function.Injective p) (r : Rule) :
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
  | density =>
    let w (u v : V) : ℤ := if G.Adj u v then 1 else 0
    have ws (u v : V) : w u v = w v u := by simp only [w, SimpleGraph.adj_comm]
    have wd (u : V) : w u u = 0 := by simp [w]
    simp only [score, sample, decide_eq_true_eq, sum_sub_distrib]
    rw [hc 202, pairScore_sum p hp hs w ws wd]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hi (by decide))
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
        score (sample G p) (a u) (a v) (decide (G.Adj u v)) (.cut b f)) =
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

def quickScore (R : Mat 6) (a b : ℕ) (e : Bool) : Rule → ℤ
  | .cut c f =>
      ((octRootCut R c + 38 * octCrossCut a c (f a) +
        342 * (e && (f a == f b)).toNat : ℕ) : ℤ) - 52
  | .density =>
      ((octRootEdges R + 38 * octDegree a + 342 * e.toNat : ℕ) : ℤ) - 202
  | .square z => z a * (z a + 18 * z b)

def tally (R : Mat 6) (a b : ℕ) (e : Bool) : List (ℕ × Rule) → ℤ
  | [] => 0
  | (w,r) :: rs => (w : ℤ) * quickScore R a b e r + tally R a b e rs

lemma quickScore_eq {a b : ℕ} (ha : a < 64) (hb : b < 64)
    (R : Mat 6) (e : Bool) (r : Rule) :
    quickScore R a b e r = score R (fun i => fastBit a i) (fun i => fastBit b i) e r := by
  have ht (x : Bool) : (x.toNat : ℤ) = if x then 1 else 0 := by cases x <;> rfl
  have hc (x y z : Bool) : ((x && (y == z)).toNat : ℤ) =
      if x ∧ y = z then 1 else 0 := by cases x <;> cases y <;> cases z <;> rfl
  cases r with
  | cut c f =>
    simp only [quickScore, score, pairScore, octRootCut, octCrossCut,
      traceCode_fastBit (n := 6) ha, traceCode_fastBit (n := 6) hb,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sumSix_eq, hc]
  | density =>
    simp only [quickScore, score, pairScore, octRootEdges, octDegree,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sumSix_eq, ht]
  | square z =>
    simp only [quickScore, score, traceCode_fastBit (n := 6) ha, traceCode_fastBit (n := 6) hb]
    ring

lemma tally_eq {a b : ℕ} (ha : a < 64) (hb : b < 64) (R : Mat 6) (e : Bool)
    (rules : List (ℕ × Rule)) : tally R a b e rules =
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
    (r : Rule) :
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
    (card : Fintype.card V = 25) (hi : 202 ≤ edges G) (no : ∀ c, 52 ≤ loss G c)
    (R : Mat 6) (r : Rule) :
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

lemma to_target (impossible : ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    202 ≤ edges G → (∀ c, 52 ≤ loss G c) → False) :
    OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2.H4 := by
  intro G dec tri _ _ lower _ _ _ _
  by_contra h
  refine impossible G tri ?_ ?_
  · rw [ordered_edges]
    omega
  intro c
  let S := univ.filter (fun i => c i = true)
  let M : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ c i = c j
    symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.symm⟩⟩
    loopless := ⟨fun i e => G.loopless.irrefl i e.1⟩ }
  have card : M.edgeFinset =
      G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)) := by
    ext e
    induction e using Sym2.ind with
    | h i j =>
      simp only [mem_edgeFinset, mem_edgeSet, mem_filter,
        OMA.R_Erdos23_erdos_23_variants_n5_R1.same_mk]
      change (G.Adj i j ∧ c i = c j) ↔ _
      cases hi : c i <;> cases hj : c j <;> simp [S,hi,hj]
  have lower : 25 < M.edgeFinset.card := by
    rw [card]
    exact lt_of_not_ge (fun hS => h ⟨S,hS⟩)
  have cost : loss G c = edges M := by
    unfold loss edges
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : M.Adj i j
    · exact (if_pos (show G.Adj i j ∧ c i = c j from e)).trans (if_pos e).symm
    · exact (if_neg (show ¬(G.Adj i j ∧ c i = c j) from e)).trans (if_neg e).symm
  rw [cost, ordered_edges]
  omega

end E23Certificate

/- Verified single-vertex extensions through eight positions. -/
open scoped BigOperators Classical
open Finset
namespace E23Certificate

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
  0x66543210000565432100005654320100046543210000565431020004654312000046543021000365432100005654210300046542130000465420310003654231000046541032000365413200003654032100026543210000565321040004653214000046532041000365324100004653104200036531420000365304210002653421000046521043000365214300003652043100026524310000365104320002651432000026504321000165432100005643210500046432150000464320510003643251000046431052000364315200003643052100026435210000464210530003642153000036420531000264253100003641053200026415320000264053210001645321000046321054000363215400003632054100026325410000363105420002631542000026305421000163542100003621054300026215430000262054310001625431000026105432000161543200001605432100006543210,
  0x5400000000054000000000540000000005400000000054000000000540000000005400000000054000000000540000000005400000000054000000000540000000005400000000054000000000540000000005400076543210000e6543210000e6543201000d6543210000e6543102000d6543120000d654302100086543210000e6542103000d6542130000d654203100086542310000d654103200086541320000865403210002564321000076453210000e6453210000e6453201000d6453210000e6453102000d6453120000d645302100086453210000e6452103000d6452130000d645203100086452310000d6451032000864513200008645032100024653210000a6543210000c6543210000c6543201000b6543210000c6543102000b6543120000b654302100096543210000c6542103000b6542130000b654203100096542310000b6541032000965413200009654032100015463210,
  0x530000000005300000000053000000000530000000005300000000053000000000530000000005300000000054000000000540000000005400000000054000000000540000000005400000000054000000000540000000005300000000053000000000530000000005300000000053000000000530000000005300000000053001565432100013654321000136543201000d562431000136543102000d5614320000d560432100035643210000f6543210001465432100014654320100166543210001465431020016654312000166543021001a654321000186543210001e6543210001e654320100176543210001e654310200176543120001765430210008546321000186534210001e6534210001e653420100176534210001e6534102001765341200017653402100085364210001b6543210001f6543210001f6543201000b5624310001f6543102000b5614320000b560432100025436210,
  0x5200000000052000000000520000000005200000000053000000000530000000005300000000053000000000520000000005200000000052000000000520000000005400000000054000000000540000000005400000000052000000000520000000005200000000052000000000530000000005300000000053000000000530000000005200000000052000000000520000000005200155610432000e5614320000e56043210004564321000196543210001165432100011654320100106543210001c6543210001d6543210001d654320100165643210001c6542310001d6542310001d65423010016564231000126543210001e5641320001e5640321000d5463210001c6532410001d6532410001d65324010016563241000126534210001e5631420001e5630421000d536421000126524310001e5621430001e5620431000d5264310001b5610432000c5614320000c560432100035432610,
  0x5100000000051000000000520000000005200000000051000000000510000000005300000000053000000000510000000005100000000052000000000520000000005100000000051000000000540000000005400000000051000000000510000000005200000000052000000000510000000005100000000053000000000530000000005100000000051000000000520000000005200000000051000000000510007560432100055643210003265432100025654321000356543210001156432100035654312000115643120001c5643021001456432100035654213000115642130001c564203100145642310001c56410320014564132000185640321000e54632100035653214000115632140001c563204100145632410001c56310420014563142000185630421000e5364210001c56210430014562143000185620431000e526431000185610432000e5164320000a560432100045432160,
  0x5000000000051000000000500000000005200000000050000000000510000000005000000000053000000000500000000005100000000050000000000520000000005000000000051000000000500000000005400000000050000000000510000000005000000000052000000000500000000005100000000050000000000530000000005000000000051000000000500000000005200000000050000000000510000000005000065643210002d6543210003256432100032564320100195643210003256431020019564312000195643021000f5643210003256421030019564213000195642031000f564231000195641032000f5641320000f564032100075463210003256321040019563214000195632041000f563241000195631042000f5631420000f56304210007536421000195621043000f5621430000f562043100075264310000f5610432000751643200007506432100055432106,
  0x4300000000043000000000430000000004300000000043000000000430000000004300000000043000000000510000000005100000000052000000000520000000005100000000051002e6543210001e5463210000000000510000000005100000000052000000000520000000005100000000051002e6534210001e536421000000000051000000000510000000005200000000052000000000510000000005100276543210000c543621000000000043000000000430000000004300000000043000000000430000000004300000000043000000000430037654321000266543210002a6543210002c6543210002a6543120002c654312000366543210001f54632100037653421000266534210002a6534210002c6534210002a6534120002c653412000366534210001f5364210002f654321000286543210002b654321000336543210002b65431200033654312000296543210000b5432160,
  0x4300000000043000000000430000000004300000000043000000000430000000004300000000043000000000500000000005100000000050000000000520000000005000000000051000000000500000000005400000000050000000000510000000005000000000052000000000500000000005100000000050000f5364210000000000500000000005100000000050000000000520000000005000000000051000000000500007543621000000000043000000000430000000004300000000043000000000430000000004300000000043000000000430021654321000316543210003165432010024654321000316543102002465431200024654302100155463210002265432100020654321000206543201002365432100020654310200236543120002365430210018534621000346543210003756432100037564320100306543210003756431020030654312000306543021000e5432106,
  0x43000000000430000000004300000000043000000000430000000004300000000043000000000430000000005000000000051000000000500000000005200000000050000000000510000000005000185463210000000000500000000005100000000050000000000520000000005000000000051000000000500018536421000000000050000000000510000000005000000000052000000000500000000005100000000050000a5436210000000000430000000004300000000043000000000430000000004300000000043000000000430000000004300345643210004865432100048654320100566543210004865431020056654312000566543021001b546321000345634210004865342100048653420100566534210004865341020056653412000566534021001b536421000536543210002f5643210002f564320100272543106002f56431020027154320600270543216000c5432106,
  0x43000000000430000000004300000000043000000000430000000004300000000043000000000430000000005200000000052000000000520000000005200000000054000000000540000000005400000000054000000000520000000005200000000052000000000520024465231000476543210004765432010016536421000000000052000000000520000000005200000000052002e56431020042654321000426543201000d5436210000000000430000000004300000000043000000000430000000004300000000043000000000430000000004300245643210004764523100047645230100164265310002e46521030042645231000426452301000d45263100023563421000406543210004065432010044654321000564652310002c4652310002c46523010017534621000565643210002c5643210002c56432010017425631000365643102003335614200033356042100085432610,
  0x43000000000430000000004300000000043000000000430000000004300000000043000000000430000000005100000000051000000000520000000005200000000051000000000510000000005400000000054000000000510000000005100000000052000000000520000000005100000000051002435604210014536421000000000051000000000510000000005200000000052000000000510000000005100303560421000e5436210000000000430000000004300000000043000000000430000000004300000000043000000000430000000004300315643210003b654321000556543210004754623100055654312000475461320002e45602130013546321000205634210004e65432100058654321000405634210005865431200040563412000563560421001e53462100048564321000265643210002a564320100424526130002a56431020042451623000274560213000d5432160,
  0x43000000000430000000004300000000043000000000430000000004300000000043000000000430000000005200000000052000000000520000000005200303652410004256431200042564302100175463210000000000520000000005200000000052000000000520030465231000425634120004256340210017536421000000000052000000000520000000005200000000052002756431020033264351000332643501000b5436210000000000430000000004300000000043000000000430000000004300000000043000000000430000000004300305643210004246251300042462503100174265310002746521030033365241000333652401000b452631000305634210004236251400042362504100173265410002736521040033465231000334652301000b3526410002726431050033564321000335643201000b243651000295643102004165432100041654320100095432610,
  0x42000000000420000000004200000000042000000000430000000004300000000043000000000430000000004200000000042000000000420000000004200506543210003b5461320003b546032100105463210000000000520000000005200000000052000000000520000000005300000000053000000000530000000005300000000052000000000520000000005200000000052004a6543210002654613200026546032100165432610000000000420000000004200000000042000000000420000000004300000000043000000000430000000004300000000042000000000420000000004200000000042004a645321000264561320002645603210016453261000506325410003b3261540003b326054100103265410004a6325410002632615400026326054100163254610004a6235410002623615400026236054100162354610004b65432100028546132000285460321001a5432610,
  0x420000000004200000000042000000000420000000004300000000043000000000430000000004300000000042000000000420000000004200000000042000000000510000000005100555460321001d546321000000000051000000000510000000005300000000053000000000510000000005100000000053000000000530000000005100000000051003c6543210004054263100000000005100000000051002a5460321001e5432610000000000420000000004200000000042000000000420000000004300000000043000000000430000000004300000000042000000000420000000004200000000042003c645312000404516320002a4560312001e453162000576543210003f6543210003d654321000263251640003d64531200026314265000436543210004253426100045654321000516543210004d6543210002c4526310004d6453120002c5416320002b546032100175432160,
  0x4200000000042000000000420000000004200000000043000000000430000000004300000000043000000000420000000004200000000042000000000420000000005100000000051003145603210011546321000000000051000000000510000000005200000000052000000000510000000005100000000053000000000530000000005100000000051000000000520000000005200000000051000000000510037546032100145432610000000000420000000004200000000042000000000420000000004300000000043000000000430000000004300000000042000000000420000000004200000000042004f6543210004e546132000484560321001d54326100038654321000496543210003a6543210003b325164000526543210003f5643210003d56432010047534261000526542310003f5642310003d564230100475243610004c654321000265416320002f546032100165432160,
  0x41000000000410000000004200000000042000000000410000000004100000000043000000000430000000004100000000041000000000420000000004200000000041000000000410000000005000355463210000000000500000000005200000000050000000000520000000005000000000053000000000500000000005300000000050000000000520000000005000000000052000000000500020456132000000000050001c5432160000000000410000000004100000000042000000000420000000004100000000041000000000430000000004300000000041000000000410000000004200000000042000000000410000000004100205460321001c4532061005465432100039654321000396453201003a54632100046654321000525463120005245630210055543621000466542310005254621300052456203100555426310003e65432100048451632000485406321001d5432106,
  0x410000000004100000000042000000000420000000004100000000041000000000430000000004300000000041000000000410000000004200000000042000000000410000000004100215460321002554632100000000005100000000051000000000520000000005200000000051000000000510000000005300000000053000000000510000000005100000000052000000000520000000005100000000051003445603210011543216000000000041000000000410000000004200000000042000000000410000000004100000000043000000000430000000004100000000041000000000420000000004200000000041000000000410034546032100114532160005d65432100061654321000395643210004954632100039564312000495463120005e6543210003b54362100039564213000495462130005e6542310003b5426310005e6541320003b54163200053546032100105432160,
  0x42000000000420000000004200000000042000000000430000000004300000000043000000000430000000004200000000042000000000420000000004200000000050000000000510000000005000000000054000000000500000000005100000000050005056432100000000005000000000051000000000500024354261000000000050000000000510000000005000242543610000000000500000000005100000000050001554326100000000004200000000042000000000420000000004200000000043000000000430000000004300000000043000000000420000000004200000000042000000000420050465103200241450632002404516320015451063200676543210004f5643210004f5643201004a5463210004f4651032003c5463120003c5463021002e4536102004f4651023003c5462130003c5462031002e4526103004a4561032002e5416320002e540632100135432106,
  0x42000000000420000000004200000000042000000000430000000004300000000043000000000430000000004200000000042000000000420000000004200000000050000000000510000000005000125463210000000000500000000005100000000050004a56432100000000005000000000051000000000500056354261000000000050000000000510000000005000562543610000000000500000000005100000000050001b5432610000000000420000000004200000000042000000000420000000004300000000043000000000430000000004300000000042000000000420000000004200000000042004a46510320056145063200560451632001b451063200696543210004c5643210004c5643201004b5643210004c4651032004d5463120004d546302100364536102004c4651023004d5462130004d546203100364526103004b46510320036541632000365406321001f5432106,
  0x420000000004200000000042000000000420000000004300000000043000000000430000000004300000000042000000000420000000004200000000042000000000500000000005100000000050001c546321000000000050000000000510000000005000000000053000000000500000000005100000000050000000000530000000005000000000051000000000500023456231000000000050000000000510000000005000185432610000000000420000000004200000000042000000000420000000004300000000043000000000430000000004300000000042000000000420000000004200000000042004f4561032005854613200058546032100125436210006865432100052564321000525643201004a5326410005e4653102003d5463120003d5463021002e3542106003e4651032004556423100045564230100564526310004c4561032002a5416320002a5406321001e5432106,
  0x42000000000420000000004200000000042000000000430000000004300000000043000000000430000000004200000000042000000000420000000004200000000050000000000510000000005000195463210000000000500000000005100000000050000000000520000000005000000000051000000000500000000005300000000050000000000510000000005000000000052000000000500000000005100000000050000f5432610000000000420000000004200000000042000000000420000000004300000000043000000000430000000004300000000042000000000420000000004200000000042006756432100020451632000204506321001c543261000626543210003856432100038564320100505326410006856432100057564321000575643201002445362100068564231000575642310005756423010024452631000695643210003754163200037540632100145432106,
  0x41000000000410000000004200000000042000000000410000000004100000000043000000000430000000004100000000041000000000420000000004200000000041000000000410000000005000325463210000000000500000000005100000000050000000000520000000005000000000051000000000500000000005300000000050000000000510000000005000000000052000000000500000000005100000000050001954321600000000004100000000041000000000420000000004200000000041000000000410000000004300000000043000000000410000000004100000000042000000000420000000004100000000041002254603210035543216000656543210005d56432100054564321000385463210005456431200038546312000685463021003145362100054564213000385462130006854620310031452631000685461032003145163200034450632100115432106,
  0x400000000004100000000040000000000420000000004000000000041000000000400000000004300000000040000000000410000000004000000000042000000000400000000004100000000040002d5463210000000000500000000005100000000050000000000520000000005000000000051000000000500000000005300000000050000000000510000000005000000000052000000000500000000005100000000050003254321060000000004000000000041000000000400000000004200000000040000000000410000000004000000000043000000000400000000004100000000040000000000420000000004000000000041000000000400032453210600596543210006554632100065546320100625463210006554631020062546312000625463021002154362100065546210300625462130006254620310021542631000625461032002154163200021540632100255432106,
  0x32000000000320000000003200000000032000000000400000000004100000000040000000000430000000004000000000041000000000400062542631000000000040000000000410000000004000215432610000000000320000000003200000000032000000000320000000005000000000051000000000500000000005300000000050000000000510000000005000685423610000000000500000000005100000000050003145321060000000003200000000032000000000320000000003200000000040000000000410000000004000000000043000000000400000000004100000000040006845236100000000004000000000041000000000400031543210600000000032000000000320000000003200000000032005d3106542003831054620038301546200503541062005c6543210005a6543210005a6543201005e254310600391305462003a3105462003a3015462003b5432106,
  0x32000000000320000000003200000000032000000000410000000004100000000043000000000430000000004100000000041000000000500000000005200000000041000000000410000000005000000000054000000000320000000003200000000032000000000320000000005000385316420000000000500031354162000000000050000000000520000000005000000000052000000000500057531462000000000050002435412600000000003200000000032000000000320000000003200000000041000000000410000000004300000000043000000000410000000004100384206531003124506310000000004100000000041005742056310024245036100000000032000000000320000000003200000000032006665432100052531462000636452301005553412600066645230100636543210005242056310055425036100646543210003d5134260003d402536100475432106,
  0x32000000000320000000003200000000032000000000400000000004100000000040003d4356120000000000400000000004100000000040003d4256130000000000400000000004100000000040002f4532610000000000320000000003200000000032000000000320000000005100000000051006a6543210004d43561200000000005100000000051006a6542310004d4256130000000000510000000005100606543210002b453216000000000032000000000320000000003200000000032000000000400000000004100000000040002a4315620000000000400000000004100000000040002a42156300000000004000000000041000000000400027143260500000000032000000000320000000003200000000032003d1306425002a1340625004d310465200364315620003d1206435002a1240635004d210465300364215630002f103264500274132650002b103246500335432106,
  0x320000000003200000000032000000000320000000004000000000041000000000400000000005300000000040000000000410000000004000524526310000000000400000000004100000000040004854326100000000003200000000032000000000320000000003200000000051000000000510000000005300000000053000000000510000000005100644653210004c45263100000000005100000000051006a5643201002a543210600000000032000000000320000000003200000000032000000000400000000004100000000040005843516200000000004000000000041000000000400045452361000000000040000000000410000000004000565432160000000000320000000003200000000032000000000320052310645200481340652004531046520056134056200643614052006a1634025005f6543210004d4253160004c3106452002a1340526004d3014562002c5432106,
  0x32000000000320000000003200000000032000000000400000000004100000000040000000000430000000004000000000041000000000400000000005200000000040000000000410000000004000225432610000000000320000000003200000000032000000000320000000005000000000051000000000500067543621000000000050000000000510000000005000000000052000000000500000000005100000000050002045231060000000003200000000032000000000320000000003200000000040000000000410000000004000000000043000000000400000000004100000000040006745263100000000004000000000041000000000400020543210600000000032000000000320000000003200000000032005c56432100066534160200665340612004f3541026005c46523100066425160300664250613004f2451036005a31052460063315042600633051426004e5432106,
  0x320000000003200000000032000000000320000000004100000000041000000000430000000004300000000041000000000410000000005000000000054000000000410000000004100000000050000000000540000000003200000000032000000000320000000003200000000050003a53164200000000005000555341620000000000500063356142000000000050003c542361000000000050003d531462000000000050002e4532601000000000320000000003200000000032000000000320000000004100000000041000000000430000000004300000000041000000000410057420653100374250631000000000410000000004100374032651003024503610000000003200000000032000000000320000000003200635361402003d3514602003c4306521002e4350621005b6543210006a436502100454206531002a4250361006a456320100435314620002a403256100425432106,
  0x32000000000320000000003200000000032000000000400000000004100000000040005e3546102000000000400000000004100000000040005e25461030000000004000000000041000000000400053543261000000000032000000000320000000003200000000032000000000500000000005100000000050004c3541062000000000500000000005100000000050004c2541063000000000500000000005100000000050002f543210600000000032000000000320000000003200000000032000000000400000000004100000000040004c3451062000000000400000000004100000000040004c2451063000000000400000000004100000000040002f453210600000000032000000000320000000003200000000032005e3106542004c3105462004c3015462004b3541062005e2106543004c2105463004c2015463004b254106300531032654002f1032546002f013254600285432106,
  0x320000000003200000000032000000000320000000004000000000041000000000400000000005300000000040000000000410000000004000685426310000000000400000000004100000000040003445326100000000003200000000032000000000320000000003200000000050000000000510000000005000000000053000000000500000000005100000000050006954263100000000005000000000051000000000500037543210600000000032000000000320000000003200000000032000000000400000000004100000000040004f3451062000000000400000000004100000000040003e25410630000000004000000000041000000000400048543210600000000032000000000320000000003200000000032003913065420052310546200523015462004a3541062005a31062540064251406300642504163004c2541036005e3105642003d1305426003d031542600265432106,
  0x32000000000320000000003200000000032000000000410000000004100000000043000000000430000000004100000000041000000000500000000005200000000041000000000410000000005000204523610000000000320000000003200000000032000000000320000000005000000000051000000000500020351462000000000050000000000510000000005000000000052000000000500000000005100000000050002345231600000000003200000000032000000000320000000003200000000041000000000410000000004300000000043000000000410000000004100665462301004f54263100000000004100000000041005b5643210005854321600000000003200000000032000000000320000000003200665361402004f5316420005b563412000585341260005a46523100063452613000644526031003c524316000643516042003c5134260006a524063100405432106,
  0x320000000003200000000032000000000320000000004100000000041000000000430000000004300000000041000000000410000000005200000000052000000000410000000004100633651420004e543261000000000032000000000320000000003200000000032000000000510000000005100634652310004e5341620000000000510000000005100000000052000000000520000000005100000000051006a5246031004054321600000000003200000000032000000000320000000003200000000041000000000410000000004300000000043000000000410000000004100635643210004e42516300000000004100000000041006a4356021004045231600000000003200000000032000000000320000000003200635634120004e3152640006a34560120040351426000634625130004e2143650006a254601300402415360006a1536024004013254600060524603100445432160,
  0x30000000000310000000003000000000032000000000300000000003100000000030005954362100000000004000000000041000000000400000000004200000000040000000000410000000004000655432106000000000300000000003100000000030000000000320000000003000000000031000000000300065534210600000000050000000000510000000005000000000052000000000500000000005100000000050005d5432106000000000300000000003100000000030000000000320000000003000000000031000000000300065435210600000000040000000000410000000004000000000042000000000400000000004100000000040005d453210600000000030000000000310000000003000000000032000000000300000000003100000000030005d3542106005921065430065210543600652015436005d210543600651025436005d1205436005d021543600615432106,
  0x310000000003100000000032000000000320000000003100000000031000000000400054453621000000000040000000000410000000004000000000042000000000400000000004100000000040006845321600000000003100000000031000000000320000000003200000000031000000000310000000005000464532610000000000500000000005200000000050000000000520000000005000665142306000000000500052543210600000000031000000000310000000003200000000032000000000310000000003100000000040006843520610000000004000000000041000000000400000000004200000000040000000000410000000004000574532106000000000310000000003100000000032000000000320000000003100000000031006630425160052345201600542106453006821045630068201436500572104536004621046530052120453600520214356003f4532106,
  0x300000000003100000000030000000000320000000003000000000031000000000300065435621000000000040000000000410000000004000000000042000000000400000000004100000000040005443521600000000003000000000031000000000300000000003200000000030000000000310000000003000543452160000000000510000000005100000000052000000000520000000005100000000051005c5430621003945321060000000003000000000031000000000300000000003200000000030000000000310000000003000624352160000000000400000000004100000000040000000000420000000004000000000041000000000400038435210600000000030000000000310000000003000000000032000000000300000000003100000000030003834521060065210643500622104365005421043650038210435600541204365003812043560039201435600494352106,
  0x310000000003100000000032000000000320000000003100000000031000000000400046543621000000000040000000000420000000004000000000042000000000400000000005100000000040003e354602100000000031000000000310000000003200000000032000000000310000000003100000000050003e4536120000000000500000000005100000000050005b54231600000000005000000000051000000000500045543210600000000031000000000310000000003200000000032000000000310000000003100000000040003e54362100000000004000000000042000000000400000000004200000000040005b45132600000000004000454531206000000000310000000003100000000032000000000320000000003100000000031005b35042610045354021600462106543003e0216354003e120645300452105436003e2106543004512045360045021354600515432106,
  0x320000000003200000000032000000000320000000004100000000041000000000500043543621000000000041000000000410000000005000435426310000000000410000000004100000000050002b543261000000000032000000000320000000003200000000032000000000500043531642000000000050002b5341620000000000500043521643000000000050002b524163000000000050002b5132640000000000500029453260100000000032000000000320000000003200000000032000000000410000000004100434306521002b4350621000000000410000000004100434206531002b42506310000000004100000000041002b4032651002954326100000000003200000000032000000000320000000003200433106542002b3150642002b30416520029534162000432106543002b2150643002b204165300295241630002b1032654002951326400029403265100415432106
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
  0x1997654321001587065432101587165432000c17106543201587265431000c17206543100c17216543000237210654301587365421000c17306542100c17316542000237310654200c17326541000237320654100237321654000037321065401587465321000c17406532100c17416532000237410653200c17426531000237420653100237421653000037421065300c17436521000237430652100237431652000037431065200237432651000037432065100037432165000027432106501587564321000c17506432100c17516432000237510643200c17526431000237520643100237521643000037521064300c17536421000237530642100237531642000037531064200237532641000037532064100037532164000027532106400c17546321000237540632100237541632000037541063200237542631000037542063100037542163000027542106300237543621000037543062100037543162000027543106200037543261000027543206100027543216000017543210601587654321000c17605432100c17615432000237610543200c17625431000237620543100237621543000037621054300c17635421000237630542100237631542000037631054200237632541000037632054100037632154000027632105400c17645321000237640532100237641532000037641053200237642531000037642053100037642153000027642105300237643521000037643052100037643152000027643105200037643251000027643205100027643215000017643210500c176543210002376504321002376514320000376510432002376524310000376520431000376521430000276521043002376534210000376530421000376531420000276531042000376532410000276532041000276532140000176532104002376543210000376540321000376541320000276541032000376542310000276542031000276542130000176542103000376543210000276543021000276543120000176543102000276543210000176543201000176543210000076543210,
  0x65000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065017575643210016075604321016075614320015e75610432016075624310015e75620431015e75621430015d75621043016075634210015e75630421015e75631420015d75631042015e75632410015d75632041015d75632140015c75632104016075643210015e75640321015e75641320015d75641032015e75642310015d75642031015d75642130015c75642103015e75643210015d75643021015d75643120015c75643102015d75643210015c75643201015c75643210000264321075017576543210016076504321016076514320015e76510432016076524310015e76520431015e76521430015d76521043016076534210015e76530421015e76531420015d76531042015e76532410015d76532041015d76532140015c76532104016076543210015e76540321015e76541320015d76541032015e76542310015d76542031015d76542130015c76542103015e76543210015d76543021015d76543120015c76543102015d76543210015c76543201015c76543210000254321076013376543210010b76504321010b76514320010276510432010b76524310010276520431010276521430010176521043010b76534210010276530421010276531420010176531042010276532410010176532041010176532140010076532104010b76543210010276540321010276541320010176541032010276542310010176542031010176542130010076542103010276543210010176543021010176543120010076543102010176543210010076543201010076543210000167432105,
  0x64000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064019476543210019276540321019276541320019176541032019276542310019176542031019176542130015d63721054019276543210019176543021019176543120015d62731054019176543210015d61732054015d60732154000363210754017b76543210017976540321017976541320017876541032017976542310017876542031017876542130017776542103017976543210017876543021017876543120017776543102017876543210017776543201017776543210017676543210014776453210014676450321014676451320014576451032014676452310014576452031014576452130014476452103014676453210014576453021014576453120014476453102014576453210014476453201014476453210015c67532104014776543210014676540321014676541320014576541032014676542310014576542031014576542130014476542103014676543210014576543021014576543120014476543102014576543210014476543201014476543210015c67432105012c76543210012976540321012976541320012876541032012976542310012876542031012876542130010167321054012976543210012876543021012876543120010167231054012876543210010167132054010167032154000267321054,
  0x63000000000063000000000063000000000063000000000063000000000063000000000063000000000063000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000063000000000063000000000063000000000063000000000063000000000063000000000063000000000063000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000063000000000063000000000063000000000063000000000063000000000063000000000063000000000063000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000063000000000063000000000063000000000063000000000063000000000063000000000063000000000063019376543210019267210543019267201543015e62710543019267102543015e61720543015e60721543002362107543017f76543210017e76543021017e76543120017d76543102017e76543210017d76543201017d76543210017c76543210014a76354210014976354021014976354120014876354102014976354210014876354201014876354210017767542103014a76453210014976453021014976453120014876453102014976453210014876453201014876453210017767532104013076435210012f76435021012f76435120014567251043012f76435210014567152043014567052143015d67521043014a76543210014976543021014976543120014876543102014976543210014876543201014876543210017767432105013076534210012f76534021012f76534120014567241053012f76534210014567142053014567042153015d67421053013076543210012f76543021012f76543120014567231054012f76543210014567132054014567032154015d67321054012b76543210012967210543012967201543010267210543012967102543010267120543010267021543000367210543,
  0x6200000000006200000000006200000000006200000000006300000000006300000000006300000000006300000000006200000000006200000000006200000000006200000000006400000000006400000000006400000000006400000000006200000000006200000000006200000000006200000000006300000000006300000000006300000000006300000000006200000000006200000000006200000000006200000000006500000000006500000000006500000000006500000000006200000000006200000000006200000000006200000000006300000000006300000000006300000000006300000000006200000000006200000000006200000000006200000000006400000000006400000000006400000000006400000000006200000000006200000000006200000000006200000000006300000000006300000000006300000000006300000000006200000000006200000000006200000000006201946710543201606170543201606071543200c161075432018276543210018176543201018176543210018076543210014c76254310014b76254301014b76254310017d67543102014c76354210014b76354201014b76354210017d67542103013176325410014967154032014967054132017867541032014c76453210014b76453201014b76453210017d67532104013176425310014967153042014967053142017867531042013176435210014967152043014967052143017867521043013067105432014667150432014667051432015e67510432014c76543210014b76543201014b76543210017d67432105013176524310014967143052014967043152017867431052013176534210014967142053014967042153017867421053013067104532014667140532014667041532015e67410532013176543210014967132054014967032154017867321054013067103542014667130542014667031542015e67310542013067102543014667120543014667021543015e67210543012c67105432010b67105432010b67015432002367105432,
  0x61000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061000000000064000000000064000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061000000000065000000000065000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061000000000064000000000064000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061017560754321015860754321018476543210018376543210014d76154320018167543201014d76254310018167543102014c67054321017e67543021014d76354210018167542103014c67054231017e67542031014c67054132017e67541032014a67054321017967540321014d76453210018167532104014c67053241017e67532041014c67053142017e67531042014a67053421017967530421014c67052143017e67521043014a67052431017967520431014a67051432017967510432014767054321016067504321014d76543210018167432105014c67043251017e67432051014c67043152017e67431052014a67043521017967430521014c67042153017e67421053014a67042531017967420531014a67041532017967410532014767045321016067405321014c67032154017e67321054014a67032541017967320541014a67031542017967310542014767035421016067305421014a6702154301796721054301476702543101606720543101476701543201606710543201336705432100c167054321,
  0x60000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000064000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000065000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000064000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060019967543210018576543210018467543210018467543201018267543210018467543102018267543120018267543021017f67543210018467542103018267542130018267542031017f67542310018267541032017f67541320017f67540321017b67543210018467532104018267532140018267532041017f67532410018267531042017f67531420017f67530421017b67534210018267521043017f67521430017f67520431017b67524310017f67510432017b67514320017b67504321017567543210018467432105018267432150018267432051017f67432510018267431052017f67431520017f67430521017b67435210018267421053017f67421530017f67420531017b67425310017f67410532017b67415320017b67405321017567453210018267321054017f67321540017f67320541017b67325410017f67310542017b67315420017b67305421017567354210017f67210543017b67215430017b67205431017567254310017b67105432017567154320017567054321015867543210,
  0x54000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000065000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060017b64753210000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060017564573210000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054017376543210016d76540321016d76541320016876541032016d76542310016876542031016876542130016676542103016d76543210016876543021016876543120016676543102016876543210016676543201016676543210019465743210014376543210013a76540321013a76541320013676541032013a76542310013676542031013676542130013476542103013a76543210013676543021013676543120013476543102013676543210013476543201013476543210014764753210012676543210011a76540321011a76541320011876541032011a76542310011876542031011876542130011776542103011a76543210011876543021011876543120011776543102011876543210011776543201011776543210016064573210,
  0x54000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000063000000000063000000000063000000000063000000000063000000000063000000000063000000000063000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000065000000000063000000000063000000000063000000000063000000000063000000000063000000000063000000000063016657632104016f75634021016f75634120016e75634102016f75634210016e75634201016e75634210017764752103000000000063000000000063000000000063000000000063000000000063000000000063000000000063000000000063016975634210016575634021016575634120016475634102016575634210016475634201016475634210015d64521073000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054016667542103016f76543021016f76543120016e76543102016f76543210016e76543201016e76543210017753762104016976543210016576543021016576543120016476543102016576543210016476543201016476543210015d53621074013467452103013f76543021013f76543120013e76543102013f76543210013e76543201013e76543210013d76543210012575634210012475634021012475634120012375634102012475634210012375634201012375634210014464752103012576543210012476543021012476543120012376543102012476543210012376543201012376543210014453762104011976543210011676543021011676543120011576543102011676543210011576543201011576543210015c64572103,
  0x5400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000006300000000006300000000006300000000006300000000006300000000006300000000006300000000006301174763210500d37436502100d37436512001646572410300d37436521001646571420301646570421301446547210300000000006300000000006300000000006300000000006300000000006300000000006300000000006300000000006301175763210400d37536402100d37536412001646472510300d37536421001646471520301646470521301446457210300000000006300000000006300000000006300000000006300000000006300000000006300000000006300000000006300517354621000507354602100507354612001155763210400507354621001155763120401155763021401016542107300000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005401176754210300d37645302100d37645312001645372610400d37645321001645371620401645370621401445367210400517463521000507463502100507463512001156754210300507463521001156754120301156754021301015632107401176745210300d37654302100d37654312001644372610500d376543210016443716205016443706215014443672105005175634210005075634021005075634120011567452103005075634210011567451203011567450213010146321075005176543210005076543021005076543120011557362104005076543210011557361204011557360214010135421076003b76543210003876543021003876543120003776543102003876543210003776543201003776543210010065472103,
  0x5400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006300000000006000000000006100000000006000000000006200000000006000000000006100000000006001476547321000000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006300000000006000000000006100000000006000000000006200000000006000000000006100000000006001476457321000000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006300000000006000000000006100000000006000000000006200000000006000000000006100000000006001336547321000000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005401266754321000ca7645032100ca7645132000c57645103200ca7645231000c57645203100c57645213001256754321000ca7645321000c57645302100c57645312001256754231000c576453210012567541320012567540321012c6574321001266745321000ca7654032100ca7654132000c57654103200ca7654231000c57654203100c57654213001256745321000ca7654321000c57654302100c57654312001256745231000c576543210012567451320012567450321012c64753210005576543210003f76540321003f76541320003a76541032003f76542310003a76542031003a76542130005167543210003f76543210003a76543021003a76543120005167542310003a76543210005167541320005167540321010b65473210,
  0x54000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000062000000000062000000000062000000000062000000000063000000000063000000000063000000000063000000000062000000000062000000000062000000000062018c76453210016565714032016565704132014565471032000000000062000000000062000000000062000000000062000000000063000000000063000000000063000000000063000000000062000000000062000000000062000000000062018c7654321001656471503201656470513201456457103200000000006200000000006200000000006200000000006200000000006300000000006300000000006300000000006300000000006200000000006200000000006200000000006201887654321000506154703200506054713201026541073200000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005401186754103200d57645320100d57645321000d47645321000c77645231000c67645230100c67645231001236754310200c77645321000c67645320100c67645321001236754210300c37645321001166754103201166754013201286574103201186745103200d57654320100d57654321000d47654321000c77654231000c67654230100c67654231001236745310200c77654321000c67654320100c67654321001236745210300c376543210011667451032011667450132012864751032003a67541032005376543201005376543210005276543210003d76542310003c76542301003c76542310011556372104003d76543210003c76543201003c76543210011556273104003976543210003867541032003867540132010165471032,
  0x54000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061016965704321014665470321000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061016964705321014664570321000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061005160547321010b65407321000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054011a6754032100d67645321000c97645132000c87645132000c97645231000c87645231000c47645213001246754302100c97645321000c87645321000c47645312001246754203100c476453210012467541032011967540321012965740321011a6745032100d67654321000c97654132000c87654132000c97654231000c87654231000c47654213001246745302100c97654321000c87654321000c47654312001246745203100c476543210012467451032011967450321012964750321003f67540321005476543210003e76541320005367543201003e76542310005367543102003d67540321005067543021003e76543210005367542103003d67540231005067542031003d67540132005067541032003b67540321010265470321,
  0x54000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000062000000000062000000000062000000000062000000000063000000000063000000000063000000000063000000000062000000000062000000000062000000000062000000000065000000000065000000000065000000000065000000000062000000000062000000000062000000000062000000000063000000000063000000000063000000000063000000000062000000000062000000000062000000000062019676543210016f64715032016f64705132017864751032000000000062000000000062000000000062000000000062000000000063000000000063000000000063000000000063000000000062000000000062000000000062000000000062018c6745103200d36417503200d364075132015e64510732000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054016867541032017176543201017176543210017076543210016b76542310016a76542301016a76542310016e67543102016b76543210016a76543201016a76543210016e67542103016776543210016567541032016567540132019165741032013667451032014176543201014176543210014076543210013876542310013776542301013776542310013e67453102013876543210013776543201013776543210013e6745210301357654321001246471503201246470513201456475103200c56745103200c86745132000c86745032100d46745321000c46745103200c66745130200c66745031201645362710400c46745102300c66745120300c66745021301645263710400c367451032005064715032005064705132015d64571032,
  0x54000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061000000000065000000000065000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061016646703215017964750321000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061011746703215016064507321000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054016d67540321017276543210016c76541320017167543201016c76542310017167543102016b67540321016f67543021016c76543210017167542103016b67540231016f67542031016b67540132016f67541032016967540321019265740321013a67450321014276543210013976541320014167453201013976542310014167453102013867450321013f67453021013976543210014167452103013867450231013f67452031013867450132013f6745103201256470532101466475032100ca6745032100d66745321000c96745032100d56745320100c96745031200d56745310200c76745032100d36745302100c96745021300d56745210300c76745023100d36745203100c76745013200d367451032005164705321015e64570321,
  0x53000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000060000000000061000000000060000000000062000000000060000000000061000000000060017f65743210000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000064000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060017b65437210000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053015676543210015276543021015276543120013656271043015276543210013656172043013656072143014a6574321000f57654321000f37654302100f37654312000f17654310200f37654321000f17654320100f17654321000ef7654321000ad7653421000a57653402100a57653412000a27653410200a57653421000a27653420100a27653421001665647210300ad7654321000a57654302100a57654312000a27654310200a57654321000a27654320100a276543210016656372104008e76543210008676543021008676543120011856271043008676543210011856172043011856072143017965437210,
  0x5200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005200000000005400000000005400000000005400000000005400000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005201987654321001726571432001726570432101806574321000000000006200000000006200000000006200000000006200000000006300000000006300000000006300000000006300000000006200000000006200000000006200000000006200000000006400000000006400000000006400000000006400000000006200000000006200000000006200000000006200000000006300000000006300000000006300000000006300000000006200000000006200000000006200000000006201537564321000d66517432000d665074321017d6543210700000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005200000000005400000000005400000000005400000000005400000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005201537654321000d65617432000d656074321017d5643210700f97654321000f77654320100f77654321000f67654321000b37652431000af7652430100af7652431000ae7652431000b37653421000af7653420100af7653421000ae76534210009176532410008f76532401008f7653241001706547321000b37654321000af7654320100af7654321000ae76543210009176542310008f76542301008f76542310017065374210009176543210008f76543201008f76543210017065274310008776543210005465714320005465704321017c65432710,
  0x52000000000052000000000052000000000052000000000053000000000053000000000053000000000053000000000052000000000052000000000052000000000052000000000054000000000054000000000054000000000054000000000052000000000052000000000052000000000052000000000053000000000053000000000053000000000053000000000052000000000052000000000052000000000052000000000061000000000061016d56701432018165743201000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061000000000064000000000064000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061011a56701432017e6543207100000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005200000000005400000000005400000000005400000000005400000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005201547654321001426571432000ca56071432014b6574320100fb7654321000fa7654321000f87654321000f76754320100b67652431000b57652431000b17652431000b07652431000b67653421000b57653421000b17653421000b07653421000937653241000927653241000907653241001716547320100b67654321000b57654321000b17654321000b07654321000937654231000927654231000907654231001716537420100937654321000927654321000907654321001716527430100887654321000d665714320003f56701432017d65432701,
  0x5200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005200000000005400000000005400000000005400000000005400000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005200000000006000000000006100000000006001316532741000000000006000000000006100000000006000000000006400000000006000000000006100000000006000000000006400000000006000000000006100000000006000000000006400000000006000000000006100000000006000000000006400000000006000000000006100000000006001517564103200000000006000000000006100000000006001386537241000000000006000000000006100000000006001386527341000000000006000000000006100000000006001306532471000000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005200000000005400000000005400000000005400000000005400000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005201517654321001385617043201385607143201305610473200eb7654321000936753241000936753240100916753241000935761043200e97654230100e97654231000e67564102300935761042300e97654320100e97654321000e67564103200915761043200e67654320100e676543210016765473210009a76543210008075640132008075641032007c75641032008076542310007f76542301007f7654231000c456731042008076543210007f76543201007f7654321000c456721043007c7654321000c46571324000c465703241012f65324710,
  0x53000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000061000000000061000000000062000000000062000000000061000000000061000000000065000000000065000000000061000000000061000000000062000000000062000000000061000000000061016375621430016275621430000000000061000000000061000000000062000000000062000000000061000000000061016175621340016f64537021000000000061000000000061000000000062000000000062000000000061000000000061016175621430016f63547021000000000061000000000061000000000062000000000062000000000061000000000061018c65074321019265430721000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053016376543210016276543210016176543120016f52617043016176543210016f51627043018c56072143019256210743015267543021013c76543210012275612430012175612430012275621430012175621430011475621430011375621430012276534210012176534210011f76534120011e76534120011f76534210011e76534210011175621340016564537021012276543210012176543210011f76543120011e76543120011f76543210011e76543210011175621430016563547021011476543210011376543210011176543120016552617043011176543210016551627043018865704321019165437021,
  0x53000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000061000000000061000000000062000000000062000000000061000000000061016856702143017e65743021000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061000000000064000000000064000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061011856702143017965430721000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053015576543210013c6754321001226570243101416572430101226570143201416571430200c55607214301496574302100f36754302100f47654321000f27654312000b05672431000f27654321000b05671432000f07654321001624362175000ac7653421000925672143000a47653412000a37653412000a47653421000a37653421000a176534210016f6547302100ac7654321000925672134000a47654312000a37654312000a47654321000a37654321000a176543210016f65374021008d76543210008c7654321000857654312000d56572430100857654321000d565714302003a56702143017865437021,
  0x5300000000005300000000005300000000005300000000005300000000005300000000005300000000005300000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005300000000005300000000005300000000005300000000005300000000005300000000005300000000005300000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006500000000006000000000006100000000006000000000006200000000006000000000006100000000006000ef46375210000000000060000000000061000000000060000000000062000000000060000000000061000000000060016646532107000000000060000000000061000000000060000000000062000000000060000000000061000000000060016636542107000000000060000000000061000000000060000000000062000000000060000000000061000000000060019465437210000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053019857621043016367543210016367543201019665724310016367543102019665714320019665704321019365743210015667543210015567543210015567543201015157621043015567543102015157612043015157602143013b76543210015457621043012076534021012076534120011d76534102012076534210011d76534201011d76534210016964537210015457621034012076543021012076543120011d76543102012076543210011d76543201011d76543210016963547210015357621043011276543021011276543120018c65724310011276543210018c65714320018c65704321019265437210,
  0x53000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000062000000000062000000000062000000000062016365710432017165714302017165704312017d6574310200000000006200000000006200000000006200000000006200000000006300000000006300000000006300000000006300000000006200000000006200000000006200000000006200000000006400000000006400000000006400000000006400000000006200000000006200000000006200000000006200000000006300000000006300000000006300000000006300000000006200000000006200000000006200000000006201125671024300d56517430200d56507431201786543107200000000005300000000005300000000005300000000005300000000005300000000005300000000005300000000005300000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005300000000005300000000005300000000005300000000005300000000005300000000005300000000005301515672104301216571243001216570243101406572431001146571043200c85617243000c85607243101486574310200f16754310200b05762431000b05762430100ae5762431000f06754310200ee7654320100ee7654321001704362751000ab7653421000aa7653420100aa7653421000a97653421000e65674102300a07653420100a076534210016e6547310200ab7654321000aa7654320100aa7654321000a97654321000e65673102400a07654320100a076543210016e65374102007c56721043008b76543201008b7654321000d465724310008476543210005365714302005365704312017765437102,
  0x53000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000062000000000062000000000062000000000062016165710342016a65713402016a65703412014865374102000000000062000000000062000000000062000000000062000000000064000000000064000000000064000000000064000000000062000000000062000000000062000000000062000000000064000000000064000000000064000000000064000000000062000000000062000000000062000000000062011d57624103011e57624130011e57624031013e6537410200000000006200000000006200000000006200000000006201115671024300c66517340200c665073412014565341072000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053011d67534102011e67534120011e67534021013e5627410301116571034200c65617240300c65607241301455624107300a26753410200a36753412000a36753402100a96753421000a16753410200a06753410200a06753401200d44326751000a15762410300a05762410300a05762401300d44235761000e87654321000e77654320100e776543210016465473102009d76543210009c76543201009c76543210009b76543210008275642310008175642301008175642310012365374102008276543210008176543201008176543210012356274103007d76543210003c65713402003c65703412014465347102,
  0x53000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000060000000000061000000000060000000000062000000000060000000000061000000000060014a6537421000000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006400000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006400000000006000000000006100000000006000000000006200000000006000000000006100000000006001345673210400000000006000000000006100000000006000000000006200000000006000000000006100000000006001476534721000000000005300000000005300000000005300000000005300000000005300000000005300000000005300000000005300000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005300000000005300000000005300000000005300000000005300000000005300000000005300000000005301545672104301226753421001226753420101386572341001226753410201386571342001386570342101306573421000ad6753421000ac6753421000ac6753420100ab6753421000ac6753410200ab6753412000ab67534021013b3647521000ea7654321000905672140300905672041300a15672410300905671042300a15671420300a156704213016965473210009e76543210009976543021009976543120009d67534210009976543210009d67534120009d6753402101256537421000885672104300855672104300855672014300c76572341000855671024300c76571342000c765703421014665347210,
  0x52000000000052000000000052000000000052000000000053000000000053000000000053000000000053000000000052000000000052000000000052000000000052000000000054000000000054000000000054000000000054000000000052000000000052000000000052000000000052000000000053000000000053000000000053000000000053000000000052000000000052000000000052000000000052000000000060000000000061000000000060018265743210000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000064000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060017f65432710000000000052000000000052000000000052000000000052000000000053000000000053000000000053000000000053000000000052000000000052000000000052000000000052000000000054000000000054000000000054000000000054000000000052000000000052000000000052000000000052000000000053000000000053000000000053000000000053000000000052000000000052000000000052000000000052015656710432013a56170432013a56071432014c6574321000fc7654321000fb6754321000fb6754320100f96754321000b77652431000b27652430100b27652431000f15674310200b77653421000b27653420100b27653421000f15674210300eb6754321000a55671403200a55670413201685647103200b77654321000b27654320100b27654321000f15673210400eb6753421000a55671304200a55670314201685637104200eb6752431000a55671204300a556702143016856271043008e56710432011a56170432011a56071432017e65432710,
  0x5300000000005300000000005300000000005300000000005300000000005300000000005300000000005300000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005300000000005300000000005300000000005300000000005300000000005300000000005300000000005300ef47365210016265721430016265720431017065724310016265710432017065714320017065704321017c65743210000000000063000000000063000000000063000000000063000000000063000000000063000000000063000000000063000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000064000000000063000000000063000000000063000000000063000000000063000000000063000000000063000000000063013b5764321001135672143001135672043100d46527431001135671043200d46517432000d465074321017765432107000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053013b6754321001136572143001136572043100d45627431001136571043200d45617432000d45607432101775643210700ef67543210016243721650016243720651017043726510016243710652017043716520017043706521017c43765210013b3746521001133472165001133472065100d44327651001133471065200d44317652000d443076521017743652107013b4736521001134372165001134372065100d43427651001134371065200d43417652000d434076521017734652107008976543210008376543021008376543120005265724310008376543210005265714320005265704321017665437210,
  0x53000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000060000000000061000000000060000000000062000000000060000000000061000000000060013065437210000000000060000000000061000000000060000000000062000000000060000000000061000000000060013b56743210000000000060000000000061000000000060000000000062000000000060000000000061000000000060012564537210000000000060000000000061000000000060000000000062000000000060000000000061000000000060012563547210000000000060000000000061000000000060000000000062000000000060000000000061000000000060012c65437210000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053015356721043011467543210011467543201013565724310011467543102013565714320013565704321012b65743210008e67543210008d67543210008d67543201007c57621043008d67543102007c57612043007c57602143008967543210008857621043004f76534021004f76534120008267543210004f76534210008267543120008267543021011965473210008857621034004f76543021004f76543120008267534210004f7654321000826753412000826753402101196537421000875762104300845672104300845672014300c36572431000845671024300c36571432000c365704321012965437210,
  0x52000000000052000000000052000000000052000000000053000000000053000000000053000000000053000000000052000000000052000000000052000000000052000000000054000000000054000000000054000000000054000000000052000000000052000000000052000000000052000000000053000000000053000000000053000000000053000000000052000000000052000000000052000000000052000000000060000000000061000000000060014c65274310000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000064000000000060000000000061000000000060000000000064000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000063000000000060000000000061000000000060013656721043000000000060000000000061000000000060014a6524371000000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005200000000005400000000005400000000005400000000005400000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005201555671043201396571243001396570243101316572431000b76752431000b66752431000b66752430100b36752431000ed7654321000b15671430200b15670431200f05674310200a87653421000a67653420100a67653421000ab6572431000935671043200a45671403200a456704132016b6547231000a87654321000a67654320100a67654321000ab6572341000935671034200a45671304200a456703142016b65372410009a6752431000995671204300995670214300c556721043008d5671043200c96571243000c965702431014965243710,
  0x52000000000052000000000052000000000052000000000053000000000053000000000053000000000053000000000052000000000052000000000052000000000052000000000054000000000054000000000054000000000054000000000052000000000052000000000052000000000052000000000053000000000053000000000053000000000053000000000052000000000052000000000052000000000052000000000061000000000061016c65702431014b6527430100000000006100000000006100000000006300000000006300000000006100000000006100000000006300000000006300000000006100000000006100000000006400000000006400000000006100000000006100000000006400000000006400000000006100000000006100000000006300000000006300000000006100000000006100000000006300000000006300000000006100000000006101205670214301416527430100000000006100000000006100c96507243101496524307100000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005200000000005400000000005400000000005400000000005400000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005201206570124301415617430200c95607143201495614307200b26752430100b56752431000b16752430100af6752430100b15761430200af5761430200ec7654321000ee6574320100a66752430100a77653421000e95764130200aa6572430100e96754230100aa56714302009f76534210016a6547230100a66752340100a77654321000e95763140200aa6572340100e96753240100aa56713402009f76543210016a65372401008065720143008a76543210004f5670214300c856721430004f6570124300c865712430003e65702431014865243701,
  0x53000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000061000000000061000000000062000000000062000000000061000000000061016b65703421014965374021000000000061000000000061000000000062000000000062000000000061000000000061000000000064000000000064000000000061000000000061000000000062000000000062000000000061000000000061000000000064000000000064000000000061000000000061000000000062000000000062000000000061000000000061011d56703214013f6537402100000000006100000000006100000000006200000000006200000000006100000000006100c765073421014665340721000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053012067534021012167534210011f67534021013765723401011f6753401201376571340200c456072143012f6573402100a56753402100925762143000a46753402100aa6753420100a46753401200aa6753410200e657642103011334621750009057621403008f57621403009f5762410300a056724103009f5761420300a05671420300e867543021016565473021009967534021008a57621430007f57621403009c67534201007f57612403009c67534102008265730421012465374021004f67534021008b56721403007e7654312000c665723401007e7654321000c665713402003d65703421014565347021,
  0x53000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000054000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000053000000000061000000000061000000000062000000000062000000000061000000000061016765704321012f6543702100000000006100000000006100000000006200000000006200000000006100000000006101125762104301135762143000000000006100000000006100000000006200000000006200000000006100000000006101115762104301246453702100000000006100000000006100000000006200000000006200000000006100000000006101115762103401246354702100000000006100000000006100000000006200000000006200000000006100000000006100c36507432101296543072100000000005300000000005300000000005300000000005300000000005300000000005300000000005300000000005300000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005400000000005300000000005300000000005300000000005300000000005300000000005300000000005300000000005301126754302101136754321001116754302101245261704301116754301201245162704300c356072143012956210743008667543021008c67543210008567543021008b67543201008567543012008b67543102008467543021008367543021008557621043008b57621403007e67543021008167543201007e67543012008167543102007d67543021011665473021008557621034008b57621304007e67534021008167534201007e67534012008167534102007d67534021011665374021008457621043008357621043007d57621043011656271043007d57612043011656172043003965704321012865437021,
  0x43000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000050000000000051000000000050000000000052000000000050000000000051000000000050000000000054000000000050000000000051000000000050000000000052000000000050000000000051000000000050000000000063000000000050000000000051000000000050000000000052000000000050000000000051000000000050013a65430721000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000061000000000061000000000062000000000062000000000061000000000061018d7654321001555647321000000000006100000000006100000000006200000000006200000000006100000000006100000000006300000000006300000000006100000000006100000000006200000000006200000000006100000000006101897654321001396543021700000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005400000000005000000000005100000000005000000000005200000000005000000000005100000000005001526537402100000000005000000000005100000000005000000000005200000000005000000000005100000000005001366543702100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300d27654321000d17654321000ce7654312000cd7654312000ce7654321000cd7654321000cb76543210012065473021005e76543210005d76543210005a76543120005976543120005a76543210005976543210005776543210012256374210004b76543210004a76543210004576543120004476543120004576543210004476543210004176543210014156342170,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005400000000005000000000005100000000005000000000005200000000005000000000005100000000005000f56537421000000000005000000000005100000000005000000000005200000000005000000000005100000000005001736543721000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006400000000006000000000006100000000006000000000006200000000006000000000006100000000006000ad56374210000000000060000000000061000000000060000000000062000000000060000000000061000000000060016d5643721000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005400000000005000000000005100000000005000000000005200000000005000000000005100000000005000ad65374210000000000050000000000051000000000050000000000052000000000050000000000051000000000050016d6543721000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300e57654321000e27654302100e27654312000df7654310200e27654321000df7654320100df7654321001984652107300987654321000d26754321000d26754320100957654310200d26754310200957654320100957654321000ea65347210007b76543210007776543021007776543120007576543102007776543210007576543201007576543210017265432107,
  0x43000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000050000000000051000000000050000000000052000000000050000000000051000000000050000000000054000000000050000000000051000000000050000000000052000000000050000000000051000000000050000000000063000000000050000000000051000000000050000000000052000000000050000000000051000000000050014365437210000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000060000000000061000000000060000000000062000000000060000000000061000000000060015656473210000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060013a56347210000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000050000000000051000000000050000000000052000000000050000000000051000000000050000000000054000000000050000000000051000000000050000000000052000000000050000000000051000000000050015665374210000000000050000000000051000000000050000000000052000000000050000000000051000000000050013a65437210000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043009867543210005e57634210005e57634201005875634102005e57634102005875634201005875634210015446521037009857634210005e67543210005e67543201005876543102005e67543102005876543201005876543210015435621047004c76543210004676543021004676543120004276543102004676543210004276543201004276543210014265432107,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005400000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000006300000000005000000000005100000000005000000000005200000000005000000000005100000000005001366543107200000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006200000000006200000000006200000000006200583752610400593752614000593752604101514652107300000000006200000000006200000000006200000000006200000000006300000000006300000000006300000000006300000000006200000000006200000000006200000000006200573752610400567352640100567352641001385634721000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005400000000005000000000005100000000005000000000005200000000005000000000005100000000005001363526107400000000005000000000005100000000005000000000005200000000005000000000005100000000005001346543710200000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300956754310200d07654320100d07654321000cf76543210004973526410004873526401004873526410011d65473102005867543102005967543120005967543021015123541076005767543102005676543201005676543210013853627410004976543210004876543201004876543210011d35276104004376543210004076543201004076543210013f56342710,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005400000000005000000000005100000000005000000000005200000000005000000000005100000000005000f165374102000000000050000000000051000000000050000000000052000000000050000000000051000000000050016865431072000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000062000000000062000000000062000000000062000000000064000000000064000000000064000000000064000000000062000000000062000000000062000000000062018d6754310200593651724000593650724100ab56374210000000000062000000000062000000000062000000000062018b76543210004436517240004436507241016b5643721000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005400000000005000000000005100000000005000000000005200000000005000000000005100000000005000a26537410200000000005000000000005100000000005000000000005200000000005000000000005100000000005001666543710200000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300df6754310200e37654320100e37654321001634251076300e07654321000de7654320100de7654321001965462731000586573410200cd6754312000cd6754302100cf6754321000cb6754310200486351740200486350741200a135624107007976543210007876543201007876543210016142510763007676543210007476543201007476543210016f56432710,
  0x5100000000005100000000005200000000005200000000005100000000005100000000005300000000005300000000005100000000005100000000005200000000005200000000005100000000005100000000005400000000005400000000005100000000005100000000005200000000005200000000005100000000005100000000005300000000005300000000005100000000005100000000005200000000005200000000005100000000005101736570432101836574321000000000006100000000006100000000006200000000006200000000006100000000006100000000006300000000006300000000006100000000006100000000006200000000006200000000006100000000006100000000006400000000006400000000006100000000006100000000006200000000006200000000006100000000006100000000006300000000006300000000006100000000006100000000006200000000006200000000006100000000006101265670432101816543210700000000005100000000005100000000005200000000005200000000005100000000005100000000005300000000005300000000005100000000005100000000005200000000005200000000005100000000005100000000005400000000005400000000005100000000005100000000005200000000005200000000005100000000005100000000005300000000005300000000005100000000005100000000005200000000005200000000005100000000005101266570432101815643210700fe7654321000fd7654321000b87651432000fa6574321000b87652431000fa6574312000ed6574302100f46574321000b87653421000fa6574213000ed6574203100f46574231000ed6574103200f46574132000ea6574032101726547321000b87654321000fa6573214000ed6573204100f46573241000ed6573104200f46573142000ea6573042101726537421000ed6572104300f46572143000ea6572043101726527431000ea65710432017265174320005565704321018065432170,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100000000006400000000006400000000005100000000005100000000005200000000005200000000005100000000005100e05367042100923652174000000000005100000000005100000000005200000000005200000000005100000000005101977654321000d665347210000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000061000000000061000000000062000000000062000000000061000000000061000000000064000000000064000000000061000000000061000000000062000000000062000000000061000000000061007653670421008c56374210000000000061000000000061000000000062000000000062000000000061000000000061018a7654321000d565342107000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000051000000000051000000000052000000000052000000000051000000000051015b76543210012156437210000000000051000000000051000000000052000000000052000000000051000000000051015076543210008a36521740000000000051000000000051000000000052000000000052000000000051000000000051014e7654321000c86534721000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300dd7654321000af4215760300db7654312000aa4215670300db7654321000aa4125670300d876543210011356473210004a56734210007376543210006e76543120006d76543120006e76543210006d76543210006876543210008b36521407006476543210008f4217560300617654312000a04215670300617654321000a041256703005f7654321000d465342170,
  0x43000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000051000000000051000000000052000000000052000000000051000000000051000000000060000000000065000000000051000000000051000000000052000000000052000000000051000000000051000000000060000000000065000000000051000000000051000000000052000000000052000000000051000000000051000000000060000000000065000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000060019767543210000000000060019076534120000000000060019076534210000000000060011146521073000000000060019767534210000000000060019076543120000000000060019076543210000000000060011136521074000000000060018f76543210000000000060018e76543120000000000060018e7654321000000000006001886543217000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100a14506721300c75406372100000000005100000000005100000000005200000000005200000000005100000000005100a13506721400c753064721000000000051000000000051000000000052000000000052000000000051000000000051003a05432176005150436721000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043004135706214014e67543210010d76534120010c76534120010d76534210010c7653421000825047362100c354067321004145706213014e67534210010d76543120010c76543120010d76543210010c7654321000825037462100c353067421010576543210005f45760213010476543120010376543120010476543210010376543210003d50437621005050436721,
  0x43000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000051000000000051000000000052000000000052000000000051000000000051002972134650008f46521703000000000051000000000051000000000052000000000052000000000051000000000051002972143650008f36521704000000000051000000000051000000000052000000000052000000000051000000000051018f6754321000546543721000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006100000000006100000000006200000000006200000000006100000000006100d846570213008b4652170300000000006100000000006100000000006200000000006200000000006100000000006100d836570214008b36521704000000000061000000000061000000000062000000000062000000000061000000000061005f4657021300536543210700000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100d845670213008b4562170300000000005100000000005100000000005200000000005200000000005100000000005100d835670214008b35621704000000000051000000000051000000000052000000000052000000000051000000000051005f45670213005356432107000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043002976534210008f4216570300d842170653008b4216570300d841270653008b41265703002776534210008346521073002976543210008f3216570400d832170654008b3216570400d831270654008b31265704002776543210008336521074018f27143650005421437650005f42170653005321436507005f41270653005312436507000776543210005265432170,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100000000006000e85647302100000000005100000000005100000000005200000000005200000000005100000000005100000000006000e856374021000000000051000000000051000000000052000000000052000000000051000000000051000000000060003d56430721000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000060018a67543210000000000060002473506124000000000060002473506214000000000060007d56473021000000000060018a67534210000000000060002474506123000000000060002474506213000000000060007d56374021000000000060005f4756021300000000006000062164307500000000006000061264307500000000006000396543217000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100e854076321003d5460372100000000005100000000005100000000005200000000005200000000005100000000005100e853076421003d53604721000000000051000000000051000000000052000000000052000000000051000000000051003d50436721003b56430721000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043018a47506213005f67543210002476534120000673560124002476534210000673560214007d54076321003954607321018a37506214005f67534210002476543120000674560123002476543210000674560213007d53076421003953607421005f47506213000767543210000676543120000576543120000676543210000576543210003950437621003856430721,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100000000006000000000006400000000005100000000005100000000005200000000005200000000005100000000005100000000006000a45634702100000000005100000000005100000000005200000000005200000000005100000000005100000000006000c96534172000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006000000000006200000000006000000000006200000000006000000000006400000000006000000000006400000000006000000000006200000000006000000000006200000000006000483162570400000000006000855637402100000000006000000000006200000000006000000000006200000000006000403567120400000000006000c765341270000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000051000000000051000000000052000000000052000000000051000000000051015a76543210011f56437021000000000051000000000051000000000052000000000052000000000051000000000051014f76543210007f36521704000000000051000000000051000000000052000000000052000000000051000000000051010d6753412000c46534712000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300dc7654321000db6754312000644205176301902641537000da7654321000d97654321000d776543210011156473021004556734021006e67534120007276543210007176543210006c76543210006b76543210006776543210007e5634702100637654321000d842160753006156743021006276543210006076543210010c5467102300246753412000c665341270,
  0x43000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000051000000000051000000000052000000000052000000000051000000000051000000000060009f46527103000000000051000000000051000000000052000000000052000000000051000000000051000000000060009f36527104000000000051000000000051000000000052000000000052000000000051000000000051000000000060003e65431720000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000060000000000062000000000060000000000062000000000060007116425730000000000060007e56473021000000000060000000000062000000000060000000000062000000000060007116325740000000000060007e56374021000000000060000000000062000000000060000000000062000000000060010457643021000000000060003d65431270000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000051000000000051000000000052000000000052000000000051000000000051007105426731007e65473120000000000051000000000051000000000052000000000052000000000051000000000051007105326741007e65374120000000000051000000000051000000000052000000000052000000000051000000000051010467543120003d56430271000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043002876534210006167543120006157643021002421406375006067543120002675634201002676534210007d46521073002876543210006167534120006157634021002421306475006067534120002675643201002676543210007d36521074000976543210005f42160753005f42051763010316243750000876543210000657643021000667543120003c65431270,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100000000006400000000006400000000005100000000005100000000005200000000005200000000005100000000005100784275160300aa5634720100000000005100000000005100000000005200000000005200000000005100000000005101906753412000c865341720000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000062000000000062000000000062000000000062000000000064000000000064000000000064000000000064000000000062000000000062000000000062000000000062004842715603006d2741536000d736570214008b5637420100000000006200000000006200000000006200000000006200712741563000707245163000246350712400c66534120700000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005101597654321001375462370100000000005100000000005100000000005200000000005200000000005100000000005100d935670241009c56347201000000000051000000000051000000000052000000000052000000000051000000000051010c6753412001245643207100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300785674320100aa4215760301902741536000c82415376000d967543120009c42157603010c27415360012442516073004856734201006d67534120007167534210007076543210006b67534120006a7654321000263650721400815634720100d712470635008b4217560300242140736500c624153607002665734102008142157603000663570124012356432701,
  0x5000000000005100000000005000000000005200000000005000000000005100000000005000000000005300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005400000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005300000000005000000000005100000000005000000000005200000000005000000000005100000000005001856574321000000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006300000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006400000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006300000000006000000000006100000000006000000000006200000000006000000000006100000000006001846543210700000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005400000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005300000000005000000000005100000000005000000000005200000000005000000000005100000000005001845643210700ff7654321000ba7650432100ba7651432000fc6574321000ba7652431000fc6574312000fc6574302100f56574321000ba7653421000fc6574213000fc6574203100f56574231000fc6574103200f56574132000f56574032101736547321000ba7654321000fc6573214000fc6573204100f56573241000fc6573104200f56573142000f56573042101736537421000fc6572104300f56572143000f56572043101736527431000f565710432017365174320017365074321018365432107,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100000000006000000000006400000000005100000000005100000000005200000000005200000000005100000000005100000000006000000000006500000000005100000000005100000000005200000000005200000000005100000000005100000000006000000000006500000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006000000000006400000000006000000000006400000000006000000000006400000000006000000000006400000000006000e054760321000000000060007832651704000000000060007831652704000000000060011236521074000000000060002962134750000000000060007432651704000000000060007431652704000000000060018c6534217000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100f045076213016b5460372100000000005100000000005100000000005200000000005200000000005100000000005100cf04573621011d3560421700000000005100000000005100000000005200000000005200000000005100000000005100a145076213016954603721000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043018b56743021015b67543210015a67543210015967543210015a6754312001596754312000e604562137016754607321005745706213015067534210014f6753421000d945760231014f6753412000d945760132012d76543210011136521047012a7654321000d84576021300710542763100620542763100710541763200620541763200e854067321016554603721,
  0x43000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000051000000000051000000000052000000000052000000000051000000000051000000000060009046521703000000000051000000000051000000000052000000000052000000000051000000000051000000000060009036521704000000000051000000000051000000000052000000000052000000000051000000000051000000000060003f56430721000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000060000000000061000000000060000000000062000000000060000000000061000000000060008546521073000000000060000000000061000000000060000000000062000000000060000000000061000000000060008536521074000000000060000000000061000000000060000000000062000000000060000000000061000000000060003a56437021000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000051000000000051000000000052000000000052000000000051000000000051012a67543210004f56437021000000000051000000000051000000000052000000000052000000000051000000000051012a67534210004f56347021000000000051000000000051000000000052000000000052000000000051000000000051010567543210003e65437210000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043002a7653421000646754321000636754321000d71246073500636754312000d721460735006846507213008446521073002a7654321000646753421000636753421000d71236074500636753412000d721360745006836507214008436521074000a76543210018f26143750000967543210018e16243750000967543120018e26143750005f46507213005365432170,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005400000000005000000000005100000000005000000000005200000000005000000000005100000000005000a265347102000000000050000000000051000000000050000000000052000000000050000000000051000000000050011865431072000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000062000000000062000000000062000000000062004235762104004437526140004437526041011d65437102000000000062000000000062000000000062000000000062018967543102005663517402005663507412009d5637421000000000006200000000006200000000006200000000006200413752610400403752610400403752601400c75634721000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005400000000005000000000005100000000005000000000005200000000005000000000005100000000005001183526107400000000005000000000005100000000005000000000005200000000005000000000005100000000005001176543710200000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300756754310200c27654320100c276543210016142510673019745726103007467543102007467543012018c54627310004267543102004467543120004467543021011d3526710400416754310200406754310200406754301200c753627410019725743106007437526104007437526014018c52347610018a4572610300357654320100357654321000d356342710,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005400000000005000000000005100000000005000000000005200000000005000000000005100000000005000f365374021000000000050000000000051000000000050000000000052000000000050000000000051000000000050016d6543072100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006100000000006100000000006200000000006200000000006100000000006100000000006400000000006400000000006100000000006100000000006200000000006200000000006100000000006100583650721400ac56374210000000000061000000000061000000000062000000000062000000000061000000000061004235670214016c5643721000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005400000000005000000000005100000000005000000000005200000000005000000000005100000000005000a56537402100000000005000000000005100000000005000000000005200000000005000000000005100000000005001686543702100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300e26754302100e47654321000e17654312000e36754320100e17654321000e36754310200e067543021016356473210005e5673421000d16754321000ce6754302100d06754320100ce6754301200d067543102004963507421009035621407007a7654321000dd5674321000dc5674320100c26754320100dc5674310200c267543102019745607213017156432170,
  0x51000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051000000000054000000000054000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051000000000060018465743210000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000064000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060018265432170000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051000000000054000000000054000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051014365704321014d6574321000ba5760432100fe6754321000b97651432000fb6574321000b97652431000fb6574312000b75670432100f35674302100b97653421000fb6574213000b75670423100f35674203100b75670413200f35674103200ad56704321016d5647032100b97654321000fb6573214000b75670324100f35673204100b75670314200f35673104200ad56703421016d5637042100b75670214300f35672104300ad56702431016d5627043100ad56701432016d56170432012656074321018165432170,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100743275160400a04562710300000000005100000000005100000000005200000000005200000000005100000000005100744275160300a035627104000000000051000000000051000000000052000000000052000000000051000000000051018e67543120005356437201000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000062000000000062000000000062000000000062004035762104007061452730010c24715063008156473201000000000062000000000062000000000062000000000062004045762103007061352740010c23715064008156374201000000000062000000000062000000000062000000000062010456743012018676543210000621743065003c5643720100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100620542673100c65462370100000000005100000000005100000000005200000000005200000000005100000000005100620532674100c65362470100000000005100000000005100000000005200000000005200000000005100000000005101036754312000505643207100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300743572610400a04215760300626754321000c624153706010c5476201300814125670300257653421001164526107300744572610300a03215760400626753421000c623154706010c53762014008131256704002576543210011635261074018e17243650005321437506010317243650005021435076000656743012003c21437506000567543120011545261703,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005400000000005000000000005100000000005000000000005200000000005000000000005100000000005000ad65347210000000000050000000000051000000000050000000000052000000000050000000000051000000000050012665437210000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000060000000000061000000000060000000000062000000000060000000000061000000000060015446521073000000000060000000000061000000000060000000000062000000000060000000000061000000000060009e5637421000000000006000000000006100000000006000000000006200000000006000000000006100000000006000ca56347210000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000050000000000051000000000050000000000052000000000050000000000051000000000050000000000054000000000050000000000051000000000050000000000052000000000050000000000051000000000050008e65374210000000000050000000000051000000000050000000000052000000000050000000000051000000000050011a65437210000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043007b67543210007a67543210007a67543201007967543210007a67543102007967543120007967543021015346521073004c67543210004b67543210004b67543201004967543210004b67543102004967543120004967543021008835621047003676543210002a56734210002a56734201019725643107002a5673410201971564320701970564321700d656342107,
  0x51000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051000000000054000000000054000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051000000000060014d65174320000000000060000000000062000000000060000000000062000000000060000000000063000000000060000000000063000000000060000000000062000000000060000000000062000000000060000000000064000000000060000000000064000000000060000000000062000000000060000000000062000000000060000000000063000000000060000000000063000000000060000000000062000000000060000000000062000000000060013a56710432000000000060014c65143270000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051000000000054000000000054000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051013a65701432014c5604327100b96751432000b86751432000b85760432100f86574321000b47652431000b66571432000b65670432100f26574312000b47653421000b66571423000b65670423100f26574213000a86571403200ac6571432000ac56704321016c6547132000b47654321000b66571324000b65670324100f26573214000a86571304200ac6571342000ac56703421016c6537142000a86571204300ac6571243000ac56702431016c65271430009e6571043200ca5671043200ca65701432014b65143270,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100000000006000000000006400000000005100000000005100000000005200000000005200000000005100000000005100000000006000e63657210400000000005100000000005100000000005200000000005200000000005100000000005100000000006000c46534217000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006000000000006400000000006000000000006400000000006000000000006400000000006000000000006400000000006000765476032100000000006000d74756021300000000006000d74756012300000000006000845637402100000000006000d847560213000000000060010c24615073000000000060010c1462507300000000006000c36534217000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100e60457213600c445062173000000000051000000000051000000000052000000000052000000000051000000000051012d6753421000825364072100000000005100000000005100000000005200000000005200000000005100000000005100825046372101195643072100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300765674302100d86754321000d767543210010c2641537000d767543120010c1642537000845407632100c345062173004356734021006867534210006767534210002647506213006767534120002647506123006676543210007d56347021006847506213002767534210002667534210002567534210002667534120002567534120007d54067321011656430721,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100000000006000000000006400000000005100000000005100000000005200000000005200000000005100000000005100000000006000a556347021000000000051000000000051000000000052000000000052000000000051000000000051000000000060011a56430721000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000064000000000060000000000061000000000060000000000062000000000060000000000061000000000060008656374021000000000060000000000061000000000060000000000062000000000060000000000061000000000060011856437021000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000051000000000051000000000052000000000052000000000051000000000051018b5764302101205643702100000000005100000000005100000000005200000000005200000000005100000000005100573560721400995634702100000000005100000000005100000000005200000000005200000000005100000000005100413560721400c96534721000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300775764302100dd6754321000dc6754321000785764320100dc67543120007857643102007657643021011256473021004657643021004a57643210004557643021004857643201004557643012004857643102004357643021008536521047002a67534210002967534210002867534210007435627104002867534120007435617204018a4650721300d565342170,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100000000006000fb6547321000000000005100000000005100000000005200000000005200000000005100000000005100000000005300000000005300000000005100000000005100000000005200000000005200000000005100000000005100000000006000f35643207100000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006000000000006100000000006000b25647320100000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006300000000006000000000006100000000006000000000006200000000006000000000006100000000006000f156432701000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000051000000000051005e5460732100b66547321000000000005100000000005100000000005200000000005200000000005100000000005100000000005300000000005300000000005100000000005100000000005200000000005200000000005100000000005100464657013200f26543271000000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200c07654321000d154617320004b5460732100b14651320700337654321000e21326047500307654321000df1326074500217654231000e121360754001e7654231000e35463720100217654321000e131260754001e7654321000e35462730100177654321000dd65417320002a6547032100b046513207,
  0x4100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000005000b85641732000000000005000000000005200000000005000000000005200000000005000000000005300000000005000000000005300000000005000000000005200000000005000000000005200000000005000000000006100000000005000b65641327000000000004100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100d26547032100ed64532071000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061004b4567032100b15641327000000000004100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000005000b654613270000000000050000000000052000000000050000000000052000000000050000000000053000000000050000000000053000000000050000000000052000000000050000000000052000000000050005d6457132000000000005000b356413270000000000041000000000041000000000042000000000042000000000041000000000041000000000043000000000043000000000041000000000041000000000042000000000042000000000041000000000041004b6547032100b154613270003176543210007b13250764002f76543210007713250764002076542310007a1235064700170321645700dd32150647002076543210007a1325064700170231645700dd2315064700167654321000157654321000137654321000af56413270,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100000000006000f86547321000000000005100000000005100000000005200000000005200000000005100000000005100000000005300000000005300000000005100000000005100000000005200000000005200000000005100000000005100000000006000f26543217000000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006000d14567132000000000006000b156473201000000000060000000000062000000000060000000000062000000000060000000000063000000000060000000000063000000000060000000000062000000000060000000000062000000000060004a4567132000000000006000f05643270100000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100d14657032100b165473210000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051004a4657032100f06543271000000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200be7654321000bd7564320100bd7654321000ec65432710003067543210007713260475007703251476007513260745001f7654231000dc3216057400dc3205167400c221360574001f7654321000dc2316057400dc2305167400c23126057400147654321000646541732000645640732100ee65432170,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100000000005400000000005400000000005100000000005100000000005200000000005200000000005100000000005100df3657021400f46537421000000000005100000000005100000000005200000000005200000000005100000000005100753657021401726543721000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006100000000006100000000006200000000006200000000006100000000006100000000006400000000006400000000006100000000006100000000006200000000006200000000006100000000006100795367042100923652147000000000006100000000006100000000006200000000006200000000006100000000006101974657021301716543210700000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100000000005400000000005400000000005100000000005100000000005200000000005200000000005100000000005100796357042100923562147000000000005100000000005100000000005200000000005200000000005100000000005101974567021301715643210700000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300e46574321000f74217650300dd4217065300b01427653000dd4127065300b024176530002942107653016265473210005d65734210009776543210009676543120007342173650009676543210007341273650009476543210008f3652140700153675214000af4217650300644217065300ee4216570300644127065300ee41265703018f64570213017065432170,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100000000006000000000006500000000005100000000005100000000005300000000005300000000005100000000005100000000005300000000005300000000005100000000005100000000006000000000006200000000005100000000005100000000006000000000006500000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006000cd14653270000000000060012046513072000000000060000000000062000000000060000000000062000000000060004a13624750000000000060004413624750000000000060000000000062000000000060000000000062000000000060004813624507000000000060011d4651370200000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100cd04562371012045602173000000000051000000000051000000000053000000000053000000000051000000000051000000000053000000000053000000000051000000000051004a02534761004402534761000000000051000000000051004802534617011d45602713000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042013276543210014f54671203014f64570312011f46513027011076543210010f75642301010f76543210015b63251740010a75642301006e63142750010975642301015954637201010a76543210010976543210006e52043761015964527310010776543210007136124570007125034671011e46513027,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100000000006000b15642730100000000005100000000005100000000005300000000005300000000005100000000005100000000005300000000005300000000005100000000005100000000006000000000006200000000005100000000005100000000006000a45642307100000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006000d04567130200000000006000905647230100000000006000000000006200000000006000000000006200000000006000000000006300000000006000000000006300000000006000000000006200000000006000000000006200000000006000484567130200000000006000a15642370100000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005101577654321000e946531702000000000051000000000051000000000053000000000053000000000051000000000051000000000053000000000053000000000051000000000051010f67543210015a32560714000000000051000000000051006e5640723100e646537102000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042010a6475130200bb76543210007264570312009f56423701001e5764230100dc32160754002a32015764019763251740002c76543210007612360475002832015674007412360475001c7654321000da3216075400632305167401903621574000127654321000d72316057400615640723100a056423071,
  0x4100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000005000a854617032000000000050000000000052000000000050000000000052000000000050000000000053000000000050000000000053000000000050000000000052000000000050000000000052000000000050000000000061000000000050009a56413270000000000041000000000041000000000042000000000042000000000041000000000041000000000043000000000043000000000041000000000041000000000042000000000042000000000041000000000041000000000060009a4650327100000000006000000000006100000000006000be65473210000000000060000000000061000000000060018776542310000000000060000000000061000000000060018776543210000000000060000000000061000000000060008054617032000000000041000000000041000000000042000000000042000000000041000000000041000000000043000000000043000000000041000000000041000000000042000000000042000000000041000000000041000000000050009e54610732000000000050000000000052000000000050000000000052000000000050000000000053000000000050000000000053000000000050000000000052000000000050000000000052000000000050005764571320000000000050009945601732000000000041000000000041000000000042000000000042000000000041000000000041000000000043000000000043000000000041000000000041000000000042000000000042000000000041000000000041005765470321009954610732002013025746001667543210001667453201001465473210000f76542310001c54671302001c4567031200da54637102000f76543210001c54671203001c4567021300da54627103000d76543210015015406327015004516327008a65432107,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100e15467023100b55642731000000000005100000000005100000000005300000000005300000000005100000000005100000000005300000000005300000000005100000000005100000000006200000000006200000000005100000000005100dc6547032100924657132000000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006100000000006100dc6457031200925647231000000000006100000000006100000000006200000000006200000000006100000000006100000000006300000000006300000000006100000000006100000000006200000000006200000000006100000000006100286540732100a356423710000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000051000000000051001d7321654000a765473210000000000051000000000051000000000053000000000053000000000051000000000051000000000053000000000053000000000051000000000051010f6574230100bc7645312000000000005100000000005100636547032100aa56423107000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042010f6475130200bc7654321000636457031200aa4651320700e12137056400b52315764000dc3217065400921327465000dc3127064500922317564000283210765400a323156740001d7654321000a73217654000633217065400aa2315640700633127064500aa1324650700096547032100a956423170,
  0x43000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000052000000000052000000000052000000000052000000000054000000000054000000000054000000000054000000000052000000000052000000000052000000000052000000000061000000000061000000000063000000000063000000000052000000000052000000000052000000000052000000000061000000000061004405634271014165437201000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000061000000000061000000000062000000000062000000000061000000000061004404625371014164527301000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061004005634217013f6543207100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005200000000005200000000005200000000005200000000005400000000005400000000005400000000005400000000005200000000005200000000005200000000005200cd4675213000bc27463150015a35670214012153612740000000000052000000000052000000000052000000000052014f5673410200cc76452310010d5360712401376543720100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300cd5674312000bc37562140015a24670315012142613750014f4672510300cc76543210010d4260713501376452730100d065734201007332154760005c76543210005b7654321000bb27463150006d46725130007146725301011e5637412000bb37562140006d56734120007156734201011e46275130006756734102007032154670010453670124013e65432701,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005200000000005200000000005200000000005200000000006100000000006100353276150400e76547320100000000005200000000005200000000005200000000005200000000006100000000006100354276150300e765374201000000000052000000000052000000000052000000000052000000000061000000000061010326743051003c6543270100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006100000000006100355376140200e764275301000000000061000000000061010336752041003c6452370100000000006100000000006100355476130200e763275401000000000061000000000061010346752031003c63524701000000000061000000000061010356743021003c6243570100000000006100000000006100051574306200386543207100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005200000000005200000000005200000000005200356375240100e754176302010335761042003c5461370200000000005200000000005200000000005200000000005200356475230100e753176402010345761032003c53614702000000000052000000000052000000000052000000000052010365743012003c5143670200052674305100385643107200000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300356574320100e742176503010354761023003c42615703010364752013003c4152670300053675204100384652107300356573420100e732176504010353761024003c32615704010363752014003c31526704000546752031003836521074010362743015003c21436705000556743021003826431075000565743012003815432076000476543210003765432701,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005200000000005200000000005200000000005200000000005400000000005400000000005400000000005400000000005200000000005200000000005200000000005200000000006100000000006100000000006500000000006500000000005200000000005200000000005200000000005200000000006100000000006100000000006500000000006500000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006100000000006100c25376140200ee64275301000000000061000000000061019576543210016a64523701000000000061000000000061004415734260005b26437510000000000061000000000061015964752301011e3652417000000000006100000000006101905673402100a04627510300000000006100000000006100621574360201656452307100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005200000000005200000000005200000000005200000000005400000000005400000000005400000000005400000000005200000000005200000000005200000000005200de6475230100a33516724000741357042600d55316740200000000005200000000005200000000005200000000005200743157062400d55134760200353157062400d353164072000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043004435716240005b2461753001905471602300a064275301015946752103011e1543726000623576140201654652107300566472530100cc67452310010d53716024007042673510011c76543210009c53176402010c3650724100c653167402010d5173402600706247153000245371602400e764257301010c1450726300c651347602010336570241016464523701,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100000000006000ec65473210000000000051000000000051000000000053000000000053000000000051000000000051000000000053000000000053000000000051000000000051000000000060005c65427310000000000051000000000051000000000060009f46573102000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000060005c64517320000000000060009f5647320100000000006000000000006300000000006000000000006300000000006000000000006300000000006000000000006300000000006001095674231000000000006000714657231000000000006000715647132000000000006000e865432170000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000051000000000051005c54607321009f6547321000000000005100000000005100000000005300000000005300000000005100000000005100000000005300000000005300000000005100000000005101096574230100714567230100000000005100000000005100716547032100e85643207100000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004201096475130200715467130200716457031200e846531072002d76543210002832106754002832015764018a63251740002831024765018a63142750018a53042761003521360574001a7654321000602316057400602305167400243120674500601304267500243210675400243201576400e765432170,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005200000000005200000000005200000000005200000000005400000000005400000000005400000000005400000000005200000000005200000000005200000000005200000000006300000000006300000000006300000000006300000000005200000000005200000000005200000000005200cf24763510005b27436510005b2743650101406543721000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006200000000006200000000006200000000006200cf35762410005b37526410005b37526401014064527310000000000062000000000062000000000062000000000062000000000063000000000063000000000063000000000063000000000062000000000062000000000062000000000062012d56734102007032754610007032754601013e6543210700000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005200000000005200000000005200000000005200000000005400000000005400000000005400000000005400000000005200000000005200000000005200000000005200cf46752310005b47625310005b47625301014053627410000000000052000000000052000000000052000000000052012d65743102007042763510007042763501013e5634210700000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300cf56743210005b57634210005b57634201014042637510012d64752103007053762410007053762401013e4625310700cf65734210005b67543210005b67543201014032547610012d53762104007064752310007064752301013e35264107012d42763105007065743210007065743201013e24365107006665743102018663571420018663570421013d65432710,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100000000006000a656427301000000000051000000000051000000000053000000000053000000000051000000000051000000000053000000000053000000000051000000000051000000000060000000000062000000000051000000000051000000000060009956423071000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000060000000000061000000000060009946513072000000000060000000000061000000000060000000000062000000000060000000000061000000000060005654673201000000000060000000000061000000000060000000000062000000000060000000000061000000000060009d65432170000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000051000000000051018706543721008054620173000000000051000000000051000000000053000000000053000000000051000000000051000000000053000000000053000000000051000000000051010a67543210014f25634107000000000051000000000051006c65470321007f46517302000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042010a67453120014f14635207006c64570312007f56427301001f32106754001d67543210001c67543210015063251740001c67453120015063142750001a67543210011c6534271000143210765400da2136054700125647203100d94652713000124657103200d956417230006056407231009c65432170,
  0x4100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000005000b46542731000000000005000000000005200000000005000000000005200000000005000000000005300000000005000000000005300000000005000000000005200000000005000000000005200000000005000000000006100000000005000a86542317000000000004100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000006000a864523071000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000063000000000060000000000061000000000060005a5467213000000000006000000000006100000000006000a65641327000000000004100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000005000a854613072000000000050000000000052000000000050000000000052000000000050000000000053000000000050000000000053000000000050000000000052000000000050000000000052000000000050005a6457123000000000005000a665423170000000000041000000000041000000000042000000000042000000000041000000000041000000000043000000000043000000000041000000000041000000000042000000000042000000000041000000000041005a6547023100a664523071002e76543210002067542310002067452301001f65472310002057461302001f56471320001f46570321002b76543210001b76543210000f47650321000f57641320001d23106547000f67542310001d13205647001d0321465700a765423107,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005200000000005200000000005200000000005200000000005400000000005400000000005400000000005400000000005200000000005200000000005200000000005200000000006100000000006100000000006300000000006300000000005200000000005200000000005200000000005200000000006100000000006100000000006500000000006500000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006100000000006100e35376140200b02643751000000000006100000000006100c24267051301716452730100000000006100000000006100000000006300000000006300000000006100000000006100000000006300000000006300000000006100000000006100784267051300a346275130000000000061000000000061007404652317016f6452307100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005200000000005200000000005200000000005200000000005400000000005400000000005400000000005400000000005200000000005200000000005200000000005200e36475230100b01534762000c23157062401715361740200000000005200000000005200000000005200000000005200783157062400a335176240007403561427016f5361407200000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300593571624000bc1537426001277563412000aa64275301015a46752103005b35716420019045607132016a6452730100594672513000bc26473150015a35761204005b4672531001277654321000aa53176402019036507241016a53617402011b76543210006d2641735000d73576120400a02643510700d74675210300a015346207018e36570241016e64523701,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000006400000000005000000000005100000000005000000000005200000000005000000000005100000000005000ac5634721000000000005000000000005100000000005000000000005200000000005000000000005100000000005000ca6534072100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006100000000006100000000006200000000006200000000006100000000006100000000006400000000006400000000006100000000006100000000006200000000006200000000006100000000006100cb35670214008d5637421000000000006100000000006100000000006200000000006200000000006100000000006100413567021400c96534021700000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005001225643721000000000005000000000005100000000005000000000005200000000005000000000005100000000005000996537402100000000005000000000005100000000005000000000005200000000005000000000005100000000005000c565347021000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043007a56743210001537562140001d42105763012756472310001d41205763012756471320015045607213011456473210004b5673421000bd47562103006f7654312000bb45762130006f7654321000bb45761230006976543210004f65374021001337652104006456743210006356743201019062534017006356743102019061534027014e4560721300c865340217,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100e24657013200fa6547321000000000005100000000005100000000005200000000005200000000005100000000005100000000005300000000005300000000005100000000005100000000005200000000005200000000005100000000005100774657013200f465432710000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000061000000000061007a5467032100b556473210000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061002a6540732100b046513270000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000051000000000051007a6457032100b565473210000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051002a5640732100b04561327000000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200bf7654321000974651732000130645321700af4651320700e21327046500fa3217654000771327046500f432165740007a2137065400b523176540002a3210765400b013246570007a3127065400b532176540002a2310765400b01234657000130312654700af13246507000a6547032100ae46513270,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006000000000006100000000006000000000006500000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005200000000006000000000006100000000006000000000006500000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006000000000006100000000006001515467103200000000006000000000006100000000006000b36324751000000000006000000000006100000000006000ab6324571000000000006000000000006100000000006000ab62345710000000000060000000000061000000000060013b46532710000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042017476543210007941560732007940561732015364573210000000000052000000000052000000000052000000000052000000000053000000000053000000000053000000000053000000000052000000000052000000000052000000000052015f76543210007641560732007640561732011245610732000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000d32761054015064571320015064570321011445610327010e76543210009663271450009663270451009163274510010876542310006e63271450006e6327045100e623651074010876543210006e62371450006e6237045100e63265107401067654321000d81546032700d805461327011345610327,
  0x42000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000060000000000061000000000060009165432710000000000052000000000052000000000052000000000052000000000053000000000053000000000053000000000053000000000052000000000052000000000052000000000052000000000060000000000061000000000060007c45671032000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000060000000000061000000000060007c54671032000000000060000000000061000000000060009163254710000000000060000000000061000000000060007c23671054000000000060000000000061000000000060007c32671054000000000060000000000061000000000060008965432710000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042015f54761032009465471320009465470321008765473210000000000052000000000052000000000052000000000052000000000053000000000053000000000053000000000053000000000052000000000052000000000052000000000052010667543210006865471320006865470321008465432710000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042010667453210006864571320006864570321008464532710015f32761054009463271540009463270541008763275410010667325410006863271540006863270541008463254710010667235410006862371540006862370541008462354710000c76543210002765471320002765470321008365432710,
  0x42000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000051000000000051000000000060009365432710000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051000000000060008d65432710000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000060000000000061000000000060008054670132000000000060000000000061000000000060009663251470000000000060000000000061000000000060011b65342710000000000060000000000061000000000060011b65243710000000000060000000000061000000000060007c45617032000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000051000000000051004940516732008865473210000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051004346570132008565432710000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042010854760132012a41560327006964570321004f5460173200176754321000130312754600146754321000946325174000107654231000633126054700126574320100d74563710200107654321000632136054700126574230100d74562710301064510763200d865417320006805416327008b65432170,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100000000006000e946571302000000000051000000000051000000000053000000000053000000000051000000000051000000000053000000000053000000000051000000000051000000000060000000000062000000000051000000000051000000000060007f4657130200000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006000bb36147250000000000060004f46513072000000000060000000000062000000000060000000000062000000000060006e63142570000000000060010d32615074000000000060000000000062000000000060000000000062000000000060006b5647123000000000006000826453127000000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100bb25047361004f45602173000000000051000000000051000000000053000000000053000000000051000000000051000000000053000000000053000000000051000000000051006e52043671010d23506174000000000051000000000051006b65470321008254620371000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042010767453120006754671203006764570312007e64531720002c32107654006332160754006323051764014e63251740001267453120006863142750006023051764010c25306741001257462031006032160754006852043761010c36215740000e76543210002654671203002664570312008164531270,
  0x43000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000051000000000051000000000052000000000052000000000051000000000051000000000054000000000054000000000051000000000051000000000052000000000052000000000051000000000051000000000063000000000063000000000051000000000051000000000052000000000052000000000051000000000051004206543217014265437210000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000061000000000061000000000062000000000062000000000061000000000061018b54670321013c65473210000000000061000000000061000000000062000000000062000000000061000000000061000000000063000000000063000000000061000000000061000000000062000000000062000000000061000000000061004105634217014165432107000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000051000000000051000000000052000000000052000000000051000000000051000000000054000000000054000000000051000000000051000000000052000000000052000000000051000000000051018b63570421013c5637421000000000005100000000005100000000005200000000005200000000005100000000005100410654321701415634210700000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300d15674321000976754321001574675210300bc3576214001574675120300bc35761240012a6457021301216547321000d16573421000975763421001573576210400bc4675213001573576120400bc46751230012a5367021401215637421000bd46752103007365743210007265743201005b12436570007265743102005b21436570010564570213014065432170,
  0x42000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000051000000000051000000000060000000000064000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051000000000060015565432710000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000060000000000061000000000060000000000064000000000060000000000061000000000060005d32615740000000000060000000000061000000000060005923615740000000000060000000000061000000000060005932615740000000000060000000000061000000000060015145617032000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000051000000000051005804516327015465473210000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051005704516327012254601327000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042010e45107632018b5146073200cb0546132701205460173200c06754321000bf6754321000be67543210009663251740006576542310010f54671302010a54670312015a45637102006576543210010f54671203010a54670213015a45627103010854670132015b65417320012a56407321012154601327,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006000000000006100000000006000000000006400000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005200000000006000000000006100000000006000000000006500000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006000000000006100000000006000000000006400000000006000000000006100000000006000f96327541000000000006000000000006100000000006000f13625410700000000006000000000006100000000006000f12635410700000000006000000000006100000000006000ef36254710000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042017a7654321000df1546032700df0546132701986547321000000000005200000000005200000000005200000000005200000000005300000000005300000000005300000000005300000000005200000000005200000000005200000000005201746754321000e04156073200e04056173201635461032700000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004201746745321000e05146073200e050461732016345610327012e76543210005d32617540005d3260754100b363275410010e67325410004a23617540004a2360754100f036254107010e67235410004a32617540004a3260754100f026354107015f54671032002963271540002963270541016254610327,
  0x42000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000051000000000051002b0654732100a76543721000000000005100000000005100000000005300000000005300000000005100000000005100000000005300000000005300000000005100000000005100000000006200000000006200000000005100000000005100da65470321008a4657132000000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006100000000006100da64570312008a5647231000000000006100000000006100000000006200000000006200000000006100000000006101095764231000cc56437210000000000061000000000061000000000062000000000062000000000061000000000061006056470231009c6543210700000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100da54670213008a6547321000000000005100000000005100000000005300000000005300000000005100000000005100000000005300000000005300000000005100000000005101096754321000cc65427310000000000051000000000051006065470321009c5642310700000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004201096745312000cc64517320006064570312009c46513207002b0321765400a73216754000da32170654008a1327465000da31270645008a23175640006023170564009c3216540700da21370546008a32176540006032170654009c23156407006031270645009c13246507000865470321009b65432170,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100000000006000b66542731000000000005100000000005100000000005200000000005200000000005100000000005100000000005300000000005300000000005100000000005100000000005200000000005200000000005100000000005100000000006000ac6542371000000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006000000000006100000000006000a65647320100000000006000000000006100000000006000000000006300000000006000000000006100000000006000000000006300000000006000000000006100000000006000594567213000000000006000000000006100000000006000ab6542317000000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100ce4657013200936547231000000000005100000000005100000000005200000000005200000000005100000000005100000000005300000000005300000000005100000000005100000000005200000000005200000000005100000000005100454657013200a465423710000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042006567542310015714653207006f6457023100e956437201002167542310007a21360754001f6754231000792136057400172310765400dc31260547002c65743201007821360574000f54760132001d65742310001c6574230101276524371000106754231000db6541723000635640732100aa65423170,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000ea6547321000000000005000000000005100000000005000000000005200000000005000000000005100000000005000ea65374210000000000050000000000051000000000050000000000052000000000050000000000051000000000050005565437210000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000060000000000061000000000060000000000062000000000060000000000061000000000060008846521073000000000060000000000061000000000060000000000062000000000060000000000061000000000060008836521074000000000060000000000061000000000060000000000062000000000060000000000061000000000060003f56437210000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000050000000000051000000000050000000000052000000000050000000000051000000000050008845621073000000000050000000000051000000000050000000000052000000000050000000000051000000000050008835621074000000000050000000000051000000000050000000000052000000000050000000000051000000000050003f65437210000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043003665743210001336752104001336752014009446527103001336751024009446517203009446507213008746521073003665734210001346752103001346752013009436527104001346751023009436517204009436507214008736521074000b76543210000a65743210000a65743201018f62543107000a65743102018f61543207018f60543217005465432107,
  0x4100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000005000b95641732000000000005000000000005200000000005000000000005200000000005000000000005300000000005000000000005300000000005000000000005200000000005000000000005200000000005000000000006100000000005000b75641327000000000004100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000006000b74650327100000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006300000000006000000000006100000000006000000000006200000000006000000000006100000000006000b25641327000000000004100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000005000b465473210000000000050000000000052000000000050000000000052000000000050000000000053000000000050000000000053000000000050000000000052000000000050000000000052000000000050005e6457132000000000005000b656413207000000000041000000000041000000000042000000000042000000000041000000000041000000000043000000000043000000000041000000000041000000000042000000000042000000000041000000000041005e6547032100b646503217003276543210003167543210003167453201003056473210002e6754321000215647132000214657032100e154637120002e6754231000215647123000214657023100e154627130002013025647007a54617320007a4560732100b556413207,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100000000005400000000005400000000005100000000005100000000005200000000005200000000005100000000005100000000006000f265374120000000000051000000000051000000000052000000000052000000000051000000000051000000000060016c6543172000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006000000000006200000000006000000000006200000000006000000000006400000000006000000000006400000000006000000000006200000000006000000000006200000000006000cd3567124000000000006000a456374021000000000060000000000062000000000060000000000062000000000060004435671240000000000060016b6543127000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100000000005400000000005400000000005100000000005100000000005200000000005200000000005100000000005100cd3657024100a465374120000000000051000000000051000000000052000000000052000000000051000000000051004436570241016b5643027100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300e16574312000dd4216075300dd4205176300c221460537002b37654210007812460537007802451637016165473120005a65734120015747652103015747562013005c6573421001873765241000bb1635427000bb05364271009f36524107001d4210765300db6574312000db5674302101956452713000da65743102019054671023019064570123016a65431270,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000006400000000005000000000005100000000005000000000005200000000005000000000005100000000005000ab5634721000000000005000000000005100000000005000000000005200000000005000000000005100000000005000c56534107200000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006200000000006200000000006200000000006200000000006400000000006400000000006400000000006400000000006200000000006200000000006200000000006200cb45762103011b57643210011b57643201007c36521074000000000062000000000062000000000062000000000062012a56743102010d61534027010d6053412700c465341027000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000050000000000051000000000050000000000052000000000050000000000051000000000050013854623710000000000050000000000051000000000050000000000052000000000050000000000051000000000050009d56347210000000000050000000000051000000000050000000000052000000000050000000000051000000000050012556432710000000000043000000000043000000000043000000000043000000000043000000000043000000000043000000000043007956743210012757462310012757462301011442510763015045726103011c57462310011c5746230101355462731000495673421000bb3567214000bb35672041012d42573106006967534102006b45726130006b4572603100825634721000944752610300d71245063700d702451637011142510763006845726103010c61534027010c60534127012456432710,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005100000000005100000000006000b25642730100000000005100000000005100000000005300000000005300000000005100000000005100000000005300000000005300000000005100000000005100000000006000000000006200000000005100000000005100000000006000a55642307100000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006000000000006100000000006000a54651307200000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006300000000006000000000006100000000006000000000006200000000006000000000006100000000006000a256423701000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000051000000000051005a5460723100a65642370100000000005100000000005100000000005300000000005300000000005100000000005100000000005300000000005300000000005100000000005101106754321000cd4562713000000000005100000000005100454560713200a45642301700000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004201106745312000cd5461723000455460723100a44651302700302310765400e121360574001e5674230100e021360574001e4675130200e012360475002d6754321000de54637201001f32107654002b03216754002c32106754007854627301002c3120674500784561730200286547032100a356423017,
  0x4300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100000000005400000000005400000000005100000000005100000000005200000000005200000000005100000000005100000000006000000000006300000000005100000000005100000000005200000000005200000000005100000000005100000000006001396543172000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000006000000000006200000000006000000000006200000000006000591462537000000000006001226451273000000000006000000000006200000000006000000000006200000000006000000000006300000000006000000000006300000000006000000000006200000000006000000000006200000000006000564162570300000000006001386543127000000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000005100000000005100000000005200000000005200000000005100000000005100000000005400000000005400000000005100000000005100000000005200000000005200000000005100000000005100590352647101225360274100000000005100000000005100000000005200000000005200000000005100000000005100563052671401385634027100000000004300000000004300000000004300000000004300000000004300000000004300000000004300000000004300ce56743021009667543120015746572013015a24651307018736751420011b65471320014f46507213011f6547312000ce65734120015735672104009657634021015a23560417018745760321014f35617204011b56370421011f56374021006f65743120006e65743120006e56734021015924651307006c65743102010d53671024010d64570123013765431270,
  0x4000000000004100000000004000000000004200000000004000000000004100000000004000000000004300000000004000000000004100000000004000000000004200000000004000000000004100000000004000ff6547321000000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005300000000005000000000005100000000005000000000005200000000005000000000005100000000005000ba4657321000000000004000000000004100000000004000000000004200000000004000000000004100000000004000000000004300000000004000000000004100000000004000000000004200000000004000000000004100000000004000ba5647321000000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006300000000006000000000006100000000006000000000006200000000006000000000006100000000006000fe6543210700000000004000000000004100000000004000000000004200000000004000000000004100000000004000000000004300000000004000000000004100000000004000000000004200000000004000000000004100000000004000ba6547321000000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005300000000005000000000005100000000005000000000005200000000005000000000005100000000005000fe5643210700000000004000000000004100000000004000000000004200000000004000000000004100000000004000000000004300000000004000000000004100000000004000000000004200000000004000000000004100000000004000fe4653210700347654321000227654032100227654132000197654103200227654231000197654203100197654213000e56543721000227654321000197654302100197654312000e56542731000197654321000e56541732000e56540732100fd65432107,
  0x3200000000003200000000003200000000003200000000004000000000004100000000004000000000004300000000004000000000004100000000004000000000006200000000004000000000004100000000004000d25643271000000000003200000000003200000000003200000000003200000000005000000000005100000000005000000000005300000000005000000000005100000000005000000000006200000000005000000000005100000000005000ce4653271000000000003200000000003200000000003200000000003200000000004000000000004100000000004000000000004300000000004000000000004100000000004000000000006200000000004000000000004100000000004000ce5643271000000000003200000000003200000000003200000000003200000000006100000000006100c063015472010e3610547200000000006100000000006100000000006200000000006200000000006100000000006100be6301547200966543201700000000003200000000003200000000003200000000003200000000004000000000004100000000004000000000004300000000004000000000004100000000004000d25241673000000000004000000000004100000000004000956543270100000000003200000000003200000000003200000000003200000000005000000000005100000000005000000000005300000000005000000000005100000000005000ce4251673000000000005000000000005100000000005000d04653217000000000003200000000003200000000003200000000003200000000004000000000004100000000004000000000004300000000004000000000004100000000004000ce5241673000000000004000000000004100000000004000d056432170000000000032000000000032000000000032000000000032004c03162754004603162754004b01326547004a0132654700c021035476010e1230547600be21035476009625416037004b03162547004a0316254700bd63015472007331062547,
  0x32000000000032000000000032000000000032000000000041000000000041000000000043000000000043000000000041000000000041000000000050000000000054000000000041000000000041000000000050000000000054000000000032000000000032000000000032000000000032000000000050000000000061000000000050005a5361427000000000005000000000006100000000005000000000006200000000005000000000006100000000005000573561470200000000003200000000003200000000003200000000003200000000004100000000004100000000004300000000004300000000004100000000004100000000006000000000006200000000004100000000004100000000006001895462371000000000003200000000003200000000003200000000003200000000006000000000006100000000006000575361472000000000006000000000006100000000006000000000006200000000006000000000006100000000006000565361427000000000003200000000003200000000003200000000003200000000004100000000004100000000004300000000004300000000004100000000004100000000005000000000005400000000004100000000004100000000005000000000005400000000003200000000003200000000003200000000003200000000005000be65317420000000000050018716537420000000000050004d76345012000000000050013265423710000000000050010a51632407000000000050014f46523071000000000032000000000032000000000032000000000032000000000041000000000041000000000043000000000043000000000041000000000041005a20416573005702416735000000000041000000000041005720416753005620416573000000000032000000000032000000000032000000000032004d76543210010a31650427013264307521014f4630527100be42017653010a21405637018714207653014f64250371010a01423657010951632407014f6403257100cc56341207,
  0x32000000000032000000000032000000000032000000000040000000000041000000000040000000000043000000000040000000000041000000000040000000000062000000000040000000000041000000000040009865432710000000000032000000000032000000000032000000000032000000000050000000000051000000000050000000000053000000000050000000000051000000000050000000000062000000000050000000000051000000000050005e54623107000000000032000000000032000000000032000000000032000000000040000000000041000000000040000000000043000000000040000000000041000000000040000000000062000000000040000000000041000000000040005e45623107000000000032000000000032000000000032000000000032000000000060000000000061000000000060012e63541072000000000060000000000061000000000060000000000062000000000060000000000061000000000060005d5462310700000000003200000000003200000000003200000000003200000000004000000000004100000000004000000000004300000000004000000000004100000000004000117310625400000000004000000000004100000000004000d25643210700000000003200000000003200000000003200000000003200000000005000000000005100000000005000000000005300000000005000000000005100000000005000c02546103700000000005000000000005100000000005000d14653210700000000003200000000003200000000003200000000003200000000004000000000004100000000004000000000004300000000004000000000004100000000004000c02456103700000000004000000000004100000000004000d156432107000000000032000000000032000000000032000000000032009831062754005e10326547005e01326547005d1032654700117654321000c02103546700c02013546700bf2546103700d21306254700d10316254700d113062547009765432107,
  0x4100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000006000fe6547321000000000005100000000005100000000005200000000005200000000005100000000005100000000005300000000005300000000005100000000005100000000005200000000005200000000005100000000005100000000006000fb6543217000000000004100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000006000fb6453217000000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006300000000006000000000006100000000006000000000006200000000006000000000006100000000006000f96543217000000000004100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100986547032100b865473210000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051004c4657032100f865432170000000000041000000000041000000000042000000000042000000000041000000000041000000000043000000000043000000000041000000000041000000000042000000000042000000000041000000000041004c5647032100f86453217000190321547600e53216075400316574321000e21326075400316574312000e22316075400187654213000e45463721000316574213000e23216075400187654312000e45462731000187654321000e45461732000365460732100f765432170,
  0x4100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000006000ed5467302100000000005100000000005100000000005200000000005200000000005100000000005100000000005300000000005300000000005100000000005100000000005200000000005200000000005100000000005100000000006000936542137000000000004100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000006000936452137000000000006000000000006300000000006000000000006300000000006000000000006300000000006000000000006300000000006000bf6547213000000000006000966542713000000000006000966541723000000000006000916542137000000000004100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100956547021300ea54630721000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051004946570321009065421370000000000041000000000041000000000042000000000042000000000041000000000041000000000043000000000043000000000041000000000041000000000042000000000042000000000041000000000041004956470321009064521370001867542130003621360754001703215476002a32106547001703125476002a31206547015f54307621002932106547001665742130001302315476001403215476006423160547001403125476006413260547009405436217008f65421370,
  0x32000000000032000000000032000000000032000000000040000000000041000000000040000000000053000000000040000000000041000000000040000000000062000000000040000000000041000000000040006f65432170000000000032000000000032000000000032000000000032000000000051000000000051000000000053000000000053000000000051000000000051000000000060000000000062000000000051000000000051000000000060006c65432107000000000032000000000032000000000032000000000032000000000040000000000041000000000040006f43651270000000000040000000000041000000000040000000000062000000000040000000000041000000000040006956423701000000000032000000000032000000000032000000000032000000000060006f61340572000000000060006943651720000000000060000000000062000000000060000000000062000000000060006c61340527000000000060006b56423017000000000032000000000032000000000032000000000032000000000040000000000041000000000040000000000053000000000040000000000041000000000040006f42560371000000000040000000000041000000000040006965432710000000000032000000000032000000000032000000000032000000000051000000000051000000000053000000000053000000000051000000000051006f50241673006942560731000000000051000000000051006c50241637006b65432107000000000032000000000032000000000032000000000032000000000040000000000041000000000040006c43651207000000000040000000000041000000000040006c42560317000000000040000000000041000000000040006b34615027000000000032000000000032000000000032000000000032006f30162475006961340752006c30162457006b43651207006f21053476006c21053467006950241763006b42560317006930162745006b61340527006b50241637006a65432107,
  0x32000000000032000000000032000000000032000000000040000000000041000000000040000000000065000000000040000000000041000000000040000000000065000000000040000000000041000000000040000000000065000000000032000000000032000000000032000000000032000000000051000000000051000000000060000000000065000000000051000000000051000000000060000000000065000000000051000000000051000000000060000000000065000000000032000000000032000000000032000000000032000000000040000000000041000000000040007246351720000000000040000000000041000000000040007246251730000000000040000000000041000000000040010545632701000000000032000000000032000000000032000000000032000000000060007261340725000000000060006746351720000000000060007261240735000000000060006746251730000000000060010564132750000000000060010445632701000000000032000000000032000000000032000000000032000000000040000000000041000000000040007245360721000000000040000000000041000000000040007245260731000000000040000000000041000000000040010546532710000000000032000000000032000000000032000000000032000000000051000000000051007250341726006745360721000000000051000000000051007250241736006745260731000000000051000000000051010554032761010446532710000000000032000000000032000000000032000000000032000000000040000000000041000000000040006764315720000000000040000000000041000000000040006764215730000000000040000000000041000000000040010461432705000000000032000000000032000000000032000000000032007210365724006701356724006710365724006664315720007210265734006701256734006710265734006664215730010516032745010405132746010416032745018665432107,
  0x4100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100e56547032100fd65473210000000000051000000000051000000000052000000000052000000000051000000000051000000000053000000000053000000000051000000000051000000000052000000000052000000000051000000000051007b4657032100fa65432170000000000041000000000041000000000042000000000042000000000041000000000041000000000043000000000043000000000041000000000041000000000042000000000042000000000041000000000041007b5647032100fa6453217000000000006100000000006100000000006200000000006200000000006100000000006100000000006300000000006300000000006100000000006100000000006200000000006200000000006100000000006100365467032100f765432107000000000041000000000041000000000042000000000042000000000041000000000041000000000043000000000043000000000041000000000041000000000042000000000042000000000041000000000041007b6547032100fa5463217000000000005100000000005100000000005200000000005200000000005100000000005100000000005300000000005300000000005100000000005100000000005200000000005200000000005100000000005100366457032100f75643210700000000004100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100366547032100f74653210700e53217065400fd32176540007b1327065400fa32165470007b2317065400fa3126547000362137065400f732165407007b3217065400fa2136547000363127065400f72316540700363217065400f713265407000b6547032100f665432170,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005000000000005100000000005000fc6547321000000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005300000000005000000000005100000000005000000000005200000000005000000000005100000000005000f56543271000000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006000000000006100000000006000b75647321000000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006300000000006000000000006100000000006000000000006200000000006000000000006100000000006000f35643271000000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005000000000005100000000005000b76547321000000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005300000000005000000000005100000000005000000000005200000000005000000000005100000000005000f36543271000000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200113210746500d26451732000d26450732100ed65432710001947651032003365743210003365743201017a6532741000313120657400302310657400302301657400df4653710200312130657400303210657400303201657400df46527103002f3120657400774651703200774650713200f465432107,
  0x3200000000003200000000003200000000003200000000004100000000004100000000004300000000004300000000004100000000004100000000005000000000005200000000004100000000004100000000005000000000005400000000003200000000003200000000003200000000003200000000005000000000006100000000005000d13654172000000000005000000000005200000000005000000000005200000000005000000000006100000000005000cd36541720000000000032000000000032000000000032000000000032000000000041000000000041000000000043000000000043000000000041000000000041000000000062000000000062000000000041000000000041011046205731018b62450371000000000032000000000032000000000032000000000032000000000061000000000061004d35167024015746532701000000000061000000000061000000000062000000000062000000000061000000000061010a42607513015a2465017300000000003200000000003200000000003200000000003200000000004100000000004100000000004300000000004300000000004100000000004100000000005000000000005200000000004100000000004100000000005000000000005400000000003200000000003200000000003200000000003200000000005000d13152674000000000005000d03654120700000000005000000000005200000000005000000000005200000000005000cd3152674000000000005000cf36541270000000000032000000000032000000000032000000000032000000000041000000000041000000000043000000000043000000000041000000000041004604261375004204261735000000000041000000000041004502416357004402416357000000000032000000000032000000000032000000000032004d47625031015721534706004e76543210005c53614270011024107563018b14250376004504261357004404261357010a24107563015a42150673007242061573005b35614207,
  0x3200000000003200000000003200000000003200000000004100000000004100000000004300000000004300000000004100000000004100000000005000000000005200000000004100000000004100000000005000000000005400000000003200000000003200000000003200000000003200000000005000000000006100000000005000ce3654107200000000005000000000005200000000005000000000005200000000005000000000006100000000005000cb3654170200000000003200000000003200000000003200000000003200000000004100000000004100000000004300000000004300000000004100000000004100000000006000ce2645017300000000004100000000004100000000006000cb26450713000000000032000000000032000000000032000000000032000000000060000000000061000000000060018716532470000000000060000000000061000000000060018706423571000000000060000000000061000000000060011b65432107000000000032000000000032000000000032000000000032000000000041000000000041000000000043000000000043000000000041000000000041000000000050000000000052000000000041000000000041000000000050000000000054000000000032000000000032000000000032000000000032000000000050004b31506742000000000050004931506472000000000050000000000052000000000050000000000052000000000050004531506742000000000050004831506472000000000032000000000032000000000032000000000032000000000041000000000041000000000043000000000043000000000041000000000041004b20416753004920416573000000000041000000000041004520416753004820416573000000000032000000000032000000000032000000000032006535106742006f51360742010a3501647200bb03154267006524016753010a24106573006f4026175300bb12045367010810532476006e15306247006e04216357006d15306247,
  0x4100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000005000ba4650732100000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005300000000005000000000005100000000005000000000005200000000005000000000005100000000005000fc6543217000000000004100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000006000b95647321000000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006300000000006000000000006100000000006000000000006200000000006000000000006100000000006000fb6543210700000000004100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100000000005000b96547321000000000005000000000005100000000005000000000005200000000005000000000005100000000005000000000005300000000005000000000005100000000005000000000005200000000005000000000005100000000005000fb5643210700000000004100000000004100000000004200000000004200000000004100000000004100000000004300000000004300000000004100000000004100000000004200000000004200000000004100000000004100984650732100b84650321700224765032100190321746500326574321000336547321000326574312000336547312000313201654700e24653702100326574213000336547213000312301654700e24652703100311302654700e246517032007b4650732100fa65432107,
  0x32000000000032000000000032000000000032000000000041000000000041000000000043000000000043000000000041000000000041000000000050000000000052000000000041000000000041000000000050000000000054000000000032000000000032000000000032000000000032000000000050000000000061000000000050000000000063000000000050000000000052000000000050000000000052000000000050000000000061000000000050018d45632701000000000032000000000032000000000032000000000032000000000041000000000041000000000043000000000043000000000041000000000041000000000060005e42605731000000000041000000000041000000000060005824605713000000000032000000000032000000000032000000000032000000000060000000000061000000000060000000000063000000000060000000000061000000000060005a42605731000000000060000000000061000000000060005924605137000000000032000000000032000000000032000000000032000000000041000000000041000000000043000000000043000000000041000000000041000000000050000000000052000000000041000000000041000000000050000000000054000000000032000000000032000000000032000000000032000000000050005e31506742000000000050005813506724000000000050000000000052000000000050000000000052000000000050005a3150674200000000005000591350624700000000003200000000003200000000003200000000003200000000004100000000004100000000004300000000004300000000004100000000004100c06420753100ce2645013700000000004100000000004101104602537100cd2645013700000000003200000000003200000000003200000000003200c05310764200ce1536024701103501647200cd15360247004776543210004d46725031006546207531015756243170006535107642015765134270010f4602537100bc04263157,
  0x42000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000050000000000051000000000050000000000054000000000050000000000051000000000050000000000062000000000050000000000051000000000050000000000063000000000050000000000051000000000050000000000062000000000050000000000051000000000050015656432710000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000060000000000061000000000060015646510732000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060015256432710000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000050000000000051000000000050000000000054000000000050000000000051000000000050012e65743210000000000050000000000051000000000050018d45637102000000000050000000000051000000000050018d45627103000000000050000000000051000000000050015556432107000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042012e64751032018d54617320018d5460732101554651032700113210547600c05674321000c056743201010e6547321000c046751032011065473120011065473021018b5463721000c046751023011065472130011065472031018b54627310010e64571032018b45617032018b45607132013c65432107,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005000000000005100000000005000b75642731000000000005000000000005100000000005000000000005300000000005000000000005100000000005000000000005300000000005000000000005100000000005000000000006200000000005000000000005100000000005000ad5642371000000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000006000000000006100000000006000eb6543721000000000006000000000006100000000006000000000006200000000006000000000006100000000006000000000006300000000006000000000006100000000006000000000006200000000006000000000006100000000006000a55642371000000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005000000000005100000000005000a86547321000000000005000000000005100000000005000000000005300000000005000000000005100000000005000000000005300000000005000000000005100000000005000584657210300000000005000000000005100000000005000ac5642310700000000004200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200c04657103200ce5461723000ce54607231009346510327003131207654002156742310002156742301017465327410001846751032001e46571302001e4657031200e054637210002031207654001f23105674001f2301567400795462731000174657103200dc6541732000dc65407321009246510327,
  0x4200000000004200000000004200000000004200000000004300000000004300000000004300000000004300000000004200000000004200000000004200000000004200000000005000000000005100000000005000eb65473210000000000050000000000051000000000050000000000062000000000050000000000051000000000050000000000063000000000050000000000051000000000050000000000062000000000050000000000051000000000050008e56432710000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000060000000000061000000000060008e46510732000000000060000000000061000000000060000000000062000000000060000000000061000000000060000000000063000000000060000000000061000000000060000000000062000000000060000000000061000000000060008656432710000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042000000000050000000000051000000000050009a65473210000000000050000000000051000000000050010e6574321000000000005000000000005100000000005000cb4563710200000000005000000000005100000000005000cb45627103000000000050000000000051000000000050008d56432107000000000042000000000042000000000042000000000042000000000043000000000043000000000043000000000043000000000042000000000042000000000042000000000042010e6475103200cb5461732000cb54607321008d46510327002f31207654001756743210001756743201015f32651074001746751032002c31206547002c30216547007654637210001746751023002c21306547002c20316547007654627310015f10643275007645617032007645607132008c56432107,
  0x32000000000032000000000032000000000032000000000040000000000041000000000040000000000063000000000040000000000041000000000040000000000065000000000040000000000041000000000040000000000065000000000032000000000032000000000032000000000032000000000051000000000051000000000060000000000063000000000051000000000051000000000060000000000065000000000051000000000051000000000060000000000065000000000032000000000032000000000032000000000032000000000040000000000041000000000040000000000063000000000040000000000041000000000040004524651073000000000040000000000041000000000040004124651703000000000032000000000032000000000032000000000032000000000060000000000063000000000060000000000063000000000060004521604573000000000060004324651073000000000060004121604753000000000060004024651073000000000032000000000032000000000032000000000032000000000040000000000041000000000040015764357120000000000040000000000041000000000040010a45623701000000000040000000000041000000000040012a4653271000000000003200000000003200000000003200000000003200000000005100000000005100bd4530762100bb13056742000000000051000000000051004e43570621010746527310000000000051000000000051007250341627007105314627000000000032000000000032000000000032000000000032000000000040000000000041000000000040014f64315720000000000040000000000041000000000040006c64215730000000000040000000000041000000000040010d61423705000000000032000000000032000000000032000000000032015761307425014f6134072500bb43506712012d46351720010a10623754006c61240735010726014573006746251370012a16032745010d64123750007150341627007050341627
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
open scoped Classical
open Finset

def rowsFor (js ks : Array ℕ) (i : ℕ) (rules : List (ℕ × Rule)) (a : ℕ) : List (ℕ × ℤ) :=
  (useMasks js i).flatMap fun b => (options a b).map fun e =>
    (octType js ks i a b e, tally (colex 6 cr6[i]!) a b e rules)

def rows (js ks : Array ℕ) (i : ℕ) (rules : List (ℕ × Rule)) : List (ℕ × ℤ) :=
  (useMasks js i).flatMap (rowsFor js ks i rules)

def foldPack {α : Type} (f : α → ℤ × ℕ) : List α → ℤ × ℕ
  | [] => (0,0)
  | a :: l => packAdd (f a) (foldPack f l)

lemma pack_flatMap {α : Type} (bits : ℕ) (f : α → List (ℕ × ℤ)) (l : List α) :
    pack bits (l.flatMap f) = foldPack (fun a => pack bits (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,pack_append,ih]; rfl

def rowPack (bits : ℕ) (js ks : Array ℕ) (i : ℕ) (rules : List (ℕ × Rule)) : ℤ × ℕ :=
  foldPack (fun a => pack bits (rowsFor js ks i rules a)) (useMasks js i)

def sqDigit (z a : ℕ) : ℤ := ((z / 2^(11*a) % 2048 : ℕ) : ℤ) - 600

end E23Certificate

/- Two consecutive verified extensions identify a labeled pair of traces. -/
namespace E23Certificate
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
open scoped Classical
open Finset

abbrev Bundle := Fin cr6.size × List (ℕ × Rule)

def entries (js ks : Array ℕ) (B : List Bundle) : List (ℕ × ℤ) :=
  B.flatMap fun p => rows js ks p.1 p.2

def partialPack (bits : ℕ) (js ks : Array ℕ) (B : List Bundle) : ℤ × ℕ :=
  foldPack (fun p => rowPack bits js ks p.1 p.2) B

lemma pack_entries (bits : ℕ) (js ks : Array ℕ) (B : List Bundle) :
    pack bits (entries js ks B) = partialPack bits js ks B := by
  simp only [entries,partialPack,rows,rowPack,pack_flatMap]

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

lemma weighted_nonneg (G : SimpleGraph (Fin 25)) (high : 202 ≤ edges G)
    (no : ∀ c, 52 ≤ loss G c) (R : Mat 6) (rs : List (ℕ × Rule)) :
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

lemma row_nonneg {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (high : 202 ≤ edges G) (no : ∀ c, 52 ≤ loss G c)
    (i : Fin cr6.size) (rules : List (ℕ × Rule)) :
    0 ≤ evalCounts (fun p => p.2 * freq G arr p.1) (rows js ks i rules) := by
  refine (weighted_nonneg G high no (colex 6 cr6[i]) rules).trans (le_of_eq (Eq.symm ?_))
  rw [rows,eval_flatMap]
  refine eval_masks_eq js i _ _ ?_ ?_
  · intro a ha ia
    rw [rowsFor,eval_flatMap]
    refine eval_masks_eq js i _ _ ?_ ?_
    · intro b hb ib
      rw [evalCounts,List.map_map]
      refine eval_options a b _ _ ?_ ?_
      · intro e he
        have h := type_sound h₇ h₈ bound i ha hb e ia ib he
        simp only [Function.comp_apply,freq,if_pos h.1,
          getElem!_pos cr6 i.val i.isLt,Fin.getElem_fin]
        exact congrArg (fun n => tally (colex 6 cr6[i]) a b e rules * n) (copies_reindex G h.2).symm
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

/- Expand a square of an ordered pair sum according to how many of the
two indices are repeated in the second pair. -/

namespace E23Certificate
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

/- Verify the packed Gram matrix once, then evaluate the sum of squares by lookups. -/

namespace E23Certificate

abbrev ScaleData := List (ℕ × ℕ)

def vecEntry (u i : ℕ) : ℤ :=
  ((u / 2^(12*i) % 4096 : ℕ) : ℤ) - 2048

def index4 (codes a b : ℕ) (e : Bool) : ℕ :=
  if a < 16 ∧ b < 16 then codes / 2^(7*(min a b + 16*max a b + 256*e.toNat)) % 128 else 0

def vector4 (codes u a b : ℕ) (e : Bool) : ℤ :=
  vecEntry u (index4 codes a b e)

lemma vector4_symm (codes u a b : ℕ) (e : Bool) :
    vector4 codes u a b e = vector4 codes u b a e := by
  unfold vector4 index4
  simp only [min_comm, max_comm, and_comm]

def gram (g : Array ℕ) (i j : ℕ) : ℤ :=
  ((g[max i j]! / 2^(48*min i j) % 281474976710656 : ℕ) : ℤ) - 140737488355328

def gramDot (i j : ℕ) : ScaleData → ℤ
  | [] => 0
  | (r,u) :: t => (r : ℤ) * (vecEntry u i * vecEntry u j) + gramDot i j t

def gramOK (g : Array ℕ) (w : ScaleData) : Bool :=
  (List.range g.size).all fun i =>
    (List.range (i+1)).all fun j => gram g i j == gramDot i j w

lemma gram_checked {g : Array ℕ} {w : ScaleData} (ok : gramOK g w = true)
    {i j : ℕ} (hi : i < g.size) (hj : j < g.size) :
    gram g i j = gramDot i j w := by
  simp only [gramOK, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
  rcases le_total j i with h|h
  · exact ok i hi j (Nat.lt_succ_of_le h)
  · have gs : gram g i j = gram g j i := by
      unfold gram
      rw [max_comm i j, min_comm i j]
    rw [gs, ok j hj i (Nat.lt_succ_of_le h)]
    clear ok
    induction w with
    | nil => rfl
    | cons q t ih =>
      obtain ⟨r,u⟩ := q
      simp only [gramDot, ih, mul_comm (vecEntry u j) (vecEntry u i)]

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

/- Initial six-vertex labelings for the pair inequalities. -/
namespace E23Certificate
open scoped Classical
open Finset

abbrev Key := ℕ × ℕ × Bool

def keyList (c : ℕ) : List Key :=
  (List.range 16).flatMap fun a => (List.range 16).flatMap fun b =>
    ([true,false].filter fun e => decide (a ≤ b ∧ index4 c a b e ≠ 0)).map fun e => (a,b,e)

def flagPerm (c : ℕ) (ps : Array ℕ) (k : Key) : ℕ :=
  ps[index4 c k.1 k.2.1 k.2.2]!

def fits (c : ℕ) (ps : Array ℕ) (k : Key) : Bool :=
  let j := flagPerm c ps k
  let t := targetAt 6 j
  let R := pat4 (colex 4 48) k.1 k.2.1 k.2.2
  let P := on (colex 6 cr6[t]!) (imageAt (n := 6) j)
  (t < cr6.size) && injTest (imageAt (n := 6) j) &&
    (List.finRange 6).all (fun u => (List.finRange 6).all fun v => P u v == R u v)

def pairCost (c : ℕ) (g : Array ℕ) (k : Key) (x y : ℕ) (h : Bool) : ℤ :=
  orient k.1 k.2.1 * fastDouble c g k.1 k.2.1 k.2.2 x y h

def flagRows (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (k : Key) : List (ℕ × ℤ) :=
  let j := flagPerm c ps k
  reroute js ks (targetAt 6 j) (fun x y => pairCost c g k (shuffle j x) (shuffle j y))

lemma flag_sum {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (c : ℕ) (ps g : Array ℕ) (k : Key) (ok : fits c ps k = true) :
    evalCounts (fun p => p.2 * freq G arr p.1) (flagRows js ks c ps g k) =
    ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
      pairCost c g k x y h * copies G (pattern (pat4 (colex 4 48) k.1 k.2.1 k.2.2) x y h) := by
  simp only [fits,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const,beq_iff_eq] at ok
  let j := flagPerm c ps k
  let i : Fin cr6.size := ⟨targetAt 6 j,ok.1.1⟩
  let p := Equiv.ofBijective (imageAt (n := 6) j)
    ⟨injTest_sound ok.1.2,Finite.surjective_of_injective (injTest_sound ok.1.2)⟩
  have he : on (colex 6 cr6[i]) p = pat4 (colex 4 48) k.1 k.2.1 k.2.2 := by
    have e : on (colex 6 cr6[targetAt 6 j]!) p = pat4 (colex 4 48) k.1 k.2.1 k.2.2 :=
      funext fun u => funext (ok.2 u)
    rw [getElem!_pos cr6 _ ok.1.1] at e
    exact e
  rw [← he,change_root]
  have h := reroute_eq h₇ h₈ bound G tf i (fun x y => pairCost c g k (shuffle j x) (shuffle j y))
  have hs : reorder p = shuffle j := funext (reorder_fast j)
  simp only [hs]
  exact h

end E23Certificate

/- Sum the verified pair terms against the induced graph counts. -/
namespace E23Certificate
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

def flagPack (bits : ℕ) (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (L : List Key) : ℤ × ℕ :=
  foldPack (fun k =>
    let j := flagPerm c ps k
    let i := targetAt 6 j
    foldPack (fun a => pack bits ((useMasks js i).flatMap fun b =>
      (options a b).map fun e =>
        (octType js ks i a b e, pairCost c g k (shuffle j a) (shuffle j b) e)))
      (useMasks js i)) L

lemma flagPack_eq (bits : ℕ) (js ks : Array ℕ) (c : ℕ) (ps g : Array ℕ) (L : List Key) :
    pack bits (L.flatMap (flagRows js ks c ps g)) = flagPack bits js ks c ps g L := by
  rw [pack_flatMap]
  unfold flagPack
  apply congrArg (fun f => foldPack f L)
  funext k
  unfold flagRows reroute
  dsimp only
  rw [pack_flatMap]

noncomputable def bill (G : SimpleGraph (Fin 25)) (c : ℕ) (g : Array ℕ) (k : Key) : ℤ :=
  ∑ x ∈ range 64, ∑ y ∈ range 64, ∑ h : Bool,
      pairCost c g k x y h * copies G (pattern (pat4 (colex 4 48) k.1 k.2.1 k.2.2) x y h)

lemma bill_total (G : SimpleGraph (Fin 25)) (c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true) :
    0 ≤ ∑ a ∈ range 16, ∑ b ∈ range 16, ∑ e : Bool, bill G c g (a,b,e) := by
  simp only [bill,pairCost,fastDouble_eq hg c (indexBound hk)]
  clear hk hg
  induction w with
  | nil => simp
  | cons q w ih =>
    have h := mul_nonneg (Int.natCast_nonneg q.1)
      (double_half G (colex 4 48) (vector4 c q.2) (vector4_symm c q.2))
    simp only [List.map_cons,List.sum_cons,mul_add,add_mul,sum_add_distrib]
    apply add_nonneg _ ih
    simp only [mul_sum] at h
    refine le_trans h (le_of_eq ?_)
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun e _ =>
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun h _ => ?_
    ring

lemma bill_keys (G : SimpleGraph (Fin 25)) (c : ℕ) (g : Array ℕ) (w : ScaleData)
    (hk : keyOK c g w = true) (hg : gramOK g w = true) :
    0 ≤ evalCounts (bill G c g) (keyList c) := by
  refine (bill_total G c g w hk hg).trans (le_of_eq (Eq.symm ?_))
  have hz : ∀ q ∈ w, vecEntry q.2 0 = 0 := by
    simp only [keyOK,Bool.and_eq_true_iff,List.all_eq_true,beq_iff_eq] at hk
    exact hk.1.2
  have zero (a b : ℕ) (e : Bool) (bad : ¬ (a ≤ b ∧ index4 c a b e ≠ 0)) :
      bill G c g (a,b,e) = 0 := by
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

/- All the pair inequalities and the original six-root inequalities. -/
namespace E23Certificate
open scoped Classical
open Finset

lemma combine_flags {bits : ℕ} {js ks ps g : Array ℕ} {c : ℕ}
    {a b : List Key} {u v : ℤ × ℕ}
    (hu : flagPack bits js ks c ps g a = u) (hv : flagPack bits js ks c ps g b = v) :
    flagPack bits js ks c ps g (a ++ b) = packAdd u v := by
  rw [← flagPack_eq, ← hu, ← hv, ← flagPack_eq, ← flagPack_eq, List.flatMap_append, pack_append]

theorem concludePair {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (cover : ∀ A : Mat 8, Good A → ∃ i : Fin arr.size, Reindex A (colex 8 arr[i]))
    (bits : ℕ) (B : List Bundle)
    (c : ℕ) (ps g : Array ℕ) (w : ScaleData) (K : List Key)
    (hk : keyOK c g w = true) (hg : gramOK g w = true)
    (he : K = keyList c) (hf : K.all (fits c ps) = true)
    (ok : packCheck bits arr.size
      (packAdd (partialPack bits js ks B) (flagPack bits js ks c ps g K)) = true) :
    OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2.H4 := by
  apply to_target
  intro G tf high no
  rw [← pack_entries,← flagPack_eq,← pack_append] at ok
  have neg := pack_negative ok (freq G arr)
    (fun i hi => by rw [freq,if_pos hi]; exact Int.natCast_nonneg _)
    (fun i hi => if_neg (not_lt.mpr hi))
    (by
      obtain ⟨i,hi⟩ := copies_pos G tf arr cover
      exact ⟨i.val,by simpa only [freq,if_pos i.isLt,getElem!_pos arr i.val i.isLt,
        Fin.getElem_fin] using hi⟩)
  apply (not_lt_of_ge _ neg)
  rw [List.map_append,List.sum_append]
  clear ok neg
  apply add_nonneg
  · change 0 ≤ evalCounts _ (entries js ks B)
    rw [entries,eval_flatMap]
    induction B with
    | nil => exact le_rfl
    | cons q qs ih =>
      exact add_nonneg (row_nonneg h₇ h₈ bound G tf high no q.1 q.2) ih
  · change 0 ≤ evalCounts _ (K.flatMap _)
    rw [eval_flatMap]
    have h := bill_keys G c g w hk hg
    rw [← he] at h
    apply h.trans
    apply le_of_eq
    apply congrArg List.sum
    refine List.map_congr_left fun k hmem => ?_
    exact (flag_sum h₇ h₈ bound G tf c ps g k (List.all_eq_true.mp hf k hmem)).symm

end E23Certificate

namespace E23Certificate

/-- Concatenating lists of roots adds their signed coefficient vectors. -/
lemma add_verified {bits : ℕ} {a b : List Bundle} {u v : ℤ × ℕ}
    (hu : partialPack bits cj7 cj8 a = u) (hv : partialPack bits cj7 cj8 b = v) :
    partialPack bits cj7 cj8 (a ++ b) = packAdd u v := by
  rw [← pack_entries, ← hu, ← hv, ← pack_entries, ← pack_entries]
  simp only [entries,List.flatMap_append,pack_append]

/-
The two cut masks encode the colors on the six roots and on the 64
possible neighbor sets, low bit first. For a square, each consecutive
eleven-bit field encodes the value plus 600. Each list item has a natural
multiplier. The checks are split to bound the space used by the kernel.
-/
def group0 : List Bundle := [
  (⟨0, by decide +kernel⟩, [
  (20,.square (sqDigit 0x4b09612c1c74b02595d1fd4b0b456d26b5968c54baa24b0ca9ad2935368e15324318892d2a9f845ec60e1a584b0d8081a2f60495525b3c4fca991c23252671cf12583aaa5d18a174d683d0a2583fa885ab2585549612c258)),
  (26,.square (sqDigit 0x4b0988b929d63e8593126d6a281d2923c396258c118f47697954b4d44669d49a844265d931258178374d8a53322a4d6fbf44b09399d31b49087584aee2c65cd23a57540cba0d3e44e89a59ea5f4868f188a5d32a9492c258)),
  (96,.square (sqDigit 0x43c5a0b41322d04c8991b72d04c8991b72646dcdba5b2d04c8991b72646dcdba5b2646dcdba5b36e96d2db522d04c8991b72646dcdba5b2646dcdba5b36e96d2db522646dcdba5b36e96d2db5236e96d2db524b6d49a941a)),
  (2,.square (sqDigit 0x20cc418829c620a714e253620a714e25353894d29a4f620a714e25353894d29a4f53894d29a4f4a693d27c1a620a714e25353894d29a4f53894d29a4f4a693d27c1a53894d29a4f4a693d27c1a4a693d27c1a49f06a0d111)),
  (109079,.cut (fun u => fastBit 63 u) (fastBit 0x100010117)),
  (7122226,.cut (fun u => fastBit 63 u) (fastBit 0x1000101170117))])]
def value0 : ℤ × ℕ := (-0xc2185d37ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff67ce4c179ffffd8813872bffffd9fdc3541fffffc9cea997000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000572770f000000fada06980000016ace880000002643323b800000df134262000000aeecb2b400000d51dbc02000008bf01fe8800001f4e411bc00000165677668000007f6b57fd80000000000000000020404e96800000bbf7911a400001e11ea6c4000000973912ce000006af71db4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a27c184000000000000000000126f7f6957ffffd7240b87dfffff094e09ec00000000000000000000000000000000000000000000001bb2e254a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007989c9b8000006cf93ecc0000018b6fcc640000083eaa21c8000060c75511200000d5943ba6800000f39495af00000fb2cdc13000005efb074c400000555b12190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b74f815000000000000000000120671f2e000008243517c000003859f082a000000000000000000000000000000002174d333600000691e90ca000000000000000000219d946c40000043f56630c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013ee804ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087954217000001009e0429ffffffdb6c5a84000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016acd9bd380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022bcd6d6c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032acb64ffffffb11c799c3fffffe1b6a7b20000000027be0e,1963981856754)

def group1 : List Bundle := [
  (⟨1, by decide +kernel⟩, [
  (60148501,.density),
  (9148,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b0318851bf6ec901271338349893819e5e2cc5af2584b0318851bf6ec901271338349893819e5e2cc5af2584b0540be9d6628911280d36fe981361605b4de5da258)),
  (10002,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c25812c5ecbd9cc2f6730e61cb2f6730e61cb39872ce590c834cd59aae466ab91722e566ab91722e55c8b9572ba44b09612c2584b09612c2584b09612c2584b09612c258)),
  (10,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c25812c8a915358454d61ac306454d61ac3066b0c1983187834a194315850c560ac1aa50c560ac1aa2b06a8d53294b09612c2584b09612c2584b09612c2584b09612c258)),
  (48,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2583c86d0da1f83687e0fc33d3687e0fc33d3f0cf59ec1a598bf17e2b85f8ae15c1735f8ae15c1735705ccb98964b09612c2584b09612c2584b09612c2584b09612c258)),
  (28,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2e94b0e244b2584b0259c4a585d29612c2584b09612c1c74b049e0d2584b106893a5838e9612c2584b09612c2584b09612c2584b09612c2584b09612c258)),
  (5972,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c258710ba1742ac5d0ab15623c5d0ab15623c5588f11e1e1710ba1742ac5d0ab15623c5d0ab15623c5588f11e1e1834b616c20a5b0829051bb5b0829051bb4146ecdd8d2)),
  (2,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c25832eeb5d6a7675a9d93b0a375a9d93b0a34ec28c5196732eeb5d6a7675a9d93b0a375a9d93b0a34ec28c5196712cc5d8bb9a62ee69cd2d562ee69cd2d5734b556ab9f)),
  (68,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2585969c9392644e4991322694e4991322694c89a534a485969c9392644e4991322694e4991322694c89a534a4812c8f11e22747889d13a1e47889d13a1e44e8790f1e4)),
  (20,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c25830c821042a3410a8d51a66410a8d51a665469993329830c821042a3410a8d51a66410a8d51a665469993329835706a0d1c4834710e2233834710e22333888cd19b2c)),
  (146410842,.cut (fun u => fastBit 63 u) (fastBit 0xffff000100010117)),
  (233323,.cut (fun u => fastBit 31 u) (fastBit 0xffff177f00000003))]),
  (⟨2, by decide +kernel⟩, [
  (30,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0fd0522514e0b48f2a584b06ed7f24649ee8c8fa584b0df890a3f4d306857a584b0df890a3f4d306857a584b0f8c5b2504debc8e3258)),
  (12,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09512e2514b0b4cf22584b0c18cfa464c4e948ea584b07796ca644a25f593a584b07796ca644a25f593a584b10044b2594e291135a58)),
  (25708,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c25857a8d11a316468c598b3a9370638c724e31c939271d812c4788f27123c9c538af912c4788f27123c9c538af947c664cca99332a654ca8d)),
  (146,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c258834c819025c6409712e30125eb11622555889552a8ef3ee9a534a1d4d28750e9a23ee9a534a1d4d28750e9a26a4afd5f9ad57e6b4d6a50)),
  (24,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c258564b3566a8c59aa31462274c2484908ac2422b05617e55098d31a484c6921241f955098d31a484c6921241f9510eedddc1a77706a0d2bc)),
  (272,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b04fe0d1fb35ed3cdf2584b0dc44b2b5602585792584b09612c2584b09612c258)),
  (6,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2581562684d0961342584b0ac80b05a0b41a82d06a0d4044b09612c2584b09612c258)),
  (427412,.cut (fun u => fastBit 31 u) (fastBit 0xffffff7f00000101)),
  (237266155,.cut (fun u => fastBit 39 u) (fastBit 0xffffff007f171701)),
  (1115,.cut (fun u => fastBit 33 u) (fastBit 0xffffff40fffdfdd4)),
  (88558051,.cut (fun u => fastBit 31 u) (fastBit 0xffffff7f00000001))])]
def value1 : ℤ × ℕ := (-0x1def3bad9fffffffffffffffff6dff5b8e5bffffffffffffffffff7c6078567fffffbbfe439c000000be26cd040000385f452b7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffe92f38abc97ffffffffffffffffffffffffffffffffffffffffffffc6a3369863ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa308f6c418000344198d95e000046155daa50000127b449b56000058687961c7ffffffffffffffffecc3bda33cffffaf2ec09ca800005257f4eadfffff5c41a722200000f4e2ebd67fffffffffffffffffb365f5d6f7fffd02d3c1ed8000085bf27a380000467715e2d3fff97679a3e6effff64c123209fffff148d308ec00001b81fc9887ffff33850227f00008583ff0f7fffff301c7cb5b00000283427065ffff4ec162d64ffff69ebce4133fff8317426bcf0000a5a5370d8000007b9d1712200000ff108349000009fc12427d000012bdeff8ba0000000000000000027b6ba14a00001740efc2ae000018479b3b18000000000000000000000000000000000000000000000000000000000000000000000000655e8bf2600005351d08f680001b28221c7400001ddcff51b000002603ac8be00003e0adc3a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2f459e5dffffd5dd01eb280002560b09a9c0000ca0af0afa80008536db3867fffda81d4891dffff4235ae6b6c00003b6430b4f7ffff1058cc2180002fd1ce6073000035e04e7cb800024dc5c9749ffffa168b0a443ffff72d423921000000e417f415ffffcc0dfc10f00004ab00806b00001f82bba09200014a0b89b0140005ce7d5d63a00007c4219240e000116177ab3b00005db51363680000164d46dff80000000000000000000000000000002c79cc82c00001c47ad51d70000000000000000000000000000000168558a7c6000024331255a0000000000000000024e679b66600007d73aabbbdffffffffffffffffff90712e3be000313664092f0001fb6fa909a400041dca98285fffffee283b68000007f05169db0000430893c3cc0000391569521ffff125306c93fffff8d0233ad70000000000000000000000000000000109b16c64800019e4a8bff900003fbbd4772c00016639603040000bd5596144c000197f51c6ee00001ea52c6023ffff937e59622000005ece420ac000024238a2a00000000000000000000000000000000000000000000000000000000000000000000000003beee3a6e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000196263e4a7ffff15da76bb0fffffe9ecba693ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff321f45e7fffff144f464e3ffffa21f8c14bffffe29174029000000d2f30615800002aa1e954dffffeaa165af380000af3cb1743ffffffffffffffffffffffffffffffffffffffffffffd59e7595b0000000000000000001c0bf212cc00005630d050e00000ea392b203ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe627c81808000191e44e7390000a128557637ffffead9cf9f50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065ef3163800024b672d606000081379b68e7ffffbc2d4665800017341496d78000112cab39a48000f6f05d64dc00007328dcac50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055f5d5dd400000000000000000056bcc2cfdffff857759969ffff8b72d8f5d80000248fca3d900001d0851b09800005968d394bfffffffffffffffffffffffffffffffffffffffffffff10b20ad11ffff6506a8d800000075b30ba8a00000dad512e340000afad4d6a000006709123917fffe4109fd4ffffffd5a332bee0000075d02fe93000038adc0bb6800002b21b3ab4fffffffffffffffffd52ed15247fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb299bb64d7fffffffffffffffff549db5e05fffff1bfb996b6000002bbc62f4e00001b75804ec7ffff0cf0b3efdffffbd4e4e728ffffc878274a1800001cbef3ff30000042de5ea0400000f547c00e7ffff65449e09dfffe32be530c00000236420f3140000198ca32d580004164d9f8f4000191b845485fffffffffffffffffe3bdd5d45fffffa0c7b6257800009a2e36da5000011395322efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3db758eb00000020b53f580001a87d1663000002ecab59b58000282c47463f0000d0a1d8deec0000526219a7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fa85cfba000025314b5cc800024ed6cbfeb00008f576bc5a00000c4246191b80003e78f31df60000cfa71cb1700006065bbb41e000096aca13407ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdc0fdc0787fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff87e5fad480000c600b3cb8000001ec6be2080000000000000,86868791422056)

def group2 : List Bundle := [
  (⟨3, by decide +kernel⟩, [
  (106,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b025a0d2584b0ba8e32584b0c80c82584b0e20942584b0ae0fc2584b04c1c02584b09612c258)),
  (17620,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c25813c764ec947834b1562b87724a9152371724a91523714268750ea61724a91523714268750ea614268750ea6124e7ecfd9cf)),
  (20,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0b70ea2584b0da4a3a584b0a490f2584b0a490f2584b09fd18a584b0a490f2584b09fd18a584b09fd18a584b025a0d258)),
  (328248028,.cut (fun u => fastBit 31 u) (fastBit 0xfffffff700010111)),
  (283575,.cut (fun u => fastBit 35 u) (fastBit 0xfffffff0f7717111))]),
  (⟨4, by decide +kernel⟩, [
  (9724,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09618233912c2650d1fd4347f518a504347f518a50462941242344347f518a5046294124234462941242344908d17db1e)),
  (162,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09619828d75c93cfd9fe3f67f9279e33f67f9279e349e78d08a543f67f9279e349e78d08a5449e78d08a544229520d18a)),
  (63424,.cut (fun u => fastBit 41 u) (fastBit 0xfffffffcc0ff00fd)),
  (243096,.cut (fun u => fastBit 31 u) (fastBit 0xffffffff00010107))]),
  (⟨5, by decide +kernel⟩, [
  (108,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0ba15e3fc494ce175bff418b3940b8f37aaf13534637c920fdafe26c8b0ecacd19a6ecb426e12c6f8bc258)),
  (28,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c3db4b06a8c4a554b0aa12394a426ae5842584b04ccdb281834989142584bab51602582e09612c258)),
  (1088,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c19e8348a915198454660cc281454660cc281330a0540b20454660cc281330a0540b20330a0540b20502c81902f2)),
  (168,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c09679ac658cadb632b6d6da98632b6d6da985b6a614c277632b6d6da985b6a614c2775b6a614c2775309dd3ba08)),
  (198211,.cut (fun u => fastBit 29 u) (fastBit 0xffffffff044c4ccc)),
  (10442895,.cut (fun u => fastBit 31 u) (fastBit 0xffffffff00010117))])]
def value2 : ℤ × ℕ := (0xc0c97af80001c9f8c0303ffffffffffffffffffa33d735140000000000000000011a3895cc000001315249fd000068dc3995d3fffff331e91f5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa33d73513ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb45aa25d7ffff62efa40a1ffffe309aea5a7fffdf2e726d77ffff2c47683b27fffe5d5d17445ffffb2ce5c18affffd037c5e10ffffe36208cc6ffffff25e23760000000ec2d157f7ffffffffffffffffff02bd098f000055768a3783ffff611f323d8000000000000000000085621c67fffffffffffffffffff7d0f32a87ffff276e2c5b7fffeaace5e194fffff9b7bd1c780004b1b402d49ffffe5e173706fffffbf7d5cbecffffdbfaafbebbffff4499a1a20ffffc4f33c1327fffff66730eb5ffffe694728ee3ffffc28e52abd80000b6499c3c7ffff8555022e8fffff998f48fb0000168146e5030000000e12c84400000000000000000060ed68b08000000000000000001c420d6e87ffffc2217d936000000000000000000000000000000000000000000000000000000000001bb226c85fffffffffffffffffec3cb1353bfffedd774753effffea17b293fc00001f1c499b10000150caf46d00001f8f43d969fffffffffffffffffffffffffffffffffffffffffffffcb072eef97fff9b2b00511ffffe7c1c1f6adffffd05e2930e3fffcef60c24b2ffffa017e20ee0000038826dbd2ffffcffaf225c4000195fba8b05ffffffffffffffffffe4eca3a467ffff33be143ebfffef38393ac9fffff31368bf13ffffa68a0a8250000968f3d21fc00000000000000000002bce5ea400004059a4b32ffffda51b5788fffff0afbb9a81ffffcbfe0034dfffff0aaa045d1ffffee23796e7bffffc31b541c60000132f8114f80000102545c12fffffffffffffffffecac29c63f7fffe29273b557ffff127bc61d48000000000000000000000000000000090327ff27fffffab2d28bfffffffffffffffffffb0bbe29affffffffffffffffffffffffffffffffee5c86eb6dffffffc0ecd41ffffb69cc529a40000000000000000000b1520a100003f520a8ee50000cec4106c740004367364ae7fffffffffffffffffff6e04c03b00000000000000000000000000000002c53d42e7c00009bf18e960fffffcd488f2ec000006cd661d40000000000000000000000000000000611ac7250fffffa7a05fe18ffffbd3182089bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2ac8686900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb9c1db62000000000000000000000000000000003cde29e2000010e1bbd13c0000225e4da6e800002c4d1d6a0000034fe483c50000090b08cd540000396b1726bfffffbdd81b483fffff08da0fab0000032dbba3600000003bddf560000046fbd31cffffff3db0779e000000b49ba45000006e553e9ac000011933581b000003537d2742ffffe54f4804a4000059723e17bffffea9577add3ffff79f2599bd8000041f4c385ffffdb775a5d89ffffe9a974ed83fffffffffffffffff95478f362c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aede214ebffff12b6c1fd5fffff2f0b9b837ffffcc99c229bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeadd2184fc000260f1970040000a1c5d1a717ffffa5875c872ffffc2aa811747ffffbfb97f3f20000c6fb9c2cb3ffffc31b541c6000000000000000000168b1cc9d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000760f38946000023eab097000000b89a77b380000c7335f803fffff9bf7aa4dbffff71ac53b6a00000206b96e4800005415e7baefffff7caa57b23ffff0f37e0cecffffeeb572a4fbffff4906e5a7e00000ff5d3269ffffffaed51054000001d453832000008dce4d637ffff6367f4d1780000344099430000018bc0f63cfffff55d2610f9ffffd1967e8877fffeadd43550cffff856ba48a28000000e12c843fffff951ac9d20000000ca87463ffff8741ee4967fffe66114594c0000005fe7f4f00000008ba4df1ffffd372d1c4c7fffffffffffffffffe03429ead9ffff0c0bea6a4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe358d5ae30ffffcc0b12be4fffff550574ca6ffffccab5d904fffff0b2de53dcffffe1631a66efffff00e34790c0000000e12c843ffff0e83dc92cffffccf2a32b9800000d17fd817ffffe7b3550b53ffffac9e198effffffc0227d298000000ca87463ffffc4472d999ffffffffffffffffffe29cb7c573fffffffffffffffffb64da1ff5bfffea0edbe997ffffd3b0480707fffffffffffffffffd34063bb1bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea492754c7fffe897a073dffffeed18395d7ffffffffffffffffffdfd499edbffffe12c419a4ffffe29946efcefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa258b6e4effffca6c631a43ffff55e6351f4ffffffffffffffffffe571bddb7ffffff50816c43ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea864861ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5f10ab2800000000000000000000000000000000000000000,41268897714550)

def group3 : List Bundle := [
  (⟨6, by decide +kernel⟩, [
  (72695765,.density),
  (160376,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0960fb1164b09612c2584b0960fb1164b09612c2584b09609c8f24b09612c2584b09612c258734e49bd24c6f49311e9a8734e49bd24c6f49311e9a8834bd2022248088910318b)),
  (191376,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09607ca5e4b09612c2584b09607ca5e4b09612c2584b09613a20a4b09612c2584b09612c258508d25022ef408bbcd8a50508d25022ef408bbcd8a50336f08d8336360cd84b299)),
  (24060,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09613f3544b09612c2584b09613f3544b09612c2584b0960bd2024b09612c2584b09612c25845ac60d325c34c9708a89645ac60d325c34c9708a89670a585162ad458ab5d4a8e)),
  (61160,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0960dda154b09612c2584b0960dda154b09612c2584b0961071a24b09612c2584b09612c2583b68815024f54093d7124b3b68815024f54093d7124b5a0721122df448b7d5841a)),
  (52,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612a2cb4b09612c2584b09612a2cb4b09612c2584b09620d1f54b09612c2584b09612c25848c9b5591b85646e13b15548c9b5591b85646e13b1552e082157a7755e9dcc027d)),
  (114,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0961312724b09612c2584b0961312724b09612c2584b0961300fe4b09612c2584b09612c25865aa256eaac5baab16320a65aa256eaac5baab16320a36c6bc4b1c012c7017e192)),
  (458,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0960be138668de12c2584b0960be138668de12c2584b09604b172834cf92c258)),
  (200,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09620d18d12cc8d2c2584b09604b3238346352c2584b09612c2584b09612c258)),
  (308,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0960c68966470692c2584b096191c1a31a2592c2584b09612c2584b09612c258)),
  (352748,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b096105a9a4b09612c2584b096152a164b09612c2584b09612c2584b09612c2584b09612c258392259a3b0568ec14b029b5cf068b49ab2d26ada82154b09612c2584b09612c258)),
  (122684,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0961389824b09612c2584b09611fb2e4b09612c2584b09612c2584b09612c2584b09612c25812c8290ca774329dd86937834a994ba3952e8e4d1b794b09612c2584b09612c258)),
  (10,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09604b1514b09612c2584b09620d35f4b09612c2584b09612c2584b09612c2584b09612c258712b3564ad2592b49190cb24e78cf39de3ce7793f3e54b09612c2584b09612c258)),
  (1628885800,.cut (fun u => fastBit 23 u) (fastBit 0xfffdffffff001701)),
  (1216518239,.cut (fun u => fastBit 63 u) (fastBit 0xfffcfcfdff03037f)),
  (1706825981,.cut (fun u => fastBit 41 u) (fastBit 0xfffdfcfcfffd40d5)),
  (593717164,.cut (fun u => fastBit 31 u) (fastBit 0xfffdfdffff010115))]),
  (⟨7, by decide +kernel⟩, [
  (26360,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c24f4b09612c2584b09612c3344b09612c2584b09612c25844efddfbb537eed4da9ac33ee734e689639a2584b11047a9712e1454b8514a2998)),
  (1898,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2984b09612c2584b09612c2144b09612c2584b09612c2583a2a754e9f453a7d0fa0d8834d2da5a4169690520a026e2b39671de59c778ef1b3)),
  (16,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2d24b09612c2584b09612c3af4b09612c2584b09612c25848c8690d18c434630c629c12c9f93f2844fca114212373ea39471da51c768ed2b6)),
  (343435879,.cut (fun u => fastBit 23 u) (fastBit 0xffffffffff007f01)),
  (484868,.cut (fun u => fastBit 15 u) (fastBit 0xfffffeffff7f0001))]),
  (⟨8, by decide +kernel⟩, [
  (538,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0e0c8e23f4d306857a584b0e0c8e23f4d306857a584b0fe05024a4e0d54b4258)),
  (57312,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2f84b09612c2584b09612c2f84b09612c2584b09612c31a4b09612c2584b09612c2584623a474a5d1d29752ea274623a474a5d1d29752ea272f6b4568c1a5a306a0d1a5)),
  (15528,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2044b09612c2584b09612c2044b09612c2584b09612c2734b09612c2584b09612c2585f4b39671f659c7d8fb1275f4b39671f659c7d8fb12735d06a0d26d8349b53697f)),
  (327061810,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffff7f0000)),
  (697393,.cut (fun u => fastBit 31 u) (fastBit 0xffffffffff010005)),
  (65413499,.cut (fun u => fastBit 31 u) (fastBit 0xffffffffff010101)),
  (197926658,.cut (fun u => fastBit 23 u) (fastBit 0xfffeffffff001717))]),
  (⟨9, by decide +kernel⟩, [
  (1297087136,.density),
  (146522,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c258672a29452084b09612c2585de9012014b4b09612c2584b09612c258672a29452085de9012014b834bdd7b9f4648a31461f1648a31461f159298931116)),
  (70308,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c25812c8610c3a14b09612c2584f67a8f51d54b09612c2584b09612c25812c8610c3a14f67a8f51d580cea1d424640eb0560aff40eb0560aff3d27dcfbb25)),
  (780,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2583127e4fca5f4b09612c25871cbed7da924b09612c2584b09612c2583127e4fca5f71cbed7da924c07c0f80965be9092122f5be9092122f7ecc7d8fb11)),
  (70,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c25847c7a0f41444b09612c2582d871ce3a664b09612c2584b09612c25847c7a0f41442d871ce3a662a6c2d85bd7834da1b4342834da1b4342802d1da3b73)),
  (17292,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0fdc5ca584b09612c2584b0e80882584b09612c2584b09612c2584b0fdc5ca584b0e80882584b0da0a42584b10684b2584b10684b2584b0ea883258)),
  (196,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0db0a22584b09612c2584b0641902584b09612c2584b09612c2584b0db0a22584b0641902584b025a0d2584b0a8d06a584b0a8d06a584b07696b258)),
  (54302,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2581cf03e07a764b09612c258336bbd779c04b09612c2584b09612c25879228450a3a62a704e0af04b09612c25855906a0d27c4082584b2344b09612c258)),
  (31162,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c258834c8d91bb14b09612c25865ab997336c4b09612c2584b09612c25812c634c68ff306728e51444b09612c25855896d2db074089552a9a94b09612c258)),
  (208,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2585ce9752ea224b09612c25812c790f229a4b09612c2584b09612c25839294d29a8e834b31662164b09612c258570939273963f09893111a4b09612c258)),
  (1242058,.cut (fun u => fastBit 51 u) (fastBit 0xfffff1f0ff10f771))])]
def value3 : ℤ × ℕ := (-0x87fac6ab6000275270b46880004180ab5c53fffc76df989f800000245d411800000065c5b9e300000b7be1871600004ebfc9c68fffdba2307347800054572fc8df0001d70cddd117ffff9285471578000beab159d4a000213e5b52cb000060cafd1033ffffb30277cb97ffe2bdc171507ffffffffffffffffd63c2e747c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000107541d5cffffffffffffffffff6e3ac7a190000000000000000002216d39fa0000000000000000001f77e29bf80006b627446480000880b604ddfffffffffffffffffff9e3e954900000000000000000028f30dfaf800005a1116b7bfffb09cc194baffff29677665c8000694385ce3780002f1d0d1b93ffffa0ebe9cfb00004a317a358c0004cc8fb8d5a7fffb407085dfffffd056334c48ffff52839bdd4e0006ba133159c7fffc842690605fff61281a4cfc00008a8f7e262c00033fd64db568000000000000000047cac240dc000010f083c77dfffffffffffffffffd67b71f66a000043e105549ffffeac973942a00048624c4e120002e34014a56400070bbe6c02bfffffffffffffffffffffffffffffffd7d9116280000050e27c9877ffff685b13a360000ad0792b63000004b92fd455ffff8b25e14b80002d53057b56c000096f444d4100035bb8b13382000000000000000000000000000000000000000000000195670027fffdc900e01ca80002ab581436c00003bc3d52d1ffff92c646e5ec00034e3f9166e8000517d715efc00002841562d3800001f9786f33fffbf4691ce05ffff5944b15821fffe74d8c3d35fffff1c16585300000d7cf6b5feffffffffffffffffff6a93a829a7fff826d35441bfffd46f6ef92100002e4378491a0007520480301fffffa3625b38a0004ac352490b80001164c411c3fffff6226ce7c00000000000000000000000000000000c77674f49fffe5fcbe124a80000000000000000440b4d0b04800024dea323b5fffffc5c507957fff6bbc25fe89fffe45b91242a80007a4863d91400071115d421600002656929d9dfffe2b1a51eb78000bdc540d2fe000749e8933400000b835a345c200083ed8f809f00007debb0b48e000909d4dea12ffff63198da1bffffb9563719700000fb5a52cf800002f0c4870ac000057df525f07fffe9f9adcc6a0000c5a22f6c4a0000624009f387ffe6850ea089c0002c7bb86fe58000d47bc29b4a0002dbc96745affffb7023342cffffea4ca0c84180000000000000000000000000000000000000000000d046bd9e180004f3ed61946fffffa3c30ebf980000000000000000000000000000000000000000000000000000000000000000000000086fc0ef82fffdf39b2d9fec0008449d14bb5000035c10521abffff9c88d66c98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002106e5d9b800000000000000000601bad2d87fffffffffffffffffac1609ef2fffe4b2fb59aaa00002326d2f1ffffe5f1b54094800000000000000000000000000000000000000000000171378c6c5ffffffffffffffffe5861a877e4000629549bc33fffcb1cd33ac9000000ee7cda1d7fffd0183b0609ffffdec8047610000239ee9012bfffe80c1d8304fffe81a7c91d49fffc0282b271c800056b7234f97fff5c0dcdbe4f80003fa86a7d400011e77b1f4e2fffe17f56e3468000a415f7b15affff9bc86e0ac4001796892400e0001fcba0615520007e42eb6ee58000a3e54dbb360003bc39d32b080000349690b900000a2336c16dffffe1cedbc3f7fffe88c4f444780005119b60b7000056896f2a2f000119b21435affffd29fb752688000839563e6d00006b056e3432fffd07308d6c51fffc599c4897400037d805e3acbfffe9f0191a81ffff81e1ad634a00005d3357bce7ffef8fb5542f3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffd026d7b85b000152ec060b600002e663dd3edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd98d1453cf7fff39e1a24bfc7fff4bcc3f303c00003c7131fec80004491853d5e0001d7ee2ee57fffe5f2e8416bffffba2a972af400000000000000000000000000000000000000000000296518c4958000f13323a9cbfff8ec9e02053ffffa88a678217ffff21b38fa5c7ffda02c4e07f00005dca897ee70000209aa9a3fdfffd0169b05edffffb6268e49bbfffde74d9973600000000000000000be40e5731400000357a02fbdffffffffffffffffffffffffffffffd3724e1e0200002ace7749ffffffffffffffffffe341cb08887fffffffffffffffff8c5a28992bfffb55d365917ffffd4f86a3997fffeddbe4a7847ffe91af7690e60002be70e358a0000de90aea263ffffd2b0caa6c800006fc62f85e000004c1a57518000dbdccc5c02000964b704b587ffeecd0ee6209ffffce28d6143ffffe94f77dd71ffedd1cf8d6fc00000000000000001099d7e95630001cd5619fab3fffd1ce961bea0000f495069afa00003735a61930000091f23a5480000221676c8c7fffde7abcad1ffffa75188468d0001f7d7faff1000003714483a6800302cc305ad000058118290fc8000cb1aa12a88000082b0840410000802bcbaa9bfffa0f1cc2761fffab25c3d65cbfff50d18cc1c30000ca10569f480012a87c119830002054abdb3a40000c940f7a93000458e5536e49fff75ecef7d2900010434e1424bffffffffffffffffe1648b648f1fffc40c9acf260005189f487f83fff28abfffd82fffdcee42792a800032fb7065e08000140447f61bffffc80d2387f7fffd4e1b01730000231e44fafaffffe40691c3fbfffe989190eb1000087992507ba00015555dff9c8000282a63f408000088bc41de9ffff7afb1b47720001e099e44b40000858e1935c1fffceca2c06a90000ee6e5ac7b800079b050c582800000000000000000000000000000007c2a53a53ffffb5976330b0000eaaef609b200012cec7e427fffc5ddbbaa61c00000000000000000aa0c4ecf63fff78a2e2b469fffd85b487ec9400030940db2ec7fffbb415ff0e000075e6eaf662fff9f8a18c6f500003f0820db2dffff20719109580001a2f7665e87fff2adbd645bfffff4fa8e42defffedcdc71f4e9ffff09706e6557ffead2c1e60f40000000000000000018695d504600017f92305d9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff479c2a443fffffa7daa1fccfffde8a13c50ac0004ff47d2fb98003fa3ec71f500007f9fb6fecb0001b3cc90afb7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa0f1cc2761ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd026d7b85afffffffffffffffffd54742c4bafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe307cbe29ffffdd349f304dfff7393a3acbefffefe6573e6700005e5de0e6308004049d04aa040008cd88f7ffd00000000000000000000000000000000000000000000000000000000000000000000,760131881844864)

def group4 : List Bundle := [
  (⟨10, by decide +kernel⟩, [
  (562019213,.density),
  (34976,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0961662104b09612c2584b0961420bc4b09612c2584b09612c258834cd5029fb40a7ed9722e6fe61dcdadc736b718b9b56325e1409d95027651593b)),
  (1862,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0961409754b09612c2584b096109afd4b09612c2584b09612c258834c1526a9349aa4d1ea0347297c99a8e266a385f9975fab4d23a8148ea0529983)),
  (312,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0960bc9714b09612c2584b096137a2b4b09612c2584b09612c258570d0dc01a370068cdf2dd208b29da9f776a7dcca1a7449069d2a4774a91d55ad6)),
  (76,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09620d31d4b09612c2584b0961773654b09612c2584b09612c25846a559799875e661c948e64bae01321f04c87c16997c78a9054b96252e588909d1)),
  (146,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0961f326a4b09612c2584b0961b13734b09612c2584b09612c2585305ed0d906436419d3a8e1fa26118a45462914a32c7232469841ea6107aa0d223)),
  (136,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09615c2a44b09612c2584b0960f52764b09612c2584b09612c2584de8506b1291ac4a44b1bc528d9984c0a613028d4b60330e54ffada3feb69701f9)),
  (656,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612bad54b09612c2584b096133a034b09612c2584b09612c25836ea216b2825aca096299d77c9d1511fd5447f44b2ea300a611b9ea46e7a91c1b0)),
  (496,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0961192f24b09612c2584b09613da9d4b09612c2584b09612c2583a6c00e024338090d452d72dc6896a28d5a8a347ba0a62679cf4a263d28984b336)),
  (2,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09604b2af8348052c2584b09615a13f3f8dc52c2584b09613296e496d092c258)),
  (373812,.cut (fun u => fastBit 15 u) (fastBit 0xfffffcffff3f0001)),
  (430175,.cut (fun u => fastBit 41 u) (fastBit 0xfffffcfcffd554d5)),
  (3367553,.cut (fun u => fastBit 15 u) (fastBit 0xfffffdffff170001)),
  (1867629414,.cut (fun u => fastBit 31 u) (fastBit 0xfffffdffff010015)),
  (368535587,.cut (fun u => fastBit 49 u) (fastBit 0xfffffdfcff40fdfd))]),
  (⟨11, by decide +kernel⟩, [
  (35868,.square (sqDigit 0x4b09612c2584b09612c2584b09612c25840cbb17634b4b09612c25848e9d93b28a4b09612c258834e59cb1dc4b09612c2584b09612c2584d28e91d226702ca995206554710e216525e618c32aa12c4688d2d44b09612c258)),
  (40376,.square (sqDigit 0x4b09612c2584b09612c2584b09612c258798b49691544b09612c258798b49691544b09612c2587f69592b0964b09612c2584b09612c258798b49691547f69592b096798b49691547f69592b0967f69592b096568658cb238)),
  (20398,.square (sqDigit 0x4b09612c2584b09612c2584b09612c25836ca81502304b09612c25836ca81502304b09612c258532780f026f4b09612c2584b09612c25836ca8150230532780f026f36ca8150230532780f026f532780f026f46c644c8c1a)),
  (60,.square (sqDigit 0x4b09612c2584b09612c2584b09612c25838e931263634b09612c25838e931263634b09612c258620c899124e4b09612c2584b09612c25838e93126363620c899124e38e93126363620c899124e620c899124e4d42584b1b1)),
  (20,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b67c4f8a184b09612c2584b67c4f8a184b09612c2583ceb49691da4b09612c2584b09612c2584b67c4f8a183ceb49691da4b67c4f8a183ceb49691da3ceb49691da4d09192341a)),
  (36,.square (sqDigit 0x4b09612c2584b09612c2584b09612c258834b09610f94b09612c25812c7b8f73b74b09612c2584b09612c2584b09612c2584b09612c25812c7b8f73b74b09612c258834b09610f94b09612c2584b09612c2584b09612c258)),
  (214,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b025a0d2584b09612c2584b10684b2584b09612c2584b09612c2584b09612c2584b09612c2584b10684b2584b09612c2584b025a0d2584b09612c2584b09612c2584b09612c258)),
  (5296,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0c60cc2584b09612c2584b0c60cc2584b09612c2584b0aa503a584b09612c2584b09612c2584b0c60cc2584b0aa503a584b0c60cc2584b0aa503a584b0aa503a584b10684b258)),
  (1366942716,.cut (fun u => fastBit 15 u) (fastBit 0xfffff1f7ff170001)),
  (301655135,.cut (fun u => fastBit 23 u) (fastBit 0xfff1fff7ff001707))]),
  (⟨12, by decide +kernel⟩, [
  (66,.square (sqDigit 0x4b09612c2584b09612c2584b09612c258834d69ad4144b09612c2584b09612c2584b09612c2586eabb576b274b09612c2584b09612c2584b09612c2586eabb576b2712c558ab09c27670ce198927670ce19894b09612c258)),
  (38,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2583cd06a0d1aa4b09612c2584b09612c2584b09612c258134c19832ca4b09612c2584b09612c2584b09612c258134c19832ca5942584b30682c6a8d51e682c6a8d51e64b09612c258)),
  (25512,.square (sqDigit 0x4b09612c2584b09612c2584b09612c258404ba1743674b09612c2584b09612c2584b09612c258356811022b44b09612c2584b09612c2584b09612c258356811022b4404ba174367356811022b4356811022b420a2584b1e0)),
  (52,.square (sqDigit 0x4b09612c2584b09612c2584b09612c25879ebe17c0964b09612c2584b09612c2584b09612c258472580b02994b09612c2584b09612c2584b09612c258472580b029979ebe17c096472580b0299472580b0299136c618c17b)),
  (16,.square (sqDigit 0x4b09612c2584b09612c2584b09612c258680ac558aba4b09612c2584b09612c2584b09612c2583b4b1d639e44b09612c2584b09612c2584b09612c2583b4b1d639e4680ac558aba3b4b1d639e43b4b1d639e4546a794f096)),
  (470,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c258834754eaac34b09612c2584b09612c2584b09612c25812cb6d6d9ed4b09612c258324a494922963c8790f2874b09612c258)),
  (80,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0d24b3a584b09612c2584b09612c2584b09612c2584b10684b2584b09612c2584b09612c2584b09612c2584b10684b2584b0d24b3a584b10684b2584b10684b2584b10644ba58)),
  (2329961,.cut (fun u => fastBit 51 u) (fastBit 0xfff0fff0fff17711)),
  (411135,.cut (fun u => fastBit 13 u) (fastBit 0xfffdfffdfffd0445)),
  (2360874,.cut (fun u => fastBit 59 u) (fastBit 0xfff0fff0fff110f7))]),
  (⟨13, by decide +kernel⟩, [
  (1097728709,.density),
  (392176,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0960871d74b09612c2584b09612c2584b096114ac14b0960919ef4b09612c2584b09612c2584b09612c258452b04919ef68f0690fa9e43ea78f9aa03f2cc566b2859aca0bba10)),
  (109516,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0960fdbbc4b09612c2584b09612c2584b0961852574b0961c49bd4b09612c2584b09612c2584b09612c25861495dc49bd4aaa584b0f012c3c0f6a9d40e5e1d02dd740b749a30f)),
  (77050,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09611a2b04b09612c2584b09612c2584b0961111734b09612c2744b09612c2584b09612c2584b09612c2584445cd2c274244a21c5282714a084b3f938cb95c91bb7246ecff35b)),
  (25726,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0960f13af4b09612c2584b09612c2584b09619f9f84b09611c2794b09612c2584b09612c2584b09612c25867e7e11c27912cebd12b0f44ac3d0e1735d097cc0212300848b2a1f)),
  (106,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0961391f84b09612c2584b09612c2584b09616a2ec4b0960de3164b09612c2584b09612c2584b09612c2585a8bb0de3161fa6f91b1e846c7a0f2096740eddccaec732bb1cca99)),
  (272,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09615ba544b09612c2584b09612c2584b09615ea324b0961669d44b09612c2584b09612c2584b09612c25857a8c9669d46ba8494d1df53477c4b1ee5b2eccdca50372941091c2)),
  (203272,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09620d3154b0961373134b09612c2584b09612c2584b09612c25812c66d2119d4b0960d1c1161a27d2c2584b0961ad2c82ac7a12c258)),
  (10286941,.cut (fun u => fastBit 27 u) (fastBit 0xfffdfffffff01071))])]
def value4 : ℤ × ℕ := (-0x90a65b4dffff9f6c9544757ffff3e372b2c000049cfda38a480000000000000000000000000000006389c053280001322dbe96e0002218a4e9b1fffff74dabde9300011d113a9e500000885735c418001bdc3274b67fffc4fb1597b10000886ee3a9b3ffff70428e33d8001eae36681e8000188ef525020000ad4e5c8dd7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef4d28be2400000000000000000144a407b7bffffa3e22853180000cfe29b37bffffffffffffffffffe2f76512c0000ea3a8031800003df643d86c00002547d0b9b7ffffe68a8d683ffffffffffffffffff23aa2bc73fffffffffffffffffeb729f5b3a00010e1edd4aa80006a50322cb5fffa8646ffa6a80009b9e1f27cbffff954c519ee7fff99bb3a745dffffc84ade83200014bf2b6943e0001c04fd9cdc8000402a467ece00004e72ca48a00004b5fde3c8e000fc7f0bbfa87ffebb5259cb3bffff76c1873947ffef9cf35c611fffd049eb53fb800013e54aafffffff8f0660c0700003de93ef22e000099339d3ef7ffffffffffffffff38ef35933e7ffd60039e8cac0004cf912217f000000000000000004c934fb7a2800000000000000000dc088554600000000000000000095fde0670ffffe43bc03a660000315d4ac917fff36b3bb61fdfffe7105070ff7ffde816db454bffffffffffffffffffffffffffffffecf88f8968000000000000000002f9979f982ffffcdfd764e9c000000000000000001aea821bbc00032515c868980007ef7f459edfffffffffffffffffdead128f0c00061b7f345740000418caab18000044bcd9f3260001e1080e40c4000000000000000001bbe6dd3c9ffffb3cb70f030000131aeca35800029079f25f0000072fe792dca000645087105cffffd353a15636000036a01f57900000000000000000000000000000013a5b899da20000000000000000000000000000001cf02f4cccfffffe6af01a2c00010c5d9be610000000000000000000000000000000b055c4ca7bfffffffffffffffff7f21077bcffff6feeb18873000000000000000001ac05635048000a95b0670b9fff836aa9095300006dd11b6577fffecb73be78c800011e9e66b4000050a3273ef800013c67320e11ffff449a902698000a6d939472e0004152f84a2a0000000000000000000000000000000bab3ae308fffff81cb994628001e82e9daf0ffffdca74fe97bffffffcf6ae287fffc9d7898d5080002e8a44573c0001cf12c4dff80007a4f4327aa00092636174ae7ffff2ed1acbf3fff972504a9938004d6441e0171fffffffffffffffffce8b66d8ae00039e17e13eeffffe58d4455d80006b4c769c5dffffcaaa360b2400015a61888df80035434e492440003728ef086effffb8eb9a13280001ecc70283e000001b89119b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000230b3a266ffffffffffffffffffd591098167fffef89eefde3fffffffffffffffff9dfdf6ce5dffff7ac0b07357fff0899fde8c800005058dcc9affffefba9d81abffffee129327800001e873602b1fffffffffffffffff994c09c093ffffffffffffffffffffffffffffffea1f5d4360fffffe5068aeebfffa93e60ecf77fff1b1d47eb1c000000000000000001008bf1da3fff62e37b8081fffff7e380ac8a0002995fb0fb7fffec1b85300cbfffac1d7d5618fffe0dddd9006e0001e822348a1000397d1ce24a800071f72ff34a8002cfd224d284000778618ffa680015257d46f12000afd6882124fffe4be77ca655fff454f1d4dd87ffed2bd849285fffa97804540700000e1ab21c280002a18195baa7fff55829120ce0000c9582ddb800005e8f4adb33fff6a549ef3afffff561793864e00016fa2fc73200000b524c29e3fffbc41073dbb8000d71ffd7e36000890bb74b2d7ffc3515c29936000038fa9eed8ffffec3eec2748000c3d9d93f0a80004c6c890b9a000000000000000000000000000000000000000000000000000000000143c1a9445fffd6d20242278000cce6ba90327ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa79dd6ae6a000000000000000000ba951673500000593c058d7ffff16d06ef82800040016fe8400001457d6529effffd7be2ac1adfffffffffffffffffdf3634b24200011fe29fb6cfffc52c86c0be7fffe378d29b2dfffffffffffffffffe968521df1000021017319abfff9f933a3eea7ffae2615b3303fffc098772d9f8000c445c4e4a1ffff4677ded1280019083bfde89fff67036d0dde8000000000000000024a3aad39f8000ba5f1dc25e000272d473ad27ffffffffffffffff556c0c9d9f0000000000000000019b8c1a9f48000a2647757d40000000000000000062d0f1e547ffffffffffffffffe1ffb565b3200012a0d4e710fffe3934eb5ac40004790bc05ca000000000000000000ecdc4b4bc000111adff210a00061b981f69e7ffdc12f5e5805ffffda6cd0b1d8000000000000000009447801a5fffffffffffffffffc3f26e1ae580001834670c25fffeba3a8900680007050681b420007dfc41e2ee80001b6db2c0d3ffebd6cb23766ffffed0886912fffff96ff743ea800035341de0c0000000000000000001d91e9cb09fffc2d29669f100011e021d4b93ffffffffffffffffe3684945721fffded3bde4e7fffdbada627cc600033a8d2455c8001516e28abd0000680891a7d77fffd933aeb09400017f020819e0004e1872b736c000405ad4ffe000003f7310d41dffff01721a6477ffefc268682fc0000f24f2c7108001781133a4880008f10bffd3980000000000000000000000000000015a6ad8c2840011ec13a5320ffff9afbb9629e00014245a0a760004d11f320e360001ccf0653d300000c6f5d0d920000cf0cee1a37fff03d206d7fc00026850a21e3000184a6caf237fff9e57f4602f0000184d8d9f300000c8082ffce7fff91de77bc460000000000000000062366b05180003b030a26feffffaac54c8f20000324251587b7ffe6dd5fceb2e00027637b2dd8000000000000000000000000000000000000000000000b15ad1c620000cc317bf9f6000099190fa38ffff2a6d809da4000000000000000000000000000000a25579a515800081a4285777fffffffffffffffff642d0e6371fff90c52fba440002bb22610f5200000000000000000506989c3f9ffffe8c8c31717ffdc61c288e120000abd5dfad2ffff6e974b121600034772c925a00006375622e5bffff7c8bc8af57ffffffffffffffff912129d30a7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff6fb83428dc00000000000000000000000000000002d738e862ffff1b48b6034000006e3131588fffede3383508200011fee64df30002d2908c470dfffe33df3c92000027906de96900002c28579e6c0003832429b3a000000000000000000000000000000000000000000000000000000000014306ccfa40000e472dbfe6a000cbf720bb85000013e985e349fffffffffffffffffdc76bc293c0000000000000000000000000000000000000000000000000000000000af1a932037ffff7f1854f1000006bcbb288000016f043c5e65ffffffffffffffffffffffffffffffffffffffffffffc1d896c0b5ffffcd2e044c2fffff30a40e6820000000000000000000000000000006504b9b1e90000a5e7fc74adffff9442a90db0003944e477e6c0000ccdb07b6d000016db57e5f0000000000000000000000000000000000000000000000000000000,643936905096820)

def group5 : List Bundle := [
  (⟨14, by decide +kernel⟩, [
  (137770,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09611db294b09612c2584b09612c2584b09612c2584b09614e9964b09612c2584b09612c2584b09612c25838e9412fa6c7648f52aae91c0868e033a1c0868e033a12c9e91e9a7)),
  (54252,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0961d497e4b09612c2584b09612c2584b09612c2584b0960e29e44b09612c2584b09612c2584b09612c2583d48f4e31d8780aedb53316d6c60f49966d6c60f499632454905896)),
  (102,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0960e49d74b09612c2584b09612c2584b09612c2584b0961633504b09612c2584b09612c2584b09612c25812c5f0bf9c03dc88948b7456c9d550ae256c9d550ae23769354bb32)),
  (74,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09616a3994b09612c2584b09612c2584b09612c2584b09620d3624b09612c2584b09612c2584b09612c2585b8870a4a0133a488d2126524ca4ad136524ca4ad136158d51e3215)),
  (12,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b096112a644b09612c2584b09612c2584b09612c2584b0961802a44b09612c2584b09612c2584b09612c2584f6568a7196672ab5c717f338a252e28a338a252e28a834829aa9e4)),
  (1042,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0960c0ad24b09612c2584b09612c2584b09612c2584b0961239fd4b09612c2584b09612c2584b09612c25872e591212e32b2b620d247436b4d8d21f436b4d8d21f1ea664f3aa1)),
  (3484,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c258834cd99cbb712c5e8bb8f94b09612c258)),
  (4634523,.cut (fun u => fastBit 51 u) (fastBit 0xfffcfffdfff07551)),
  (3877235,.cut (fun u => fastBit 49 u) (fastBit 0xfffcfffcfff4ddd5)),
  (974310,.cut (fun u => fastBit 51 u) (fastBit 0xfffcfffdfff07331)),
  (1823188315,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffdfff70001)),
  (335833964,.cut (fun u => fastBit 45 u) (fastBit 0xfffdfffcffff444d))]),
  (⟨15, by decide +kernel⟩, [
  (20196,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c3f14b09612c2584b09612c2584b09612c2584b0acd2c3714b09612c2584b09612c2584b09612c2584b096159b7112c32c65a00274698d326f274698d326f2fea754eb28)),
  (394,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b02592c1464b09612c2584b09612c2584b09612c2584b09620d36a4b042dd2a584b0791662584b0791662584b051db4a58)),
  (34,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0ab12c2e44b09612c2584b09612c2584b09612c2584b0961021cc4b0b88e72584b025a0d2584b025a0d2584b08594d258)),
  (270,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2588349112237312c9b13613d4b09612c258)),
  (226191,.cut (fun u => fastBit 17 u) (fastBit 0xfffffffffffcf550))]),
  (⟨16, by decide +kernel⟩, [
  (37550,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09619bb3d4b09612c2584b09612c2584b09612c2584b0961b02f84b09612c2584b09612c2584b09612c2584b0961b02f827c258ad9bf2b66fce32532b66fce325338c94d782df)),
  (936,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0961211f64b09612c2584b09612c2584b09612c2584b096157a1d4b09612c2584b09612c2584b09612c2584b096157a1d55a72d5c2605709814d2405709814d2405349020d245)),
  (160,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09604b1e14b09612c2584b09612c2584b09612c2584b0961909b74b09612c2584b09612c2584b09612c2584b0961909b77389b0cd245334915223bb334915223bb488eed1e2ff)),
  (110336713,.cut (fun u => fastBit 49 u) (fastBit 0xfffcfffcfffcd555)),
  (1049194,.cut (fun u => fastBit 57 u) (fastBit 0xfffcfffcfffd40fd))]),
  (⟨17, by decide +kernel⟩, [
  (316,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2a24b09612c20e4b09612c2584b09612c2584b09612c2584b09612c2584b077d68a584b025a0d2586d6a68a32c928ada90b1e74b068188258)),
  (16464,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2994b09612c2c34b09612c2c34b09612c3704b09612c2584b09612c2584b09612c258532b0d61b7012c5f0be1da2f875ceb9fb2f875ceb9fb3b47ecfda7d)),
  (4,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c3064b09612c27a4b09612c27a4b09612c2684b09612c2584b09612c2584b09612c25860c9e93d268348e0dc1b057068c5188967068c51889660a2584b17c)),
  (1358378485,.cut (fun u => fastBit 15 u) (fastBit 0xffffeffffff70001))]),
  (⟨18, by decide +kernel⟩, [
  (132612,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c41a4b09612c2ae4b09612c2ae4b09612c2564b09612c2584b09612c2584b09612c25812c8090125a4b07fcffaa15629612c2a65629612c2a641e82905258)),
  (11748,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c1f74b09612c1f94b09612c1f94b09612c41a4b09612c2584b09612c2584b09612c258572add5b8964b0899133ac5149612c3095149612c30920869cd3a58)),
  (90,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2214b09612c28d4b09612c28d4b09612c37a4b09612c2584b09612c2584b09612c25851e88d119364b02584b1cc8349612c0ff8349612c0ff5c8ec5d8a58)),
  (308540,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c1ab4b09612c3054b09612c2584b09612c2584b09612c2584b09612c2584b0dd09e2584b0b4ceea5841ab144b1cd547068f5ae34b0cf0ba258)),
  (163236,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c1744b09612c23e4b09612c29a4b09612c29a4b09612c17a4b09612c2584b09612c2584b09612c25847ca694d17a834a794f2f253ca114227053ca11422705e49c138182)),
  (40762,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c41a4b09612c27f4b09612c2294b09612c2294b09612c2634b09612c2584b09612c2584b09612c2584fe8a514a636049fd3fa994fe819030d44fe819030d45323506a122)),
  (114,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c0964b09612c28d4b09612c2b14b09612c2b14b09612c28f4b09612c2584b09612c2584b09612c25851aac558a8f5668d91b1d346ca0d4197946ca0d419793a65e4bcbbb)),
  (2471885,.cut (fun u => fastBit 19 u) (fastBit 0xfffffffffff0f550)),
  (99499,.cut (fun u => fastBit 63 u) (fastBit 0xfffeeeeffff10117)),
  (1381964,.cut (fun u => fastBit 15 u) (fastBit 0xffffefeffff30103)),
  (728877449,.cut (fun u => fastBit 63 u) (fastBit 0xfffeeeeffff1111f)),
  (839529955,.cut (fun u => fastBit 19 u) (fastBit 0xfffffffffff07111)),
  (777743605,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff10001))]),
  (⟨19, by decide +kernel⟩, [
  (105716,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c33f4b09612c2584b09612c2584b09612c3144b09612c38d4b09612c2584b09612c2584b09612c258612284509c212cf35e6a192eceb5d6a243c8598b31bc372518a3200)),
  (57566,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c1184b09612c2584b09612c2584b09612c24a4b09612c1ed4b09612c2584b09612c2584b09612c2584bc744e8938834d05a0a67668b9172237700a314625256c9bd379ab)),
  (11534,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c33f4b09612c2584b09612c2584b09612c41a4b09612c1c24b09612c2584b09612c2584b09612c25849e9bd37938744798f31a323a580b01634ce778ef2a52f470ce18f1)),
  (8774,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c24e4b09612c2584b09612c2584b09612c24c4b09612c3284b09612c2584b09612c2584b09612c25812c9bd37aad6768c9192f54eca39473474c8678cf21b2fc80500a89)),
  (953881,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70001)),
  (728531,.cut (fun u => fastBit 55 u) (fastBit 0xfffeffeffff11f07)),
  (2619461,.cut (fun u => fastBit 19 u) (fastBit 0xfffefffffff07711)),
  (3500428,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70011))])]
def value5 : ℤ × ℕ := (-0x1a4681773800021229c88e5ffff7864ca9f1800000053ac5f100001434fbc3b4000050d3ef0ed00003bc89de34800003eda27a2a8001517724518000011c076680d0000639ffa31080001938fa4045ffff0fef75f7ea0003aaf011b8000000e15b0b471fffffca2abc45ffffa38c47d35bfffbf98b9f2e2fffffffffffffffffffffffffffffffffffffffffffffe258c02267fffffffffffffffff7686f1e5cfffff85b00482c000000000000000004afa1fedee000081e15c444fffffe4c87ebd1fffffffffffffffff2ea4d5301bfffffe881bca37fffef83ecfe15ffff58c9fe55bffffffffffffffffffffffffffffffedf57763341ffffc68534d0cfffffab4b59119fffcf9c14064f8000810084488e0003739fec91b0000692e6ab2900000c1291aac780001f74b004ae000143027b850000026d07022c00002382223568800034c79254b7fffce899f35fb00003c845306000001bbc4ee27efffffffffffffffff16f6c061598000875a09f1b1fff3a9cce3de8fffffffffffffffffd907e23ecc0000000000000000000000000000000000000000000034a04639238000698071c9580002e21bf454d00000000000000000ac76b560d800005fe07d406800031904c7a49000069fac59125ffff4f99b524580001ef597aa7c0003e9932b978fffda838fee56fffe1c87c15aaefffe0838731bb1ffffc4388395a7fffa113732ee800001ef466b00ffffa008a9d5a40000b24728ba50000160dcd5829ffff36c25c9d2000005ca512609ffffb8b809ba0800000000000000000000000000000006c0de8019fffd1dd02edf300001926d7230600006bc083ae7fffffffffffffffffffffffffffffff26f333ccae00021990cc9077ffff1b782ce0c00018c4e0954000015ed31efb23fffe6b69191f8ffffa3f84513a3ffff016be4d85ffffce949eba25ffffffffffffffffe89f1d609fffffebf1b37fceffffa257a27b47ffff921ffde6b00002db533b8ebfff625f580e8c7fffccf269f95fffffd3da6b2e8000024108b097fffff56658db14ffffe8a1f180960002366559825ffffdd629e1fc400044f203d07a0000ceffc89209fffffffffffffffff5502bda715fffd603c109ca8001fad12e138bfffcee06d4aeb000080dab7c480000763f36c7a000004142ba610bfffbdb537e88dffffe8566695dc00023bb416bea0000297a4bd8fa000000000000000001b3087ac2fffffffffffffffffece73ce5ca60001f0f06df218000164693d9c3fffc1eb96381a80005b17a931bffffaed9bce7fb0000bf9e83bd1fffeba06aa68cffffd93d41ee9c0000000000000000018ee56169ec0001d32811fdbfffffc038f3d89fffe7a73723e9ffff50cf7a0e7e000088b6c8ec0800000000000000000000000000000000000000000000000000000000000000000000000000000000000014d057ed74000001962b0f58000000000000000004f83a65ba00004baefef7d0000008a7a197000006c02afac4a000178ae4b0ec800013d87e0065ffffe3c43933a8000792ad18a1e0000fe3a0c4ee0000931f88bd0a000347c2fc1b70001063d6baa600000863e515fb000123f02808760002684921fc7800044e0073c36000047d9413b480003f597fe9540003f2108928800002b033467240000000000000000110938b9a33ffffdd9aad50affffcd6921bb67fff2b31d3128d000028e929635e0000f2308ede4fffd3edfb64c5dffffbc2be2643800017af632f2ffffc6247b1077fffc976e143494000556b1273a100004c5766f1abfff1f57105e8b000132134f7227fffe28fef9abbfffff0347096b5fffc1cc5b1241800000de50825e000000000000000003fbe60c902000101e811f967ffff1173e5078000194241fbcaffffb96a3e18cc0002a4c2bec10000000000000000000b2c9db4e77fffe984229c68000225536b1f1fffee03dbd4e6a000249f1f2ec77fffca00cddaa3fffcb24bc12217fff7139cc0bc9fff51da96c4ff0001189b8b4ad800000000000000000ebc71d3fb6000165368780700006849287ecc000169f12f2907ffee0aad5741ffff7ed013b48c00000000000000000075878f181000049b98512e20002dca2feee50001626013b46c00037e4b091f2000042a6cb18e3fffeb98d010fd0000461b39ea040005fe8c306770001b2a7e9c418000340da0eb8e80005350a15f5200019e849797cffff6651f28dddffff3a3f19ed200029d78a5d9080002399b0443100013675cdf0800000e505b76e50001004d4b23780000aeeb8225dffffea11267e040004d20d0fd6a00000be55594c7fffea18a1d7b38000ad11db47a000023a2ea9cd100002482de35740007a6d085161ffffd712a611a000000000000000000f0f986d5ca0004f7460e0488000148f6a607c00005a5e195d400007e7c7d477e00014d7d515b180002e150f066a000175fb5609200013b6fb37b48000033f5603cf8000894876e6240000891f529688000a24aef468bffffddda1947d8000dd89e1afb00001b6bc8f43c000001a40f1bb00001f54137ee000014607efaacbfffebe2b66eef8000b40bbaa8ec00021ec910727ffff7c536421b40002c9e16547d00000a52a1db46000286e5035b600008a1290cd2400007e79b663300006ab519227bfff6ee4d53529ffff74394e3afbffff7c2d100467fff51fa57802200006b18a387cffff58741250fbfffc799f9913e7ffff53e291b0e00007adce5aca8001535047501bfffc6fc95bd840000d0d3890efc0003306de2bfd00000000000000000644f1ad8c400006c92a41153fff76def1376efffeb9376fb4880013259baa0c2000000000000000004fc910ad40fffe0bc122c909fff71295e0fccfffd914b17f73ffffe7f68f236affff29df9b2b49fffcd2d4795de000058afd51b8400039fc90a262ffffc76244761c0000aa03765987ffff67f32fcbdfffd9f50739208000000bb255affffb3e92ffdaa000011cd9b7f83fff84a7a28c2f0000891218fc27fff46956e69d400001a32a3a773ffffdd7ef01b27ffff1553cb021fffd122432d6c80000000000000000000000000000000000000000000210217df8980000000000000000000000000000002f58e3f5240002f0f69834d00000de6460fcdfffc9f11b52758000f7d00e5c9000000000000000000173c3001640004fdca9a48c0000a9dc756767fffe78ad67e0b8000127f9fab8000007bd5d59e5000061feb1c53c00008d10d7e6b00002bfae6f013ffffb63bd85010000000000000000000000000000000281122c581fffcb5fe4094a0000000000000000000000000000000085d9ee643ffffffffffffffffffffffffffffffeb9cb9b986ffffede89be3e5fffb79c1b3bd27ffff7cbef3369fffcdc0b57a3f7fffd1b9e019b3ffffffffffffffffead3d278a480000035f3a819000055e4325c2c0001a527c576600003e65b5c2a80002cf2af79aa0000206936688fffff65dfe0863ffffb6d406cb000000000000000000000000000000006448f815a5fffed128018a3ffff98ea6d85ab0001bdb546a8a000017e25be5c800002b56975acfffffc741a8831ffffc3c79f2053ffffcc278d8f17fff4dff4011affffdc0e30ea49ffff6485bc55260000ccd50408effffefb406f6fa0000da68aa8f08002862980e7a000000441dd3d67fffc0e6492787fffc9c46b03ab00024fc1f56eb00000b0963d4d4000008f6203b3000005ac46266b00004d09a6e8b80001a7d8e7be700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,480673778936124)

def group6 : List Bundle := [
  (⟨20, by decide +kernel⟩, [
  (116,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c36f4b09612c2584b09612c2584b09612c2584b09612c3364b09612c2584b09612c2584b09612c2586268610c2a212c8a11419443490d2199b43490d2199b5b28310626d)),
  (426,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c25863d06a0d39a3242584b1164b09612c258)),
  (4183630,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70011)),
  (2201697,.cut (fun u => fastBit 49 u) (fastBit 0xfffefffefff4ddd5))]),
  (⟨21, by decide +kernel⟩, [
  (124,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09604b34a5528b19a9d079264944a3a294bf92c258)),
  (50012,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c1c14b09612c2584b09612c2584b09612c2584b09612c1984b09612c2584b09612c2584b09612c2584b0961ab2f280e258e01ed3807b502b033807b502b0340ac0dc82b5)),
  (146,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2314b09612c2584b09612c2584b09612c2584b09612c16c4b09612c2584b09612c2584b09612c2584b0960dcb1862ee0ce73d239cf484b31639cf484b31612cc584ca52)),
  (12,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c0f24b09612c2584b09612c2584b09612c2584b09612c2984b09612c2584b09612c2584b09612c2584b0960910b6834b49762b75d8add6cada5d8add6cada5b2b6955a55)),
  (723512,.cut (fun u => fastBit 49 u) (fastBit 0xfffefffefffdd555)),
  (473972,.cut (fun u => fastBit 49 u) (fastBit 0xfffefffefffcfdd5))]),
  (⟨22, by decide +kernel⟩, [
  (112,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0530bc89662e8451d92b7089d54f998834ce1b2a58)),
  (44,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0e7db38962de8451dae21d49d54fab08347c8eea58)),
  (142,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c41a4b09612c2584b09612c2584b09612c2584b09612c0964b09612c2584b09612c2584b09612c2584b09612c258)),
  (4136,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2ff4b09612c2584b09612c2584b09612c2584b09612c2bb4b09612c2584b09612c2584b09612c2584b09612c2bb8344d09a1c2268708e12d8268708e12d8384b616c27d)),
  (1884,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c3874b09612c2584b09612c2584b09612c2584b09612c2fb4b09612c2584b09612c2584b09612c2584b09612c2fb12c7dcfba103ee841081e83ee841081e84207a0f4246)),
  (262543,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffff7f00)),
  (466750,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0005))]),
  (⟨23, by decide +kernel⟩, [
  (13998,.square (sqDigit 0x4b09612c2584b09612c2584b09612c1774b09612c3ca4b09612c2584b09612c2584b09612c25c4b09612c2a24b09612c2584b09612c2584b09612c25c4b09612c2a24b09612c2586a6b21643a512c4a0940a13289c939290)),
  (2647126308,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffffff071)),
  (10482,.cut (fun u => fastBit 7 u) (fastBit 0xffffffefffeff700)),
  (1789677,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffffff070))]),
  (⟨24, by decide +kernel⟩, [
  (435235433,.density),
  (56966,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b06992c2054b09612c2584b08192c3574b09612c2584b09612c2584b0960d32054b0961033574b09612c25823c7f13cb5123c9e4fe35152ac819041a)),
  (2262,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b08e92c33d4b09612c2584b07c52c21c4b09612c2584b09612c2584b09611d33d4b0960f8a1c4b09612c25841ca7128b1c41c9454e31c12c720e424d)),
  (166,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b02592c2534b09612c2584b07e92c0d94b09612c2584b09612c2584b09620d25d4b09615b3d74b09612c2587aacf11b2551b69e8ba25b4b08b941258)),
  (186,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0c652c1c84b09612c2584b0e552c1f14b09612c2584b09612c2584b0960cbae84b09608dabf4b09612c258437068901b552ae404b2fb4b0ea883258)),
  (1611210630,.cut (fun u => fastBit 21 u) (fastBit 0xffffffffffccfd45)),
  (1295578860,.cut (fun u => fastBit 15 u) (fastBit 0xfffffbffffdff001))]),
  (⟨25, by decide +kernel⟩, [
  (1223792600,.density),
  (396332,.square (sqDigit 0x4b09612c2584b09612c29e4b09612c29e4b09612c2074b09612c2584b09618d28a4b09618d28a4b09620d3484b09612c2584b09612c1c14b09612c1c14b09612c2174b09612c25853c705451e653c705451e640e85da4111)),
  (77814,.square (sqDigit 0x4b09612c2584b09612c1954b09612c1954b09612c1b84b09612c2584b096161b9c4b096161b9c4b09614c2b64b09612c2584b09612c2044b09612c2044b09612c2fc4b09612c25832a811ce41a32a811ce41a370bf15b348)),
  (45442,.square (sqDigit 0x4b09612c2584b09612c2704b09612c2704b09612c1184b09612c2584b0960701b54b0960701b54b0961643654b09612c2584b09612c2f24b09612c2f24b09612c41a4b09612c2584e0bc8daafd4e0bc8daafd231069b28ce)),
  (258,.square (sqDigit 0x4b09612c2584b09612c2494b09612c2494b09612c1904b09612c2584b096100ad64b096100ad64b096054c1a4b09612c2584b09612c2854b09612c2854b09612c1ed4b09612c258492a156b109492a156b1093207b60d395)),
  (196668,.square (sqDigit 0x4b09612c2584b09612c0b84b09612c0b84b09612c2314b09612c2584b09612c0964b09612c0964b09612c0d84b09612c2584b09612c2484b09612c2484b09612c2374b09612c2587f09a20d2587f09a20d2584fe9e5ec258)),
  (65520,.square (sqDigit 0x4b09612c2584b09612c2794b09612c2794b09612c4054b09612c2584b09612c1a74b09612c1a74b09612c3aa4b09612c2584b09612c2734b09612c2734b09612c0964b09612c25846e8f584a5846e8f584a5815706883258)),
  (4176,.square (sqDigit 0x4b09612c2584b09612c1a04b09612c1a04b09612c0964b09612c2584b09612c2db4b09612c2db4b09612c3234b09612c2584b09612c1264b09612c1264b09612c09d4b09612c258620e28eaa58620e28eaa5883504cc6a58)),
  (42330,.square (sqDigit 0x4b09612c2584b09612c40f4b09612c0a14b09612c2584b09612c2584b09612c1864b09612c32a4b09612c2584b09612c2584b09612c0964b09612c41a4b09612c2584b09612c2581430699525881e258c32584b09612c258)),
  (11902,.square (sqDigit 0x4b09612c2584b09612c0964b09612c41a4b09612c2584b09612c2584b09611aa824b09613da2e4b09612c2584b09612c2584b09612c3fe4b09612c0b24b09612c2584b09612c25812cff94119c8342c9173144b09612c258)),
  (96,.square (sqDigit 0x4b09612c2584b09612c1634b09612c34d4b09612c2584b09612c2584b0960ab8fa4b0961acbb64b09612c2584b09612c2584b09612c1074b09612c3a94b09612c2584b09612c2582c641c7d09669aea5db41a4b09612c258)),
  (214,.square (sqDigit 0x4b09612c2584b09612c3da4b09612c0d64b09612c2584b09612c2584b0960849b94b0961d3af74b09612c2584b09612c2584b09612c3914b09612c11f4b09612c2584b09612c2587b4e44dc8961ac47d7bc1a4b09612c258)),
  (302,.square (sqDigit 0x4b09612c2584b09612c27c4b09612c2344b09612c2584b09612c2584b09620d2744b09604b23c4b09612c2584b09612c2584b09612c2484b09612c2684b09612c2584b09612c2584f89213a11c4689a11e3944b09612c258))]),
  (⟨26, by decide +kernel⟩, [
  (310182,.square (sqDigit 0x4b09612c2584b09612c2584b09612c30a4b09612c29e4b09612c2584b09612c2584b0961e9a6a4b096163a7d4b09612c2584b09612c0964b09612c1a44b09612c0fa4b09612c258614a78d20fa7a6b1dee27f4d49f53f915)),
  (161004,.square (sqDigit 0x4b09612c2584b09612c2584b09612c26d4b09612c2084b09612c2584b09612c2584b0960f73214b09616d1e14b09612c2584b09612c1f74b09612c2564b09612c3044b09612c2584da8212b3043dcb6a0d32964278594b0a)),
  (192,.square (sqDigit 0x4b09612c2584b09612c2584b09612c3534b09612c2f04b09612c2584b09612c2584b0960b20964b096135a814b09612c2584b09612c30a4b09612c1554b09612c2d54b09612c2586a6bc0aaad52c89ad52bac12ca05d611d)),
  (204,.square (sqDigit 0x4b09612c2584b09612c2584b09612c3344b09612c3dc4b09612c2584b09612c2584b096081b5a4b0961beb674b09612c2584b09612c0e24b09612c0964b09612c2cb4b09612c258668f704b2cb206df4bd8c36b4d9c61b92)),
  (290194,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2024b09612c33b4b09612c2584b09612c2584b09620d2c94b096147add4b09612c2584b09612c2584b09612c2e04b09612c2024b09612c25855c5d4e82ae12c8852c1ec3ce74d62258)),
  (165048,.square (sqDigit 0x4b09612c2584b09612c2584b09612c3d24b09612c2624b09612c2584b09612c2584b0960f1c1a4b0960ebb3e4b09612c2584b09612c2584b09612c2d64b09612c2de4b09612c2581bc938ed1d259ab652c24012c5c938258)),
  (56120,.square (sqDigit 0x4b09612c2584b09612c2584b09612c3ca4b09612c41a4b09612c2584b09612c2584b0961281934b0961968cf4b09612c2584b09612c2584b09612c3b84b09612c3124b09612c2581cc2587c19e4c060d2c3a463af8486258)),
  (72,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2414b09612c0964b09612c2584b09612c2584b0961952814b0961f8ab34b09612c2584b09612c2584b09612c2ce4b09612c3934b09612c2584df068f111d30c2fd2c32845e7f4c4258)),
  (493077234,.cut (fun u => fastBit 39 u) (fastBit 0xffefffccfffff701)),
  (7369600,.cut (fun u => fastBit 53 u) (fastBit 0xffeeffccffeefd4d))]),
  (⟨27, by decide +kernel⟩, [
  (656,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c1774b09612c2584b09612c1624b09612c2584b09612c1d84b09612c2584b09612c2584b09612c1624b09612c1d84b09612c258772b0d619a7772b0d619a7834cb596a26)),
  (318,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c1c54b09612c2584b09612c2204b09612c2584b09612c2844b09612c2584b09612c2584b09612c2204b09612c2844b09612c2584d2790f22e84d2790f22e823f06a0d348)),
  (5273246,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffeff701))])]
def value6 : ℤ × ℕ := (-0x2f36b8cef3fff0878673ace800041d48cbb1400010b3379f1efffffffffffffffffffffffffffffffffffffffffffffffffffffffffdce9355e3cbfff7dc9c8c1977ffce74d1c6abdfff955156fdda8000000000000000012edceb9ee000000258a1613fffffcf2fd1958000575736b1740003084ea00fb0002295b38fefffffffaeeba7e6fffff81996293dffffff483058cfffff22a8547c800001572da7c67ffffffb181adfffffdfa4a5cea0000071fcc15bbfffff866cd702000000000000000000003437696800045792d2ea000000096360440000001378760e000000000000000000000000000000000000000000007a749eb1f0000058e4693ea00003c6fe4d2900004db335448d00001fe079fe540001632bd8256000002354405cc00036d72cd0410000d365f47b500003237f7924400005b4737d604000000000000000012022059008000000000000000004206832538000000000000000000000000000000480bd8ce2200003dbcefedca000219b26214c00000000000000000142095dcd97ffffffffffffffffffffffffffffffffffffffffffffff87c8f1600002b5afa7a77fff907759cc157ffffffffffffffffc11f76b0bb000003bde4f2ffffffff33dec3d7fffd1fda58429ffffa9644604f7ffffe72b9b80fffffff87c8f15ffff9796fc3d4c00118ddaa27c9ffff26e3fa6920000022a6f27728000069f80c037ffffe68fcd1a40000002296dab40000009a845b4000000000000000000000000000000000000000000000000000000000000000000000000391e9a2317ffff5698a767800000145eccc87ffffff91d5a1c000000000000000000000000000000000000000000000032c6293e000000000000000000dbbb161a1fffba521769767ffcdc2262bd7ffffa4641a2a3b7fffff60772191fffb249ca5544000000000000000000000000000000000000000000000004b3c8767fffffffffffffffffffffffffffffe93a5847872000566cd1b5640000000000000000000000000000000a49e2a34a400000000000000000000000000000082d9d8237b00001204b0fc73fff94b4ca1aa3fffd502b050fdbfffd7fb63dd40800070bd330161ffffffc4abb340000002575bbaa000161748520dffffffffffffffffffffffffffffffd535a78fbc8000ccc72b677800001ec2738d51fffe40acaab91ffffffd0bd5aaffffffffffffffffff51326f377bfffd229b4645f80008188fc9e7c0000000000000000000258a1614000217d836b540000d7c595a8f0000d298b0be7000006e4b919054000c3fb66a697fff8de1b9af704000000000000000011709ed502000000000000000000691e561503fff906f4a8c47000107d62c1073fffe724a30b857fff483c3d5857fffb77e06d7d5ffffffffffffffffffffffffffffffffffffffffffffffcd8dfe187ffffab8c24893fffffc1903e4b80004c152f9730000180030aeadffffee084108fa00003c4b95cd18000a7a05031e80001358e4c73b0000000000000000013c67943848000428ac6a24a000515af4072000015a09dac17800048dbdeac780000bd8dd810b40000659661ed780007feaef0060000149c919b940000400ef29dd80000a6a4425cb8000511bbfe5adfff338fef188400000000000000000000000000000023fa4c280a7ffffed9e71be800003e050c96000000903058d5e00007008a874a9fffa5d1ab0e5900001c792fac07ffff1a125f4f7ffffe5828d08c400082aed386d100013db37300e3fff7651faae160000a9b5b3197bfff70ac47feb0ffff1dad0757940000f63afd98cfffff29ec620620000013b4a39fffffffffffffffffffffffffffffffdbc74975c69fff1af96dfc177ffd82b1d5b7c800025c143e666fffd75202e355ffffa06c5f2426ffffffffffffffffff827d339117ffee7064f7825fffb7ac63508300008b61dc5d77fffdcbcd492c3ffff8eed65992c0002699888b0900011c1da4d2c7fffe82883c501ffff34bea0d23c00000000000000000df4ebe62780000443eb9f83000058e999fcabfffb5ac919ef980012107bc5287ffeddf436994000001ea9e9850dffff928efb5190000429827ed220000c5d24838dffffcead8be488000042be2297600001bea0379f800011dea5d3b380006dd16b097ffffad5f30cf480001780b4f7d600001052d91212000000000000000001fbca5755f80006216f2eeb00003facf195150001f142950ab8000000000000000004f85ae523c000000000000000005efdcaafbc0005533c33fc500040ab994895c000332fff180a0000b8e39526f000063fe664fb6000301304476affff1388df8b98ffffea7eaa0f71fff9c73f9fb13fffec440255f0bfffffffffffffffffffc5c7671dfff8943985bae000070ebd457c20000ad43993f27ffd7d095a6a6bfffc43a69bde9fffea0158d588dfffd159355128000089a761c56c0000508c448f2800135ff3f36a00001098d89376800017188f3b95ffff6b35ed29a00000021471c55fffeb537e6e0dffffffffffffffffffffffffffffffe678acc58c600000000000000000001679c065fffaec30b34d600019f3fa3e68fffffffffffffffffed272bb710800021b010984fffff58ed4af62c0003820830a80ffffa572f67fc4000738d0dfc71ffff590db0ebbc000043a0f0dbd0000d55512a259fffe9d364788d8000366ce788b80005347793612ffff2f16b3c59ffffc40a1e64f3fffd47899be7b0000154bfb4f077ffdaab0303027fff92610075410002076554aed7fffbae80104f90004819dd8cee0000b1f4adcc080004022f11a5400015a35afbd058000ca58f69055fffb9d90b479dfffcfdca4681240005882247c4100018c56fb1443fffa0bb5ab386fffe502b67a30000008e7cc7fb4fffcb827b2b510001222556fe3e00014dc69b15f800022b210a64100013046b512fdfffc1aef5ad4f8000974659f490000254c07e938ffff180b42cf58000101073facffffdc7f133bd17fffffd39e33607ffe3e9cb3860fffffffb0e92407ffffffffffffffffec24092ec8fffffffffffffffffd9e5f3620500006848dcde7ffff957c71c543ffff5a4a13b3b3fffe976bb59790000c73f5e41bffffacefcbe485fffdebf5accfc1fffb1111752067fff0c8915b744000014cf2793a0000f8e60bb9a1fffd443af2811ffff2a26aa447bffff11482b2e9fffee53fa484bbfff90d9a9e96f800107e0421b23fffdea2ac65140000809bd7102bfffca65c97ee30002cce090861000000000000000001b33f24c0500000000000000000000000000000000000000000000083c7fad05fffffffffffffffffffa9d0b18fdfffef3d2e3fa5800037b43952d600029627323648000ceaa3695a40000e1a83a840ffffe16410d7f00000fdcbfeb1800039f5e9978c80000c09b6a206ffff9f0cb6320a00023781007b68001c4d8901a47fffb578718afa0002ac801f3d1bfff590baceb91000343780dbadbfffffffffffffffffe4e3ce678dfffe92efe565f00006f0edca83800095d24bd3dcffff5304f0e6dbfffd60fb0f1c0000182d5776f84000000000000000001fbee524b00002562121dff8000960e87a176000856af4822c0000354aa60b020002bc7842310000126452015e00001ede1898f08005685c25a35c000054a8f436100023c2ad8e423ffffdc1aa32f800020c523e679bffffffffffffffffffffffffffffffffffffffffffff96f99e9b500003a4b483f96ffffca93019ad4000000000000000010ca21f2479fffb9cd042dbb80000000000000000000000000000000000000000000000000000000000000000000,675403175001440)

def group7 : List Bundle := [
  (⟨28, by decide +kernel⟩, [
  (161352,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0ce12c27d4b0c9d2c1894b10692c2134b09612c2584b09612c2584b0960851e74b0960f39914b09612c25864f068c4a136c4b61131ad5b0cd0d6a4e)),
  (26972,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0ac92c3604b09cd2c2ad4b0c412c2484b09612c2584b09612c2584b096125ab84b09615c25f4b09612c2584e6c4156a4832c2586821e12c7450f146)),
  (302,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b031d2c2814b09612c1334b0c4d2c1d24b09612c2584b09612c2584b09616e3984b0961cc2e24b09612c2584b0c4c999d253e7fdff1c83fe258e42e2)),
  (530,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b02592c0c94b07192c11a4b09612c2584b09612c2584b09612c1664b0961a52584b09612c258834ba9f3b964b085d2c165532961a5a58)),
  (1210024,.cut (fun u => fastBit 21 u) (fastBit 0xffffffefffccfd4d)),
  (2053370,.cut (fun u => fastBit 25 u) (fastBit 0xfffffeffffdcf0fd)),
  (2716655873,.cut (fun u => fastBit 47 u) (fastBit 0xfffffaabffdff105)),
  (5773000,.cut (fun u => fastBit 47 u) (fastBit 0xfffffaabffdff117))]),
  (⟨29, by decide +kernel⟩, [
  (90370,.square (sqDigit 0x4b09612c2584b09612c1984b09612c1984b09612c1d34b09612c2584b09612c2974b09612c2974b09612c30f4b09612c2584b09612c2974b09612c2974b09612c30f4b09612c258330a5d4ba95330a5d4ba953a6c3d87c1a)),
  (170,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c1c34b09612c2ed4b09612c2584b09612c2584b09612c2ed4b09612c1c34b09612c2584b09612c2584b10684b2584b025a0d2584b09612c258)),
  (37368,.square (sqDigit 0x4b09612c2584b09612c41a4b09612c0964b09612c2584b09612c2584b09612c3604b09612c1504b09612c2584b09612c2584b09612c3604b09612c1504b09612c2584b09612c25812c540a8258834d81b02584b09612c258)),
  (35592,.square (sqDigit 0x4b09612c2584b09612c0964b09612c41a4b09612c2584b09612c2584b09612c2534b09612c25d4b09612c2584b09612c2584b09612c2534b09612c25d4b09612c2584b09612c25812c94d299b78349752eaf94b09612c258)),
  (118,.square (sqDigit 0x4b09612c2584b09612c1ff4b09612c2b14b09612c2584b09612c2584b09612c3de4b09612c0d24b09612c2584b09612c2584b09612c3de4b09612c0d24b09612c2584b09612c2583fef79ef41a562348690964b09612c258)),
  (414,.square (sqDigit 0x4b09612c2584b09612c20b4b09612c2a54b09612c2584b09612c2584b09612c1cd4b09612c2e34b09612c2584b09612c2584b09612c1cd4b09612c2e34b09612c2584b09612c258416734e6c1a54ab8d718964b09612c258)),
  (7292,.square (sqDigit 0x4b09612c2584b09612c2824b09612c2824b09612c41a4b09612c2584b09612c2634b09612c2634b09612c3034b09612c2584b09612c2634b09612c2634b09612c3034b09612c25845c93526a5845c93526a5812c6b4d6a58)),
  (624573,.cut (fun u => fastBit 1 u) (fastBit 0xfffffffefffefcc4))]),
  (⟨30, by decide +kernel⟩, [
  (63772,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2d74b09612c35f4b09612c2584b09612c2584b09612c3624b09612c32c4b09612c2584b09612c2414b09612c1e64b09612c1234b09612c258214ee1dc2a55922584b14e3fc664cc9c3)),
  (105196,.square (sqDigit 0x4b09612c2584b09612c2584b09612c41a4b09612c2a14b09612c2584b09612c2584b09612c2ec4b09612c2644b09612c2584b09612c2c04b09612c28a4b09612c2834b09612c258512640c818c392a614c2113bc608c1158)),
  (1058,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2774b09612c2b54b09612c2584b09612c2584b09612c2e54b09612c1f34b09612c2584b09612c22e4b09612c3264b09612c2a84b09612c2584eab31662663309a534a9b8348650ca52)),
  (806236,.cut (fun u => fastBit 7 u) (fastBit 0xffffffefffeff700)),
  (3064226,.cut (fun u => fastBit 39 u) (fastBit 0xffefffeefffff701)),
  (2204870,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffefff071)),
  (123891,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffefff033))]),
  (⟨31, by decide +kernel⟩, [
  (69220,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2d14b09612c2584b09612c2d14b09612c2584b09612c35c4b09612c2584b09612c2584b096070a4a4b096109b714b09612c2581c292909b712427c8c4b51312d45bc41a)),
  (102,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c3e44b09612c2584b09612c0cc4b09612c2584b09612c2584b09612c2584b09612c2584b0961522754b09616d4184b09612c2584188eceb0984b09604b1ac834c112c258)),
  (766506,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffdff001)),
  (4211756,.cut (fun u => fastBit 57 u) (fastBit 0xfffefeffffdcf4fd))]),
  (⟨32, by decide +kernel⟩, [
  (116,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0960d8c184b09612c2584b09615f1464b09612c2584b0961a02d54b09612c2584b09612c2584b0961800964b09612aa564b09612c2584b2950721903dedc0ba9de794c7d2c258)),
  (41688,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0960c41674b09612c2584b0960eb1c14b09612c2584b0961ad8964b09612c2584b09612c2584b09612d25a4b09617b1464b09612c2585aebb12d254652d28dbb702ad0612c258)),
  (36,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0961c036b4b09612c2584b096188b054b09612c2584b09620d23c4b09612c2584b09612c2584b09612aa564b0961b52474b09612c2583466bd2e25825e50ca02691309d12c258)),
  (10344,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0960cb2954b09612c2584b0960cb2954b09612c2584b09614dac14b09612c2584b09612c2584b0960cb2954b09614dac14b09612c25832ca554dac132ca554dac1536b04bdc1a)),
  (1331705,.cut (fun u => fastBit 57 u) (fastBit 0xfffcfcfcffdcf4fd))]),
  (⟨33, by decide +kernel⟩, [
  (1632,.square (sqDigit 0x4b09612c2584b09612c0964b09612c2584b09612c2d24b09612c2584b09612c2d24b09612c2584b09612c0fa4b09612c2584b09612c2d24b09612c2584b09612c0fa4b09612c2584b09612c0fa834778ef3b63bced9db258)),
  (192194072,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffffff00)),
  (386724,.cut (fun u => fastBit 7 u) (fastBit 0xfffffefffefffe03))]),
  (⟨34, by decide +kernel⟩, [
  (23892,.square (sqDigit 0x4b09612c2584b09612c1394b09612c2584b09612c41a4b09612c2584b09612c3884b09612c2584b04e12c1a94b09612c2584b09612c41a4b09612c2584b09612c22b4b09612c2584b09609c1a927306a0d22b7106a4d4ad4)),
  (168,.square (sqDigit 0x4b09612c2584b09612c1f74b09612c2584b09612c2724b09612c2584b09612c1544b09612c2584b05552c2de4b09612c2584b09612c2724b09612c2584b09612c41a4b09612c2584b0960aaade3ee9c93941a2a8b796f3a8)),
  (22628,.square (sqDigit 0x4b09612c2584b09612c0964b09612c2584b09612c2984b09612c2584b09612c10c4b09612c2584b09612c11f4b09612c2584b09612c2984b09612c2584b09612c2a04b09612c2584b09612c11f8348610c210748e45c8a58)),
  (5288,.square (sqDigit 0x4b09612c2584b09612c0ce4b09612c2584b09612c0964b09612c2584b09612c26d4b09612c2584b09612c2d84b09612c2584b09612c0964b09612c2584b09612c0964b09612c2584b09612c2d87c506a0d41a486760ec258)),
  (174,.square (sqDigit 0x4b09612c2584b09612c14d4b09612c2584b09612c35e4b09612c2584b09612c41a4b09612c2584b09612c23e4b09612c2584b09612c35e4b09612c2584b09612c13c4b09612c2584b09612c23e6c6548a937412c9c939258)),
  (106,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c0ea4b09612c2584b09612c2584b09612c2584b09612c0964b09612c2584b09612c3c64b09612c2584b09612c2584b09612c2584b09612c41a4b0f18752584b10684b258)),
  (5910508,.cut (fun u => fastBit 7 u) (fastBit 0xfffffffffffffd01)),
  (588622168,.cut (fun u => fastBit 43 u) (fastBit 0xfefffefafffffc71))]),
  (⟨35, by decide +kernel⟩, [
  (38,.square (sqDigit 0x4b09612c2584b09612c36a4b09612c2584b09612c0964b09612c2584b09612c0964b09612c2584b09612aaf34b09612c2584b09612c1944b09612c2584b09612c3934b09612c2584b09612c3936d46504b39312ce4d79a86)),
  (354,.square (sqDigit 0x4b09612c2584b09612c3174b09612c2584b09612c25b4b09612c2584b09612c25b4b09612c2584b0961372304b09612c2584b09612c2584b09612c2584b09612c2244b09612c2584b09612c22462e9612da244b689118096)),
  (1228035,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffffff00)),
  (836471,.cut (fun u => fastBit 37 u) (fastBit 0xfffefefcffffff4c))]),
  (⟨36, by decide +kernel⟩, [
  (7130,.square (sqDigit 0x4b09612c2584b09612c3ee4b09612c2584b09612c1364b09612c2584b09612c1364b09612c2584b09612c41a4b09612c2584b09612c1364b09612c2584b09612c41a4b09612c2584b09612c41a184de9bd0966f42584b258)),
  (44,.square (sqDigit 0x4b09612c2584b09612c41a4b09612c2584b09612c3d64b09612c2584b09612c3d64b09612c2584b09612c2c74b09612c2584b09612c3d64b09612c2584b09612c2c74b09612c2584b09612c2c712c3686d1e91b47a4f4a58)),
  (2654233,.cut (fun u => fastBit 7 u) (fastBit 0xfffffffffffbfd01))])]
def value7 : ℤ × ℕ := (-0x717b09e782000000000000000001325d36a2f8000000000000000000000000000000000000000000000000000000000e528c6afea00029d61be17c7fff9bad9662280000aaf49d1c600002151ac3c1c0003510acd3baffff1a7fd779e000022596ca1e100000000000000000088d1727f47ffffeb0fdd358000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ff9212000000000000000000000000000000000000000000000000000000000000000000000000747d630c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152685a2e60001447d84cf400004cc8a2b19e0000157f7637b00000000000000000019177e48b00000000000000000112581268100001568c8848c000000000000000000000000000000111d439b1a80000000000000000239b85977d000000000000000000000000000000000000000000000d83fe2f3b80024b2aa56455fff9d0b633dc6fffffffffffffffff7e11ed8e677ffffffffffffffffff1d38608f7ffffb25921d700000009386b237ffff743e842140000520839ed47ffff57be4bb94000c599e62e58ffffecfc4cee77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1206c9575fffbf342f1aeefffff02a5152effffd3aaff84f47fffa5bdd408bfffffdaff29ef07fffea3c20739bffffac206beb7fffff6ff435f13ffff55b38b208ffff7635e73f07fffc62bbdb1ceffffd8fa7b5c7bfffffffffffffffffeb5192ff2c000000000000000011c4b35ad780000000000000000000000000000000000000000000000031fafd20000bb74485cafffffffffffffffffffffffffffffffd19bf645a00000000000000000000000000000002b0f502885ffffea02c41111ffffffffffffffffffffffffffffffffffffffffffffced45508fa000107d862ce47fffdc996fb71ffffe40331084500007df7fc5753fffeb6247d4c90000446c6ec8e4000062ded3362ffffd78d1853a7ffffffffffffffffffb81ead606000008aa1f57400000000000000000000000000000001203b6ad7bffff54bf3a687fffffaf1c6f59e0000974422bb7fffeb5ed2621a3fff3c2a90b97a7fffcc25f4a88e000053f2b2a6f000068ab0720b3ffffffffffffffffda41fc32f3a0001d8ff81ae9800076d8cd092800025e72ea04effffde04409579ffff2966c9d9fffffc5bd123793fffcf1787dce680000000000000000000000000000000000000000000006f5068d800000e4dfd4390000024b0b397000000d6e3835860000f9cd1eb6a00001c79381bf0000022b4a745c00000acd70caee00006ec5dd62400000254e496300000001bfe4848000000f3ecace000000feadf11000029ed970a440000000bedb1c00006f8c8de5c000000000000000000433b171235fffac995b0cdaffffe092289953fffd1be560b7cffff9035dba913fffbae6099b0080001e63acf7d2000074c0394d580004cfa154c8600004aa5366c00000383129805000000017db638000048c92855effffa8ba18beba000088cfa5e936000000feadf1100003052f0dffa00015bdfa9cb27ffdcbe61ba4edfff4c4316931dfffdf521ae248c00028e2fb8f0effff227d398b62000114abe5444800022739fe0ce000185606c3ba7fffdb4f7309a00000e2a003a39000032d4016d8200014bfac9f3f000025dc83a12000026db910be2800174a551489c0008b5ec2fd3d000002686ed3c8000077f80053b8000261925840a0000d3353a9ec7fffedd82b999c00006308dac3100006ad577e96bffff90fad1845000011f280518c00000000000000000fc994158d2000000000000000001affd225d7ffff1750b38b57fffce1856de180000f0e4929648001351c7bae57fffde167117e980001fde8e7d6bffff6fb498d8f7ffffeaf941b81ffffe170dea17800010e7b018e0000067cde7ce57fffea3ee2a38600004f83a29fe7fffb961676cb3fffc5983b53f47fffffd2bc3957ffffb37a90c937fffffb4d3811dfffd938b2f011ffffffc94e64edfffddb0e3f8980000156bff5ea0000012aaca37fffffb097dd7e7a00001f5830d57ffff85a3e74ef5fffe4793d71ee000001a78b33be0000d546ca5527fffc69c41e81600013e3900e5f8000061e233af1fffc5980815507ffffb670c028e00001ce213a1a0000209fae46e400000020e8144ffffe2e4ff0e12000254835d1677fff6767cc3e200000a24bdfc4b0001836b98e39c000340988ed8880008f1b08adddfffde38a33a070000541f5ac451fffe9efb0e2d3ffff7934771cfa0002fb954fef3ffffb02333341dffff94ca1dba280003335d53dd9fffc11bc0e6347fffffaaa95f97ffffcfa552c8500004cc9067c90000051dc4f412ffffd691914a63ffff806f05855ffffb3d0cf4cb7ffff35171280dfffffffffffffffffffffffffffffffbe94b0c26200001fb81af6d00001278cf191bfffffffffffffffffc8c84fdffdffffa47b11cfaffffe8432dea120000bef498d74fffc73f9e0c4940002a0483c4b7000159664b95f80001d7077bec07ffb332ae09bbe00024543ee86a8000423b1fd61ffff0e6461c91bffffc3361e9797fffd73ceac4a2fffdef64210bc60002f47e4e489fffcaab58158bffff982dcd00cc0000000000000000006735178887fff6cbaf7904600016c201c9d2000005d42b8565fffacc90d89cb00015c6470956bfff61e3aef3f77ffd07efa590540002dc0facb028000c57368304dfffb33f4c60bb7fffaaf0cba1ffffffdc699718100005b0be7b48a000417c36d4b77fffc657dd997c000387beffa510000b13151cecc0004adb1267a60000a997c6834bffff9333279b4800050bcb52515fffbc9e204baeffffaf0d432d5dffffffffffffffffffffffffffffffe07741d7f180000edee56839fffef211b4c09ffff33b245bbd3fffe59eb65e848000f7fb7901160007827b41f1c0001a5394ba861fffd1cbd7c8f9000043c336156800028bb2ecbc30001056e0c9c08000248ebf35808000b0ee85bf82000611b7e132f8000be6481a2f00000c453c1435ffffc6b0aa6953ffffffffffffffffffffffffffffffffffffffffffffc6b0aa6953ffffffffffffffffffffffffffffffffffffffffffff7594b161e1fffb905008aba8000074785cf600000aeacafe9dffffe916b4825e0002c5ca1b3ddfffedc36bee8f60000955fd1b1f7fffcd3db0887400008618c9d3200020427a95cda00010be74cead0001d313993e75fff6406fdd3e97ffda77c3278a5ffff490722644fffffffffffffffffffffffffffffff106c4c6d5a000000000000000001e037fe86bfffaa7a6f5f52ffffb1102f03c7fffe92cc2fbba7ffdb39cd0d21e00002307f67097ffcc04308a4e5fffee36acdf3e0000475dac07820000fbdca4f387fff1f7f17f789fffcfe4f4b510ffffb4640a69adffff0facdc5657fff05b1a755b3fffe4482fa540ffffe26eb3ac79ffffff7a5654a7ffee7e564b1f3fffd4ee3054a600000000000000000069fb663ea000005157aa5d7ffffc233e29568000538156f757fffdc337bd555ffffffd21ee3adfffebc021f5b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,328263755398854)

def group8 : List Bundle := [
  (⟨37, by decide +kernel⟩, [
  (223285977,.density),
  (32508,.square (sqDigit 0x4b09612c2584b09612c41a4b09612c38d4b09612c3c94b09612c2584b0bb52c37b4b097d2c2f24b0a912c3fc4b09612c2584b096128b2f4b0960e1aa64b09610636d4b09612c258246828df2da12c6049a9d61ce50c5a258)),
  (6310,.square (sqDigit 0x4b09612c2584b09612c36c4b09612c2b34b09612c0964b09612c2584b04f92c2604b080d2c2504b10692c2584b09612c2584b09610196e4b09609f3424b09620d2584b09612c258566d09282586d85b93025812c9612c258)),
  (88,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c3a14b09612c2584b09612c1344b09612c1344b0e852c28a4b09612c2584b09612c2334b09612c2334b0961d0be84b09612c2584b08cc9a0964b08cc9a096742fa145258)),
  (82,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c1244b09612c2584b09612c36a4b09612c36a4b04912c28a4b09612c2584b09612c27a4b09612c27a4b0960923e84b09612c2584b09e9b50964b09e9b5096248fa145258)),
  (16442,.square (sqDigit 0x4b09612c2584b09612c3474b09612c3474b09612c1724b09612c2584b0d1d2c1724b0d1d2c1724b05c92c33c4b09612c2584b0961a39724b0961a39724b0960b933c4b09612c25868e5c8b933c68e5c8b933c2e4cf19e096))])]
def value8 : ℤ × ℕ := (0x1c842548fbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeb492232c7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9d78f5b25000068a665b5ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064cbba101000000000000000000000000000000000000000000000f3d450dc5ffffc8c6b092fbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe6dce16d680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000499d0bcb3ffff8775878797ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff507a60dae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000954c2b4247fffcf4d7b08fe00000eff87b03000000000000000000000000000000005ba790d8600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057a3752777fffd56d840c87fffff7e24a89980000ce76bfa34fffffffffffffffffe942347043ffff46b35bc47c0000122856945000000000000000000fe53d4a9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000112169eec800000000000000000000000000000000000000000000000000000000004a46492affffffffffffffffffeffc2146dfffffffffffffffffffe61872ae1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb6488e4bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220467e7e7ffffb2b5f978d800002c8fed2b5fffe364fa4343ffffef214a88ae00001651b8d2fa000000000000000000000000000000000000000000000000000000,42851179678750)

/- The packed code assigns each occupied unordered pair of traces an index.
Zero is reserved for absent terms. The remaining arrays give the eight
vectors, the lower triangle of their Gram matrix and relabeling witnesses. -/

def pc : ℕ := 0xb4027006800e000000000000005e015253e6000d000000000000000000000000000b00000000000000000000000000090000000000000000000000054000000000000000000000000384c0060000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b262b95a8406c00f00000000000000600002600640000000000000000000b14a43c5c80c000000000000000000023005800a0000000000000000000223a0000800000000000000000002100500070000000000000000000000048005000000000000000000000004400400000000000000000000000000020000000000000000000000000001
def pz : ScaleData := [(3254,0x79889787f70688297466e72c92a8897cd8dc7f58437927e484d63e7767858c47bc7627ef8ab7948847ec6c56bd7af7329148308397f779a7c17568418fe84582f8837c395172f88b7198607f6800), (1702,0x8d87bf72876d8ad77170a7cc94d7fe7cd6d974c9447d263e88065075183064584599197a77b7756bb6d99a78eb8df8fa8cb70b9337c477693a83d84f7eb8cf7ce6d47f796680f7a07fb8227c2800), (2132,0x8047f58208368487f98da74f7c27659c28dd68c81b8c67bd8127687978b777371b78580a8a976a8956bd7838598df8d976790d7137f378078e7728287ce82289e79b8968228b582676380e86d800), (738,0x7707f37f671688a88d82689a9c27c48aa9528278907158448328447f881280a8667a37486668397df7be8bd8507fd7c56a89097546928f469e8328af7d689667c6c891785c6686d39648ef810800), (672,0x8157da7b863e85b71785f77f8ae7698e58758557788ec7af7de8647e48ae7698e580085e8758557788ec7af7de85e6848228647e482080185184e7a28707818b285067c83585067c83587d8ba800), (186,0x8839387bd87291889c7e086076b7a07097ee8e37da78b8d97c37d76ad76b7a07098a58be7ee8e37da78b8d97c38be7a48a27d76ad63e7f679d6838a469c7677cd92a7567b592a7567b5949936800), (130,0x9c27cc76a8a37558b76f87ee7a47c08a67a27ff7e88607f089d8987d67a47c08a67a687e7a27ff7e88607f089d87e6e87e28987d670973f7c88247789618b87897dc8656d97dc8656d98ea775800)]
def pg : Array ℕ := #[
  0x800000000000,
  0x8000048800be800000000000,
  0x800006b1444c800001c5a370800000000000,
  0x800013e8938c7ffffe9a186a7fffff029c1a800000000000,
  0x80000f47d3627ffff36fa4687ffffcc7d2aa7ffffd10a6be800000000000,
  0x8000153b40587ffffea994067fffff5c39f07ffff99d76f0800004309e54800000000000,
  0x80002465bb2a7ffff204eefa800003a1b6f07ffff254ce36800007fe84e67ffffe15ce7a800000000000,
  0x80000d714f987ffffc8cce5c7fffff119c6c800001e71aaa8000033367067fffffa754b67ffffedd8532800000000000,
  0x80001349b3427ffff722f9767ffffbf8ecd67ffffec2b51a8000084379be7ffff76a9e9a7fffff5de6fc800001ac5738800000000000,
  0x80000be25c6a80000672b6827ffffaf9e6c88000010f956e8000090d2bc6800004e417ec7ffff56234fa7ffffd64e0f68000036af3c2800000000000,
  0x80000793297e7ffffcb682cc7ffff7fe9726800003e3c55880000c3803087ffffaa4e97c8000006dae627ffffde94642800002c6a17e7ffffd7875c4800000000000,
  0x80000fd3800880000300a372800002cf25f28000076529747ffffac08c2880000f2e230a7ffff45c1e6a80000692d14a7ffff4b284ac800004075b947ffffe25e4ae800000000000,
  0x800003cc685e80000103f436800003dcc9607ffffd5ee1567ffffc9c514a8000031d474a800007f942b27ffffb8b0df07fffffe7874c7ffffef710b480000346515e8000001066f8800000000000,
  0x80000a84a5707ffffcfc048a7ffffa41d22a7fffff05e9707ffffb2cbd5e7ffff9f110887fffff6583767ffff717bc06800001cd39827ffff902554480000b9a0c547ffffc625d567ffffd3f4bd8800000000000,
  0x80001254ee10800005f45a6e7ffffdfde3a67ffffe34ea488000029934e880000245640c7ffffb1cd76e7ffff8d33636800005be3fe8800006b5fd9a7ffffe439af27fffffc6c65c7ffffbedaeee7ffffca47d70800000000000,
  0x800008f0c75a7ffffb00d0f080000558dc187fffff0468107ffffb25c8f27ffffc87d8ec7ffff939f9167fffffed2a24800001bd5d067ffff535088e7ffffca01ee07ffffa98fb6a80000b775d827fffff94b6087fffffa540ae800000000000,
  0x8000090dbb7c7ffffdb8c27a800004ca8df68000014972607ffffbd801de800001afee567ffffc65963e800006eb15cc80000578da127ffffb9442bc7ffffcb3b7708000053a59aa800005484d147ffffbf7de947ffff9d355f47ffffeea40ba800000000000,
  0x800013f32112800002eda1fe7ffffcaec0e880000f7e761c80000540601c8000002efef4800005133bd6800005b557d27ffffd2b94147ffffc4f36127ffff97540d880000d7943107ffffa982458800000b88f8a7fffffa4d3b67ffffe6ffebe7ffff939e99c800000000000,
  0x8000136b3f467fffeec947f87ffffcbd0d3c800000baf6c87fffefe3a0067ffff92870c8800001700cc4800001b6cb127ffffe2f92ac80000327895a800001baa0e0800006ad80d87ffffc5f820a7fffff41595e8000001ccb427ffffca7d8a8800003f0a2f0800005cd01ec800000000000,
  0x80001b7ac0da7ffff44fa82e80000ff26d9e8000035dced07ffff685cb1080000a9cd9387ffff992e30e800001e0f77680000e34064280000489029a80000476c7d48000082bffcc7ffff48dc77a8000175d8cc47ffff86d987a8000086c2aac7ffff133f31a800002a83c187ffffcab3b7c800000000000,
  0x80001b317af67ffff62d54907ffffcc9e46a800000485d4c7fffffefe5547ffffcd381488000073ed4b08000036ac6488000019d2a667ffff1f11440800004bb2e7c7fffffd1a5047fffefbd107080000b7b29a67ffffc39388c80000d56667c7fffffb3569a800003c259bc7ffffa0bef8e7ffffef21904800000000000,
  0x80000d83ad5280000d26b8b67ffffc67efba800001bada987ffffe7ee7d87ffffd65370a7ffffa9d83d4800004f381be7fffff8bdf8e800001bc37267ffffa23bcfa800003ebfa608000031b0f1a7ffff53a5a428000033f8fa6800003826dee800009b319b07ffffb0a6cf87ffffec5ff5c80000104af268000030f1020800000000000,
  0x80001b676f8c80000ccc8f3c80001559db4c7ffff06a67ca7ffffb3417ac800000adb8e27ffffda89f04800002481af2800008c9367080000ade92087ffffebb2fc47fffef6432548000020660ae7ffffbeeb6167fffee0bf5228000070d2ad67ffff3c02ba280000db536287ffff523e3b880000d72f5507ffffbb012de7fffffce2ff2800000000000,
  0x800029bd96ac80001d037c1e80000b1660aa8000146c25c67ffff7b3d04e7ffff00ace8a80000b4e88ba7ffff9fba5be8000045e472c80000fb2794880000e8043e0800000f46b727fffeec3184e8000056536967ffff48fdc007fffea985bba8000041d624a7ffffaaeb0ac8000079b78087ffff11e93ec80001309477a7ffffdb7247c7ffffc82f570800000000000,
  0x800018cf3b0c7ffff815f7487ffff63594187ffff13b588e7fffece6929480000038ce2a7ffffc725c74800000f65dec800004211098800008f32e387ffffd68208a800005c68b087ffffa0801ce80000399b96a7ffff6d75c747ffffd9d8eda80000ddd40087ffff62ac2427ffff2b1f2ba7ffffa75be427ffffe469ef8800006d5cfcc7ffffe453f567ffffea063e4800000000000,
  0x800011b9aa54800001f0a5767fffe7b35a9c7ffff1bbbb6e7ffffa2f61c07ffff8d6b54e7ffffdba468a80000d75a7347ffff3671c768000021819807fffff32033c7ffff200291c7ffff69aa89a80000007f428800005c8a1b27ffffc16faae8000057b0c6880000b3b16d4800003562c687ffffd21e6b87ffffd9e921280000a0bf3027ffff68f1fb6800000645322800002b5f7b0800000000000,
  0x80000815cd147ffffe5623bc80000b14174c800003c2b38a800001af8b9a7ffffb1753547ffffafb7d867ffff9ef05ca7ffffe38e9467ffffd9d7b1c7fffff57d4ae8000071d2c027ffffe345296800004d6e10c7ffffd4b65d07ffffb4e579c7ffffa8b7ca87ffffc36ee58800003a6ddfc7ffffd7ed1927ffff3781ee8800000b743567ffffb36a398800008c9dc367fffff1801a480000075ec5e800000000000,
  0x8000131c31287ffffa65db6680000bf21e8e7ffffea142ba7fffe9574acc7ffff252dc2c7fffff7575147ffff9f5e5d88000097b636a80000642ef1a7ffffbba3f88800007409de67ffff77a0d547ffffe0cdbc27ffff600b25a7ffffe6b2894800008bae0e67ffffcd25f9c80000d8e28f280000c312a227ffffa6e110c800005e5545680000473fd3880000a4ac63e7fffef1791247fffff10ae2480000377de90800000000000,
  0x800010ee2b8e7ffffe2e1a0a7ffffb2bce5c7ffff2f1620c7ffff59cf78080000fb5132a800009705cae80000a00d6d28000091f11f4800009e77b847ffff5150d8080000bd0a70a7fffff9b2a727ffff8b37e3880000f02c38e800001d7408c8000014eea0e7ffffea66afc800005eb2c5a800001b727a67ffff75acb8e7ffffc116ed680000bab505a800005b0bd8a7ffffc9fe3627ffffd3e183e80000076765c7ffffee1cef0800000000000,
  0x800017d27ed6800010c114ac7ffff46ae9e28000002eb1667fffec7cb2347ffff9a65ea480001c7316d280001184c524800008571d1c80000d5c011e800003ea8a3a7fffef17bada80000e8f30647ffffee270cc7ffffea17554800011cacfee800008fbe880800000468ac87ffff76afcea800004c0c9507ffffba20eae7ffff334ec5c7ffffda2c77880000365a3768000066cd5b67ffff81750f6800007f111287ffffdaeeee87ffffcadd970800000000000,
  0x80000b7dee548000077c3c1880000241eff07ffff70ec48a8000053aa16c7ffff653674e800009e9283080000a3e44c4800003bb27287ffffca15e6e7ffffa4b25dc80000084fada7ffff83ce8c880000823c7d07fffffa49654800004fcbc84800005b33546800008d4af147ffffdd4a52680000039d10e7fffffb699707ffffa4f85c27ffffd9542d87ffffaaa2e1e7ffffdcbf7027ffffba2955a7ffff8132f5c8000097d63148000002ef4ea7ffffd46aef0800000000000,
  0x80001ef014f27ffffd41f4827fffea0119367fffed45cdec800008a09b46800004194822800011d07ec2800010e7c1927fffe39ae1027fffe7cb11fe7fffee1196327fffeb8dfbbc80000398940e8000077ed0ea7ffff9177fb6800002d58abc800004d352347ffff10612647ffff9473d767ffffebe088680000b00deba7ffff99de0ea800000119ac48000135a00547ffffdff870e7ffffc0f16947ffff32cccd680000b433eac7ffffa518b46800000c0e4d07fffff130018800000000000,
  0x800008f65f6c7ffff50c3a247ffffe996822800002945c0a80000295a35e7fffffca63f27ffffeacb4667ffffdd6dd3c7ffff93f2146800005e7db6c80000abc1e048000087405ae800008d5a7947ffff6908338800004c89cf27ffffae1db48800000790e7a7fffff239388800000de5a348000023cbf0e7fffff12dea27ffff9c25d947fffff81fe488000036979d87ffff8e8bd9a800002a010ca7ffffb455254800009093d1a7ffffa5dd60a800002d223107ffffe8d12c28000035e118c800000000000,
  0x8000098600a480000062fd1e8000050c26b28000043b723c7ffffe3168fc7ffff8d0aa747ffffba3fd8e800006644320800000903a7280000a3fd668800001cdac548000037950147ffffa5fc37e7fffff1053a87ffff688bc627fffff5fedac7ffffd90ebac800003581580800006e6bf8c7ffffe0e8e12800006ad53047ffffbcbb5d67ffffb5a90267ffffaa11ec47ffffdb053ee8000021442ec800000bbe9367ffff074ec86800001dbb3367ffffe9fbccc8000088f44b07ffffb1a687e7ffffe947368800000000000,
  0x80003df215d2800015b5ea56800005ce9e268000046cb9a0800008dd4e267ffffe22032e7ffff09ce3a07ffff2c78560800012d2612a7fffff309a04800015d3bc3280000b7e25128000107d27967ffff96b3448800000d85e087fffe0f7cfdc800002be22227ffff1a067b28000029cf780800011ef101c7ffff92f1fa280000f95a24a7ffff60117c47fffec9e27007ffff079b72e7ffffa79007a800002dfcb788000024c39e87fffd26a391280000d028dc87ffff5154c488000186080727ffff733ce3e800001f9086c800000000000,
  0x8000033de39a7ffff38c58667ffffba00a5e7ffffeff15787ffffd111e187fffffa359d280000223f5f28000042b63c28000000ccfa27ffffc180a3c7ffffe337b187ffffadc7762800000dcbda07ffffee2c34a8000021616be800000c68780800005757fa07ffffecf613e8000042234687ffffe3646c07ffffcb2ff56800001fc53ec7ffffe3bcfde800002531a42800003d4e1ce800004a059907fffff353fe27ffffcca1136800000b1f2bc80000994d64e7ffffc3c61ee800001053b1c7ffffc875cc68000025327ee7ffffeb2b2d2800000000000,
  0x800016417ac67ffff9adcb2e800017388416800008e392427ffffc0f9672800014a807207ffffe1dce5a7fffefbaa5a27fffee564f44800002110184800008a66dd280000d1af26c80000f11bee67ffff0d110127ffff673a3767ffff47d10c47ffff4ba666c7ffff5ca700c800008fbfb7e7ffff2759b42800000a5e760800008ab8ae47ffff16ce4aa7ffffe52ac8a7ffffcf098e47ffffe9da2ec7ffff65b17827ffffed6075a80000d5f5868800001230a807fffed7f22aa7ffffe268dec8000033db7b4800003918af27ffffee10fb280000229ffa8800000000000,
  0x80000c6d3d7c7fffff3fe1e67ffffd9208fa8000083363e2800001586e128000089698627ffff8e253187ffffcebc7be7fffff15cdf08000017cfcf080000685b6407fffff19037080000189542e7ffffcd002ca7ffffe96ad4880000714d79280000710b7368000059e01f27ffff8f5a4688000054280e87ffff94f5306800004a17be47ffffcf4c15c80000185b0c680000082c4627ffffc3d532e7ffffba35b407ffffc006b0e800008e08cea7fffffa1c6787ffffedc89a27ffff76c3d7280000d80f11c7ffffe2d92e67ffffdb33db67ffffc9a902c8000045523ec800000000000,
  0x80000d4948a27ffffafec8287ffff16617c8800005c49c2e7fffeb4e72187ffff858cc7c7fffffda703a7ffff470c8148000001206c880000a10369c80000a74efde7ffffb3898527ffff950d1b47ffff818b1a47ffff3436a2880000aee654a8000048549da8000066863828000081269c08000074ea01c7ffffa9de0308000093b60227ffffb9bf14a7ffffb47984c8000067ac32e7fffff5ab2c880000527c25a800001a5a74c8000097d46c67ffffc202dba7ffff4f6d5228000035c1efe800010a4bb8e7ffffb4253da7fffff0a82a67ffffe5910f2800003105e7c7ffffd3086b0800000000000,
  0x800015d2c8947ffff85a55367ffff7d1dfec80000bd4d28e7ffffc76778280001063058e8000077de4c67ffff6fbe9a480000d99401c80000a0ad4067fffff15e8387ffff92483fa7ffff9b9a23680000ad1678a7ffffdfe8bae80001517fa3e7fffff739f227ffff80eb12e7ffff259da587fffeffdeb8a800002dedb887ffff85884f88000043b9b288000001472208000092fd18a7fffff359f888000055a8f3a7ffffcebfb608000019da5967ffff9e771647ffff928190e80000a75e6be7ffff7eec02e7ffff749ce5a7ffff7f0345e7ffffd64e46e8000089c54928000002c9c4c7ffffd7154de800000000000,
  0x80001e116fb27ffffb67619c7ffffb7315547fffffcf1c0c80000afd9164800000713c507ffff6d5db547ffffc3f7f167fffffa261808000112af8827ffff71ecf367fffe873fb5a7ffff1d1757c80000a8c27f67ffffc8a46da80001270b41a7ffffefb64f67fffe4c9cace7fffee9cbc367ffffc6625d27ffff36306347ffffc7068ce8000153db09e7fffefff98da7ffffc0643907ffffff538687fffebe3d9907ffff41766b2800003c2a8de800009c6d7a67fffff3c5a4680000319f1148000076f25248000042b58c28000067781047ffff5fde8de80000389bdd87ffff7a7aad68000076007d4800005a38c6c800000000000,
  0x80001ec35a1680000f845d7a7fffec373e1c7fffff1b854e80000d7ff81a7ffffdecae4e8000000954587fffffba4f7a7ffffcd2dda480000d7412f47ffff729163e7ffff6f936207ffff73100c87ffffde98f9280000698b0287ffff9caf25480000779ab6a7ffff15e53b47ffff9d5b74e800007b954e280000ce196e48000091e4c1c7ffff0ba43f680001361d59c7fffefa0540a7ffffe208e827ffffc0427807ffff6c63cd47ffffb6cba508000010ee0e47ffffce10bca800000cd9ff68000078bfa347ffff804dd9e80000859bd707ffffdc23510800009291db07ffffc14962e7ffffc4e9c4e800002024a2a800007736bd0800000000000,
  0x800007e638227ffff4236eca80000004c580800006369f56800001ad764e7ffff874cb94800000c120c4800001b9eac67ffff64eedf47fffff0246b47ffff838c28a8000091892b8800001374ec87ffffe41ed0c7ffffeed50ea800001aea4327fffff35164c80000199bd80800004b6da607ffff9c637de7ffff599248e7ffff895b00a7ffff8e45fe080000ad9d8307ffffab0d138800007201a9e8000016727f67fffff4b939480000115d4767ffffe0d2440800000ec3cca80000760269880000190c8e27ffffe3528aa8000059249ce7ffffd2ae7ae800007e003867ffff72c087a8000063c86527ffffbebde5e8000006a4af87ffffc2bf480800000000000,
  0x80002764ca90800007093fb87ffffd08e5588000089c8b927ffffd345b628000109669d07ffff3a567627ffff024637a8000095fd4a67fffda98d44a7ffff32cfc447ffffaf384d67ffffcd2e0368000041c12a4800003558ec08000085142747ffffcdaf6427ffff797229c7ffff9f4825a7ffff7e2eb387fffffe5d5887ffff5e778f0800001496c367ffff75d5a1880001132636e7ffffe47bfb880000c85dcc47ffff773f2487ffffb7130e8800001a004767ffffb7da890800008bed80280000ea69fda80000ceb2fd87ffff98309b67ffff825d3907ffffe040efe800021d4254e7fffeb03fcca7ffffc09b76c7ffffb77987c80000b7a8e867ffffdab3608800000000000,
  0x80000ec979847ffff56364a87ffffe24ed447ffff7ed3c787ffff537ea64800009d5f9c87ffffc91d7fc7ffffd5ce3ec80000625003c7ffffc2e6e54800018147f00800008b1dab47fffffc3ea347ffffe343674800006cdf6ac800006b4bfb87ffffceeba687ffff27b2c4c800008bc90d87ffff960a580800007d6d9fc80000f76e2e880000aaba0f87ffffcd123b0800003c68a107ffff4b147447ffffa7b5b887ffffffdfa1c7ffffde3ca00800009771114800000958318800009632d887ffffde0250c7ffff58003c47ffffcca3ab07ffff7310b3c7ffffc435c8c800002e1ae507fffefccf39c800001969dfc7ffff9b5000880000f27b4507ffffcd95cfc7ffffdc87f48800000000000,
  0x80002c7f9ae880000cb170b07fffe064803c7ffff09075148000129e7a387ffffd8a3a4c7ffffb5abc787ffff3395ca480000f8f61cc80000b5185507ffff6f4903c800029daa90880000c4df5ec80000e652b947ffff7797b2c7ffffe06a3fc7ffffedfdd507ffff7e4e4347ffffaa07020800008130a688000016fb6808000009b311c80000a812a3c8000157d63f0800006f4a04480000ee520447fffe0bbf01c80000a59d0287fffed240d30800002038afc800008a92dd07ffff9c8afc48000083d962c7ffffa3933ac7fffeb184ad47ffff5d76b808000024025047ffffa39c3c4800007fad5347fffdeb7af4c800014869a987ffff67c230080000f3692007ffff855831c800006416488800000000000,
  0x8000207fc5ee7fffe54a22e07ffff3ea5a3c80001181181a80000ad4f3f87ffffb62a2de800014cbd13a800001fd00a08000022c263c7ffff4d40d9e800006190a788000046d60d27fffe59148307ffff83dbcbe7ffff45daf38800015e8733e7ffff899a2e27fffee7926d47ffff7c50a7080000a514b867ffffa4f1e0a80000f1227ac800000721dee7fffe58730887fffe6233ccc7ffff65572147fffeff106d280000ee439ea800007a214a87ffffe6b1efa7ffffc89107e7ffffbf8323e7ffff3cc6cc07ffff1f336ba8000058fc7488000114126f48000040e9f2e7fffffa6b62280000bad1fa4800000cbf2568000129e78727fffedbaa3ee80000cfdbe247ffff0b5f474800007a32a8e7ffffec88ab6800000000000,
  0x8000093cea488000070de5087ffff45e5dbc7ffff8e8b74c80000fd0e66e800000df8b40800002d0f7e6800004f04dea7ffffa699956800007ea3a0c7ffffd2c8d887ffff7987f348000042283767fffec213d587ffff75756627fffffd17dfc7ffffb2c959e7ffffdde4c9a800001fed1ee800005f206ac80000187aa6a7ffffad3a7707ffffe3499867ffff7550d167fffffe273f27ffffcc24428800004a8b4d67fffff856a18800007b3431e80000104214e800002838cf27ffffb6d26ce7ffffb8b6a12800000cae0d07ffffad7a65e800004cce3ba80000428a48480000569a4e68000000bc8327ffffc7bf5547fffff4b5624800010003d1a7ffffb6fef3e7ffffe43be927ffffb29e480800005c354fc800001941f96800000000000,
  0x8000198decc07ffff4b019f47ffff339340c8000162df14c80000aadd1ec7fffe4161aba7ffffb75dd10800000576a8a7ffff584d6827fffff045dc67ffff8fedf2480000584560c8000089f6ad07ffffab350e6800018db56e4800008afa656800002e0c4087ffffe8d38967ffffb6ab1de800001e3a5fa7ffffbdad7447ffffcd24caa8000047277088000022e694e7fffff8d2f8a800007e0684e80000cadb610800000de3e5e80000ebc76887ffff1a289a67ffffec837fa7ffff8d343ae8000038d426280000356e53e7fffff93eedc80000400962a7ffffbdf84aa7ffff21041c07ffffa95b71a8000001f1f9a7fffff878a9c80000827dc887fffe82f2f9280000e3dc496800004f4fb568000051c67107ffff6eeafb07ffffedb4002800000000000,
  0x8000086d7bd07ffffe68c6347fffff5f289080000c8cadb87ffffc6a30d47ffffb739ac87fffff4f28c2800003654b2a800000f2510480000c6b2204800001bb18a87ffffb0ba3527ffffe806fb6800008f5a87a7fffff1a9c547ffffd4c965a80000064b4ce7ffffc5ed92080000e89ded07ffffb2ac56a7ffff2d80e1a7ffff6dc7a0a800007c77d2a7fffff56842680000b711840800003fb5ad67fffee78afc07ffff32e96ac7ffff977bfd67ffff7d87ed8800001b2228480000717f7fa7ffffa2b8edc800001baf20e8000001ccc0c7ffff72a303c7ffff9e4856a8000004354d68000061021d07ffffd808528800002bab8248000091dec228000004f4b12800000ccc2887ffffb074aaa800006f136a27ffff9dec8e8800000b1d1de800000f17f6c800000000000,
  0x8000060820c28000050b03da7ffffab8303280000362c91a80000c965dbc7ffff55f973c7ffffad43db88000059e2d1a8000043335c27ffffcd8bb68800007af077280000204c8ac7fffffca78027ffffc23040e8000031517d080000122820e7ffff57ce1347ffffc2691427ffffb1269fa800008c6bf127ffffc8ba3ca7ffff98f80347ffffd906d72800005ae4b547ffffe963da0800005e79f348000010bd19a7ffff4eeab027ffff49918fc7ffffc4f85e67ffff86bf7da800007ad07228000022374187ffffef629dc7ffffeda930e7ffffe00f6207ffffc00c55a7ffff95678d2800001fdebda800006208ebe8000001ccaa48000014ecd5a8000070ed4527ffffddd8e9e800007300b4e7ffffaaf15f0800004c8e6807ffff90ff51480000348d9a6800000ccb4bc800000000000,
  0x80000985a8727ffffbd8b0107ffff81a964e800003afcd9880000037d0b47ffff52282c4800001b389e08000020a1ec87ffffe035a5a7ffffd0120607fffff79ced67ffff2d0610c7ffffc3d3ad680000498b5ac80000329d37a7ffff66e3a4e8000015fd2ee7fffffa849627ffffe48ac8e8000031efbca7ffff1b6ee2080000288a89680000c6d269e80000a973f8c7ffffc10575c7fffff17d0767ffff63f506c7ffffa8e719a80000e8daeae80000ba22c0e8000077273cc800008b01788800001243a047ffff8ad0922800005e2541e7fffffb0ce287ffffcbc7a5080000a1097c680000403c16a7fffff0446387ffffb770c3c8000028616a280000027b26a7ffff91554dc7fffff1f01a87fffff63799a800007986d6c7ffffccc26388000011f47ba7ffffeb361067ffffeeb4fd8800000000000]
def pp : Array ℕ := #[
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
def pool0 : List Key := [(0,0,false), (0,1,false), (0,2,true)]
def amount0 : ℤ × ℕ := (-0x267be16b3fffe5454cccd600000250a765d000015e356bfee0000088d2b601ffffffb285f65e000014ede0512000004fae9f6e7ffffe83c0f08e7ffffff1f5567800002afc4c07900000000000000000036b6f3612ffffffe403c7d5ffffdb6a35c908000000000000000001367253b50000046591da97fffff2a6750cdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff10b6ed25fffff6de385aa7ffffed25e6b3a000001654a0f2c0000105403803ffffffffffffffffffebfb2fc4bfffff219110223fffffdb35acce00000617e226bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5bf73acdffffff9ee05dc200000799e5449c00000900ffaf30000000000000000001c689eed90000000c897493ffffcf6bd91c47ffff1d578bbabffffe713a6078000002205d778400000e5dea7360000204fb621cc0000522a4cc21fffff907594eb7fffff4a2aeb30c000071e4f16abffffffffffffffffffffffffffffffffe92d35900000043e8a765c0000093fed18c0000158784bdf9ffff796a856137fffdc1da99b1a000000000000000000003d8434dfffffef48a679000000203b7943ffffff154a4020000003b42aff20000015ee168a0000019e762a33ffffff1f46ae4ffffed735ef2f000002a58e73887ffffffffffffffffffffffffffffffff6a390050000010185b87f80000438554010000000ba34ac9ffffff4abfe24fffffd9407626a7ffffee7fb282600000e5d2d75d7fffffffffffffffffffffffffffffffcca183c9bfffffde823e557ffff9702c019a000019f57df2a800002826a009dfffffc2e91461000001bdf30ff5ffffffffffffffffffffffffffffffffea6c13f2ffffd48c04e502000005f3281518000002d718fd3fffffbe176f010000000000000000001f9933adf7fffffffffffffffffffc99ff717fffffd591d0920000000000000000001069ed713fffffe957fc49fffffffb77ff41ffffda99571e2fffffa7cbb2875ffff9c41c2441c0000000000000000000000000000000088857767fffffb8b9b682800017499177fe000007e4abb34000002013348bc000026e91f5157fffd285de909e0000151dc6262800001eba6a22800000336a7bab7fffffffffffffffffe2323e1b3800000297daa83fffffdd08de9c7fffffffffffffffff905af2426800008f7e9243000000cb00bdcd000017746c608400002cdff720fffffffe4e5f728000036a6efd91800017758ed2b1fffffffffffffffffec255880afffff7cccea230fffffff94ebbb4000017b25134c7fffe633fbcc7600000000000000000086191fef8000000000000000000068d3d7c3ffffd1f94c0278000054977693ffffffb31bc4b3fffff50cc2c8e1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020ec06b6ffffff68f128ac00001b813593800000157e712d00000340058f7e00001655adff17ffffe076e0f41ffffe7ba13a390000000000000000001ce44befdffffffffffffffffffffeddffd07ffffb84cf8ccbffffebf7ee9937fffe45c4a8d4a0000161e4b3467fffffffffffffffffffffffffffffffffffffffffffffffffffffffffd49f000c79ffff4658a7735ffffffffffffffffff9b31512b7ffffda94a276a5ffff547a4585c8000169bd30803ffff98a5ea0297ffffb36c3569c00004b882de1cfffffe27ba20a5ffffd7f9815d47fffe1a9450e6600004ac5c521e000000757ac662000000000000000000000000000000025c8f1dbefffffc2159ca97ffffffffffffffffff337f8f94c000042c3536f5000000000000000000000000000000019665968ca0000bb17dda4efffff08b75592fffffb1b042dde000002659db0ddffffa64191d34fffff815bc2c4dffffce3c99d7880000000000000000000000000000000000000000000000000000000000000000000000020e4a7df600000252d4f889ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed6c3923c000000000000000000000000000000014e5a40bc80000ba33de722000009e35654dfffff3349e393bffffff9c6e1623ffffd15002e6fffffe55903566fffffc984f2a98000003f83e2af0000021b7ae328000000000000000000747711bdffffff2e28fc7080001149d06c8600000713e8d6e7ffffc07c30d8000003b27d07ce0000036c152bbdffffcf0896f5d7ffff86114aa46000008cd5f05c800005436029fe0000784071f0b800000f74765b6000000000000000000f2be79c5dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd1663fb1100000000000000000025948aef27ffff2043307e800000360bb286800001467dd091ffffa13e383157ffff8c6fcf1c8000060d1b15708000002b8741b5ffffffdbbffa0fffffffdbbffa0ffffef7d04d977ffff87eb327fbffffe13defb247ffffadceae14c00003850e36f5000036530e0b29fffffd5941b3100000513fc94e1ffff9793b2af27fffdbaa8b2210000002675920b7ffffffffffffffffffffffffffffffffffffffffffffbe6e314b50000004ce5980dffff88bee4b01fffffffffffffffffff44a0546e800016077bb98a000034c5b8d0e800013e8f2916fffffe4834ee9980000000000000000069a504fae800032d1a90580000016a1cedf6000001a9901c8200004ccebf9347fffffffffffffffffda77b227900001097af5f35ffffdc0730e77ffffffffffffffffffc7330903900001b023b4e7e00006f91d5f3300002799afc3d5ffffd05d3c2e2fffff88633e43000000000000000000000000000000001c7dcf7d880000cf18f88fa000017d31c0df800000000000000000000000000000002bab89796000009c49b2717ffffffffffffffffffe09c0e9a000009a9851db5fffffb4e572e980000037508a0600000ecdde4b47ffffa2ad3123fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd9eb1c8820000000000000000002c3cca9c0800000000000000000120a0d7d98000112e0adadbffffd993e174ffffffbdf925be2000000000000000000ce60a7f92000003ab91e9b8000002420c52600001757a5b0fffffeb963cf55a0000026c48c4c7fffff737565c400000a093988cffffebe0efde17ffffd5ac58b1600000000000000000000000000000000591211cf5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd649d1687fffffffffffffffffffffffffffffff2e36ef415ffffee4e71447ffffeecfddba1200000e676aad400000e5735c3c1fffff6a894df8fffffbc66337c80000a8586978300000515776b200000811cd202e7ffffffdbbffa100000000000000000000000000000000000000000000043439e1e1ffffc319fd9e480001230cd8f33ffffe3b3415927fffffffffffffffffd61f5230bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb05db1cffffffffffffffffffe95cefcee80000000000000000000000000000000000000000000001ed144de80000000000000000000000000000000000000000000000ab4825c8000022f8a3660000020617b535fffffb895bab16000060117c49d800003ee2c4527fffffffffffffffffffa55ff127fffff890dec848000000000000000000000000000,110903240183812)

def pool1 : List Key := [(0,2,false), (0,3,false), (0,4,true), (0,4,false)]
def amount1 : ℤ × ℕ := (-0x50c9e8b17a000036b1bb572800003cec1e7c1ffffffffffffffffffffffffffffffffffffffffffffeaa169c93e0000156b9efda7fffffffffffffffffff298b09cfffff89fd9d46fffffd3dc43f81000001fc5e60b60000d44ecfa5a800000000000000000000000000000007a815c481ffffe1efb35458000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c07353400000000000000000000000000000000000000000000000000000000002a2b322de7ffff6c4ee9e0800000000000000000000000000000000000000000000000000000000000000000000000196d447554000003260332d800027af7ef8c3ffffa2dcf7157ffffffffffffffffffe734eafebffffdffe48c6a3ffff1d379936280000734891cd600004d257fe9f7fffe867f0f0340000223f9371effffe4db75f603ffff56e25a63b000003c060f077ffffffffffffffffff3c7b8f3a1fffffffffffffffffffffffffffffffee4694b3f7fffd248d51e920000031b12a15fffff32586f21fffff6c99014c78000065e855517fffffffffffffffffd8dcc980b8000000000000000000000000000000000000000000000000000000000000000000000000184724eabfffff79c6b16c000035fe7eb56a00000770105ae8000000000000000000000000000000015d034125ffffffffffffffffffe2bc3a855ffffd5c4925e67fffffffffffffffffe7b2c9e1bffffeae53a29cfffffe58ec6dda80000000000000000000000000000000f346aaa5600001c3397e227fffe28b4a9dd9ffff563309978fffff8cdccb2680000000000000000000000000000000000000000000000000000000000175293632ffffebc7bdca1800000f6dadad07ffffc50ff8f49fffffa6c4639900000000000000000047ccb7191ffffffffffffffffffffffffffffffffb71bd260a00000000000000000065ff05988000000000000000000000000000000002fc231b77ffffffffffffffffffffffffffffffee34580477ffffffffffffffffffbe445bd5bfffef7ca81f6c7fffe54d054cdffffffffffffffffffd6e7549b93ffff847569fe8800001116c1f1e0000afade1a7500001087d051fc0000378ef53920000034caa55cfffffffffffffffffffdf222deadffffffffffffffffffffffffffffffff5719564a8000024876ed76000000ca53bcfffffd73f32f8cbfffff043cd105800000399c994c00002eabba95fffffbdcaa3032000000000000000000008bf05d89ffffc077c08e680000000000000000087be06c2cffffb5bc0f11e4000000000000000001393305627fffffffffffffffffffffffffffffffc388f55f980000f0bfe377c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009cbd17b80000080bf90f7fffffd994f3a1d80000000000000000043fc3ebb380000000000000000007370e95c80000000000000000000000000000001d298dc96c00007d2cced4affffbff299aa27ffffa17f5c389000000000000000000000000000000016a23543c8000000000000000004abad6a8a80000d84dec1ea00000509f378480000a5a572a6780004885a20aa2000170d2af7de7fffe8cd8f883e00007ea0ece4800001ed6dc8121ffffdf4d8410f8000027c9d360e0000165a497530000011f462b5dffffc09373843ffffffafd60ea9fffffffffffffffffffffffffffffff2214f4488000006bdeae016000000000000000007672c3a5f7ffff67926dcc1000002b91b3cefffffffffffffffffff844a819860000be0d6416b7fffe0b565adc7ffff3fb337b547ffff6a8c5b10a0000068ece215fffffc50ff8f4a0000a3729f87d800000000000000000000000000000000000000000000000000000000000000000000000a692b10d500005c1d377ebc0000000000000000000000000000000000000000000000000000000000000000000000006bd097269fffffffffffffffffffffffffffffffcd2b0e10afffff701888dc800003c6fd9ea900001a863f20ea000001b01cd4cfffffffffffffffffffffffffffffffd9566f3b8bffff0a2980e250000044d57f0c800000000000000000120b76924c000084558e02e7fffe9da6578adffffbae6c4e3a80001ea6dd7b9200000928260b17fffe68eb77d39fffd7e6c2554a00000bee71d871ffffffffffffffffffd8387349400006377e363dfffff2cd1d2d34000000000000000000b1957f94e00000000000000000000000000000000000000000000008c358cbbffffff1a36e83000000000000000000016371722ffffffffffffffffffa4717631b7fffc6068176bbfffffffffffffffffffffffffffffffb99f583a67fffe9fa4afb700000ce6e1e68e7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcc0e4b574000000ca53bd00000000000000000005fb7651a78000071ab91770000002a539a4880001d439768a5ffffa90a190fb7ffffb646e7204000000ca53bd000000000000000000000000000000000e73ba976c0000174db16a40000000000000000005f9ecb1f98000000000000000017a9496e9bffffba105b5761ffff93043b8537ffffd2096ef39fffe0fb6595ddfffffffffffffffffef267164668000115032901c000016dab451c7ffff8e054d34e000032a33da03ffffffc68dba0bfffff31030e650000208737c0f5fffffedecb2ff8000000000000000009b406372cffffe1824d1a29fffffcda7ff407fff9ce36ca881ffff90f0f76c87fffe1355f3b5dfffffffffffffffffffffffffffffff7882e186f7ffffcb88ff007ffffbc9fc65cfffffe3e0f4f40c0000463b19fad00000fca498355ffffd71213ae7ffffffffffffffffffffffffffffffff6e45e3aa7fffffffffffffffffffffffffffffff3a1abd6cefffffafac27db9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaeb1d316c800000def8d38400000f1d0a8a77fffffffffffffffffffffffffffffff7d41b8245ffff607f5a7d90000006f7c69c1fffffffffffffffffffffffffffffffb33ec5b337ffffffffffffffffffbe0628827fffe660eed855ffffac91c35890000000000000000000000000000000000000000000000000000000000000000000000000000000000000423c6e72d8000000000000000000000000000000000000000000000000000000000004d66e0257fffffffffffffffffffffffffffffffd99c78802000033aac118700001c05023ad000000c2bc81c8000001e938e25600002b631a7467fffffe346dd0600008925971410000005b2f8a8800004a639cf0d7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7367d02c6000030a92e401ffffc87b1a5d01ffffddd779e68fffffffffffffffffff94750374fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd312c9feffffffffffffffffffcd811279900000000000000000000000000000000000000000000006800a3f80000000000000000000000000000000000000000000000000000000000033318a94fffffffc9129b3ffffffffffffffffffd5593c58a000002ac119b1e00000000000000000000000000000000000000000000000000000000000000000000,235073289928496)

def pool2 : List Key := [(0,5,false), (0,6,true), (0,6,false), (0,7,true), (0,7,false)]
def amount2 : ℤ × ℕ := (-0x121d6f68b800010cbcfaec20000037e8fa7600000f12b78c03ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb3eae7ed07ffff9b9a1ef43ffffef6420f6f000002e0a1624ffffffffffffffffffefb685863e0000298fff5527ffff90fc267580000000000000000000d5bf5a45fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe84a128affffff951c5469fffffd83b662a7ffffe87d250a1fffff7bd9e24afffff498784025ffffd1cdd0ce3800000235a463c00003077cce437ffffdc5c7d659ffffefa8367bf7ffff8cf5a131a00000524656abfffffffffffffffffff5c3c43458000000000000000001070e75e3000010c4b03a1fffff931ccae4e7fffff75ce793bffffb58afdb13fffffdfa2dc06bfffff87274e5afffff8d3243654000023276e95b00000000000000000016d4deaebfffffffffffffffffff4c3c187300001b0c2b7f6c00002a50efc4800001eb131c1ddffffddbcfe6da80001a5d4826080000000000000000003181b7348000000000000000000000000000000000000000000001be63b9fe5ffffc56bdf266800015350adaadffffffffffffffffffe9ae6a0e7ffffdfeeef5bf7ffffcffd24d8fffffec6644062fffffdfea316a20000387cc64c97fffed7c740c04000019661849d7fffdf708740f0000097f43cdf100000000000000000002687fa38ffffff56b18977ffffff7e8694b7ffffeeee713bdffffdbc8d8a947ffffffffffffffffffa6e0f77afffffa3a4ca6e3fffff501550d1fffffffffffffffffff5163d9d67ffffe6a712f75fffff0345d5aaffffebe15ae013ffffc9ae649250000000000000000003d40fd7c47ffffa4cd200e5ffffe1484beebfffffb01b1a4c7ffffffffffffffffffe196ba18a0000344f364f77ffffffffffffffffffffffffffffffffffffffffffffc7c6349b8800000f8f79eb7fffffffffffffffffffb9a2205400008a31f6358000000000000000000000000000000000000000000000124757be100000000000000000000000000000001d83237b7dfffffffffffffffffffffffffffffffd6dde4d757ffff1d3c23e9200005429f342c80000e90ffa1e7ffff7e01b1c46800003432919aa00004229931487ffffe74141440000004f929c3f800000acb4d5a3fffff919a6d517fffffffffffffffffed63ef697000000000000000000000000000000000000000000000149fdeb4a80000496ddc2d600004a04b84d100000521635513ffffe5fbeb11c80000e800ce095ffff8507e3c347fffee5d8ab604000040c3ad9e0fffffffffffffffffff241cb062800025e5bcf603ffffb9637b298fffff26e0ffaeffffffe10ec38b0000018371ecc7ffffcaacb85b900000ab4066a47fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3595a04cfffff37ddbaf59ffffdae0556ab8000065c395a4e000002a55052e800005e50b61e9fffffd83b662a7fffe88596fb25ffffab414d740ffffc52af4d61fffff921f17c0dfffff592fa201e0000135f331ac7ffff39c780ce1ffffa8e8f0a9b8000125ab9c798000004f1deac47ffffecaf14a01ffffffffffffffffff9fd1339a60000785bc477b00000e56c3afe000004c422c78c80000000000000000012c2e8ac480005d1e2baaa0000002e12a3ce800042500e50e20001084b44b2e000038e244e7e4000024cd1ae2f800018f9c88de0000055ae6f87effffeef5044761fffffe586586d000009c53bed980000541449be9ffffdd09111f1dffffcb96ea4f0000008f7907cb1ffff880ce567f7ffffefaf8fb700000252bc0563000000725c9a06000047bafc58c7fffee2f7aceffffffef2db086b7fffc9e220a4f000001bc28510affffffb6bf37a5fffffb54bc25880000070b1886c000042c64be4b7ffffdc9edfae8000017d10d2140000116a120d0200000018a9fedffffffffffffffffffd7f6cc98cffffffffffffffffff4331c8f2c7ffffed0a211a9ffffd7f58c45b7ffff863d52793ffffd71a42377ffffdb935c531dfffffffffffffffffffffffffffffffffffffffffffff1fd1e5d8000000f82dc465000001e95a1e2c00000000000000000155462ad1fffffe37447aa700002081f15283ffffee7e0c58180002d30565a8a00004559861527ffffde4aea8d3fffff9b821a270000170227c1e6000071498393780001243a80f99ffffa5eeb2f72ffffe7dbc89137ffff5e498779c7ffff25197225dffff455d01ac200000b9b61647dffffbc7ba51667fffd28cbc1a4dfffeb81c1d0e07ffff5b14fac7dfffffffffffffffffff3e3c479a0000390d6f2f5800000fdaae5f00000032455b937ffff1ab4d84fc000000000000000000b64a0740bffffb22c8617c00000000000000000018a115fd8800000fda77206000093f1f0fd37ffff80b586bf3ffffe49db31ee7fffe687004c01fffff8a037bf380000076741e9dffffdf12fb1ae7fffd3017eed47ffffd48401929ffffff90fcdb1dffffff5195b09ffffff51c745adffffda193e406fffffb07a89ed9ffffebe3c7c4ffffffb15a9b4b5fffff773e938ffffff9cd2ea7f2000003829c3ad80000f1b532575ffffc7a26f0467ffffa3cd140f7fffffd14e7ec07fffffffffffffffffe8f8861bafffffe34546aaa0000ba4addf6c8000066dfd0ae0000021bb5e46b80001242ced72c00000cd94e1667fffe703eb38a5ffff883db674f800010d607a95bffff92e47ceac0000061079da6600000c1dbfa3d7fffe685aedbe800000ecfefc9efffff583dbcf59fffffd21c9aeb8000013ea222f1ffffe79bb36a37fffe37329b353ffffffffffffffffff97985f619fffffe3738a7a8000310a3a077000006e7c46f9effffc6a3b42aa200006ebe471e17ffff77714d8020000693bf073780002d89d43845ffffd9ddeb1a3ffffdc003502ffffffbff373dba80001588e475a2000020553b41c000004509dfcba0000332bfa0527fffffffffffffffffcbee83ee7fffff81f1a8917fffff6865a5fdfffffffffffffffffffffffffffffffe3a893cf3200000000000000000000000000000000000000000000005bfb44ebffffe5b8fd8f300000063a0d9fbffffb856ab1be7fffffffffffffffff729df5c7bfffffb39a79099ffff1584f103efffffb4e5530adfffff05611fbc800005c4125d17ffffb1d1047c8ffffff6ec51e65fffff865eff787ffffa79e19933ffffe3fba215a00000000000000000007e0767277ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd9a10e6c0000000000000000000c3c1f332000000000000000000017c6b92180000af5349cf77ffffc528f68120000000000000000007181dd4ee00008361fa27180000adc574465ffff95717c3d47ffff2ff5bd08800001ee07d279fffffa93dd274fffffeb236d8280000000000000000005428403560000000000000000000000000000000045fc0276200002e39b2ed300001c5200982e000109c26d6be80001951bb2b78000070d35906c0000000000000000000389a58377ffffec379ff600000005d6a6f9fffffa4960ade80000000000000000001051c181bffffe413dfb8f00000a536e5895fffffa943a9897ffff648f96db0000001d146ccb8000056d02800e000001f20b5037ffff909b1ab85ffffffe1b35a07fffffffffffffffffe633b7f3200000f9597bf4200000475d57c5fffffb76d3ddfbffffc84d5cc388000000000000000000000000000000000000000000000000000000000000000000000000000000000,185150998816864)

def pool3 : List Key := [(0,8,true), (0,9,true), (0,9,false), (1,7,false), (2,2,false)]
def amount3 : ℤ × ℕ := (0x6db8a125cffffe7e16d5853fffffe7c164df80000a1cc4b757fffffadc6d187800000f53b7c4dffffc434b71be3ffff904b8735c00001ca0d0873fffffc5fe24ac5fffff1568bfac7fffdf154456fbffffff19efb9cffffbc4314e34dffff9c27161f500000489cc0aedffffe8115780480002f2a56f7adfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcbfb641dbffffffffffffffffffffffffffffffffffffffffffffe6b6464e780000099e7e0c6000046e72adae7ffffffffffffffffffffffffffffffffffffffffffffacc642f7c8000000000000000000a5ba4ef2000003158ebb8dffffeca49138cfffff76a375ccbffffc97c5b5b27ffff86f86e601fffffddb13a6a800020b37fafb00000487f29459fffff1141bde51fffff7480e92980000e3bb5abd3ffffb96418291ffffd3fdec6357ffff9c9f0dd29000031a384c04ffffffecf6091380002f24291bdc0000207101062ffffed34bcd59a00000a1f2dd59fffffc4378414cffffffffffffffffff5aba4cd1a000061b21bdb30000105ac1624000000000000000000126c6e2497fffff8bef26857ffff18bfeb564000000ee57291000000caaa9a5bffffc74cdbc31800005ed76d63bfffff6da149678000141f9cd1fdffffd4c0d01fd0000000000000000000000000000000000000000000000000000000000043bb84b0e000000000000000000000000000000006f6e9d16fffff8195b1c4800000000000000000000000000000001c17c6bae8000170190199fffffe9f5206e5000010584033dbffffa7c4dc8567fffffffffffffffffc02c86225800004912fab85ffffcc7d8a2188000054d1cff5e00001059bd044fffffbc5d1c7a7ffffc7e064542800000b765db840000000000000000000000000000000683060387ffffffffffffffffffffffffffffffffd7405cbc8ffffd6196086d80001292432823fffffffffffffffffffffffffffffff7b26b34f480000000000000000000000000000001935ca9051fffffec89e7318000018ffbb35c00000a44c3be37fffffffffffffffff9c2407e2b7fffee27b5a6b1ffff91e1563847fffdeaf2ff4aa00005bb2084b90000074dead0fbfffff914ffb990000002585bcebfffffd97cda6fffffffffffffffffffd5bedf1f6bfffec09926d7dffffffffffffffffffffffffffffffff2c24d0caffffe7f783799fffffc730162a6ffffef1c3bef3dffffe53334083ffffe6e5fca145ffffba04b1a187fffc95dd69f05ffffd30652c10800000000000000000e97dddcbe800001941ceab400002e477e2537fffff61177a97ffffff757580f80000012b3c7ddfffff2947aa2c7ffff8148fd7f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b48c250800000000000000000007fcbc91b000000000000000000000000000000035bf5b6807ffff8ebe8d43bffffcf14524c000001b34aa6adeffffd8fd4e80c000001126694400000275ab5ad9fffffdc4583b2bfffffffffffffffffffdb4408a3ffffff83d6e5effffff93d6230bffffc2f54a3ce7ffff9d744995200002137cb8128000000000000000002f45a515c00003018020754000005bf1f2ad80000b29dba5e3ffffc435de2d280001134c24b4e000004bceff5c00000afd57039ffffff79a1f9c67ffffbc1bb01700000305cca007fffffac18466c9ffffc5316a01afffff7c51a4723fffffe88bb62d7fffff339092b5ffffd08f879f80000073b2b728dfffff4ac1bd064000122ec49ff3ffffd35e673740000399cbd3d02000041baa27c37fffff674a3cefffffbdfe258007fffe4e2d8e70bffffe7c0f7b44000004b64bb641ffff99a7c3cfa800009adba8549ffff8be2ebf977ffff10c4098b7ffffcce076b7d800001628e7f310000886f41379ffffffffffffffffffe9c1213bc000001a99fd07200004c48b9e18000019a02cc2ac000035f6d340500000866824406000000000000000000000000000000002d44a96bffffffb2279cc5fffff95d06d0780000000000000000000000000000000eec296265ffffffffffffffffff9ea10c1a60000b47d336bcfffffa61d208b3fffffffffffffffffff644f398c000014506dd9b800003fdf5eac0000046f7aac057ffffffffffffffffffffac5161fffffffffffffffffff9a8ff8d87ffffa213af0d400001855dc0c0800005c94dbc4200002ed1d1b95800023210bcca1fffffe4a9019c7fffe4c5373cc5fffffffac5162000008d4218c6000004f664831e0000000000000000000308bef587ffff86b16a7d600000000000000000143fd89eb0ffffd984e4b4b7fffffc1eb72f7ffffed9ff456cffffff15e6218dffffee91ec765000000043d3ac3ffffab16f280efffffcff17593efffffd2b66c2fffffff9d161fd1fffff4f0b2933fffff76f790b3e000006be1bdfa7ffffffffffffffffffdb0f5eeefffffffffffffffffff9a76ac54fffff49996412a000000000000000000000000000000002b89c156000000000000000000001a7e1edffffff89ba12a5ffffe767c3f007ffffffffffffffffffc77f8621bffffa4b0c19aa00000f706a7f57fffdfd455fe63ffff434824d3a800002a9e6d98dffff3f55ec366800005e1d1f2b5fffe033c09a0f80001caaf9323a00005aac04b4c000017ebc784d1ffff9dd35274500000fb97001d600004c9495cfe000017d569b3d000005c31c0ce17fffff8ee9342e0000000000000000002f733cd75fffff06b3c568ffffff8f34ea1bffffffffffffffffff3f333297200004780cba8280001c0d167e71ffffb60721de97fffef373437c000001c5c8a2adfffff98f46c5ea0000500393e718000236551fc5e00003e03e22c68000250b79206600009ba839496000002bbfbd325fffffbd471b6280001c9ef7f5d9fffff3186a96b000000000000000000000000000000000000000000000000000000000001f5276c6bffffed7612d41bffffb7d0cb48dffffffffffffffffffffffffffffffffe4c7559080000ffcaed1a000004f3196016800000b8bf25c7ffffc763d766b000000000000000000234b4293f80000979020f13ffff661d60d9fffffff6de1abeffffffec83b4a0ffffe4d598ccadffff4f545e17affffffffffffffffffffffffffffffffb3986028600000000000000000000000000000003749339697fffffffffffffffffffffffffffffffffffffffffffffe4c755907fffd026643787fffffffffffffffffffffffffffffffffffffffffffffa4b0c19aa00000000000000000031f377872000000000000000000000000000000012e3a564100000bba8b79e000004ca8f74a97fffdc608e8d0dffffd523abcdf7ffffffffffffffffffffffffffffffffffffffffffffcb34a3ade800000000000000000000000000000004f52326320000002d7c5c1ffffff4c0c6c6600002b113f5d98000094bd47e6e000031e791ceeffffffffffffffffffffffffffffffffffffffffffffffe4c7559080000716272066000017b7497e70000122d854a140000241a6864dfffffa72221562ffffd555fc5dd7fffff4863e5dbfffffd6fa3c3180000629e73e2a00000000000000000006fd12a0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,182572692793312)

def pool4 : List Key := [(2,3,false), (2,4,true), (2,4,false), (2,5,true), (2,6,false), (2,7,false)]
def amount4 : ℤ × ℕ := (-0x27a786fd2a000048001461fffffe4bc353a3400000000000000000000000000000000000000000000000000000000010065e748f800000d84237be0000217ac8bc87fffcf278a84b1ffffb0ec0e1d37fffcb7b9987b400001b17e616f80000031c53cc20000000000000000002139c3a5bfffff24ed60ef7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddbeb490ffffffffffffffffffffffffffffffff5c3b0b5147ffffbb3db9d7dfffffffffffffffffffffffffffffffffffffffffffffd5afc11540000337627557000000adbb763c000000000000000000000000000000000000000000000000000000000003cea69d27ffffa92aa5b8e000006007c90b0000399f1a37a600001a0adcf5d7fffeabc8d163dfffff1b0c3fc1ffffcc394622adffff904ad70bdfffffaf75aba0dfffea62a01f99fffffed74b02b1ffffe397bdbee7ffff144dd1bddffffebf20fde00000293e91d624000047478f4a8000016cc31f50c0000000000000000000000000000000000000000000000000000000000000000000000014a7cc03700000889949f9b8000216623fa34000000000000000003577f0c08bfffffffffffffffffda946b7d97fffff35edea5b8000000000000000001f036aaaffffffaec6dd98c00001dbff318cffffc51a72d1ec00005c85300f37fffffffffffffffffffffffffffffffbfd7a5f6bfffffffffffffffffb67d5ebcc1ffffb20ea4935fffffffffffffffffff0f1c5d1dffffeafd465287ffffff12912a77fffffffffffffffffdfc05d961ffffd8eb83170bffffca749ae5d7ffffb162b4d11fffff2f16edbf00000257978a80000043ca6101680000000000000000003f5898fe0000026ea6b5c40000248b31986ffffc8706d05cc00001cf69899efffffffffffffffffff91699db97fffffffffffffffff31efa3a987ffffffffffffffffffffffffffffffd7789562cffffffffffffffffffeb2f589485fffffffffffffffffffffffffffffffba271dbe3ffffffffffffffffffffffffffffffffe9f4b8555fffffffffffffffffffffffffffffffb0c078ea4ffffffe758d3dfffffa2c60f3df80002cb4f8b32ffffe70c6f15bf7fffd07d095ab5ffffc3440efa97fffe2e2e277280000037ae69dc000017644335bffffff37bf094f7fffffffffffffffffbcdbfc4e900000b423ba478000000000000000000000000000000001c4383557ffffa2d9608cc0000034d0da7e7ffff418f68bea00004a22573228000362014a077fffff37ce52e380002a62545bc40000572eaba3effffffffffffffffff61ed080c27fffea85514095fffffc37cac99ffffdd71279d55ffffff926241cfffffc4694db85ffffe8dc7a55a7fffffb0e7c4e3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdc7ead3e3bfffffc64a1b99ffffffffffffffffff8060e7de3fffffecf94f05a0000000000000000000000000000000345166136ffffdd5fdf3ee8000061301bfc17fffb68383a70e0000067baa56d7fffffffffffffffff9b1bb7d5480000000000000000001b142af280000000000000000000000000000004544aec94000000758e9d297ffff75b361f3400003ecbe9b9700000000000000000001a835c960000523dace9cc00002dbb6088f80004c682cad0200000fa9c469880002b404ba1d1ffffdd0bbfd6c7fffdf694905ee00013bc269e21ffffe94614253200007506fd45e8000103cc31db7fffff3ee86da200000cbdcaf1e5ffffea79d81537fffe86ed3bb6ffffff99b1d536ffffff68506ccdffffd6e6c5ce200005dd06c61d80000bab45a08d7fffe0ee113958000036d97bf927fffb104d774cffffe937010e407ffffd56866b05fffff7020f660ffffe3cd2a410e000027c88e191800002d250d4ffffff60e4fd7b1fffffdb39f20bdfffff1116e3b0ffffffffffffffffff77fe37f83ffffffffffffffffffb98ac96ccffffff9a6af30a00002d8f9079a80003ee1661a0fffff4fe00b20980000ca0635b7a000000000000000000000000000000000000000000000000000000000012db645ac7ffff617dab5f3fffffffffffffffffffffffffffffff90795bb58fffff877d7f952000039931db60ffffeb710e017c000004ac503e37fffffffffffffffffaf258013bfffff531e656fe000034be6ffa680000121c0d6680000000000000000001a47e624fffff7d5bcceaa00002753c3c9a80000963d3ab0400001485d1df7a000096aa7ed0f7ffff6faaec99c00000ceb10e54800051c03d5d1dfffffffffffffffffffe5aa1effffffb5b916e6f0000005e103ea3ffffffffffffffffffc0886e5edfffffffffffffffffd04f19000e00004d17bcec27fffff426cb1de0000036108def80001dbc32942e000014c0c4429000000000000000000ca8ceff8400000e3a4ac86bffffffffffffffffffd9837b131ffffad3a0af06fffffff4efc99200000831e3ee67ffffffffffffffffff7020f660fffffffffffffffffffc0c4370b7ffffa5ba75752000001569a7727fffffffffffffffffe6027ef0c00000b46b2e473fffff66ee3cd07fffe41211b9dbffffdc0bd8595fffffed9f80a5e000001c4383558000000000000000004ee7ac09900001b8b3daa96000276caf5e3580001bed6273d3ffffda119cb7f000013a2dbabea000023e3f8647800008ccfaf72dffffa09b1c1957fffd56c279357ffff778f5a887000019b00c763e00003ebe71dc27ffff8e0bde903fffffdcf11aeafffffe95776757fffffbd5f6a7effffffc93120e7fffffae04ea8d800003791e981fffffff9c0b12800002282f74a2e00009fc2343908000380aa4a6d8000021947959700000ab2a7366200007bd867fc0000004e80c4aa6000046b95c5dc8000218bbe2580000140b5c30a8fffff99a0c9bdfffffb337a0ada7fffecf2fb0c0a0000008ae742cfffffe5c3852e9fffffe652e889000000000000000000000000000000006c04a55a3fffffffffffffffffffffffffffffffffffffffffffff43b4bf3dc00001fc43186d000008226418edfffffbc6d9d66000018e6298e0c00005b4251486ffffff23c6f551ffff959e95b0480000793f42fc200007f2ef128480002dfaec4542000242879629f00000150b56bcc0001947d1295700001db4905d0a000108463161ffffffdc083d983fffff1b79c42d7ffffb964cb188000017e649f7a7ffffffffffffffffff6ce7c82f80000000000000000000000000000000000000000000000000000000000f4401a0afffffffffffffffffff3ba6b252600000000000000000000000000000008e9cf2b73fffffffffffffffffffffffffffffffec8cd11c86000035402b6d9000046aac19fde00000daf70cb5fffffece058629ffffd293c6d8b00000000000000000033e62db38000000000000000000011601362fffffffffffffffffffffffffffffffe6cfae95e20000000000000000022e469953fffffb2ca8a16d80000a89fc3cae00003d9c75f560000000000000000000a506dc80fffffffffffffffffffffffffffffffeaa8aaa3c4000000000000000000ebdab6209ffffffa42ca4a800001066e464000000e96079b980000000000000000006007207e80000a081cbe7dffffff2674285000000000000000000000000000000000000000000000020cdc8c800000626b55b0400001ef7fc9c20000000000000000003a9cda92a0000000000000000000000000000000000000000000000000000000000000000000000000000000000,283945165694848)

def pool5 : List Key := [(2,8,true), (2,8,false), (2,9,true), (2,9,false), (3,4,true), (3,5,false), (3,7,false)]
def amount5 : ℤ × ℕ := (0x11bae7c7f3ffffb75f2769afffff16e1760bc00000000000000000000000000000004632eed0f80000eafbbc3780000cd687356b0000012fab0e51fffff4e6184f67fffd79f9652860000a59c87a9180005a276dc4dc0000ab03c5c00fffff650f89f22000002138856980002872fb7b560000000000000000000000000000000000000000000000000000000000000000000000001f0309cf000000000000000000000000000000000991c8475000001e83da4640000000000000000000000000000000000000000000001d6c2c374000004f3acbf47fffff0d2fc0c00000000000000000000000000000000040d539da0000000000000000000c30d0d0980001cb5402e81ffffe91b5c9e9000009feffe3620000148d457f9000001102ed4280000908981aa600002b2b232f1a00001c4e9853c000003c914412800002fcd40e0b000011809a62de0000253eac71700001a56a26ea800002d3342cd8ffffd88f6ea8e9ffffd1fdebc2d800012b95a87b60000058a053a400000000000000000008cc78082800002a0292609fffffffffffffffffebf464651a0000394827ceaffffd561dd37ce0000000000000000022831f677c000000000000000000bdf9c138c000005f70bbb60000000000000000001a98dafee800006fa3f6477ffff4a9caa4fcffffe5ff7fe653fffff73cb29840000000000000000000000000000000028ade442000000000000000000001d188165fffffaf40084f0000000000000000000303694d9800003ce0e9d6ffffffffffffffffffffffffffffffffce2bf70607fffd27eca5053ffffdd26b8849ffffe8dfe86e1a00001c934fb80ffffffffffffffffffd10d51f4e7ffffffffffffffffffae33e797fffffcc6327815ffffee0e49ddb00000cf7017475ffffec6f8b6e4800000e2565dcdfffffc1c3a7f000000000000000000045dff72618000000000000000000000000000000012de57765ffffffffffffffffffd08d375d00000000000000000000000000000000ac462258d7ffffffffffffffffffffffffffffffea28206d540000000000000000001743af8e40000065d4c96280000000000000000052b8c10ecfffff9839910200000eea6239b800002622663101ffffe96f3915e800000eeef2f9fffffc1d2cc3797fffed7f6c25420000097feb1e3800000000000000000482603a0c80000c0cd6cab0000000000000000000000000000000004e425f92ffffee522001d200006a900340f800007fa8553140001bff7ff1dd800026701162a6000008cb2480600001ed7412467fffff78dd96e90000000000000000005a290042300001068459a51fffffcc22d0ae0000020ca0275e000000633cec2ffffff594e747dfffffb601de30ffffffefc7ce43fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5f07852b8000002b70c3a60000000000000000006115de1918000241a2ba7e9fffffffffffffffffffffffffffffffcc8a279e37fffefb9834a6c00009a1a76c5efffff5017a8680000010900ca75ffffffffffffffffffd4a343e597fffffffffffffffffe5b612f610000016563ebc800000000000000000055d51f26bffffb7baa368e7ffffcb33aba99ffffe232d1e4c800000000000000000586ca844d7fffe32c0cff3c000055602720d8000286b8748cdffff44dbb338f7ffff5e254dda1ffff8a2d8805780002f73987d7000019b34c89b2000034fbdfc923ffff6219b78257fffc5f4783578000015920ce79fffff63767116fffffc6fbfe37affffda41e2513dffffd5f6bfb647fffefa65c6a78000000f8bd89fffffe9abcea0f3ffff8e2e70867ffffd06356719e000104d602d5bffffd9fa793757ffff8c5c93049fffff594a2d246000016fc1c2980000118026faf1fffff0b113bef0000068a68aa860000586c807b40000019f89c8920000093b7d266800000f41008220000d9bc30e3affffffffffffffffffc84ce4cb97ffffeec5b8abc0000e0b4d9b49000000bda8dd51ffff62a3ecfb07ffffeb3c9b68c000000000000000000094b961f8000000000000000001b003a9db7fffff5f5ccd9b7fffee0514116bffffc91e95676800000000000000000289a7d0db00000e842ebfb600007a92ed1107ffff1fb7e50fdffffcc6a2f0cfffffff939ac61800000018100c2fffffd77e3beddfffe442c74f46ffffe21ea2c00a000038c58f97effffda445daf9a00004807c6fa37ffff64998d719ffffebe25868bffffdde1875abdffffeb2e738aeffffe501d121f1fffeef53119fdffffddbe779856000000751e05f800005b1dd11d5ffff6eeac09c27ffffd66f423fc000091f60fe4ffffffbd4696c07ffffffffffffffffff628fee53fffffcb086e96400000118d4cc88000004beac39480000c3521a1e7ffff0a954c0a87fffffffffffffffffe9f2342f2ffffdf695449a20000000000000000007224a620fffffbc17a76d8000001fe76cc6dffff84db5f7c70000000000000000000823ff5ff000000000000000000167c51420fffff5e18eaf72000000a6adf62fffffffffffffffffffe4e180f48000000000000000000733e7481000006d54a798c00002da9b2d92000000000000000000008a57b350000000000000000002a5bdc4ef0000047cb37ade000012645a7ddfffff989a644d20000e092c0d33000000b7b897dc000097176c484ffffe59f299751ffff98c6c8ceb000002bc888c94000032fe888fffffff73a3c471a00001bf95869fffffe7eb0458d2000070c1d9b1c7ffffe89edce880000000000000000000737adb3ffffff6fbbadc000001d579c8417fffffffffffffffffc6398d9743ffffe1e592be60000303bd9845fffffd3fef154cfffff231a59a3c00007c9337093fffffd8d5040e7ffffde500d0aa7fffeed47ffc820000347b7f48c7fffde71894567fffee702b15d9ffffa30376ccafffffecbb9a38f7fffc270eebd21ffff6c9a658467fffffffffffffffffffffffffffffffdb96be6d80000000000000000001743af8e4000008e3e882d000022ad980421ffffc3de396b7fffff89e96d5e60000054a6d9c5ffffe3751af73dffffa65dc58db7ffff715e3f9cbffff0b7efe78efffff68bbfd3a9ffffb5669e4170000195fb01d4c0000ffefae8d5000006427839420000583d804d9000018856a613e000014477aab100000208ffd7fbfffff98ffdfc7fffffff619be960000000000000000000000000000000027b296910000000000000000000000000000000000000000000000000000000000090ec8e99e000000000000000000af92fe281fffff6eecedecfffffc592af3d40000b2cfc20f47fffffffffffffffffe8f5105217fffff6d11188800010cb5fc68cfffff43428dc33ffffdbf256455ffffff5c5cac140000833b23224000000000000000000000000000000000000000000000395dadea27ffffffffffffffffffffffffffffffd961f6a373ffff3e4c60d3cfffff40921ac8e000082419c677fffff1a8cc6defffff403ca40b8000001e800a44e0000394bb8ba800000000000000000005958faf1ffffe19e1d53b5ffff93cf638e20000014e141ed1ffffbb0671dfb7fffff1f53a293ffffe425a00eeffffffffffffffffff9ef05a182ffffc6f929a9ae0000000000000000008aeb4348dffffffffffffffffffffffffffffffffdde61cf7fffffd911b45c5fffffe7b4f98b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,258098165755944)

def pool6 : List Key := [(3,8,true), (3,9,false), (4,4,false), (4,5,false), (4,6,false), (4,7,false)]
def amount6 : ℤ × ℕ := (-0x2df3581919fffff97716e3a7fffc51ac9725a000000000000000000000000000000015f11806880000079f08326000051ad6061dffffff68d67567fffff37d1b2df00001b619b8b4a0000349bf8b3d800034d5723588000138e5e3e1a80000191c5c26c0000021f8b48a000029080cb7e7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf2a37f7fffffffffffffffffffffffffffffffef2c8757b7ffff92899045a00000000000000000000000000000000000000000000057f22c7a000000a38f3f430000007649007bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff744431b3fffffbad8468ebfffffbd721f307fffff11a8e66dfffffd7de6218000000d497909dffffc6b104f5b7ffff5a8e59dd3ffff87bd45a238000019ab0111400002d0069d5c8000025db96c0dffffbb3c048af7ffff8fb889cb40000037a38eae800022e2687957ffffe4d8801a180002a4a72dcb5fffff06026f2efffffffffffffffffffad84374700000066b6256fffffffffffffffffff0114bbd31ffff82df53784ffffd61882e86bfffffffffffffffffc54878fdb8000000000000000000de0e83c11fffff1809ebaf000000000000000000334e0565a7fffff21d12815ffffe31424da47fffe53baf305000001693b9130fffffd953e5d17ffffebb272412ffffffa965f6c800000181bb184fffffcfe2c3747fffffec39ac797fffffffffffffffffffcda7720000000e59e5e9e00000000000000000000000000000001cb9ea6a5fffff5188f3eaffffffdb234e4c800005df41c307fffffe24b58ddffffffffffffffffffb99d967400000000000000000000f119bc6700001c4c841ada00000766b1ecdfffff341a85f0400000318a298bffffffe887b05a00000152af0c17fffffffffffffffffb04a7c959ffffffc21fd61c0000000000000000000dd201444000000000000000001100665dedfffffffffffffffffffffffffffffffc2301b4970000000000000000000000000000000018cb5529ffffffffffffffffffff4187f32fffffe3b5965267fffffffffffffffffbf8a3f960ffffe9b7dbd09c0000e1b1f4c3d8000166c4b5e6fffffdd4f9578a00002e5214860c0000012e954e57ffffec73c4521fffff200edabffffffffffffffffffeedefda3aa7fffda3096671ffffffffffffffffffffffffffffffffea0ecdf92fffffb3dafc61400004b33fbb944000114888db4a000013e2aada1ffffc24ed888a9fffff550e1111fffff2726f726fffff74833c86c00000000000000000091e2eab06fffff100310e0e000003671b65b00002a760b0413fffffff308719800000514b45840000003937ca2000006f0d60d7e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9ad3c9f000000054046e9ffffffffffffffffffc59070740ffffff3001914c00000000000000000000000000000000d98efb2e7ffff629844cf7ffff76b925503ffffdbd63febb5ffff2ebf50d21ffffffffffffffffffe023c56c37ffffd386e1e420000276de4e6f00000000000000000000000000000001050dd84c0000023bd23a4a000001ad58e3a5ffffed2a992247ffffffffffffffffff8cce930e000023f78adcd800001a551740c40002cbcc6f35c00015218a135380000330a3115e0000757a244d280001546d0ac0800007ec9a80c6ffffefabd2a683ffff26c772f54ffffcf8b9075fbffff6ef2e389480000e250bc99c00000d2a0a21000001e5e20a4d800000919b0a447ffffaf9eac99c00003d4e2c3e97fffec3b9772e800007096ff95300000e5f1b2e08000019075c213000023826cd8b3ffffb18a8cdfcfffff9adcf8e2e000028dc1ace97ffffec28d594e00003a7ab12b07fffebf67fe38c00008b42bcf520000034daee028000025489bfa47fffffe3c4b007ffff827caf4857fffffffffffffffffff1bf01267fffff0bbea1200000579d86323fffffda8eac90fffffef79a914180002d00e0c79c0000000000000000004788a26b1ffff3d303c1c27ffff8631dbde7fffeb8e48bcf9000009cdc7fa09ffffd9c984056000005bf83a5a5ffffe08d4fdfb8000080d53c4800000182cf1c07000021ec26057dffffff0a479268000000000000000005ce713aa8000000983f4da2000085d6fa11d0000006d3fe9a5ffff78f1c7d7d7ffff50c96d881ffff1b596062c7fffd485d4298000000a399e80bffffea0e683e09fffeceff14cb07ffffed3d93816000015718c93600001bd435359ffffffc60e5a48fffff901160f9fffff8e79a6f157fffffffffffffffffda8507b18ffffeac53dcb1a000000000000000000a02cf6ef7fffff4b60983d7fffff3a33279dfffffda359d5a000001abc8ca2dffffa7960c8558000000000000000000950406737fffffa8518ed0000000000000000000a36ecb6d7ffffdcee3b54e7ffffd1aaa588fffff9e2a276cc7ffffffffffffffffffeefb15177ffffffffffffffffff30444cc1fffffce329bcbdfffffe44aaae37ffffffffffffffffffffaf725000000000000000000008f4cc7327ffffba5a22fa7fffffe1251b62fffffffffffffffffffe3e963b57ffffd764e4825ffff42209de377fffedfe766a04000049170dd0500001635a5b3140000b13bef6c8ffffeeba39f59000012a66abbfb000003dffc2b200000403c0642e000028f7d1d7dc00006dc7a3d7300001acaaed3dfffff243ee1cbe000003c879fb9e000017e733702ffffff6100d87c00000000000000000008dbf34c7fffffb148681d800007a3729b3000000000000000000203a06061c000080822622c7fffecc8156f57ffffdfa21f51e00001903403d9bffff5899a104e00000033a2f89dfffedfb1829d18000229d666b11ffff9c8308c66ffffef5aa3f1bffffedb40f80f98000263f3f47e7ffff7a430eb5dfffff74b2fdfc4000014797af197fffffffffffffffffffffffffffffffc10f7a9f5fffffffffffffffffff4187f33000000c6cba5370000078cc19b8c0000847eade0a0000061a571115fffffb961d9260000083ce06e2fffff62c65a6247ffffb655e821a0000b014d80e300000b0a0aafa5ffff15a483a12ffff939c8b4f0000016caa0c710fffff369034aa4000081fecf1fdfffff31f5b6e0400001cc666bacffffffbbec545e00000352c18be8000000843c9e4000000000000000000000000000000001629327180000000000000000000000000000000000000000000000000000000002a41093e26000000000000000000a15a66dae000001c36eaab800004682838de0000f033e35027ffffd764e4826000036dead64c800008be873863ffffabe52b7ebffffe85275e46c00000c1da4995ffffffe84d26ae00000a4344811000000000000000000000000000000000000000000000a60fa0d037ffffffffffffffffffffffffffffffc99b27b2a40000bcdb06b59fffff9593174860000dbca589fcffffb8bea7632e00006814412aa00000cd5f403d600000b4c5d06cfffffffffffffffffffffffffffffffed95890c3c0000777b32c868000055329520dffffffd5369d77ffffe5ea760efffffc6adcf6dcfffffffffffffffffffd3d1bb43fffff3a7aa36ba000000000000000000182fb0c0c0000000000000000000000000000000009eb638f7ffffc5f1ac98600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,223328093624208)

def pool7 : List Key := [(4,8,true), (4,8,false), (4,9,true), (4,9,false), (5,7,false), (5,8,true), (5,9,false)]
def amount7 : ℤ × ℕ := (0x7c3899b4600001e1632f0a7ffff76c40fe8a00000000000000000000000000000003a764bfe80000054281d6abffff5c3ecca2d800001a6b05f2fffffecd046f2b000001e6f26a8bffff86d954dad000024fa30cc320000a6d9d81f800000dc0a09448000002166889f800004fa9522fa0000000000000000000000000000000000000000000000000000000000000000000000000f888cdb0000000000000000000000000000000001504426f800000ef54423200000000000000000000000000000000000000000000006541e8b5fffffe7dcd183000002dbaa732600000000000000000000000000000000cdc4a3658000000000000000000df3142efffffeaadda472a000033e38538000000ec57b83d000004f2df6a5e80000d0675b7dc000022c82c6b27fffe3e54f92ce000009bec9f8b800001d1c37139ffffc33812a6980000564693d63fffff675585b60000316b1657b60000004cbf44c7fffda299d9ff5fffff0ba2ce4affffa6dbbae32a00000426e6b2a000000000000000000055b65088fffffe6c898d0c000000000000000000b4af9d0500000cd695f11a800022ca61195dffffffffffffffffff230da178c000000000000000003a41b671c000000bb2fb6b980000000000000000074a4865048000049de8b15c000016ae3b5c67fff9e97cfbbfbffffff3f785960000009dfc62a80000052f14d6500000171bcafb5fffff604a3070fffffe32de80de00000c34750aa000000000000000000094cf3834fffffdd576b8c7fffffffffffffffffffffffffffffffc95709f61ffffd834719687ffffef5b463d47ffffa07c77847ffffe9f51eb647fffffffffffffffffd386cfcf7fffffffffffffffffff6d5f6c0d7ffff7b1e023c200001434e0084800008535928e200006da36dbdb0000005a68de1e00000248888df7fffffffffffffffff43ed4fbae0000000fcc7043fffffffffffffffffff68ed2bbc000000000000000000d4fac5ebffffffffffffffffffffffffffffffffd58e82e477ffffffffffffffffffffffffffffffe6b077a9b200000000000000000011702f54a00001823a785b80000000000000000097c2d1e0300003667941d35ffffcfe574107000023576e036c000113099fc32000021f83cd7dc000003d9dd889fffffe88864f59ffffd32ca2aaa8000000000000000002490c656c000000ceaa57bc0000000000000000000000000000000148dcc63100001f0fcdd7d00000adeae6234000009e7c52205fffedb9a91b8b0000176a98790c0000418afdf9d7ffff89b3fb23000001ad00f8e0fffffffffffffffffff2e8988e4800014b985796c000054de4cb9300001e1bb4646800000031b4f5effffff63b0426a000012b4f6f52800004f0442c1dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb5eca5e8c000002d442770ffffffffffffffffffb0fe987618000131f72ca69ffffffffffffffffffffffffffffffff598878cc00000786cf827800001279a388afffff702e0deb9fffff3394fe130000000000000000000b897b90d800000b5af0b0dffffc5bf868d9000002245edaf1fffffffffffffffffe309ede26bffff6c948e71a80000426b36655ffffc621b931c7fffffffffffffffff9ed7f4933ffffb0919540840000bdc4164170000444a3ce10fffff87774b788ffffedacd91c91ffffef59271b77fffd1d89ac6a40000e29402db5000010b78aae25ffffe5d64a88f000017639fa6280000415852ef8800022668fa9fdffffcd532597c7fffdcef15347bfffff35761deefffff2c7818859fffedfdf96f927fffcf8a14ab69fffed13b6db4b80003a73b50249ffffd3dbb2fe580006907f85d7bffff318e22ae4800021bbb603c3ffffd572524ef7fffed06028cbfffffe54d8ecceffffff1c98256c000037ec4073b00000786e3dc5a00002a77bf84f80000067b226bfffff03a8bc53780000000000000000010bd596d6800003611cdde7ffffb65438cb27fffdd636424140000026d11da87fffbf3a3ffa220000000000000000002d9e933e6000031bda976180002dabbd96f600003b4bd407a0000166c87eab7ffffee43144b1000002cd1b68f9ffff9e81180dd7fffd6c1501140000089f8255d280000a2ac09fc9ffffe9f6798500000071e77dee1ffffdbb157f49fffff5995160940000e7397c9f47ffffcd5372e2200003775983448000107ee94f89ffffede0fbf057ffff6921c82f7ffff871eba7a000002cf118a5ae0000392d2337b7ffffe94bb758c0000b07d668787fffa9ca1bbfa6000002131ccab80000037cf10bc00002c50c94700000000000000000003010d8487fffff16bb57854000000000000000000c41ecb9a200005ce3ee0387ffffe60fc72820000069ac17cc000009d3f2a25bffffab06d393d7fffffffffffffffffae32ae2b080001d789a0e79ffffffffffffffffffbaeaf887bffffc34da7aee00000f3c4915b1ffffc1072a3ec8000000000000000000413d82cb00000000000000000038adaf50300000169605e6e0000003e97bde80000000000000000005c57c3847fffffffffffffffffffb203f2480000d7a3af0a000002c0249408000000000000000000004207ea8000000a5e29ac9ffffa21e06ac8800006cb86c3fe00004d80c0a8c800006ab3c1628000125f4d304efffff9a44d9c77fffecbb675e8180002f5ec71e7fffffdb7d5aa7c7ffff794db5c4fffffbf9d34639ffffe0f202252c0000e2b5a73c1800018b2e21ce5fffff48d20d66800000eb59c4effffffffffffffffffff8601667c000001ee46972ffffe82ebee567fffffffffffffffffd6e684f519ffffbe969440f0000055b82fc4c00001e3e47e1dfffff9038a2a8dffffd6b531cec80000062b72ad400000fa6ac3a00000133ad7fc8dffffb95ae737b00002489ee9c63ffff6426ee7597fffb8a9f4d40a000045283c024ffffeec9da3a5bffffbe0ac3fd5ffffffffffffffffffffffffffffffffb7080c14800000000000000000011702f54a000012fd9ab50800006d37dfdf200003cc4e5246fffffdc9ff4065fffff73b693c0ffffe842c72f97ffff55b12f8a8000005c5b003e7ffff02c67271780000515222e2a00000fcc2a2577ffffe261d2f3e000001aada456000011c85e1e8200002254375fd00002b91e7cb1bffffc412a6f1000000104f60b2bffffed78855e88000056eaab675ffffffffffffffffffffffffffffffffdd4fb08afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcd6a2ae6dffffffffffffffffffa7b0df88a00001351cfdc07fffe258a4f2e800008e9355d85800000a5e29ac9ffffe67bde02f7fffed2b6f3290000147411fdc60000474b689959ffffb0957a35e7fffe77cc62380000012281425c7ffffffffffffffffffffffffffffffffffffffffffffd2c6b823f7ffffffffffffffffffffffffffffffd2166308fdffff3a237400700001996a474d20000d77000b617fffec54fa2b31ffffdaecdb863fffff344726ba2000000538d32080000000000000000008917b6bc7fffef9bec8c45fffff87e2ba377ffff3b9be29edfffff6a5ee6647fffffdb2288b7fffffbcd583337fffffffffffffffffa38182cd07fffcdfb95e273fffffffffffffffffffe6cad005fffffffffffffffffffffffffffffffffaac49617fffffccf0782e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,269125472009016)

def pool8 : List Key := [(6,7,false), (6,9,true), (6,9,false), (7,8,true), (7,8,false), (7,9,false), (8,9,false), (9,9,false)]
def amount8 : ℤ × ℕ := (-0x18ee3dbb4c00003159eb89bfffff292a8f79ffffeb3f44c11fffffff351aa99ffffffbd2c7ffbfffffd51558517fffffffffffffffff61c8b870680000046866fb00000000000000000017aaf4d339fffff505fc53d7fffe09612e754000079e9100b27ffff9a167fcc40000000000000000013fd0d4dcbffffffffffffffffffffffffffffffffd1cf6c97ffffffffffffffffffec1ca9ee27ffffee2cbe14a00000000000000000038d14b6e9fffffb545bb0a7ffffe8d9d15b7ffffffffffffffffff798f227eb000043ea1144c800003244d5e3400000256a3b4cbffffffffffffffffffffffffffffffff875d70d80000749de8ca1ffffffc0e7c3f60000130d54fdcfffff7caa0c74dfffff64fad0effffffd5df13c37ffffffffffffffffff15e46ae99ffffd1484a2b67ffff21e5a47b3ffffb750e4b5ffffffc425d2977ffffc89138b94800000000000000000203112d7b0000000000000000000000000000000011e29e70ffffff43ed8158000002f9cb5b6bfffffe9d0c2ed7fffe0684dbee8fffffe5ca3852800000000000000000000000000000000308924c5ffff8e384e56780000000000000000000000000000001cab081afdffffc44b21f2a7ffff74af479a3ffffe4e5ea49e7ffffee2803db5ffffdf68b08ac0000034b723a9800000600271648000000000000000002eea6cc17800000d24f0120000003be5c1e10000015b7ab84bffffff2561dbb800001f3a11a34000003e19de52ffffff81555015ffffeeda2ad95ffffffffffffffffffffffffffffffff4828ad94e000006d9306ddfffff68e425929fffffd3c7fd917ffff989737fe800000000000000000000000000000000010a088c8000018a2ac8a3ffffcd8ed53e77fffeb4c3489760000003cc4f33ffffffffffffffffffe039a3f727ffffffffffffffffff7e0e8276ffffffffffffffffffffffffffffffffeeb63dec6ffffffe7df7cf8000000000000000008c1ef0d39bffffffffffffffffffffffffffffffffffffffffffffdb2df96df7ffffffffffffffffffffffffffffffdb7a315e07fffff45daa1c380000019dd7a1c00000000000000000000000000000000f7a8f85a8000006edfc22dfffff9cbdd2567ffffffffffffffffffffffffffffffff758c3dd3fffffffffffffffffff0e781d31ffffff033f7667fffffffffffffffffc46c0d2467ffffeb030779e00000000000000000000000000000000a7171f57800001f953b751ffffea6506cc27fffffffffffffffff745986fccfffff89184ab2dffffa988863d8000000000000000000000000000000000000000000000987dd030a800000000000000000058a3598f0000000000000000000166fa45e7ffffff0701369ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff30acffcaffffffffffffffffffc5e825806ffffec72f6297dffffe1e44e9b37ffffd43d9b983ffffa6fefb61b800003b49f03220000000000000000004164b7ecbffffc4b6874dffffffbdf7d95940000052ab0336fffffcf3e8b616000044ebc7d7b800004470b0ca400002d4d2111780000cc3d522f7ffffa9dd693b380001b932e32bffffff65956a56000043acc42ae5fffffffffffffffffffffffffffffffb6409a2bf7ffffdb5009fe9fffff5971a963000044de526393ffffd0ba1289a00002dc12bc6380000e04d77e2980002ead71f41c000034007fbea0000026568a48600002828aa2487fffd1b6f27bcffffff3ec4de847fffffffffffffffffd9fc02f8efffffec61c134dffffd8275e73afffffe1cc0751a000002bc281defffffaec1c6b6e00005bba2599d00000cd469b36e0000a6efd0f498000091713f8c80001888bea4c0000023613b2f24000000000000000000e51a573c6000017f609a6f80000170b7a50800003d2e034f47ffff9e5502fc400000000000000000013a4302d00000000000000000000000000000000925bf2457fffffffffffffffffee0dffdb34fffffa74fec78bfffff6e533cd80000031653ea97ffffc6424f97800001ccd7d124dffffc8dc69a24000009bfb73852000077fc56a16800032346f636e000007f5fbbdd80000aa2bdeaf1ffff96cf58db8ffffedcdcb9b1e0000157949607ffffe82adc01d00000187bad0a7800015620fdb53ffffffffffffffffffbcf72fa9000008f64f3d0cffffda6c5dcafbffff28a435b4000000000000000000033cd54f7d7fffee936017ee00008d2215b2c7fffe9ec2d19c400003a289c062800007e3d042dbffffe028897d4800000f75cb4a1ffffb1669ce9280002cd0e2d645fffffd413bc77ffffff162d21c9ffffffffffffffffffffffffffffffff3f9cbabd7ffffcd3b9588c00000fc584c3b7ffffc9cbe54ebffffec220e9f180001fa4e26e55fffff6236882f800012121d5b7800002d3f7b633fffff8718926f000003b95739fb00000690308e35ffffa156df755fffffcce04179000000b64f357c7ffff58a840f6c000005fddaeb9fffffffffffffffffff6f756b03ffffffffffffffffff2f6da894cfffffe4b0c79edfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe5b4752ffffffffffffffffffffffffffffffffffffffffffffffff7e00e84800003d289f5be00002c0c43d1e000013938bf763ffff5419fc701ffffddc9c0358e00000462b898400002030a9e33e0000108c51aab7fffe18b111b01ffffc4d0732da7fffffffffffffffffffffffffffffffe091ad5b400000ea663b2c800007dcd5c21dffffffffffffffffffffffffffffffffffffffffffffff9dfb7081fffffef9fba4800000000000000000000000000000001f6520f918000026ac5e8b67fffe757e64ed5ffffffffffffffffffa524f8201fffffffffffffffffffdefeaf0dffffbc2a26d1d800010e599f2a20000705b81b88fffff542e58c0400006b15d34597ffffcb8c0a84c0000aa458559380000e444510b200003a73612040000000000000000000000000000000000000000000000000000000000001fe59addffffffffffffffffff5d3b70c11fffff338e23d400000f94a3e097ffffd188d36c37ffff284197cc9ffff762b6c05ffffff241de40ae00006a93b0896800015f832c1f7fffed114cf4627ffff3599d76bbffff882641232fffffd5f957633ffffaa6cbb4bf8000051082bca9ffffbde13f80dffffff9b8e2eea000000d36cea880000000000000000000000000000000000000000000000e5005f5bffffffffffffffffffffffffffffffffffffffffffffe49c649e7800004e5ed74d00000000000000000015a547918ffffffa890a2157fffc5c29f9599fffffeaa92092000024e945babc0000184aedb7f7ffff5efb7b90ffffe744f1f9cd7fffdeac09638e000028de10e3e800012f599d2840000312fbaa827ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd1cf6c98000003bee102bbfffe9dc19f3457fffacd7e34a5e00004ffe506247fffd2f8b38f0dfffff3f8a8d847ffffe0921b379fffffffffffffffffcf5b526a43000108b02c2307fffd4e4ec95d1ffffde5737af17fffed7753cf99ffffe1e727bb5800002e840be93fffffb18704d3800003792009edfffffeb0d62b6fffffb93a6ad39ffffffffffffffffffffcb4b77400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,262813443287648)

def pool : List Key := (List.append pool0 (List.append pool1 (List.append pool2 (List.append pool3 (List.append pool4 (List.append pool5 (List.append pool6 (List.append pool7 pool8))))))))

/-- Absolute contributions are bounded so that signed coefficient
columns cannot overlap in the positional representation. -/
def total : ℤ × ℕ := packAdd (packAdd value0 (packAdd value1 (packAdd value2 (packAdd value3 (packAdd value4 (packAdd value5 (packAdd value6 (packAdd value7 value8)))))))) (packAdd amount0 (packAdd amount1 (packAdd amount2 (packAdd amount3 (packAdd amount4 (packAdd amount5 (packAdd amount6 (packAdd amount7 amount8))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma total_checked : packCheck 54 cr8.size total = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma octagon : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2.H4 := by
  have h₇ : Jumps 6 cr6 cr7 cj7 := fun i _ hs => jump_ok cchecked7 i hs
  have h₈ : Jumps 7 cr7 cr8 cj8 := fun i _ hs => jump_ok cchecked8 i hs
  have hi : ∀ i : Fin cr7.size, cr7[i] < 2^(tri 7) := by decide +kernel
  have hk : keyOK pc pg pz = true := by decide +kernel
  have hg : gramOK pg pz = true := by decide +kernel
  have he : pool = keyList pc := by decide +kernel
  have hf : pool.all (fits pc pp) = true := by decide +kernel
  have proof0 : flagPack 54 cj7 cj8 pc pp pg pool0 = amount0 := by decide +kernel
  have proof1 : flagPack 54 cj7 cj8 pc pp pg pool1 = amount1 := by decide +kernel
  have proof2 : flagPack 54 cj7 cj8 pc pp pg pool2 = amount2 := by decide +kernel
  have proof3 : flagPack 54 cj7 cj8 pc pp pg pool3 = amount3 := by decide +kernel
  have proof4 : flagPack 54 cj7 cj8 pc pp pg pool4 = amount4 := by decide +kernel
  have proof5 : flagPack 54 cj7 cj8 pc pp pg pool5 = amount5 := by decide +kernel
  have proof6 : flagPack 54 cj7 cj8 pc pp pg pool6 = amount6 := by decide +kernel
  have proof7 : flagPack 54 cj7 cj8 pc pp pg pool7 = amount7 := by decide +kernel
  have proof8 : flagPack 54 cj7 cj8 pc pp pg pool8 = amount8 := by decide +kernel
  have verified0 : partialPack 54 cj7 cj8 group0 = value0 := by decide +kernel
  have verified1 : partialPack 54 cj7 cj8 group1 = value1 := by decide +kernel
  have verified2 : partialPack 54 cj7 cj8 group2 = value2 := by decide +kernel
  have verified3 : partialPack 54 cj7 cj8 group3 = value3 := by decide +kernel
  have verified4 : partialPack 54 cj7 cj8 group4 = value4 := by decide +kernel
  have verified5 : partialPack 54 cj7 cj8 group5 = value5 := by decide +kernel
  have verified6 : partialPack 54 cj7 cj8 group6 = value6 := by decide +kernel
  have verified7 : partialPack 54 cj7 cj8 group7 = value7 := by decide +kernel
  have verified8 : partialPack 54 cj7 cj8 group8 = value8 := by decide +kernel
  have h := (add_verified verified0 (add_verified verified1 (add_verified verified2 (add_verified verified3 (add_verified verified4 (add_verified verified5 (add_verified verified6 (add_verified verified7 verified8))))))))
  have j := (combine_flags proof0 (combine_flags proof1 (combine_flags proof2 (combine_flags proof3 (combine_flags proof4 (combine_flags proof5 (combine_flags proof6 (combine_flags proof7 proof8))))))))
  refine concludePair h₇ h₈ hi ccover8 54 (List.append group0 (List.append group1 (List.append group2 (List.append group3 (List.append group4 (List.append group5 (List.append group6 (List.append group7 group8)))))))) pc pp pg pz pool hk hg he hf ?_
  exact (congrArg (packCheck 54 cr8.size) (congrArg₂ packAdd h j)).trans total_checked

end E23Certificate

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2.H4 := by
  exact E23Certificate.octagon
