import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R2

-- Step Erdos23.erdos_23.variants.n5.R1.H1.R2.H3: hypothesis H3 of reduction Erdos23.erdos_23.variants.n5.R1.H1.R2
-- Credit: @lastguru-net

/-!
## A cut of cost at most 25 for triangle-free graphs on 25 vertices with at most 89 edges

Assume every cut loses at least 26 edges. Fix an ordered induced copy of a
six-vertex graph. Color its vertices individually, and give every remaining
vertex a color determined by its neighbors in the copy. Averaging over the
19 × 18 ordered pairs of remaining vertices recovers the full cost of this
cut. The edge bound gives another inequality on the same pairs. A third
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
checker combine eight such squares by simple table lookups.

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
      178 - pairScore (fun i j => if R i j then 1 else 0)
        (fun i => if a i then 1 else 0) (if e then 1 else 0)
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

lemma score_sum (G : SimpleGraph V) (card : Fintype.card V = 25) (hi : edges G ≤ 178)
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
    rw [hc 178, pairScore_sum p hp hs w ws wd]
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
      178 - ((octRootEdges R + 38 * octDegree a + 342 * e.toNat : ℕ) : ℤ)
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
    (card : Fintype.card V = 25) (hi : edges G ≤ 178) (no : ∀ c, 52 ≤ loss G c)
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
    edges G ≤ 178 → (∀ c, 52 ≤ loss G c) → False) :
    OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2.H3 := by
  intro G dec tri _ _ upper _ _ _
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

lemma weighted_nonneg (G : SimpleGraph (Fin 25)) (high : edges G ≤ 178)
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
    (high : edges G ≤ 178) (no : ∀ c, 52 ≤ loss G c)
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
    OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2.H3 := by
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
  (30,.square (sqDigit 0x4b09120e37f1a45014126b0e03f51fa3e0002f0ca1b55229c5d9b382e86d94727c26262530a581c0490e897f7bcd564bbd04b093d93af642a8897d2d22f067925238712c71fa3994e49958936848a9097733137457131a58)),
  (4,.square (sqDigit 0x4b09a465160760d0d1aa7480cdf136a328a00009d97a44c90c9a39e62e5b153a896a04ad32a580662d8d02a82026103ac7d4b092dc2b2e522825a22fe22456d232642aedd65840d4fc9a9aa9f44788e592208302ad12a258)),
  (68,.square (sqDigit 0x4b09612c2584b09612c2684b09612c3504b03e9572584b09612c1b04b0539fd2584b1180002585709612c2584b09612c1f84b12c0282584b02d9b12586009612c2584b0809db2582c09612c2584909612c2584b09612c258)),
  (2380,.square (sqDigit 0x17242c859e82167a0f42022167a0f42023d0809011ee2167a0f42023d0809011ee3d0809011ee4047b8f73042167a0f42023d0809011ee3d0809011ee4047b8f73043d0809011ee4047b8f73044047b8f73043dcc11824b0)),
  (312952758,.cut (fun u => fastBit 63 u) (fastBit 0x100010117)),
  (470566,.cut (fun u => fastBit 63 u) (fastBit 0x50005005f))])]
def value0 : ℤ × ℕ := (-0xc42ff8793fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd81c8842ce3fffe57edd8b12bfff60a5b1d7ec3fff8867bd0e4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fb3c450c00001c0c4884aa00000fa734d2f600006262a976a80000cab104f232000036bc595684000087836c38440001a08846f0380001ba672e759c00004982a4959c0000631d81f74c000000000000000001989d4969ec000293c6c335b00001bb12bb2d340000370bc40690000048174e5716000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b8a300e9600000000000000000267302510dc00026532b6edebfffdc385544114000000000000000000000000000000000000000000000050242609660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ee3ea97ba0001971505e5040001b70ab3a4f00001a16476ce68000530fd0cff2400029e10dd3be40000cca7b1f6a2000370a921a800000532a89b3c540001b8bebdbed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023648e83fc0000000000000000014a25f56d800001bb96da347c00029b33cfc044000000000000000000000000000000006e33d28bf400004b1335bf4c000000000000000001bc0856fb0400014ad7845ef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b9bb8021a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001319e2beea80001357747c4a400001558e9038a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6b8942aee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b19c550d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129b55c1433ffff69d2a83247fffff64cc249b2000000011f0fb0,94263080453260)

def group1 : List Bundle := [
  (⟨1, by decide +kernel⟩, [
  (14170,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c25836e708e127d3849f53eb7a3849f53eb7a4fade9bd48e36e708e127d3849f53eb7a3849f53eb7a4fade9bd48e0fc420841b92106e4dc9d32106e4dc9d337274ce9800)),
  (1394986,.cut (fun u => fastBit 47 u) (fastBit 0xffff0000177f0001)),
  (2047065383,.cut (fun u => fastBit 63 u) (fastBit 0xffff000100010117)),
  (1495640,.cut (fun u => fastBit 31 u) (fastBit 0xffff177f00000003)),
  (693869790,.cut (fun u => fastBit 43 u) (fastBit 0xffff001071f71071))])]
def value1 : ℤ × ℕ := (0x7a4f145d153ffffffffffffffffffa23cb8ea67fffffffffffffffffe827f03d8a7fffe3514389a6400000000000000000000000000000000000000000000000000000000000de50649fa1400000000000000000000000000000000000000000000032dbaaf03e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001133598ae7fffffffffffffffffef2d730f72fffff80968dfddbfffefb1ece47e8000151dc3cf57bffffaade6483e3ffffffffffffffffffd528ac8047ffff46a4504d87fffb0cdbeefcfffffeb5630014a400152f6d5aee3800092756a4cb2ffffe9b384af107fffdd3ecf0e897fffb0cdbeefcfffffad58c00529000078a9d895de7fffd9866ef5893fffeb5630014a4000691f7f479a8001755f0a4a9bffff93cbce47defffffffffffffffffffffffffffffffffffffffffffffff8f36929d73fffffffffffffffffd06ed93e36bfffc10e0c44c43ffffd8969b41fbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff84807fdecbfffe468af7fe0ffffe540c64b71c00089a1e80741fffffd528ac8047ffff46a4504d87fffb0cdbeefcfffffeb5630014a3fffa8217696a07fffad1a3dabbd7ffff40b2dbfdcffffffffffffffffffffffffffffffffe9b384af107fffdd3ecf0e897fffb0cdbeefcfffffad58c00528ffffd9866ef5893fffeb5630014a3fffe34b380374fffffe95025f65fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff734d2653e3fffffffffffffffffffffffffffffffe083171a367fffd85306859b7ffffffffffffffffffb16f637ebbfffbf667b9a197fff4772819e41ffff7ce286a5feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea166af5747fffde1d6bfb817fffdb399a4e467ffff18cb20f4dffffa0c0fd666800001f6c732f847ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5f9d328a4bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ca329d27400027d960a8a4000004201b4002bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe9185578bcffffb3d1c0c6fa7fffd4ea8fae81bfffdd696b81d1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeb46af78df7fffbb49006a36ffffab66c8566bffffb3d1c0c6fa7fff53aa3eba06ffffd6ac6f5a05bfffab66c8566bffffd4ea8fae81bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3f4c1b54dffffada8553e63fffda74be1dfb3ffff5a532a593bffff1aff97857bfff9bf9b698813ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff78f546305bffff08f8ffbb2bfffda74be1dfb3fffd694ca964efffff6fb23b434bfffeeeb4bdebd7ffff5a532a593bfffe17a6969fdfffff637b95132800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bda3f9147ffff56f9bd956bfffff64cc02a6200000000000000,443788217954388)

def group2 : List Bundle := [
  (⟨2, by decide +kernel⟩, [
  (1251195,.cut (fun u => fastBit 31 u) (fastBit 0xffffff7f00000101)),
  (270998288,.cut (fun u => fastBit 55 u) (fastBit 0xffffff0001007f17)),
  (2326074109,.cut (fun u => fastBit 63 u) (fastBit 0xffffff0100010117)),
  (1585346784,.cut (fun u => fastBit 39 u) (fastBit 0xffffff007f171701)),
  (480428788,.cut (fun u => fastBit 63 u) (fastBit 0xffffff000001017f)),
  (1112931609,.cut (fun u => fastBit 47 u) (fastBit 0xffffff0001ff0017)),
  (19053085,.cut (fun u => fastBit 55 u) (fastBit 0xffffff000100ff7f))]),
  (⟨3, by decide +kernel⟩, [
  (186092,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c25832079cf3b3b0004a0940d1146688d1217146688d12172fa9b1362ef146688d12172fa9b1362ef2fa9b1362ef3d6d25a4c40)),
  (62878,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2585d89392747e300fbdf7a7133ca654c9cc33ca654c9cc3528d91b2e633ca654c9cc3528d91b2e63528d91b2e61880000018a)),
  (78,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b1200182584b10b8412584b0fb8612584b0fb8612584b10584d2584b0fb8612584b10584d2584b10584d2584b12c000258)),
  (62,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0781682584b12c0002584b09512e2584b09512e2584b0531b22584b09512e2584b0531b22584b0531b22584b0d38b1258)),
  (5231621,.cut (fun u => fastBit 31 u) (fastBit 0xfffffff700010111)),
  (2214817,.cut (fun u => fastBit 31 u) (fastBit 0xfffffff100010117)),
  (3637978,.cut (fun u => fastBit 33 u) (fastBit 0xfffffff4fdd5d554))])]
def value2 : ℤ × ℕ := (0x42bbafa51bfffffffffffffffffe0c3b0efc33ffffffffffffffffff66d3b3f8b5fffef3dfaf6b2ffffb69509aaa03fffd26be52ac8dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffebe5e1d73a7fffffffffffffffffffffffffffffffffffffffffffffede5aa6c9f9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff03a60b2e6000002e5f1082afffff89d441834e0000496091838dffff0e54452ed9fffe3f1e86c7e5fffe962990cb0fffffa2a6c41634000000000000000001953a3b0b4c00005f0824c5a20001c8be3aa0c9ffff86993833b4000000000000000000000000000000000000000000000098de936dd0000cba9538b0c00001d6aa6a7bcffffac04bcf99effffd9071e897140000758d6b2a640000cb17702878000dec852e7cb40013348561f127fffd696004d8c000051ee0beb9aa0007b4095e390fffffc6ab40a1fffffcfb0c615043fffbef975863ac00052e7271c922000215422fafb80008dd59f9114bffffb84081a793ffffffffffffffffffd06177e66bffffb9af42017bffff260b26fa6e000000000000000000000000000000000000000000000000000000000000000000000000005f300175320000758865e7a200003ebb392c5800004648080065fffee8054d2c27ffffe49f3657f9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcbf532aad7bffff4e0efad3dbffff3ef26583ba000019674bed8dfffdd13b1ca5a5ffffe524a2fbd3fffe8fa01abdd40008788b666eb800027ee755ee9c00000000000000000074cbe16193fffdc81d4f4377fffe76efe45815fffe00edf54c860001c4b8ef35da00026749829389fffee8054d2c2800001d5d63db760000f7293765a400020b26f14363fffd238dfe4a3bfffb22ba929c1ffffda8dd896b71fffdd2eaccbbb5ffff8de5c182bdfffffffffffffffffffffffffffffffc578e2b6ad5fffd87fc95dcca000168f0e14b77fffffffffffffffffffffffffffffffee7d0163b4bffff75d8773916000000000000000000de974c261e0004e9874df8d3ffffffffffffffffffffffffffffffff99852d6fcffffe508c4c0f7800078bb5dd744ffffb62c6e8920bfffb050b49d4f3fffee8a7024c1ffffb0453376fb80008e2f75e92e000059cebb59b8ffffffffffffffffffffffffffffffffd2cfe5c47d80001112c4dc49dfffeaff7f28c20000014c795d6fc0005b7f8c677e9fffe5197c6c045fffdb41e1351c7fffdf64a6ac2a0000471bf7cc7620003429b97e48fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6b3bbcf83c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202c5c75684000068e956f222000000000000000000000000000000000000000000000000000000000001353d1d2ddc000209599b21800000f46d2a35e0000181c3279b060000f3c36f10200001972c5a92ac00007de55cce5dffffe58f04978bffffb0ad0dc6a3ffff615a1b8d47ffff615a1b8d4800004f2094e6000000006840c8dc00011bcfdf91bdffff6988f2049c0001f432af45b80000a9bef92cd40002da8c5418b9ffffb6ae9a7a3c000423dae99277fffdf7dea580d7fffdcfe8988537fffef5ed089963fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6f98890d3fffd5a02a247ebfffba41818f665fffdd4c7f90d50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007444816793fffcd7134b277bfffb76ed5e111c000545103829bbfff9362358dd4ffffda720949009fffc480de762ffffffa92fa6d88a0000000000000000007e6dd3c3cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055509fa19f4000445e8fe13b80002888377085400000000000000000345bd19303e00043b0ca0aab40005859b29c13ffffe9b3ab3f570000378e8050bac00000c7e8ed615ffff81cca3a953fffe8565eafbfbffffc382357323fffcac99a96007fffe29ec33613c0003e8655e8b70000154c908fe280005fd263bced7fffe760fd68e2bfffcc8b0447d07fffc929ccf9fc7fffe494e67cfe3fffc554e838133fff7dd70d11707fffdd6acfcf9cfffffb6ae9a7a3bfffe0c001bb14ffffbf1bf778a2ffffee7f44c429c000214b48cbca5fffe2709d61ff000000000000000000000000000000000000000000000000000000000000000000000000005ebea98cb1ffffe2fa71409bc0002347028311dfffdf1b47b3ea7fffee7d67dbf18000049a2a856980000601a5a0ae3ffff02782fa5bffffb65fc5782bbfffeecc3e2ab67ffffbdad5f11d3fffefd2a32bda40000038c585b49ffff02782fa5bffffbcc9272786bfffde57514965ffffe001aaddd5bfffb7307d8ee13fff8e6fdb886e0000287c5a17febfffe0a8fdee2cffffb670139f8e7fffc2f20d3bf0c00001edd366cc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffee6950d2fc7ffff0253674597ffff0386d18399ffffc157731c9ffffe392a226633fffdd9b76e2393fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe35849470dbfffe1fb0ad0887fffef596fe73e3fffc6bf23617100001276bcb9c63ffff57af752b19fffef8cd894391ffff4e04cec8ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005414b398d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e7b960e45ffffbd17bf7ea80000000000000000000000000000,842095664845442)

def group3 : List Bundle := [
  (⟨4, by decide +kernel⟩, [
  (582898791,.density),
  (59512,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09613f20f5726850b96042e5811f9df42e5811f9df47e77d7a29042e5811f9df47e77d7a29047e77d7a2905e8a42582c7)),
  (1632779,.cut (fun u => fastBit 31 u) (fastBit 0xffffffff00010111)),
  (826362598,.cut (fun u => fastBit 33 u) (fastBit 0xfffffffcfdd5d555)),
  (2669840,.cut (fun u => fastBit 31 u) (fastBit 0xffffffff00000055)),
  (139310549,.cut (fun u => fastBit 33 u) (fastBit 0xfffffffcfdd5d554))]),
  (⟨5, by decide +kernel⟩, [
  (1056,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b122dee3bf440c5d6aaf0262af53dac83a69f12f364000929042942c0921152db20c87d0127136c6acaea58)),
  (7634,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c00072cd85b0b476c2d1da3b1c6c2d1da3b1c68ec718e20b6c2d1da3b1c68ec718e20b68ec718e20b63882d05960)),
  (901885,.cut (fun u => fastBit 31 u) (fastBit 0xffffffff00010115))]),
  (⟨6, by decide +kernel⟩, [
  (126740,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09616faec4b09612c2584b09616faec4b09612c2584b0962583f84b09612c2584b09612c25841c559331b84cc6e1ceb6041c559331b84cc6e1ceb6024a50d27a0449e810fc928)),
  (73338,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b096149a9e4b09612c2584b096149a9e4b09612c2584b0961c41844b09612c2584b09612c25855c75d12a1644a858e61f855c75d12a1644a858e61f8464ae89fae627eb9a58238)),
  (58,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0961b494d4b09612c2584b0961b494d4b09612c2584b09610d1334b09612c2584b09612c25863a68dc31cb70c72da794e63a68dc31cb70c72da794e810001dc18077060208af7)),
  (1026,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0960888a773f0252c2584b0960888a773f0252c2584b0960000dc960f512c258)),
  (44950,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b096044a0f4b09612c2584b096213aa14b09612c2584b09612c2584b09612c2584b09612c258508078f11253c4494448004592496738b59ce2e13cb04b09612c2584b09612c258)),
  (592,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09616d0394b09612c2584b0960eb4774b09612c2584b09612c2584b09612c2584b09612c258000b0c45a581169609c3389607b612a5884a961bc1784b09612c2584b09612c258)),
  (8648788,.cut (fun u => fastBit 23 u) (fastBit 0xfffdfffdff005711)),
  (4605700017,.cut (fun u => fastBit 23 u) (fastBit 0xfffdffffff001701)),
  (6106364465,.cut (fun u => fastBit 63 u) (fastBit 0xfffcfcfdff010117)),
  (497481261,.cut (fun u => fastBit 31 u) (fastBit 0xfffdfdffff000017)),
  (1026996982,.cut (fun u => fastBit 61 u) (fastBit 0xfffcfcfcff0d0d4f))])]
def value3 : ℤ × ℕ := (0xc258dde1c000000000000000005f76ea508e5ffffffffffffffffffffffffffffffffca8c0460500000000000000000001c13a2783600000000000000000e324fdeb77c0001b9c49531affffe6006ec88d8000000000000000000c0e062ee03fffe52a720fbfe0003352bf93f400000000000000000018c0fc8046e0000000000000000066ce561b2abfffff496c6d47fffff60fa74f58fffffa2766581c5ffffae768aa405fffed7563a527ffffff8878e6043ffff672aee5fb3fffe26b12db8efffffe9e75749d7ffffffffffffffffffcfa409b5b5fffffffffffffffffee1ce52b5a600002424410a500000000000000000000000000000000022536c7005ffffffffffffffffff91055f2377ffffe1273d332dffffd03759556200000000000000000030fa1ccdf9fffffffffffffffffe6aa3542b1e00002caccaeca1ffff8f677558ffffffffffffffffffff679fa7c5f9fffdb7b16adf83ffffd682dd31c7fffe9fd0472d2a0001ea6f590b16000000000000000000000000000000001d41a4014c00000000000000000006dd3a02300000000000000000005358a9b5cdfffffffffffffffffffffffffffffffeeff8735c59fffd34f0cb9923fffd480bcc7a74000011d29383440000000000000000001f708ce11bfffe34d26a7e13fffe5ca3bf2e70000000000000000000281983afabfffffffffffffffffd61f6eed019fffc92a540dda3fffd15fdc7800dfffe95859d65e400029a039db64c0000a1cd51e440000178cb4cf3600000d39ba2952600000000000000000081348b539a000059c71956fbfffdac3db60f3dfffffffffffffffffff3fd42bdda0000e504e8811a00030ef7caae66000000000000000000f8abed927000000000000000000000000000000000d5c3afa04800003fdb94a2700000e7a0ecdda9fffc874432196dfffc9f3e0efe2dfffc2f6943712000003592c8c3540000000000000000003bd769ffcffffffdb1822659fffffffffffffffffee28a31825bffff5d8c62fda7fffefdf65eb71dfffffffffffffffffe1c3469686a0000562ed85495fffffffffffffffffdf316eb5c840000270dbcf4bffffdbec50e3587ffffffffffffffffff7d4c7659920000256432d1da0002bbdedbeb05fffcf5cb2f9793fffbc1d99e9c67fffe121c58f97ffffe35bf5617f3fffc9b1a1b242ffffffffffffffffffe7ff855492dffffffffffffffffffffffffffffffff4393b00759ffffc591d85c85fffe26ed0a188e000024c442e5ae00032a984a1ab9fffe82166382f4000000000000000000c42bd41b83fffd249054ef5dfffecd17fe27a3fffffffffffffffffffffffffffffffffffffffffffffd05f6f79aabfff816c9637584000080650149b1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe6574f1703c0001c0fcef1cdffffcb5253a0aa7fffea760493f19ffffa99e081612000000000000000000036776b0f3fffff89d74be6dffffff840ba52e0000335291da1400000b23b90aa800002a0ac8b73800001503b932b4000010348cb84000003031a864400000000000000000002a29df79e0000014994a35e000002febd403fc000035643997d8000061d80abbcc00000f9338882800000d3cc0763800000000000000000026639df27c000000000000000000365c08d31bffffcb45313f67fffffffffffffffffe2b59bd6a2e00000000000000000999e5e3e8ce00000000000000000000000000000000000000000000000000000000000000000000000009bdf7d565e5fffffffffffffffffffffffffffffffe5f4cf7c89ffffc88bd4dbbeffffd149382b767fffe5b5332290bfff859ff83f1dc00011a5e0ac67e0006bb644e147bffff0a3c4ac62bfffd43440d03b1fffecd6892a38a0000543ae768a1ffffffffffffffffffffffffffffffffffffffffffffff0fc18dfac3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd70e8d92555fffd9bfd3cb847ffffabe29b4435fffdaf8b078aa7fffa278bb4445ffffdab7f132483ffffe3826f5d2e00004d6c1eac2c0000000000000000000fc48f2bfe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000001929cc82500000058b9d873ffffff303d7293800009be9f654a40000cd6567d9d000009094f92cc000000443b9e54000004ea6f84de800007567346b380000990ce1d35000009ad2524a17fffffcbae304ee0000000000000000007152f6cbd00000670d0aa5280000fad36b87e000109273ee38700000000000000000009cc7c1b1100000000000000000013a9be137a00007d009f95474000e68af8904c00000750690053000004da8396fcfffff7f6d07c273fffcbccbb04da0000c6d02b1d7f40000108d9b04700000bf92bde74ffffaac8bd8018c0000000000000000004ea6f84de7ffff2ef286fc5400000000000000000000000000000000000000000000000000000000000000000000000000990ce1d350000750d13ee1b000000000000000000604bb9122d20004264a6f881800001e00db094400005e1dfdcf340000bc3ea574b9fff87112a3ef9bfffdd48e0f0ebfffffffffffffffffffcd383b4ab0000000000000000002208e71b1da00050ae232a2a9fffce57939a3640001cc8fc9522ffffe635c305f9e000bf50c1ab1bffffffffffffffffffc773384c9affffe2fe64187b80003c648ea73d8000000000000000000000000000000000000000000000000000000000009efe41a7c63ffff338a799d9a0007403f17bb98000000000000000001890fa17383ffff07cb22f3adfffe45ccfa05ac000b373f4875740001167b45b58ffffffffffffffffffc4bcdc510680002ca750727b3fffe421f55de8bfffc5131a01ba7fffe32a5339d4bfffffffffffffffffa4276c49571fffc5b424a91e7ffff4a46693a2dfffffffffffffffffd41426dc411fffc450cac5c1bfffa38c86ccf23fff9178fe4fee7fffc56cd0debfbfffc71ecd4eccdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe72e729137dffffffffffffffffffcb8d326261fffe5806fe4c940003d38e5fe6ebffff50ac7ade620000ca6e9157220001cc0e1f509bfffdbd029d3a59fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe865f448da000000000000000000f44cd1dae7fffffffffffffffffff2e82667299fffc8d68a301effffffffffffffffffe1198084c0ffffffffffffffffffe46391c3ba200086c6c899d8bfffe4a11f6facffffdee4df9874ffffe9f4f3b05e20004ca5d1bf7f7fffef885bef735ffff5905ac7a0e0002b45ca75db60002c331538577fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe55b138521a0007793600a589fffc029c51ac33fffd50d9ede975fff3bd1d08368ffffc5b6a2e098bfffd87e817918c00000e9266d2d5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb3e8bac29bfffe0cc0eab56fffff247aaa62dfffff8059496dbe0006db6351994bffff596eb30b4c0000000000000000000000000000000000000000000000000000000000000000000000,984933802703268)

def group4 : List Bundle := [
  (⟨7, by decide +kernel⟩, [
  (22618,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c1f34b09612c2584b09612c3bf4b09612c2584b09612c2580c04b89705825c1602c00027e9b9371ff4dc7fcffa1d772f81f038f7c0e3dc7c6a)),
  (918558503,.cut (fun u => fastBit 23 u) (fastBit 0xffffffffff007f01)),
  (299991407,.cut (fun u => fastBit 23 u) (fastBit 0xffffffffff007f00)),
  (3727071,.cut (fun u => fastBit 19 u) (fastBit 0xffffffffff70f0f0)),
  (1417709,.cut (fun u => fastBit 31 u) (fastBit 0xfffffeffff00007f))]),
  (⟨8, by decide +kernel⟩, [
  (701716757,.density),
  (5400,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b025e19a7247c20a0a2584b025e19a7247c20a0a2584b00865827446e16a1da58)),
  (80198,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c1a54b09612c2584b09612c1a54b09612c2584b09612c1274b09612c2584b09612c258960b99732655cc9953295e960b99732655cc9953295e3f6d29a52ea694ba9750c8)),
  (24748,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c36f4b09612c2584b09612c36f4b09612c2584b09612c4b04b09612c2584b09612c2587043c8791f81e47e0fc0817043c8791f81e47e0fc08143e36c6dba01b6e81d010f)),
  (30928,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c0314b09612c2584b09612c47f4b09612c2584b09612c2584b09612c2584b09612c25896097d2f9724be5c8b92ef00094528b3e4a2cf99f1c14b09612c2584b09612c258)),
  (24,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c0004b09612c2584b09612c4b04b09612c2584b09612c2584b09612c2584b09612c25831cbc9793585e4d61ac16f6446f8df15837c560ac3414b09612c2584b09612c258)),
  (2653465753,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffff7f0000)),
  (9118053,.cut (fun u => fastBit 21 u) (fastBit 0xffffffffff4ccd4c)),
  (1198398196,.cut (fun u => fastBit 57 u) (fastBit 0xfffefefeff5555d5))]),
  (⟨9, by decide +kernel⟩, [
  (90838678,.cut (fun u => fastBit 23 u) (fastBit 0xfffffff7ff001701)),
  (2494294,.cut (fun u => fastBit 15 u) (fastBit 0xfffff1f7ff170001)),
  (1284092387,.cut (fun u => fastBit 51 u) (fastBit 0xfffff1f0ff10f771)),
  (7483009,.cut (fun u => fastBit 51 u) (fastBit 0xfffff0f0ff00fff7)),
  (12815764,.cut (fun u => fastBit 31 u) (fastBit 0xfffff1ffff000017)),
  (1275948668,.cut (fun u => fastBit 51 u) (fastBit 0xfffff0f0ff00ffff))]),
  (⟨10, by decide +kernel⟩, [
  (14842532,.cut (fun u => fastBit 23 u) (fastBit 0xffffffffff001701)),
  (2107830,.cut (fun u => fastBit 15 u) (fastBit 0xfffffcffff3f0001)),
  (1238590764,.cut (fun u => fastBit 31 u) (fastBit 0xfffffcffff00007f)),
  (781312559,.cut (fun u => fastBit 45 u) (fastBit 0xfffffcfcff0f0f0f)),
  (393551050,.cut (fun u => fastBit 49 u) (fastBit 0xfffffcfcff40fffd)),
  (4721763,.cut (fun u => fastBit 41 u) (fastBit 0xfffffcfcffd554d5)),
  (20028380,.cut (fun u => fastBit 15 u) (fastBit 0xfffffdffff170001)),
  (1013164370,.cut (fun u => fastBit 45 u) (fastBit 0xfffffcfcff4f0d0f))])]
def value4 : ℤ × ℕ := (0x1ef846337a0002c720893af5ffffd2967a2dee0002538566872bffffbc1cc3df5a000015351b292fffff304e09d8bdffff70e48d6dcbfffd12dc9ceea5ffff650e170679fffe435af8e69dffffa8caca9005fffeb8cb69e90800019a8e6be461ffffd0e6a31b85ffffbb75c7a0b3ffffc7b6d1c9a3ffff8320789407ffff9bdf74c7e3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff23859565bffffe6402bf901ffffef4119b427ffffffffffffffffffdc3ea47599ffffffffffffffffff97a2d09b83ffff6ec88dc023ffffb0eb1c6c4ffffffffffffffffffffe1514b67dffffffffffffffffffc21ef74173fffff8b517ac62000605aec8b61e0001143297df43fffbc7d5bc1a6e0001403a3952c6000046bf45deee0000dc72d89f96000217425766740003e24339e3abfffe2a567bd30800013d27cbae080000650d7e93f7fffedbc64dd789fffd416bb697d5fffd95066ea4e00000ae8ab5b9bc00008eade39857fffe456ba53fe1ffffe037c3ee83ffffffffffffffffff7e2f8acbb3ffff5af14acb21ffffe0d5015c13ffffaa3d43a97200004dfcd5e0ddffff004741986bfffffffffffffffffef8536810200000c4ddf143e7ffffb8cdfa5db7ffff481a9c18a1fffed2a88b894a00007144f58b97fffff151653cbc000028aaa7c533fffed838354a6dffffa14267055c00000000000000000000000000000000000000000000003993521b43ffffcdbde408f9ffffb108237048000026ef050e85ffff9c46655fedffff0453139b31ffff83710c7447ffffdbc8c02f480000aff10d80a9ffff16aa4e42cbfffee8e22012140001b6396e6e59ffff353c89630dffffc277c2126c0000558ff4a21c0000b0e7b306800002f4ff9acbc00002120b86a71c00038ed8b61f0fffff29d026eb4c0001ab7ec07a13ffffb9910836a4000199dda0a38e0000305b632e37ffffffffffffffffffffffffffffffff97eea73ac3ffffe77db80ff7ffffffffffffffffff765daefd77ffffb314fd3ccc0000484292f68400010a15cca46c0000948f2dc194000000000000000001a2de9e3443ffffc81ce800b80000f8b65e3bb8000569b1e1a36a0001eaa4d6b7c80000bff398464e0000fe69a83a40000129293d83b9ffffee8528de81fffdb88d14c63000003ca3b3490e000095c83a140bfffd39bc6d7b0e0000e122f64b160003baa71a3d6fffff2a548e89f200003fda4d75900000e7fad46a6000004fff389bb00000b95ed0685e000177299fecdffffec3549582c9fffef1a5866432000000000000000000000000000000000000000000000624ff7c3942000137c73f1b960000069344899c00000000000000000000000000000000000000000000000000000000000000000000000002da812ff5a40003ac31ba4ba1fffeba3f64a978000032c3a53b67fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff214e53c99ffffffffffffffffffedafdc856e00011a599b4f080001c2b4155ce60002ca2fb06a5800012b8114aec400022f191b95bffffff00ce057540002403c179f1ffffffffffffffffffffffffffffffffffffffffffffffec7fa946d41ffffffffffffffffff53bc6bae51fffecdf38b7ecc000155f710f49a00000aa2ceda49ffffdf0000566e00055c4c7c8fc0000000c23673c1ffffb0610543b80000a29a628b9e000150b442cde80000624786f7cffffef602fd7017fffec0b2df31bdffff99e33c0875ffffc88778c65600023d302f6dd9ffff88aeca034ffffde3b1f253ce000038b35adda4000090a1dee8d5ffff0d93ebe749fffebcb5b1390bffffd0e8a4d27bffff9ece95bc65ffff7bfb54b361fffee18a744a3bffff4b8ab490bbffffee82e9939fffff309d08834ffffcabbfda92b4000361302f36840005ea61fababfffff13e051241fffff6e2217935c00015e264052fa0001cd69ad72d600088e8cedd3ebffff327582355e000525e55f9da0000000000000000000000000000000000000000000000000000000000000585edff739ffffd82201662ffffec4a66d1ad00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053e0145bf17ffffef7d5f55a20001888ba96c70000073f431b7c2000565b12c11dc0001be3c26bfc2000471f0a5a4f000013d5e084857fffffffffffffffffffffffffffffffffffffffffffffffd5ed5aa240002d72f2a1d15fffed83b60eff3fffedf46d4c015fffccc75fbef15fffbfb7503611bffffa5863f2ffffffffeca8a5e05ffff5201861bac000667f7275ab800015b11997467ffffffffffffffffff38f49582b000000dca9960e1ffffc168f5729dffff90bf73fd2bfffff4591c1b33ffff0929fab4280000000000000000025c7cd449a3fffffffffffffffffdef75e3c627ffffd6fb176599ffff5b5049744dfffeaec51a7721ffffe3a8a61209ffff83027b85000000271996f6d000008b8421611800007ccbd070f9ffffe17a9be897ffff935f075e8ffffd4f113f7c95ffff0ac19f130c0000000000000000050ef3e5374e00017d4c91488000000000000000000164a7f65f89ffffc0f819d635ffffb099060de800001f81ac2302000124e6fcf91000002d205040ddfffedebd08566bfffc3e7223c71fffff3d6fadefb5fffeff2feb24dbffffa50fdfe6b2000051f77c50fbffff79642f054bffffc150b9ec49fffe66d5d81e85ffff2a437ef04a00007d9a0856abffff9963476c4dfffec14e8990cdffffc8477e7841fffed6450f8951ffffdfcd0af9d7ffffa226a20b09ffff274aad9541ffff90f688601bffffd90bbedf3c000000000000000000a03d48d49a0000f8945e1c36000091223d5f21ffffeccd9de855fffff1fca9b645ffff4bc3b08599ffffea041e4d2dfffff1c2f96927ffff86b2b1681dfffc590905fe55ffffd5e6f7692c000026d162b7c7ffffe37b7dbe6bffff7182c841cbfffee3067e2fb7ffff6e5c485e49fffff50b8093a1fffeb100698a77ffffffffffffffffff6f0b4c04cbfffec23d4f7d7e0002d06f37159800000000000000000000000000000000830d65020000008c423f6f97ffffd7fc20357e00002f8fffc82bfffed49be9f6e5ffffffffffffffffff8cd4a499bdffffa723f5ef3200010e2e9145c3ffffbcdc6cb21200021e48c19b040002d8f7a7d7c200024f469128e000005d010d259c000386142e179c0003d6e3684961ffff34c1fa2ea800012e54996ca5fffd4a889d65f3ffffffffffffffffffffffffffffffffffffffffffffff78d84c059dfffef1756f82cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd68acf101000013a8bc50c29ffff9e605f7fac000003a7a0c1affffff768fe28e3ffff9d3e0e9740000149d26560affffefbfc37b08200000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0fb045c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062e493e951ffffffffffffffffff2f6e765503ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe9a1bccc05ffff54812786660000436a375bcfffffffffffffffffffffffffffffffff9100f1b03fffffd899f35b340000000000000000000000000000000000000000000000000000000000000000000000,677508309117754)

def group5 : List Bundle := [
  (⟨11, by decide +kernel⟩, [
  (30684,.square (sqDigit 0x4b09612c2584b09612c2584b09612c25879eac1580914b09612c25879eac1580914b09612c2589608b5168df4b09612c2584b09612c25879eac1580919608b5168df79eac1580919608b5168df9608b5168df5d6748e93e6)),
  (6834,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2585187b8f71fc4b09612c2585187b8f71fc4b09612c258520c618c2624b09612c2584b09612c2585187b8f71fc520c618c2625187b8f71fc520c618c262520c618c26286d2c25810a)),
  (90,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0be4dba584b09612c2584b0be4dba584b09612c2584b079565a584b09612c2584b09612c2584b0be4dba584b079565a584b0be4dba584b079565a584b079565a584b12c000258)),
  (3007298225,.cut (fun u => fastBit 15 u) (fastBit 0xfffff1f7ff170001)),
  (86070713,.cut (fun u => fastBit 63 u) (fastBit 0xfff0f0f7ff000077)),
  (2893060956,.cut (fun u => fastBit 63 u) (fastBit 0xfff0f0f1ff010117)),
  (13339459,.cut (fun u => fastBit 63 u) (fastBit 0xfff0f0f7ff00007f))]),
  (⟨12, by decide +kernel⟩, [
  (572786835,.density),
  (9408,.square (sqDigit 0x4b09612c2584b09612c2584b09612c258960c25849ab4b09612c2584b09612c2584b09612c25846ac318643b4b09612c2584b09612c2584b09612c25846ac318643b00069cd3b054f6690d20754f6690d20754b09612c258)),
  (17898,.square (sqDigit 0x4b09612c2584b09612c2584b09612c25820a7c8f93c54b09612c2584b09612c2584b09612c2580009b93732d4b09612c2584b09612c2584b09612c2580009b93732d20a7c8f93c50009b93732d0009b93732d0e8d19a325d)),
  (270,.square (sqDigit 0x4b09612c2584b09612c2584b09612c25866ecd19a3084b09612c2584b09612c2584b09612c2583c4931262564b09612c2584b09612c2584b09612c2583c49312625666ecd19a3083c4931262563c493126256960d7daf885)),
  (452,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2588412c2584684b09612c2584b09612c2584b09612c258120000000484b09612c258320544a8970640d7dafb404b09612c258)),
  (25014,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b01de1ca584b09612c2584b09612c2584b09612c2584b0361ec2584b09612c2584b09612c2584b09612c2584b0361ec2584b01de1ca584b0361ec2584b0361ec2584b000258258)),
  (5505408,.cut (fun u => fastBit 15 u) (fastBit 0xfffffff7fff70001)),
  (285464,.cut (fun u => fastBit 51 u) (fastBit 0xfff0fff0fff17711)),
  (6807857,.cut (fun u => fastBit 13 u) (fastBit 0xfffdfffdfffd0445)),
  (2436439,.cut (fun u => fastBit 27 u) (fastBit 0xfff1fff7fff01071)),
  (15791155,.cut (fun u => fastBit 59 u) (fastBit 0xfff0fff0fff110f7))]),
  (⟨13, by decide +kernel⟩, [
  (1677343290,.density),
  (35072,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09617fb134b09612c2584b09612c2584b0960753604b096149b674b09612c2584b09612c2584b09612c2581d4d8149b671a00005027a1409e910aa71ee27052aab14aaad0cb4f)),
  (2091153214,.cut (fun u => fastBit 27 u) (fastBit 0xfffdfffffff01071)),
  (4030630663,.cut (fun u => fastBit 27 u) (fastBit 0xfffcfffffff000ff)),
  (16511071,.cut (fun u => fastBit 55 u) (fastBit 0xfffcffcffff00f0f))]),
  (⟨14, by decide +kernel⟩, [
  (2519540417,.density),
  (193334,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0961a61cb4b09612c2584b09612c2584b09612c2584b09623b22c4b09612c2584b09612c2584b09612c25872e430c9149454c4a1c9d074cca5cf8eb74cca5cf8eb9607fd851bc)),
  (10992,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0960e7bb24b09612c2584b09612c2584b09612c2584b096195c724b09612c2584b09612c2584b09612c25825e5c8001fb0fcae94522936ac34fd23c36ac34fd23c4409e851aba)),
  (178,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b096104a3e4b09612c2584b09612c2584b09612c2584b0960831ce4b09612c2584b09612c2584b09612c25866cf2ca8a18778f0104328638d24f4233638d24f42335bcac000151)),
  (2800069,.cut (fun u => fastBit 51 u) (fastBit 0xfffcfffdfff07551)),
  (37029,.cut (fun u => fastBit 49 u) (fastBit 0xfffcfffcfff4fdd4)),
  (26403057,.cut (fun u => fastBit 37 u) (fastBit 0xfffcfffcffff4f0d)),
  (1913561946,.cut (fun u => fastBit 51 u) (fastBit 0xfffcfffcfff17333)),
  (188383783,.cut (fun u => fastBit 27 u) (fastBit 0xfffdfffffff01071)),
  (14737295,.cut (fun u => fastBit 45 u) (fastBit 0xfffcfffcffff0ccf)),
  (1669363,.cut (fun u => fastBit 49 u) (fastBit 0xfffcfffcfff4d555)),
  (651044421,.cut (fun u => fastBit 49 u) (fastBit 0xfffcfffcfff5d555))])]
def value5 : ℤ × ℕ := (-0x147eb8e1e40001d7830b37f00000000000000000018f4af6a0ca000000000000000000000000000000000000000000000000000000000003918c8bf66e00007bb53b4045fffdcd416edfac000000000000000003caf4322db00001bf566a87a00001f7d70686300000604de1a0e800026bacdb4913ffffe342a5d7ae0001b265696ab7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd1f3a3e1f1ffffcfcbafa271ffffffffffffffffffa007679247fffeee06da290fffffb960d84ec5ffffffffffffffffffcb391beb79ffffc4bef74989ffff050f866637ffff06ec05a331ffffe96c13f0cdffffffffffffffffff5b8ddd0b13ffffffffffffffffffa212d5a473fffd8af5b98299fffeae33c6a9dffffdd8230ee813fffdfd8676e51c000020085fc35dffffff1d317f3c0000023a96a161ffffbbcabff95dffffffffffffffffffe82cf6a7aa0000000000000000000000000000000695127cc286000072353914f40001036d2b99fa0000709d65bb4c0003348f8011f5ffffffffffffffffff1c42e04c620000000000000000000000000000000000000000000001a9205205e600058948e1c5460003ac53a02068000000000000000004df4ddd5711ffffffffffffffffffe7e0ef28a200003017d1a2a600002af0239054000000000000000002ddd2f60761ffff08ce564f040001170ed1ce11ffffc4d1564819ffffffffffffffffffffffffffffffff4e4451fce5fffffffffffffffffedf4504ba77ffff0ecd8c156800000000000000000010ddc1b6aa0001b694749bfe00029d422a9789ffffffffffffffffff82fe338bf3ffffee430cd7d3ffff84a5ff393c000040bc607ea6000108ab454a6fffffffffffffffffff8bfbe267860000ecffdffa4c000000000000000000000000000000000000000000000198124c13e4000000000000000000000000000000000000000000000000000000000000036ee25ef60000000000000000000000000000000010ddc1b6aa00000400056b7a0000000000000000000000000000000000000000000001ae95049df8000000000000000000c42c32bf600002632ad340ba000000000000000000000000000000001ef7fabde9fff782aac93f3bffffb2dd732b480004349c9ceb7200051bb13ff1060002cddcf1c1c400066140bc97860003a79b2ea56e000176eb058dc000050bc0052d280000387a4beba9ffffffffffffffffff995838131dffff46a1c12f4c0005e1ecf5e26ffffbcbdbc26fb00000ebd2a15e0200013104fb5ace000177c8e471b60003f086786a05ffffe82ce33cb1ffffed8b764197fffeede7da2428000706aaa2b48e000de06ba82e41fffffffffffffffffdb398c60368000116cf8a14cffffd74bc2433bfffff91d1ff886bfffdaad8ef3070000016a5d8081c0003caf8068918000382f6f7861400006216195fb0000258828c76c000002cfaabc8cc0000000000000000000000000000000000000000000000000000000000003276a6e21e00015a5a5a81e60000a7a20a370800014ee868b44000023b593f00d600002f5901acc2000000000000000000c8c7faa6e5fffff9e74b02d20000b9da0d0d96000263a932888600006af49e5a80000081c3c99191fffe55765052dfffffffffffffffffff018956fede00000000000000000000000000000001e673bed74bfffa9ec89a412800034adc850ff20000aad28a755e0000000000000000029388de57680002eefe130ff00000fcc081c30bfffc608d3c2f75ffff9d9607d8f7ffff60d2a1403bfff679cd7f05f40000a6f1c47b4ffff55ef8e415cbffffe480737c47fffc4389b98047fffcccda52735a000327d58bf3b20000d79fb8ac35fffeedfe64ce2dfffe0561ebd5f7fffce324db477a0000d54b58ce8e000000000000000000f01602cd2bfffd8700723563fffffffffffffffffea8d57dde5a000390febcdca00003274850765e000033ee24150bffffb534cdb3e9ffffad4bfc8851fffcba170e68f4000113479e191c0002896e388c61ffffcafc8402a600002c067522340004d759b69228000222f5658fd1ffffffffffffffffffed9beb81a7ffff8516fc4c8ffffed72baa03b60001192ecffffe0004b7da4405880000a965f01e43fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff383ed905ffffd8fab9786760000000000000000018b081098c3ffff2b73b047c5ffffd7fd811ec6000465502e8491fffc70f06b692800004edd253a73ffffffffffffffffffbb3c8b88be00057f04ab4c9a00011f695e2185fffb94bb59f760000000000000000000b2abcf7e90000419c2fe4969fffdbfc705974200009e8686e8a7fff7d92e196a83fffbf88a0f78f7fff4fbbf12925bffe3d5876a67cc000069578f7328000000000000000000b3f6d88837fffe29053dff700000808a0f6ef9fffffffffffffffffecddd3f2fc6000000000000000000570e25e9dc00011bbf9b420bffffffffffffffffffc9bfeb124000006d9044354ffffbe464c1f0100000e0f004380dffff5566c59473fffdd09109d239ffffffffffffffffff859b8599c9ffff1baa7a155dffff4fafe693a5fffdb2f05d33b2000038a622b676000046ea77e85e00000042e3fb81fffeeba3b6436bffffc9563073a1ffff6d310019e5ffffbe43b65d7a00019c6285e95e0005e176fd80ca0001d8660dc01dfffd44cc806ee3fffe76f6f9ab0c0000aec80f1cf60002d882a44fc5fffffffffffffffffff3f5d6a141ffff4cd83b6e1a000697923ecfa9ffff023e463683fffeebd773c6d40000c0ae563a45ffeb417c1a6cdbfffe60cb5b899a0001001270c11e0000add6cca7060007e2de489ffc00005053f47d9200036797e9a12a000198040d03efffffc8b1d0302dfffcd2d87a729dfffe8b14a67fe4000079aed02f9bfffeaa7438c4a800002f2688ae71fffffffffffffffffe46498f19d9ffff187f3032b9fffb2aeeb566fffff470036970960000a842b9d9cdfffd3ba55ebcb40001a1285d8711fffff55ab7370800018fb534404ffffef9ce0da597fffe3ce164a9900000174b157e3a0007e9aa4ed40dffff70a2e01ffffffebfa77c334c00025001260a7fffffffffffffffffff48fab1bb740001fc130bae1dfffc699de0f78a0000f8af993434000050564d4173fffff24ee92e59ffffffffffffffffffffffffffffffffffffffffffffffabb2c4aca3ffff0ee319a897fffee2dcbc475ffffe3e09548305fffffffffffffffffffa5c9c0613fffd5e0dc935380004b1d752dbebfffda26bd133fc00011d4b2e722e000165fb5064240006a0b9b785d5ffffdfae28c9ffffffa63533cbb00000964986c981fff31e377863360000819e064e03fffe45916182980001f785889bc00000585117d30fffff600be5a3a5fffffffffffffffffb1862d82079ffffffffffffffffffe09b604077ffffffffffffffffffffffffffffffffdd646184640000000000000000000000000000000025171be1c1fffd56c2761d540000c51d9c7addfffd2e04893a60000205e3211ed3fffc5d657e5852000052b14da07bfffb1c36cb1830000364f3b003f00003e21fef5c1bffffffffffffffffffffffffffffffffb93ba18729fffffffffffffffffd1caec674c5ffff747b6b38d3fffee00372ca5bfffd6fc2196ec5fffffffffffffffffff39a3e0335fffffffffffffffffffffffffffffffef07f9f44b200000000000000000172975cf837fffd9dbf56b26fffff221634d6cbfffb5df94ba917fffffffffffffffffcda003f6039ffff05118216f9ffff8cfcd18575ffff717ce6d85fffffe0c8455513ffffffffffffffffff7cab13b451fffea434c2f0c7ffffd2ce664efe00005727305d2c0005621513480c00001ac08b469400003c5e8d712800000000000000000000000000000000000000000000000000000000,1298514740800600)

def group6 : List Bundle := [
  (⟨15, by decide +kernel⟩, [
  (791030480,.density),
  (2108,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2df4b09612c2584b09612c2584b09612c2584b08c12c2924b09612c2584b09612c2584b09612c2584b096118292960aad558692887a4f4af32887a4f4af3538bf97f1f1)),
  (15454,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0cc12c2a84b09612c2584b09612c2584b09612c2584b0960c02084b12c0002584b084d4ea584b084d4ea584b0ad8fd258)),
  (356,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c258960dcdb9be40004f49e8cc4b09612c258)),
  (274848763,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0001)),
  (433461645,.cut (fun u => fastBit 17 u) (fastBit 0xfffffffffffcf550))]),
  (⟨16, by decide +kernel⟩, [
  (904953765,.density),
  (424,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09622fc8f0660011c2414ec9e6544060523052c258)),
  (302602,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0960222ac4b09612c2584b09612c2584b09612c2584b09608ba744b09612c2584b09612c2584b09612c2584b09608ba745927b0f02983c0a60a5b6c3c0a60a5b6c296db00034a)),
  (83180,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0961ee2884b09612c2584b09612c2584b09612c2584b0961088004b09612c2584b09612c2584b09612c2584b096108800848b01379834de60dd73cd4de60dd73cd75cf34869d4)),
  (50182,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09606e8004b09612c2584b09612c2584b09612c2584b09616594f4b09612c2584b09612c2584b09612c2584b09616594f3cc46950326540c9977295540c99772955dca559e420)),
  (66,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b0961e42744b09612c2584b09612c2584b09612c2584b0961b89a84b09612c2584b09612c2584b09612c2584b0961b89a826e9f12036c480db0fd1f7480db0fd1f73f47dc00269)),
  (188970,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0960278004b09612c2584b09612c2584b09612c2584b096230cb04b09612c2584b09612c2584b09612c2584b09612c258)),
  (518,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0960004614b09612c2584b09612c2584b09612c2584b09625804f4b09612c2584b09612c2584b09612c2584b09612c258)),
  (743070473,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0001)),
  (9248289,.cut (fun u => fastBit 49 u) (fastBit 0xfffcfffcfffcd555)),
  (881139040,.cut (fun u => fastBit 49 u) (fastBit 0xfffcfffcfffdd555)),
  (140117361,.cut (fun u => fastBit 57 u) (fastBit 0xfffcfffcfffd40fd))]),
  (⟨17, by decide +kernel⟩, [
  (1000199956,.density),
  (25922,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c4294b09612c3354b09612c3354b09612c4224b09612c2584b09612c2584b09612c258852cd59ac22000614c28dc30a790f212b30a790f212b1b84ac958f1)),
  (3531195,.cut (fun u => fastBit 15 u) (fastBit 0xffffeffffff70000)),
  (3046051702,.cut (fun u => fastBit 47 u) (fastBit 0xffffeeeefff71111)),
  (448040173,.cut (fun u => fastBit 15 u) (fastBit 0xffffeffffff70001))]),
  (⟨18, by decide +kernel⟩, [
  (483660617,.density),
  (56652,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c3db4b09612c4414b09612c4414b09612c31d4b09612c2584b09612c2584b09612c2581aa1bc379934b12c25837a0009612c2ef0009612c2ef26c704e0a58)),
  (56414,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2f14b09612c2634b09612c2634b09612c0004b09612c2584b09612c2584b09612c25837e93526cb04b0a0540a9f45e9612c20f45e9612c20f422a8550a58)),
  (122316,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c11d4b09612c3934b09612c2584b09612c2584b09612c2584b09612c2584b117429a584b11d01e25821ead86b0ea742f68fd3c64b12c000258)),
  (1354,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c30a4b09612c1a64b09612c2584b09612c2584b09612c2584b09612c2584b04d1be2584b0d98a5258366ba4003085fb2c0e39a84b04ddbca58)),
  (602804,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c4344b09612c22d4b09612c2354b09612c2354b09612c33b4b09612c2584b09612c2584b09612c25845a8d51ab3b000698d316734c985309ba34c985309ba2ce6e8dd326)),
  (7924,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c4b04b09612c3d24b09612c0c74b09612c0c74b09612c1ea4b09612c2584b09612c2584b09612c2587a431c639ea26d12624b3d892cd99b1cf892cd99b1cf67a73ce7922)),
  (5090,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c4b04b09612c2494b09612c2584b09612c2584b09612c1de4b09612c2584b09612c2584b09612c2584929612c1de44e5b4b6bef2da714e2b2d2da714e2b2d7decb59689d)),
  (15029984,.cut (fun u => fastBit 19 u) (fastBit 0xfffffffffff0f550)),
  (2356558096,.cut (fun u => fastBit 63 u) (fastBit 0xfffeeeeffff10117)),
  (4794598,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0000)),
  (346220114,.cut (fun u => fastBit 15 u) (fastBit 0xffffeffffff70001)),
  (6886191,.cut (fun u => fastBit 19 u) (fastBit 0xfffffffffff0f700)),
  (19803456,.cut (fun u => fastBit 17 u) (fastBit 0xfffffffffff4dd44))]),
  (⟨19, by decide +kernel⟩, [
  (1170561670,.density),
  (41398,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c0624b09612c2584b09612c2584b09612c13a4b09612c2744b09612c2584b09612c2584b09612c258168bdd7b91d4e43b8772b23983f87f2da6f2a714e4b0488fa1f4465)),
  (2140143625,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70001)),
  (5586399,.cut (fun u => fastBit 55 u) (fastBit 0xfffeffeffff11f07)),
  (13722544,.cut (fun u => fastBit 53 u) (fastBit 0xfffeffeefff55555)),
  (6868859,.cut (fun u => fastBit 27 u) (fastBit 0xfffffffffff01071)),
  (902826,.cut (fun u => fastBit 19 u) (fastBit 0xfffffffffff0ff00)),
  (9702729,.cut (fun u => fastBit 27 u) (fastBit 0xfffefffffff000ff))]),
  (⟨20, by decide +kernel⟩, [
  (1963120958,.density),
  (45902,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c28c4b09612c2584b09612c2584b09612c2584b09612c2904b09612c2584b09612c2584b09612c2582eaa6d4da9a960790f21582d8630c62fb2d8630c62fb38eb2d65ac0)),
  (11727196,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70001)),
  (9932255,.cut (fun u => fastBit 13 u) (fastBit 0xfffffffffffd0444)),
  (2029381045,.cut (fun u => fastBit 49 u) (fastBit 0xfffefffefff5d555)),
  (2479066022,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70011))])]
def value6 : ℤ × ℕ := (-0xbf4433368c0004973e85923fffffd6e11d5de7ffffe1304d56afffffe1f119e5dfffffe1f119e5e0000055c3a9ccbbfffff1658d3b49ffffc57615533800054e41966140000000000000000001d7fce71d3bffff97325afa39ffffa842391aa5fffff169942debffffc99636e957ffff2a881c13ee00018702fdf61bffffffffffffffffffffffffffffffffffffffffffffffa82b01c77600000c362161e3ffff4e0222fafe00002d0b46cda6000006f82b4773fffc5ae58b07a1ffff681058f131ffff6f65c57e5bfffffac1402dcffffeb3f392ebffffffe3064fcc6bffffe7d398429bfffffffffffffffffffffffffffffffffffffffffffffde3da9bf36fffffed9ce9cf1e0000f8820a3d3c00023dafc5919dfffde0d7faf5d3ffffea090de440000000000000000000ce95ba5c51fffff7b4d41181ffff098ad3dc91ffffb4e57d762000006f2ca9de29ffff7ef5a8f2f7fffdf1ea8352bbffff977ad42c4fffff54a0863382000000000000000002950fe91fcbfffe77ea55c4c7fffd8ed48753bffffffffffffffffff62732c043900000000000000000000000000000000000000000000000607f1ba38e0001b4b5738a47ffffe4d5c3c638000000000000000001e3f204d864000013979ab9f00001595b5ee44000033c19056c41ffffd396846e2ffffe4caed79d900001f6fa6e5bc00002080e7fc061fffae5c5842967ffff6ceb1e8605fffff397508329ffff901f58a4b80000bab7178f73ffffbdf8947b2bffffc934559897ffffe97ff21357fffff6b447071bffffdb9f931f07ffffba105596a000000000000000000000000000000000f56e9692b5ffff66caf15be80000000000000000000b83f3cfe7ffffffffffffffffffffffffffffffffda7c6436b00000aee4f35d83ffffc3c6a563dbffffbf43283ce8000053b0649bbdffff75ddb05f43fffebd4f163503fffeee0054f5f5ffffe7263a19a7fffffffffffffffffd25ddb49c0ffffd290a52e3d9fffb5abf310063fffe35b5a6e82e00004eb02c0acbffff3331b8d2b9fffe16de22413fffff902e7a4b9ffffec80a3a5a79fffdfe6451fdffffff90cb07a07bfffc4d7129be240000937200b17bffff9a7a1826060000073f2c31f5fffffffffffffffffe74465edb26000052d43e462400003b52db39dc0000746003207c00002092986fb800038869c5fd2e000181891c14dffffc4b0a250497fffbc891b4f11e0001b4ff5b5ef1ffff77404738800000000000000000025c8b0a21120000000000000000007583e8b26800001a501e34cffffcbb8ead94d5fffea310006923ffff7145b65b780000c043c214b7fffe7edb17e463fffd531e351ffffffc052d17ec00000000000000000000186a5d2888000082a6f273000000bdf22f2335fffe584126df73fffbc845fd49de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003615e3fcc20000370feeae4e000152f97486c00002fb238978cc0002fdaaeab4ea000122fd55262400013ebaf4ac100000cfcc86bb6a00007b43037a05ffff724c3d87080000d2fc56a7240001292fa1a9ba00014633e1418c000217c992544e00010b5ec4bf1dffffcfcd9301bbfffc22fab0adf800025431ba727800005e251d627000053309497c57ffff2eee2b3603fffc87225b5768000044ec2cee0e000000000000000005fb586e206dffff99f039617bfffd93f50536f800014186b02f3400042629a493a5fffff9ba1a8c2ffffdb5e048d3420002d9c6f348bdffffd757a530e000010e593e999dffff78d8a73e5ffffffe6971a357ffff89abea39480000a9a5cedbdffff9d51a588977fffc9bf87a816bfffff16a66e025ffffc11cafae5bfffffffffffffffffffffffffffffffe7da71d1ad80000886cfb880e000108b72523b0000316ea65b7ca0002d9828ef2b3fffe3be62813d7ffffffffffffffffff4bb4c7da200003384d916f9000000a849d6b45ffffb10f72eaf9ffff0e07a98203ffff2c78478463fffbeb29b420c400009d7492d5c5fffa9ff8162e4fffffd2cee9d4200000000000000000003518746f9600015dd1eaf5aa0000bfec88ef5800007388e6c831fffffffffffffffffa3abd3676a00000000000000000002cd8ff9b8400004906736a3c00016cc78e4a4c00048aa65743c7fffe3dc81f7c000000c66428f76400028796d0083c000349c2be6b800001ba9cb7f5bbfffd4c071519a7fffea2f165e947fffe9ad150f749fffd32e0a634b8000435b3a1e809fffe9d40243661ffffe7dd77a904000000000000000004972d05d5c1ffffbfe5b2cac000038a1016039000049687323c240005c71a16955fffffd5750b39100000add9c73d27fffec44e69bcc6000051cb5c76700002738471763800010e288961d6000117be9b21b1ffffbcfaf99dc40000000000000000083c96d7bd34000315247b2ccdfffff815ce7f93fffe8c0205fff2000107ba7de1a9fffb2c03493d93fff890669b658c0009fd8e30ac5400038ae7cf29da0004ca288abeac00054274f46fd9ffff5994c45eb80002a2baaa5e180009f5b0b2ba2c00023ecd8679a6000313200ed3d5ffff9d27e47b2000020cf40fc92c00008237f819780000de4304a65c0003ae9ad2b68200066c2421c13dffff85c9859f940002267232139bfffee7dea5c6d600002d8d6007440008aafe8f7662000259df1872f80001eb4766272ffffe38d10d9a400008b4da248f77ffff047cb1659800030a9f15251a000014f80a2d91fff5f82588bed00001c7b62ea6fbfff81461429a440002d9b219ff13ffffe9e4c4ae5bfffad0709fa1c7ffff11a8fc0c4bfffea286d7b63000000000000000000065d9825a53ffff45d16edd73fffffffffffffffffe77dcc7121000018dcf4a82f80000000000000000046e3f920a9200011532bef25c00031088e122dffffdcc9131709e0000c1777b9d1400018f12fb091dfffdbd2a965a8fffff3d1b1c4f4800004a7377d944000043d07ed52000000000000000000256f5cf6ce2000296a52bfe97ffffee5cc3b310000000000000000004e0370f8797fffdbe850dfcf400008dec7aae0ffffee8ad3dc0d9ffff94731daadc0000a05de059c200001a12a7aa1400000000000000000000000000000000000000000000000000000000000667ccf48a1400000000000000000000000000000000c70b92df47fffd6d90d1f8d3ffff3cfe88b333fffabfa04d59a00000a33b115da3ffffffffffffffffff6f163e7b89fffd7578dd24efffffb8dd6b63600001c60c704cbfffffffffffffffffff98a25e5c5e000014e47804e3fffeebd217ffe9fffff0162d4187ffff69edca4f9fffffffffffffffffffffffffffffffff1b6c23130bfffedc629ab047fffffffffffffffffffffffffffffffef235f2d1880000000000000000000000000000000080becbb3c1fffffe66bb221e0000edb52d067000014114c61ff7fffc5f5e33181dfffff6baf2495bffffed2767779fffffa49562a4ffffffbc1b9795e00001cd61c8288e00017c867b9825fffff4b4b7ba7ffffd1c1bd4a409fffb7481be7bc7fffda0eafc70a3ffffb2eba274cc00000000000000000000000000000000132cdb117fffff02fa47fde5ffff413e9e803ffffff326c4e933ffff6783ce35fc000030c2b3716bffffed716e7a200000006226bf6bffff7a86220c07ffff91fc36aa4ffff45e245c2863fffeaaff5e3ec000006aac5cb8f9fffb8669742561fff9e8322342540003a2a64b3a3c00003dcc9e739a0000022235294ffffff950f658440000db4598d89c00007a859b1193ffff0b7e8118dbffff775c0f89a1fffff027a1252e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1068480860721760)

def group7 : List Bundle := [
  (⟨21, by decide +kernel⟩, [
  (1746,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09610380c4ceb08361055370ecf620d960fd92c258)),
  (242704,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c0f74b09612c2584b09612c2584b09612c2584b09612c2b34b09612c2584b09612c2584b09612c2584b09615600074aa29ce26373898dd29f273898dd29f274a7c9a41b0)),
  (33798,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c06e4b09612c2584b09612c2584b09612c2584b09612c3704b09612c2584b09612c2584b09612c2584b09600012b330c9cf73563dcd591b30d3dcd591b30d46cc34d9b8c)),
  (4166,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2024b09612c2584b09612c2584b09612c2584b09612c3314b09612c2584b09612c2584b09612c2584b09612e1ce1a6001231ef48c7bd1ea4648c7bd1ea4647a919fc313)),
  (11511930,.cut (fun u => fastBit 49 u) (fastBit 0xfffefffefffdd555)),
  (1229464202,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0003))]),
  (⟨22, by decide +kernel⟩, [
  (482062871,.density),
  (20504,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c42b4b09612c2584b09612c2584b09612c2584b09612c4b04b09612c2584b09612c2584b09612c2584b09612c4b02100e81d0fb0743ec7d9af0743ec7d9af1f66bcd7ae5)),
  (697257481,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0005)),
  (645814342,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0103))]),
  (⟨23, by decide +kernel⟩, [
  (9311497759,.density),
  (116922,.square (sqDigit 0x4b09612c2584b09612c2584b09612c1bc4b09612c41d4b09612c2584b09612c2584b09612c1624b09612c36b4b09612c2584b09612c2584b09612c1624b09612c36b4b09612c258728bad75a911702b45680093a9412820d)),
  (23520,.square (sqDigit 0x4b09612c2584b09612c2584b09612c34d4b09612c0574b09612c2584b09612c2584b09612c1b44b09612c30a4b09612c2584b09612c2584b09612c1b44b09612c30a4b09612c25860c8c9194020008b9172de25a81502acd)),
  (1496,.square (sqDigit 0x4b09612c2584b09612c2584b09612c14b4b09612c1384b09612c2584b09612c2584b09612c27d4b09612c1734b09612c2584b09612c2584b09612c27d4b09612c1734b09612c258960d75aeb42626abd57a045308fd1f972)),
  (1462,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0282082584b0002582584b00d23e258)),
  (24071436,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffffff071)),
  (100474118,.cut (fun u => fastBit 7 u) (fastBit 0xffffffefffeff700)),
  (1227942479,.cut (fun u => fastBit 15 u) (fastBit 0xffffffefffeff007)),
  (8469882005,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffffff070)),
  (10361603250,.cut (fun u => fastBit 39 u) (fastBit 0xffefffeefffff701)),
  (381503937,.cut (fun u => fastBit 15 u) (fastBit 0xffffffefffeff00f)),
  (1143040126,.cut (fun u => fastBit 15 u) (fastBit 0xffefffefffeff00f)),
  (6555125544,.cut (fun u => fastBit 7 u) (fastBit 0xffffffefffefff00))]),
  (⟨24, by decide +kernel⟩, [
  (1062,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b0eb92c1984b09612c2584b0f452c2234b09612c2584b09612c2584b0961d71984b0961e8a234b09612c2589608913000f9609811200f922b957284f)),
  (7296348527,.cut (fun u => fastBit 21 u) (fastBit 0xffffffffffccfd45)),
  (5050034205,.cut (fun u => fastBit 15 u) (fastBit 0xfffffbffffdff001)),
  (3232815944,.cut (fun u => fastBit 23 u) (fastBit 0xfffffbfbffccf333)),
  (15203515,.cut (fun u => fastBit 25 u) (fastBit 0xfffffaffffccf0ff))]),
  (⟨25, by decide +kernel⟩, [
  (213805829,.density),
  (78816,.square (sqDigit 0x4b09612c2584b09612c1dd4b09612c1dd4b09612c2574b09612c2584b09604192f4b09604192f4b0960003594b09612c2584b09612c3394b09612c3394b09612c3d84b09612c2583bace497b2b3bace497b2b4aef61aca6b)),
  (96904,.square (sqDigit 0x4b09612c2584b09612c3034b09612c1ad4b09612c2584b09612c2584b09624b2d54b09600d1db4b09612c2584b09612c2584b09612c4b04b09612c0004b09612c2584b09612c2586072c16ab2935a000ed9874b09612c258)),
  (13179536,.cut (fun u => fastBit 63 u) (fastBit 0xfeeefccdfeeff117)),
  (843655162,.cut (fun u => fastBit 47 u) (fastBit 0xfeeffcccfffff007)),
  (103468494,.cut (fun u => fastBit 33 u) (fastBit 0xfffefcccfffffdd4)),
  (15345364,.cut (fun u => fastBit 41 u) (fastBit 0xfefffcccfffff4dc)),
  (10668020,.cut (fun u => fastBit 11 u) (fastBit 0xfffffcfffefff011)),
  (501796178,.cut (fun u => fastBit 33 u) (fastBit 0xfffffcccfffffccc))]),
  (⟨26, by decide +kernel⟩, [
  (7078695651,.density),
  (32498,.square (sqDigit 0x4b09612c2584b09612c2584b09612c0c94b09612c2604b09612c2584b09612c2584b0960a39404b096117b0d4b09612c2584b09612c0004b09612c1684b09612c4af4b09612c258192980b44af28e8be20413280c3609c32)),
  (500,.square (sqDigit 0x4b09612c2584b09612c2584b09612c34a4b09612c0f84b09612c2584b09612c2584b0961e221c4b0961639804b09612c2584b09612c0d04b09612c31e4b09612c1b94b09612c2586943e18f1b9788b1e583a7438601d39a0)),
  (48864,.square (sqDigit 0x4b09612c2584b09612c2584b09612c4964b09612c3d34b09612c2584b09612c2584b0961b29ff4b0960b23174b09612c2584b09612c2584b09612c4b04b09612c2d74b09612c258034374001d9296d312c2cb562664f2a58)),
  (1966,.square (sqDigit 0x4b09612c2584b09612c2584b09612c30d4b09612c3824b09612c2584b09612c2584b0961893254b0962583724b09612c2584b09612c2584b09612c1424b09612c3084b09612c2583464b9b71a833c0012c1ef3164f960a58)),
  (20118,.cut (fun u => fastBit 33 u) (fastBit 0xfffeffccfffffdd4)),
  (2342333459,.cut (fun u => fastBit 39 u) (fastBit 0xffeeffccfffff333))]),
  (⟨27, by decide +kernel⟩, [
  (1470858097,.density),
  (20034,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c3174b09612c2584b09612c18a4b09612c2584b09612c4154b09612c2584b09612c2584b09612c18a4b09612c4154b09612c2580682c4589f90682c4589f9426eadd5cb0)),
  (30,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b12b401a584b12b401a584b12c000258)),
  (39779899,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffeff701)),
  (20220608,.cut (fun u => fastBit 7 u) (fastBit 0xfffffffefffff700)),
  (7672874541,.cut (fun u => fastBit 23 u) (fastBit 0xfffeffffffeef711)),
  (803716715,.cut (fun u => fastBit 41 u) (fastBit 0xfffffefefffffccc))])]
def value7 : ℤ × ℕ := (-0x4cba394b180004bbc5cfddc200016d230fd1b400014d58606ea3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdc58907e37dfff918e654b385fffa75d3216ee7fffba5f097002fffffffffffffffffff1eb6a9fee8000000000000000001293134bd6bffffa59b44822bfff348136eca18000014f40d62effffff2d3930d49ffff11446a2f5ffffff83bd36a80000040376b3821ffffa588c50bcdfffffc46595075fffff989dc539a00001fc9177f03ffffe1e358e0da0000000000000000000000000000000112fc34254e00000000000000000000000000000000000000000000000000000000000000000000000001092bd881bdffff5292df8aa4000027014c8346000268e6cbaccfffffd800818c120002d9b31158880000b54e724eaa000005083ec97400013aff6607b800040a58c5887c0002b7fe9a8bf8000000000000000002eb2b4e8bcc0000000000000000016d230fd1b400000000000000000000000000000002f55f8550f6000005724931ce0002bd006519d80000000000000000047e35ccbbc600000000000000000000000000000000000000000000001bf7703474000486ce946c7e0001c50992e0d7fffffffffffffffff60cc56778d600002596ea7ae200019f8fa83abbffff66eb4ee4dbffffbf09d24bbe000106fce6201600001bf77034740002312b85390ffffde1e2c452dfffff2d6bf24f5ffffdea3c85c28dffff0e39f5ea7dffff549782d7c7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1d5c18b5c40000670fb6e3440000580b5106700000075ce27ba20000000000000000000000000000000000000000000000f65a2d8d4e0000000000000000005f202703fbffff94d44566e5fffe494307b857fffed2be172d1800004548c0d123fffe29772019fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c2443674c1fffd4261ea8093fffffffffffffffffffffffffffffffc4ee4bfb6a7fffffffffffffffffffffffffffffffff293f3f6e3ffff6b2c54ec11fffe1b3b7ffafbfffbf29ec8ee9ffffee6019c5445fffe6fec8da58800007bcda1a78000009237947217fffb35646f9b9fffffffffffffffffffffffffffffffff00068d59940003d6f89cee53ffff47e2ad2abbffffc68542e980000000000000000000000000000000001272a321ec0000080c1564a5fffd84b833f6bffffffffffffffffffffffffffffffffc0ce9b10117ffff97d88ca978000273bbe294ee0006ddb1c6d04c0001f54604665ffffc2b5fdce5a000000000000000000611f2a29489fffffffffffffffffa80641a611a0004f6094d96dbfffef4707fc0b7fffef69c202e1400013974f3b923fffecdd65bf0e800000000000000000000000000000000000000000000007be7c741140000e272f91d4c000014b98f0ecc0003968bcff4ae0003fc668a83300000ec4ff1dff00000132a33e15a0000a87d124d8c00000f6f2ab2f0000000000000000001bd4e7470e200002f24e5a3040004e2ec40c3040002ab7aa97db800028124d438000000c01c63fdb800001a251a4cbbffffe889a5ee480001a27552375200002f66d94edbffff4a2570643400015166697be5ffffbad9e8740e000000000000000000000000000000013e176d2b1a00016752ec22d3fffe4e6a49eaeffffd7b11786e1bfff30c66ac4929fff36c6dc69857fffb1d976bd9cc000006c19ed5540000ad88fcb1d3fff6835ea273b4000b5fff2d5185fffe64e5225d380002950a28ca420002d3ae83afd7fffdf5f98d4f4c000651681a05ea00006ada5a8a5000000000000000000000000000000000000000000000011dcc08134a000279dd92b6e3fffd37261f782a000290b7e67d83ffff045b68a4a3fffbd42b3c5507fffffffffffffffffdf82c65becbfffe3fcddc3c07fffa9419d5cf47fffce132dc7a97fffd9532d127cbfffc747e87acbffffd32680cfcbffffab21fff04ffffff46c1c52497fff928788177f000000000000000000da793bbc98c00000ea84642d7fff90777ad25bffff81e896e95b40003ed34c38017fff7856f334b0200042b44f253b2000990ec780ecc0003109c553440000ad28a3622ec000723dad35da80001a89ba5ff7800048ef2d5803c0000833b88596e00014decb1d9340002fa189cb1e200020c85685bdc00006b0596bdc40000000000000000042240052f240004181243225000009f4afb915000004588e889980000000000000000047e06c09027fffffffffffffffffee75dd5a7ec0003de153e26ac0003a59c0dfd36000267a7cd233c000264a5af0d9c0003571fe601c60002f4281485a600031862f17e3600004f6ccb0cabfffd6aa7e0309ffffd1c531a83b7fffffffffffffffffffffffffffffffb2957a06623fffe7425596222000147e762b61c0008e869c332440003a4a383eb240008213f2a29480000275bbd1ad00001381ebb25f7ffff72f30f374a00040e4f41d1d5ffffd22c7d740fffff26443f85bffffdfafc85080bfffffffffffffffffd5770d0d5abfffffffffffffffffffffffffffffffe939e7ff4dffffffffffffffffffffffffffffffffdbdc3e280ac00001a508866affffffffffffffffffc26cd3c79a3fffc3661282edffffde3ac38502bfffa1713dba08ffffd11013745b7ffff938b396b17fffded6d0c2454000374a6f574e20005694284425400007a8f9206ec0003a842d0a2880007fff2883471fffdb523e7acd9fffdef02d2ff8dfff974f973f6ae000045a8e896f000060b0b88ddda00049aaae25c67fffd2f82389d280006108f514b7c0003374910b91dffff0114843a2000043f4f3f778bfffaa93cb49647fffe1e7ae3092ffffd3e4a1e4435fffe3f2b10d5b400030e5d9ade480000b931be1533fffc1348ac72a3fff873267868000008a498c60d1dfffe1b2176695c00012ce763899e0003d0091c764fffff57fe9c1d7c0000bc9f516753ffff2fcd5376b4000274346c7eb40002aae84e0aafffef08e6a8b373fff9747c74e8a00006a60d1d021bfffd1a6b414a2bfffd88af91418fffffb7b6dd0da600000000000000000015d31da403ffffffffffffffffffa59b44822c00000db68d42f7fffa646c09d0a3ffffc827f4e4bbfffaedf49ff777fffd764c10432c000712e95cbb0c0003f5b92aa618000507f57ecf2800023cbe51d7620002cf2618ff1bfffb36b4d4140400065625deeefffffd3971a2230ffffdcb4753a257fffe7b9e9a8b03fffc46017bea7bffff47bbdfc92fffff84899c8c3a00000fd0685fa3ffff6d0284eb84000013e398a6380000000000000000000cfe7f30640000000000000000000000000000000000000000000000e3f6ef936000000000000000000004e5ef4b25fffd52635626bbfffcd142e0faa3fffdf9617a948dfffaf317ccc8b00000c36fc7cf9ffffdaa983598940000f5dd4560880007c7560394fa0002469adf45440001846f45be8dfffa82fa1bef480002334e923fd9ffff46ae5776e3ffffd018024aebffffbbdbafae540004a8fc79103fffffffffffffffffff72a5cba735fffc7fb1dd740bfffaafe0c00f1bffff6b12705237fff6a67d04f9d600003493b3cefffffd9c59b503cdffffffffffffffffff598df371abfffa8e2c180d5ffffef163d1bae40010b90271f28bfffc50d4c61eeffffde2d2466d4bfffd332158d7a400058be87112340003d014c73dd1fffbfef10033ec0000ef70a2a8bffffd9fd3737a940000d620b539dbffffffffffffffffffffffffffffffffffffffffffffffc294bda363ffff2bb597c053ffff9b7d310f97ffffffffffffffffff4396c69855ffffa2939b3d080000000000000000000000000000000000000000000000000000000000000000000000,2182746278563662)

def group8 : List Bundle := [
  (⟨28, by decide +kernel⟩, [
  (24828,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b10e12c4b04b0c192c2554b0e792c34b4b09612c2584b09612c2584b0960478d54b09606a9264b09612c25860ce792ab4b2e07b0d69d43d8ae4ea25a)),
  (8114759,.cut (fun u => fastBit 21 u) (fastBit 0xffffffefffccfd4d)),
  (10973626,.cut (fun u => fastBit 25 u) (fastBit 0xfffffeffffdcf0fd)),
  (1764495928,.cut (fun u => fastBit 23 u) (fastBit 0xfffffbbbffccf333)),
  (2602791554,.cut (fun u => fastBit 23 u) (fastBit 0xffffffbbffccf313)),
  (2040351009,.cut (fun u => fastBit 25 u) (fastBit 0xfffffaffffccf0ff))]),
  (⟨29, by decide +kernel⟩, [
  (1531668775,.density),
  (43824,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c1f04b09612c1f04b09612c1f74b09612c2584b09612c2c04b09612c2c04b09612c2b94b09612c2584b0002582584b0002582584b009e44a58)),
  (18106,.square (sqDigit 0x4b09612c2584b09612c2154b09612c2154b09612c1084b09612c2584b09612c22b4b09612c22b4b09612c2d54b09612c2584b09612c22b4b09612c22b4b09612c2d54b09612c25842a8ad15cb042a8ad15cb0210b556a99e)),
  (616,.square (sqDigit 0x4b09612c2584b09612c1374b09612c1374b09612c0ca4b09612c2584b09612c1954b09612c1954b09612c3954b09612c2584b09612c1954b09612c1954b09612c3954b09612c25826e654ca8d726e654ca8d7194e55cacb0)),
  (112,.square (sqDigit 0x4b09612c2584b09612c3c64b09612c3c64b09612c0004b09612c2584b09612c24d4b09612c24d4b09612c1fc4b09612c2584b09612c24d4b09612c24d4b09612c1fc4b09612c25878c9352695578c935269550007f0fe155)),
  (52338,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c1924b09612c31e4b09612c2584b09612c2584b09612c31e4b09612c1924b09612c2584b09612c2584b12c0002584b0002582584b09612c258)),
  (28780,.square (sqDigit 0x4b09612c2584b09612c3124b09612c19e4b09612c2584b09612c2584b09612c0004b09612c4b04b09612c2584b09612c2584b09612c0004b09612c4b04b09612c2584b09612c25833d2c258258624000002584b09612c258)),
  (81340,.square (sqDigit 0x4b09612c2584b09612c12a4b09612c3864b09612c2584b09612c2584b09612c0a94b09612c4074b09612c2584b09612c2584b09612c0a94b09612c4074b09612c2584b09612c2582542a45480070d01e03cb04b09612c258)),
  (29328,.square (sqDigit 0x4b09612c2584b09612c2474b09612c2694b09612c2584b09612c2584b09612c18d4b09612c3234b09612c2584b09612c2584b09612c18d4b09612c3234b09612c2584b09612c25848e634c6cb04d2c8d918004b09612c258)),
  (518,.square (sqDigit 0x4b09612c2584b09612c0004b09612c4b04b09612c2584b09612c2584b09612c2ef4b09612c1c14b09612c2584b09612c2584b09612c2ef4b09612c1c14b09612c2584b09612c258000bbd77b02960704e09ae4b09612c258)),
  (69310,.square (sqDigit 0x4b09612c2584b09612c22f4b09612c22f4b09612c4b04b09612c2584b09612c20b4b09612c20b4b09612c3144b09612c2584b09612c20b4b09612c20b4b09612c3144b09612c258502a9552a58502a9552a58000670ce258)),
  (512971073,.cut (fun u => fastBit 1 u) (fastBit 0xfffffffefffefccc)),
  (342796246,.cut (fun u => fastBit 17 u) (fastBit 0xfffffffffeeefccc)),
  (210362313,.cut (fun u => fastBit 1 u) (fastBit 0xfffffffefffefcdc))]),
  (⟨30, by decide +kernel⟩, [
  (3343687437,.density),
  (183960,.square (sqDigit 0x4b09612c2584b09612c2584b09612c30f4b09612c1854b09612c2584b09612c2584b09612c4b04b09612c2714b09612c2584b09612c2174b09612c16d4b09612c0964b09612c258488bb9771f986eb9d73bba546790f2092)),
  (111612,.square (sqDigit 0x4b09612c2584b09612c2584b09612c1654b09612c0004b09612c2584b09612c2584b09612c1094b09612c0f44b09612c2584b09612c1994b09612c3414b09612c2b84b09612c25818082d05b636beef9df46f5289552abcd)),
  (36,.square (sqDigit 0x4b09612c2584b09612c2584b09612c09a4b09612c12f4b09612c2584b09612c2584b09612c1704b09612c2394b09612c2584b09612c27d4b09612c0f24b09612c1504b09612c258960f15e2b7e4547c8f926a4aaa8d51ac2)),
  (17366593,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffffff070)),
  (20490401,.cut (fun u => fastBit 7 u) (fastBit 0xffffffefffeff700)),
  (1105439909,.cut (fun u => fastBit 39 u) (fastBit 0xffefffeefffff701)),
  (1778917093,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffeeff00)),
  (2894337696,.cut (fun u => fastBit 39 u) (fastBit 0xffeeffeefffff711)),
  (32190636,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffefff071)),
  (91298682,.cut (fun u => fastBit 31 u) (fastBit 0xffefffeffeeff00f)),
  (1545216508,.cut (fun u => fastBit 7 u) (fastBit 0xffffffefffefff00)),
  (2555801457,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffeef700))]),
  (⟨31, by decide +kernel⟩, [
  (4336719321,.density),
  (43246,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c38c4b09612c2584b09612c38c4b09612c2584b09612c3bd4b09612c2584b09612c2584b09603c9bf4b09613732d4b09612c2580f26fd3732d0002d0bc1ee2f07b93bbe5)),
  (7068268840,.cut (fun u => fastBit 15 u) (fastBit 0xfffffeffffcff00f)),
  (41668030,.cut (fun u => fastBit 15 u) (fastBit 0xfffffeffffcff007)),
  (31970997,.cut (fun u => fastBit 57 u) (fastBit 0xfffefeffffccf0ff))]),
  (⟨32, by decide +kernel⟩, [
  (1307940432,.density),
  (11462374,.cut (fun u => fastBit 43 u) (fastBit 0xfffdfcfcfffff111))]),
  (⟨33, by decide +kernel⟩, [
  (772113976,.density),
  (13054,.square (sqDigit 0x4b09612c2584b09612c19f4b09612c2584b09612c10f4b09612c2584b09612c10f4b09612c2584b09612c0004b09612c2584b09612c10f4b09612c2584b09612c0004b09612c2584b09612c000622e85d0cb07432c258258)),
  (3106,.square (sqDigit 0x4b09612c2584b09612c0004b09612c2584b09612c21c4b09612c2584b09612c21c4b09612c2584b09612c2b74b09612c2584b09612c21c4b09612c2584b09612c2b74b09612c2584b09612c2b7960a514a1f95287e4fca58)),
  (490,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c3c94b09612c2584b09612c0a94b09612c2584b09612c28e4b09612c2584b09612c2964b09612c2584b09612c0e14b09612c2584b09612c3994b00612046296090c31258)),
  (826,.square (sqDigit 0x4b09612c2584b09612c24f4b09612c2584b09612c4b04b09612c2584b09612c4b04b09612c2584b09612c0ff4b09612c2584b09612c4b04b09612c2584b09612c0ff4b09612c2584b09612c0ff49f2c2580ff9603fc7f8b3)),
  (13656018,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffffff00)),
  (63394,.cut (fun u => fastBit 7 u) (fastBit 0xfffffffffffffe05))]),
  (⟨34, by decide +kernel⟩, [
  (1746,.square (sqDigit 0x4b09612c2584b09612c4b04b09612c2584b09612c1c14b09612c2584b09612c28a4b09612c2584b0c112c29a4b09612c2584b09612c1c14b09612c2584b09612c1904b09612c2584b09618229a960704e0990514a694d125)),
  (56676,.square (sqDigit 0x4b09612c2584b09612c0004b09612c2584b09612c1b24b09612c2584b09612c0f94b09612c2584b09612c14b4b09612c2584b09612c1b24b09612c2584b09612c1e14b09612c2584b09612c14b960bf97f2cf76ed95b2a58)),
  (6302,.square (sqDigit 0x4b09612c2584b09612c3fb4b09612c2584b09612c19f4b09612c2584b09612c0004b09612c2584b09612c2294b09612c2584b09612c19f4b09612c2584b09612c3da4b09612c2584b09612c22916ac45888d6960a1d43a58)),
  (30866423,.cut (fun u => fastBit 7 u) (fastBit 0xfffffffffffffd01)),
  (32830010,.cut (fun u => fastBit 43 u) (fastBit 0xfefffefafffffc71)),
  (20153065,.cut (fun u => fastBit 7 u) (fastBit 0xfffffffbfffffd11)),
  (2407787681,.cut (fun u => fastBit 43 u) (fastBit 0xfefffefbfefffc33))]),
  (⟨35, by decide +kernel⟩, [
  (4562972367,.density),
  (58862,.square (sqDigit 0x4b09612c2584b09612c1d24b09612c2584b09612c19c4b09612c2584b09612c19c4b09612c2584b09612c4b04b09612c2584b09612c23f4b09612c2584b09612c03e4b09612c2584b09612c03e5bc9c58a4726291c800258)),
  (31434,.square (sqDigit 0x4b09612c2584b09612c3fa4b09612c2584b09612c4814b09612c2584b09612c4814b09612c2584b09612c4b04b09612c2584b09612c2e04b09612c2584b09612c2ae4b09612c2584b09612c2ae16c74017a0205e80800258)),
  (1416,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c0f84b09612c2584b09612c3b84b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c0ea4b09612c2584b09612c3c64b09624ccb002e0012c258)),
  (2520620237,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffffff00)),
  (14701848,.cut (fun u => fastBit 41 u) (fastBit 0xfffffefcfffffed4)),
  (72529904,.cut (fun u => fastBit 49 u) (fastBit 0xfefefffcfffeffd5)),
  (1911017992,.cut (fun u => fastBit 37 u) (fastBit 0xfffefefcffffff4c)),
  (6023962668,.cut (fun u => fastBit 53 u) (fastBit 0xfefefffcfffeff4d))])]
def value8 : ℤ × ℕ := (0x4898ac18c0400000000000000000237a5f9d81200000000000000000000000000000000000000000000000000000000000080baa3ea97fffed5bc9f58140000fd080d528fffffb80bef1e37fffeb7889f0540000261bd3d3fbdfffe7585a6a2680002e8a5c3cfcbfffffffffffffffff7497edc0c700000264621fb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ad969e5800000000000000000000000000000000000000000000000000000000000000000000000000121e2df549bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeede5ddffbffff3a8b45e4a3ffff7ed6ad6165ffff7754661e9bffffffffffffffffff7754661e9bfffffffffffffffffed59a23ebbfffffb52e01a949ffffffffffffffffffffffffffffffff58ebfff865fffffffffffffffffbc44e1148220000000000000000000000000000000000000000000005cad3da385dfffc2df3d06ff00008b2195027a7fffffffffffffffff5206e8136ea0000000000000000006691fcf4ea0000af7f914333ffff7e7cfb4d00000072b25d74400000289ae2e0a8000a45851b4f99fff5faffa10e9a0004c67412ae3e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b9e69276c0003f71855209800018ac170e15000017e81f79c58000237271f01a000003307018b940001173cd24ed800001b3ce58396000072b25d74400000dd0472f1c40001613b24e9300002d15a0d56740000ff63c9c50000000000000000000046c81ceb9bfffffffffffffffffb18dd4f5148000000000000000000000000000000000000000000000000092009e3fffcc57c85211dfffffffffffffffffffffffffffffffad684d3659bffffffffffffffffffffffffffffffff39a2b33e280000cd499ef56a000000000000000000000000000000000000000000000183569a309c00034bc48ccdb60000bea00a6eb60000d792dc74c60001d5e560b347ffffc4dbbbb3080001fb8585cd460004141dbfc768000053a92a15a5ffffffffffffffffff4abbf5b6ffffffbf76b2544a000000000000000000000000000000006d8c4ab6580000ad4fb6fce1fffe4c792ca44dffff27952a2dbdffff0f3ed3015ffffe2fde5869ddfffff13aafa2f80004efc7307c2200072ecccb93a6000000000000000003aa37ce9f2dfffe72d2d411e3fff749d95b00f000004ff3a9c76ffff8a0fa7aada8000035d22c8a080002dcaa064f6c0001b4ed79853200000000000000000000000000000000000000000000001e0da0ecd00000fc54b8f04600004a403f2d3400010ea97207600003ec64a9916c0001863d0fb3580001045bf3bdc200022ce72a9d0200013b3fd9fc5200001d3eba478e0000553667ed700000c4fbf83b4c00011fc3642a3000018ac87ddcca000180335795ffffffbd8412a147ffffffffffffffffffc657cb143800015f935200dbffffcfe30e6c4400012c52f847b40000796f0a822ffffff032e0190dfffe9588239d65ffff6a740da9bfffff417fe28c01ffffd2e707542a00003f121c4471fffe6ea64ba6fffffe89ebc0fe91ffff41a073d239fffccb402d119a0000d205e618afffff3b05202f6c00043df95fd990000da40347b008000486e6e047060000fa0455fbbc0005063d19a2060004156389d5c40004411c921087ffffdf97ecc255fffe6941d0fdec0000fab2997d5bffff6ac5c21613fffd112c3ddbaffff8e4631bdbd3fff5c6aa320ffdfffc8b1c1c9017fffa33d966ddffffee8def47fd43fffdf8c63b8207fffe5567e5dbe400007fdab9853bffff40d4c26f50000197f84e254dffff4625039465ffff3423fbac660000c13231cf09ffffcd8493f592000000000000000001af9e87e8fe0000000000000000056e755b0a8ffffee54a9c4e07fffdfddd12bb37fffb8bfc866a81fffb5b1ddbc747fff8e585d264920001070c53d2880003651a28d34c00025a6ce7306200034080de0d9e0004abd12278a4000100d23d8f6400018d8d1a3880000102ab67b7920001aac45d3195fffef243790e3e000142bcf1f228000071856ec09c00003a7a07a8ea00006bd7d725f00000235495a90bfffff3a3e7596ffffedca9abc4abffffe5f882902bfffff4daa65db9ffff98e88d5bd400000338710209ffff52109b9075fffebc8215f5abffff15643ce06bffff760c73810bffff4feaf11385ffffef8353a195fffec649eee937fffffaba035781ffffa754969dc1ffff9bd421de81ffffffffffffffffff98f5ea675e00003a45a936edfffea089cdb795fffd421666db6e00030c67ce74fffffcab34a52d85ffffc67afd44b60003d5bf3f01fffffedb8d7e67720002b178a7f17a0000e6d60bd7aa0000d723c3e5c400017a5996f576000664c8904c13fffe1c39af8d7a000298cfe44a6200013efa6ce7440001f20e5832e5ffffe1d5cd07500000ea2ff28ce40000328e26eeaa0002d18200d0e400034be1a042080000a9c8061986000000000000000000000000000000025ce884f1fdffffa0ba44d481ffffcd8493f5920000000000000000083f205fa1fe00011b4b5a6c7a0009a4e5e0f6dc00011ca8a9d727fffd2802a910fc000bda5e922067fffbe27c3033fe000206102a0703fffc7c81b29ef1fffc10e9cb01c60002cc9fc462060000dc25c2685dfffef2298663860005c4e4ddc754000b584dbf613ffffe8f185fc59c000284f3f7446a0003cb441fd069ffffffffffffffffffdce86f688000006ec8462cd20000a0ea85f153ffffb1a3ee653bfffab0c75065a80002eb8fc017f8000166a15157ec0004b57d8a47fa00038dd407982c000153282947ac00026184671a07fffbca27c86258000010a18c416dfffd54a7ec6201ffff76da177ea3fff987fc8bde29fff67ef84fb847fffa91528f7f3ffffe550fc6aeb60002f3e20241da0001275013694c0000b60fedc1ac00015a75f2dcb80000344764cd1fffffffffffffffffffffffffffffffff8507d11ac7fffde148f83d59ffff386cfb50b3fffda2e45f4a8000010d81ece4680005259ff63a57fff9f141c35e3bfffe0a1c7845840001adc10623e000067d9d475936000977692af2ca0003819dfb7423fffd5e1be352e80006dc4157d6b40005b07dbb19620002aa56871bbc000213c76b16d000005995fc19c8000000000000000000000000000000000000000000000147b5d414c7fffffffffffffffffffffffffffffffffffffffffffffdaca8dc6087fffecf8cba1e13ffff88dae766c00000a70ee65ea3fffc4d776d3f07fffe37a81bb5480002ca0c2d1933fffd060a958a79ffff385f7ddf7c0003717326bb1000051e445b9c21fffee3ace9b2d2000335cb29693ffffcf6463ac7ec000632f62c5f41ffff49ed480b37ffffffffffffffffffffffffffffffffe17634bc95fffffffffffffffffe4b24ec10240000baa71a0ab8000173caf56369fffe7059ba95160005d32c3a266e00017b63f041e000077656806472000105f8ec00d800027db2f1dad9fff9d19a424c2dfffe5981fd99100004a46c87c1740002b417ad43e7ffff5baf62ff0e00004708b1f5a7fffee8000916c000042b104dcb4dfffc3429dfced3fffe84c72f983000025130bacc88000000000000000000f5017f9565fffeea49176f65ffff1bbe9b3d4dfffeb3deac15f9ffff2d456a36be0000000000000000000f357a0e4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1559644906064062)

def group9 : List Bundle := [
  (⟨36, by decide +kernel⟩, [
  (2267647423,.density),
  (117904,.square (sqDigit 0x4b09612c2584b09612c4b04b09612c2584b09612c3a14b09612c2584b09612c3a14b09612c2584b09612c3114b09612c2584b09612c3a14b09612c2584b09612c3114b09612c2584b09612c31100043c8799f21e67ccfa58)),
  (816375998,.cut (fun u => fastBit 27 u) (fastBit 0xfefffffffefafc71)),
  (4750906,.cut (fun u => fastBit 27 u) (fastBit 0xfefffefffefbfc33))]),
  (⟨37, by decide +kernel⟩, [
  (16140,.square (sqDigit 0x4b09612c2584b09612c4b04b09612c3f34b09612c4974b09612c2584b0c792c41e4b09892c3474b0b392c3d34b09612c2584b0961273a84b0960c92d14b0960f13524b09612c25817a77cb4acd000420491e30325786ea58)),
  (14692,.square (sqDigit 0x4b09612c2584b09612c2d54b09612c2814b09612c0004b09612c2584b07652c2624b08c92c24e4b12c12c2584b09612c2584b09611911f4b0960ecb914b0962582584b09612c258502e45272585aa47d312580009612c258)),
  (26,.square (sqDigit 0x4b09612c2584b09612c2584b09612c2584b09612c42c4b09612c2584b09612c0b84b09612c0b84b10b12c29b4b09612c2584b09612c2244b09612c2244b09621646d4b09612c2584b08905c0004b08905c0008591b54da58)),
  (4908,.square (sqDigit 0x4b09612c2584b09612c4b04b09612c4b04b09612c1804b09612c2584b12c12c1804b12c12c1804b06012c0a94b09612c2584b0962581804b0962581804b0960c00a94b09612c258960600c00a9960600c00a93002a454858)),
  (22704,.square (sqDigit 0x4b09612c2584b09612c0004b09612c4b04b09612c2584b09612c2584b12c12c2584b00012c2584b09612c2584b09612c2584b0962582584b0960002584b09612c2584b09612c2580009612c2589609612c2584b09612c258)),
  (3809988,.cut (fun u => fastBit 21 u) (fastBit 0xffeffffffcccfd44)),
  (6699985,.cut (fun u => fastBit 63 u) (fastBit 0xfeeefaabfccdf117)),
  (686870790,.cut (fun u => fastBit 29 u) (fastBit 0xfeeffffffcccf44d)),
  (94706936,.cut (fun u => fastBit 63 u) (fastBit 0xfeeffaaffccff00f))])]
def value9 : ℤ × ℕ := (0x21b142ebe48000073060993f1fffffffffffffffffd6625a9890c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002205c3f6f38000494639b08f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e60c1327e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fead838bd7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5b1d346c7880001146e2341fbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeca475741d00002d49becad28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001911aac9107fffffffffffffffffffffffffffffffffffffffffffffed7666a83d7ffff46ede57a97fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd8eaa2186d40001fd5b0717b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e6d1565fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff985acc5e4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa9ff22238000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067bfbf02f2c0000e3c946c8ec0004cae1d3b74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c189da9c8000255d89dbd440001c99df12d5800033af3d200b400004e77ae9b5a0004abb13b7a880007c3f88c553800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ebbd9038a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e1fc462a9c0003933be25ab000001dc20add3fffff2f0e75852ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe55aad1424ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc21f3b839f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000292145793dffff91bb418cef40001dc1bd52efffffffffffffffffffffffffffffffffd9c2c30a858000000000000000001ba99cfde8c00000000000000000000000000000003f5f71778d000024a31cd847bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd2d67fe178800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa41802bb8000009f1c7fcafffff96eb445850000004ad4ac147ffffffffffffffffff9ae6da44bfffffd15d98d7abfffffc902e28e60000000000000000002422160167fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfcb5d96683ffffeeaa18f5e7fffffffffffffffffe11833954440000000000000000000000000000000014a517d367fffffffffffffffffe8fd935a700000000000000000000d51d566497fffffffffffffffffffffffffffffffffffffffffffff5e739b2cc63fff939438c05d7ffffffffffffffffffa6851a6f3ffff4ede5c973effffee313e10237fffd1d5a014c73fffffffffffffffffffffffffffffffffffffffffffff83847df3cbffffffffffffffffff89c62bc6583fffffffffffffffffa8d963f7ce7fffffffffffffffffffffffffffffffa76675479e3ffffffffffffffffffd406536bc40000000000000000000000000000000000000000000000b1966b62e7ffffbe95c05e180000670911f2340000ced29c81500000b9e4b8cedc00003ba2b8754800000000000000000000000000000000000000000000000000000000,252303181702386)

/- The packed code assigns each occupied unordered pair of traces an index.
Zero is reserved for absent terms. The remaining arrays give the eight
vectors, the lower triangle of their Gram matrix and relabeling witnesses. -/

def pc : ℕ := 0x12000000000000005a00029007cb10000000000000000000000000000e000000000000000000000000000c000000000000000000000007000a00000000000000000000044680080000000000000000000000000006000000000000000000000000000400000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018b05c0162b4884b930000000000002f000002a0080011000000000000000000028007800f000000000000000000027007400d000000000000000000026460000b000000000000000000025006ca8900000000000000000000000640070000000000000000000000060a0500000000000000000000000000030000000000000000000000000002
def pz : ScaleData := [(11232,0x7e97d07b38c47ed92c8b57ea78370486d80a9c868c8f36ee6fd68d8178b48ce7b57e06728d0a587e891d7a184671287f76f9418338328477ed73d8268758678a87098aa73a748786867800), (5582,0x73c7637c88cc9c88e97c18238138a68d571f8cc8fa8bb83a7027d57665dc72a92e89c902656894a587f167d7d77eb78f8c07c269e8907bb8886567e95e68187ef819a1a7c27048c8828800), (5524,0x5a877686d8c875495488a82a82c8a08316617c57e591a7188d88b86e573f85b85293e7067ea7126f271b8e083084b84382c8067c38208fe7297847d88f07427e17fc81e81681177978a800), (4356,0x6d37956f46b386b85c7958388878268db8078ad8718607e682a8628a289176981e6aa8619068447618206fc78194a9687d48bb79a8a277672c7e37dc7887e273d7bf78070b8a58955a8800), (1860,0x60890f8188da5a87c59446ee7a882c7f890d8e277284283693771886f90074e89588683e87b79c91f8067c67a97977dc8288368c077e72497d6be8ac6e77577539956eb8577999647b4800), (1660,0x6a08b39368858488ee75171d77e8458069ba7938ee5a87d275171d77e8458067d27bb83a9ba79388e7e27ba7ba7dc83c7ec7c76d67fa96e6e27a576f84c89e7a576f84c89e79c7de829800), (684,0x9c162178793263d84d7868fd73e91c80f8107e784d7027477868fd73e91c80f7478b282f8107e78bf86e7e67e67898519c088976b5a88217ba8457868066e38457868066e36b5912650800), (204,0x71b9238507f095476b7bd70778e81768f7b895276b83e5fb7bd70778e81768f5fb8ae9d57b895297c6f39709709ba6e272879a7f17cd99c82ea588d17c26eda588d17c26ed8278135f4800)]
def pg : Array ℕ := #[
  0x800000000000,
  0x80007571656c800000000000,
  0x80003444a1c47fffe032b6c0800000000000,
  0x8000399bf1747ffffc784f7c7fffdba31658800000000000,
  0x800032cf3f988000145ff8788000013eca7080001d835e18800000000000,
  0x80008153850c7fffe56181cc7fffbaef95a48000047e7be080002896ba30800000000000,
  0x80003f8ea8ae7fffdcc4e4c0800026b09868800018142e74800022a897487ffff665f174800000000000,
  0x800025e3bb127fffe221085680001a71d7287ffff05c8b487fffe66eabc87fffe55e6fb8800026fda534800000000000,
  0x80001d480dec80000deaf7307fffe6c9a6c0800015a789f47ffff77464547ffff3087e047ffff60536cc80001c505d98800000000000,
  0x8000898b3ffc7ffffc4878b4800018190d587fffdbfdfa387fffbc9f33dc80000393783c80001d3e8b3c7fffb80a4f6880000d3e1aa0800000000000,
  0x800008810c267ffffe6b0f3c80000072dfac800005d2bfde8000052052867ffffa7308947ffffd8c65887ffffcb284a4800001b679ac8000084192c4800000000000,
  0x80006c00cbb47ffffc8cdea080003cfefeb87ffff8eff95c7ffffac7260880001162541c7fffa60f810880001c3f0fb080003dbb8cd07fffec79fc8c7ffff386742c800000000000,
  0x800039b24d287fffeeb0f6e880000f1f5d407fffcdb62e6c800003ed5e148000056d968080001dcf2e1480000d335ab480000b8130d47fffec19074880001b2f558c80002672c510800000000000,
  0x800033dfc17a7fffde1398607ffffed625287ffff7b739fa8000339634747ffffd9ccd24800010caf6aa7fffe76f093280000c07d52c80000477fe007ffff73097b47fffdb87c29880000fbd42e8800000000000,
  0x8000204f4dbc7ffffdd550b07ffff70f5db07fffe52bd6207ffffeb23fa47fffeb84ada080000ad167b47ffffcc49b687ffff341e1b480001e3cd0807ffff21f777c7ffffe80c6647ffffe84a46c7ffff6d8fc68800000000000,
  0x80003d24b5e47fffece0ae1c7ffff95aa50880000a39ae5c80002a13523c80000e671880800039788f487ffffed3780080000bff4d7c80000405e1c87fffc110454080000590292080001572617c7fffe9f4cce0800010f56530800000000000,
  0x800050e3eeb480000f34c11c80000babc208800006c66e707ffff1d6e7107fffdb74902c800007b87fc880001ce39538800010a785a480001a0b50507fffc98a8de48000114db5d87fffc9415c087fffe3c047907fffec7422cc7ffff57f0414800000000000,
  0x80002472ab207fffddf396e07fffe379d9907ffff79188207ffff7c6e8c080000ab20f507ffff4b00ca07ffff8f236907fffd5ff83007fffef944d807fffef7b3d70800019909440800012a7e3c080000df7bb707ffff9b7d48080001b8fdbc07ffff6c4ea90800000000000,
  0x800033ef7c7e7fffeb43613080002f7cf158800003ca610c80000d5d4df88000030ff97a7fffdd1a71647ffff8e06b487ffffd2bdc9280001a0f9a948000027cbe347ffffa4de4267fffe049db927ffff0b789647fffdbaffcd88000083757987ffff845cfcc7fffcd82d6f8800000000000,
  0x8000487faa4280000b54202680000f599d907fffdbd17bc87fffef91f88c800009de7a107ffff2edda727fffe7c628c08000237669787ffff643596a7fffef664f587fffe977b5987fffd91ae10a80001f07cb6e7fffd984e118800009dccbb4800031019dcc800016395b647fffb9014a08800000000000,
  0x80000bc8c3567fffeecd88227ffffb3f57d67ffff70b1050800009170738800009ebd5cc7ffffd3efb5080000e3a95767fffff6ed9948000020457d08000030f2cca80001678d9b880000217e01c800012f49c9e7ffff45384fa8000072f26507ffffd2197d47ffff7daa6287fffed1aa354800014c358d8800000000000,
  0x80005c79f78e80000fa8b4228000041fb7e27ffff18ff2b27ffff527cd407fffe6d50adc80002da4ed3c7fffe2fcebc08000211b318a7fffedf65a8880004160e784800000fccffe800058a13b9c7fffe96f5560800006bc53228000100c3be67fffbbbd475480002427c60c8000242548e87fffd7bbae208000126ad348800000000000,
  0x80004973b13e7fffdb9abe06800007b74c9a7fffcdd6a406800017d4e9567fffe27e76f080003fcfa80c80000fa483848000052975b47ffff7292e0a80000ac8977c7fffe46e61d4800009656dfa800005bba974800020a6406c80001f5bd5567fffcffa548280001a3ee4147fffd60bed487fffdcdb07907ffff4a53558800016f827d0800000000000,
  0x8000a5195b7480000ad8a4487fffa9c267b07ffff56997187fffe89c34687fffd197232c80002a0ba3707fffe7b99cb07fffc2d6ab9c8000094832107fffe08121ec80003f177b9c7fffb21917208000034a91507fff7a39bd9c80000e9e3cb88000013d4e0c800016dcf4988000634cc75c80000076031c7fffc13f6c8c80003cce9e34800021f661e8800000000000,
  0x80010fd99ea8800022e8b5748000834ab2f87fffb3938e188000175a9da87fffa2cdb2a480002d0cb8b47fffc969aa508000802d67208000073598b480001d6f8420800002eed38480000b4a72587fffacd88ac8800011454f348000019d4df88000383eaaec800046ed86b87fff9b3cb57480005c288fc87fffa3dae58c7fffadfac8647fffe2455240800028af2984800000000000,
  0x8000806811ec80003e7b26987fffa8ac02ec80002cb9b7248000121f53fc800001fc2ec07ffff444cdd880003c2421147fffcd6f7f40800040963e908000284800507ffffaf583a88000151b403c7fffd5d0e8b48000174cc9c08000022248cc80005231e60c80000eefdb44800005f1c2887fffd4966f807fffc2195b7c7fffe48a934480000f2b0e9c7fffe14eb7007fffe1a595f8800000000000,
  0x80009abd71a47fffaf6bdea87fff82b3e35c800051709d687fffc4f999d07fffe05add547fffe3ba77688000411d66387fffd6a218f88000322c7e707fffa91650787fffd5b6e2407ffffe1d9cf47fffd1c6ccf080001e336fa0800019af74207ffff79839287fff9a0734e07ffff3215f387fffd14284748000458fd6cc7ffff961c6a0800026d8409480001c75461c8000436ce9f87fffde7ceb98800000000000,
  0x80004c916c4c7ffff4fca4d07fffcaa378e07fffdba99204800016fd2fe07fffded200d080001cb204f080000c7357507fffed50f8f07fffdd803f788000191c56b07fffe7e5f15c7ffff2fa4cf07ffff5041b7080001d171e0880000afb3d387fffe14437f48000001a466c80000092a8e87fffe791e61080000968ca3c80001281669c800022114278800016a564287fffe6d2e9d87ffff92d9a0080002323bc24800000000000,
  0x80002bdfcee48000174b66108000255eed987fffcc8cfc247fffe7c19a0c8000353acb607fffeb58a0a87fffdf267d147ffff56fbd7080000afbdb3c7ffff33386a080001a2605407fffec07cd7c7fffdd2c95d0800010cf67cc7ffff3255c9080000eff4e7c7fffd2374d947ffffd8731787fffc4f823247ffff83e6aec7fffecc3c534800015419614800028c20414800006fe790c7ffff2aad1c480001b9633b47ffffc1931a8800000000000,
  0x800039797aa87fffe0ac70488000040efe887fffa82eceb480002e411a9080003eca32047fffc8f22fd0800021652c9480001ecb3864800012ffa6787fffd5f9e4c480000f886f647fffe1d14120800028f98af080001e6b90247ffff9ac8d2c80001e74acf87fffeda0ded480000482b1008000029939a080004835a23080000c77ca3880001fce57187fffd57e4d747ffffcd982a87ffff2cf07e47ffff433f1e87fffd015baa4800022f4a4b0800000000000,
  0x8000965c6a6080002f6f2e3c7fffbd7234247fffc40f2dcc7fffb75e18e8800078abfad880003b39ebe47fffa650e764800035fffb60800020c479f0800004ef26547fffea5374cc80002d72d0247fffcd315c1080003b58c590800048693fe87fffe524cb447ffffc8d70407ffff2a8834c8000342ac8b880000c7f3020800055049ea880000be2d9fc80000d68a5247fffe4a25e9c7fffa460db107fffe8fe51208000157a26cc7fffe81212647fffef00e5f4800000000000,
  0x80002e28b6f0800036eacc747ffffd6e77847fffed98fbbc7fffcc62b67880000705aa40800021e6d5f480001a97d8487ffff306bf1c80001bcdbb207ffff270b46c7ffff8e3b6f0800003cd703480000f2f7c607fffeb7c0cb080000fe1a45080001bb65844800000847c307fffdee8d24c80000cb67e80800018fd5db8800008a22d947ffffd8f5e1c80000f5266ac7ffffbcf035c8000001426387fffda864f747ffff57255ec8000120476788000095852f47ffff3f9b440800000000000,
  0x800078d540427fffede061dc7fffcddac9e87fffd74849dc800010e58d9c80000fb1288c80004ea713b47fffcb0ed02c7fff5fe82e087fffdf38ec547fffaed620a2800025c4e82e7ffff14de4b28000494c50267ffff09255ae800027825b707fffb7e496bc7ffff25ea7b47ffff506940c7ffff7c29f667fffec1ddaf88000377fbb047ffff07e36667ffffbe4c4047fffd87d9d807fffd51096aa8000320b3d1e7fffd24e891c8000254564a4800037e5db088000116dd1147fffcd9806cc800000000000,
  0x8000609be28480004cfe77947ffffdcd541c80000927d3e87fffed2cf7ec800000eac1888000100a1ef480001f00df847ffffdcb37447fff798f23447fffc2b270bc7fffc04f9d8080003d509a9c7ffff765dff080003135cb587ffff9c4df0480000b3d36507fffd24bcf3c80001c27dc747fffedd9d05c7ffffba833147ffff8991c7c80003251c2fc800000feb5fc80001df473447fffd759e3e07fffdac10394800038a23fd07fffaaf2e0448000285ec700800038010cd0800007c2cee47fffdb11fd7c800000000000,
  0x80004a74de6080001dd343d4800033cf5aa4800010c4ee607fffe11a28ac7fffd1439298800012ddb8b87ffff193e95880005d3bb4107fffd097c2307fffa479d88c800022ebdb6c7fffddbdce707ffff874f9147fffed3d48cc800020f347387fffdfac4d708000198c82207fffc263de347ffff8e2afc87ffffa29fdc47fffd95a11c880001bc91c8880001f69601c7ffffd2e17107fffccf303d07ffffe6ec3987fffdfa004b08000313a07707fffe81c40e0800026c70f6880001c912520800023a52f1c800000da4988800000000000,
  0x80007685e3be7fffc57ef9f47fffe90ab5447fffdd7794d27fffee5fd55c7fffe7bc3aa8800016cab30c8000144c04e480001cdddb787fffb762f3447ffff242eda480005caaf0d07ffffc5f35c0800019730e4a7fffeb1010b280000e31a74e7fffea1927f6800017f1caa67ffff405f340800037dd8dbc7ffffeb17f3480001daeb098800004086a86800000a655007fffbc51e50480000b6d5e827ffffe2d60547ffff7fce4a8800016689bde7fffe45f9eaa80003613a0cc7fffd1de30ac7fffe0b7f6c87ffff1934ea07ffffa6c0b60800000000000,
  0x80007d58cbe87fffc3448e0c800048c9058080002168bc3c8000599c74947fffef851f6c7fffaa0124847fffb950f5c8800028e0633080000497ef6880007d561ecc7fffb94cb4507fff794f612c8000345b36c87fffbac7d08c7fffec5dc2147fffe5f9fef88000422c1cb47fffe3b0c52480003318cf407fffaec130087fffc8ec2c848000041ba0dc7fffedb5fff07ffffeb3181c80000f6ffa887fffed09e0607fffb6cd4e307fffef235f007fffcf02c3788000332b9f84800004abea98800026b99dec80001bb5d6d880002f02f98c7fffdae045a0800000000000,
  0x8000aa397e007fff9e3019cc80005e5922c87fffb38a85347fffa6e937947fff8800d08080000d416d448000217e590c800021c1b04c7fffffa638547fffefea4e447fffa407a95880002cc878308000c8fa2cd080002686eab880005b212c2c7fffb98ab46880000c1066547fffc2fa7bb880002b29ae587fffddcee5308000677abc047ffffc42a7b080001ce6ff387ffffe0f243480000af9bd1c7fffa3f8a0548000100e6a747fffed0754e080001ca36ed480002904f6007fffc02508e880004a0f93787fffb38cc3087fffbccce96c7ffffabb0c3080000570f75c800000000000,
  0x8000650e207a7ffffdd17dd87ffff50b202c7fffb4c72c76800019686aa47ffff5716a407fffd74ee0ea8000303ea1a480004fae61987ffffffa2f547fffe080f6407fffc8f9f9688000105d196080003bd648688000118535b8800006169bd08000218ddb767ffff81fe8a27ffff6c0d81e7ffff128f7a6800002a9925a7fffeb5d0aa08000059b503080001b99e6a07fffecfd9c807fffebca08a680001174016880002169bb80800005e6ec2a8000030c485880001ab9926c7ffffca8d70280000260aa027fffcfa701c88000096c736c800007ea353c80000c3874d080000c6e8c20800000000000,
  0x800025f7aa1e7fffead7fd72800036d226147ffffd8b1e5c8000282513ea7fffed06909c7fffe0d19a687fffebc3722e7ffffba0aa407fffeb50a3a47ffffa933f4c80001501453c7ffff9929cb07ffff4a064f0800000047564800034ca927c8000199d32508000131c43867fffd0d08c867ffffa1fcc3e7fffff224db280001835ec128000026de60080001e38559c7fffe37abd088000178e134c7ffffb205ab67ffff7f8b1a47fffcd833d447ffffd33208a7fffe0093104800005bfc8207ffffcea93367fffea87793e80002c4f94d47fffe0a863d87fffea066b5880000b4fbab47fffe8826a30800000000000,
  0x8000407799307ffffe3076507fffe096625c7fffbd190a2480004e0ab4947fffea6fe5d48000229d22dc80002859fe788000470df56c7fffe3adfd987fffbfa4d9307fffd3f958648000201320fc80001daf65dc8000468e5bec7fffca96cfb07fff95a79dcc80001a14f5907fffc45d3ae8800002edf69c7ffff219e82c80002c3005447fffec819df480002a22df907fffca03659c7fffdccc0f147ffffb2a544c7ffffe272fd47ffffc68374080000153842c7ffff459eedc7fffd934f5a07fffe285493c7fffdea99b80800029d4d314800000921e3080001ad91c5c80000ea420a480001eab42dc7fffdf74f17c800000000000,
  0x8000142c5532800016316644800001012f767fffefa3339a7fffdf43c55480002233ce407ffffd4b324e80001544c74c800018f1db2c800028673df2800000f635f47fffea187da47fffeb7c695080000bbe2c147ffffa36f76880002057cac07fffedda69d47fffcfc459987ffff5a71b747fffe5b07112800000cc19527ffff7924be280002240ee4e80000194fc3e80000910f8f07fffeaa69db87ffff831ca448000090798707ffff512466e7ffff85b0ea080000dbf48807ffffbb20d3a7ffff3e18d7c7ffff5fad9387fffec07bf4280001114bf2e7ffff2e2d064800007a9c378800018b0950480000982ea047fffe5401b18800000000000,
  0x800012e97192800008921ca68000086217348000061df1127fffe5e131ae7ffff7a91c60800009df8b0c80000c8ec55e8000002cb4ac7ffffde1e094800018713ee67ffffa33b0747fffeff0b2c880000014c1a48000025b0d0c8000008057ac800002b2c2147fffee333bec7ffffac9d5a87ffff634fa847ffffb5de58e7ffffe2960f28000002434fe80000a8750a28000046bf9e2800008d96a907ffffeb6bfec7ffff82b5274800001c9aa0c7ffffd3656527ffff5cbf2b88000067ec8b47ffffa3c938a800000aa19247ffffb2d3b6880000042058e7ffff7fdd862800009459e3c7ffff6a33f0c8000044094507ffffd24c1b47ffff31c88bc800000000000,
  0x80002fd372fa7ffff5fc6a727fffeed9f2167fffe327245c800004b8776e7ffff4dd844e80003558f2987fffbfd5412c800031a520427fffd7d72ae87ffffd732dcc7fffd41fe2267ffffbf39cb480001b11ed6480001f81857c7ffffaf6c880800015c89e8c7fffbceabb9c800016997ce48000370b5adc7fffef414e74800017f65cc280000cf5a08e80000cf7aa2e7fffdaec82da8000084c8dba7fffed5b7f408000259a54ac80001a78d8807ffffe74396c80000aaf63e2800009ea7d687fffe1a61e0480000d65197e80001c4dedbc7ffffd0380a4800013408c427ffff4aa1c6a800002ff32047ffff324c6a47fffead217307fffeebfb70880001615e7cc800000000000,
  0x80007d13d9ba800025dc190280000206b5427fffeda12f7a7fffef431ed880003207afc67fffcb1ad11680006430ded47fffcf63699c800051b17d027fffb1cab1447fffcb0ec9cc7fffc6828e667fffd8ae05807fffe853e83c80002162b6148000108af02880001ed6ac887fffaaa73a8c80001654c6e08000685b5eac8000090c103080001f4b0a2a7fffdfc45a3680000b6490ae7fffdd83b8aa8000234484a67ffff6b3a0a080003fb8ed607fffdcd2301c80001b93413c80002b76cb767fffe01074247fffa85468307ffffb35c3028000098d3450800004fd94f480001669f2927fffc781002680004fe24e187fffd2cad4507fffca900b147fffe924ec347ffffd4d4578800000000000,
  0x80008442aa508000126c617c7fffd484e50480000fb1df8c80000dc12fcc80000cd2ada88000210310587fffe618b934800013583b70800038705b388000083d29e88000160bb65c7fffbdb98ed07ffffea1a7e47ffff7a811b07fffa3dd101c7fffdda53d30800021fcc95c7ffff09b2b1080003a6c14a07fffbf9f5628800025ec09f48000523054b08000043591187fffb7f1aac87ffff9ee374480000f814f147ffff39908dc80000f5388d07ffff06d48607fffbe0c20ec80002b5361a87ffff4bf7f9480000141f5187fffde0c55d07ffff3ece4787fffaed43a8880001cba765c800003b17f487fffec7d5efc80005cce94287ffff0806da87fffec1d860880000ecc3034800005e59280800000000000,
  0x80005c5d9de07ffff4a2265c8000484f88a0800029d4ed407ffff702173c7fffe1e08d447ffff6f5f69480000d3249dc7fffe2a37ccc80003a7d2a587fffd54c0a6c80002d5de7d87fffd1721ec87fffdb125f1c7fffcaa753d47fffd67f40b87fffe3cff7c880001b96f5fc80000e40376080003d6a9c1c7fffc731ad2c7fffef47eee880003efece9c80002ca7edb4800013b50e607ffffbc74a508000111fb5947fffc32b86107fffef446ce08000070a96c08000186c8b507ffff25468d87ffff9bd40408000211f252080000f78ac007fffbb9abf1880000497013c7fffff4fca487fffffb81c2080001f130a607fffecf5bbc880004241f7e87ffff91f2f5c7fffc1a9c56c7ffff35d6954800035c037cc800000000000,
  0x800025d1e6b0800013941f007fffee0856047ffff89cd87480000045ba687ffff4e921247ffffae652d880000dd9c0b87fffe8a983408000026b74b47fffd43f468880000c158b987fffe283eb80800005ab5e9c800012e8f0c080000aa3eefc7fffe968a19c7ffff1558b448000066b18d87ffffe7d72c480001f7bfe788000022809247ffff7ee1b987fffcde1ceac7ffffbfa70347fffe56f1ba48000246c5e18800005d2a2087ffff805d9b07fffe5fae4508000059c6a307fffe16e67b4800000f73d987ffff2feef9080001b38f96c7ffffe1cc87c80000c2704cc7ffffc5ab6208000167310387ffffb0bfc348000011aae9080000e14e3607ffff8b332d08000236a6614800001a38b587ffff1ebc74c80002222feb0800000000000,
  0x800028aebfea800010bff2c47ffff214f9687fffe6e484987fffd8987a16800002f5007e7fffe9571c327ffffbb6aaa27ffff42e31d47fffe753ec4e80002d6fcb4e7fffeb1bd0e47ffffae697487fffdb7a9006800013a156cc800012ffd9d07ffff245d29680001414c3f880001f07e1447ffffdc755307ffff3855b687ffff3e005e480000b9bea108000143eeec07fffeaa98c307ffffade03d47ffffdb0af96800013240daa7fffff3219067ffffc43dd467ffff229c9b27ffff13016a07ffff1083848800019ce2b9c7ffff871000c7ffffa4d1dda80001113929c80001872c4c080000884fbb280000956c68080000737665c7ffffc480ae680001557424a7fffd9506e6880001969b61480000f74cea88000004724b8800015a7f2f4800000000000,
  0x8000cc7812fc80000fa58d6c7ffff5ac52e47fffd7067b1c800011fd06307fff9ea8fc607fffe05d92a080000dec59507ffff3a7646c7fffd6bff8247fffd72d293c800042066cec7fffdf9494987ffff365ce247fffbd3ce88880002cf062b87fffd944d0447ffff6b3b17880003006fc4880003030107880000fa54e2c7fffd23f23387fffcfea3aa88000192e80047ffff2acb53880001ecc638c80000876daf080002acd08fc800006f1f4e0800007d6426c7fffe023b6047fffde3e6f0c7ffff7b8e2307ffff10f83688000274967507fffdf7d2aac7fffdb03d69c800025ba802080004e4cb3708000044129e480000895906080002437aad08000205048107ffff3a5f1087fffeb7cfd4080000713cdec8000061565147ffff61ddc4080003e608c10800000000000]
def pp : Array ℕ := #[
  0x0,
  0x6435210,
  0x2215430,
  0x6405213,
  0xd425130,
  0x9315240,
  0x13514230,
  0xd504231,
  0xd425310,
  0x9315420,
  0x13514320,
  0xd504321,
  0xe514320,
  0xc514320,
  0x14514320,
  0xe504321,
  0xa435210,
  0x3415320,
  0x11514320,
  0xa405213,
  0x19534012,
  0x19534102,
  0x13345102,
  0x13325104,
  0xa214350,
  0x1c513240,
  0x20345210,
  0xd123540,
  0x1f524130,
  0xe312450,
  0x18513240,
  0xe345120,
  0xa235140,
  0x1c524130,
  0x1f254310,
  0x24453210,
  0x1f245013,
  0xa214530,
  0x1c513420,
  0xe312540,
  0x18513420,
  0xe345210,
  0xa235410,
  0x1c524310,
  0x1f245103,
  0x15354210,
  0x1b354102,
  0x4435210,
  0x7425103,
  0x14325104]
def pool0 : List Key := [(0,0,true), (0,0,false), (0,1,false)]
def amount0 : ℤ × ℕ := (-0xf16d8ce6800008a135eb880000014606ff3a0000000000000000000069b4c8d1ffffff88d686fbfffffef3aee37efffff5336de2be00002a1bf524650000012f3bc8400000069ce018360000000000000000000c7197d0620000071b8cf0dc00000226e8ea850000000000000000000b454a45acfffffffffffffffffffb15c0ad5efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfe746a0efffff94d76c15cfffffc6c40febb000000c3f136e27fffff410c5521fffffffffffffffffffb8335f5920000018c24340f80000e3446169b000005bef83bf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffacabf1dee000003c627f86700000e54f2e2f800000bbd9618f9fffffffffffffffffffffffffffffffffa7b1c5d54fffffb62c9f5a3fffffe33b5b74efffffa469551990000352fdaafc70000018406868c0000104015e5f900001389add6b9000001ad0ad9c90000069f6cc5c0000003be46b17900000000000000000000000000000000026846ae6cfffff3021054e900000a79eff67c00001791442e83000008c9f17c5affffff6ebf380a00000000000000000000000000000000023ad3d8be0000046dd55781fffffb79d94ab4fffff5f02251570000043e33ffaf000002f7dfdef8000002bf779e15000008a79a1a91000001fd122f33fffffffffffffffffffffffffffffffffffffffffffffffdaa50edb4fffff23cc13628fffff77de57759fffff735ae0911ffffe4ebc00f90ffffeedfae201400001d64c492e10000000000000000000000000000000002a7dc2860000001fa1f44deffffce7484ec16ffffc61023ab9dfffff5f0f4ffcf00000417b47630000001f898c163fffffffffffffffffffffffffffffffff8835de78cfffffa67bcdf680000017a6d9daefffff521a83049fffff5ea6598c4ffffffffffffffffffffffffffffffffffffffffffffffff88b052440000190ad26515ffffffffffffffffffe9a080a8b0fffffefaa8d72bffffff700383befffff225263a7d000002a0cf539fffffe8dae9500280000000000000000000000000000000019fe44288ffffe87027558f0000128ec0503dfffff9c10f553900000f80943f6c0000106c01917bfffff0ef7b2332ffffd3226486f7ffffd86911ac7900000000000000000000000000000000050b92b2cf00000e992147230000101ca4ef8fffffffffffffffffffcd2db719820000257b65e99effffec275f524efffff61a1d8c93fffffffab2135e000014c0cdfb3efffffffffffffffffffffffffffffffffffffffffffffffead7d92eb0000006fd623b0fffffd0cdec2857ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8b16065cdffffdfc1e38b18000023491aaa62fffff81478ae2bfffff02240b9ea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000815ec67fffffdb0492d47fffffdc88af27ffffffb60925a900000082b9dfd6fffff8de85024b0000016c124e70000001026b8706ffffffffffffffffffffffffffffffffffffffffffffffff462b4707fffffffffffffffffff7038b6f9b0000103f828ac2000014bb6edb330000000000000000000000000000000000000000000000000000000000000000000000000009639b5a68fffffffffffffffffffffffffffffffffe8ed235d5000009e28b9fb5000006e694d5bf000013464457c50000211b86f9a10000167ab801a200002013a6842b00000585c3bb93fffff6fcb103e30000144e585ef1000000fba364dffffffffffffffffffffffffffffffffffffffffffffffff4a2e9ccdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff15cc965bc00000a4c4be877ffffeae08cab67fffffdb19c28c0ffffff37c76af7000013f9e03a1200002f6a0ed5e2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b874acaffffffe886b686d0000008135c3837fffff472e0494fffffd888afac0fffffed4ed5c1f00001d7fd5aa5800000f5a048f1a000000000000000000000000000000000000000000000004efaec02afffffe6edf4c2700000da16b137bffffffe0c7f8bdfffff2d07377ee00001c23816b95fffff7dc14fe22000001aed1e5d0000004c1cacb9f000020d8131694000006cde768bf00000000000000000008d5e9859800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c59cd59f0000000000000000000002c35e5cb000001d6ee100cfffffff9f8ca8dffffffc76ad62afffff5e5910280ffffe31c03d716000005d7c19675000000a029fb3cffffff391a1e96fffffff9776bc78000050732fd90fffff87d96eec600000036415be5ffffe8c99a7ebe0000054814470bffffdf47e814d9fffffffffffffffffffa72d1b144ffffd5f021a538fffff0cc5e10da0000006d9c06da00000000000000000000000000000000000000000000001f635a76500000000666cd680000043ea5fc1f00000000000000000005f397f8f1fffffe886b686cfffff6d8a20120ffffc9a1bf1d1effffe7f218193fffffffffffffffffffef8ef61eb6ffffee5c84e1b00000006b265d34fffffc18e32e40fffff1ce37ae75fffffffffffffffffffc705a89a9ffffeb5eb89e76ffffede1b3356900000000000000000015e39b482d000009995753d30000184f411a7100001f75f53a6300001058930371000026b7151dfdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff249c0606dffffffffffffffffffffffffffffffffffb09c5c8a8000121c7bdcf500000d49b94618fffffdbd02d2aa000011304fef1600000af6357bfcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe8ed235d4fffffffffffffffffff5037feee9000000000000000000000666cd67fffff28aece8acfffffffffffffffffff9fbfb9824fffffffffffffffffff1875af18cffffe5769d9a18ffffff216a6844fffff0d2f03317fffff66543d5b50000362944cb01000002706d9a7400000aa99235398000061843e78d7ffffa4cb125c2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe83374df00000345772551fffffc8397401c000003948fc029ffffec50f43a7ffffff717d282ac000020246d6403000000a37c53fefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0e653bb800009c900d5a1000007f6b6531e000002ddff25bd000009e34668d4000006155ba5c7fffffffffffffffffff9dd77910bfffffaa3f669a700000000000000000000000000000,586354783249560)

def pool1 : List Key := [(0,2,true), (0,2,false), (0,3,true), (0,3,false)]
def amount1 : ℤ × ℕ := (-0x1aa6d14847000028d481cdd50000036016a5d900000000000000000000000000000000000000000000000b667b8a9c000050dc16d6b1000000000000000000209f3699efffffeb0a7935f70000335e75b6d47fffedddb445827ffff32354a88980000000000000000000000000000000209dcf185a80002d899561ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001269facd7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8fc422f5fffff076e75afa000000000000000000000000000000000091704fe47ffffffffffffffffffffffffffffffffb8cd49f960000089667354c00003205b34a63000014f6a4eed3fffffffffffffffffff68c1f2a890000120a3fcad9000045da15c6ca00001a57c787b97fffde50395c0d00000c1a7cb702fffff6f4f0b105000053bc2896e6ffff94527b009280000e05b10b4b00000000000000000011759159407fffffffffffffffffff27039ec0ffffedf8039693ffffc57f4a0a0bfffffca3e66ab3fffff403b6ce53ffffe2510872b0ffffe4845295387ffffffffffffffffff919c587f5fffffffffffffffffff7e9b73f1980000848995ded00000064ccea26fffffffffffffffffff6fe943111ffffdcc5b9b9befffff822950213000000d39e1b04fffffffffffffffffffd1cb09d5c7ffffa0ed8d8a97ffff50a79f8487fffeb01e8e0fcffffecdc9932557ffff853eea2bdffffefcb85f31c7fffe1f8df3479800014f9672fb2ffffffffffffffffffffffffffffffffe7b051df02ffffeaa1ac3d4200000895e52e2a8000123b9b33098000152400415200000000000000000006b6cd3df7fffffffffffffffffff2752ee4b27fffe2906941fe7fffd20dc5137b7ffff927a36e1e8000074260debd8000084c9e81d3800000000000000000091f9c0d927ffffa39613ab8fffff2272a95a4fffff6e4372faa00000000000000000019f3590b47ffffffffffffffffffffffffffffffffede2b672be7fffffffffffffffffffffffffffffffdeb99f9912000000000000000000073bbc719f7ffffd839a118500003d6a4bef0200000ac5d5f81500000ccd53cf82800017df66931680001a63b6f5e3800050ebe8cdc98000338adf24b8ffffe575dd31247fffdac131f317fffffffffffffffffffd2190c31cfffffffffffffffffffffffffffffffffc2878478b000004b3cdf250000007f3f41b0b7ffff3e795eaa480002040453164800023b2a3d130000004d2bce3507fffe1a128ab06fffffff87b3752fffff0af74c659ffffe9de98ee1d0000000000000000001a7628d9150000019b64f27c8000004d64774e800005f8b59a8b80000054e93ffb800000000000000000294c9221237ffff6aa74bee77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffde181728d7fffe21b0f6fab0000042d76d72800000000000000000014bb7fb447fffffe38e44a3e8000027303ea730000062771c237ffffe7a5a74481000007ebd76a7bfffff3d461e2487fffbe96b47a6dffffd7e4dfe5eafffffffffffffffffffffffffffffffffda4c8933dfffffffffffffffffffe1d8fa7b600001ee22234370000049862378300003bd88ebddbfffffe3c38a28d00000a1f7b49dbfffff428a984c6ffffe6da8db6c87fffdb60d98bb3ffffdaa0f73cee000016ce86eefc00000f20e154e700002262b87f70fffff90155244800000458bddd047fffffffffffffffffffffffffffffffebc7bd79cd80000ad3b1a1c000000b31be96b9ffffefece7c46fffffd58ce21d397fffe685f480207ffffffffffffffffff1636900a500000421e39d3cffffe04f273b3c7fff54c572c1c6fffffebbf5ec64fffffc1c3802f6fffff9388d5b3ffffff85f28f31e000000000000000000061c3f7b9d7fffed3ed33b30000012cd155cab7fffffffffffffffffcefd925ab600000fb44d99720000000000000000000000000000000000000000000000062771c238000004b1009272fffffe5dfd103d7fffffffffffffffffffdb7a7fcb800004c1c54f270000054dad78a5ffffec0a6dcf7000000394238dceffffffee8c69140000028bb86a237ffff2b9c00a857ffff20003340d7fffe0401b309bfffffb023ade0b7fffff74fb2d3700000654d2dca5fffff85651172380000e84429b8c0000057ae2fc6e000003513f0f0afffffe64ed18c280002b9fc603927fffeca4f76db2ffffe6d764bd44fffffcc246f27380000b176d63167fffc9e0ddbf0a7ffff99a0523c2ffffffa35463a9fffff9c67923217fffffffffffffffffffffffffffffffe3d0d904897fffed3b16a9477fffff272cd07400001036c8d45ffffffcfbbe17ecfffffe145eca09ffffccb900474980000098d6cc217fffffffffffffffffff66c9eb79000004258a0761ffffd482c88972ffffff38bcbc347ffffffffffffffffffe0db23bd87ffffffffffffffffffffffffffffffff68e5fd2867fffff69a2ba9600000000000000000027182df4d100003e0501ab930000089b583e1a80002222c2e603ffffff6746dfad0000220ba0e788fffff98c6fd659ffffffffffffffffffff3f84a053ffffd2b3640df00000279d19fbf2fffffffffffffffffff6ceeae0b7000000000000000000992536db87fffff2bddbcc8c7fffdf5ac2dd0b0000281629abfdffffd76a6e85297ffffe9bf6ee047fffc89e83bf5fffffd56ff774950000103da903f380003379188ad2000019d2b1284a00000064f61bd9fffff19a10233b000016d364c618800017c8fa4f23000004c2cf036000000f3c9fe61b000005dbe5af860000152be92d96ffffef260632a8ffffdd9cdd87817fffeac2992db000000000000000000001a3b84d16000017aaf452c980000bb1db059b80000233ba514affffab33367379ffffd618ac81d57fffd212fdd4f57fffe8d406d2cd7ffffffffffffffffffffffffffffffff119bfb801ffffffffffffffffffffffffffffffffbff10d07be00000424d50e52fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbb3070813ffffeb4c04ea51000022ae9163a3000000000000000000000000000000000122a8bd67fffff08994cbdbfffff93b52edda00000000000000000000000000000000040e58fd2880000000000000000003d5e650c4800004a5ecee66800035111aa11afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec236b49a0000173da7952e0000000000000000000000000000000000000000000000002ca365bd800000a85fe6427ffffffffffffffffffffffffffffffffd12823d5d000014d9314fe6fffff59a8d89d300000cedfcc6880000157dd0c90d7ffffa80d35dd8ffffffbd8b28c100003b4586e38a0000120868ffe800001240e160e3ffffffffffffffffffffffffffffffffff98cb6bcf00000087a001edfffff24096d0a280000bb799997a000005143d63dd800003e7d292710000000000000000000f799773427ffffffffffffffffffeeeda1a577ffffce0b1c51a000008b2406f34000000000000000000070196db30fffffeb2530a6e80000a15d5d174ffffffffffffffffffff1fbd4bfcfffffff57dd8b4fffffcd9198cf9000000bfc986577ffffffffffffffffffffffffffffffffffffffffffffff9e0926d947ffff329e761f600000000000000000048daf5e5b2000014cf271a1000000000000000000000000000000000000000000000000000000000000000000000000,993656762807952)

def pool2 : List Key := [(0,4,true), (0,4,false), (0,5,true), (0,5,false)]
def amount2 : ℤ × ℕ := (0xee2256f117ffff78450631b000004a0d137c2000000000000000000000000000000000000000000000001ec72ee4400002a0a460e118000000000000000001784a03290ffffff6c2794b9000009e9bfb968000003df5efb207ffffa34c0f95ffffffffffffffffffffffffffffffffff2826032befffff03d640acb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003609ec59efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe270b228d000005883b07b6ffffffffffffffffffffffffffffffffffd6b587c17fffffffffffffffffffffffffffffffecd773ea7dfffffd486019ed0000053c790fc100001001dc005d00000000000000000004f0bbb5f10000071fae4e9180001746b4de0600000bf0d2330bffffe63e869ad700000a8022f07b80000437da153f000051c7bbf556800085ea89cdef0000026664a1b200000000000000000009500a4fe600000000000000000000054bd32b0000024853ea80000024504e1a1bfffff555a1fbb7ffffedf1927ac78000110f8385f27fffb4c2c358ab000000000000000000016a69256d8000000000000000000296f8cf30ffffff1ebe227a7fffffdac6966d00000000000000000002755daec57fffc33f8a5689800019bbf9c103fffffdfd49be87ffffffffffffffffffff44c4b00d800000a2c2d509fffffdb82bfdfc7ffff51a4d7414ffffff09005e250000007be0d027fffffc9e0b90567fffd32737394e7fffce62b3bab9ffffffffffffffffffffffffffffffffd82adf3df3ffffe66f099f20ffffe82da318ceffffa48eb36959ffffe7d70e4c8ffffffffffffffffffffd4920721b0000000000000000000145df9c17ffffef9a2e0da57fffac38525c42ffffeafda6f4ba800004177532fd7ffff20c3004528000000000000000000993fbcfaefffffe8989601afffffcfcf0ae09fffff3d4c7ca010000000000000000001dcadeb98f7fffffffffffffffffffffffffffffffe8a8d0c5bb7fffffffffffffffffffffffffffffffd6a92a6febfffffffffffffffffff486b790557fffe7b704e541ffffd533bfa8b6fffffeb98b2aca800003373b49bf00001e13f718fb000006826388d3ffffbe1681cb650000012d6073f77fffdba5d471ccffffe9b498774d000000000000000000032149e43e000000000000000000000000000000001283487bd3fffffd4098a230ffffffdb59d5f27ffffd401f22858000030f5b853000000e456219437ffff7784fa694ffffe1f72773797fffffb8b68f757fffecd8f074c3ffffdc1e4a0328fffffffffffffffffff73f468e237ffff11eb694c2ffffff959d68ec00000ae22c06a6ffffffdce6d97680000000000000000000e9b5300b0000496fc117be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071d845517ffffe42bcae25dffffff761c7600800000000000000000004e6645c50000000b2402f38000050342ca7cfffffbd42c059e0000033446ca1e000006ef36493c8000339310e4f580006813454e26000005b5b1d444ffffffffffffffffffffffffffffffffe8e7115043fffffffffffffffffff52d5a47aefffff820c40a1c80000115fb61b4fffff2a3e2215d00000176a0be0dfffff2ffbf33f67ffffa7ed009fcffffe29aa7f4807fffd51e770c1affffd62de08ead800023dd4ceb278000082b827c5f00001338270c3000003274d3cfe100000288e60925000000000000000000000000000000000748ce8fc180001bb66f43dd7ffffdd042a7be00001ca60b0d87fffff73bf75080ffffe69401cc0dfffffffffffffffffffd94f52d360000151801a9bffffffca27c6c05800065b1a8f01ffffffbe7e82a5500000fa6b79b32000022dc3e479fffffeec74afc7800000000000000000001624dd3e6fffffe6ee9d6f17ffff9d97db507fffffffffffffffffff90d9504f200002590483dcb7ffffffffffffffffffffffffffffffffffffffffffffffbd42c059dfffffc495b0fe1fffff64865f839ffffffffffffffffffffbb655ca27ffffcfaa1d2f0000006ab035a407fffe80d1fb305fffffee87c1b3fffffffa0e7d044ffffffbf1f314980000a9156b7aa80000903d62ac97ffff9f8af4158fffffb24871b600000000dedc9af000006ad1b262a0000002393aa1ffffff69bdcaa8600001f8beb1ae37ffff28659a928fffff1e6a9ff3d000017ca7976798000685ecdfb2380002b7415d76a80000239b4da5f7fffeee6e696597fffcfcf88b36c000003ffa5994e00000062c02449fffffb5b458eda7fffffffffffffffffffffffffffffffff325c63defffffdb80c9fb97fffffae243017ffffff42501190fffffb102dc485ffffffc6895f9600000da84aef1500000a99d6036b7fffffffffffffffffffe2bf093f0000054ec511280000170e79283effffe35671e5a70000000000000000000034c841b88000000000000000000000000000000005b2cd61d38000032fa9268cfffffffffffffffffff88ce46437ffffde8f558da000000450199c770000041bc5087b00001e161d05bc00000f0b6a090d000001c7ee88f800000000000000000000907f3562ffffd6e93eefd8fffffb5af087e5ffffffffffffffffffcebc72f12a800000000000000000044c8e2ad97fffeb2c9cec2200002554e6947a800066e34f30b70000226f87981a000000746b616cffffcca39958ae7fffc97b8f4b1afffff73b85b055ffffedfd25c87affffe892babe8affffff839ef359fffffadbcc6c77000039c2331fb700000646b6a394000001d4ce10fe0000000a5b7aa700002adb9927f4800022c36ba314000042bd91757080000829012c33000022074bd3580000000000000000000093d1b7db8000226241cfa200000b3ff24921fffffe3bf01e6effffeae7568874ffffe7fcad5a90ffffe5b1f4d5177ffff220cc9798000000000000000000000000000000000cf7226392000000000000000000000000000000004b6bca970a00001a97ce516afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff59e2c4cc9fffffbc7112d38ffffff0089d673800000000000000000000000000000000b4af5d41dfffffe40e58c000000012ff2c10bffffffffffffffffffffffffffffffffe96c0031a6fffffffffffffffffffce71873a4fffff4d0debd9c7fffe493bd11b800000000000000000000000000000000000000000000000000000000000000000000000000002a853cbdfffff3bb9448c9fffffffffffffffffffffffffffffffffffffffffffffffffbeef1547fffff4a3e37f40000000000000000000000000000000000b884861900000d3296dee17ffffea3049fe10000023135602b800004f6bd6d74000008a11458ac800001c760ab24000038c347df56000017d4f6d49c00009ced522f210000000000000000000000000000000000885d180c0000004cb03d440000030549f920fffffa8bee9fb3800001aedd7186ffffef2fbce6da7ffffffffffffffffffe0c7f6e220000000000000000000026742e12800000e398e33d0000049d0ee508000000000000000000037f272f510000002ca57fc7800005585ab4d08000000000000000000094bfbb760000013201cd420000014e3036f80000002b87e25c80000000000000000000000000000000000000000000001064e63b70fffffe5f316b2d00000000000000000024f7bf486300000f054c7f6f00000000000000000000000000000000000000000000000000000000000000000000000,900440513319288)

def pool3 : List Key := [(0,6,true), (0,6,false), (0,7,true), (0,7,false), (0,8,true)]
def amount3 : ℤ × ℕ := (-0xe1fceaa9000015404930e57fffe6f9853344ffffe8f0a379b5000000000000000000000000000000000d523f3a1900000639f56472fffff5dc57e580000006c4a2a2ad80000b59bd731300000397603856000005240f883bffffea08c7917c000004ca3af3d27ffffa985ad6fa000008a9a27b01ffffc97b112ae5000000000000000000000000000000000000000000000000000000000000017e1a54cf00000197a80cdcfffffa8af4cfe6800001888f4dbe00000d0ba718a8fffff590b8af967fffefd64754e87fffffa4d6f94a0000056f95510f800008c5ecedd70000097dcc4a1d7ffff65c085375800005c0f09d6a00000000000000000017335230567ffffffffffffffffff9353106868000082b5bab94fffffadd44fee27fffecdb213f3effffec4374ef5a000002efc789a6fffffec9da869900000ea27aea92ffffd81e325ff70000006190dd420000100aef39420000002d35a49000000150a9e6b6ffffdb05d59e7efffff2c0001b67fffff10422e7fd7ffffb4b69ddcbffffff195025630000063985b9c5000010c588184000000d6834f9a60000042df582d10000000000000000002e3b113d5e7fffea900729f1ffffe87b3d0fe900000000000000000021003c923bfffffc739f482600000e550ddb40fffff3d4d56ea70000006e4e13817fffec9c75105c00001d77f4c15900001b51b8d96280001f0b82750500000ba4bda64e80000000000000000003ca00b97c000001f609b61b000002565b5d9c0000140249fff0fffffe1596351b8000000000000000000d3d414b9000000830f7578bfffffffffffffffffffffffffffffffffb758e77a100001a7c531f5f00000d842fefef800003839f9864fffff450581002fffffffffffffffffffd75a2bdc2000008f3f2ce3080000b3048f9cd00000a8b5b6376000000d3fba8c900000a7d06a9cefffff64fc42221000000d62156b50000000000000000000000000000000000000000000000024be664ad000000000000000000040301d4bafffff9ee5437ed7fffff2ea25680ffffffffffffffffffffffffffffffffff2457d9ccfffffffffffffffffffffffffffffffff44334151b000000000000000000010a7c8f6700000f713e8a1d0000000000000000000b8f8b55b80000342f882b247fffe5aaf54ec2000014b49db760ffffaf91e522a1fffff9ff0360dc0000003050112200000078bcdd3300000d34a9de7400000000000000000018ad82d548000006fd33ac0f000000000000000000000000000000000246499d95fffff9c287708afffffe68998a1b0000082ea1ba71fffff9d4892b1000001b9afb49f4ffffdd0678d4cc800028355ca235000007b8ff6fe4fffffffffffffffffff98065eeb6fffffffffffffffffff83f01da020000000000000000000a8ce847e2800005a01deb8a0000082bad54370000069b555f9bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0384733d300000814666d45000012d2ccf36a0000020ef61d2500000085defc03000004790f36197fffff16b876af7ffff3f974735cfffff55ec722937ffff94e37e581ffffdd27a34cd70000129920d3b37fffe79f571e227fffff09e95b647fffc2d579b7cbffffff7e6c614cffffffb81ff3e7fffffc67aa9a03fffffffffffffffffff804edda04000009718a0fe20000086575ec41ffffd61320bddf000000000000000000060f4c5b537ffff7f5c134c200001373352e5000000314c9d23500001e85320fd5800018fb6186327ffff54b645f9c00000219d2785280000c6df7c6b300000adaf6f3ecffffde1b2664bcfffffe8f2542b50000151abaebbe7ffff259daad61ffffecf62445ed80000beea054007fffdb6aa0c5ac00000ffcdbb9fd0000002fcdf6750000034778cb1f00001402b65f0a000007a8d17ca10000020bbe9f4f000019797e993600004645c22647ffffdebe1238c00000016c883dd000000add96d553000002199445e7800005a78bd2a7000006b035d73d000008e25cf3bd00001b94b3f432000001ce45b32ffffff48a6a442cfffffffffffffffffff807617e48000002f5965246fffffb0d533a79fffffa6bbf54f900002f086624cc000012cfbd09caffffffffffffffffffffffffffffffffffffffffffffffee8d9dfc15fffff58cb4cc94000016556526bafffffffffffffffffffda1c6d4c18000107f6e392bfffffd038a1481ffffb6cb3f481a00001b63024cc200000ac52e1d90000003ae827481ffffe450372f27fffff79fac99f6fffffdbe806ed4000005122b5944000000728286b1fffff97110af77fffffd68ba6f60fffffb24e1e616fffff58991bfd2fffff6a86acc1c00000ac781923ffffff57637d453ffffa0a9b5e55c00000bda51a59c00000000000000000008e6061c9200000e9047f221fffffffffffffffffffe5e8c42ebffffec67c72c5dfffffffffffffffffffa0f2b1e1e7ffff171eac4590000000000000000000b386401b87ffffa69be3760000018dace89508000007797416bfffff0f45607dffffff999bddbd9fffffea7829d8ffffff795cb27fcfffff8330a3f077fffe2c8c36d42800006018ce0797fffff9ce46bed800001528a4ff0fffffefcc895f28000062da5f3d1ffffff5f63d63fffffed70c5e62a80000054bfd63e8000018f19096cfffffffffffffffffff745d367d20000112456d5ff0000050a066d8700000000000000000001705eb4618000000000000000000c3a6582d600001a0b8ad8b1fffff605b3b1f9000006a9165af400001a4521aec380000360750f7f800022f59b546affffb771a13e887fffeec951dcdbfffff04e74061500002fbb11f587000009c83fa315ffffc850acfe4effffd9ac22972affffdb6e007979ffffffe0fca6feffffffffffffffffffea6c68526bfffff21a8df38f800001f2889b700000000000000000002944334852fffff8a3ad43b67fffe13e43f91affffed2dc41cdeffffd6ba9d7d66ffffed60efc80effffedcaa36a2e7fffedc91db12affffead427baf97fffea80fb6e4fffffd403fa6994ffffffd43125a100001a343a776affffe0bc1fe052ffffea583449860000249a9c486fffffffffffffffffffed36c606b4ffffe95f7eed3900000a4ae77a1e80000190ab3b7b00000d76fc803bffffe50e3c4568fffffffffffffffffffffffffffffffffffffffffffffffabe3782effffff2243264327fffebefa79e43000008d7578985ffffffffffffffffffe26ed8342efffffa45c64ae4000031c46fa7bdfffff980f3f224ffffed5a53d04bffffeff37c370500000dfc567f54000009c4e543240000088b9edf8500000aa0a46e1b000000000000000000000000000000000d32a1cb5e00000000000000000000000000000000000000000000000000000000000004cadee48dffffffffffffffffffff99a11ef4fffffffffffffffffffeef77b16800000980cbeec5ffffff565fa7e5000000000000000000091bd75f91fffff3c5e04d3bffffe835c34050ffffccb07f225c000012dae48a0c7ffffa2f9148d500000074d4685a00000000000000000000000000000000006230a6d50000000000000000000000000000000000b63789eefffff648b8bffbffffeb3eea6e61000009ada9c11efffffcd188feedfffffd5ff3e71bffffffffffffffffffffffffffffffffff5e737b540000003290babfffffff68e7986300000000000000000000ca022b6a7fffff6370860ffffffaee92f83affffec6d2845950000014bec8efafffffe5c36424efffffecfcc64770000000000000000000985ae365e7ffffff3080fa17fffffffffffffffffe80fe18d25fffff0bafeeb8a00000000000000000001c004cf3c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,814996975565072)

def pool4 : List Key := [(0,8,false), (0,9,true), (0,9,false), (1,2,false)]
def amount4 : ℤ × ℕ := (0x116163e6b2ffffee3703c54000000772c2411bffffcbbeaca5a67ffff5e3be8a54fffff307272eb3fffff6f2c2072bfffffeffc3a528ffff8cfc624552fffff9d5270360ffffe9c371a968ffffee2490d9a77ffffe1a73c3ec0000029a4d6fa07fffff288f09c0fffffe7494bcbb7ffffb651f351efffffad748073600000746c6b2a880000000000000000000000000000000000000000000000619273cb8000006c6858314000000b2f1cc5bfffffe92205d5bfffff6979145a7fffff9822f2533fffffe5c24e3e8000000000000000000007eddbe11fffffef8d0404f0000207a242634fffff86f516440000000000000000000000000000000000049cd02777fffffffffffffffffff6f241566ffffca8632156a7fffe1dbbef5ae00002392d9ec25ffffc12e5617170000049ac973b580000ffc108eb87fffd887b455b27fff68000b55368000023b09d937ffffe91c52931f7fffdc009dc675ffffecc83f6215ffffad74f215c07ffff21874d67c80003082bedb05800006feb53b4b0000126c4b62d7fffffd110f242cffffffcaef44658000306e64f40e00000b1166f5c800000000000000000018be82787200002f58905ba9000023b1a2d0757ffffffffffffffffffc0e48973b8000027820d9a0fffff40ffb6118fffff0d07663007ffffec145c1ff800007af19d8b30000280b9779fbffffeba140d427ffffd2b4ea81767ffff0721c754980000000000000000008d70ab710000006f4b9fbec000007547a3fc3fffff659f69ca47fffeed06b2000000000000000000000283a73387080000f6577c90e800000000000000000000000000000000608335c6080005e1105e75b80001fd2f928348000276302f32c80001403e53b0dffffffffffffffffffef24f18ed880000e0de3b176800006d2818877800010ab335d6d00002f624e58eb8000481e18f9bd80001371b321d180000205c01e9b7ffffffffffffffffffffffffffffffff06f01249f7ffffb3ce91c340000031a4b54180000016d5f5a077ffffae23048250000075736a4d0000000da00facc00000142455637fffff2a3da13630000040bdb8b27ffffffffffffffffffee6e4af0110000000000000000000d9721b37f80001474187f01fffffffffffffffffff614d95ec980002c9ec7a41f000010c2f35cf57ffff20dcef36bfffff3d5e93a05800014665bd5107ffffe9e4bb59f800000a478b574fffff4edb2643bfffffc1ca4a7fe7ffffce7d71807fffff78f0878d3fffff754ab7a887ffffcd69382567fffef926dcf6d7ffff58dc5d620fffff443a44bc27fffc6d90d3e760000082052f0d1800024e3ca140c7ffff97acf3eef000037529db4ee7fffff45eb5fab80000e43bf552c000013e0c9324780001075c970d0fffffd65d2bf0b7ffffe0f81973f7fffff4c1186537fffec9fc8bb3080000a1da5293e7ffff2cd6baeec000009b1f81930000000000000000000000000000000000000000000000000000000000000000000000000000029dcbb3c0000005a10280c0000000656b193fffffae7b500e70000000656b193ffffff9e7b6271ffffffe20d7c5800000000000000000000a731ac0b00000072351ffd8000018e612303fffff640d73ccdffffecf2e4cb84fffffb2bc4cafbffffb8f8b314278000004b368a4bffffe75411442000000064b22a5bffffffffffffffffffd2cb51798a7fffeb4f0eede47ffff91acb12ca7fffd1723269eaffffffffffffffffffff7316e44e7ffff55bf2c972ffffff9f0d2c207ffff0d3166df3fffff05f6b598c8000011ecfe01efffffcf616aa497fffd6d76563847fffef5bacf30affffbdcd07999d7ffff10546196cffffdb890624927fffd6e3e3fa9b7fffedb175ef9b000000f851b4eb00001cbec046de00000b13bae066000036c500986a7fffff200f6b287ffffc05649f33fffffff1d7ceeb80001428486488ffffffbe0921d4ffffe7079bc09100000808ef221b7ffffd7cdcd8f8ffffff7c63423d800001d419d57dfffff3da234bab800020cdf02cf1ffffdd782148507fffe939e20f00ffffe99ff181df7fffeac51f19f9ffffc645c3024b800001c0c30b87fffffec1a00cea7ffffecdafb264800006ccf0e0d57fffff935b234a0000104ffba567fffffbcd11c4c5800000000000000000000000000000000000000000000000c8ccbc00000000a9712953fffff5e9dcddbbfffffffffffffffffff03c4882eb7ffffd318f8527ffffe6c9e6a4337fffe3bf456224ffffe513b051dbfffff5b03fdae800000000000000000000e46a3ffafffff0cd7b8fb17fffb51de4e1ddfffffdbc0e2e57fffffc9669d277fffff9558db277fffff47ef7fe7ffffff3ced038afffffeeffe09bbefffffeb219f65b7fffee3d8473c800002bd8a1650f7fff8c677cbd0d7fffa84b630d047ffffffffffffffffffef78b35117ffffb30a19ca97ffffffffffffffffff8324bfeb3ffffee4f687baffffffffffffffffffffd1a51c018ffffff4db622aa7fffffffffffffffffff770f9bac80000045e10bf3fffff4d23a07ef7ffffec071ecab7ffff55e820c837ffff2912d3d5b80000032f96604000000d8c1aaa1800000a731ac0b00000c19a89add8000049763a50d800000091caac800000018900723ffffffeb2a27200000000000000000000e5f7faeea7ffffbccca5bf20000000000000000000bb1f519f8ffffff588b3954fffff2b827540fffffe9b749485b7fffe00f95cb6e800005224c5722fffffedb93a9d67fffffffffffffffffff3e1a5840fffffe30470c4e7fffda128ff0bffffffffffffffffffff970648d4d7fffff288f09c100000bfa4edb5b7ffffec9b659087fffee87a51f91ffffcb837c622c80001c92450d3a0000005e0251e27ffffccf3aa7600000001b9ac4a3000004390465e2fffffd476e19ae7fffffffffffffffffff42130f9f000006f896bf148000161bfda88d80000caa4557187ffffd9b5f64c8ffffef0e66df77ffffebe76e4622ffffaea521705f7ffff7ee92e24b00000c11596ea57ffffdea06122afffffebf1c9749000001127076d5fffff7b2afdd68000025022d0978000005ad1955f3000035fd40fb3fffffeb83255323ffffebcda629b600000eed7886c97ffffffffffffffffffd7ab442c3fffff0d4b4932d0000000000000000000fed1773effffffa18b40667ffffe8613f02aefffffc36d50ab1fffffffffffffffffffffffffffffffffebf1c97490000103be140827fffff42130f9effffeee3749db3fffffffffffffffffffffffffffffffffabe36c597800085b204d470000000b2fc49a380000218ebbc69ffffe84fd2002b00001b8cf21e697ffff82c7c554effffe2aeaa0c6f7ffffe7a2375d5800001859b7a167ffffe5c9006b400002212a5c4a00000000000000000000000000000000000000000000000000000000000001a0078c4947fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9be211197ffff9aa9c5f71fffffec3d51e887ffffc2318f8d3fffffd0fa75dac8000005ffdf77f8000205184291a000004f382119e000000d0d1b41700000e365922a3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe471c63d67ffff0d3166df40000004e0ceea07fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7316e44e7fffffffffffffffffff9f0d2c208000096b3208987ffffffcfc16a180000000000000000000000000000000062097b093ffffff4c11865380000000000000000000000000000000003e5c5d58fffffdd2b27c108000010a1117cf8000000000000000000fce85317c00000375ffd22180000000000000000005d36e9dc00000000000000000000000000000000000000000000,774660854737472)

def pool5 : List Key := [(1,4,false), (1,8,true), (1,9,false), (2,2,false), (2,3,false)]
def amount5 : ℤ × ℕ := (0x2daa038be4000007fd698372fffff2b635675dffffffffffffffffffffffffffffffffe0951953db7ffff5e3ab1e220000555679077d000001555d555efffff4b428f191000000ea2123ddffffcd4a5a47927fffdf950ee0c7000011c2bcbd78000001d97fd355fffffdab5d4916000025d48dac0effffeb66b436b8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c3ba16800000000000000000000000000000000000000000000000000000000000010f5c46106000003a159527dfffffffffffffffffffffffffffffffffffffffffffffff686d93cd48000000000000000000a3e6cbaa3fffffbcc27d7fbfffff95a6d86d1ffffc8979466abffffef3e18a4f40000054f401947fffff4c772d3e3ffffbe74d32146ffffe7c7555b85ffffe5c72f50ee00000c0720e066ffffdc2b12e82f0000104c7f5e15ffffd0c76c5da5fffff3fbd96d3cfffffe7558779dfffff3e11178c1ffffdef21d938400001be01084b9fffff672dacba280001668c6c6e3ffffff5c459ce2fffffffffffffffffff45fcb05b6000040666333c1fffff51bbffc5300000000000000000013000913cb0000000000000000001547aad39080001c27f6cdb200000ae3979f52fffffcd85cde09000022955c76267ffff240d851f8000030dcc82cd4fffff5353487bf000000000000000000014cec7feffffffffffffffffffff961992df37ffff9a9fda6357ffffffffffffffffffa8971b2f87fffffd5c7b150000007439879917fffffffffffffffffffffffffffffffee0fa0c8d9ffffe8dd8637e2ffffffeb924fbeffffe66ad3d1728000017db39d1bfffffffffffffffffffad646f3ce00000e6c0b62b2800000cfac2e8200000771ea157100002752501fda000026bb6257f500000db7c603cc00000ed01433d87ffffe070be6ad800000000000000000164d8bd0ef0000345baec1a67ffff9644dcf4f7ffff7ac343c070000000000000000001ccc265e93800000000000000000000000000000001a45d52dc8fffffffffffffffffffffffffffffffff0a860420200000000000000000012cbbe03f1000004968584460000000000000000003247b04faa000017585adb63fffff275b0668a00002ff2697e4300002c0eb8a0a4ffffe293673b1afffff91249747d0000180c0085fd0000037dd79c42fffffcd11582a68000490abe913f00001f00fbc54c000006f9bb96a77ffffbae64c72e80000f6eac4b3c7fffedc6ce0d378000101c2ba67f00005cbaf1ca65ffffe3769cbb2700000019277114000004e57458bf7fffcf6e3ce47f0000628891c34a0000000000000000005ab85564e70000208e42cf29000003689bb0ec00002128cbfca0fffff672dacba27fffeb7e8d4ca5ffffc8d89384c680000178fced877fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff68259863fffffc710718c78000000000000000000000000000000001ec8818930000016e36d53cfffffd919ea74f0000013b4e544ffffff30d07f9447fffffffffffffffffde3d9874b70000048e68d5e57fffef97c818a6000004c8aeee83ffffffe0b4dbd2ffffbdbc978589fffff1b4e0641fffffefdd1bdebaffffaaa86268f4fffffffffffffffffffd3217d404000003d835c09c000002b44c03a57ffff4543a89bdffffec19402fcc00000830c574fa00000c53fb55efffffeb94cf9c1a000013a20bd454000017270981a300003a1432090600003d35e7279affffafff103a70fffffdc6b1dcf2fffff4365db0c200000d6011939bfffffb4d1a512900001e172db99bffffffaed2cf8e00000841b049aa0000294d2a59950000249212accb80002c731ef573fffffce55b6b76000034ee0a608a00000523fe6c3e0000054f401947ffffdc64d98771fffffb569f0d16ffffe0d1c78ca900004506f979c4ffffffb768376c7fffe36ac7ba89000044081b935effffec7ef419ba000000000000000000015f62a0a20000014b642f6fffffffe171e213ffffde3082f24200001e9d63242fffffff1f5703760000000000000000000000000000000000000000000000060a4b3c9b8000091cd1abcb000000000000000000000000000000000e16fa38440000025d4aebfcfffff9528c18e0ffffeeafa7c2e3fffff5eefc9e35000000000000000000015c974288fffffac89b2e3d00000e1b263489ffffc6165f254f0000000000000000000a98b41280fffffffffffffffffff8f1f4578500001c5a7b36a3ffff9d73c357e900000b571ab345000030db9f0385ffffd2de15acf4ffffd3bb037e00ffffeeab9ef49a0000014898d1570000146514cc9800000858c4b88e00000000000000000009431953377ffff6b165d7760000000000000000000c2707ba6b00001e694ba686000000baf6733c7ffff6813841c58000110b1accb6fffff403086cea0000038363acb680001cbc29c111ffffeb5a1ad31000000000000000000005fc9fab2280000035e869e0ffffee5914f528ffffffa5b84726ffffffffffffffffffffe0b4dbd3000000000000000000037dd79c42fffff755a3ab1f00000d28269525fffffffffffffffffff42863ec6dfffff42c0dc97900000646686923ffffc71266a84fffffd82a287bc4fffff6a60a1017000002b5d1688200000000000000000012d2fd3a7affffeea10f92baffffefb4d24fc1000005001c95c6ffffdf334b3d41000011a99ce4ffffff8ca0c9729dfffff947558645fffff237a246eeffffdfe91c25000000124b77b25a0000008f73263cffff861787c2b6fffff3f743825600003e7a677c26ffffe85c67a8cd000000000000000000155e7aaf8b000009e2a2888a00001ec2734116fffff18f6c8c5f7fffed58cdaa5dffffecaed64e91fffff924c311e0ffffae69334890000001637ef84400007c4bd28ab2ffffff48d9e82d0000113e10129c0000015ee032fc800035697a4963000030dee1115a00001f545e8fe5fffff84b2c7838000030487c1f4c000025fb110281ffffe7709fa118000000000000000000000000000000000b90e00ead0000000000000000000483aa69e90000194bf9819d7ffffbefb9acc900000e6d2e8db7000019f373417bffffffffffffffffffffd0ce0362ffffe042b224e500002841a9a53cfffff54d9851adfffffffffffffffffff038f894beffffedeb7a1219ffff6c8b158cd600000b54eee067ffffc3bc4ab5d2ffffdafaa25455ffffdab0f00f0f00000566fdc60b0000073cfd4c817fffefbf11cc867fffe1d1eebb9d7ffffffffffffffffffe24fa667e0000000000000000000000000000000000000000000000003ba3432c800002d77df7c90000000000000000000000000000000000000000000000004fa1b45e7fffed9e24af1b00000000000000000000000000000000006833009d000013cc6d39ff0000046beb3c16ffffdebecfe442ffffde826126ceffffe14049d9860000038a7e2ece80001fdea9572600001e1db8ae52000045163a89bffffffffffffffffffffffffffffffffff7416d34c60000008b44f78b00000a31de1d10ffffc565201561000020b820772f000005b445ba570000000000000000000f813ceef0000000000000000000008b44f78afffff7a4b549ed000000b2e9c985800000c247aafffffff6bdf70ee70000009941ba2e00003096d2f601fffffffffffffffffff719705261fffff719705262000007f45651bffffff672dacba27fffffffffffffffffffffffffffffffff51e50f88fffff557a3784280000d54b67fb480000000000000000002c024242e0000057b243b9c80000000000000000000000000000000000000000000000000000000000000000000000,1274575536063320)

def pool6 : List Key := [(2,4,true), (2,4,false), (2,5,true), (2,6,false), (2,7,false), (2,8,true)]
def amount6 : ℤ × ℕ := (0xb27c20dddffffe3624c4ed9fffff794f55fc50000000000000000000000000000000000000000000000000000000000000ca841723cfffffea480b4c0fffffc1a39a74cffffdeff1a588700000000000000000009aabfddf1fffffb81026379ffffeb3e76f0290000000000000000002f04f209e2ffffff385ffef3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdd514f46a000000000000000000000000000000000ed525396400000474e91d820000000000000000000000000000000000000000000000084a41a808fffff9347f553dfffff91747e96b000000000000000000000000000000000000000000000000000000000000063550579cffffec85105d61ffffe9a178813bffffbf4041cf4fffffd62f00e9e5000005c01753c8ffffe2bf65412fffffd131bae0f9fffffd86bd580100000000000000000018df2a721000000000000000000007e0e3db880000082d53ef3c0000097ab568fffffff276a9cd25ffffee9eecbe8a0000074020e1f90000000000000000000000000000000000000000000000000000000000000000000000000008b676126200003a1d9451e0fffff00e06b7a00000000000000000004a396ce186ffffffffffffffffffeb40b69627ffffffb1bad7d600000000000000000006681bc625000007923ea140ffffffdc2062f000002639cffc93fffffcbbaf79c1fffffffffffffffffffffffffffffffff878b35b1e0000000000000000000390ea1c65000024bbb3876cfffffffffffffffffff9439e585400000f05c9b313ffffff940c709affffffffffffffffffdb8dfecf09ffff8f2a9e5edafffffc958bbf47ffffe81575c33600001cd48f2c9800000965521932ffffe9b37cb280fffffffffffffffffffc76785e46fffff81c89a5d30000137341ad0e000045b735e9120000189d977c3d000000000000000000055c28d461000000000000000000167feb6148000000000000000000000000000000001b973e4faffffffffffffffffffffaeba56114000000000000000000000000000000000b367f4a020000000000000000000000000000000014020c2356000000000000000000000000000000000cd3da994dfffffda32dc4ee000001670351a300005a7f0699ea00001d88e7e6ca000018b5d628d5fffff7c47dc6b5ffffdc0e4db27a0000007333d730000000ac3e60d40000099a5b27e2000000000000000000190602606e000000000000000000000000000000000000000000000000803c6f9f00000061454273fffff7b2c1c988000005c9d0d15e00004e70ee04e2000016728e65990000000e2a0ae5fffff20fd446fbffffea4b663da2000000000000000000250af649d0ffffebd02b0b9ffffffeacdb846e0000070b9804f400000019e88c65ffffee85ec4f0c000003f8be5eb600000136a54d5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffba439335000002b042554700000000000000000001fc6295eb000011b787a44a0000000000000000000000000000000002b669fd7e00000528a2f686ffffe2c8f47a1100002b7c016f56000000cc49f6e1ffffffffffffffffffeefa30628c00000000000000000009cf75347c000000000000000000000000000000001a67f006a70000062cfb37d5fffff44c120de80000124de1f691fffffffffffffffffff51c056a4a00002c20a4f965ffffd8451b54f3ffffa65ed6dc8bffffe7ca79af1b0000210275d275ffffe02bae65f4ffffce9ed85aeeffffede004d070ffffdf4b9ba4f3ffffef0014d1b7fffff53451b2060000092763ca17fffff2f01236d900001318c309b7000021d58d2094ffffffa9d923a3000005a2043aa7000011216ea89900005c479448c100002345c0b6e5fffffc2671c37c0000412c24a40c00006f207b35e2000012fd2be000000001a7c6a605000001b4c48403000005df0d3d01000041a9da217bffffdbf536e45600001bf0492c8a000001adad5d770000002821394a000000000000000000055f86bcfd0000000000000000001975c4b68cfffffe58edf1ca000011aac083560000164846435b0000aa3049e35200003a6ead01df0000000000000000000000000000000000000000000000000000000000000305ba6853fffff2fdd86d0ffffffffffffffffffffffffffffffffff3c65e2c8c0000177d1ea257000013018e2769ffffdd9149d600ffffea67ce9ca6fffffffffffffffffff9a8dfb966fffffadb6e7811ffffdd013eaf09ffffdfcf203e3f0000000000000000000184064fc1ffffed55bf0d15000001a329d95300001d9ff843d0ffffea38e3406f0000192c1afadaffffec9d88ac00ffffb0fdd64ae500002713da4fc800000000000000000000cad3542e000019d22488d5fffffe7b14e3b800000000000000000006d6e144270000000000000000003e1c1b98c50000004ec60ff8000000c8d9c21a000000cbfb1feb000005003b5921ffffe1130e5142fffffffffffffffffffeb86bca90ffffd2f7305cdb00000000000000000001c795e9dd000006bfd0d73d000026d1715898000022932ef2dd00000000000000000001b4c48403000000000000000000094fba5df700000ea0907cbb0000002ce834710000000000000000001305793e90000009ada5c88600000296f2a33e00001a9ee3dc080000142ed99e5a00000264da9ba10000028439e99d00000000000000000001cdfc3aa500002e0632480a000021ed17ac24000003ef8eb285ffffea05972c9f00000ba8449a58fffff2cad747e6ffffef70522f72000006b0cf71ceffffc6e1579dc5ffffd64684902d00000e4d16b4a7ffffec50eae8ed000007712807e6000010bf1360e6000000b942e26000000c7ec94abe00000033d118cc0000014fe056ae00000439e86c52fffffc370b64d4ffffe5e29be4abffffe82243d2a8000012969d67a2fffffee3938d35ffffec3529c1cafffff578f77b9ffffff8454c191c000008d30ba9fcfffff3821faaa1fffffb41c2aa6fffffcc21b92024fffff10645a859ffffe73633f405fffffbaf1ee72cfffff3081677afffffdb80bdfe5e00000000000000000000000000000000054ad306ca00000000000000000000000000000000000000000000001661a84df5ffffffe264e589ffffe4061bef50000000db5f0a740000118d5a214fffffd86e17d4e5fffff400a6b7aeffffb25a2f3354fffffa8c036845ffffd1a0fccec7000026fa3b4bc9ffffc1f6101391fffff6d9254568ffffe5a03b1250ffffd4d09e0247ffffcfc4ed0991000001ed3c7fb1000010fe0ec2a80000116fd29633ffffffbb9c8820000000000000000000083e877238fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd1a2ed2f5ffffffffffffffffffe732ec60e7fffffffffffffffffffffffffffffffff9a5ca5918fffffffffffffffffffffffffffffffff6e0a55c75000016fd0c9380fffff865b07f70000008d66b61a900000140b5e7cfffffeaf6e7b0fbfffffffffffffffffff5e161ba6fffffffffffffffffffed085d00c7ffffffffffffffffffffffffffffffffdd511cbcb7fffffffffffffffffffddb36207cfffff84839a10cffffdc9f5fe525000000f592841f0000000000000000000887813795fffffffffffffffffffffffffffffffff63818e83600000000000000000000cbfb1feaffffe848783ff900000036d51063fffffca1c61214fffffffffffffffffff05969f50dfffff02598dc42000000e9ba2c5600000000000000000000000000000000000000000000000053e283dffffff69ab73690fffff878b1e683fffffffffffffffffff19e67ca860000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1109181788163040)

def pool7 : List Key := [(2,8,false), (2,9,false), (3,4,true), (3,5,false), (3,9,false), (4,4,false)]
def amount7 : ℤ × ℕ := (0x23288cdc2a7ffffe1cf1650c7ffffe24aa1960800000000000000000000000000000000d02d9022affffea14eab3a77fffb3fc204b36fffffd75971f007ffff3e974c992fffff70c0fa0ce80002255441ec3ffffedf924916c7ffff0578bc0520000136afceb69fffff907e8caf6ffffc57218c9d70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002db375d4680000000000000000000000000000000000000000000000000000000000013963c986980000daf679ad9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2bb432727fffcc6bca634d7ffff61c625adafffff87daad863ffffdd9d41ee1e000004965665b67fffffb8f6759780000b1b3afcb8ffffb4fe2d4da77ffff78e0360087ffffdb8db9e2d7ffff94080b43ffffff4bf4c9596ffff99d8d47b59000002063716df7fffeb948557907fffe3985a82c000000649dd68e0000015c9fa448c0000000000000000000f8f8fbd9880000234745f2a8000000000000000002f5986efc280006228809ab9000027ea09f7b07fffffffffffffffffe79c5f1fa30000000000000000003c329914ef00000bfae6960c00000000000000000004c41a07df80001001b65869fffff167c668b07fffc6ce1a2c39ffffff3777e2fe800000000000000000000000000000000000000000000000000000000000153d43333d0000000000000000000000000000000011a2c1966c800013401108fc0000000000000000000000000000000004a374d68300002e04e52dfb80000b6f25d038800016eff1df01000029161a3d358000000000000000002c16695d727fffffffffffffffffee92a1c8167fffe906ee0adbffffd339da92998000521e7ad4e87fffeb4a5e02d7fffff545ab4d20000008097f5c26fffffffffffffffffff75caa1217000000000000000000000000000000001504c46be77fffffffffffffffffe6236d8132ffffffffffffffffffffffffffffffffe891aab8a6fffffffffffffffffffffffffffffffff7f5ce7352000000000000000000060009b6877ffffcea26774a00000000000000000040128b52db000075b4a9f34980003e7bfaa13a0000657a34922f00000e8f01228300004ba9d8dc82fffff7f522dd637fffeadb23784bfffffe43abd8040000000000000000000f98f8527180000737c3f4c7ffffffffffffffffffffffffffffffffff09c0249100000feddc0a5f800020e37e05d9800002242400c4000006f0570323000032e404601a0000003a4f6db9ffffffd50aa8fa0000168bb010f200000000000000000059ec8c259500000e04117b567ffffd76f92d2a00002c983f20f10000000000000000000df426e0f700001920aa3b897ffffe7c1e76457fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbebc9241fffffb2f5e4b8f7fffffffffffffffffffffffffffffffffeaecfca5ffffffde2063b0fffff83d315792fffffd2700fb0dfffff6d56eabf6ffffffffffffffffffe59c58276c7ffffffffffffffffff5acf7c92efffffffffffffffffffffffffffffffff5b914afa5ffffe3a1596130000006aae4f05e8000141619a74efffffffffffffffffffa98468660ffffe1cac66a54fffffc89d3848a7ffff01e28ab50fffff9ceeef68f000000c610cd2c7ffffdc654e8b07ffffad7eb024b8000115a600d5a00001946bc2004ffffeb6c6ad1bbffffeda491a159000000f01ae4447ffffaa94b8bb7000019d94bde07000040ea246148ffffff419c060180001b3bf16ea580001d785f269380000a3e1ae127ffffe4d65da55780004776b91c33800012885bb4d7000046d0708bc4ffffff16bd22cdffffdc2b7e07f58000060009b6877fffd972ddeafc7ffffc7866af857ffff2e77d0f1c800021a196f6befffffc0976eff500001521adef2cfffffcfa023ea97fffda237b6cc680000000000000000044c047a57400001445db23f400000d48046195ffffe9c2956fa27fffe017d65031ffff8cd3d1848dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb4eca857efffffffffffffffffff8e86b9d3efffff5368dd429ffffd4b9edd5bbfffff424a1e52b80000000000000000000000000000000019af6858cfffff3f57e86227ffffaa76d5b97ffffffffffffffffffedcab25db7fffffa58b665deffffc74d87c72dfffff6a49aa85cffffeadc902bdc00001661ebeb6d80000487e6e3c9ffffd9e860649b7fff94f577d2cdffffad726c6dd2fffff88937043300001a918082057fffce3fd693837ffffcddf0be5900001f525d2a6affffbebb835496ffffffffffffffffffe230cf5afd800015ed5090b00000121590b559ffffff0a1247c50000000000000000000dd5f218037fffffffffffffffffde672a90c1ffffd6ab7cc4d00000000000000000000147d3b48200000ab129b74780000e18c450a87fffcefe992ccb800000000000000000000000000000000000000000000007eb7b1b9100001209e7c952fffffffffffffffffffffffffffffffffec54971dafffffffffffffffffff5a6f7add4000002576d839700003c769032e000000000000000000000337c7fd080000000000000000005e14fce63fffffc952727fd80003f3506905d0000011081011cfffff2344b51a0000001cb154b4c80000fc6d3d318ffffa2244c0df480000c4243a19dffffcb408ea47b00000ffa6505257fffffd7b379478000094d11006dffffa6a559d896000003a43655477ffffe45b319140000000000000000000066f8ffa1000015704cd4c380003dee3878ad800000000000000000440fc2b10fffffe2bf912ae47ffffbefe9ba67ffffba6038c968fffffd296372e6fffffb2b6efda7000001c9759248000007a06aa1e70000011e7b5889fffffc52f1dfe87fffe8aed6703c7fff783293549affffce42d1f94cfffffebc39133b7fff6ef3cfa9e3ffffd6706608217ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8a7782e20fffffd92eee403800016142cd0200000326474eee5000017310144d3000001939e8ada000004c397af55ffffb6b39c62f77ffffb8e769f8bffff989aef65e000000d7520b7b3ffffc58ecbc944ffffa306362c6bffffd155bf7dc700000acfad277bffffd1a0910af27fffc4ed6afb02ffffc07f1dfb338000000000000000000000000000000014a1cd58b17fffffffffffffffffffffffffffffffffb3588bbd7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0741123627fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1eea682600000000000000000002fbb070daffffffb867fb14fffffe09671554000032a95a4681000001b61b7a82fffff81c43501200000a52b5e709000000000000000000000000000000000000000000000017163d4908800000000000000000000000000000000000000000000014e74a4a14000014b54c91fffffffee36f49b1fffff428677907fffff10e3418b80000003b42f1defffff39f0602ef0000000000000000000000000000000000000000000000042c9385a7ffffff0a1247c4fffff53253a3ef000000337c7fd07ffff5762fe0cb000000000000000000000000000000000a0f3b2c7100000000000000000006239e0f7bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe5822436900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1348767386793408)

def pool8 : List Key := [(4,5,false), (4,6,false), (4,7,false), (4,8,true), (4,8,false), (4,9,false)]
def amount8 : ℤ × ℕ := (-0xa5e41e24280000c6a4d5e3f7fffe971b66857fffffffffffffffffffffffffffffffffa7bc3822bffffff5e530ddc800006f0bc2f348000007bf142450000094116d5d6fffff82944d82a800016a8b44f3280001f7bc63588000004eebdbbca7ffff5a5fada650000006a3cb7a9000016aec9923e7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcf8fa45bfffffffffffffffffffffffffffffffff404ec44c5fffffe3dfe33f47ffffffffffffffffffffffffffffffffffffffffffffff96c2b37900000035da511a9fffffd34c4a83d8000000000000000000000000000000000000000000000000000000000000921893fa4000012812af05e0000049623694efffffabe6997f3fffffb95f4951ffffff7c7139d22fffff5ca683df6ffffde2f5a79f97ffff45ffccc06fffff54d257414fffff9c40454a77ffffd1b45545080000e95f60e6dfffff9991212287ffffd28f6ae1cfffff31caabac97ffff3e0461c380000115c555a48000001b02f21f7fffffffffffffffffffcaf9545a7800000483199357ffffffffffffffffff0efb19d50000006d946faa780000592f4641d7fffffffffffffffffcd61b249190000000000000000000466c9abb27ffffedc17188bffffffffffffffffffffb49073568000020cd5f083800002835d331d7fffd1b62865148000032a57a9cafffffffffffffffffffffffffffffffffdec7836e4fffffffffffffffffff036848e9f7fffeee36f51d47ffffffffffffffffffcc9a662e4800000aa744fa7fffffffffffffffffffffffffffffffff3fe6c700cffffdd517c6b257ffff1eaa6c314fffff44caaf5fbfffffd0a4832257ffffffffffffffffff582bfb2d3ffffffffffffffffffffd08eb42580000114a649520000036a15ad7480000201f0db28800002753e76b3ffffffc95a959fffffffffffffffffffffffffffffffffe000654b5f80000000000000000000000000000000006242b6728000000000000000000ef42ae6158000000000000000000000000000000006f8b1b1ac80000000000000000000000000000000125b07b6b1ffffffffffffffffffffd1630e5680000261fc63640000000000000000000a6a5c479600000b8614003a0000021b10ea97ffffffa764fd20000025eae4ea94800023c27084367fffff9526f9e57fffef6d4f56360000048d0f50ebffffffffffffffffffec901ac5c700000676446e92000000000000000000000000000000000754cff5e1800006737b6969fffffaf44a5027800011ac6bd56f00001a3a7cef417fffe4623e924bffffffe6911e9e000001abdec7937ffff3834b3c177fffffffffffffffffecbbbecc0100000ad8a7609f7fffffc7ea387e00000168be3f357ffffff177002c0000047e729059fffffe22fe4b737ffff7a6ffbe13fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff55b530915000002ab0ec993fffffffffffffffffffec8ebff61fffff82703395b00000000000000000000000000000000050d33b447ffffee3203cf7700000192cdbb4bffffce167e88f97ffff5fae36e79800000000000000000047a1c0fe500000000000000000000fc2dbc0e00000000000000000000000000000000066f4bf1daffffe61f6217e77ffff50e327495fffff9b192059a7ffffffffffffffffff402bd0bcd00000474578fe8fffff52753db9d000006e1f9c7330000147d1597f47ffff96589af6e00001bb100cc37000004b77d6269800016628901587ffff138434b047ffff489b0bb8bffffeab4fcffbc7ffffd4d804de400002567c89cf57ffff43ae3d41a7ffffe562ad4047ffffd5bb228b97ffff3b69394e7fffffffa71496a7fffebf36a20be7ffff7a88f1ad1000013e0e4ddd780000df6ce07ae00001501a5373bfffffe8e44475b7ffffd7e185c777ffffeb86008707ffffa2c6f1e550000056f4db3e300001b3bb05edb00001ca2294a9b800000924804708000027b1dbd707fffffd6172040800028a1fe60f900000000000000000006bb685a1dffffffce7cdbe900000748ba086b00001576d4feca7fffee25a1b0760000280c59a04affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefe61ef671000010da104408fffffffffffffffffffffffffffffffff3cc23acaf0000011fedc090fffff2698fbd18000014b284d8578000036d8e90857ffffffffffffffffff492f2f9c67fffe5cead58f480004567a9f6ef000004c9d2ec4d000000000000000000124911f3fffffff8fa7ee5017ffffc14c948598000023b7daeb57ffff2f9ba281d00000716e67a87fffffd2b6ac7e8fffffb9e9c9ca7ffffd8c97353ae000000000000000000038d52df0b00000fd914d1dd800000000000000000000000000000001950a3270800000000000000000002d630116ffffff24fa83e2dffffffffffffffffffffdb0857677ffff971c8e776000004356f31cbfffffffffffffffffff40879b8718000021fd4e8bffffffffffffffffffffe0dac33b77ffff3252b0c90800010c790ea9300000a7cc8bed3fffffffffffffffffffee6fcfa19ffffffffffffffffffffff48c21100002700d855738000024a8f82cb7fffffffffffffffffffeb6de118fffffffffffffffffffbfaf37e9b7ffffa78eb102880000a3dfecb5e7ffffffffffffffffffae74073e200000000000000000005d4b862b17fffeb5b1722947fffef212e177d00000e408561f900002883b035ca80001211b825720000318645f2bbfffff42efcfa0f000002aa583fe700002e72c2c5a98000022c416d927fffff86dcaa1a8000052cd2b9d27fffeb75bf5068fffff4300672c6000001bc6f44447fffffffffffffffffffd979478f000000d9902411fffffe8430311cffffffffffffffffffdb74cc57460000040b39fff77fffff475d000e7ffff9df696d988000106333bafc7ffffc6932e19900000a4a84791f800004c9b283287ffff8b4d58bc67fffe95b4b89f3fffff7d28fdd7100001d664650edffffd744a0345bffffec7e118317000029880f79e17ffff89017502f8000000000000000000000000000000009a757dfd8ffffffffffffffffffffda1e81d90000005b959d0a00000a4a4ba3ddffffecdfb9c0447fffc4c60243ddfffffffffffffffffffde6eaf162fffff47fcafefefffff37b2ac260800010e995909c7fffe555b62b2600002a7fae0d19800002e5ce12c680001aad1838a7fffff62ee436d800001c9ae7226c800015ddd19a9b000004fcb6c942ffffffc354e657fffffab38175dffffffe80959da7800000000000000000000000000000000ec3a1a48afffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00de05cbfffffffffffffffffffffd6c7d22200000000000000000000000000000000178d85729f000000000000000000000000000000000667e3f851000018da3804c9ffffe92e77d9be000001ef59e69700000380dbd613fffff8edb5ed1e000000000000000000000000000000000000000000000003f3a9a27a7ffffffffffffffffffffffffffffffffa57c93e61fffffffffffffffffffb169ce4718000397dda7c860000145a697b4f7ffff86489961effffffffffffffffffff261a6a007ffffffffffffffffffffffffffffffffa72786c6bffffffffffffffffffffdb0857677ffffa15507b357fffffae0b1e897ffff9878049c1fffffffffffffffffff644ca9ad9fffff661dc9a8200000000000000000000000000000000000000000000000000000000000000b5baa9b500000bbe3c8a940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,762376907670000)

def pool9 : List Key := [(5,9,false), (7,8,true), (7,9,false), (8,8,false), (8,9,false), (9,9,false)]
def amount9 : ℤ × ℕ := (-0x3b50668860000380659f14b80000ef15a808c000000000000000000083a0f83cc000000720804c600000b4a371a797ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbe99ccbbf0000132e48b4c9fffffbbf5020c3000012d06696a500002afa091cd0fffffffffffffffffffee49d38e2000000000000000000000000000000000358813f83ffffff42e67e8fffffe4cfd5dfd0fffffb17716e53fffffb5020e726fffff1b78bd57100000536a02b96fffff2aac011f0fffffffffffffffffff13a3b0fa48000069a55553b00000a2bd0a33bfffffa4e1858997ffffffffffffffffffffffffffffffff84041a84200000cbd7a3987fffffe81d694817ffffc39a4aa60800011d385c9c900000000000000000035fb87f596ffffffffffffffffffe6723098efffffe76089cfe9ffffed59c1b33ffffffffffffffffffff629546c9a8000053a18e9750000000000000000002287108dc70000000000000000000000000000000010884e36760000147f7e45c380001243eaf0df800005018b822f00000680c652db800002566a2c7c000000000000000000000000000000002c576e274700001f52f3a12300000dcc33c2a0fffffc1f3a1873ffffcf60a3ea8c0000146eb94e60ffffe2ddb870217fffdd53adb34780000239eb93a28000292b2b4a1efffffc0ccb27067fffffffffffffffffda82e556bd00000000000000000006edf2a3b3fffffac12f7db5fffff49f22a385000002827412857fffeaafbbc04f0000000000000000000082889d857fffe7c8d6c60e8000000000000000000000000000000008792e784d7ffff49dd9cfb77fffee6cea166800000366ef92f2ffffec7d3d441b800005f60dfbd70000000000000000001593eebd51000000f7666db38000239761bebffffffc8671ff75ffffffd6de912e80001e160bff4e00000e9a5eabdcfffffffffffffffffffec0eee327ffffff42e67e9000002266fb7e557ffffe136fb8757ffffe3dd5502b7fffffffffffffffffdfa53085937fffef6ef2bbcf7fffffd72a5119ffffffffffffffffffd418e4373f7ffffffffffffffffffffffffffffffffffffffffffffffc634071df800001075e4519800000000000000000000000000000001b1cc3ce890000414047675a7fffff0f95addd000025e2dd943f800009bd3dd52e7fffc510154c35ffffffffffffffffffe5b57873bafffff959bfdca0fffffffffffffffffff82736badf80001104ccd4e58000000000000000000000000000000000000000000000000000000000000d9a1412fc000000000000000000216e43c41a80001f91c4aa5fffffdbe89576137fffe90ef7cc03fffffffffffffffffffc9cc7cfd200003c09283576ffffee6107e2317fffeda9f9a49a80002e549c75cf7ffffffffffffffffff850ef9869000002985113bbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdeade5709fffffffb45c329ffffe9bc57ab99fffff01d0aa66700001772149bf4000004ae62bb8a000001faa29a4100000cb78006f67ffffffffffffffffffe62a7cc328000088a521ef5ffffe66651446afffff90bc14250000006ff22fd4bfffff8d43d4c490000058bffb0bcffffffffffffffffffffea22cdf9fffffffffffffffffffa734c5e260000005c6863e0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd4c3a57180000cca221a6c000017edd449eb0000348768be8800005b728e3ff2000046aed7f7b60000134afb0878800016f50fb80d00001f6780faa7800049c0101d30fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6b87136167fffed50fc5db2800000000000000000045801e3b0800001a8b06f4b7fffc49f3aca81ffffd8ee530c5cffffca5c7f2c7f7ffff20e96ad6fffffa5d2d3d3c2ffffe1f0b1dab27fffdce3970e14800001bd0002757fffe3c4b0b27c7fffffffffffffffffd405040fcf800000000000000000015f9cd1090000000000000000000000000000000026f896de5dfffffe3860caa7ffffd51ee2964a800000b21f63397ffff8a926f6b37ffff19f5c152dffffeefacec7d8fffff1480df684ffffcf4f18092bffff9ad307c071fffffe2427705fffffde3722fd44000001560fd38e000023e39e4d6fffffd9c1281db6000000a6d7ab85000009ae526a3dfffff84f61dc5b00002bcf643fe5fffffffffffffffffffffffffffffffff37720d867ffffff24693e69800003c84b5401800000000000000000000000000000001343f353d40000000000000000000b412e6efcffffea71f45ed77fffe46b1b1f300000108556bdf1fffffca3dc405a7fffd99522b67b80000000000000000000000000000000093604c0cf000006d7ce90800000000000000000000000000000000009df7113be000015a7c17d1e000004461b01dc7ffffa318e6c47ffffe4a786c3eb8000011f42e12d8000000000000000000e0547658b00000d7a64a6bfffffffffffffffffffed6a296f847ffffffffffffffffff90b953e647ffffaef0b37d7fffff87c2830ea0000000000000000000000000000000000000000000000018e499f54ffffffffffffffffffee783d25727fffe6f8ee98cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd354aa1e700001fa573f88e8000182c8e395580002c038ef14200000d2769566700001c8df0f02380000b430026b20000475818838bffffe9a5511f407ffffcd0824bb57fffe24728760bffffe85318238a7fffff5801475fffffd55ac52f79ffffdad924e54200001122b76827000000000000000000000000000000000000000000000000000000000000121a6f4fd6800000000000000000069bac417affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb891db465cffffdd3cf8be1c7fffed3e820d3cffffeceb08efc8ffffde8a72af68ffffaa8f260c60ffff97e4a66d017fffd804e5090cffffdfb262dcdafffffff68b8653fffffffffffffffffffffffffffffffffffffffffffffff568da0fc300000000000000000000000000000000319d9969a3800067e2b79646000000f8ab96f27ffff32588870b7fffa88315cf457fffff894f35417fffad39b169310000109525ba79000024032abb41800015416ae28effff7589a62a1c00000b86fe9e698000093b1e04c07ffffe611171be7fffe9fd8448917ffff92304831fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedc4813f377fffffffffffffffffffffffffffffffffffffffffffffffb3b2fadd80000ed793f9e900000000000000000017875bee11fffff7dce60593fffff639158bb000002f7eaa889dffffffcce1fb40fffffc792e818c000010f74609ab000019e1bfbfb80000012d4f30c4000033b2b374ff00000a620ca60880002ea13391e5000000000000000000000000000000000000000000000000000000000000010d8f06cd7ffffd6ab2ac700000219610d1adfffff971a48c9f0000053bab5535000062d2d7a4adfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd3012ff7c7ffffef27f8a97000003ec894f4bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe27e5077700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,789662998499992)

def pool : List Key := (List.append pool0 (List.append pool1 (List.append pool2 (List.append pool3 (List.append pool4 (List.append pool5 (List.append pool6 (List.append pool7 (List.append pool8 pool9)))))))))

/-- Absolute contributions are bounded so that signed coefficient
columns cannot overlap in the positional representation. -/
def total : ℤ × ℕ := packAdd (packAdd value0 (packAdd value1 (packAdd value2 (packAdd value3 (packAdd value4 (packAdd value5 (packAdd value6 (packAdd value7 (packAdd value8 value9))))))))) (packAdd amount0 (packAdd amount1 (packAdd amount2 (packAdd amount3 (packAdd amount4 (packAdd amount5 (packAdd amount6 (packAdd amount7 (packAdd amount8 amount9)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma total_checked : packCheck 56 cr8.size total = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma octagon : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2.H3 := by
  have h₇ : Jumps 6 cr6 cr7 cj7 := fun i _ hs => jump_ok cchecked7 i hs
  have h₈ : Jumps 7 cr7 cr8 cj8 := fun i _ hs => jump_ok cchecked8 i hs
  have hi : ∀ i : Fin cr7.size, cr7[i] < 2^(tri 7) := by decide +kernel
  have hk : keyOK pc pg pz = true := by decide +kernel
  have hg : gramOK pg pz = true := by decide +kernel
  have he : pool = keyList pc := by decide +kernel
  have hf : pool.all (fits pc pp) = true := by decide +kernel
  have proof0 : flagPack 56 cj7 cj8 pc pp pg pool0 = amount0 := by decide +kernel
  have proof1 : flagPack 56 cj7 cj8 pc pp pg pool1 = amount1 := by decide +kernel
  have proof2 : flagPack 56 cj7 cj8 pc pp pg pool2 = amount2 := by decide +kernel
  have proof3 : flagPack 56 cj7 cj8 pc pp pg pool3 = amount3 := by decide +kernel
  have proof4 : flagPack 56 cj7 cj8 pc pp pg pool4 = amount4 := by decide +kernel
  have proof5 : flagPack 56 cj7 cj8 pc pp pg pool5 = amount5 := by decide +kernel
  have proof6 : flagPack 56 cj7 cj8 pc pp pg pool6 = amount6 := by decide +kernel
  have proof7 : flagPack 56 cj7 cj8 pc pp pg pool7 = amount7 := by decide +kernel
  have proof8 : flagPack 56 cj7 cj8 pc pp pg pool8 = amount8 := by decide +kernel
  have proof9 : flagPack 56 cj7 cj8 pc pp pg pool9 = amount9 := by decide +kernel
  have verified0 : partialPack 56 cj7 cj8 group0 = value0 := by decide +kernel
  have verified1 : partialPack 56 cj7 cj8 group1 = value1 := by decide +kernel
  have verified2 : partialPack 56 cj7 cj8 group2 = value2 := by decide +kernel
  have verified3 : partialPack 56 cj7 cj8 group3 = value3 := by decide +kernel
  have verified4 : partialPack 56 cj7 cj8 group4 = value4 := by decide +kernel
  have verified5 : partialPack 56 cj7 cj8 group5 = value5 := by decide +kernel
  have verified6 : partialPack 56 cj7 cj8 group6 = value6 := by decide +kernel
  have verified7 : partialPack 56 cj7 cj8 group7 = value7 := by decide +kernel
  have verified8 : partialPack 56 cj7 cj8 group8 = value8 := by decide +kernel
  have verified9 : partialPack 56 cj7 cj8 group9 = value9 := by decide +kernel
  have h := (add_verified verified0 (add_verified verified1 (add_verified verified2 (add_verified verified3 (add_verified verified4 (add_verified verified5 (add_verified verified6 (add_verified verified7 (add_verified verified8 verified9)))))))))
  have j := (combine_flags proof0 (combine_flags proof1 (combine_flags proof2 (combine_flags proof3 (combine_flags proof4 (combine_flags proof5 (combine_flags proof6 (combine_flags proof7 (combine_flags proof8 proof9)))))))))
  refine concludePair h₇ h₈ hi ccover8 56 (List.append group0 (List.append group1 (List.append group2 (List.append group3 (List.append group4 (List.append group5 (List.append group6 (List.append group7 (List.append group8 group9))))))))) pc pp pg pz pool hk hg he hf ?_
  exact (congrArg (packCheck 56 cr8.size) (congrArg₂ packAdd h j)).trans total_checked

end E23Certificate

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2.H3 := by
  exact E23Certificate.octagon
