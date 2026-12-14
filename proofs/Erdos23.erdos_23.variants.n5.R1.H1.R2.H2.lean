import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R2

-- Step Erdos23.erdos_23.variants.n5.R1.H1.R2.H2: hypothesis H2 of reduction Erdos23.erdos_23.variants.n5.R1.H1.R2
-- Credit: @lastguru-net

/-!
## A cut of cost at most 25 for triangle-free graphs on 25 vertices with at most 88 edges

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
      176 - pairScore (fun i j => if R i j then 1 else 0)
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

lemma score_sum (G : SimpleGraph V) (card : Fintype.card V = 25) (hi : edges G ≤ 176)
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
    rw [hc 176, pairScore_sum p hp hs w ws wd]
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
      176 - ((octRootEdges R + 38 * octDegree a + 342 * e.toNat : ℕ) : ℤ)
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
    (card : Fintype.card V = 25) (hi : edges G ≤ 176) (no : ∀ c, 52 ≤ loss G c)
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
    edges G ≤ 176 → (∀ c, 52 ≤ loss G c) → False) :
    OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2.H2 := by
  intro G dec tri _ _ _ upper _ _ _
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

def sqDigit (z a : ℕ) : ℤ := ((z / 2^(9*a) % 512 : ℕ) : ℤ) - 200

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

lemma weighted_nonneg (G : SimpleGraph (Fin 25)) (high : edges G ≤ 176)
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
    (high : edges G ≤ 176) (no : ∀ c, 52 ≤ loss G c)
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

theorem conclude {ar arr js ks : Array ℕ} (h₇ : Jumps 6 cr6 ar js) (h₈ : Jumps 7 ar arr ks)
    (bound : ∀ i : Fin ar.size, ar[i] < 2^(tri 7))
    (cover : ∀ A : Mat 8, Good A → ∃ i : Fin arr.size, Reindex A (colex 8 arr[i]))
    (bits : ℕ) (B : List Bundle)
    (ok : packCheck bits arr.size (pack bits (entries js ks B)) = true) :
    OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2.H2 := by
  apply to_target
  intro G tf high no
  have neg := pack_negative ok (freq G arr)
    (fun i hi => by rw [freq,if_pos hi]; exact Int.natCast_nonneg _)
    (fun i hi => if_neg (not_lt.mpr hi))
    (by
      obtain ⟨i,hi⟩ := copies_pos G tf arr cover
      exact ⟨i.val,by simpa only [freq,if_pos i.isLt,getElem!_pos arr i.val i.isLt,
        Fin.getElem_fin] using hi⟩)
  apply (not_lt_of_ge _ neg)
  change 0 ≤ evalCounts _ (entries js ks B)
  rw [entries,eval_flatMap]
  clear ok neg
  induction B with
  | nil => exact le_rfl
  | cons q qs ih =>
    exact add_nonneg (row_nonneg h₇ h₈ bound G tf high no q.1 q.2) ih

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
nine-bit field encodes the value plus 200. Each list item has a natural
multiplier. The checks are split to bound the space used by the kernel.
-/
def group0 : List Bundle := [
  (⟨0, by decide +kernel⟩, [
  (3306,.density),
  (8,.square (sqDigit 0x64312330541239a2d13820186bb25800d2706933621354c9e5c4db4599198c808888fe7f873f6817f64312591d5d2ba2f0a2d98d82bd83c9f21766ab3e5b235faf23311399d198c8)),
  (150,.square (sqDigit 0x124926524994ca7924994ca79329e4f2c024994ca79329e4f2c0329e4f2c03cb01812c24994ca79329e4f2c0329e4f2c03cb01812c329e4f2c03cb01812c3cb01812c604b2597d)),
  (2,.square (sqDigit 0xe472d01cb41a1131cb41a1136844e26d21cb41a1136844e26d26844e26d289b49a4ae1cb41a1136844e26d26844e26d289b49a4ae6844e26d289b49a4ae89b49a4ae692b95cb4)),
  (1842904,.cut (fun u => fastBit 63 u) (fastBit 0x100010117))])]
def value0 : ℤ × ℕ := (-0x16836759fffffffffffffffffffffffffffffffffffffffffffffffffffc4235121dfffd70596fbffff10dfb3c0ffff4d3018a27fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed6316800000fc46b800000115a0ba00000452bf4460000d4f1b23c00003c15968a00007788acf00001de296b90000207428ce800005a83d45000009e1ee48000000000000000028e2a2e800003de3228240002945ad33000005427afa8000092beeb2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028368edcc0000000000000004afde822800040134520ffffc708c36c800000000000000000000000000000000000000008535784e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058018b700001add4d3380001e3ca7df00001e4582c10000624703e1800033a207ad0000149d3ba60000530f011d00007d1789e700002a747a160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042c612e800000000000000016d2e2f7c0002110847280003459e71500000000000000000000000000000a733a8b600005e587ed00000000000000002a1f59670000201fd4df000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013416c334000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000243b330600001bbd6db8ffffffa79343800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b98b850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000236dee2040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e7bb544dfffeef918a09ffffe076c42e0000001c758e,534511193088)

def group1 : List Bundle := [
  (⟨1, by decide +kernel⟩, [
  (2492,.square (sqDigit 0x6432190c86432190c86432190c86432190c836229148145205021a45205021a4086834009241a0d0f8343e1f768343e1f7687ddaed906432190c86432190c86432190c86432190c8)),
  (854,.square (sqDigit 0x6432190c86432190c86432190c86432190c8a83c5e2e178b85c2f978b85c2f970be5f2c8a83c5e2e178b85c2f978b85c2f970be5f2c8c0acd66b459ad168a659ad168a65a2994c00)),
  (8,.square (sqDigit 0x6432190c86432190c86432190c86432190c85cb1d8ebb63aed76b163aed76b15dac562a65cb1d8ebb63aed76b163aed76b15dac562a6c83a5d2d674b59acdc74b59acdc6b371b906)),
  (14594321,.cut (fun u => fastBit 63 u) (fastBit 0xffff000100010117)),
  (8638084,.cut (fun u => fastBit 43 u) (fastBit 0xffff001071f71071))])]
def value1 : ℤ × ℕ := (0xee5efa3c0000000000000000038d0559bffffffffffffffffaf0db66fffff8643a0a8000000000000000000000000000000000000000000000000001a923253100000000000000000000000000000000000000005906f034000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6d564bfffffffffffffffcea546f1ffffc886f0eb7fff9b0cd5e3000013e9818f3fffec660f190000000000000000001b6c933fffef54d622ffff902c6d21ffffe16dcfa680027d538ba10000f6d1e106ffffea6bdf59ffffcdfe8268ffff902c6d21ffff85b73e9a00011f0a5342ffffd8b879a6ffffe16dcfa68000dd9abda4000351d9f98effffd29cf297ffffffffffffffffffffffffffffffffffffffffee39863dffffffffffffffff9ea95cbafffff554b765fffffba1247c3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6ec5552bfffe53f6293ffffc5c085af0000a6af4761fffffa7321b33fffe50dd142ffff498ec781ffffcd365b127fff17767956fffefa443f46ffffbcb22f79ffffffffffffffffffffffffffffcbebafd9ffffaf2973c8ffff498ec781ffff34d96c49ffffa4540706ffffcd365b127fffac041250fffff473d5ca9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5f57fedffffffffffffffffffffffffffffd491e600ffffbb315f227ffffffffffffffffacc83a6bfff8659ad5afffe50438173fffe84e3f710ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffce3b9ad3ffffc755160effffb1de9756ffffed6ca68effff4ecd68a300002db2697cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd76f68b99ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff782377f00003aca6b9e80000467050b3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffccd91277ffff5f50fb5dffffa8da1c7efffffc8aca65ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7e65c06ffff668b3767ffff58f83687ffff5f50fb5dfffea36871fbffffb881c6fa7fff58f83687ffffa8da1c7efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeec2a237ffff235eafe7fffa98e7285ffffe976bb6fbfffe85c9d647fff28e9638dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe41ed45c7fffd6a1c0fb7fffa98e7285ffffa5daedbeffffe926235a7fffd472b9743fffe976bb6fbfffb7b9981c7fffe4eeab5100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000975eb787ffff38ed9b03ffffe073f2be000000000000,3603070354674)

def group2 : List Bundle := [
  (⟨2, by decide +kernel⟩, [
  (2190082,.density),
  (30,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86405f06d25f05ae2c86417a72d161096c4c8640aaded35f8030ac8640aaded35f8030ac8640530ed25f05ae0c8)),
  (4840,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c88047e3f0a8fc2a15133f168b4622d188c400742f178575e15cae6d742f178575e15cae6da347e3f298fca65336)),
  (382,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c85a48e473491cd2694237a91486a521a8d4d01c1c8e4a23928945521c1c8e4a2392894552101b4da003680000fe)),
  (20,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c867b81c0cc7033198948cb95cabb72aed76b36fb41a0c06830180ed6fb41a0c06830180edc83198c886322110bb)),
  (2362,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c8b1566b38eace3b1d90170dc6e021b80804006432190c86432190c8)),
  (8623975,.cut (fun u => fastBit 55 u) (fastBit 0xffffff0001007f17)),
  (25678487,.cut (fun u => fastBit 63 u) (fastBit 0xffffff0100010117)),
  (17675971,.cut (fun u => fastBit 39 u) (fastBit 0xffffff007f171701)),
  (3390362,.cut (fun u => fastBit 63 u) (fastBit 0xffffff000001017f))])]
def value2 : ℤ × ℕ := (-0x8fadfb660000000000000003333b60fa000000000000000143f9d71c0000cc8fa162000612f6ba320005acafff67fffffffffffffffffffffffffffffffffffffffffffffffffffedbd5328a0000000000000000000000000000000000000001a2768fcdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc7836e6b9fffe0a424f11fffe72d15a660000e062a3a400017c16114bfffffffffffffffd853389840001edc325abfffc6e0bbf4e0001e5ce8021ffffffffffffffffffffffffffffffffffffffffffffffffffe59d75b12bfff7f0af1232000b25aed470000632d89f6fffffffffffffffffffffffffffd765e67edbffd38a2d63fc0002c91f2949fff2664c9609ffeaf09d2ad200022a523f23ffff7ff5e0f8000319c9e299fff635e51f17fff92dfad199ffed0f2325d600000000000000000000000000020832ff0c000041817fa8000266c2e77400000000000000000000000000000000000000000000000000000000000000010a507b0c00034c3952ac0001ec9193da0000ead8c9e400036b27a91e0003a595b43ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9846ec8e7fff1337a6b1a00043340f44800025fcaa6fa0005790385e9fff0df634847fffc3db65af60000000000000000000000000006b1d5594c0003bfb3ad6600095eedcfaffffede768973fff9dc5070200003aa481ff60001a7e105ae0000000000000000000000000005cd0ac2ba000c1947b43000033259085a0002ae8b3f1200024e2d5f81fffffffffffffffffffffffffffffffffffffffda82b5a97fffafd2d493a0000000000000000000000000000f1595fb400009bf3786a0000000000000003f64cb4a5fff21452d47e00000000000000000000000000051f10b136000e6514024bfff4070cde98000d0bed44a6000e42dab1bc0006120c4b9c000c6a6878efffebae8cc927fff5255bce880000000000000000000000000000000000000002d0e351b40005c428df57ffffffffffffffef6e1b72240005b45082dc00067304ad6800062019c5e7fff727ae15b3fffa6564051000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010661caddfffd23e26a1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020cef449ffffeeca615e000069ce8c2bffffdfe707140000da212830000061f1405ffffd646ce1a00000d76762c400000000000000000000000000000000000000004269bfee000000000000000092a4ada1fffc8a5d50440003f2340a74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd332793800069feb865a0002deec2e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078a0ce5dbfff321e23fc6001e1766d7e000035c9830620006178e0407fffb635335460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd2a31380000000000000000694530360001738b991a00049fe51c1e00053b6203c60007d076ab480001702507e600000000000000000000000000000000000000035683e33c0006581860c80000e75c8e9c0001927d5c3e00024e29f752000404f990d00001b66c34b0000132d0132e000910bfbea4000eb113b8740002e60b983a000000000000000734b371420000000000000000000000000000000000000000000000000000000000000000000000000003252891fc0000000000000001e69944820000d6199d6000012b539da40004125b23d400035d424cf8000cada6a074000355776450000215db3dc200018816a70a000037f23e16000306a2c4e0000b775f8fa60005848aa03c000625d7183000106e1b79b000150945b9700000000000000006b527c290000adcdf2f580009c75f31aa000446345088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000595cf3e90000473b52c460000000000000003b75be6240005cf7e82cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000381ef964c000c119ff8bc0000000000000002967ec42400010bdbf59fffffd09fd884000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032ab099400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008491d3ba0000499cd6ae000000000000000000000000,5425905263678)

def group3 : List Bundle := [
  (⟨3, by decide +kernel⟩, [
  (17112,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c8172994d1f031188cda002351af1002351af1202c16126002351af1202c16126202c16126473b5db61)),
  (4084,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c856b69b48d3393c9e3272b2190fc72b2190fc8ab3d9e6772b2190fc8ab3d9e678ab3d9e6787643212c)),
  (50457,.cut (fun u => fastBit 43 u) (fastBit 0xfffffff071f71071)),
  (3829953,.cut (fun u => fastBit 35 u) (fastBit 0xfffffff0f7717111)),
  (6605964,.cut (fun u => fastBit 51 u) (fastBit 0xfffffff01000fff7)),
  (99011,.cut (fun u => fastBit 31 u) (fastBit 0xfffffff100010117)),
  (85468,.cut (fun u => fastBit 33 u) (fastBit 0xfffffff4fdd5d554))])]
def value3 : ℤ × ℕ := (-0x51259b5400000000000000053b1e78740000000000000001fd337eea000382ccd2be00052a9cb009fffddbe9d1a400000000000000000000000000000000000000000000000000064a7f9d50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109d1e4f800009f5604fbffff9c0d703a0003c89c01ec000986205a4c0001adcb501800002fb1706e0000000000000000000000000000101ddbc7fffa990b5c01fffd11c488b00000000000000000000000000000000000000000000000000000a4e6dc480005cc2f4f1bfffde2fc763a0002276e0de7fffeabcb678bfffcc1e40a2ffffac53c5194000a9327ec24000abe22e47800014633ff1000067767c34e00064f7e6a0ffffed46597200002de63ba27fffbb7d3a348000107bb4d82000000000000000000000000000158aac5e3fffffffffffffffc7302cdbdfffb1eee44c1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb6f73f471fff25f30cf71fff9e0a2f6580000fa5ab701fffffffffffffff90fc7137a00000000000000000000000000000000000000000000000000058bb80f70000387d8c7d4000b55ee6c68001099648d1000022f1ad9c80000000000000001f99030bffffa94c41395fffffffffffffffffffffffffffee817e0280000c6b6efdffffd72e493ba00004af529a7fff8bd7278ebfffffffffffffffffffffffffffeeb8d716dfffe076d8fb3fff9ac71681400068e26304800016a5ab200000809925cba00028c57b0c6000000000000000000000000000000000000000a15e96fae000ae75b8e5000073567c9e6000000000000000000000000000110a619d0000126718ff3fffffffffffffffa9872c28fffffffffffffffffffffffffffffffffffffffffcd6d4ccbfffe2cf2bf0800000000000000000000000000015f07f3ebfff7919f2c47fffa38f85ee7fffffffffffffffd55cb28380000000000000000000000000005d9cc4d1bfffcb6a08af80000000000000000101ddbc7ffffffffffffffffffffffffffff0d74b22400000c69426000032e7c7cae00000000000000000000000000000000000000000000000000000000000000000000000000001dc471abfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa6c765217fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcebb6908dfff74f22f5abfffcdc43a08fffffd40449a1fffcdc43a08fffff4da24bb7ffffa2dc402c000000000000000000000000000000000000000000000000000384117fcc000310177247fffe50e51e440002a8c6da97fff6cebd2c65fffe9d422ee3fff48e65f215ffffffffffffffeed700ade000000c6942600000000000000001056163140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003705629480002313e23ebffff55e5b3c6000450a46f0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffee817e0280003546491ac0002853c27e400004af529a80005bcc7745000081406742a00068f947e7800039bb8d5a1ffffffffffffffff7d7fe375ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffee648cfc2fffe89d8dd8bbfff8de4101a400000000000000019600ed61fff4f279ea47ffedbd1807e40005b38c7af3ffffe84ffcb00000d986274e0000000000000000000000000006202ee4900003b5596fd7ffff76e112b3ffed9d7a58cbfffd3a845dc7ffe9bdae0c7ffffb1e864a33fff6158e51d8000000000000000000000000000000000000000313dd9947fffe63cbbaa8000000000000000000000000000018d284bffffffffffffffff3529f98b1fffb0ac728ebffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd84cad65ebfffd25a40c8ffffdb0262893fffd25a40c90000127e85a57fffe81b78737fffa941dc1a4000000000000000189eecca3ffff31e5dd53ffffc83b7601fffe6ac56ae40000a9351bae00000000000000000000000000013435e14fffffffffffffffffa57d25dbffffffffffffffefd63e90a3fff9f609c970000018d284bffffffffffffffffe319d3bb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff9a3767fffd29dba5040000000000000000669c43d800019e1767a7fffd017b1d240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002de675fb00002216834340000eaef0abffffffffffffffffe7b1ed86ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe68a0bfcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe2c621272000000000000000000000000000000000000,3687253948550)

def group4 : List Bundle := [
  (⟨4, by decide +kernel⟩, [
  (4110807,.density),
  (20,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c864322c32376b7aad7668b3a835c75bcf0370001454a9d278d17ec01d0694aa91d91d90c8)),
  (4890,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c864323206b5fc8e2534894d2b4e9894d2b4e9ad3a59a58894d2b4e9ad3a59a58ad3a59a58669609c06)),
  (5868,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c864320c678c852210b0842c1c8ac842c1c8ac722b22cd8842c1c8ac722b22cd8722b22cd88b362dec1)),
  (956,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c86432000b9864f1eb187ac6159057ac6159055641502fc7ac6159055641502fc5641502fc40bf0a0b8)),
  (6140923,.cut (fun u => fastBit 33 u) (fastBit 0xfffffffcfdd5d555)),
  (7294835,.cut (fun u => fastBit 33 u) (fastBit 0xfffffffcfdd5d554))])]
def value4 : ℤ × ℕ := (-0xfcea8f53fffffffffffffffefdbd29b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000171b5dc740001a6bb4b2dffffa6933cb00005e33f64940000da9e8a3a0000000000000006611f83ac0003a917a33ffffffffffffffffec67d71b000000000000000020aac65340001bec7a41400000000000000000000000000005de329cc0000000000000000d968295a00019de20ef8000731123fa00000000000000002e48c0e37fffffffffffffffebd75fa100003b4f6a02c00065a275987ffffffffffffffffd5353578000285cc3c9400000000000000070f2780700000000000000000000000000000000000000000148b3453fffffffffffffffeefd57a03fffffffffffffffc69eff32fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaf1e6fd8000000000000000000000000000295f5ea88000340d212d80000000000000000000000000000000000000000000000000000000000000000000000000005b5567683fffda52bc46c0004bb7567d3fffe605dd8140005a58b5f20000000000000000172e4cc0bfffaf8981df80000000000000000000000000001310d0ecbfffc76d9c2cffff11b00c007fffffffffffffff4141c1397fffffffffffffffffffffffffffba4a87f17ffff1950aac7fffa87e030d8000e3c48be780007636e1a57fffffffffffffff881f94f940000000000000000bd9834b800002d5f438a0000000000000002cc7f5f4bfffdd27a9847fffffffffffffffffffffffffffffffffffffffd6f6ba8affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed2db7e47fffd0897cfd80000000000000000000000000009b5c20beffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffce6c30baffffffffffffffffe9838fddc000470c5569ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd74289b9bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed535e119ffff7c6aaeea000000000000000158f81d1fffff8716f187ffffffffffffffff51004983ffff43b9f440000000000000000000000000000115247290000202518ab400009f7a9d73fffffffffffffffea0cfc28ffffffffffffffffffffffffffffb97a80ef7fffffffffffffffffffffffffffe75ce10300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002678c40a00002ed183977fffffffffffffffcfd27d0500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f5ae7218000661224107ffffffffffffffff88479ce80000000000000008c35d3d6fffffffffffffffffffffffffffffffffffffffff35a4411fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff01546aeffffd97fa1173fffcce7239e7fffde70dd6dbfff612ed1adffffdcd2665fffffd8bce3f9bfffc530945a3fffffffffffffff82a1b7597ffff5f24a1c7fffffffffffffffffffffffffffcea063e47fffd61283d37fffbac1d5b0ffffffffffffffffffffffffffff82198b5d3fffffffffffffff15254700ffffffffffffffffa9264dcc000005b7323900000000000000001d1370b7ffffffffffffffffffffffffffffeeb44e5cbfffd50b38cd7fffffffffffffffffffffffffffc5620f263fffbb3c8eb8ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff82f0b7557ffff653079480000000000000001e1303397fffffffffffffffffffffffffffea862abd00000192e5d740000000000000000000000000000000000000000a26fe9080000000000000000000000000001da9b8e7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9b950d23fffffffffffffffffffffffffffffffffffffffd722595d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038eea65e8000000000000000000000000000000000000000000000000000307be028fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2f741744000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,1662648501344)

def group5 : List Bundle := [
  (⟨5, by decide +kernel⟩, [
  (2938967,.density),
  (10,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190ab70ae171465c51a8c785c51a8c78a31e0f0c95c51a8c78a31e0f0c9a31e0f0c93c3259390)),
  (2330,.cut (fun u => fastBit 29 u) (fastBit 0xffffffff044c4ccc)),
  (1422,.cut (fun u => fastBit 23 u) (fastBit 0xffffffff7f00ff00))])]
def value5 : ℤ × ℕ := (0x166bbede0000000000000000000000000000000000000000000000000000700e8d25ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9a5e8beffffdd9054834000018fe1dbbfffd0999ab7000009d62109bfffffffffffffffe0b274d4400018380a96c000000000000000000000000000007661fe80000000000000001bd1abe8000000000000000000000000000000000000000009babfc5c00000000000000005b06db540000000000000000000000000000000000000000000000000000000000000001f149bcf00000000000000000000000000000000000000000000000000003b1f36da40000000000000002fb6e2f8000000000000000000000000000000000000000000000000000000000000000010189a664000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033611963fffffffffffffffc486d845bfffffffffffffffffffffffffffffffffffffffad6119047fffffffffffffffffffffffffffffffffffffffffffffffffffe46d05517fffcd5e8f863fffffffffffffffd0fd15f37fffffffffffffffffffffffffffeab0c1f9ffffffffffffffffffffffffffffffffffffffffe25998ad7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff91ad64387fffffffffffffffffffffffffffffffffffffff6705e3427fffffffffffffffd12f0d54fffffe1aff35000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c526f3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000276a249180000000000000004792547400001c03a3497fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbccd7d600000c47da1a000000000000000031c9721c0000e68e273800000000000000005ce131880000000000000000000000000000000000000000731fd0500000000000000002234831100000000000000002e3e58aac00000000000000009e4e317c000000000000000000000000000000000000000116a3949800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d856319fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff730fb840000311f6868000000000000000159d53ad400000000000000000000000000000000000000000000000000022d47293000000000000000000000000000000000000000000000000000016cdacb600000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c7cb15580000000000000000000000000003b5d528e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6a1d8e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000001daea9474000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,453846582554)

def group6 : List Bundle := [
  (⟨6, by decide +kernel⟩, [
  (2187360,.density),
  (16078,.square (sqDigit 0x6432190c86432190c86432190c86432256aa6432190c86432256aa6432190c8643221a6e6432190c86432190c892a12209888262109292a1220988826210927a19db0996c26720b0)),
  (15436,.square (sqDigit 0x6432190c86432190c86432190c864321eafa6432190c864321eafa6432190c86432248c76432190c86432190c8832e98ae162b85daf3832e98ae162b85daf377b3976e25db88a800)),
  (2726,.square (sqDigit 0x6432190c86432190c86432190c8643212a766432190c8643212a766432190c86432064006432190c86432190c8ae4a1d10b7442d1672ae4a1d10b7442d1672aed7dd5067541978ac)),
  (3300,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c864322b96c1a09190c864322b96c1a09190c864322f1900c00190c8)),
  (220,.square (sqDigit 0x6432190c86432190c86432190c86432262d86432190c864320beb86432190c86432190c86432190c86432190c872e25fb1a7ec6aa1905581d2676499d880006432190c86432190c8)),
  (29065973,.cut (fun u => fastBit 23 u) (fastBit 0xfffdffffff001701)),
  (33134650,.cut (fun u => fastBit 63 u) (fastBit 0xfffcfcfdff010117)),
  (5623636,.cut (fun u => fastBit 61 u) (fastBit 0xfffcfcfcff0f0f0f)),
  (304206,.cut (fun u => fastBit 31 u) (fastBit 0xfffdfdffff000017)),
  (4589793,.cut (fun u => fastBit 31 u) (fastBit 0xfffdfdffff000015)),
  (8481138,.cut (fun u => fastBit 61 u) (fastBit 0xfffcfcfcff0d0d4f))]),
  (⟨7, by decide +kernel⟩, [
  (12412,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c864321912d6432190c86432191906432190c86432190c805974ba662e998cc8e1e9ecf69f3da7d3efc4eab158d75635daf4c)),
  (10,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190e76432190c86432190c66432190c86432190c875ad1686e5a1b8dc15883f5fae57eb95cabcc848a44e9913a5d2d4)),
  (35908539,.cut (fun u => fastBit 23 u) (fastBit 0xffffffffff007f01)),
  (7628326,.cut (fun u => fastBit 19 u) (fastBit 0xffffffffff70f0f0)),
  (135349,.cut (fun u => fastBit 15 u) (fastBit 0xfffffeffff7f0001)),
  (9902207,.cut (fun u => fastBit 23 u) (fastBit 0xffffffffff001701))])]
def value6 : ℤ × ℕ := (0x816ba5e000234ab3b41fffe177ca35ffffffffffffffffda0e95f85ffff8a86012ffffdf9328f2e0000000000000017540e73840001cbadc353fffe280e61a80005cacb3965fff88c9e0a8c0013bf532cd4000292bee5160002fd88927e00015a6b07220000000000000008c17b759bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea94faa20000000000000000000000000000000000000000f52fbde000000000000000002d939da800000000000000000000000000000000000000018d21ed69fffffffffffffffb109d80d3fffc5636eadbfff83fc32a03fffffffffffffff865cb6551fffffffffffffff148ee29f7fff98752025ffff86898e677fffffffffffffff9a428b293ffedf79f5f01fffd6be23587fff9c731e0d5ffffb6100569fffffffffffffffe31505fedfffffffffffffffbd3a2257400019f59a3ac00000000000000004fcbbb91fffffffffffffffffffffffffffb8db8e34dffff11dc084bfff8fee46f8c0000000000000000000000000005535b305e0005eb65f86e000531f93f9fffff1ddc32b1fffc37cf6318000063644e27fffb6774d18dfffefcd7cecbfffb7ed95de1ffffffffffffffffffffffffffffffffffffffff5cc0780bffff3a95aed5fffffffffffffffffb9b5ecffffea2238ae1fffaf6ea2099fffffffffffffffdbe8d0f93fffd729acd03fffb88226473fffffffffffffffb2f6fdadfffffffffffffffffffffffffffffffffffffffffb242739a0007a7ec9c48000de710d8e8001154708bb7fffb9974bbc00008c5e14d2c00000000000000028fb46319ffffffffffffffffffffffffffffffffffffffff9229b735ffff221ac691ffffffffffffffffe4532d61fffffffffffffffffffffffffffeb4b81f0c00004d305a4bfffc0888dc3fffffffffffffffff493d17f800080f6a1e480007a23b9965fff8845b19dbfffd8766221ffffd6c42a4d80010cf2d1c47fff95feaa920000000000000000d47c2c211fffffffffffffffffffffffffff955b2f375fffcbdbb6fa9ffeeed43f85600065ac67a060007f5ea2101fffc8dfcd720000000000000000196eef86bfff7aff51103fff991c7b08bfffffffffffffffffffffffffffffffffffffffda504fd33fff08c2612cc00007f5f4d29ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1c62dc28000110f59553fffc963f7337ffff405066840001f2706de1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcf2c12c13fffffffffffffffba7a9b2effffffffffffffffa80505296000091f41ddbfffe23f97949fffffffffffffffffffffffffffffffffffffffffffffffffffdef47843ffffffffffffffffcefedf5aa000000000000000ec0ad07da0001629557f600003a62be75ffffde2aac140003556a56dc000074c57cec000fe01b585c000294836f29ffff702ebc57fff9e6104443fffa51800177fff8dfc37037fffdd5d1a333ffef82260893fff984e5a862000cbd21e8d40000a4da8dfdfff26fac2b93fffe6ff43845fffce6a600be00039c75e3340001801c8fbbfffe7b535d23ffff6ec244fc000300391f7800021f55bed400000000000000010faadf69fffe4f780567fff13e5115820007485d1b4dfff7f7d6b2d9fffc6a4f0d0ffffffffffffffff873903fedfffd5e6b0283fff803a9218bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb3481d31fffffffffffffffbc393407bfffc35e72277fffd5984d9ce001a480e14c000000000000000000000000000000000000000000000000000027a3d5240001191a31d0ffffffffffffffff7434b2e6bfffc1187933a0000471c634000117a06697bfffeb6e3eba7ffff1871714dfff8837aafa3fffffffffffffffffffffffffffa3fb85a8800032af20d5600000000000000000000000000006e1006ca000000000000000000000000000bbfefbfd8000000000000000615502b360008f847eb8ffffe6e04117c0000000000000003c109570200040e69b633fffd666de8d7fffffffffffffffeb15f480bfffffffffffffffdaf52f6a60004128e7ce5fffcb6244b64000685753c4ffffdcade5ac2001643c230affffffffffffffff95cb6d11ffffc6282ad68000764580067ffffffffffffffffde4ed94ffffe5cd0b31ffffe0428777e00091669783fffff6850f28a000b3e2318c1fffbc3582e1dfff10d361d8fffff901d0f5200003ced2974000dce12ea5c00018a6da1e7fffffffffffffff8b92212b800054d9915d3fffdd083c573fff6935c0507fffce24804e3fffffffffffffff9d91f374dfffd4c391f3fffff894b298dfffffffffffffffd41314005fffcb5469553fff703c4f91bfff848a46377fff84f0cf213fff6e8cd820200069e7babd8000169da2ec20000000000000000000000000002d3b45d8400020b4e3e440002a0658c9dffff85b88dc1fffc8e5a28f0000000000000000006d1bdbe0007e76b4929fffeacafea2c00036609b42200051f1baa11fffcbce81f46000000000000000000000000000011ce6f3800000298c70ffffba4b6e383fffdb58f6178000ac330493400000000000000003dae1f71fffdde2271f800223f168323fffd53646efe000f2a09281c00104321f9a60015d7510dbfffff6e866261fffbcea7c7f5fff897e4d550000636f32667fffce7496ed7fffd970b7de600068b8f701e0009ad67df91ffffffffffffffff97dfc0cdfffc344c6a57fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd213060660006e57cd6fbfff7f8605de7fffb525e1549ffea79ac749ffffa25de37840006a4be0b23ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbdbfce2bfffd3cca2ebffffda7eab5fffffc51e3ea400000f1c8e01bfffb3bd12e48000000000000000000000000000000000000000000000000000000000000,8525570764816)

def group7 : List Bundle := [
  (⟨8, by decide +kernel⟩, [
  (4276759,.density),
  (19094,.square (sqDigit 0x6432190c86432190c86432190c86432190166432190c86432190166432190c86432190596432190c86432190c8c841a0cef833bddeaec841a0cef833bddeae804160b2382c8e466b)),
  (5218,.square (sqDigit 0x6432190c86432190c86432190c86432191206432190c86432191206432190c864321914c6432190c86432190c88f345a2db68b6db62f8f345a2db68b6db62fc82190c9243249244e)),
  (686,.square (sqDigit 0x6432190c86432190c86432190c86432191306432190c86432191306432190c86432190a56432190c86432190c87fc02009f8027d3e997fc02009f8027d3e99004f278759e1d4ea5b)),
  (4842,.square (sqDigit 0x6432190c86432190c86432190c86432190006432190c86432191906432190c86432190c86432190c86432190c89f5168b4aa2d2a95142912c9646259188c7c6432190c86432190c8)),
  (168,.square (sqDigit 0x6432190c86432190c86432190c86432191906432190c86432190006432190c86432190c86432190c86432190c814b9dcf3e73cfa7cdbb3aa5525254948a4b56432190c86432190c8)),
  (28,.square (sqDigit 0x6432190c86432190c86432190c86432190196432190c86432191776432190c86432190c86432190c86432190c80026d36df4db7dbe95c83d5eab17aac562fb6432190c86432190c8)),
  (102774,.cut (fun u => fastBit 23 u) (fastBit 0xffffffffff001701)),
  (19735467,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffff7f0000)),
  (481117,.cut (fun u => fastBit 21 u) (fastBit 0xffffffffff4ccd4c)),
  (4552026,.cut (fun u => fastBit 31 u) (fastBit 0xfffefeffff00007f)),
  (196221,.cut (fun u => fastBit 31 u) (fastBit 0xfffefeffff010117))])]
def value7 : ℤ × ℕ := (0xfa6bb84ac0000000000000000000000000000000000000000000000000000000000000000000000000008d1b7a1dc000184a4a4b60004caca872c0000000000000000000000000000000000000000000000000000000000000001f969c7a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fddfee97fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff39ced7b03fffda47a450c00000000000000000000000000058715bf16000000000000000468dbd0ee000000000000000000000000000000000000000766b7a990000000000000000000000000000759a53b2c00045237caf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c4fd23a7fffffffffffffffffffffffffff3a9272b67ffffffffffffffffffffffffffff68ad98d00004070391b000014668904dffffffffffffffffffffffffffff020e6db7fffffffffffffffffffffffffffe2282f3bffffeb8d8533400011e001b08000633ec32b800020d499a78000000000000000b0e2b7e2bfff86a3630f3fffd86ea4d8ffffb0e542357fffffffffffffff052c59a9e0000000000000000000000000000000000000000000000000000000000000004bcb0b43ffffcdf964e77fffdef95d7600004a2614e180000000000000000000000000000000000000000000000000001b596d65600000000000000000000000000022c1b0c38000000000000000000000000000000000000000f6f1c81f80004583618700000cc85a9de000000000000000000000000000000000000000000000000000000000000000c01740526000dba7f9f400003f2d38f400000f9f631bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe277ccad800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013f682607fff8ef7afc03fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0de648edfff8387c2685fffed106d8d9fff9522599edffef1986eb0ffffffffffffffff9d6c157b20000c1023113fffeb66de107ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcf9da50dfffffffffffffffb1bfd8a2bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7d13a498000068ed4427a000a0489aa23ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeb2a96434ffffffffffffffffffffffffffff7972b0303ffffef9566a7fffffffffffffffffffffffffffffffffffffffc5f371bde0000000000000000000000000000000000000000000000000001c716ce6ffffffffffffffffffffffffffffffffffffffff0fcf94a4bffffffffffffffff70ebccbffffb3d5a94da0000000000000000000000000000000000000000b8a07ee7fff9e0386a03fffc5aa43feffffffffffffffff494af552bffff89812193ffffffffffffffff1580d33ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb0e309c9c00076115fb9c000faae5da8a000aefa39463ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9f3b4a1bfffffffffffffffffffffffffffffffffffffffc4505e77ffffffffffffffffd8dfec51600009fb413040000000000000000000000000000000000000002e5616bca0005cac2d794000000000000000000000000000000000000000265654395ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3fd7903dfffdf9a75c73fffd95133735fffffffffffffffa9ac2be6ffffc7775e5cfffffdb2c524a000000000000000000000000000628b78f1c00088abc5dca0000000000000003cb8fe6e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d9a62291fffffffffffffffbac13b6560007382d6f6a0006462d6c740000000000000002a1c75893fff4f59206060000000000000000000000000000000000000004a42e145c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e9b23bd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000740efe8bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a077f45e00000000000000022f148f060000000000000000000000000000000000000000000000000000000000000000000000000000000000000001110b1a4bfffeadebf32a0001fa4d3b74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,2782362111304)

def group8 : List Bundle := [
  (⟨9, by decide +kernel⟩, [
  (2490,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c80023d1f226432190c80528945676432190c86432190c80023d1f220528945670a1e4f32115964b33c15964b33c18970b974)),
  (7508,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c8abbf9fd306432190c8a042e17906432190c86432190c81ca492460282150a006432190c849a592cc17ebe9f4cf6432190c8)),
  (37279188,.cut (fun u => fastBit 23 u) (fastBit 0xfffffff7ff001701)),
  (76190,.cut (fun u => fastBit 15 u) (fastBit 0xfffff1f7ff170001)),
  (38009430,.cut (fun u => fastBit 51 u) (fastBit 0xfffff1f0ff10f771)),
  (4358224,.cut (fun u => fastBit 51 u) (fastBit 0xfffff0f0ff00fff7)),
  (9158975,.cut (fun u => fastBit 31 u) (fastBit 0xfffff1ffff000017)),
  (14611131,.cut (fun u => fastBit 51 u) (fastBit 0xfffff0f0ff00ffff))])]
def value8 : ℤ × ℕ := (-0x94407615fff25c8f2784000000000000000000000000000000000000000443caa1bc000d3357f08800000000000000055f4470bc0001073aa18200025fd9fdf80003023ae32600000000000000000000000000000000000000000000000000041c1dfa14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074f0d95a00000000000000000000000000000000000000000000000000005dcf68fe000312065a91ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe67a96aefbffff893d51e60004d0a26db9fff7fbbc80fffffffffffffffffffffffffffff81be08945fff98508a9d000042ca97cb7fff42bdfd96a00086a73adf7fffe7c37da5a000ca56d45b4000932211c5e0000c321feac000000000000000404a4ebe7ffffffffffffffffffffffffffff3af539bc00038b2f70bc0000e5742d4c000202fd36d40009a5a84f0ffff530cff5d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b69f9e0a0002257d6fe8000400ce38f800000000000000000000000000000000000000000000000000000000000000000000000000034f565310000000000000000000000000000617ba83000003ecbd99adfffffffffffffffffffffffffff858a9102fffff9e02d6f7fff350844efbfff5d0def6f60001c5f65e45fffffffffffffffffffffffffffffffffffffffffffffffffff514fe2707fff72e14bcb7fffbce0f337000056230af27fff8a46cdb280000000000000000000000000000000000000000000000000000000000000000000000000005c092e9c000000000000000000000000000008ba411e80000000000000000000000000005b57a962ffffffffffffffffe3a3cdc63ffe76300f8b3fff507f20a280000000000000004bebaa103fffffffffffffffffffffffffffcfeeb69a000023880cdf00005e3c927740002044a720400000000000000005eded75600000000000000000000000000008be6a561fffdc61dd278000352824aee00000000000000024ef6522e000906832cd400000000000000000000000000000000000000096b5d49cffffefadff7e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000002589e848800078d99c20bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd015b558ffff97897acf5fffffffffffffffc8cb580100000000000000000000000000000000000000000000000000000000000000005054df18a0008f97e4ab8000070ddde5fffffffffffffffffffffffffffed702255bbfffffffffffffffffffffffffffeb0692925fffe745855e2000222bbdfeffffffffffffffffffffffffffffffffffffffffffffffffffff282ca408800028fe99e7000099729bcb80000000000000008940f532c0003e2d4ab220005b61336d3ffffffffffffffffffffffffffffe801d87800070a1de6cc00000000000000015f2c3fb40005513e53dbffff0b365aa60000000000000000000000000009ada68174000000000000000121a430b7ffef36965ad3fff300d76ca400052d9ebd4fffe1151a4e5c00000000000000000000000000000000000000000000000000000000000000056f028c180001f7a7b617fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8fdac5823fffffffffffffff8bb559005ffffffffffffffffffffffffffff0b8d36d5fff3fcb1c4b7fff5ebcb1232000000000000000000000000000000000000000000000000000000000000000929f3da6800024884a203ffffe88eecca0010dda0a337fffffffffffffffffffffffffff66cc34d2dffe772fcec3ffff8fbc27a91ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff86f71d0800000a7e649c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a46236e40000000000000000000000000000000000000000000000000000000000000000000000000003c64d6e75fffffffffffffffccae32e9ffffbbd77afa00000000000000000000000000000000000000004fac235f20001ef4e70ee0000000000000000000000000000f39da66600039030f6b40000000000000001376700cdffffffffffffffee87dbe97c0000a392b6800000000000000005960e4a580013cbab484c0000000000000000000000000005f38d6d4c0000000000000002d7d782480001f7842b3000006500873c0001a4ba238000022c0ed07400021e601bbfffffffffffffffffffffffffffffffffffffffeaf449abb80000000000000000000000000000000000000000000000000000000000000000a392b6800008af09ae040000000000000004c9f92f7bfffecddad44200002976c4840002eb775eec00000000000000000000000000074a6b1f340000000000000000000000000009d9a4b687ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff488140a3ffffa01fda83fffffffffffffffffffffffffffffffffffffffd7c47c2c400003f9afdb5fffffffffffffffffffffffffff14221194000000000000000000000000000000000000000099b6fe36c0000000000000000000000000000000000000000000000000000000000000000000000000003677eb0ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033024ed40000000000000000b664b7fa00068926d3c7fff45c666004000656937e3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005082a6cc00001b08d7ca0000000000000000000000000000000000000000000000000000000000000,6816400522992)

def group9 : List Bundle := [
  (⟨10, by decide +kernel⟩, [
  (20979161,.density),
  (28772,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c8643208b076432190c86432065616432190c86432190c80110c1a72069c804bc21354fb193ec65735b503b1171a45c69cf90)),
  (36234883,.cut (fun u => fastBit 23 u) (fastBit 0xffffffffff001701)),
  (283789,.cut (fun u => fastBit 49 u) (fastBit 0xfffffdfcff40fdd5)),
  (17242507,.cut (fun u => fastBit 31 u) (fastBit 0xfffffcffff00007f)),
  (16665555,.cut (fun u => fastBit 45 u) (fastBit 0xfffffcfcff0f0f0f)),
  (35679354,.cut (fun u => fastBit 31 u) (fastBit 0xfffffdffff000055)),
  (27619036,.cut (fun u => fastBit 49 u) (fastBit 0xfffffcfcff40fffd)),
  (23907895,.cut (fun u => fastBit 41 u) (fastBit 0xfffffcfcffd554d5)),
  (8893866,.cut (fun u => fastBit 15 u) (fastBit 0xfffffdffff170001)),
  (33819705,.cut (fun u => fastBit 45 u) (fastBit 0xfffffcfcff4f0d0f))])]
def value9 : ℤ × ℕ := (0x1612958101fff9f8d89acbfff4d88343effffffffffffffffffffffffffffa8ea9fa89fffc6ccfb43a0001374956bbfffcd3dd4025fff9d98591040002a435568ffffea0fac5620005d071d6e5fffd492c5ad800033ade13dbfffd10f367920003744546cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff63543e27ffffffffffffffffffffffffffffffffffffffffffffffffffffaa5bad160000ad226337fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7c755aa53ffeefb0b1df7fff7413e80bdffebe4be2229fff2890d3713ffffed1507e7fff65f66f88bffcf10d10c89ffdff94bd327fff636d5328ffff15aa84a7dfffa61d1b27dfff8bb071c51fff02e4968800002f14634900005d319d08dffffd31bab29fffa6c4a453400014111680e00000000000000048a10629e00038d2f8697ffffffffffffffff47aaa3d2000cda6437c3fff9c39ee03bfffffffffffffffaa7743847fffffffffffffffc2616eb740000000000000000000000000008cbe001aa0000000000000005fb2c231c0006c2c1dcbc00029f6ae0a2000000000000000000000000000000000000000000000000000002483c1e0000000000000000000000000002b8b8b5640004af3d4a4600000000000000000000000000027e56c07800040e9b4ff5fffe3d145f760009936fa7dc00030c0b2f500000000000000009c6db3376000000000000000144d72751fff765a6598dfffcf6173a420016417bcd43fff8a497e24c000670968da0000000000000000000000000000000000000000000000000000000000000000178c3ca75fffffffffffffffec1f95ec5fffffffffffffffffffffffffffb23ee2ed2000000000000000000000000000ae152f423fffffffffffffffcd4b5c6d200108e3668ee000000000000001cc31ba52a001244c1abe5fff96412a902000586d5a4ac0006951077b000044049c9340007e04c799ffffb99f8c50bfffffffffffffffffffffffffffd8edc8aeffff801078ece000000000000000000000000000244d496ce00077ee77c820003d0db7b8a00068734efea000000000000000000000000000000000000000aa97366b80007b99e817ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddc603cbdfffcbfa65d5ffffc9003518000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011317826dfffffffffffffffffffffffffffdef3ba02e0007670205ea000e1077c5b8000133bafcc400040458ea7dfffffffffffffff632e3136bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6ef704777ffff328b05a00007deb4d80c0000000000000004f33d4b780021145c2dac00046291b412000fd70fe974000bcae79d84000b6f09329dfffad9d99280000d105a5a7e000357b77cd3fffcc002f59000025e94a6600002344b0bc3fffbf3095559fffa0283ef70000c5e289016000fd4d1ffb1fffff2093b480007e7704656000170c17913fffba8a975e1fff55b557e4400047a044d0600068b06031c0001fbb50f50000a918c35c7fffdedb886ca0000794998c80000e49b20c00008e6ddca6dfff2325065c8001c8e01389bfffe29a3ae960002b531d75a00058b81df280007bf644cebfffffffffffffffffffffffffffffffffffffffffffffffffffd93bfc95c00003c21b1a7ffecea093d94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd5d53f23fffd448b9c1600000000000000000000000000002b8259f3fffe8f3ef9080002112e8573fffffffffffffffffffffffffffffffffffffffffffffffffffe020a37c80005be5bbf740002702d12480002fa99d543fffb2627001dffea85339f83ffef23ad878bfffffffffffffffe9a50c304000e333d827c000000000000000000000000000736e3ee7ffffffffffffffffc4fcae59a0000b7d0aa8bfffffffffffffffe60292412000000000000000e9ea81c21fffffffffffffff781267ffffff8bad46813fffffffffffffffd1ef29f1dfffeefedc58fffff9f87ef9e00022467ae95fffffffffffffffffffffffffffffffffffffffffffffffffffa2ab6b310000000000000000000000000000c2be8c872000000000000000000000000001793666b0bfff79bd5dcabfffffffffffffffefae390c4000000000000000063102f70000b8dc3f2bc001392e3f4f3fffffffffffffffd79ed8b6c00022c522d2600044f1180e3fff4f0e65619fffb95f762cbffedd04f05e400124770b7abfffd6b3ef463fffabc16cdbffff5efde0543fffebde5cb77fffc8c7abd07fffffffffffffffdeab429b9fffe4db3adabfff99865f8affffffffffffffffffffffffffffdf36284c9fffd0454252bffed49662a03fffc1aa7180fffff1956d7bffffea15b53a0000554e2ad26000283d11479fff52311430ffff7ac11b7bc00094d7bcb7800175b504d8000050bba858e0004c32c749e000b7f2484f7fffffffffffffffffffffffffffffffffffffffffffffffffffe74a391260010f01d2a8dfffc446a1a2bffffffffffffffffffffffffffffffffffffffff631aec71fffd97bea323ffff53af974e00005248a7080000000000000000000000000000b1d94ed7fff7ba9529600000000000000008259ec14400016fc38af5fff6f5e955effffffffffffffffffffffffffffed86aac2dfffffffffffffffffffffffffffe42be945ffffffffffffffffffffffffffffffffffffffffffffffffffff5db95a73000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071964e6e00000000000000004618712effffffffffffffffffffffffffffffffffffffffffffffffffff95d66d14fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe983694bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0b36b8a3ffffffffffffffff031ba37e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9768956471392)

def group10 : List Bundle := [
  (⟨11, by decide +kernel⟩, [
  (86,.square (sqDigit 0x6432190c86432190c86432190c8168542a006432190c85428d469f6432190c82e8b058616432190c86432190c8743b5daf140984c284b1deef79087cbe5f0c99d92c92f6432190c8)),
  (4,.square (sqDigit 0x6432190c86432190c86432190c86fa351acd6432190c866af178c96432190c8c831d8e6e6432190c86432190c861b51a8c7a6321908d58c0e06c32232191030032593226432190c8)),
  (4902,.square (sqDigit 0x6432190c86432190c86432190c84e28543486432190c84e28543486432190c81cbb1d90b6432190c86432190c84e28543481cbb1d90b4e28543481cbb1d90b1cbb1d90b0040a043b)),
  (4,.square (sqDigit 0x6432190c86432190c86432190c8a12190c006432190c82742a15906432190c86432190c86432190c86432190c82742a15906432190c8a12190c006432190c86432190c86432190c8)),
  (77834,.cut (fun u => fastBit 63 u) (fastBit 0xfff0f0f1ff01011f)),
  (40410732,.cut (fun u => fastBit 15 u) (fastBit 0xfffff1f7ff170001)),
  (12113437,.cut (fun u => fastBit 63 u) (fastBit 0xfff0f0f1ff010117)),
  (8934266,.cut (fun u => fastBit 47 u) (fastBit 0xfff1f0f0ff1f0107)),
  (16204,.cut (fun u => fastBit 63 u) (fastBit 0xfff0f0f7ff00007f))])]
def value10 : ℤ × ℕ := (-0x46f237e8800000000000000030f834b30000000000000000000000000000000000000000000000000000ac40beec0000041dc761800033557922000000000000000085831dc6800000000000000029a97c34c00012dbb52940005e45530f80000000000000004122992f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d3cfa2880000000000000000000000000000000000000000000000000011e429b91ffff8d196b4e400000000000000000000000000042c06cc6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000063868e76000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008acb4a100000000000000000000000000000000000000000000000000000000000000000970425940000000000000000000000000005d76bea280007c365b8c400000000000000000000000000000000000000000000000000000000000000014029a798000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000409366abffffffffffffffffffffffffffffffffffffffffffffffffffff557b8f4180000000000000000000000000000000000000000000000000011e251335000086c8eabd00003284c782ffffffffffffffffffffffffffffffffffffffff5d9c75307fffcb181b00400106dd2737ffffcdde36880000000000000000000000000000000000000000dcdd77b48000000000000000000000000000000000000000af3a644400023e7f6e600000000000000000000000000000000000000000000000000000000000000000000000000000048eed3f80009e5defff00002951fcd50000201b222f80006c47e0c2800004c6f29b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030f834b2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7e876e28bfffba8b76207ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe8d17b821fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffecee85d81ffff35f03a607fffd773f51340000000000000000000000000000000000000000000000000000000000000000000000000003284c782ffffffffffffffffffffffffffffffffffffffffffffffffffff7a6b17827fff67d00b5d0000000000000000000000000000bd37aa25000055b133527fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6537bfaebfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3cc58cec7fff9a49d5e67ffeea42b9b97ffdeeb930fd0000000000000000000000000000443e1af6800090ae170c80000a6666204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000de944bac8001582b614100000000000000000000000000000000000000008e7ec94fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000001247a32a3ffd50466f49000000000000000000000000000000000000000103fa595dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe90b78fc5ffffffffffffffffffffffffffffffb053de800000000000000000000000000000000000000063868e760000000000000000000000000000000000000000000000000000585af6d680000000000000000000000000003b18ccc3ffffb4ba3155000000af8cc97fff892ba7ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ade8c7a900000000000000002533b2738000484a0d2c8000ee9676b0ffffffffffffffffffffffffffffd7b2d3b07ffeec6f3e96800003739f201fff4ca0784300007519817c00005681eb815fffe8f990f43ffffffffffffffe99718364800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080a87c34000064135626fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdc51874c0010215714f0000263dc1cb40000f07bf53c000000000000000000000000000000000000000000000000,5586832237798)

def group11 : List Bundle := [
  (⟨12, by decide +kernel⟩, [
  (13990019,.density),
  (8478,.square (sqDigit 0x6432190c86432190c86432190c8071b4daa46432190c86432190c86432190c85e150a8006432190c86432190c86432190c85e150a800c148e46ec6a4f279906a4f279906432190c8)),
  (2398,.square (sqDigit 0x6432190c86432190c86432190c80290c86a76432190c86432190c86432190c83ab41a0fe6432190c86432190c86432190c83ab41a0fe0290c86a73ab41a0fe3ab41a0fe0abe1f190)),
  (2472,.square (sqDigit 0x6432190c86432190c86432190c85d26130616432190c86432190c86432190c87cb1d8ec26432190c86432190c86432190c87cb1d8ec25d26130617cb1d8ec27cb1d8ec2c83a1d107)),
  (172,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c88f64321456432190c86432190c86432190c839000004b6432190c8511c0e0917748240ff6432190c8)),
  (1944,.square (sqDigit 0x6432190c86432190c86432190c8640cabcc86432190c86432190c86432190c8640deb2c86432190c86432190c86432190c8640deb2c8640cabcc8640deb2c8640deb2c86400320c8)),
  (101180,.cut (fun u => fastBit 51 u) (fastBit 0xfff0fff0fff17711)),
  (3127483,.cut (fun u => fastBit 27 u) (fastBit 0xfff1fff7fff01071)),
  (4653,.cut (fun u => fastBit 59 u) (fastBit 0xfff0fff0fff110f7))]),
  (⟨13, by decide +kernel⟩, [
  (41946,.square (sqDigit 0x6432190c86432190c86432190c864320c8096432190c86432190c86432248a3643215a486432190c86432190c86432190c89228d5a48c85168edda3b75c0b9bacc220f4883d23c7f)),
  (1098,.square (sqDigit 0x6432190c86432190c86432190c86432006b36432190c86432190c864320cc796432010f46432190c86432190c86432190c8331e410f418db5bd036f40c499038db638bb8e2ed1b53)),
  (115276,.cut (fun u => fastBit 55 u) (fastBit 0xfffcffcdfff11703)),
  (34262908,.cut (fun u => fastBit 27 u) (fastBit 0xfffdfffffff01071)),
  (605720,.cut (fun u => fastBit 27 u) (fastBit 0xfffcfffffff000ff)),
  (28069383,.cut (fun u => fastBit 55 u) (fastBit 0xfffcffcffff00f0f)),
  (3293811,.cut (fun u => fastBit 49 u) (fastBit 0xfffcffdcfff4fdd4)),
  (239951,.cut (fun u => fastBit 15 u) (fastBit 0xffffffdffff70001)),
  (12454502,.cut (fun u => fastBit 55 u) (fastBit 0xfffcffcdfff01f07)),
  (4608530,.cut (fun u => fastBit 55 u) (fastBit 0xfffcffcdfff00f0f))])]
def value11 : ℤ × ℕ := (0x2239de36400083fab710dfffffffffffffffeafc6760600000000000000000000000000000000000000000000000000037f2d72bdffffdaef21fc000000000000000000000000000000000000000000000000000330cf3803fffffffffffffffffffffffffff938d100520000000000000000000000000000000000000000000000000000000000000000000000000000ef43051e000000000000000000000000000507a6d48a000123483ae600000000000000037eb9eaa60000000000000007b44bb2de0004da6a13fe0000fa8e144000000000000000030dcce00c0000000000000003b7b46658000ea19937d3ffff34f847e7fffffffffffffff89d71c3fc0000000000000005ed7f1c20000695122782000a537118fdfffffffffffffffffffffffffffffffffffffffffffffffffffe7114bb5dfffecd2cf0a6000c24ff1219fff76e42fc6a0001719a2f600000000000000003365b8a61fffffffffffffffffffffffffffffffffffffffb0ebd27700002f01fd12dfffb741dc6b1fffffffffffffff5e40c9c360000000000000000000000000000000000000001c3d5003bfffffffffffffffadfb386d2000563eb6a23ffefe7e3129000045b85db900000000000000000000000000006202bb9d4000000000000000f68a79d02000b56c3d2de00000000000000049780ae6a0003b3a9c052000020d8b4bc000000000000000000000000000153b71a08000335eb896600004375da29fffe160550a7fffffffffffffffffffffffffff8ca83bbfc0000000000000000000000000000000000000001072f2aca0000000000000000000000000000000000000000000000000001b25b988000000000000000000000000000049780ae69fffe93ff8ae5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff897b3c18dfffa727683d60000000000000005e29b9e81ffef0edc7fbdfff8f3787657fff7faa59e0bfff38d7d7ba9fffdab1a4c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c5d7c30dfff522f5462a0002d8cc610e00092eb61d40000c3413162c000d0805201a0001c8f79e0c0000fe7aa6cbfff963947f54000000000000001020f9287a000312c758660001fd3c238000024a6616080003dcde5737fffffffffffffffb14b06097fffe0532e61dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbcbf298e7fffffffffffffff8f1d829bfffff053f63be000000000000000389f49ccc0000000000000001667cd07fffef19291a19fff6ff1cc619fffb47743f25fff9c58e8481fffffffffffffffe3d383223fffffffffffffffffffffffffff2e9a5d83a0000fd9f21620003c59739f1fff643c8ee83fffffffffffffffc429a94a4000000000000000000000000001018e859b20011f8083ebc00084f82ebe7fffde7c8276ffff2ab78e13c001654c7a5edfff09f131a5400136224623c000db6f6f09bfff402c3f974000ae677d4760006ab1048d0001105233528000086bca8adffff481a688e0000000000000000000000000008a5b16259fffffffffffffffffffffffffff9fbb212dbfff7bc8d1a6800000000000000000000000000020e2508bc0009c8ae2fd8000005a1e43e00052721976c000000000000000005a1e43e00000000000000043d5abd76000000000000000000000000000000000000000000000000000000000000000102c12e87fff82d579ab2000000000000000000000000000000000000000000000000000000000000000149770213fffffffffffffff8e04cad6bfff9caa3ec1dfff5bf030cd9ffea243d0bd3fffb38c42133fff9c9f5bea7fffffffffffffffffffffffffff3182bfc1bffd225c0670bffecc098230e0000000000000000396d55cbffed7cde5b37fff9ca72b8d9ffe66ee85a59fff4979f7123fff9f4d13bc1fffee739fae9fffc908e67fdfff061ac3909fffffffffffffffa5495c6b1fff3bacc93d3fffc1c72b67dfffffffffffffffb4743538a00000000000000012f5eaeec0003af9a2638000000000000000328712ed4000000000000000e2a2d1ee5fffdac6e0cba00074d58f88000088c02d36a0000000000000000000000000007412006b800076f79f8a200025b0ef249fffe274a009e000000000000000097e367f9ffffffffffffffff8781d8bc000236ed5945ffffd0e03801fffd54f20f8600006055e40ffff3caec5739fff3a9875663fff8030c60ac0005030ab40ffffa50f9ad460000000000000000000000000004ed731438000c36a87b840000000000000005ac8794560002128836cbfffcd4addc220003f2236113fffc6b0763c20009d6a4884400057fcf0b7400000000000000032d2dfc2a000259f7123ffffb5286e8bffffe9abd1d91ffffe4c40b4e00000000000000053f0d22c7fff7c3085f64000000000000000000000000000278b509c40006f5379029fffca0b65158000d14302d46000440b742d60001849beabffffffffffffffffeb031b7680000bb1b70580003005834dbfff8e2cb251a0000000000000000000000000000000000000003b00e963800000000000000026e18ed9c000763ef8e9c00027a34e33dfffffffffffffffffffffffffff9f5ee2119fffffffffffffffffffffffffffffffffffffffffffffffffffd3eff5c34000000000000000ca6368de9fffffffffffffffffffffffffffc07c7453ffffb9c88f2b3fffffffffffffffffffffffffffffffffffffffe195dfe03fffffffffffffff9789e0767fff612f80a120003222b7a81fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1dff4f6e00000000000000000000000000000000000000000000000000075115a1aa0000000000000000000000000001954b768a000f0d7cc61a0008e94c678a0005a6029345fffa57ed73c8000fb0887d57ffffdc34a820000f871dfe1800000000000000058444ce66000000000000000000000000000000000000000000000000000c26139eec001222055aca0001c06b225e000ec0d04cea0000000000000000c2f3cea1ffffffffffffffffffffffffffffffffffffffffffffffffffffb7f248ec0004fa9fe976000000000000000cbb0e612a00000000000000000000000000000000000000010a15dca8000105d5564000010a6f8c6e000000000000000000000000000320de67aa00020bcf1a2e00003af0ab08000041efddb6000000000000000000000000000000000000000000000000000000000000000000000000,9504325914076)

def group12 : List Bundle := [
  (⟨14, by decide +kernel⟩, [
  (18304996,.density),
  (25056,.square (sqDigit 0x6432190c86432190c86432190c86432306836432190c86432190c86432190c864322e07e6432190c86432190c86432190c8a917e9ada652d2b6958325ab8558325ab855a91832094)),
  (21860,.square (sqDigit 0x6432190c86432190c86432190c864320ce7a6432190c86432190c86432190c864320080b6432190c86432190c86432190c8994a3214c7427993334eb0dbed64eb0dbed673aa1991c)),
  (187858,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70001)),
  (159934,.cut (fun u => fastBit 51 u) (fastBit 0xfffcfffdfff07551)),
  (485800,.cut (fun u => fastBit 37 u) (fastBit 0xfffcfffcffff4f0d)),
  (25190461,.cut (fun u => fastBit 51 u) (fastBit 0xfffcfffcfff17333)),
  (11557299,.cut (fun u => fastBit 49 u) (fastBit 0xfffcfffcfff4ddd5)),
  (28356630,.cut (fun u => fastBit 27 u) (fastBit 0xfffdfffffff01071)),
  (15241324,.cut (fun u => fastBit 45 u) (fastBit 0xfffcfffcffff0ccf)),
  (15661627,.cut (fun u => fastBit 49 u) (fastBit 0xfffcfffcfff4d555))]),
  (⟨15, by decide +kernel⟩, [
  (20915324,.density),
  (17780,.square (sqDigit 0x6432190c86432190c86432190c86432191676432190c86432190c86432190c8643ad91406432190c86432190c86432190c864321d7402e05c2e00159c0e098159c0e09867c9e4f2e)),
  (24,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c8641e590cc6432190c86432190c86432190c8643222ec46400320c86423a04c86423a04c86419e52c8)),
  (459551,.cut (fun u => fastBit 51 u) (fastBit 0xfffefffbfffc7333)),
  (56818549,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0001)),
  (355571,.cut (fun u => fastBit 25 u) (fastBit 0xfffefffffffc50f5)),
  (1440266,.cut (fun u => fastBit 17 u) (fastBit 0xfffffffffffcf550))]),
  (⟨16, by decide +kernel⟩, [
  (20664,.square (sqDigit 0x6432190c86432190c86432190c8643202ca96432190c86432190c86432190c864320721f6432190c86432190c86432190c864320721fae4562d198b465b9648b465b9646e59000bd)),
  (3996,.square (sqDigit 0x6432190c86432190c86432190c864320da006432190c86432190c86432190c864321b2ae6432190c86432190c86432190c864321b2ae293ddbefe6fbf9eabd6fbf9eabd7aaf6a32b)),
  (1480,.square (sqDigit 0x6432190c86432190c86432190c86432016756432190c86432190c86432190c8643213f6d6432190c86432190c86432190c8643213f6d5433d430550c14569750c14569715a5c013c)),
  (8954,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c86432090006432190c86432190c86432190c86432291906432190c86432190c86432190c86432190c8)),
  (161986,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0001)),
  (107767,.cut (fun u => fastBit 49 u) (fastBit 0xfffcfffcfffdd555))])]
def value12 : ℤ × ℕ := (-0x6eff71c001cfa608457ffffffffffffffffd62d0ff800000000000000000000000000000000000000000000000000124f0cee64001172745afe000a99143f0bfff994cc202400000000000000086a3f6dcc0003263778f3ffff5f4ad843fffffffffffffff5532b095fffffffffffffffffffffffffffffffffffffffff29c89753fffffffffffffffcde5cbb780000abe9fa13fffffffffffffff41b7900bdffffab891abdffffbb18f177fffffffffffffffffffffffffffc82e6b7660002d1f47bbbffff6e18bb4dfffffffffffffffffffffffffffffffffffffffe074bf5d8000175133a1a001aed69b269ffff662dccd3fffd4886f633fffec51d5987fff74333f481fffcd673fa380003f1f808ac0001441731c80000000000000000291003c8000000000000000000000000000000000000000000000000000709067e0ffffcf62350dbffffd62d0ff7ffffffffffffffff4e42bb5a00000000000000000000000000000000000000047d50e9740008c04d4f1ffffffffffffffffffffffffffff3c2975f97fffffffffffffff3f5ad004dffff07d4e7f1ffff1f9e2c87ffff5ea649840000fea28e9bfffd2ce70c620000000000000003a2db1579fffe47bc9039fffab7840021fffd8d70c68dfffdee034a5e000045692883fffde1d5c789fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbba5e8f6000367b926b3fffe1e57312bffffffffffffffffffffffffffffffffffffffffb00e9cc5fffffffffffffffe3910b657fff696da8723fffffffffffffffffffffffffffe60a9dc11fffffffffffffffffffffffffffffffffffffffffffffffffffdee03b65dfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3a93b1a800000000000000000000000000124b1ba513fffe4340398000000000000000000000000000000000000000095e51cc95fff9e7f48c0bfff30c5e5a3c000000000000000000000000000000000000000000000000000927f6884ffff34ed340d5fffffffffffffffc4e3e177bfffffffffffffffffffffffffffffffffffffffe2a0eab49ffff46b409e60003b4550d2c000000000000000000000000000dac715517fffd51a4516dfffffffffffffffffffffffffffffffffffffff73fe9b72ffffffffffffffffbfc8b0dbbfffffffffffffffe26fa13860004b48b09edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd05d3ace000016d06b8c00000000000000050071f8b600039834e0a40000931eb586000e570389dbfffb57f8c6b3fffff13fbdc7fffcb9a9841c0002a1d2219bfff9969b057e000df4e7ee55fffe70ee8a00000a96caab01ffffffffffffffea37b07716000f57f24a100005b858d5d9fffffffffffffff956f664520003121a69bffffffffffffffffffffffffffffc7c1763b0000068199b3dfff8191886be000847a5bdd7fffee11a4dcdfffe3f07c857fffea34a1294000ce64ce2bbfffffffffffffff657cdfccbfff3dbdb3c480001bee5e7f7fffc254c1b000000000000000003f117f173ffff41644bd7fffc82a605ea0004a3aa00d40000391375b4000000000000000f0aede7680004354ac76bfff5ba2b15880000000000000008cf2c4a28000d385a709ffffffffffffffffdedfe1bf9fffc3e76b46fffecdbee0d9dfff912d6552a00000000000000000000000000066d046c1000000000000000000000000000104a5b8aafffffffffffffffffa3bb1678000114fff22bfff6c114b049fff9cf80a4bdfff015ec9f5fffe2cfad4d6c0000000000000006462d0a420010aa82736e000b6653026e003957df1bfdfffefd5805a400123315e6420007531635fe00033f416cf6001e426cc90dfff59d048561fffd9510ef34000097d942a1fff67d548d8000036eb1f19a0007c0378febfff7acfe9eb00000407b664800253bbcace400031e3ea2800020710a9d1ffff64bd8d1b800120051e217fff9cb6180900000000000000006efcd8b8fffefad9cb2d000062806cdb7fffda92b359c0000000000000000000000000000000000000006aa3cee7200065e63cff20003d758513dfff659d25b69fffff090282400009d7b46ee00100856ab2e0016e76bf38a000fca45913e000048002b620003f3a44f9200017dd2e031fffaef537b67fffc39352b19fffd0b2e05c7fffdeddee427fffdd60b6c13ffffffffffffffec6f27fe01fffaf95ac347fff9a3dd568dffff1a278feffffab927c511fffffffffffffffffffffffffffffffffffffff9e60a8eac00000000000000000000000000000000000000020a7fae5bfffe5f7b820c000305aa8eca0017ccf7ceb000097a9939f7fff8f765a0f5fffd5b17c544000c091832280012685ac387ffef3224488c000682309f8fffffffffffffffffffffffffffeeb66cc61c0008e5fc31d7fff5a6cf356ffffffffffffffffffffffffffffffffffffffff45ae11a9dfffb336bb1ebfffffffffffffffffffffffffff1b7df7d7ffffe23b66302000d6ea6c14c0000000000000007c5a9e0a00000000000000004e1685c7600028de2f147fffe35b6b967fff9d0f6451ffff274e138cffff6e3ec7200000c654314bffffd11154417ffff6d359af3ffffffffffffffff6067158bfffeee2ae0d9fffba4727555ffffffffffffffffffffffffffffffffffffffefcb27df4e0000000000000000000000000006eff40e8c0005ca858ffdfffe8ebd9443fffd1da483f3fff77b07c27000000000000000012c44e3f7fffa6afcf340000077f2db57fffc9b8ea45c000677755ec800066aa8a6a1fffffffffffffff7ad6e7f6ffffb72cb1c3e000000000000000000000000000000000000000396aed57e0000000000000000000000000000000000000009d05b548bffffffffffffffffffffffffffffe07245e9ffffb5c82c9ffff5e7aac75dfffd30b0c58ffffa44de82e7fffcc63aeae7fffffffffffffffaea4633affffe9a85542000066f1559fc0003f0d8a666000787bdfb27fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbbca568fffec9730eed9ffed24a8401fffff92d8d6a80001af5a3a8bfffea9c35137fffcff105f57fffffffffffffffdbf45a499fffe6def3afffff506062f8800004ca090d6000014314b29fffafd3b80fa0016f4b9b733fff7aa723ecffffffffffffffffbc18d04f7fffa2e0c4f48000000000000000043cc8ffa000000000000000238a5736000087f0e818c0004a487e9cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11581656608388)

def group13 : List Bundle := [
  (⟨17, by decide +kernel⟩, [
  (24586526,.density),
  (14632,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190d06432190da6432190da64321913c6432190c86432190c86432190c868369b53c001bcde8837a6934af37a6934af442bd5eff)),
  (161890,.cut (fun u => fastBit 15 u) (fastBit 0xffffeffffff70000)),
  (40795242,.cut (fun u => fastBit 47 u) (fastBit 0xffffeeeefff71111)),
  (76130,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0000)),
  (3840915,.cut (fun u => fastBit 15 u) (fastBit 0xffffeffffff70001))]),
  (⟨18, by decide +kernel⟩, [
  (11858511,.density),
  (3920,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190db6432191656432191656432190ac6432190c86432190c86432190c85a8ac56e46464321240032190c60032190c63632994c8)),
  (1402,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190b96432190616432190616432190006432190c86432190c86432190c86bcbe5f906445228ac3e321918d3e321918d7200c06c8)),
  (170,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432191906432190f06432190f06432191176432190c86432190c86432190c80028140796426934fa7b32191227b32191224b1b8dcc8)),
  (7642,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c864321907664321911a6432190c86432190c86432190c86432190c86453884c8645447ec83a3e000678e64131296459c52c8)),
  (56940,.square (sqDigit 0x6432190c86432190c86432190c86432190006432190d96432190a86432190a864321909f6432190c86432190c86432190c86caa1509fa0cb65afc96c0a04e296c0a04e27e389c4c2)),
  (16828,.square (sqDigit 0x6432190c86432190c86432190c86432190796432190856432191036432191036432190bf6432190c86432190c86432190c842c0e06bfc822512ef449e8f517449e8f51777c5e2ea0)),
  (3108,.square (sqDigit 0x6432190c86432190c86432190c864321906964321909a6432190816432190816432190f36432190c86432190c86432190c84d20502f3502311800464261335464261335004d66af1)),
  (19402990,.cut (fun u => fastBit 63 u) (fastBit 0xfffeeeeffff10117)),
  (915422,.cut (fun u => fastBit 17 u) (fastBit 0xfffffffffff4ddc4)),
  (119265,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0000)),
  (3718907,.cut (fun u => fastBit 15 u) (fastBit 0xffffeffffff70001))])]
def value13 : ℤ × ℕ := (-0x8231b307fffffffffffffffe05c1958ffffffffffffffffdcca308bbfffdcca308bbfffcf86bbb3fffff5b7a65f20000000000000000000000000000000000000001ff07b08ffffbc1699ba7fffda164ff67fffffffffffffffffffffffffffdbdeb2c2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcbcdf835ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcdff93077fffffffffffffffffffffffffffffffffffffffffffffffffffcc490dfaffffffffffffffffffffffffffffffffffffffffda7bc4607fffffffffffffffeac9decd7ffff00b056a7fffdcb7e4943fffcf508951ffffd32bbbde8000000000000000ff4163a97fffef44dd067fffcfd50c6cffffffffffffffff22678710ffffffffffffffffffffffffffffffffffffffffd6175b11ffffbf3963eaffffb6c99425000000000000000000000000000070c6d9248000d0fd13f50000758f2fa1fffff367cabb000050e7ae074000d7b8cf640000c3e20b2cbfffb9077530ffff7b295b12800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012dcd3bfc000079ab33fffffffffffffffffffffffffffff2fcb7b553fffffffffffffffffffffffffffa06220ffffffffffffffffffffffffffffff8f16daabffff55459bc7bfff66cbfc9cffffe4cb43eb40000f16979580001bb3dc067fffe021226bfffff047b80900005659cc1fffffe83be4b47ffffa408ce1ffff6db6b6287fffffffffffffffc00875013fffff3f1c5c40000000000000010cc5da2e0000149a71100000ce5ddb4d0000ed8d9ccafffff56233ad0001137f17df7fffe66535f68000651355e1000000000000000010d099393ffffffffffffffffffffffffffff4d0d348400000000000000025b16047bfffe44e2acfffff79226e9d00004b50d8bb3fffc8f03abaffffd42d7a87fffff30249e88000597dfb6d7ffeec39f23a7fffffffffffffffd42d7a87ffffecf55238ffff686ea9f33fff8e5846da7fff19c32c04bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fdf6e3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef6f3c96ffffe674eb727ffff32d789a0000000000000000000000000000000000000000b9dc58224000000000000000b7fce7dd7fffe32f0e620000000000000000f8471da90000000000000000000000000000b11b88c1ffffffffffffffffffffffffffffd7c9bd058000195a81c3ffffe0160ad5000000000000000000000000000000000000000000000000000097639ab0ffff6b8405b1400002b6432e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d5143b6a80000000000000004295b053ffffffffffffffffff9eae093fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9df21f3d40005e55f1abbfff09757e507fffffffffffffffffffffffffff92176795ffffec5a63937fffec5a63938000000000000000000000000000765d535e7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe8443778800000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cfd2903ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00b056a7fffda7bc4607fffffffffffffffffffffffffffffffffffffffd08891c54000000000000000000000000000cf6ad981ffffffffffffffffffffffffffffffffffffffff5bd7e6c33ffffffffffffffefbb74ace0001b2ee3684c0000000000000003de84c4dc00000000000000000000000000080ac61a0000136df5827c00012742318bfffea9c95c840000000000000001d23d353c000bc8e69cac00028ba8c8b8000305dcd7740005fee1aefbfffab6bf19780000924159340002da3c748bfffd5149032800206d317b14001098ca4b780004810f1077fff6f051b59800130112a6cffffffffffffffffffffffffffff1e7d8a8dbffe6a8e4138ffffffffffffffff3d430df27fffffffffffffffb4f788c0ffffffffffffffffffffffffffffb6c99424ffffffffffffffffffffffffffff0478aa4d000000000000000000000000000114d2846d8000000000000000de3bff167fffc84826030000ccb874227fff92f91aa1bfffd8b4c726fffffffffffffffdd17ecded7fffc65e1cc3ffffffffffffffff4d091465000000000000000000000000000010475aa4000000000000000000000000000000000000000012a86f24000034062134ffffe0bba27b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000001781a2584400000000000000000000000000000000000000000000000000001d8389200008cac423c7fffed31dd0dffffffffffffffffffffffffffffffffffffffffed31dd0e00005fc9f011ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffea9573d39fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff98416684bfffffffffffffffffffffffffffaa2d7a657fffffffffffffffffffffffffffe674eb727fffffffffffffffbeb8c842bfff43f028ddffff8eba1b867ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffee7860f0b3fffffffffffffffffffffffffff35ff9860bfff011053abbffe911f2edd7fffdd5887139ffee85d4c1c7fffffffffffffffd1dfb9528000152348727fffd94efd2d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6277200610454)

def group14 : List Bundle := [
  (⟨19, by decide +kernel⟩, [
  (29382,.square (sqDigit 0x6432190c86432190c86432190c86432190d16432190c86432190c86432191906432190a56432190c86432190c86432190c84ba7138d14fc02015f8240602f256b0d86bc458341a91)),
  (22236,.square (sqDigit 0x6432190c86432190c86432190c864321904c6432190c86432190c86432190c16432190896432190c86432190c86432190c8552814031c84de6ed49ab99cce1af40a04db7cbc5e29b)),
  (4472,.square (sqDigit 0x6432190c86432190c86432190c86432190b36432190c86432190c86432191296432191296432190c86432190c86432190c8002452282692f57abb2b12894f27e3399d5c1ab7dbf0d)),
  (65519689,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70001)),
  (7755083,.cut (fun u => fastBit 19 u) (fastBit 0xfffefffffff07711)),
  (143417,.cut (fun u => fastBit 53 u) (fastBit 0xfffeffeefff55555)),
  (12400505,.cut (fun u => fastBit 27 u) (fastBit 0xfffffffffff070f0)),
  (24816522,.cut (fun u => fastBit 55 u) (fastBit 0xfffeffeffff00f07)),
  (920340,.cut (fun u => fastBit 27 u) (fastBit 0xfffffffffff01071))]),
  (⟨20, by decide +kernel⟩, [
  (43920929,.density),
  (4912,.square (sqDigit 0x6432190c86432190c86432190c86432191606432190c86432190c86432190c86432191266432190c86432190c86432190c809395cb52459188cb20012493120012493122428d4745)),
  (17680,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86464000c8645845ec8646041ec8646041ec8646041ec8)),
  (4617618,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70001)),
  (125326,.cut (fun u => fastBit 23 u) (fastBit 0xfffffffffff07f00)),
  (17665019,.cut (fun u => fastBit 49 u) (fastBit 0xfffefffefff5d555)),
  (24600627,.cut (fun u => fastBit 19 u) (fastBit 0xfffffffffff0f710)),
  (55974040,.cut (fun u => fastBit 15 u) (fastBit 0xfffffffffff70011)),
  (37916510,.cut (fun u => fastBit 49 u) (fastBit 0xfffefffefff4d555)),
  (186411,.cut (fun u => fastBit 49 u) (fastBit 0xfffefffefff4ddd5))]),
  (⟨21, by decide +kernel⟩, [
  (74546,.square (sqDigit 0x6432190c86432190c86432190c86432190e96432190c86432190c86432190c864321906e6432190c86432190c86432190c86432320ec611b6126b849ae0691849ae069181a46b2ac)),
  (12138,.square (sqDigit 0x6432190c86432190c86432190c86432191606432190c86432190c86432190c864321911b6432190c86432190c86432190c8643217d830007476611d984a6d91d984a6d929b65e333)),
  (192,.square (sqDigit 0x6432190c86432190c86432190c86432190396432190c86432190c86432190c86432190e36432190c86432190c86432190c864320f2310014da6e569b95f4dc69b95f4dc7d372a532)),
  (111777,.cut (fun u => fastBit 49 u) (fastBit 0xfffefffefffdd555)),
  (147931,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0003))])]
def value14 : ℤ × ℕ := (-0xbf647dd4000dd9cc83200000021309740000000000000000000000000000000000000000000000000000000000000008a1e3e36600000000000000000000000000054e1d46dc0000faf81043fff7ec54f912000578d02684000583c5b61fffffffffffffffff0c32e83dfffffffffffffffffffffffffffe62d17bf8000000000000000060bbe3b9fffed25860cffffffffffffffffd3f6bc50bfffd034c17e5ffff1ec81d2000000000000000002dbc760200014e004347ffffd74a8dadffffa47d964bfffffffffffffffffffffffffffffffffffffffdcd8f4da1fffffffffffffffffffffffffffc4457cb29ffffffffffffffff667856cc0000000000000001075734de00023e8f9677fff97cc68d860000000000000002d6e65a85fff30af06dbc000330cb34b4000061c3417800033a8b8211fffffffffffffffeda0eed4a0000d5c33c80000002130973ffffffffffffffffc641db940000000000000000000000000000000000000002e9a4ec7a0004f93aabf200056f98e4860000000000000005e70622adfffe3c5ffb37fffff6bcada7fff160def64bfff6f2add29dfff3128e7617ffed50041820000871fbeefdffecd63bab5ffffffffffffffffc20fbfd69fffd487e8283fffe74ceb25a0000cdba96b60000e43ec6ec000000000000000059c4c4060001107210b800009e939111fffffffffffffffb3ccb58000002e2901da7ffff406752b800000000000000041ca95c0c0000000000000000000000000000fb37f0a60003590e5a140005c82693f400016aaf9831fffd0260095000025d022a79fff3b40e07840000d132d4f60002c78712bffffffffffffffffffffffffffffe74a743a1ffffbe01fd3e00017cc71e65fffd6ab779bbfff6ada1424dfffffffffffffffffffffffffff99fb12c500000000000000000000000000003a1ddee63fffbf50554a40001e888d978000229b8fc03ffffffffffffffd8ab3d3334000188bd3d1bfff4c26ff733ffe940d861dffffffffffffffff7d6aee3be000440f9a279ffff5c10d97c00068463cd0ffffffffffffffffea6654eaa000000000000000000000000000000000000000290bc1b1000044287e0dffffbd4831321fffb19ed1956000119e23ed00003181cdd0dfff327482e9400045333ad6c0002954e4daffffffffffffffff2f98d8b01fffffffffffffff9051d2e4e0000000000000004245a416a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000004301ed0460000000000000005aa334bea000d75c53fae0001f31bdf3400006ac207ac0004ee9c8eca000005ab006e0000000000000004469f125e0000e16789e0000bc66f719a00124bd24f5ffff780e22e1a0002de77861e0001340ab9d60000000000000003ea3d9fb4000000000000000f53af7849fffffaf4dfa4000a87a26295fffc0b34395e000000000000000af24c326ffffbb0c2fef9fff6b1b9581bffefd9a5680fffe5fe8dfa79ffe797d5895c00010b9ec93dfff97807b53a00028e0ca2e7ffee92112718000841895c7200069050f93c00024623d1b00006d873e3580014361912140004142cf2020001a7a46b4c0000c401bbdc0000000000000000000000000000f8d86d47ffeda3582983fff588801c25fff7c69d5ec2000e53f0f017ffda9f6d63cffffffffffffffffa23b2a25bfff9eaf439700007c6ae792bfffffffffffffff2a3a363f7ffffb7f1502ffff8f0daadafffffc2b05e1bfffffffffffffff9f01fd05c00000000000000037d072d580001d6567bfc0002730540f3ffffffffffffffffffffffffffeeaa9877120002f9a6d9ac00087571988800089159452a00184cf4d4e00019bb1ad69600077ed723a60002ec65c2f40000f6f81ef4000b00b65ecc00053101c117ffffb5f17769ffffffffffffffffffffffffffff1dc83b7a001075488f780004f605ffe4000762053b1400000000000000034484fa7000000000000000073d734a7a001800647f6400176ba27e92000302dfe3b000018cbcafc7fff6fdc703cc00072fbb9abdfff8d6e5e1a1fffcc0ca502a000415043e5a00058c78d91a0000000000000004cbb149de000cef755b100009fb13554a000000000000000415ec8505fffeb79be55800028e69b9a800155d842a60000b3aee291200027f7a2453fffa7a882d600003fcd8f4740008036b28c4000887756ab60000debbbe3c00027aa890ee0002e978254c00000000000000047c0c30de0000000000000007acc803c1fffa4a49724a0000000000000000000000000000c22ea5e4000000000000000036c70740000dace0a733fff3d7735fdc0000000000000002fd18f5120000f0b0a8dffff3d4105601fff09b01c745fff0c5e9e390000179ab986c000123ee63ce00000000000000054b4d5d09ffffffffffffffe79dc81265ffe6a0f910800000000000000005a1f2a056000715f29105ffffffffffffffef916979edffedb109ef4bfffffffffffffff49939ddba0002fc31f57dffe6fcd78a68000000000000000528e901a40007200d2110000ac6ae96ce0007aaedb9cc0008a1e3e3660002856c1e42000000000000002325a4667c0005d49a2ca2000000000000000000000000002a6cf08017ffdf5d3c904c0001f182ec60000f35020baa000b1e7877f20000000000000000000000000000000000000000000000000000000000000000000000000000811859a20000000000000000000000000012a85b2e3800228c9cf16dfff4e71a686c00057c56934c000a59486f120000000000000023bad18466000a3206e983ffff5b6840a800042b5221d2001273044c12000b21f639640014ec24fbbfffff197cd377fffffffffffffff7bc8a3e79fffffffffffffffffffffffffff7e7cf701800000000000000000000000000000000000000074b1abf77fffffffffffffffffffffffffff903466015fff768c353f1fff0e82c6f76000b10bea0400000872a3a03fff13db8cdb400095b0bb7000008a4f0d649fff51172ae0000215b4e95700002f0c24866001559de7f51fffffffffffffffffffffffffffffffffffffff8bb11574bfffffffffffffffdcef4beefffea3ba5107bffecdb6ebacfffedfa97446600198e8bd6fe00015a5352c6000547674ffe0000000000000001916cf8c5fffc548801f5ffff1069a1bbffffbac2ad41fffdcd1d094e000000000000000213a67610000137da392e00073f10239e000039c9476e00036e0ab187fffdc1c6e3240000000000000002637b9738000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13500935170052)

def group15 : List Bundle := [
  (⟨22, by decide +kernel⟩, [
  (10751058,.density),
  (16354,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86443a05904b3a1ab2b3d2ed5107001f8dec8)),
  (3158,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c86432191906432190c86432190c86432190c86432190006432190c86432190c86432190c86432190c8)),
  (5694,.square (sqDigit 0x6432190c86432190c86432190c86432190826432190c86432190c86432190c864321900c6432190c86432190c86432190c864321900c38e43213bc84ee76e1c84ee76e19db85c2a4)),
  (2236,.square (sqDigit 0x6432190c86432190c86432190c864321908d6432190c86432190c86432190c86432191906432190c86432190c86432190c86432191904ed9acc87b321d0e3eb321d0e3e438f87ccb)),
  (325138,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffff0005)),
  (4952,.cut (fun u => fastBit 7 u) (fastBit 0xfffffffffffe7f00))]),
  (⟨23, by decide +kernel⟩, [
  (61549708,.density),
  (27882,.square (sqDigit 0x6432190c86432190c864321901d6432190626432190c86432190c864321907b6432190736432190c86432190c864321907b6432190736432190c8c850682ef8e355aa7ea840a04b5)),
  (13608,.square (sqDigit 0x6432190c86432190c86432190f96432190586432190c86432190c86432190a46432190e56432190c86432190c86432190a46432190e56432190c8724b65b900da6935003c194caa8)),
  (428,.square (sqDigit 0x6432190c86432190c86432190bc6432191466432190c86432190c864321905f64321912a6432190c86432190c864321905f64321912a6432190c86f28944c400150a817a4c1e0f2f)),
  (160,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86411e92c86400320c864082e0c8)),
  (108,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c864321919064321918b6432190c86432190c86432190006432190056432190c86432190c86432190c86432190c8)),
  (163601,.cut (fun u => fastBit 15 u) (fastBit 0xffffffefffeff007)),
  (89020112,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffffff070)),
  (96441184,.cut (fun u => fastBit 39 u) (fastBit 0xffefffeefffff701)),
  (16631099,.cut (fun u => fastBit 15 u) (fastBit 0xffffffefffeff00f)),
  (1209444,.cut (fun u => fastBit 15 u) (fastBit 0xffefffefffeff00f))]),
  (⟨24, by decide +kernel⟩, [
  (92276560,.density),
  (2730,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c864631910e6432190c864641912a6432190c86432190c86432008826432000666432190c845c8062bf82d7ce0d16453884c8)),
  (84248025,.cut (fun u => fastBit 21 u) (fastBit 0xffffffffffccfd45)),
  (439674,.cut (fun u => fastBit 15 u) (fastBit 0xfffffbffffdff000)),
  (54332650,.cut (fun u => fastBit 15 u) (fastBit 0xfffffbffffdff001)),
  (70787434,.cut (fun u => fastBit 23 u) (fastBit 0xfffffbfbffccf333)),
  (5363418,.cut (fun u => fastBit 25 u) (fastBit 0xfffffaffffccf0ff)),
  (6616810,.cut (fun u => fastBit 43 u) (fastBit 0xfffffafaffddf155))])]
def value15 : ℤ × ℕ := (-0x7495e17fffea4e6e2abfffffad07dc7ffff16cf41d3fffffffffffffffffffffffffffffffffffffffffffffffffff199fcbbeffff4926d7ffdfff4c1c5b8c9fff706b9ce2800000000000000030da7cb3ffffffffffffffffffffffffffffffffffffffffc94bb345bffffffffffffffffa2c822c3fffdf5bff62fffff452d66c7fffbb528c4d7fffdbcec952fffff921ca7b400000000000000000000000000000000000000000000000000000000000000016bc1274400000000000000000000000000000000000000000000000000000000000000034825a4fffffc9b72dc95fffc76ebba6ffffed381b32fffffdf599435fffde639fbdfffff11d5fcdbfffe17a8d61ffffea6606217fffdf9157737fffd3a01c323fffffffffffffffee93855d3ffffffffffffffff8a4b868800000000000000000000000000026f4b188800014daaea2ffffece8e70f400000000000000073b0ef201fffffffffffffffffffffffffffffffffffffffffffffffffffd48beccc7ffffffffffffffffffffffffffe11e43dfc3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdd34410d7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7c5383d7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd0af38fee00000000000000000000000000000000000000000000000000000000000000000000000000013578275c00010ed7cc10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc032fc360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010caf0fd8fffff67d602dc00115134ee8c00000000000000000000000000000000000000094133992fffffffffffffffffe8e0660a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000121df29b1fffad8a383c5ffff6d78cd4a0007c8f1c749fff9cf16c94ffffef90fd01ffffe7658f3f5fffce4c69c8800017dbc9272000000000000000050d25573fffcf9d44637fffdb243dad7ffff81fb9323fff999a10db40003a31a030bfffdf29c0e52000063a842ac00031f0d9f99fffec7610a77ffff4e23200c0003b38ba661fffdd71b2363fffffffffffffffffffffffffffe9b2f4034000e113c6de6000c71ca6dfe00264cb8719c001b0cec694e001ebb4cb524000bb1905518000ca441c36c00064f44c58ffff1c5cf2f6800106d2904f3fff7260c996ffffcd03c9697fffffffffffffffffffffffffffef48538f0000000000000000000000000000000000000000000000000000aa3cacc35fff947691b540005761f9c7bfffe487e3287ffdcc7be7457fffe26b6e7e800000000000000025f4d3307fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9530a46700000000000000013adc1fee40003a026d1f3fff52e1de437ffe82aeae58bfffee6e7531fffe0ff1228400009570d4b7e001293fba5800000db402be80017b3c4fd4ffffabdc0347000000000000000000000000000019fc3d47dfffa0f0c5ef7fffaa3865a040000af23495c0000e2ee844a000000000000000a4ba8e2cffffea3183007fffeba6826b7fffd808fcd47ffffffffffffffff60ad380bfffffffffffffffe41ed319ffffd425ad297fffad8c8c25bfffdd6e873c7fffe9028d737fffe2d124d3bfffd280aa68bfffe28d5942000000000000000000000000000000000000000000000000000000000000000000000000000108c4bf216000081f93dfa00167dda42a400013fc3b8a2000a3ae9e50dfffec0b0afec00000791c717ffff9ea7fe13fffdb59d4bd000006d8edefe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5cf7dea2000b909857bc0007e002425800080a02575c001735d0a266000342ca14e3fff35a165efbffeec3c26ef800006dc1a12fffff24bd34b3ffffffffffffffffffffffffffff2ea49fa3fffed61f78e7fffefab662e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000763740f3fff6e791f88bfffeeb69dd63ffffffffffffffff6d8e1974000000000000000000000000001ef9ad4d9bfffda415a989fffe5991245bfffd56fb5378000cd776ecfc000ee8e4308400075e8de9700000000000000000000000000000668a89a3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb8e080280006145d9ad00000b5bfdd1c0001c330761bffff3ead920fffe6d51cec6fffff755ae0e80000d9077c900002141eec5bfffef93c6d43fff2fb15a0effffffffffffffff7f9d446bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044e393c4bffffffffffffffffc664ebf9ffff3a7977c3fff092df2e90000618261a73fff7061de2980008c673e91e00000000000000009d8dd410001005aaf41c001a634e8b8c0004c698065bffeddd919a31fffff19785e40000000000000000000000000000000000000000000000000000000000000002f31d40a800095865f818000ab3f8a5fc001c73e5b6e000092ca4180bffff160937640008f50c62d3fffffffffffffffffffffffffffd0d9a5bda000546482f200019169e486bfffe7cab9dc7fff9ab9fa1c5fff9e2d900e0000411d9dda400048bec318c000a59daa805ffff8a40fd90000475856ae8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9369797652906)

def group16 : List Bundle := [
  (⟨25, by decide +kernel⟩, [
  (52021172,.density),
  (12496,.square (sqDigit 0x6432190c86432191006432191006432190f56432190c8643225ee7643225ee76432320996432190c864321909a64321909a6432190986432190c880269ce6780269ce677aa61327e)),
  (2020,.square (sqDigit 0x6432190c86432190b66432190b66432190406432190c86432242a46432242a4643227d906432190c86432190936432190936432190dd6432190c85b24d491b5b24d491b20377207c)),
  (6238,.square (sqDigit 0x6432190c864321910d64321910d6432191906432190c864321915e64321915e6432191536432190c86432190b06432190b064321917f6432190c841b8064c841b8064c8000447ac8)),
  (1042,.square (sqDigit 0x6432190c86432190c06432190d06432190c86432190c86432191906432190006432190c86432190c86432191386432190586432190c86432190c86816000c8604e320c86432190c8)),
  (6590,.square (sqDigit 0x6432190c86432191906432190006432190c86432190c8643223d5564320e43b6432190c86432190c86432191776432190196432190c86432190c8c85deab7300064761d6432190c8)),
  (3044842,.cut (fun u => fastBit 63 u) (fastBit 0xfeeefccdfeeff117)),
  (131845,.cut (fun u => fastBit 11 u) (fastBit 0xfffffcfdfffff070)),
  (41700770,.cut (fun u => fastBit 47 u) (fastBit 0xfeeffcccfffff007)),
  (22460501,.cut (fun u => fastBit 33 u) (fastBit 0xfffefcccfffffdd4)),
  (51330988,.cut (fun u => fastBit 41 u) (fastBit 0xfefffcccfffff4dc)),
  (14144512,.cut (fun u => fastBit 3 u) (fastBit 0xfffffffdfffef550))]),
  (⟨26, by decide +kernel⟩, [
  (75934768,.density),
  (8018,.square (sqDigit 0x6432190c86432190c86432190006432190336432190c86432190c8643214abf64321aee06432190c864321911c64321907564321908c6432190c8000ccea8c52b5ee56a5fb82d580)),
  (78,.square (sqDigit 0x6432190c86432190c864321907964321910b6432190c86432190c864320a09764320f0c86432190c86432191906432190bd64321912c6432190c83cc2d7b2c281e0baa14bb2142e7)),
  (11936,.square (sqDigit 0x6432190c86432190c86432191776432191906432190c86432190c864322794f64321614d6432190c86432190c86432191246432191066432190c80c800d88a2a38191322090cbcc8)),
  (395667,.cut (fun u => fastBit 31 u) (fastBit 0xffefffcffeeff00f)),
  (5492621,.cut (fun u => fastBit 39 u) (fastBit 0xffefffccfffff701)),
  (27254361,.cut (fun u => fastBit 57 u) (fastBit 0xffeeffccfefff0ff)),
  (5570851,.cut (fun u => fastBit 39 u) (fastBit 0xffeeffccfffff313)),
  (46714401,.cut (fun u => fastBit 33 u) (fastBit 0xfffeffdcfffffdd4)),
  (13833135,.cut (fun u => fastBit 15 u) (fastBit 0xffffffcffeeff007))]),
  (⟨27, by decide +kernel⟩, [
  (18859568,.density),
  (14912,.square (sqDigit 0x6432190c86432190c86432190c864321908d6432190c86432190606432190c86432191176432190c86432190c86432190606432191176432190c8321a4d2cf321a4d2cf7dcea7590)),
  (4,.square (sqDigit 0x6432190c86432190c86432190c86432191906432190c86432191256432190c86432191276432190c86432190c86432191256432191276432190c82022914c62022914c61f19ccead)),
  (80,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c8646280cc8646280cc86464000c8)),
  (99734,.cut (fun u => fastBit 7 u) (fastBit 0xfffffffefffff700)),
  (105537863,.cut (fun u => fastBit 23 u) (fastBit 0xfffeffffffeef711))])]
def value16 : ℤ × ℕ := (0x4793274400000000000000000000000000000000000000000000000000000000000000000000000000118dc425dc00061b1ddab8000ad18fe1e7fff5af1b4787fffffffffffffff602876b85fffffffffffffffc8c7f4563ffff482631e80007864cfc29fffeb0dd4555ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaafd75b1fffd117ce4ebfff9321bc878000000000000000168ddf24800001cf153d3fff923739fcdffffd822990dfffffffffffffffb304d8d07ffffaafd75b1fffb2fbbb3e5fff4c795e337ffdcc06e287400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c7047cdfffe565f6cf600020f88f4c400022b5f9e2ffffffffffffffffffffffffffffffffffffffff89c015b03fffffffffffffffde4cfffb0000068c4318600032068d69c000386e24277ffff8d64cda400026da4d457fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcf7c84b56000364bc405c000000000000000000000000001849eb2ecdfffffffffffffffffffffffffffbdfa7f74c0000000000000003328c48580004d6d8bfc4000303ecd6120000387fa087ffff59d9a181fffe926d56c600082dc8cb0c00000000000000000000000000039d2e224200013625cf3c00000000000000030c11da0c0000000000000000000000000002b3e2b0bc0000e0884b7c000364c6ba9600000000000000000000000000071bfe4c70000c01f9f8f00002d83ab9d400045250febdfff57bc30684000d028ef343ffffffffffffffdfe4c5ad4c000000000000000dfc1e6de5fff0cfbc349a0000ab051f77ffffbac9748c00003a709496000428b55a0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e147271c2000000000000000000000000000651bd867c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eea79de400090a9ea69bfff9be5cba81fffa7119572800115dc9bff3fff61ef032580000000000000000000000000000000000000000000000000002e13dbae3ffe55c01d26bfffbe96b2d1c0000789255dfffe78378fb3bffefb0ddf1a00000000000000008d9a49604000798ca8c3e000e31e4e48600022c21741a00065c1a0c98000b43d20d5400085b201a96000fea76ecb800044be7d467fffffffffffffffffffffffffff56570f8e5fffe8d1c4407fff82c0a49e1fff00cb88735fff3f6f7010bfff6f35efd1000000000000000000000000000000000000000000000000000074dc741e8000000000000000000000000000000000000000000000000000610e99de4000000000000000000000000000000000000000000000000000ea63eb0fe0007e2b6558800005a4b5dac0000000000000000000000000000000000000008fcdc3c06000000000000000f6ec8fa9c0000000000000000000000000003899758b4000100981064000272ceb1a400000000000000065c2557be0003b013f362000000000000000000000000000cb9b7570a001cbf06d8affff967783ce5fff9cf383979ffff5e7115f3fffdb415b4b00009019322f80000000000000000000000000006a3186994000000000000000000000000000a29b04236000000000000000603b7269400000000000000000000000000045092ac780000000000000000000000000009c42642d000001d9019a80000000000000017c6f46e14000cbae7d1da00070e92dd5e0011f196b422000f58c12e46000500b688980006ca2b7c4ffffffffffffffffa6a1f740dfffea3d52befffea5e9bd4c000000000000000037cbd4b43fffffffffffffff4c2a2fe7c00002692765bffe1d15232c3ffe389d017280003ee3fa263ffee894eba57ffecdfc569740003ff0270c40001d1ee2e04000b6fb572000005280d3747fff9ccae6004000544a9eed3fff8b7b0f2a7fffc4ced92380013c6f8a80bfff83e64777dffda3f3056ebfff1599edaf3fff7d6c1eb800017d99bd645fff6185ad0e80020f49f810bfffa696ca4b200006ad6b5e00003dbc15a000030c8a545cffff6d5cacb97fffd1a57fee600095f5e2ffa00024280d86a0000000000000000000000000001c28105080000000000000002c8ab675800028e90be88001e24639102000541750a54000c8a117004000cc6a43a15fffb02f28749fffe30b99ffc00037bdcdf8bfff6253f1f7ffffafbf941ec001800a54675fff503d032b3ffffaf2bb5080008a1210f6bfff8c1a48fa1ffed6a3e62ae000638ab71f40003a4293e50000338d208980007495d26880001f37a1c8000000000000000051636619ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7182dd2a9ffffffffffffffff4c1ccd83fffffffffffffffaedfc8e7400047cd9245800093d36e74bfffb1d9d1e540001b87ef69c0000000000000000000000000002b014f5a3fffffffffffffff877b50a9a000111ac5c7c0001c1f67015fff8508ae5c800000000000000019a411365fffffffffffffffffffffffffff8ef7aa747fffffffffffffff99a36e809fff70ce3c461fffe7ea05bfdfff1960a0ef8000b3fb0a8f3fff81777d60400012d0d04e7fffaa00dad620000000000000000000000000000000000000003690a7d440000bb9b3bf000048139fd44000000000000001831ff3d2600074f775010000000000000000000000000000000000000000000000000000000000000,12811151097998)

def group17 : List Bundle := [
  (⟨28, by decide +kernel⟩, [
  (40553117,.density),
  (52638,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86457591906443190f7643e591246432190c86432190c864320fa6864320d0706432190c8863e5ef243e1e1408d3c2b51a8c)),
  (1414,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c864561905c6425991866423590c86432190c86432190c8643223f5e64322bd1d6432190c84b2370cc8819c4727d389f8fa00)),
  (20441,.cut (fun u => fastBit 21 u) (fastBit 0xffffffefffccfd4d)),
  (144136,.cut (fun u => fastBit 23 u) (fastBit 0xfffffbbbffccf333)),
  (422139,.cut (fun u => fastBit 47 u) (fastBit 0xfffffaaaffddf555)),
  (68654664,.cut (fun u => fastBit 23 u) (fastBit 0xfffffbbbffccf313)),
  (3720913,.cut (fun u => fastBit 47 u) (fastBit 0xfffffaaaffddf515))]),
  (⟨29, by decide +kernel⟩, [
  (7412,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190ac6432190ac6432190a56432190c86432190e46432190e46432190eb6432190c864092d8c864092d8c86400320c8)),
  (1168,.square (sqDigit 0x6432190c86432190f96432190f96432190536432190c86432190b86432190b86432190dd6432190c86432190b86432190b86432190dd6432190c87cae170007cae1700029b75bab1)),
  (216,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c864321908664321910a6432190c86432190c864321910a6432190866432190c86432190c86464000c86400320c86432190c8)),
  (12372,.square (sqDigit 0x6432190c864321913d6432190536432190c86432190c86432191806432190106432190c86432190c86432191806432190106432190c86432190c89ee0301902984020006432190c8)),
  (38,.square (sqDigit 0x6432190c86432191386432190586432190c86432190c86432190db6432190b56432190c86432190c86432190db6432190b56432190c86432190c89c36db6002c2d56b906432190c8)),
  (150,.square (sqDigit 0x6432190c86432190f66432190f66432191906432190c86432190df6432190df6432190ef6432190c86432190df6432190df6432190ef6432190c84d2c562c84d2c562c80028542c8)),
  (319419,.cut (fun u => fastBit 15 u) (fastBit 0xfffffeeffeeff003)),
  (338704,.cut (fun u => fastBit 11 u) (fastBit 0xfefffefffefff033)),
  (443390,.cut (fun u => fastBit 11 u) (fastBit 0xfefffefffefff071))]),
  (⟨30, by decide +kernel⟩, [
  (68232817,.density),
  (47412,.square (sqDigit 0x6432190c86432190c86432191906432191286432190c86432190c864321916b6432190fb6432190c86432190a06432191016432190b16432190c8241bcde1890bc9e4ce772e17046)),
  (2946,.square (sqDigit 0x6432190c86432190c864321903564321900b6432190c86432190c86432191476432190db6432190c86432190056432190856432190736432190c80d2150b2e96d9ecf905a3319959)),
  (50,.square (sqDigit 0x6432190c86432190c86432190b56432191466432190c86432190c86432190ee6432190f36432190c86432190ee64321911f6432191446432190c821140a10f002bd5ebc0f2b55b51)),
  (4926,.square (sqDigit 0x6432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86432190c86464000c8646081cc86464000c8)),
  (1146140,.cut (fun u => fastBit 7 u) (fastBit 0xffffffefffeff700)),
  (11963032,.cut (fun u => fastBit 39 u) (fastBit 0xffefffeefffff701)),
  (464990,.cut (fun u => fastBit 31 u) (fastBit 0xffefffeffeeff007)),
  (91071542,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffeeff00)),
  (70516047,.cut (fun u => fastBit 39 u) (fastBit 0xffeeffeefffff711)),
  (4599512,.cut (fun u => fastBit 33 u) (fastBit 0xffffffeefffffcd4)),
  (16337854,.cut (fun u => fastBit 11 u) (fastBit 0xfffffffffefff071)),
  (19568658,.cut (fun u => fastBit 31 u) (fastBit 0xffefffeffeeff00f)),
  (9569897,.cut (fun u => fastBit 7 u) (fastBit 0xffffffefffefff00))])]
def value17 : ℤ × ℕ := (-0x2c8f5d5a3ffffffffffffffff436b349800000000000000000000000000000000000000000000000000125ecba1abffffe2c206f9ffffcc5bbf8c000000000000000542cac71c00073895352bfffd0bfce3d1fff8506f628a00000000000000070710baaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000578a863d1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff69c412c21ffedcdf490a40003c3d112a7fffb4c9ecf5ffffffffffffffffb4c9ecf60000000000000000259a7876bfffe310c92060000000000000000000000000006eb5542a0000000000000000acf3abcbbffffffffffffffffffffffffffffffffffffffed5dacb6a200027202ae37ffe840e1f90c000000000000002976456528000000000000000031bf81e40001b135a5d2000775b90c67fffffffffffffffed9e4a24dfff9ff56a1fc0015454efdebffe7e0e622dbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9e46fce820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002279ae21400000000000000000000000000000000000000000000000000055a9b0fa800000000000000000000000000172a07fe8dfffffffffffffffffffffffffffc040ca033fffdd215ffddffffffffffffffffffffffffffffffffffffffffc71f3bd5ffff5f90fff6000167c654ebffff6b4b99d4000088d3d4b7fffaf7b3829400043aa806bdffe1fc2c2837fffa1f86e3b5fffffffffffffff70612c9c7fffdca5a6111fffffffffffffffffffffffffffe59e7a9bbfff67a0979c4000abdae317a0001c213caf8000b8ffb48940011f1391f980004fcdc8275ffffe82e0abfffef3e9f380bfffffffffffffff08252b06c000892699d2e0023b6c87d3dffff25b9d50400187113396c000234e55a81fffffffffffffffb9c651875fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9d6f4cde5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff16670aa43fffffffffffffff0a86b53e400000000000000025e636187fffe94b502f400005a5a540ffff2b90a712a00008b6fcc35ffff2c21334fffffce8bfe65fffdec9500cbfff87a406a24000000000000000000000000000000000000000000000000000c47aeefa200243b4c09b60000000000000004267cc7560021f911d7a6000d6a0eb38fffedd2c56b88000f2efab569fffafae5cf87ffe9a46469fffffd6e0419b400057cafecfffffc9e7da04dfffc23e2fd8dfffca2e6aea400053d7ff04dfff1a41d88abffffca4292affff8e4bda4e40004b722e24fffefa8a4855bfffda2982b6a00074a24ab32000024a3c53ffff97fb62fb1fffe71831553fff8966969e3fff8e6a959a3ffff60082429fffc550ad5c8000000000000001a3e4216540000000000000002f9f17dcc00076d2272e200069024323c000a76ba743c000000000000001716fc3acffffffffffffffffffffffffffffb60af01e5fff74124ddd3fff324e4b143fffffffffffffffffffffffffff6ad5820cbfffef6708bcbfff33aad3207fffffffffffffff8ca59da3bfffffffffffffff7401de7c5fffa699af239fff303c24223fff59660edf3fffffffffffffffa328eef7dfffffffffffffffc31b2d227fff589cf210fffea8e8705e3fffdb1276bd9fffcca57ca09fff8a06a71dffffdee0b16f0000280fe3c03fffd1af936cbfffe19f6e101fffdcb3304a1fffffffffffffffa90357e31fffb1a0b3fb60000000000000000000000000002bdbd8c6e00039cc44cf000078650b5bbffef8a24b55e000a174ef381fff9c66633abffffae59d8e0000288e15b6bfff47c0b4a39ffed26718558000779280b43fffe6eaeabb40002714183b7fffb389913bbffffac6c94effffea9b0a2affff8450f9b09ffefa3699cedffff3b0f411bffffb5a0b957fffffffffffffffffffffffffff3bc1a8c5ffffb891c0e9ffffc550ad5c7ffffffffffffffded2a523ddfff20fb8e58bfffec1be479000135a71f3a6002c935cbce3ffefc914c7b2001b5e88626dffff8b238cbc0022177223b4000580e1eeefffec8829bec0000db7c4ba53fff99f8f77d3fffc6bc3da53fffb28155d6c000495d6eda8000268d5318bfff7d4a4f7b7fffffffffffffffe2822830c00072cc31df3fff970d46a30000000000000002bd9f71d4ffffd2da3215ffff83beac2e7fffa72068133ffebbfdbf78c0006cbb3c1adffef285662e5fffffffffffffffd1f54b90e0007ef02b3c800013065a690000a53505fd1fffd426718380002ec51e9fc0013dfd3f9cbfffa883423d1ffffd4f2af5bfffffd5205b7fffff99bff4e000002ad1fae000000000000000000000000000744a63cb00003e733f32c0001e3c1080ffffd949d5b93fffb981457480003df74074a001b96e4724c00041c4aa267fffffffffffffff9422dd099fff4560096740015cd6672a8000979766095fffad9131a97ffecd44c8d31fffdb5bcce47fffffe42e84e000273e18635fffffffffffffffffffffffffffffffffffffffd548f9c95fffffffffffffffffffffffffffffffffffffffbe48699700000981e6383fffffffffffffffffffffffffffffffffffffff1cd2b88e5fffebb82fc09fff373b0174bfffffffffffffffa864368ee0006430b4a8800067b42a935ffeb8be738e20012633a3399ffeba4c014a6000320a867abffffffffffffffffffffffffffff4cc585fffffffffffffffffffffffffffff9902d20b0000fe9037e46000bd28210a7fff5c53eca8ffffbed57f7f5ffed17401467fffffffffffffffa7ba85c4dfffffffffffffffd58646062000f186bea49fffdc2dea4a7fffd0e23152c000b33bff1b9fff88f55fa9c000bac2585dc000000000000001191f105a3fff5efaf36fbfffffffffffffffe5f165ef800037de4a017ffffeeb27b5bffffe6362745ffff96b212c3ffffffffffffffffec38df28000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13285947889810)

def group18 : List Bundle := [
  (⟨31, by decide +kernel⟩, [
  (23825708,.density),
  (5908,.square (sqDigit 0x6432190c86432190c86432190c864321916b6432190c864321916b6432190c864321917c6432190c86432190c86432000be6432073116432190c8002f873110ca508ac722b1ceb2b)),
  (62815923,.cut (fun u => fastBit 57 u) (fastBit 0xfffefefeffddf555)),
  (5373236,.cut (fun u => fastBit 15 u) (fastBit 0xfffffeffffcff00f)),
  (12860701,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffdff700)),
  (37463103,.cut (fun u => fastBit 15 u) (fastBit 0xfffffeffffcff007)),
  (15537659,.cut (fun u => fastBit 15 u) (fastBit 0xffffffffffdff001))]),
  (⟨32, by decide +kernel⟩, [
  (15893920,.cut (fun u => fastBit 57 u) (fastBit 0xfffcfcfcffdcf4fd))]),
  (⟨33, by decide +kernel⟩, [
  (2117957,.density),
  (2508,.square (sqDigit 0x6432190c86432190416432190c864321908e6432190c864321908e6432190c86432191906432190c864321908e6432190c86432191906432190c8643219190a7c0a04008100000c8)),
  (336,.square (sqDigit 0x6432190c86432191906432190c86432191446432190c86432191446432190c86432191196432190c86432191446432190c86432191196432190c8643219119001309877261dceec8)),
  (2422,.square (sqDigit 0x6432190c86432190296432190c86432190ba6432190c86432190ba6432190c86432190d16432190c86432190ba6432190c86432190d16432190c86432190d114ae974d15d345a390)),
  (203189,.cut (fun u => fastBit 7 u) (fastBit 0xfffffffffffffe05))]),
  (⟨34, by decide +kernel⟩, [
  (5002,.square (sqDigit 0x6432190c86432190b36432190c86432190766432190c86432190b76432190c86415d913d6432190c86432190766432190c86432190d96432190c864320af3d599d8ecd95bcf67b90)),
  (278,.square (sqDigit 0x6432190c86432190006432190c86432190fe6432190c86432190a86432190c86426990966432190c86432190fe6432190c86432191156432190c8643213496003f9fd15542592d25)),
  (22598,.square (sqDigit 0x6432190c864321911b6432190c86432190bf6432190c86432191906432190c86432191206432190c86432190bf6432190c86432190656432190c86432191203ab45a32b001c0e0c8)),
  (64,.square (sqDigit 0x6432190c86432190c86432190c86432190286432190c86432190c86432190c86432190006432190c86432191686432190c86432190c86432190c8643219190645a050c86464000c8)),
  (642961,.cut (fun u => fastBit 7 u) (fastBit 0xfffffffffffffd01)),
  (399963,.cut (fun u => fastBit 43 u) (fastBit 0xfefffefafffffc71)),
  (27384263,.cut (fun u => fastBit 43 u) (fastBit 0xfefffefbfefffc33))])]
def value18 : ℤ × ℕ := (-0x54bf603a000000000000000048d57dea40000000000000005175a5fa40000000000000008147e4397ffff4a1bc7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaefeb528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183ddfc19fff957b325d400031df413e3ffffffffffffffee2d63b5000000000000000001e37943a8000039b86e3800000000000000002e566a200001fbf6b013ffffffffffffffef7fdf81b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4d6d2c0000440b15274000191ad510000017042e520000237369faa00002f5e1940000149ada58000000000000000002e566a200000db50f5e00001165317ec0002e39d3e9400002a99098bfffffffffffffffffc4c5b4e0000000000000007f1f46a55fffffffffffffffffffffffffffffffffffffffffffffffffffcc7a9a52000000000000000000000000000039c8f0748000000000000000000000000000252fafbd40000000000000000000000000000000000000000000000000001b2a9cde80004aec479dc0004504a514c00021b20845200045ca48de600042a275b0ffffffffffffffffa55c609affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe6dbcea49fff0bb559fa4000041f53e83fff07ce9228400000000000000000000000000016bd3cfbbfff91c6ec8d40000eee139e7fffb2cb1e4ae000000000000000191ad50fffff9704d439dfffffffffffffffffffffffffffffffffffffffffffffffffffee57ebd84000288fd4b3c00010026ada7ffff6602806c000125cda327ffff81667adffffcedfc4edffff9dbf89dbffffeb48eb87bffff7ef7e7adffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9f48bfc7fffffffffffffffc74f3e3d3fffffffffffffffffffffffffffffffffffffffdea13ec00000641d7e71ffffffffffffffff9f60ca4bbfffe6dbca06c000215d0eac00000000000000002562f43ebfffffffffffffffc6eca46ac00023d01fbd3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff148154ab0000269eed1f80008362817c40001301b78e3fff8e404bf6000130f793013fffe292fd1d8000560892727ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec347e4b9ffff1255c70c3fffd0da7c7f000011cd7541e0001056e50500004b053c1cbfffdca83a04ffffd6bb69c40000092e6d1940000a95397a7fffb5f6ce2d40000fee40ebbfff9e18cab240000000000000003c2d4817bffffffffffffffffffffffffffffffffffffffffffffffffffff9138bfc80002e01db51bfffc5efae3d3fffda8b36ecbffff68dc5addfffa532957740001011fb09ffffc19c2048c0000bc2dd4800007d288b0ac0000b43fe6f7fffe9faec6bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000277daed4bfffec1b09dffffeb8223e8dffffc3d0e484000000000000000030345b51c0003f072ce6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016ea34634000670cbb8d40001d00a131bfffa9ef8baac000000000000000000000000000000000000000000000000000322a440c800007e0fab1dfff07a4edb53ffffd0d5f169fffbdcaaa03bffe9b7a38bd00002a6f04e7400019b40f077fffffffffffffffffffffffffffffffffffffffffffffffffff8357772ba00008e1a4bbffff345fe4417fffffffffffffff4bb62808bfffffffffffffffffffffffffffffffffffffffffffffffffff152f165e3fffc15aaf9e7fffb12c0bdf7fffee014e7a7ffff9293de240012d12a3a03fff9a6505653fff256ac989c0003472102a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b042458e0000f3b478bbfffb290b05adffef1c23b27ffffe36591117fff7738f09d4000a7e8f3457fffa2a694a580001313cf2fbfff8262a53a40005f27e67c7fff59580101e00021ea14f9600064ccac49ffffe8d46c0de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1cb83d0000000000000000039ae254000003f7046c40000179c69bffff6a546238bfffd890f291bfffffffffffffffed793750bfffde96ef913fff1e614fb43fff93ae4556ffffffffffffffffffffffffffff7c088b9dc00000000000000000000000000000000000000000000000000000000000000028426f0dbfffc8c9cf923fffcbc3c820bfffa0ac4c5dbfff8bca233f0000f70c36f500002325e258c00035385254bfffffffffffffffed5c435fbfffff1458f63fff03b1a944bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff963816624000d50025a47ffffffffffffffffffffffffffffffffffffffffa600220dfffffffffffffffd2560e9bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5932499184510)

def group19 : List Bundle := [
  (⟨35, by decide +kernel⟩, [
  (19981552,.density),
  (20896,.square (sqDigit 0x6432190c86432191906432190c86432191846432190c86432191846432190c86432191516432190c864321915b6432190c86432190f16432190c86432190f1000d4189f0627c7ec8)),
  (4488,.square (sqDigit 0x6432190c86432190906432190c86432190ab6432190c86432190ab6432190c86432191876432190c86432191196432190c86432190006432190c8643219000801ddcb9072e4012c8)),
  (166,.square (sqDigit 0x6432190c86432190006432190c864321913b6432190c864321913b6432190c86432190e86432190c864321908c6432190c86432190d66432190c86432190d6c8410aaba2aae950c8)),
  (5254,.square (sqDigit 0x6432190c864321918b6432190c86432190fd6432190c86432190fd6432190c86432236d16432190c86432190a66432190c86432190a96432190c86432190a9c5a99faa97eaa5a200)),
  (182,.square (sqDigit 0x6432190c86432190686432190c86432190fa6432190c86432190fa6432190c864322fd796432190c86432190006432190c86432190946432190c864321909434001f4947d252f302)),
  (218,.square (sqDigit 0x6432190c86432191496432190c86432190b76432190c86432190b76432190c864320b11b6432190c86432190b46432190c86432190ca6432190c86432190caa4ad16eca5bb2a3790)),
  (29466572,.cut (fun u => fastBit 7 u) (fastBit 0xffffffffffffff00)),
  (17869472,.cut (fun u => fastBit 41 u) (fastBit 0xfffffefcfffffed4)),
  (872491,.cut (fun u => fastBit 49 u) (fastBit 0xfefefffcfffeffd5)),
  (6030467,.cut (fun u => fastBit 37 u) (fastBit 0xfffefefcffffff4c)),
  (39120282,.cut (fun u => fastBit 53 u) (fastBit 0xfefefffcfffeff4d))]),
  (⟨36, by decide +kernel⟩, [
  (10567694,.density),
  (164379,.cut (fun u => fastBit 27 u) (fastBit 0xfefffffffefafc71))]),
  (⟨37, by decide +kernel⟩, [
  (40229,.density),
  (7122,.square (sqDigit 0x6432190c86432191906432191516432191646432190c86442991436432d9109643a1912d6432190c8643218b23643210ce964321510a6432190c81fa9d0ee7001b49aa916218c6c8)),
  (42,.square (sqDigit 0x6432190c86432191056432190dc6432190006432190c86422990cb642d590c56464190c86432190c8643216a606432115306432320c86432190c86e4c18ac88298196c80032190c8)),
  (1952,.square (sqDigit 0x6432190c86432191486432191486432190c26432190c86452190c26452190c26430990956432190c86432290c26432290c26432184956432190c8a43098495a43098495612552a00)),
  (336,.square (sqDigit 0x6432190c86432190006432191906432190c86432190c86464190c86400190c86432190c86432190c86432320c86432000c86432190c86432190c80032190c8c832190c86432190c8)),
  (213887,.cut (fun u => fastBit 47 u) (fastBit 0xfeeffaabfddff101)),
  (4644205,.cut (fun u => fastBit 29 u) (fastBit 0xfeeffffffcccf44d)),
  (3839424,.cut (fun u => fastBit 1 u) (fastBit 0xfffffffefffdfdd4))])]
def value19 : ℤ × ℕ := (0x51b84381c0000a4e0df3ffffffffffffffffba093a617fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf43207340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006493b93000006464112f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149c1be7fffffffffffffffffffffffffffffffffffffffffd3d9bf260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d95ecaf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff22ef9d29ffffd4daf9257fffffffffffffffffffffffffffffffffffffffffffffffffffeb706bae800065a4ba70800000000000000000000000000000000000000000000000000000000000000000000000000097fcebb3c000518cc5797fffc5a59ec80000000000000000000000000000000000000000000000000000406ef2573fffff8d527cc00002b2f641000021366bd9800021366bd9800000000000000000000000000000000000000074d524d5800053024befc00000000000000000000000000000000000000029ef5bd73fffbe7e4d15bfffffffffffffffffffffffffffffffffffffff5c1992c2ffff20c624b8fffeea6d21e47fffffffffffffffc9bbf160ffffffffffffffffecb518a0ffffffffffffffffffffffffffffcda9c3f980003b2bd95f0000000000000000000000000000000000000000000000000000000000000000000000000000920b6909ffffc6d8bd3b00000000000000000000000000000000000000000000000000001d95ecaf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097d76cc27ffff47a88b79fff87bf5dc98000000000000000000000000000000000000000910602568001c180507ac00086f4fc86c001e2512f71000137b5de5c7fffcbeccb48c000c82f23068000413b99c3c0003e3ba22a3fffb2c71760ffffe8d1e5297fffed4a7f6fc0000b148725c0000000000000000000000000000000000000000000000000000000000000002079f909c00010c74232c000295bf5d0c000000000000000000000000000000000000000000000000000000000000000000000000000c150c96bc00014b3efe880001d95ecaf80004425aa268000066d4a3e80002967dfd100006493b93000000c35728abfffea7e84b360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b43ad5f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003249dc9800003b2bd95f0000407bc7f4ffffcee053ba7fffffffffffffff6e2359c6bfffe8c9d66300000000000000000000000000001ea0182ebfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc5fc81c77fffffffffffffffffffffffffffffffffffffffffffffffffff9a719f5c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020b0bb6afffea63c8f07c00045a153bd00008dc9d2e07fffec2a554c800054fa4bb5400000000000000020622509400000000000000000000000000052a017a10000323208977fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc43efee6c00000000000000119f0a58a800000000000000000000000000000000000000000000000000090ac369a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a85ae2340003d8ea9ce7fffeab92ed6400008fc30c77fffffffffffffffe8a742a20000008037bd800003f651777fffffffffffffffd557518f3fffffffffffffff819c605ffffe7c1bb3b3bffd4df0b0fcbfff41d54033bfff082db5157ffecd1a9a9300000c8ea2f73fffffffffffffffdaec5d85c000be42db0d7fffffffffffffffd4f1acbcbfffffffffffffff71da7fecffffffffffffffffd25488bc400000000000000009940731fffe48107a41ffff0ae431dbffff89782fd2bfffd60cc5ef0000295bf5d0bfff4e340d05000003ecadb5bfff9a0bcd647fff5f1b5f8a40000000000000002788e9867fffa4a527083fffac13ac8fbfff90b92e9100004c57f6c93fff9a719f5c7fffd220d4e37fffffffffffffffe5a73ff5800000000000000014b3efe88000000000000000000000000000689129233fffe3151f0affffbc613833a0001437b623ffffb9065cd980001818bc9bc0000efdf31d2000000000000000000000000000000000000000000000000,4744742741406)

/-- The second field is the sum of absolute contributions. It certifies
that no digit can overflow into its neighbor in the signed encoding. -/
def total : ℤ × ℕ := (packAdd value0 (packAdd value1 (packAdd value2 (packAdd value3 (packAdd value4 (packAdd value5 (packAdd value6 (packAdd value7 (packAdd value8 (packAdd value9 (packAdd value10 (packAdd value11 (packAdd value12 (packAdd value13 (packAdd value14 (packAdd value15 (packAdd value16 (packAdd value17 (packAdd value18 value19)))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma total_checked : packCheck 48 cr8.size total = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma octagon : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2.H2 := by
  have h₇ : Jumps 6 cr6 cr7 cj7 := fun i _ hs => jump_ok cchecked7 i hs
  have h₈ : Jumps 7 cr7 cr8 cj8 := fun i _ hs => jump_ok cchecked8 i hs
  have hi : ∀ i : Fin cr7.size, cr7[i] < 2^(tri 7) := by decide +kernel
  have verified0 : partialPack 48 cj7 cj8 group0 = value0 := by decide +kernel
  have verified1 : partialPack 48 cj7 cj8 group1 = value1 := by decide +kernel
  have verified2 : partialPack 48 cj7 cj8 group2 = value2 := by decide +kernel
  have verified3 : partialPack 48 cj7 cj8 group3 = value3 := by decide +kernel
  have verified4 : partialPack 48 cj7 cj8 group4 = value4 := by decide +kernel
  have verified5 : partialPack 48 cj7 cj8 group5 = value5 := by decide +kernel
  have verified6 : partialPack 48 cj7 cj8 group6 = value6 := by decide +kernel
  have verified7 : partialPack 48 cj7 cj8 group7 = value7 := by decide +kernel
  have verified8 : partialPack 48 cj7 cj8 group8 = value8 := by decide +kernel
  have verified9 : partialPack 48 cj7 cj8 group9 = value9 := by decide +kernel
  have verified10 : partialPack 48 cj7 cj8 group10 = value10 := by decide +kernel
  have verified11 : partialPack 48 cj7 cj8 group11 = value11 := by decide +kernel
  have verified12 : partialPack 48 cj7 cj8 group12 = value12 := by decide +kernel
  have verified13 : partialPack 48 cj7 cj8 group13 = value13 := by decide +kernel
  have verified14 : partialPack 48 cj7 cj8 group14 = value14 := by decide +kernel
  have verified15 : partialPack 48 cj7 cj8 group15 = value15 := by decide +kernel
  have verified16 : partialPack 48 cj7 cj8 group16 = value16 := by decide +kernel
  have verified17 : partialPack 48 cj7 cj8 group17 = value17 := by decide +kernel
  have verified18 : partialPack 48 cj7 cj8 group18 = value18 := by decide +kernel
  have verified19 : partialPack 48 cj7 cj8 group19 = value19 := by decide +kernel
  have h := (add_verified verified0 (add_verified verified1 (add_verified verified2 (add_verified verified3 (add_verified verified4 (add_verified verified5 (add_verified verified6 (add_verified verified7 (add_verified verified8 (add_verified verified9 (add_verified verified10 (add_verified verified11 (add_verified verified12 (add_verified verified13 (add_verified verified14 (add_verified verified15 (add_verified verified16 (add_verified verified17 (add_verified verified18 verified19)))))))))))))))))))
  refine conclude h₇ h₈ hi ccover8 48 (List.append group0 (List.append group1 (List.append group2 (List.append group3 (List.append group4 (List.append group5 (List.append group6 (List.append group7 (List.append group8 (List.append group9 (List.append group10 (List.append group11 (List.append group12 (List.append group13 (List.append group14 (List.append group15 (List.append group16 (List.append group17 (List.append group18 group19))))))))))))))))))) ?_
  rw [pack_entries]
  exact (congrArg (packCheck 48 cr8.size) h).trans total_checked

end E23Certificate

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R2.H2 := by
  exact E23Certificate.octagon
