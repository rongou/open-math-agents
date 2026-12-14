import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H2_R2

-- Step Erdos23.erdos_23.variants.n5.R2.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos23.erdos_23.variants.n5.R2.H1.R1.H2.R2
-- Credit: @lastguru-net
-- H1 := ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →     let w (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0     let d (i : Fin 25) := ∑ j, w i j     let S := ∑ i, d i     200 ≤ S → S ≤ 248 →     S ≤ 221 →     (Finset.univ.filter (fun i => 0 < d i)).card = 24 →     (∀ v x, ¬ G.Adj v x →       2 * (∑ j, w v j * d j) + 2 * d x + 51 ≤ S + 4 * (∑ j, w v j * w x j)) →     (¬ ∃ g : Fin 25 → Fin 5, ∀ i j, G.Adj i j → g j=g i+1 ∨ g i=g j+1) →     (∀ v, 2*(∑ j, w v j*d j)+51 ≤ S) →     (∀ W : Finset (Fin 25), ∀ b : Fin 25 → Bool,       (∀ i ∈ W, ∀ j ∈ W, G.Adj i j → b i ≠ b j) →       (∑ i ∈ W, ∑ j ∈ W, w i j)+102 ≤ S) →     ∀ a b c d e : Fin 25, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →     (∃ u, ¬G.Adj u a ∧ ¬G.Adj u b ∧ ¬G.Adj u c ∧ ¬G.Adj u d ∧ ¬G.Adj u e) →     ∃ f : Fin 25 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then 1 else 0) ≤ (50:ℕ)

/-!
## A six-vertex certificate for the case of 24 nonisolated vertices

Discard isolated vertices. If all cuts lose more than 50 ordered edges, they
lose at least 51 by integrality. Sample six vertices independently with replacement.
For each fixed four-tuple of roots we use three families of inequalities on
the last two vertices: a cut depending on their traces on the roots, the
lower bound on the number of edges, and squares of sums of trace functions.
The sum of these inequalities, averaged over all labelings, will be strictly
negative on each triangle-free graph on six positions.

The first part enumerates the possible samples up to permutations by adjoining
one vertex at a time. Every table entry used to relabel an extension is checked
for bijectivity and agreement on the entire upper triangle.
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

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock1_0 : scan CVerify1 0 1 = true := by decide +kernel
lemma cchecked1 : scan CVerify1 0 cr0.size = true := by
  change scan CVerify1 0 1 = true
  exact cblock1_0

lemma ccover1 : ∀ A : Mat 1, Good A → ∃ i : Fin cr1.size, Reindex A (colex 1 cr1[i]) := by
  exact colex_cover_step cr0 cr1 cj1 (by decide +kernel) ccover0 cchecked1

def CVerify2 (i : ℕ) : Bool := scan (fastChecked 1 cr1 cr2 cj2 i) 0 (2^1)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock2_0 : scan CVerify2 0 1 = true := by decide +kernel
lemma cchecked2 : scan CVerify2 0 cr1.size = true := by
  change scan CVerify2 0 1 = true
  exact cblock2_0

lemma ccover2 : ∀ A : Mat 2, Good A → ∃ i : Fin cr2.size, Reindex A (colex 2 cr2[i]) := by
  exact colex_cover_step cr1 cr2 cj2 (by decide +kernel) ccover1 cchecked2

def CVerify3 (i : ℕ) : Bool := scan (fastChecked 2 cr2 cr3 cj3 i) 0 (2^2)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock3_0 : scan CVerify3 0 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock3_1 : scan CVerify3 1 1 = true := by decide +kernel
lemma cchecked3 : scan CVerify3 0 cr2.size = true := by
  change scan CVerify3 0 2 = true
  exact scan_cat (m := 1) (n := 1) cblock3_0 (cblock3_1)

lemma ccover3 : ∀ A : Mat 3, Good A → ∃ i : Fin cr3.size, Reindex A (colex 3 cr3[i]) := by
  exact colex_cover_step cr2 cr3 cj3 (by decide +kernel) ccover2 cchecked3

def CVerify4 (i : ℕ) : Bool := scan (fastChecked 3 cr3 cr4 cj4 i) 0 (2^3)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock4_0 : scan CVerify4 0 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock4_1 : scan CVerify4 1 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock4_2 : scan CVerify4 2 1 = true := by decide +kernel
lemma cchecked4 : scan CVerify4 0 cr3.size = true := by
  change scan CVerify4 0 3 = true
  exact scan_cat (m := 1) (n := 2) cblock4_0 (scan_cat (m := 1) (n := 1) cblock4_1 (cblock4_2))

lemma ccover4 : ∀ A : Mat 4, Good A → ∃ i : Fin cr4.size, Reindex A (colex 4 cr4[i]) := by
  exact colex_cover_step cr3 cr4 cj4 (by decide +kernel) ccover3 cchecked4

def CVerify5 (i : ℕ) : Bool := scan (fastChecked 4 cr4 cr5 cj5 i) 0 (2^4)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock5_0 : scan CVerify5 0 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock5_1 : scan CVerify5 1 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock5_2 : scan CVerify5 2 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock5_3 : scan CVerify5 3 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock5_4 : scan CVerify5 4 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock5_5 : scan CVerify5 5 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock5_6 : scan CVerify5 6 1 = true := by decide +kernel
lemma cchecked5 : scan CVerify5 0 cr4.size = true := by
  change scan CVerify5 0 7 = true
  exact scan_cat (m := 1) (n := 6) cblock5_0 (scan_cat (m := 1) (n := 5) cblock5_1 (scan_cat (m := 1) (n := 4) cblock5_2 (scan_cat (m := 1) (n := 3) cblock5_3 (scan_cat (m := 1) (n := 2) cblock5_4 (scan_cat (m := 1) (n := 1) cblock5_5 (cblock5_6))))))

lemma ccover5 : ∀ A : Mat 5, Good A → ∃ i : Fin cr5.size, Reindex A (colex 5 cr5[i]) := by
  exact colex_cover_step cr4 cr5 cj5 (by decide +kernel) ccover4 cchecked5

def CVerify6 (i : ℕ) : Bool := scan (fastChecked 5 cr5 cr6 cj6 i) 0 (2^5)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock6_0 : scan CVerify6 0 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock6_1 : scan CVerify6 1 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock6_2 : scan CVerify6 2 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock6_3 : scan CVerify6 3 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock6_4 : scan CVerify6 4 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock6_5 : scan CVerify6 5 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock6_6 : scan CVerify6 6 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock6_7 : scan CVerify6 7 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock6_8 : scan CVerify6 8 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock6_9 : scan CVerify6 9 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock6_10 : scan CVerify6 10 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock6_11 : scan CVerify6 11 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock6_12 : scan CVerify6 12 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem cblock6_13 : scan CVerify6 13 1 = true := by decide +kernel
lemma cchecked6 : scan CVerify6 0 cr5.size = true := by
  change scan CVerify6 0 14 = true
  exact scan_cat (m := 1) (n := 13) cblock6_0 (scan_cat (m := 1) (n := 12) cblock6_1 (scan_cat (m := 1) (n := 11) cblock6_2 (scan_cat (m := 1) (n := 10) cblock6_3 (scan_cat (m := 1) (n := 9) cblock6_4 (scan_cat (m := 1) (n := 8) cblock6_5 (scan_cat (m := 1) (n := 7) cblock6_6 (scan_cat (m := 1) (n := 6) cblock6_7 (scan_cat (m := 1) (n := 5) cblock6_8 (scan_cat (m := 1) (n := 4) cblock6_9 (scan_cat (m := 1) (n := 3) cblock6_10 (scan_cat (m := 1) (n := 2) cblock6_11 (scan_cat (m := 1) (n := 1) cblock6_12 (cblock6_13)))))))))))))

lemma ccover6 : ∀ A : Mat 6, Good A → ∃ i : Fin cr6.size, Reindex A (colex 6 cr6[i]) := by
  exact colex_cover_step cr5 cr6 cj6 (by decide +kernel) ccover5 cchecked6

def permLists (n : ℕ) : List (List (Fin n)) := (List.finRange n).permutations

def readPerm {n : ℕ} (p : List (Fin n)) (i : Fin n) : Fin n := p[i.val]?.getD i

def symmetric {n : ℕ} (f : Mat n → ℤ) (A : Mat n) : ℤ :=
  ((permLists n).map (fun p => f (on A (readPerm p)))).sum

lemma readPerm_length {n : ℕ} {p : List (Fin n)} (hp : p ∈ permLists n) : p.length = n := by
  have h := (List.mem_permutations.mp hp).length_eq
  simpa using h

lemma readPerm_injective {n : ℕ} {p : List (Fin n)} (hp : p ∈ permLists n) :
    Function.Injective (readPerm p) := by
  have hn := readPerm_length hp
  have hnodup : p.Nodup := (List.mem_permutations.mp hp).nodup_iff.mpr (List.nodup_finRange n)
  intro i j hij
  have hi : i.val < p.length := by simpa only [hn] using i.isLt
  have hj : j.val < p.length := by simpa only [hn] using j.isLt
  simp only [readPerm, getElem?_pos p i.val hi, getElem?_pos p j.val hj, Option.getD_some] at hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)

lemma readPerm_map {n : ℕ} {p : List (Fin n)} (hp : p ∈ permLists n)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : readPerm (p.map σ) i = σ (readPerm p i) := by
  have hi : i.val < p.length := by simpa only [readPerm_length hp] using i.isLt
  simp [readPerm,List.getElem?_map,getElem?_pos p i.val hi]

lemma symmetric_reindex {n : ℕ} (f : Mat n → ℤ) {A B : Mat n}
    (h : Reindex A B) : symmetric f A = symmetric f B := by
  obtain ⟨σ,rfl⟩ := h
  have hp : ((List.finRange n).map σ).Perm (List.finRange n) := by
    apply List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective) (List.nodup_finRange n) |>.mpr
    intro i
    simp [show ∃ j, σ j = i from σ.surjective i]
  have hm := hp.permutations
  rw [← List.map_permutations] at hm
  unfold symmetric permLists
  rw [← (hm.map (fun p => f (on A (readPerm p)))).sum_eq, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hmem
  apply congrArg f
  funext i j
  change A (readPerm (List.map σ p) i) (readPerm (List.map σ p) j) =
    A (σ (readPerm p i)) (σ (readPerm p j))
  rw [readPerm_map hmem σ i, readPerm_map hmem σ j]

lemma sum_list_swap {α β : Type} [Fintype α] (ls : List β) (f : α → β → ℤ) :
    ∑ a : α, (ls.map (f a)).sum = (ls.map (fun b => ∑ a : α, f a b)).sum := by
  induction ls with
  | nil => simp
  | cons b ls ih => simp [sum_add_distrib, ih]

lemma sum_symmetric {V : Type} [Fintype V] (G : SimpleGraph V) {n : ℕ} (f : Mat n → ℤ) :
    ∑ a : Fin n → V, symmetric f (sample G a) =
      (permLists n).length * (∑ a : Fin n → V, f (sample G a)) := by
  simp only [symmetric,sum_list_swap]
  suffices hh : ∀ p ∈ permLists n, ∑ a : Fin n → V, f (on (sample G a) (readPerm p)) =
      ∑ a : Fin n → V, f (sample G a) by
    rw [List.map_congr_left hh, List.map_const', List.sum_replicate_int]
  intro p hp
  have hi := readPerm_injective hp
  let σ := Equiv.ofBijective (readPerm p) ⟨hi,Finite.surjective_of_injective hi⟩
  let e := Equiv.arrowCongr σ.symm (Equiv.refl V)
  change (∑ a : Fin n → V, f (sample G (e a))) = _
  exact e.sum_comp (fun a => f (sample G a))

/-- Root edges are read in lexicographic order, low bit first. -/
def rootCode (A : Mat 6) : ℕ :=
  (A 0 1).toNat + 2*(A 0 2).toNat + 4*(A 0 3).toNat +
  8*(A 1 2).toNat + 16*(A 1 3).toNat + 32*(A 2 3).toNat

def trace4 (A : Mat 6) (i : Fin 6) : ℕ :=
  (A i 0).toNat + 2*(A i 1).toNat + 4*(A i 2).toNat + 8*(A i 3).toNat

inductive Rule where
  | cut (mask : ℕ)
  | density
  | square (values : Array ℤ)

/-- There are 576 ordered pairs. The cut test sums to
192 times its ordered loss minus 17 times 576. The density test sums to
72 times the degree sum minus 25 times 576. -/
def Rule.eval (a b : ℕ) (e : Bool) : Rule → ℤ
  | .cut mask => if e && (fastBit mask a == fastBit mask b) then 175 else -17
  | .density => if e then 47 else -25
  | .square z => (z[a]?.getD 0) * (z[b]?.getD 0)

def combine (a b : ℕ) (e : Bool) : List (ℕ × Rule) → ℤ
  | [] => 0
  | (w,r)::rs => (w : ℤ) * r.eval a b e + combine a b e rs

def coefficient (rules : ℕ → List (ℕ × Rule)) (A : Mat 6) : ℤ :=
  combine (trace4 A 4) (trace4 A 5) (A 4 5) (rules (rootCode A))

variable {V : Type} [Fintype V] (G : SimpleGraph V)

lemma rule_sum (card : Fintype.card V = 24) (lo : 200 ≤ edges G)
    (bad : ∀ c, 51 ≤ loss G c) (x : V → ℕ) (r : Rule) :
    0 ≤ ∑ u, ∑ v, r.eval (x u) (x v) (decide (G.Adj u v)) := by
  cases r with
  | cut m =>
    let c u := fastBit m (x u)
    have h (u v : V) : Rule.eval (x u) (x v) (decide (G.Adj u v)) (.cut m) =
        192 * (if G.Adj u v ∧ c u = c v then (1 : ℤ) else 0) - 17 := by
      change (if decide (G.Adj u v) && (c u == c v) then (175 : ℤ) else -17) = _
      by_cases e : G.Adj u v <;> by_cases q : c u = c v <;> norm_num [e,q]
    simp only [h,sum_sub_distrib,← mul_sum,sum_const,card_univ,card,nsmul_eq_mul,Nat.cast_ofNat]
    have b := bad c
    unfold loss at b
    linarith
  | density =>
    have h (u v : V) : Rule.eval (x u) (x v) (decide (G.Adj u v)) .density =
        72 * (if G.Adj u v then (1 : ℤ) else 0) - 25 := by
      by_cases e : G.Adj u v <;> norm_num [Rule.eval,e]
    simp only [h,sum_sub_distrib,← mul_sum,sum_const,card_univ,card,nsmul_eq_mul,Nat.cast_ofNat]
    unfold edges at lo
    linarith
  | square z =>
    simp only [Rule.eval,← mul_sum,← sum_mul]
    exact mul_self_nonneg _

lemma combine_sum (card : Fintype.card V = 24) (lo : 200 ≤ edges G)
    (bad : ∀ c, 51 ≤ loss G c) (x : V → ℕ) (rs : List (ℕ × Rule)) :
    0 ≤ ∑ u, ∑ v, combine (x u) (x v) (decide (G.Adj u v)) rs := by
  induction rs with
  | nil => simp [combine]
  | cons p rs ih =>
    rcases p with ⟨w,r⟩
    simp only [combine,sum_add_distrib,← mul_sum]
    exact add_nonneg (mul_nonneg (by positivity) (rule_sum G card lo bad x r)) ih

lemma coefficient_sum (card : Fintype.card V = 24) (lo : 200 ≤ edges G)
    (bad : ∀ c, 51 ≤ loss G c) (rules : ℕ → List (ℕ × Rule)) :
    0 ≤ ∑ a : Fin 6 → V, coefficient rules (sample G a) := by
  rw [sum_append (k := 4) (r := 2)]
  apply sum_nonneg
  intro p _
  let a := sample G p
  let t := (a 0 1).toNat + 2*(a 0 2).toNat + 4*(a 0 3).toNat +
    8*(a 1 2).toNat + 16*(a 1 3).toNat + 32*(a 2 3).toNat
  let x (v : V) := (decide (G.Adj v (p 0))).toNat + 2*(decide (G.Adj v (p 1))).toNat +
    4*(decide (G.Adj v (p 2))).toNat + 8*(decide (G.Adj v (p 3))).toNat
  change 0 ≤ ∑ q : Fin 2 → V, combine (x (q 0)) (x (q 1))
    (decide (G.Adj (q 0) (q 1))) (rules t)
  rw [sum_two (fun u v => combine (x u) (x v) (decide (G.Adj u v)) (rules t))]
  exact combine_sum G card lo bad x (rules t)

/-- Positive multipliers grouped by the graph on the four roots. -/
def certificate (r : ℕ) : List (ℕ × Rule) :=
  if r = 0 then [
    (100, .cut 65520)] else
  if r = 12 then [
    (18085, .cut 65256),
    (22053, .density),
    (476, .square #[0, 72, 27, 100, -27, 46, 0, 0, -72, 0, -46, 0, -100, 0, 0, 0])] else
  if r = 30 then [
    (82, .cut 65520)] else
  if r = 32 then [
    (37201, .cut 65422),
    (42876, .density),
    (308, .square #[-57, -53, -53, 100, -51, 65, 65, 94, -51, 65, 65, 94, 0, 0, 0, 0]),
    (359, .square #[44, -100, -100, -53, 5, 18, 18, -36, 5, 18, 18, -36, 0, 0, 0, 0]),
    (486, .square #[0, 100, -100, 0, 0, 48, -48, 0, 0, 48, -48, 0, 0, 0, 0, 0]),
    (475, .square #[0, 0, 0, 0, -48, 44, 44, -100, 48, -44, -44, 100, 0, 0, 0, 0])] else
  if r = 44 then [
    (87742, .cut 65484),
    (802, .square #[13, 38, 38, 100, -52, 2, 0, 0, -52, 0, 2, 0, 0, 0, 0, 0]),
    (140, .square #[0, -19, 19, 0, -74, -100, 0, 0, 74, 0, 100, 0, 0, 0, 0, 0])] else
  if r = 48 then [
    (6899, .cut 65458),
    (18357, .cut 64766),
    (1267, .square #[-16, -65, -43, 100, -43, 100, 32, 33, -5, -31, 0, 0, 0, 0, 0, 0]),
    (1692, .square #[8, -100, 27, -36, 27, -36, 24, 27, -3, -48, 0, 0, 0, 0, 0, 0]),
    (357, .square #[88, -23, -13, 9, -13, 9, -16, -100, 11, -30, 0, 0, 0, 0, 0, 0]),
    (35, .square #[-54, -83, -57, -25, -57, -25, -70, -22, 100, 84, 0, 0, 0, 0, 0, 0]),
    (662, .square #[0, 0, -97, -100, 97, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])] else
  []

def sym6 (A : Mat 6) : ℤ :=
  (((List.finRange 6).permutations').map
    (fun p => coefficient certificate (on A (readPerm p)))).sum

lemma sym6_eq (A : Mat 6) : symmetric (coefficient certificate) A = sym6 A :=
  ((List.permutations_perm_permutations' (List.finRange 6)).map
    (fun p => coefficient certificate (on A (readPerm p)))).sum_eq

def check6 (i : ℕ) : Bool :=
  decide (sym6 (colex 6 cr6[i]!) < 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep0 : check6 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep1 : check6 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep2 : check6 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep3 : check6 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep4 : check6 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep5 : check6 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep6 : check6 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep7 : check6 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep8 : check6 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep9 : check6 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep10 : check6 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep11 : check6 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep12 : check6 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep13 : check6 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep14 : check6 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep15 : check6 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep16 : check6 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep17 : check6 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep18 : check6 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep19 : check6 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep20 : check6 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep21 : check6 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep22 : check6 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep23 : check6 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep24 : check6 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep25 : check6 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep26 : check6 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep27 : check6 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep28 : check6 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep29 : check6 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep30 : check6 30 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep31 : check6 31 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep32 : check6 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep33 : check6 33 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep34 : check6 34 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep35 : check6 35 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep36 : check6 36 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma rep37 : check6 37 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
lemma check_all (i : Fin cr6.size) : check6 i.val = true := by
  fin_cases i
  · exact rep0
  · exact rep1
  · exact rep2
  · exact rep3
  · exact rep4
  · exact rep5
  · exact rep6
  · exact rep7
  · exact rep8
  · exact rep9
  · exact rep10
  · exact rep11
  · exact rep12
  · exact rep13
  · exact rep14
  · exact rep15
  · exact rep16
  · exact rep17
  · exact rep18
  · exact rep19
  · exact rep20
  · exact rep21
  · exact rep22
  · exact rep23
  · exact rep24
  · exact rep25
  · exact rep26
  · exact rep27
  · exact rep28
  · exact rep29
  · exact rep30
  · exact rep31
  · exact rep32
  · exact rep33
  · exact rep34
  · exact rep35
  · exact rep36
  · exact rep37

lemma negative (A : Mat 6) (hA : Good A) :
    symmetric (coefficient certificate) A < 0 := by
  obtain ⟨i,hi⟩ := ccover6 A hA
  rw [symmetric_reindex _ hi, sym6_eq]
  have h := check_all i
  rw [check6, getElem!_pos cr6 i.val i.isLt] at h
  exact of_decide_eq_true h

/-- All six-tuples count, including those with repeated entries. The
symmetrized sum has the same sign as the original sum, contradicting
the strict bound on every possible sample. -/
theorem active (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (tri : G.CliqueFree 3) (card : Fintype.card V = 24) (lo : 200 ≤ edges G) :
    ∃ c : V → Bool, loss G c ≤ 50 := by
  by_contra! h
  have bad (c : V → Bool) : 51 ≤ loss G c := by have := h c; omega
  have hneg : (∑ a : Fin 6 → V, symmetric (coefficient certificate) (sample G a)) < 0 := by
    have hlt : (∑ a : Fin 6 → V, symmetric (coefficient certificate) (sample G a)) <
        ∑ _a : Fin 6 → V, (0 : ℤ) := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro a _
      exact negative _ (good_sample tri a)
    simpa using hlt
  rw [sum_symmetric] at hneg
  exact not_lt_of_ge (mul_nonneg (by positivity) (coefficient_sum G card lo bad certificate)) hneg

/-- Restrict to the positive-degree vertices and extend the cut arbitrarily. -/
lemma from_active (h : ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    G.CliqueFree 3 → Fintype.card V = 24 → 200 ≤ edges G →
    ∃ c : V → Bool, loss G c ≤ 50) :
    OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H2_R2.H1 := by
  intro G tri w d S lo _ _ cnt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  let T := univ.filter (fun i => 0 < d i)
  have card : Fintype.card T = 24 := (Fintype.card_coe T).trans cnt
  let : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  let H : SimpleGraph T := G.comap Subtype.val
  have triH : H.CliqueFree 3 := by
    intro W hW
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp hW
    exact tri {a.val,b.val,c.val} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
  have live {i j : Fin 25} (e : G.Adj i j) : i ∈ T := by
    have le : w i j ≤ d i := single_le_sum (f := w i) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have one : w i j = 1 := if_pos e
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have restrict_sum (f : Fin 25 → ℤ) (hf : ∀ i, i ∉ T → f i = 0) :
      ∑ i, f i = ∑ i : T, f i.val := by
    rw [← sum_subtype T (fun _ => Iff.rfl) f]
    exact (sum_subset (subset_univ T) (fun i _ => hf i)).symm
  have restrict_pairs (f : Fin 25 → Fin 25 → ℤ)
      (hf : ∀ i j, ¬ G.Adj i j → f i j = 0) :
      ∑ i, ∑ j, f i j = ∑ i : T, ∑ j : T, f i.val j.val := by
    rw [restrict_sum (fun i => ∑ j, f i j)
      (fun i hi => sum_eq_zero fun j _ => hf i j (fun e => hi (live e)))]
    exact sum_congr rfl fun i _ => restrict_sum (f i.val)
      (fun j hj => hf _ j (fun e => hj (live e.symm)))
  have he : (S : ℤ) = edges H := by
    simp only [S, d, w, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact restrict_pairs (fun i j => if G.Adj i j then 1 else 0) (fun _ _ h' => if_neg h')
  obtain ⟨c,hc⟩ := h T H triH card (by omega)
  let f (i : Fin 25) := if hi : i ∈ T then c ⟨i,hi⟩ else false
  have ext (i : T) : f i.val = c i := dif_pos i.property
  have hf : loss G f = loss H c := by
    unfold loss
    rw [restrict_pairs (fun i j => if G.Adj i j ∧ f i = f j then 1 else 0)
      (fun _ _ hn => if_neg (fun e => hn e.1))]
    simp only [ext, H, SimpleGraph.comap_adj]
  refine ⟨f, ?_⟩
  rw [← hf] at hc
  unfold loss at hc
  exact_mod_cast hc

end E23Certificate

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H2_R2.H1 := by
  exact E23Certificate.from_active E23Certificate.active
