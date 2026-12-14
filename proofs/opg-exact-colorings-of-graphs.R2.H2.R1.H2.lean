import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H2_R1
import Mathlib

section CanonicalTransfer

/-! The marked-graph transport below is reproduced from the canonical near-range
reduction by @i-qedaudit, using @Air-crypto’s finite equivalence. -/

open scoped Sym2
open Finset
open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2
namespace EricksonUpper.CanonicalTransfer

lemma pal_mem {V C : Type*} [DecidableEq V] [DecidableEq C] (edge : V → V → C)
    (d k : C) (U : Finset V) :
    k ∈ insert d (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2) ↔
      k=d ∨ ∃ u∈U, ∃ v∈U, u≠v ∧ edge u v=k := by
  simp only [mem_insert,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

lemma transfer {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {c m : ℕ} (hn : Fintype.card V ≤ 2*c) (hc : Fintype.card C=c)
    (edge : Option V → Option V → C) (sym : ∀ i j, edge i j=edge j i)
    (valid :
      let pal := fun U : Finset (Option V) =>
        insert (edge none none) (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => edge p.1 p.2)
      pal univ=univ ∧ ∀ U, none∈U → (pal U).card≠m) :
    ∃ n ≤ 2*c, ∃ code : Sym2 (Option (Fin n)) → Fin c,
      let color := fun U : Finset (Option (Fin n)) => insert (code s(none,none))
        (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))
      color univ=univ ∧ ∀ U, none∈U → (color U).card≠m := by
  classical
  let t := (Fintype.equivFin V).symm.optionCongr
  let f := Fintype.equivFinOfCardEq hc
  let code := Sym2.lift ⟨fun i j => f (edge (t i) (t j)), fun i j => congrArg f (sym _ _)⟩
  let pal := fun U : Finset (Option V) => insert (edge none none)
    (((U ×ˢ U).filter fun p => p.1≠p.2).image fun p => edge p.1 p.2)
  let pal' := fun U : Finset (Option (Fin (Fintype.card V))) => insert (code s(none,none))
    (((U ×ˢ U).filter fun p => p.1≠p.2).image fun p => code s(p.1,p.2))
  have tt : t none=none := rfl
  have co (U) : pal' U = (pal (U.image t)).image f := by
    ext k
    change k∈insert _ _ ↔ k∈(pal _).image f
    rw [pal_mem (fun u v => code s(u,v)),mem_image]
    simp only [pal,pal_mem,mem_image]
    change (k=f (edge none none) ∨ ∃ u∈U, ∃ v∈U, u≠v ∧ f (edge (t u) (t v))=k) ↔ _
    constructor
    · rintro (rfl|⟨u,hu,v,hv,hn,hk⟩)
      · exact ⟨_,Or.inl rfl,rfl⟩
      · exact ⟨_,Or.inr ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,t.injective.ne hn,rfl⟩,hk⟩
    · rintro ⟨k',h,rfl⟩
      rcases h with rfl|⟨u,⟨i,hi,rfl⟩,v,⟨j,hj,rfl⟩,hne,hk⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i,hi,j,hj,fun e => hne (congrArg t e),congrArg f hk⟩
  change pal univ=univ ∧ ∀ U, none∈U → (pal U).card≠m at valid
  refine ⟨Fintype.card V,hn,code,?_,?_⟩
  · change pal' univ=univ
    rw [co,Finset.image_univ_equiv,valid.1,Finset.image_univ_equiv]
  · intro U hU
    change (pal' U).card ≠ m
    rw [co,card_image_of_injective _ f.injective]
    apply valid.2
    exact tt ▸ mem_image_of_mem t hU

end EricksonUpper.CanonicalTransfer
end CanonicalTransfer

section SourceXorArithmetic

namespace EricksonXorArithmetic

def Realizable (k : Nat) : Prop :=
  ∃ n a b e d : Nat, 4*a+6*b+7*e+8*d ≤ n ∧ k+3*a+8*b+14*e+21*d = n*(n-1)/2

def Realizable3 (k : Nat) : Prop :=
  ∃ n a b d : Nat, 4*a+6*b+8*d ≤ n ∧ k+3*a+8*b+21*d = n*(n-1)/2

def bad : List Nat := [2,4,5,8,9,11,16,17,19,23,26,27,29,32,35,40,43,46,48,51,53,59,65,68,71,73,79,86,87,90,95,110,113,123,135,138,156,164,177,192,205]

def forbidden : List Nat := [3,4,5,6,7,9,10,11,12,13,17,18,19,20,21,24,25,27,28,29,30,31,33,34,36,37,41,42,44,45,47,48,49,50,52,53,54,55,60,61,66,67,69,70,72,73,74,75,80,81,87,88,89,91,92,96,97,111,112,114,115,124,125,136,137,139,140,157,158,165,166,178,179,193,194,206,207]

theorem three_into_four {k : Nat} (h : Realizable3 k) : Realizable k := by
  obtain ⟨n,a,b,d,cap,total⟩ := h
  exact ⟨n,a,b,0,d,by omega,by omega⟩

private theorem tri_increment (n : Nat) :
    (n+1)*((n+1)-1)/2 = n*(n-1)/2+n := by
  have prod : (n+1)*n=n*(n-1)+2*n := by
    cases n with
    | zero => decide
    | succ n => simp [Nat.succ_mul,Nat.mul_succ]; omega
  rw [Nat.add_sub_cancel,prod]
  omega

private theorem next_triangle (k : Nat) :
    ∃ n r : Nat, 1 ≤ n ∧ r < n ∧ k+r=n*(n-1)/2 := by
  induction k with
  | zero => exact ⟨1,0,by decide,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨n,r,pos,below,eq⟩ := ih
    by_cases zero : r=0
    · refine ⟨n+1,n-1,by omega,by omega,?_⟩
      rw [tri_increment]
      omega
    · exact ⟨n,r-1,pos,by omega,by omega⟩

/-- Normalizing the 8-deficit count modulo 3 and the 3-deficit count modulo
7 controls the number of vertices lost to both remainders. -/
private theorem deficit_witness {r n : Nat} (large : 14 ≤ r) (room : 8*r+484 ≤ 21*n) :
    ∃ a b d : Nat, 4*a+6*b+8*d ≤ n ∧ r=3*a+8*b+21*d := by
  let b := (2*r)%3
  let t := (r-8*b)/3
  let a := t%7
  let d := t/7
  have hb : b < 3 := by dsimp [b]; omega
  have ha : a < 7 := by dsimp [a]; omega
  have valid : r = 3*a+8*b+21*d := by
    dsimp [a,b,t,d]
    omega
  exact ⟨a,b,d,by omega,valid⟩

theorem large_three (k : Nat) (high : 904 ≤ k) : Realizable3 k := by
  obtain ⟨n,r,_,below,eq⟩ := next_triangle k
  have nlarge : 44 ≤ n := by
    apply Classical.byContradiction
    intro h
    have top := Nat.mul_le_mul (show n ≤ 43 by omega) (show n-1 ≤ 42 by omega)
    change n*(n-1) ≤ 1806 at top
    omega
  by_cases near : 14 ≤ r
  · obtain ⟨a,b,d,cap,form⟩ := deficit_witness near (show 8*r+484 ≤ 21*n by omega)
    exact ⟨n,a,b,d,cap,by omega⟩
  · have inc := tri_increment n
    obtain ⟨a,b,d,cap,form⟩ := deficit_witness (show 14 ≤ r+n by omega)
      (show 8*(r+n)+484 ≤ 21*(n+1) by omega)
    exact ⟨n+1,a,b,d,cap,by omega⟩

end EricksonXorArithmetic

end SourceXorArithmetic

section SourceSevenFiniteCore

/-! Finite homogeneous spectra, after @ordinarybob's construction on the Erickson desk. -/
namespace EricksonSevenFinite

structure Modes where
  aa : Nat
  atail : Nat
  bb : Nat
  btail : Nat
  dd : Nat
  dtail : Nat
  ab : Nat
  ad : Nat
  bd : Nat
  deriving DecidableEq

def pick (k n : Nat) : Nat := if k=0 then 0 else if k=1 then min n 1 else n

def mass (w : Modes) (a b d : Nat) : Nat :=
  1 + pick w.aa (a*(a-1)/2) + pick w.atail a + pick w.bb (b*(b-1)/2) + pick w.btail b +
    pick w.dd (d*(d-1)/2) + pick w.dtail d + pick w.ab (a*b) + pick w.ad (a*d) + pick w.bd (b*d)

structure Template where
  a : Nat
  b : Nat
  d : Nat
  modes : Modes

def Fits (w : Template) (c m : Nat) : Prop :=
  w.a+w.b+w.d ≤ 2*c ∧ mass w.modes w.a w.b w.d = c ∧
    ∀ x ≤ w.a, ∀ y ≤ w.b, ∀ z ≤ w.d, mass w.modes x y z ≠ m

def Covered (c mask : Nat) : Prop :=
  ∀ m, mask.testBit m = true → ∃ w : Template, Fits w c m

def check (w : Template) (c mask : Nat) : Bool :=
  decide (w.a+w.b+w.d ≤ 2*c ∧ mass w.modes w.a w.b w.d = c) &&
    (List.range (w.a+1)).all (fun x => (List.range (w.b+1)).all (fun y =>
      (List.range (w.d+1)).all (fun z => !(mask.testBit (mass w.modes x y z)))))

theorem checked {w : Template} {c mask : Nat} (h : check w c mask = true) : Covered c mask := by
  intro m hm
  unfold check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨hn,hc⟩ := of_decide_eq_true h₁
  refine ⟨w,hn,hc,?_⟩
  intro x hx y hy z hz eq
  have u := List.all_eq_true.mp h₂ x (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u y (List.mem_range.mpr (by omega))
  have t := List.all_eq_true.mp v z (List.mem_range.mpr (by omega))
  simp [eq,hm] at t

theorem union {c a b : Nat} (ha : Covered c a) (hb : Covered c b) : Covered c (a ||| b) := by
  intro m h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (ha m) (hb m)

theorem empty (c : Nat) : Covered c 0 := by
  intro m hm
  simp at hm

/-- Combine the masks independently certified by a list of finite colorings. -/
def joinedMasks : List (Template × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 ||| joinedMasks ps

theorem certifyPieces (c : Nat) (pieces : List (Template × Nat)) :
    (pieces.all fun p => check p.1 c p.2) = true → Covered c (joinedMasks pieces) := by
  induction pieces with
  | nil =>
    intro _
    exact empty c
  | cons p ps ih =>
    intro valid
    simp only [List.all_cons, Bool.and_eq_true] at valid
    exact union (checked valid.1) (ih valid.2)

structure Row where
  c : Nat
  mask : Nat
  proof : Covered c mask

instance : Inhabited Row := ⟨⟨0,0,empty 0⟩⟩

open EricksonXorArithmetic in
def required (c m : Nat) : Bool :=
  forbidden.contains m && decide (m < c) &&
  (!bad.contains (m-1) || bad.contains (c-1)) &&
  (!bad.contains (m-2) || bad.contains (c-2))

end EricksonSevenFinite

end SourceSevenFiniteCore

section SourceFamilySpec

namespace EricksonFamily

/-- The second parameter counts distinct internal colors on n vertices.
Each block changes the rainbow count by its stated deficit. -/
def Spec (n k : Nat) : Prop :=
  ∃ a b e d : Nat, 4*a+6*b+7*e+8*d ≤ n ∧
    k+3*a+8*b+14*e+21*d = n*(n-1)/2

def triangle (n : Nat) : Nat := n*(n-1)/2

theorem triangle_succ (n : Nat) : triangle (n+1) = triangle n+n := by
  cases n with
  | zero => rfl
  | succ v =>
    change (v+1+1)*(v+1)/2 = (v+1)*v/2+(v+1)
    have alg : (v+1+1)*(v+1)=(v+1)*v+2*(v+1) := by
      calc
        _ = v*(v+1)+2*(v+1) := by rw [show v+1+1=v+2 by omega,Nat.add_mul]
        _ = _ := by rw [Nat.mul_comm v (v+1)]
    rw [alg]
    omega

theorem triangle_sum (n m : Nat) :
    triangle (n+m) = triangle n + triangle m + n*m := by
  induction m with
  | zero => simp [triangle]
  | succ m ih =>
    rw [Nat.add_succ,triangle_succ,ih,triangle_succ,Nat.mul_succ]
    omega

theorem spec_rainbow (n : Nat) : Spec n (triangle n) :=
  ⟨0,0,0,0,by simp,by simp [triangle]⟩

theorem spec_join {n k m l : Nat} (left : Spec n k) (right : Spec m l) :
    Spec (n+m) (k+l+n*m) := by
  obtain ⟨a,b,e,d,cap,eq⟩ := left
  obtain ⟨a',b',e',d',cap',eq'⟩ := right
  have total := triangle_sum n m
  unfold triangle at total
  refine ⟨a+a',b+b',e+e',d+d',?_,?_⟩ <;> simp only [Nat.mul_add] <;> omega

end EricksonFamily

end SourceFamilySpec

section SourceFourSixTail

namespace EricksonFamily.FourSix

def Layout (n k : Nat) : Prop :=
  ∃ a b : Nat, 4*a+6*b≤n ∧ k+3*a+8*b=triangle n

private theorem next_triangle (k : Nat) : ∃ n r : Nat, 0<n ∧ r<n ∧ k+r=triangle n := by
  induction k with
  | zero => exact ⟨1,0,by decide,by decide,rfl⟩
  | succ k ih =>
    obtain ⟨n,r,pos,lt,eq⟩ := ih
    by_cases zero : r=0
    · refine ⟨n+1,n-1,by omega,by omega,?_⟩
      rw [triangle_succ]
      omega
    · exact ⟨n,r-1,pos,by omega,by omega⟩

/-- A nonnegative 3,8 decomposition in which the number of four-blocks is bounded. -/
theorem efficient {r : Nat} (enough : 14≤r) :
    ∃ a b : Nat, 3*a+8*b=r ∧ 4*(4*a+6*b)≤3*r+49 := by
  let a := (3*r)%8
  let b := (r-3*a)/8
  have small : a≤7 := by dsimp [a]; omega
  have room : 3*a≤r := by
    by_cases large : 21≤r
    · omega
    · have casesR : r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 := by omega
      dsimp [a]
      rcases casesR with h | h | h | h | h | h | h <;> subst r <;> decide
  have repr : 3*a+8*b=r := by dsimp [a,b] at *; omega
  exact ⟨a,b,repr,by omega⟩

/-- With only four- and six-point blocks, every sufficiently large internal
palette count is realizable. The threshold here comes from the explicit estimate. -/
theorem tail {k : Nat} (high : 3404≤k) : ∃ n, Layout n k := by
  obtain ⟨n,r,_,lt,eq⟩ := next_triangle k
  have big : 84≤n := by
    apply Classical.byContradiction
    intro no
    have bound := Nat.mul_le_mul (show n≤83 by omega) (show n-1≤82 by omega)
    change n*(n-1)≤6806 at bound
    unfold triangle at eq
    omega
  by_cases near : 14≤r
  · obtain ⟨a,b,repr,space⟩ := efficient near
    exact ⟨n,a,b,by omega,by omega⟩
  · obtain ⟨a,b,repr,space⟩ := efficient (show 14≤r+n by omega)
    refine ⟨n+1,a,b,by omega,?_⟩
    rw [triangle_succ]
    omega

end EricksonFamily.FourSix

end SourceFourSixTail

section SourceFourSixDecider

namespace EricksonFamily.FourSix

def test (n k : Nat) : Bool :=
  let r := triangle n-k
  let a := (3*r)%8
  let b := (r-3*a)/8
  decide (k≤triangle n ∧ 3*a+8*b=r ∧ 4*a+6*b≤n)

/-- In a 3a+8b representation, replacing eight four-blocks by three
six-blocks removes fourteen vertices. This gives the least-cost representative. -/
theorem test_iff {n k : Nat} : test n k = true ↔ Layout n k := by
  let r := triangle n-k
  let a := (3*r)%8
  let b := (r-3*a)/8
  change decide (k≤triangle n ∧ 3*a+8*b=r ∧ 4*a+6*b≤n) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨le,eq,room⟩
    exact ⟨a,b,room,by dsimp [r] at eq; omega⟩
  · rintro ⟨u,v,room,eq⟩
    have hr : r=3*u+8*v := by dsimp [r]; omega
    have ha : a=u%8 := by dsimp [a]; omega
    have hb : b=3*(u/8)+v := by dsimp [b]; omega
    exact ⟨by omega,by omega,by omega⟩

theorem small_order {n k : Nat} (low : k<3404) (h : Layout n k) : n<86 := by
  obtain ⟨a,b,cap,eq⟩ := h
  by_cases small : n<86
  · exact small
  · have mul := Nat.mul_le_mul_left n (show 85≤n-1 by omega)
    rw [Nat.mul_comm n 85] at mul
    unfold triangle at eq
    omega

end EricksonFamily.FourSix

end SourceFourSixDecider

section SourceFourSixData

namespace EricksonFamily.FourSix

def gaps : List Nat := [2,4,5,8,9,11,14,16,17,19,23,24,26,27,29,31,32,35,38,40,41,43,46,48,51,53,54,56,59,61,64,65,68,71,73,74,76,79,81,84,86,87,90,92,93,95,98,100,103,107,110,113,115,116,118,119,121,123,126,131,132,135,138,140,143,146,148,149,151,156,158,161,164,167,169,170,172,177,180,183,185,189,192,197,200,203,205,206,208,213,218,221,224,227,230,232,235,240,243,246,248,255,263,266,269,271,272,274,277,279,287,290,296,299,304,312,315,318,320,323,330,338,341,344,347,349,352,365,368,373,377,380,393,396,399,401,404,422,428,431,434,436,452,455,460,467,483,486,489,491,492,494,499,515,524,527,548,551,554,556,585,588,591,593,617,620,629,653,656,659,661,690,696,699,704,728,731,767,770,773,775,778,807,816,848,851,856,893,896,901,933,945,977,980,985,1028,1031,1068,1115,1118,1121,1123,1172,1212,1215,1265,1268,1313,1365,1368,1424,1472,1527,1530,1535,1640,1701,1817,1884,2003,2006,2132,2201,2333,2543,3147]
def targets : List Nat := [3,4,5,6,7,9,10,11,12,13,15,16,17,18,19,20,21,24,25,26,27,28,29,30,31,32,33,34,36,37,39,40,41,42,43,44,45,47,48,49,50,52,53,54,55,56,57,58,60,61,62,63,65,66,67,69,70,72,73,74,75,76,77,78,80,81,82,83,85,86,87,88,89,91,92,93,94,95,96,97,99,100,101,102,104,105,108,109,111,112,114,115,116,117,118,119,120,121,122,123,124,125,127,128,132,133,134,136,137,139,140,141,142,144,145,147,148,149,150,151,152,153,157,158,159,160,162,163,165,166,168,169,170,171,172,173,174,178,179,181,182,184,185,186,187,190,191,193,194,198,199,201,202,204,205,206,207,208,209,210,214,215,219,220,222,223,225,226,228,229,231,232,233,234,236,237,241,242,244,245,247,248,249,250,256,257,264,265,267,268,270,271,272,273,274,275,276,278,279,280,281,288,289,291,292,297,298,300,301,305,306,313,314,316,317,319,320,321,322,324,325,331,332,339,340,342,343,345,346,348,349,350,351,353,354,366,367,369,370,374,375,378,379,381,382,394,395,397,398,400,401,402,403,405,406,423,424,429,430,432,433,435,436,437,438,453,454,456,457,461,462,468,469,484,485,487,488,490,491,492,493,494,495,496,500,501,516,517,525,526,528,529,549,550,552,553,555,556,557,558,586,587,589,590,592,593,594,595,618,619,621,622,630,631,654,655,657,658,660,661,662,663,691,692,697,698,700,701,705,706,729,730,732,733,768,769,771,772,774,775,776,777,779,780,808,809,817,818,849,850,852,853,857,858,894,895,897,898,902,903,934,935,946,947,978,979,981,982,986,987,1029,1030,1032,1033,1069,1070,1116,1117,1119,1120,1122,1123,1124,1125,1173,1174,1213,1214,1216,1217,1266,1267,1269,1270,1314,1315,1366,1367,1369,1370,1425,1426,1473,1474,1528,1529,1531,1532,1536,1537,1641,1642,1702,1703,1818,1819,1885,1886,2004,2005,2007,2008,2133,2134,2202,2203,2334,2335,2544,2545,3148,3149]

private def checkEntry (k n : Nat) : Bool :=
  if gaps.contains k then (List.range 86).all (fun i => !test i k) else test n k

structure Band where
  start : Nat
  orders : Array Nat
  checks : (List.range orders.size).all (fun i => checkEntry (start+i) orders[i]!) = true

theorem classification_at (band : Band) {j : Nat} (hj : j<band.orders.size) (low : band.start+j<3404) :
    (∃ n, Layout n (band.start+j)) ↔ band.start+j ∉ gaps := by
  have ok := List.all_eq_true.mp band.checks j (List.mem_range.mpr hj)
  by_cases missing : band.start+j ∈ gaps
  · have checks : (List.range 86).all (fun i => !test i (band.start+j)) = true := by
      simpa [checkEntry,missing] using ok
    constructor
    · rintro ⟨n,hn⟩
      have hn86 := small_order low hn
      have fails := List.all_eq_true.mp checks n (List.mem_range.mpr hn86)
      simp [test_iff.mpr hn] at fails
    · intro no
      exact (no missing).elim
  · have found : test band.orders[j]! (band.start+j) = true := by
      simpa [checkEntry,missing] using ok
    exact ⟨fun _ => missing,fun _ => ⟨band.orders[j]!,test_iff.mp found⟩⟩

end EricksonFamily.FourSix

end SourceFourSixData

section SourcePalette432Masks

namespace Erickson432
open EricksonFamily.FourSix EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- The two bits record whether the full internal palettes at shifts one and two are gaps. -/
def baseMask : Bool → Bool → Nat
  | false, false => 0x0
  | false, true => 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000008000000000000000000000000000000008000000000000000040000000000000000000000000000001200000000000000000000000000000400000000000000008000000000000000000000000000080000000000000040000000000000000000000000212000000000000040000000000040000000000000480000000000008000000000048000000000002400000000040000000000029200000000000400000000240000000000848000000080080000000848000000004240000000402000000129200000000240000042410000000a4800000804800000a48000000524000024020002149200020424000524100004a480048848004a4901025240424120294920205242524908524808a405209029240410a402250804850008500090004000000
  | true, false => 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000040000000000000000000000000000000040000000000000000200000000000000000000000000000009000000000000000000000000000002000000000000000040000000000000000000000000000400000000000000200000000000000000000000001090000000000000200000000000200000000000002400000000000040000000000240000000000012000000000200000000000149000000000002000000001200000000004240000000400400000004240000000021200000002010000000949000000001200000212080000005240000040240000052400000029200001201000109490001021200029208000252400244240025248081292021209014949010292129248421240452025048129201084901128202420024200008100008000
  | true, true => 0x300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000c00000000000000000000000000000000c000000000000000060000000000000000000000000000001b0000000000000000000000000000060000000000000000c0000000000000000000000000000c000000000000006000000000000000000000000031b0000000000000600000000000600000000000006c000000000000c00000000006c00000000000360000000006000000000003db00000000000600000000360000000000c6c0000000c00c0000000c6c0000000063600000006030000001bdb00000000360000063618000000f6c00000c06c00000f6c0000007b60000360300031fdb000306360007b6180006f6c006cc6c006f6d81837b606361b03dfdb0307b637b6d8c736c0cf607f0d83fb60718ff03378e06c7002c700098104008000

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def requiredAt (m : Nat) (one two : Bool) : Bool :=
  !EricksonXorArithmetic.forbidden.contains m && !(decide (m=16)) &&
    (!gaps.contains (m-1) || one) && (!gaps.contains (m-2) || two)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem masks_correct (one two : Bool) :
    targets.all (fun m => decide ((baseMask one two).testBit m = requiredAt m one two)) = true := by
  cases one <;> cases two <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mask_bit {m : Nat} (hm : m∈targets) (one two : Bool) :
    (baseMask one two).testBit m = requiredAt m one two :=
  of_decide_eq_true (List.all_eq_true.mp (masks_correct one two) m hm)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- Keep exactly those forbidden palette sizes strictly below c. -/
def rowMask (c : Nat) : Nat :=
  baseMask (gaps.contains (c-1)) (gaps.contains (c-2)) % ((1 : Nat) <<< c)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
structure WitnessRow where
  c : Nat
  proof : Covered c (rowMask c)

end Erickson432

end SourcePalette432Masks

section SourcePalette432Part00

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_17 : Covered 17 (rowMask 17) :=
  certifyPieces 17 [
    ⟨⟨0,6,0,⟨0,0,2,1,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_18 : Covered 18 (rowMask 18) :=
  certifyPieces 18 [
    ⟨⟨1,5,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_20 : Covered 20 (rowMask 20) :=
  certifyPieces 20 [
    ⟨⟨2,4,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_24 : Covered 24 (rowMask 24) :=
  certifyPieces 24 [
    ⟨⟨1,6,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_25 : Covered 25 (rowMask 25) :=
  certifyPieces 25 [
    ⟨⟨2,5,0,⟨1,2,2,1,0,0,2,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_27 : Covered 27 (rowMask 27) :=
  certifyPieces 27 [
    ⟨⟨2,5,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_28 : Covered 28 (rowMask 28) :=
  certifyPieces 28 [
    ⟨⟨3,5,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, 0x4008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_29 : Covered 29 (rowMask 29) :=
  certifyPieces 29 [
    ⟨⟨0,7,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_30 : Covered 30 (rowMask 30) :=
  certifyPieces 30 [
    ⟨⟨0,8,0,⟨0,0,2,1,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_31 : Covered 31 (rowMask 31) :=
  certifyPieces 31 [
    ⟨⟨1,7,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_32 : Covered 32 (rowMask 32) :=
  certifyPieces 32 [
    ⟨⟨2,6,0,⟨1,2,2,1,0,0,2,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_33 : Covered 33 (rowMask 33) :=
  certifyPieces 33 [
    ⟨⟨3,7,0,⟨1,2,0,2,0,0,2,0,0⟩⟩, 0x104008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_34 : Covered 34 (rowMask 34) :=
  certifyPieces 34 [
    ⟨⟨2,8,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_36 : Covered 36 (rowMask 36) :=
  certifyPieces 36 [
    ⟨⟨4,6,0,⟨1,2,0,2,0,0,2,0,0⟩⟩, 0x100008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_37 : Covered 37 (rowMask 37) :=
  certifyPieces 37 [
    ⟨⟨0,8,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_39 : Covered 39 (rowMask 39) :=
  certifyPieces 39 [
    ⟨⟨1,8,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x100008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_40 : Covered 40 (rowMask 40) :=
  certifyPieces 40 [
    ⟨⟨2,7,0,⟨1,2,2,1,0,0,2,0,0⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_41 : Covered 41 (rowMask 41) :=
  certifyPieces 41 [
    ⟨⟨3,6,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8000008000⟩,
    ⟨⟨2,8,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x100000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_42 : Covered 42 (rowMask 42) :=
  certifyPieces 42 [
    ⟨⟨3,6,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x18104000000⟩,
    ⟨⟨2,9,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_43 : Covered 43 (rowMask 43) :=
  certifyPieces 43 [
    ⟨⟨5,5,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x10004000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_44 : Covered 44 (rowMask 44) :=
  certifyPieces 44 [
    ⟨⟨2,7,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8100008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_45 : Covered 45 (rowMask 45) :=
  certifyPieces 45 [
    ⟨⟨1,8,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x90004000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_47 : Covered 47 (rowMask 47) :=
  certifyPieces 47 [
    ⟨⟨0,10,0,⟨0,0,2,1,0,0,0,0,0⟩⟩, 0x8100008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_48 : Covered 48 (rowMask 48) :=
  certifyPieces 48 [
    ⟨⟨1,9,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x90004000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_49 : Covered 49 (rowMask 49) :=
  certifyPieces 49 [
    ⟨⟨1,10,0,⟨0,1,2,1,0,0,1,0,0⟩⟩, 0x8000008000⟩,
    ⟨⟨5,6,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x100000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_50 : Covered 50 (rowMask 50) :=
  certifyPieces 50 [
    ⟨⟨2,9,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x90000000000⟩,
    ⟨⟨4,9,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_52 : Covered 52 (rowMask 52) :=
  certifyPieces 52 [
    ⟨⟨3,7,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x8100000000⟩,
    ⟨⟨3,9,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_53 : Covered 53 (rowMask 53) :=
  certifyPieces 53 [
    ⟨⟨5,6,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x90004000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_54 : Covered 54 (rowMask 54) :=
  certifyPieces 54 [
    ⟨⟨2,8,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8100008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_55 : Covered 55 (rowMask 55) :=
  certifyPieces 55 [
    ⟨⟨1,9,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x98104000000⟩,
    ⟨⟨5,8,0,⟨1,2,0,2,0,0,2,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_56 : Covered 56 (rowMask 56) :=
  certifyPieces 56 [
    ⟨⟨0,10,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x90004000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_57 : Covered 57 (rowMask 57) :=
  certifyPieces 57 [
    ⟨⟨0,11,0,⟨0,0,2,1,0,0,0,0,0⟩⟩, 0x8100008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_58 : Covered 58 (rowMask 58) :=
  certifyPieces 58 [
    ⟨⟨1,10,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x100090004000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_60 : Covered 60 (rowMask 60) :=
  certifyPieces 60 [
    ⟨⟨6,6,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x200008100000000⟩,
    ⟨⟨7,8,0,⟨0,1,1,1,0,0,2,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_61 : Covered 61 (rowMask 61) :=
  certifyPieces 61 [
    ⟨⟨2,11,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x500080004000000⟩,
    ⟨⟨3,10,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x10000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_62 : Covered 62 (rowMask 62) :=
  certifyPieces 62 [
    ⟨⟨3,8,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x200008000008000⟩,
    ⟨⟨4,10,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x100000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_63 : Covered 63 (rowMask 63) :=
  certifyPieces 63 [
    ⟨⟨3,8,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x500090004000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_65 : Covered 65 (rowMask 65) :=
  certifyPieces 65 [
    ⟨⟨2,9,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x4200008100008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_66 : Covered 66 (rowMask 66) :=
  certifyPieces 66 [
    ⟨⟨1,10,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x2c600098104000000⟩,
    ⟨⟨3,9,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x100000000000000⟩,
    ⟨⟨4,10,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_67 : Covered 67 (rowMask 67) :=
  certifyPieces 67 [
    ⟨⟨0,11,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x8400090004000000⟩,
    ⟨⟨6,7,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x100000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_69 : Covered 69 (rowMask 69) :=
  certifyPieces 69 [
    ⟨⟨1,11,0,⟨0,1,2,2,0,0,1,0,0⟩⟩, 0x24200000100008000⟩,
    ⟨⟨4,8,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x8000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_70 : Covered 70 (rowMask 70) :=
  certifyPieces 70 [
    ⟨⟨4,8,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8100090004000000⟩,
    ⟨⟨1,12,0,⟨0,1,2,1,0,0,1,0,0⟩⟩, 0x400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_72 : Covered 72 (rowMask 72) :=
  certifyPieces 72 [
    ⟨⟨6,8,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x24200008100000000⟩,
    ⟨⟨2,12,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_73 : Covered 73 (rowMask 73) :=
  certifyPieces 73 [
    ⟨⟨6,7,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x8500010004000000⟩,
    ⟨⟨5,11,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x80000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_74 : Covered 74 (rowMask 74) :=
  certifyPieces 74 [
    ⟨⟨3,11,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x24200000100000000⟩,
    ⟨⟨3,9,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8000008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_75 : Covered 75 (rowMask 75) :=
  certifyPieces 75 [
    ⟨⟨3,9,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x24600098104000000⟩,
    ⟨⟨3,12,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x8100000000000000⟩,
    ⟨⟨4,8,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_76 : Covered 76 (rowMask 76) :=
  certifyPieces 76 [
    ⟨⟨3,9,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x8500010000000000⟩,
    ⟨⟨7,9,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, 0x80004000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_77 : Covered 77 (rowMask 77) :=
  certifyPieces 77 [
    ⟨⟨2,10,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x4200008100008000⟩,
    ⟨⟨5,8,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x20000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_78 : Covered 78 (rowMask 78) :=
  certifyPieces 78 [
    ⟨⟨3,10,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x10008500090004000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_80 : Covered 80 (rowMask 80) :=
  certifyPieces 80 [
    ⟨⟨0,13,0,⟨0,0,2,1,0,0,0,0,0⟩⟩, 0x20024000008100008000⟩,
    ⟨⟨6,8,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x200000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_81 : Covered 81 (rowMask 81) :=
  certifyPieces 81 [
    ⟨⟨1,12,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x50008100090004000000⟩,
    ⟨⟨6,9,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, 0x400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_82 : Covered 82 (rowMask 82) :=
  certifyPieces 82 [
    ⟨⟨4,9,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x20024000008100000000⟩,
    ⟨⟨2,12,0,⟨0,2,2,2,0,0,1,0,0⟩⟩, 0x200000000008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_83 : Covered 83 (rowMask 83) :=
  certifyPieces 83 [
    ⟨⟨4,9,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x50008000090004000000⟩,
    ⟨⟨2,13,0,⟨0,2,2,1,0,0,1,0,0⟩⟩, 0x500000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_85 : Covered 85 (rowMask 85) :=
  certifyPieces 85 [
    ⟨⟨5,9,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x420024200000100000000⟩,
    ⟨⟨3,12,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_86 : Covered 86 (rowMask 86) :=
  certifyPieces 86 [
    ⟨⟨6,8,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x810008100090000000000⟩,
    ⟨⟨4,13,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x40000400000004000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_87 : Covered 87 (rowMask 87) :=
  certifyPieces 87 [
    ⟨⟨6,8,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x2420024200008100000000⟩,
    ⟨⟨3,10,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_88 : Covered 88 (rowMask 88) :=
  certifyPieces 88 [
    ⟨⟨3,10,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x6c30024600098104000000⟩,
    ⟨⟨4,13,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x40008100000000000000⟩,
    ⟨⟨6,11,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_89 : Covered 89 (rowMask 89) :=
  certifyPieces 89 [
    ⟨⟨4,17,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, 0x4850008400000004000000⟩,
    ⟨⟨6,12,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x100080000000000⟩,
    ⟨⟨2,11,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x10000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_91 : Covered 91 (rowMask 91) :=
  certifyPieces 91 [
    ⟨⟨1,12,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x2420024200008100000000⟩,
    ⟨⟨9,9,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_92 : Covered 92 (rowMask 92) :=
  certifyPieces 92 [
    ⟨⟨0,13,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x4850008400090004000000⟩,
    ⟨⟨5,9,0,⟨1,0,2,2,0,0,2,0,0⟩⟩, 0x100000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_93 : Covered 93 (rowMask 93) :=
  certifyPieces 93 [
    ⟨⟨0,14,0,⟨0,0,2,1,0,0,0,0,0⟩⟩, 0x2420024000008100008000⟩,
    ⟨⟨5,9,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x200000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_94 : Covered 94 (rowMask 94) :=
  certifyPieces 94 [
    ⟨⟨1,13,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x206c7002c100090104008000⟩,
    ⟨⟨7,8,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x200008000000000⟩,
    ⟨⟨5,12,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_95 : Covered 95 (rowMask 95) :=
  certifyPieces 95 [
    ⟨⟨1,14,0,⟨0,1,2,1,0,0,1,0,0⟩⟩, 0x4850008500080004000000⟩,
    ⟨⟨7,8,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x10000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_96 : Covered 96 (rowMask 96) :=
  certifyPieces 96 [
    ⟨⟨4,10,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x202020024000008100000000⟩,
    ⟨⟨5,9,1,⟨1,2,2,1,0,1,2,2,1⟩⟩, 0x400000200000000008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_97 : Covered 97 (rowMask 97) :=
  certifyPieces 97 [
    ⟨⟨2,14,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x4850008500080004000000⟩,
    ⟨⟨4,10,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x800000000000010000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_99 : Covered 99 (rowMask 99) :=
  certifyPieces 99 [
    ⟨⟨3,13,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x202420024200000100000000⟩,
    ⟨⟨4,14,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x8000008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_100 : Covered 100 (rowMask 100) :=
  certifyPieces 100 [
    ⟨⟨3,14,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x4850008500080004000000⟩,
    ⟨⟨8,10,0,⟨0,2,1,2,0,0,2,0,0⟩⟩, 0x800000000000010000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_101 : Covered 101 (rowMask 101) :=
  certifyPieces 101 [
    ⟨⟨7,10,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x8202420024200000100000000⟩,
    ⟨⟨3,11,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8000008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_102 : Covered 102 (rowMask 102) :=
  certifyPieces 102 [
    ⟨⟨4,11,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x10804810000500090004000000⟩,
    ⟨⟨9,10,0,⟨0,0,1,2,0,0,2,0,0⟩⟩, 0x40008000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_104 : Covered 104 (rowMask 104) :=
  certifyPieces 104 [
    ⟨⟨2,12,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x28202400004200008100008000⟩,
    ⟨⟨7,10,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, 0x20020000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_105 : Covered 105 (rowMask 105) :=
  certifyPieces 105 [
    ⟨⟨3,12,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x50804810008500090004000000⟩,
    ⟨⟨5,14,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x4 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_108 : Covered 108 (rowMask 108) :=
  certifyPieces 108 [
    ⟨⟨1,14,0,⟨0,1,2,2,0,0,1,0,0⟩⟩, 0x128202420024200000100008000⟩,
    ⟨⟨5,10,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x8000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_109 : Covered 109 (rowMask 109) :=
  certifyPieces 109 [
    ⟨⟨1,15,0,⟨0,1,2,1,0,0,1,0,0⟩⟩, 0x250004850008500080004000000⟩,
    ⟨⟨6,10,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x800000000000010000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_111 : Covered 111 (rowMask 111) :=
  certifyPieces 111 [
    ⟨⟨7,9,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1128002420024200008100000000⟩,
    ⟨⟨4,11,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x2 <<< 92)⟩,
    ⟨⟨2,15,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_112 : Covered 112 (rowMask 112) :=
  certifyPieces 112 [
    ⟨⟨4,11,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x2250804050008000090004000000⟩,
    ⟨⟨3,15,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x800000500000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_114 : Covered 114 (rowMask 114) :=
  certifyPieces 114 [
    ⟨⟨10,11,0,⟨1,0,1,1,0,0,2,0,0⟩⟩, 0x1028200420024200000000008000⟩,
    ⟨⟨3,15,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x100002000000000008000000000⟩,
    ⟨⟨5,11,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x100000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_115 : Covered 115 (rowMask 115) :=
  certifyPieces 115 [
    ⟨⟨7,12,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x2250804810000100010000000000⟩,
    ⟨⟨10,11,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x40008400080000000000⟩,
    ⟨⟨6,14,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_116 : Covered 116 (rowMask 116) :=
  certifyPieces 116 [
    ⟨⟨6,10,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x1128200000024000008100000000⟩,
    ⟨⟨3,12,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x2400000200000000008000⟩,
    ⟨⟨6,14,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_117 : Covered 117 (rowMask 117) :=
  certifyPieces 117 [
    ⟨⟨3,12,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x103138e06c30024600098104000000⟩,
    ⟨⟨6,10,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x240000000008000000000000000⟩,
    ⟨⟨8,13,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x40000100000000000000⟩,
    ⟨⟨7,8,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_118 : Covered 118 (rowMask 118) :=
  certifyPieces 118 [
    ⟨⟨7,10,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x2210804810000500010004000000⟩,
    ⟨⟨4,15,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x40000040008000080000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_119 : Covered 119 (rowMask 119) :=
  certifyPieces 119 [
    ⟨⟨2,13,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x101028202400004200008100008000⟩,
    ⟨⟨7,10,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x100000020020000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_120 : Covered 120 (rowMask 120) :=
  certifyPieces 120 [
    ⟨⟨1,14,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0xf03178e06c3002c600098104000000⟩,
    ⟨⟨7,13,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x200000040000000000000008000⟩,
    ⟨⟨3,13,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x100000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_121 : Covered 121 (rowMask 121) :=
  certifyPieces 121 [
    ⟨⟨0,15,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x402250804850008400090004000000⟩,
    ⟨⟨7,14,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x100000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_122 : Covered 122 (rowMask 122) :=
  certifyPieces 122 [
    ⟨⟨0,16,0,⟨0,0,2,1,0,0,0,0,0⟩⟩, 0x901128002420024000008100008000⟩,
    ⟨⟨8,13,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x200000000200000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_123 : Covered 123 (rowMask 123) :=
  certifyPieces 123 [
    ⟨⟨1,15,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x2402250804850008100090004000000⟩,
    ⟨⟨8,14,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_124 : Covered 124 (rowMask 124) :=
  certifyPieces 124 [
    ⟨⟨5,11,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x4900128002420024200008100000000⟩,
    ⟨⟨1,16,0,⟨0,1,2,1,0,0,1,0,0⟩⟩, 0x1000000000000000000000008000⟩,
    ⟨⟨2,15,0,⟨0,2,2,2,0,0,1,0,0⟩⟩, (0x2 <<< 92)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_125 : Covered 125 (rowMask 125) :=
  certifyPieces 125 [
    ⟨⟨10,10,1,⟨1,0,1,1,0,1,2,2,2⟩⟩, 0xa402250804840008100080004000000⟩,
    ⟨⟨2,15,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x10000000010000000000⟩,
    ⟨⟨2,16,0,⟨0,2,2,1,0,0,1,0,0⟩⟩, 0x400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_127 : Covered 127 (rowMask 127) :=
  certifyPieces 127 [
    ⟨⟨4,12,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x4901128202020024000008100000000⟩,
    ⟨⟨7,10,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x400000200000000000000⟩,
    ⟨⟨3,15,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_128 : Covered 128 (rowMask 128) :=
  certifyPieces 128 [
    ⟨⟨4,12,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0xa402250804050008000090004000000⟩,
    ⟨⟨8,10,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x800000500000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_132 : Covered 132 (rowMask 132) :=
  certifyPieces 132 [
    ⟨⟨4,15,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x84900120202420024000000100000000⟩,
    ⟨⟨3,13,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x1008000000000200008000008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_133 : Covered 133 (rowMask 133) :=
  certifyPieces 133 [
    ⟨⟨3,13,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x118ed03138e06c30024600098104000000⟩,
    ⟨⟨4,16,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x1200240000040008100000000000000⟩,
    ⟨⟨11,11,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_134 : Covered 134 (rowMask 134) :=
  certifyPieces 134 [
    ⟨⟨10,11,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x102402210800050008000090000000000⟩,
    ⟨⟨5,16,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x8000040004000000500000000000000⟩,
    ⟨⟨9,13,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, 0x800000000000004000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_136 : Covered 136 (rowMask 136) :=
  certifyPieces 136 [
    ⟨⟨1,15,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x1084901128202420024200008100000000⟩,
    ⟨⟨5,15,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_137 : Covered 137 (rowMask 137) :=
  certifyPieces 137 [
    ⟨⟨0,16,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x4108402250804850008400090004000000⟩,
    ⟨⟨9,10,0,⟨2,2,1,0,0,0,2,0,0⟩⟩, 0x2000000000000000100000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_139 : Covered 139 (rowMask 139) :=
  certifyPieces 139 [
    ⟨⟨1,16,0,⟨0,1,2,2,0,0,1,0,0⟩⟩, 0x1084900128202420024200000100008000⟩,
    ⟨⟨5,12,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x1000000000000000008000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_140 : Covered 140 (rowMask 140) :=
  certifyPieces 140 [
    ⟨⟨1,17,0,⟨0,1,2,1,0,0,1,0,0⟩⟩, 0x410a400250004850008500080004000000⟩,
    ⟨⟨5,12,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x2000800000000000010000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_141 : Covered 141 (rowMask 141) :=
  certifyPieces 141 [
    ⟨⟨5,12,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1084900128002420024200008100000000⟩,
    ⟨⟨5,12,1,⟨1,2,2,1,0,1,2,2,1⟩⟩, 0x200000000000000000008000⟩,
    ⟨⟨2,17,0,⟨0,2,2,1,0,0,1,0,0⟩⟩, (0x1 <<< 108)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_142 : Covered 142 (rowMask 142) :=
  certifyPieces 142 [
    ⟨⟨2,17,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x410a400250004850008500080004000000⟩,
    ⟨⟨3,16,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x2000800000000000010000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_144 : Covered 144 (rowMask 144) :=
  certifyPieces 144 [
    ⟨⟨4,13,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x201004901128202020024000008100000000⟩,
    ⟨⟨3,16,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x80000000000400000200000000000000⟩,
    ⟨⟨4,17,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_145 : Covered 145 (rowMask 145) :=
  certifyPieces 145 [
    ⟨⟨4,13,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x40400a402250804050008000090004000000⟩,
    ⟨⟨3,17,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x100000000000800000500000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_147 : Covered 147 (rowMask 147) :=
  certifyPieces 147 [
    ⟨⟨5,13,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x1201084900120200420024000000100000000⟩,
    ⟨⟨9,10,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x1008002000000000008000000000⟩,
    ⟨⟨7,10,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x200000000000000⟩,
    ⟨⟨4,16,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_148 : Covered 148 (rowMask 148) :=
  certifyPieces 148 [
    ⟨⟨9,11,0,⟨2,0,1,2,0,0,2,0,0⟩⟩, 0x240400a002210004810000100010004000000⟩,
    ⟨⟨3,14,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x100000040800000008400000000000000⟩,
    ⟨⟨4,16,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x400000000000000000080000000000⟩,
    ⟨⟨8,13,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x4 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_149 : Covered 149 (rowMask 149) :=
  certifyPieces 149 [
    ⟨⟨10,10,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x9201084101020200420024200000100000000⟩,
    ⟨⟨3,14,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8002000000000008000008000⟩,
    ⟨⟨7,15,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x8001 <<< 104)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_150 : Covered 150 (rowMask 150) :=
  certifyPieces 150 [
    ⟨⟨3,14,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x3b60518cd03138e06c30024600098104000000⟩,
    ⟨⟨5,17,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x2003200040000040008100000000000000⟩,
    ⟨⟨7,15,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 104)⟩,
    ⟨⟨8,9,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_151 : Covered 151 (rowMask 151) :=
  certifyPieces 151 [
    ⟨⟨3,14,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x1240010a002050804800008400010000000000⟩,
    ⟨⟨7,16,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x4000000200000040000100080004000000⟩,
    ⟨⟨8,14,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x40000000001 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_152 : Covered 152 (rowMask 152) :=
  certifyPieces 152 [
    ⟨⟨2,15,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x29201084101028202400004200008100008000⟩,
    ⟨⟨5,16,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x800100000000020000000000000000⟩,
    ⟨⟨7,16,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_153 : Covered 153 (rowMask 153) :=
  certifyPieces 153 [
    ⟨⟨3,15,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x9240410a402050804810008500090004000000⟩,
    ⟨⟨5,16,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x2 <<< 104)⟩,
    ⟨⟨9,15,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x4 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_157 : Covered 157 (rowMask 157) :=
  certifyPieces 157 [
    ⟨⟨8,11,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x129201084900128002420024200008100000000⟩,
    ⟨⟨5,13,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x10002 <<< 92)⟩,
    ⟨⟨2,16,0,⟨1,2,2,1,0,0,2,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_158 : Covered 158 (rowMask 158) :=
  certifyPieces 158 [
    ⟨⟨2,18,0,⟨0,2,2,1,0,0,1,0,0⟩⟩, 0x29240410a400250004050008500080000000000⟩,
    ⟨⟨5,13,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x2000800000000000010004000000⟩,
    ⟨⟨9,11,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x8 <<< 80)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_159 : Covered 159 (rowMask 159) :=
  certifyPieces 159 [
    ⟨⟨2,18,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x129201080901128002020024000008000008000⟩,
    ⟨⟨3,17,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x4000000200400000200000100000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_160 : Covered 160 (rowMask 160) :=
  certifyPieces 160 [
    ⟨⟨4,17,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x292004100402250804050008000010000000000⟩,
    ⟨⟨3,17,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x400008000000000800000400000004000000⟩,
    ⟨⟨6,17,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x2000000000000000100080000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_162 : Covered 162 (rowMask 162) :=
  certifyPieces 162 [
    ⟨⟨4,14,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x8128201004901128202020024000008100000000⟩,
    ⟨⟨4,17,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x1000080000000000000000200000000000000⟩,
    ⟨⟨6,17,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, (0x4 <<< 80)⟩,
    ⟨⟨4,14,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_163 : Covered 163 (rowMask 163) :=
  certifyPieces 163 [
    ⟨⟨4,14,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x10290404008402250804050008000090004000000⟩,
    ⟨⟨4,18,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x2000102000000000000000500000000000000⟩,
    ⟨⟨7,12,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x8 <<< 80)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_165 : Covered 165 (rowMask 165) :=
  certifyPieces 165 [
    ⟨⟨7,12,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x48129001084900128002420024200008100000000⟩,
    ⟨⟨7,11,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, (0x2000000010002 <<< 92)⟩,
    ⟨⟨7,16,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_166 : Covered 166 (rowMask 166) :=
  certifyPieces 166 [
    ⟨⟨8,12,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x9029200410a000250804840008000010000000000⟩,
    ⟨⟨3,14,1,⟨1,1,2,2,0,1,2,1,2⟩⟩, 0x400000402000000010000400080004000000⟩,
    ⟨⟨4,18,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x100000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_168 : Covered 168 (rowMask 168) :=
  certifyPieces 168 [
    ⟨⟨3,15,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x48129201084901128202420024200008100000000⟩,
    ⟨⟨8,10,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part00

section SourcePalette432Part01

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_169 : Covered 169 (rowMask 169) :=
  certifyPieces 169 [
    ⟨⟨12,12,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x90292404108402240804810000400080000000000⟩,
    ⟨⟨10,16,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x2000010000040008100000000000000⟩,
    ⟨⟨2,16,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x10000000000⟩,
    ⟨⟨7,11,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_170 : Covered 170 (rowMask 170) :=
  certifyPieces 170 [
    ⟨⟨2,16,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x1048029201084101028202400004200008100008000⟩,
    ⟨⟨5,17,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x100000000800100000020020000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_171 : Covered 171 (rowMask 171) :=
  certifyPieces 171 [
    ⟨⟨1,17,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x70d81fb60718cf03178e06c3002c600098104000000⟩,
    ⟨⟨5,18,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x200000003000200000040000100000000000000⟩,
    ⟨⟨5,13,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_172 : Covered 172 (rowMask 172) :=
  certifyPieces 172 [
    ⟨⟨0,18,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x2090292404108402250804850008400090004000000⟩,
    ⟨⟨7,13,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x2000000000000000100000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_173 : Covered 173 (rowMask 173) :=
  certifyPieces 173 [
    ⟨⟨0,19,0,⟨0,0,2,1,0,0,0,0,0⟩⟩, 0x5048129201080901128002420024000008100008000⟩,
    ⟨⟨12,13,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, 0x4000000200000000200000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_174 : Covered 174 (rowMask 174) :=
  certifyPieces 174 [
    ⟨⟨1,18,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x12090292404102402250804850008100090004000000⟩,
    ⟨⟨13,13,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x8000000000000000400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_178 : Covered 178 (rowMask 178) :=
  certifyPieces 178 [
    ⟨⟨5,14,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x25040129001084900128002420024200008100000000⟩,
    ⟨⟨3,18,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000200000001000000000000000000000008000⟩,
    ⟨⟨9,12,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x2 <<< 92)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_179 : Covered 179 (rowMask 179) :=
  certifyPieces 179 [
    ⟨⟨3,19,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x12090292404002402250800050000100090000000000⟩,
    ⟨⟨6,14,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x40000000000100000000004800008000000000000000⟩,
    ⟨⟨4,19,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x8000000000000000400000004000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_181 : Covered 181 (rowMask 181) :=
  certifyPieces 181 [
    ⟨⟨4,15,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x25008128201004901128202020024000008100000000⟩,
    ⟨⟨11,16,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x4000100008 <<< 124)⟩,
    ⟨⟨7,18,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x400000200000000000000⟩,
    ⟨⟨5,14,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_182 : Covered 182 (rowMask 182) :=
  certifyPieces 182 [
    ⟨⟨4,15,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x52010290404008402250804050008000090004000000⟩,
    ⟨⟨4,18,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x80002000100000000000800000400000000000000⟩,
    ⟨⟨9,10,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, (0x2 <<< 120)⟩,
    ⟨⟨3,44,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, 0x100000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_184 : Covered 184 (rowMask 184) :=
  certifyPieces 184 [
    ⟨⟨5,15,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x2025048121201084900120000420024000000100000000⟩,
    ⟨⟨7,13,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8000000001008202000000200008000000000⟩,
    ⟨⟨12,14,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_185 : Covered 185 (rowMask 185) :=
  certifyPieces 185 [
    ⟨⟨12,14,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, 0x4042090292404102402210804050000100010004000000⟩,
    ⟨⟨3,16,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x10000000000008000040000800008400000000000000⟩,
    ⟨⟨12,14,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x80000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_186 : Covered 186 (rowMask 186) :=
  certifyPieces 186 [
    ⟨⟨8,13,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x12005048121201084100120200420024000000100000000⟩,
    ⟨⟨3,16,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x20000008000000001008002000000200008000008000⟩,
    ⟨⟨9,14,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x8 <<< 116)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_187 : Covered 187 (rowMask 187) :=
  certifyPieces 187 [
    ⟨⟨4,16,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x2405209009240410a402010804810000500090004000000⟩,
    ⟨⟨9,12,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x200000000000240000000008000000000000000⟩,
    ⟨⟨5,18,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x4 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_190 : Covered 190 (rowMask 190) :=
  certifyPieces 190 [
    ⟨⟨1,18,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x52025048129201084901128202420024200008100000000⟩,
    ⟨⟨8,17,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_191 : Covered 191 (rowMask 191) :=
  certifyPieces 191 [
    ⟨⟨0,19,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0xa4042090292404108402250804850008400090004000000⟩,
    ⟨⟨8,19,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x10000000000002000000000000000100000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_193 : Covered 193 (rowMask 193) :=
  certifyPieces 193 [
    ⟨⟨1,19,0,⟨0,1,2,2,0,0,1,0,0⟩⟩, 0x452025048129201084900128202420024200000100008000⟩,
    ⟨⟨11,15,0,⟨0,2,1,2,0,0,2,0,0⟩⟩, 0x1000000000000000008000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_194 : Covered 194 (rowMask 194) :=
  certifyPieces 194 [
    ⟨⟨1,20,0,⟨0,1,2,1,0,0,1,0,0⟩⟩, 0x8a405209029240410a400250004850008500080004000000⟩,
    ⟨⟨11,15,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x2000800000000000010000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_198 : Covered 198 (rowMask 198) :=
  certifyPieces 198 [
    ⟨⟨8,13,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x452025040129001084900128002420024200008100000000⟩,
    ⟨⟨4,20,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x200000001000000000000000000000008000⟩,
    ⟨⟨3,19,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x80000000000000002 <<< 92)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_199 : Covered 199 (rowMask 199) :=
  certifyPieces 199 [
    ⟨⟨3,20,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x8a405209029000410a400240004850008500080004000000⟩,
    ⟨⟨13,14,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, 0x2400000002010800000000000010000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_201 : Covered 201 (rowMask 201) :=
  certifyPieces 201 [
    ⟨⟨4,16,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x40450025008128201004901128202020024000008100000000⟩,
    ⟨⟨10,12,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x2000040001000080000000000400000200000000000000⟩,
    ⟨⟨4,19,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_202 : Covered 202 (rowMask 202) :=
  certifyPieces 202 [
    ⟨⟨4,16,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x808a0052010290404008402250804050008000090004000000⟩,
    ⟨⟨8,19,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x4000080000000102000000000800000100000000000000⟩,
    ⟨⟨4,19,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x2 <<< 144)⟩,
    ⟨⟨8,20,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_204 : Covered 204 (rowMask 204) :=
  certifyPieces 204 [
    ⟨⟨5,16,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x240442025048121201080900120000420024000000100000000⟩,
    ⟨⟨7,25,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, 0x10000000008000004000000202000000200000000000000⟩,
    ⟨⟨5,20,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x1008000000000000008000000000⟩,
    ⟨⟨9,11,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_205 : Covered 205 (rowMask 205) :=
  certifyPieces 205 [
    ⟨⟨8,25,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x4808a405209029040410a400040004050008400000000000000⟩,
    ⟨⟨7,14,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x2210800000000000080000000000⟩,
    ⟨⟨12,17,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x800000100000004000000⟩,
    ⟨⟨6,28,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x2000000000000000000000000010000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_206 : Covered 206 (rowMask 206) :=
  certifyPieces 206 [
    ⟨⟨7,14,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1240452025040129001084900128002420024200008100000000⟩,
    ⟨⟨3,17,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8000200000001000200000000000000000008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_207 : Covered 207 (rowMask 207) :=
  certifyPieces 207 [
    ⟨⟨3,17,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x36c08760660d81bb60518cd03138e06c30024600098104000000⟩,
    ⟨⟨8,14,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x480019000240002001200240000040008000000000000000⟩,
    ⟨⟨4,17,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x2000000000000000100000000000000⟩,
    ⟨⟨8,12,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_208 : Covered 208 (rowMask 208) :=
  certifyPieces 208 [
    ⟨⟨5,20,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x24008a4052090290004102000240004850000100080004000000⟩,
    ⟨⟨2,18,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x80000000000002400008002010800000008400010000000000⟩,
    ⟨⟨8,18,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x4 <<< 116)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_209 : Covered 209 (rowMask 209) :=
  certifyPieces 209 [
    ⟨⟨2,18,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x1240452021048029201084101028202400004200008100008000⟩,
    ⟨⟨9,13,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x100000000800100000000020000000000000000⟩,
    ⟨⟨6,20,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x400000000000000000000002 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_210 : Covered 210 (rowMask 210) :=
  certifyPieces 210 [
    ⟨⟨3,18,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x124808a405209009240410a402050804810008500090004000000⟩,
    ⟨⟨9,13,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x2000000000002 <<< 104)⟩,
    ⟨⟨8,19,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x4 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_214 : Covered 214 (rowMask 214) :=
  certifyPieces 214 [
    ⟨⟨2,20,0,⟨0,2,2,2,0,0,1,0,0⟩⟩, 0x21240452025048129201084900128202020024200000000008000⟩,
    ⟨⟨1,21,0,⟨0,1,2,1,0,0,1,0,0⟩⟩, 0x1000000000000000008000000000⟩,
    ⟨⟨7,15,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x400000000000100000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_215 : Covered 215 (rowMask 215) :=
  certifyPieces 215 [
    ⟨⟨2,21,0,⟨0,2,2,1,0,0,1,0,0⟩⟩, 0x524808a405209029240410a400250004050008500080000000000⟩,
    ⟨⟨2,20,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x2000800000000000010000000000⟩,
    ⟨⟨12,16,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x8 <<< 80)⟩,
    ⟨⟨5,13,3,⟨1,1,2,2,1,1,2,2,2⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_219 : Covered 219 (rowMask 219) :=
  certifyPieces 219 [
    ⟨⟨5,16,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x421200452024040129001084900128002420024200008100000000⟩,
    ⟨⟨8,14,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x400000010080002000000010002 <<< 92)⟩,
    ⟨⟨7,19,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_220 : Covered 220 (rowMask 220) :=
  certifyPieces 220 [
    ⟨⟨4,21,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x524808a405200029240410a400250004040008500000000000000⟩,
    ⟨⟨8,14,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x800000000000090000000000002000000810000000010004000000⟩,
    ⟨⟨6,16,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x8 <<< 92)⟩,
    ⟨⟨7,19,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x80000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_222 : Covered 222 (rowMask 222) :=
  certifyPieces 222 [
    ⟨⟨4,17,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x8421040450025008128201004901128202020024000008100000000⟩,
    ⟨⟨4,20,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x2000020000400000000800000000004 <<< 80)⟩,
    ⟨⟨3,55,0,⟨0,1,0,2,0,0,2,0,0⟩⟩, 0x1000000000000000000000200000000000000⟩,
    ⟨⟨7,14,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_223 : Covered 223 (rowMask 223) :=
  certifyPieces 223 [
    ⟨⟨4,21,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x108524008a405209029000410a000240004850008100080004000000⟩,
    ⟨⟨4,17,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x80000000000000400000402010800000000000010000000000⟩,
    ⟨⟨11,14,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x2 <<< 144)⟩,
    ⟨⟨12,18,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_225 : Covered 225 (rowMask 225) :=
  certifyPieces 225 [
    ⟨⟨5,17,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x48420240442025048121201080900120000420024000000100000000⟩,
    ⟨⟨13,15,0,⟨0,2,1,2,0,0,2,0,0⟩⟩, 0x1000010000000008000000001000200000000000008000000000⟩,
    ⟨⟨12,12,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, (0x4000008002 <<< 84)⟩,
    ⟨⟨7,14,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x200000000000000⟩,
    ⟨⟨10,11,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_226 : Covered 226 (rowMask 226) :=
  certifyPieces 226 [
    ⟨⟨13,17,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x9085248080401209028040410a400050000050008400080000000000⟩,
    ⟨⟨13,15,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0xa0040000010000000002200800000000000010000000000⟩,
    ⟨⟨4,17,1,⟨0,1,2,1,0,1,2,1,2⟩⟩, 0x2000000000000000800000100000004000000⟩,
    ⟨⟨5,20,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x4 <<< 84)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_228 : Covered 228 (rowMask 228) :=
  certifyPieces 228 [
    ⟨⟨3,18,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x248421240052024048129201084901128202420024200008100000000⟩,
    ⟨⟨13,16,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x400001000000000000000000000000000000000000008000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part01

section SourcePalette432Part02

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_229 : Covered 229 (rowMask 229) :=
  certifyPieces 229 [
    ⟨⟨3,18,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x4908424808a4040090012400108002050804800008400010000000000⟩,
    ⟨⟨8,20,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x12000200004002000000000040000100080004000000⟩,
    ⟨⟨13,16,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x1000000000000008000000040020000001 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_231 : Covered 231 (rowMask 231) :=
  certifyPieces 231 [
    ⟨⟨1,20,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x1248421240052025048129201084901128202420024200008100000000⟩,
    ⟨⟨8,24,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x4 <<< 188)⟩,
    ⟨⟨5,16,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_232 : Covered 232 (rowMask 232) :=
  certifyPieces 232 [
    ⟨⟨0,21,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x24908524800a4042090292404108402250804850008400090004000000⟩,
    ⟨⟨9,14,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x800010000000000002 <<< 120)⟩,
    ⟨⟨6,21,1,⟨2,1,2,1,0,1,1,1,1⟩⟩, 0x100000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_233 : Covered 233 (rowMask 233) :=
  certifyPieces 233 [
    ⟨⟨0,22,0,⟨0,0,2,1,0,0,0,0,0⟩⟩, 0x9248421240452005048129201080901128002420024000008100008000⟩,
    ⟨⟨11,17,1,⟨0,2,0,2,0,0,2,0,2⟩⟩, 0x20000000000004000000200000000200000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_234 : Covered 234 (rowMask 234) :=
  certifyPieces 234 [
    ⟨⟨1,21,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x124908524808a4012090292404102402250804850008100090004000000⟩,
    ⟨⟨12,17,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x40000000000008000000000000000400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_236 : Covered 236 (rowMask 236) :=
  certifyPieces 236 [
    ⟨⟨2,21,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x29248421240452025048129001084900128202420024200000100000000⟩,
    ⟨⟨11,13,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x200000001000000000000000008000000000⟩,
    ⟨⟨9,19,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_237 : Covered 237 (rowMask 237) :=
  certifyPieces 237 [
    ⟨⟨2,22,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x524908524808a405209029200410a400250004850008500080004000000⟩,
    ⟨⟨3,21,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x2000800000000000010000000000⟩,
    ⟨⟨11,13,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, (0x4 <<< 140)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_241 : Covered 241 (rowMask 241) :=
  certifyPieces 241 [
    ⟨⟨5,17,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x129240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨15,15,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000040400001008000200000001000000000000000000000008000⟩,
    ⟨⟨7,21,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, (0x2 <<< 92)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_242 : Covered 242 (rowMask 242) :=
  certifyPieces 242 [
    ⟨⟨4,21,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x2424908524800a0042080292404108400210004850008400000000000000⟩,
    ⟨⟨14,16,0,⟨0,0,1,2,0,0,2,0,0⟩⟩, 0x10000000000800010010000000002002000800000000000090000000000⟩,
    ⟨⟨8,21,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x4000000000000000000040000000000100000000000000⟩,
    ⟨⟨6,16,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_244 : Covered 244 (rowMask 244) :=
  certifyPieces 244 [
    ⟨⟨4,18,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x2129208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨9,15,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x400002004020000400010000800000000004 <<< 80)⟩,
    ⟨⟨5,21,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x200000000000000⟩,
    ⟨⟨8,14,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_245 : Covered 245 (rowMask 245) :=
  certifyPieces 245 [
    ⟨⟨4,18,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x42524108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨5,22,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x80000400804010000002000102000000000000000500000000000000⟩,
    ⟨⟨13,17,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x800000000000000000008 <<< 80)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_247 : Covered 247 (rowMask 247) :=
  certifyPieces 247 [
    ⟨⟨5,18,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x12129048420240442025048121201080900120000420024000000100000000⟩,
    ⟨⟨10,14,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x200001000000000000000000004001008002000000000008000000000⟩,
    ⟨⟨7,15,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x200000000200000000000000⟩,
    ⟨⟨5,21,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x10000000000000000000000000000000000000000008000⟩,
    ⟨⟨11,15,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x8 <<< 144)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_248 : Covered 248 (rowMask 248) :=
  certifyPieces 248 [
    ⟨⟨11,14,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x2421248085248088404209008240400a002010004810000100010000000000⟩,
    ⟨⟨12,13,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x40010000000020010000210000100000040800000008000000000000000⟩,
    ⟨⟨3,18,1,⟨1,1,2,2,0,1,2,1,2⟩⟩, 0x400000000000000400080004000000⟩,
    ⟨⟨5,21,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x2 <<< 104)⟩,
    ⟨⟨10,20,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x4 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_249 : Covered 249 (rowMask 249) :=
  certifyPieces 249 [
    ⟨⟨3,19,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x92129248401240412021048009200084001008202400000200008000008000⟩,
    ⟨⟨7,16,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x20000040000000120001000800120000000024000000100000000⟩,
    ⟨⟨11,14,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x400000000000010000000002 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_250 : Covered 250 (rowMask 250) :=
  certifyPieces 250 [
    ⟨⟨4,19,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x12425249081248082405209009240410a402010804810000500090004000000⟩,
    ⟨⟨7,16,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x40000080000000200000000000240000000008000000000000000⟩,
    ⟨⟨11,16,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x4 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_256 : Covered 256 (rowMask 256) :=
  certifyPieces 256 [
    ⟨⟨1,22,0,⟨0,1,2,2,0,0,1,0,0⟩⟩, 0x292129248421240452025048129201084900128202420024200000100008000⟩,
    ⟨⟨6,17,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x1000000000000000008000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_257 : Covered 257 (rowMask 257) :=
  certifyPieces 257 [
    ⟨⟨1,23,0,⟨0,1,2,1,0,0,1,0,0⟩⟩, 0x5242524908524808a405209029240410a400250004850008500080004000000⟩,
    ⟨⟨6,17,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x2000800000000000010000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_264 : Covered 264 (rowMask 264) :=
  certifyPieces 264 [
    ⟨⟨5,18,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x10290128240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨4,22,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x2001008000040400001008000200000001000000000000000000000008000⟩,
    ⟨⟨12,15,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 92)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_265 : Covered 265 (rowMask 265) :=
  certifyPieces 265 [
    ⟨⟨4,23,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x205242124900520808a4012090282404002402250800010000100080000000000⟩,
    ⟨⟨6,18,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x40000800400000000000010000100000000004840008000010000000000⟩,
    ⟨⟨8,23,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x40000000000008000000000000000400000000000000⟩,
    ⟨⟨13,19,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_267 : Covered 267 (rowMask 267) :=
  certifyPieces 267 [
    ⟨⟨8,16,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1010292128240421200452024040129001084900128002420024200008100000000⟩,
    ⟨⟨4,19,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x10080000400000010080002000000010002 <<< 92)⟩,
    ⟨⟨9,14,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_268 : Covered 268 (rowMask 268) :=
  certifyPieces 268 [
    ⟨⟨4,19,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x20205042524108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨9,16,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x200000800004008040000800020001000000000008 <<< 80)⟩,
    ⟨⟨9,23,0,⟨2,0,1,2,0,0,2,0,0⟩⟩, 0x10000000000002000000000000000100000000000000⟩,
    ⟨⟨7,16,1,⟨1,1,2,2,0,1,2,0,2⟩⟩, 0x400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_270 : Covered 270 (rowMask 270) :=
  certifyPieces 270 [
    ⟨⟨5,19,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x9010212129048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨5,22,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x80000200001000010020000008000000000000202 <<< 84)⟩,
    ⟨⟨7,16,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x4001000000000000200000000000000⟩,
    ⟨⟨8,22,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x8 <<< 96)⟩,
    ⟨⟨9,14,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x8000000000⟩,
    ⟨⟨11,12,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_271 : Covered 271 (rowMask 271) :=
  certifyPieces 271 [
    ⟨⟨5,23,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x120005240524108424008a4052090290004102000240004850000100080004000000⟩,
    ⟨⟨3,19,1,⟨1,1,2,2,0,1,2,1,2⟩⟩, 0x20000200080010080000000000002400008402000800000000400000000000000⟩,
    ⟨⟨9,22,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x10000000008000000000000000⟩,
    ⟨⟨9,14,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x10000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_272 : Covered 272 (rowMask 272) :=
  certifyPieces 272 [
    ⟨⟨3,20,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x49010092129248401240412021048009200084001008202400000200008000008000⟩,
    ⟨⟨6,23,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x20000000000000004000400012000100010010000002 <<< 76)⟩,
    ⟨⟨7,16,1,⟨0,0,2,2,0,0,2,2,2⟩⟩, 0x20000000000000000000000000020000000004000000100000000⟩,
    ⟨⟨4,19,1,⟨1,1,2,1,0,1,2,1,2⟩⟩, 0x800000000000020000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_273 : Covered 273 (rowMask 273) :=
  certifyPieces 273 [
    ⟨⟨2,19,2,⟨0,1,2,2,0,1,2,2,2⟩⟩, 0x1db0303b636a6d8c536c047606a0d82bb60518d503238e06c50004600098104008000⟩,
    ⟨⟨7,17,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x400011000020000880011000140000000a00140000000028000000000000000⟩,
    ⟨⟨4,20,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x4000000000002000000000020000100000000000000⟩,
    ⟨⟨12,16,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x2 <<< 132)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_274 : Covered 274 (rowMask 274) :=
  certifyPieces 274 [
    ⟨⟨3,20,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x920205242504908024800a4040090012400108002050804800008400010000000000⟩,
    ⟨⟨15,17,0,⟨0,1,0,2,0,0,2,0,0⟩⟩, 0x2000010000800002000280000000400200000050000000080000000000⟩,
    ⟨⟨5,23,1,⟨2,2,2,1,0,1,1,1,1⟩⟩, 0x40000000010000000004000000000000000000100000000000000⟩,
    ⟨⟨12,14,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x2 <<< 120)⟩,
    ⟨⟨7,16,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_275 : Covered 275 (rowMask 275) :=
  certifyPieces 275 [
    ⟨⟨2,21,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x149010292129248401240452021048029201084101028202400004200008100008000⟩,
    ⟨⟨7,17,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x20000000004000100000000800100000020020000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_276 : Covered 276 (rowMask 276) :=
  certifyPieces 276 [
    ⟨⟨3,21,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x4920205242524908124808a405209009240410a402050804810008500090004000000⟩,
    ⟨⟨8,17,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x4000000000000020000000000020000004 <<< 76)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part02

section SourcePalette432Part03

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_278 : Covered 278 (rowMask 278) :=
  certifyPieces 278 [
    ⟨⟨0,24,0,⟨0,0,2,1,0,0,0,0,0⟩⟩, 0x949010292109248421240452005048129201080901128002420024000008100008000⟩,
    ⟨⟨7,21,1,⟨2,1,2,2,0,1,1,1,2⟩⟩, 0x20000000000000020000000000004000000200000000200000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_279 : Covered 279 (rowMask 279) :=
  certifyPieces 279 [
    ⟨⟨1,23,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x14920205242124908524808a4012090292404102402250804850008100090004000000⟩,
    ⟨⟨6,17,1,⟨0,2,2,2,0,0,2,0,2⟩⟩, 0x40000000000000040000000000008000000000000000400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_280 : Covered 280 (rowMask 280) :=
  certifyPieces 280 [
    ⟨⟨2,23,0,⟨0,2,2,2,0,0,1,0,0⟩⟩, 0x4949000292129248021240452025048129201084900128202020024200000000008000⟩,
    ⟨⟨6,18,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x400000000000000000000000001000000000000000008100000000⟩,
    ⟨⟨13,19,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x100000000000000000000000000000000000000000004 <<< 80)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_281 : Covered 281 (rowMask 281) :=
  certifyPieces 281 [
    ⟨⟨2,24,0,⟨0,2,2,1,0,0,1,0,0⟩⟩, 0x94920005242524900524808a405209029240410a400250004050008500080000000000⟩,
    ⟨⟨8,15,2,⟨0,2,2,1,0,0,2,2,2⟩⟩, 0x800000000000000000000000002000800000000000010004000000⟩,
    ⟨⟨9,16,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x200000000000000000000000000000000000000000008 <<< 80)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_288 : Covered 288 (rowMask 288) :=
  certifyPieces 288 [
    ⟨⟨4,23,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x14949000292029208421200452025048128000084900120202420024000000100000000⟩,
    ⟨⟨5,19,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x10000100040000000000000000001001000000008000000000200008000000000⟩,
    ⟨⟨12,16,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x40000000000000200000001 <<< 108)⟩,
    ⟨⟨7,17,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_289 : Covered 289 (rowMask 289) :=
  certifyPieces 289 [
    ⟨⟨4,24,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x294920005240524108524008a405209029000410a000240004850008100080004000000⟩,
    ⟨⟨16,16,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x20000200080000080000000000002400000402000800000000400000000000000⟩,
    ⟨⟨6,19,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x10000000000000010000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_291 : Covered 291 (rowMask 291) :=
  certifyPieces 291 [
    ⟨⟨4,20,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x1014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨8,17,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x80000100080400002004020000400010000000000000004 <<< 80)⟩,
    ⟨⟨13,15,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x8 <<< 124)⟩,
    ⟨⟨7,40,0,⟨1,2,1,1,0,0,2,0,0⟩⟩, 0x200000000000000⟩,
    ⟨⟨10,14,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_292 : Covered 292 (rowMask 292) :=
  certifyPieces 292 [
    ⟨⟨9,17,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x202949202052425248085248080404209009240400a002010004810000100010004000000⟩,
    ⟨⟨4,20,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x100000000a0000000200000000400240800040008000080000000000⟩,
    ⟨⟨5,23,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x100000000000000000400000000000000⟩,
    ⟨⟨9,15,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, (0x1 <<< 172)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_297 : Covered 297 (rowMask 297) :=
  certifyPieces 297 [
    ⟨⟨3,21,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x9014949010292120248421240052024048129201084901128202420024200008100000000⟩,
    ⟨⟨10,16,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x9000000000000001 <<< 168)⟩,
    ⟨⟨14,19,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x4 <<< 188)⟩,
    ⟨⟨8,16,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_298 : Covered 298 (rowMask 298) :=
  certifyPieces 298 [
    ⟨⟨3,21,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x120290920205242404908024800a4040090012400108002050804800008400010000000000⟩,
    ⟨⟨10,16,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x400000000012000010000000012000280000000000200000010000000080000000000⟩,
    ⟨⟨15,20,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x800000000000004002000000000040000100000004000000⟩,
    ⟨⟨6,23,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x400000000000000000000004 <<< 116)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_300 : Covered 300 (rowMask 300) :=
  certifyPieces 300 [
    ⟨⟨1,23,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x209014949010292121248421240052025048129201084901128202420024200008100000000⟩,
    ⟨⟨6,24,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x80000000004 <<< 188)⟩,
    ⟨⟨5,19,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_301 : Covered 301 (rowMask 301) :=
  certifyPieces 301 [
    ⟨⟨0,24,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x4120294920205242424908524800a4042090292404108402250804850008400090004000000⟩,
    ⟨⟨9,23,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x10000000000800010000000000002000000000000000100000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_305 : Covered 305 (rowMask 305) :=
  certifyPieces 305 [
    ⟨⟨2,24,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x1209014949000292029248421240452025048129001084900128202420024200000100000000⟩,
    ⟨⟨7,23,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x10000100000000000000000000000200000001000000000000000000000008000⟩,
    ⟨⟨6,19,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x8000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_306 : Covered 306 (rowMask 306) :=
  certifyPieces 306 [
    ⟨⟨2,25,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x24120294920005240524908524808a405209029200410a400250004850008500080004000000⟩,
    ⟨⟨6,19,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x200000000000000000000000400000002000800000000000010000000000⟩,
    ⟨⟨3,24,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, (0x2 <<< 256)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_313 : Covered 313 (rowMask 313) :=
  certifyPieces 313 [
    ⟨⟨5,20,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x21208014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨11,16,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x1000001000000009008000040000001008000200000001 <<< 108)⟩,
    ⟨⟨5,24,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, (0x20000000000004000000000000000000000002 <<< 92)⟩,
    ⟨⟨8,23,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_314 : Covered 314 (rowMask 314) :=
  certifyPieces 314 [
    ⟨⟨5,25,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x4241200949200050425248005248088405200029240010a400050004040008500000000000000⟩,
    ⟨⟨11,16,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x20000000020000010800000020000010000000000002200800010000000080000000000⟩,
    ⟨⟨6,20,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x20000000000000000000000080000000000000000000800000000010000000000⟩,
    ⟨⟨8,23,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x4 <<< 132)⟩,
    ⟨⟨9,16,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_316 : Covered 316 (rowMask 316) :=
  certifyPieces 316 [
    ⟨⟨4,21,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x2021201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨12,16,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x80000080000000080400002000020000400010000800000000004 <<< 80)⟩,
    ⟨⟨5,24,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x10000000000000400000000000000000000000000000000000000000008000⟩,
    ⟨⟨12,24,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, 0x200000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_317 : Covered 317 (rowMask 317) :=
  certifyPieces 317 [
    ⟨⟨4,21,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x40424020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨5,25,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x10000010000020010080000000804010080002000002000000000000000100000000000000⟩,
    ⟨⟨13,24,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x400000000000000000100000000000000000400000000000000⟩,
    ⟨⟨4,76,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x8 <<< 80)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_319 : Covered 319 (rowMask 319) :=
  certifyPieces 319 [
    ⟨⟨5,21,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x12021209014909000212129048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨6,25,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x40010080000200000000010000000008000000001008000000000000008000000000⟩,
    ⟨⟨7,18,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x20000000000004000000200000000200000000000000⟩,
    ⟨⟨14,15,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x1 <<< 204)⟩,
    ⟨⟨3,79,0,⟨1,0,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 84)⟩,
    ⟨⟨11,14,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_320 : Covered 320 (rowMask 320) :=
  certifyPieces 320 [
    ⟨⟨15,19,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x24042412029492020524212480802480820050080092404008402000004800000400080000000000⟩,
    ⟨⟨4,21,1,⟨0,1,2,2,0,1,2,1,1⟩⟩, 0x10050000080002010200000000000240000050008000000004000000⟩,
    ⟨⟨9,16,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x40000000000004000000000000100000000800000000000010000000000⟩,
    ⟨⟨5,52,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, (0x200001 <<< 100)⟩,
    ⟨⟨4,21,1,⟨0,1,2,1,0,1,2,1,2⟩⟩, 0x100000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_321 : Covered 321 (rowMask 321) :=
  certifyPieces 321 [
    ⟨⟨3,22,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x92021209014049010092129248401240412021048009200084001008202400000200008000008000⟩,
    ⟨⟨15,20,0,⟨0,0,0,2,0,0,2,0,0⟩⟩, 0x900000200000000000000040000000120001000900100000000004000000100000000⟩,
    ⟨⟨5,53,0,⟨1,0,1,2,0,0,2,0,0⟩⟩, 0x20000000004000000000000000020000020020000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_322 : Covered 322 (rowMask 322) :=
  certifyPieces 322 [
    ⟨⟨4,22,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x12404241202849202012425249081248082405209009240410a402010804810000500090004000000⟩,
    ⟨⟨6,24,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x1000000400000000040000000000000200000000000200000040008000000000000000⟩,
    ⟨⟨5,53,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, (0x8000000000000000000004 <<< 100)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part03

section SourcePalette432Part04

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_324 : Covered 324 (rowMask 324) :=
  certifyPieces 324 [
    ⟨⟨2,23,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x292021209014149010292129248401240452021048029201084101028202400004200008100008000⟩,
    ⟨⟨6,25,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x800000000000000020000000004000100000000800000000020020000000000000000⟩,
    ⟨⟨7,19,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x1 <<< 104)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_325 : Covered 325 (rowMask 325) :=
  certifyPieces 325 [
    ⟨⟨3,23,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x5240424120284920205242524908124808a405209009240410a402050804810008500090004000000⟩,
    ⟨⟨7,19,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x10000000000000000400000000000002000000000002 <<< 104)⟩,
    ⟨⟨7,25,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x4 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_331 : Covered 331 (rowMask 331) :=
  certifyPieces 331 [
    ⟨⟨3,25,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x1292001209014949000292029248421240452025040129001084900128202420024200000100000000⟩,
    ⟨⟨2,26,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x20000000000010000100000000000000000000000200000001000000000000000008000008000⟩,
    ⟨⟨6,20,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x8 <<< 156)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_332 : Covered 332 (rowMask 332) :=
  certifyPieces 332 [
    ⟨⟨3,26,0,⟨1,2,2,1,0,0,1,0,0⟩⟩, 0x25240024120294920005240524908524808a405208029200410a400250004850008500000004000000⟩,
    ⟨⟨6,20,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x200000000000000000010000400000002000800000000000090000000000⟩,
    ⟨⟨14,16,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x4000000000002 <<< 256)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_339 : Covered 339 (rowMask 339) :=
  certifyPieces 339 [
    ⟨⟨5,21,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x81290021008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨5,26,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x2000201000001000000009008000040400001008000000000001 <<< 108)⟩,
    ⟨⟨9,24,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, (0x2000000000002 <<< 92)⟩,
    ⟨⟨12,20,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x2 <<< 240)⟩,
    ⟨⟨9,17,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_340 : Covered 340 (rowMask 340) :=
  certifyPieces 340 [
    ⟨⟨16,19,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x102424002410029492020524212480802480820050080092404008402000004800000400080000000000⟩,
    ⟨⟨9,25,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x100040002000000000000040000050000084002000200000102000050000040008100000000000000⟩,
    ⟨⟨12,25,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x10000000000000010000000000000200800010000000010000000000⟩,
    ⟨⟨10,16,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_342 : Covered 342 (rowMask 342) :=
  certifyPieces 342 [
    ⟨⟨4,22,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x8081282021201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨11,17,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x100000000000080000100080400002004020000400010000000000000004 <<< 80)⟩,
    ⟨⟨12,26,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, 0x8000000000000000000000000000000000000000080000000000000000200000000000000⟩,
    ⟨⟨12,14,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_343 : Covered 343 (rowMask 343) :=
  certifyPieces 343 [
    ⟨⟨4,22,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x101025040424020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨5,26,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x20000010000010000020010000000400804010080000000102000000000800000100000000000000⟩,
    ⟨⟨8,19,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x80000000000000000002 <<< 144)⟩,
    ⟨⟨13,26,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_345 : Covered 345 (rowMask 345) :=
  certifyPieces 345 [
    ⟨⟨8,19,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x48081292020208014140010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨5,22,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x10010008090000020090080000404000010080002 <<< 140)⟩,
    ⟨⟨7,19,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, (0x10002 <<< 92)⟩,
    ⟨⟨13,22,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_346 : Covered 346 (rowMask 346) :=
  certifyPieces 346 [
    ⟨⟨3,22,1,⟨1,1,2,2,0,1,2,1,2⟩⟩, 0x90102024040412028412020024242090810480004042090082404108402000800810000400080004000000⟩,
    ⟨⟨9,19,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x5000000000000800005000004000420000a0000000210000000000250004040008000010000000000⟩,
    ⟨⟨4,20,3,⟨1,0,2,1,1,0,2,2,2⟩⟩, 0x2000000000000000010000000000800010000000000002000000000000000100000000000000⟩,
    ⟨⟨6,20,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, (0x1 <<< 276)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_348 : Covered 348 (rowMask 348) :=
  certifyPieces 348 [
    ⟨⟨3,23,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x248081292020009014949010292120248421240052024048129201084901128202420024200008100000000⟩,
    ⟨⟨6,25,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x1200000000000000009000000000400001 <<< 168)⟩,
    ⟨⟨8,18,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_349 : Covered 349 (rowMask 349) :=
  certifyPieces 349 [
    ⟨⟨3,23,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x4901025240420120280920205242404908024800a4040090012400108002050804800008400010000000000⟩,
    ⟨⟨6,26,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x400001400000000012000040000800012000280004002000200000050000100080004000000⟩,
    ⟨⟨14,17,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x1 <<< 208)⟩,
    ⟨⟨8,43,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x4 <<< 116)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_350 : Covered 350 (rowMask 350) :=
  certifyPieces 350 [
    ⟨⟨2,24,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x1248080292021209014149010292129248401240452021048029201084101028202400004200008100008000⟩,
    ⟨⟨7,26,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x100000000000080000000000000000000000000400010000000000010000002 <<< 76)⟩,
    ⟨⟨4,69,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x200000000000000000000008 <<< 116)⟩,
    ⟨⟨13,16,1,⟨1,1,2,1,0,1,2,1,2⟩⟩, 0x20000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_351 : Covered 351 (rowMask 351) :=
  certifyPieces 351 [
    ⟨⟨3,24,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x24901005240424120284920205242524908124808a405209009240410a402050804810008500090004000000⟩,
    ⟨⟨6,47,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x20000000000010000000000000000400000000000002000000000002 <<< 104)⟩,
    ⟨⟨4,69,0,⟨0,2,1,2,0,0,2,0,0⟩⟩, (0x4 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_353 : Covered 353 (rowMask 353) :=
  certifyPieces 353 [
    ⟨⟨0,27,0,⟨0,0,2,1,0,0,0,0,0⟩⟩, 0x5248081292021209010949010292109248421240452005048129201080901128002420024000008100008000⟩,
    ⟨⟨7,20,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x4000000000020000000000000020000000000004000000000000000200000000000000⟩,
    ⟨⟨15,21,0,⟨0,2,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 92)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_354 : Covered 354 (rowMask 354) :=
  certifyPieces 354 [
    ⟨⟨1,26,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0xa4901025240424120214920205242124908524808a4012090292404102402250804850008100090004000000⟩,
    ⟨⟨6,20,1,⟨1,1,2,2,0,1,2,0,2⟩⟩, 0x8000000000040000000000000040000000000008000000000000000400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_366 : Covered 366 (rowMask 366) :=
  certifyPieces 366 [
    ⟨⟨5,22,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x25240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨13,25,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, (0x8000002001200000001000002009008000000400001008000200000001 <<< 108)⟩,
    ⟨⟨4,71,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x10000000000000000000000400000000000000000000000002 <<< 92)⟩,
    ⟨⟨10,17,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_367 : Covered 367 (rowMask 367) :=
  certifyPieces 367 [
    ⟨⟨5,26,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x4a490002524040402029492000520242090852480020040080292404108400210004850008400000000000000⟩,
    ⟨⟨13,26,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, 0x100000002010000000020004010400000000804002010000000002002000000000000100010000000000⟩,
    ⟨⟨6,22,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x800000000000000000000408 <<< 92)⟩,
    ⟨⟨11,16,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x10000000000000000000000000000000000004000000⟩,
    ⟨⟨12,17,1,⟨0,2,2,0,0,1,2,2,1⟩⟩, 0x80000000000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part04

section SourcePalette432Part05

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_369 : Covered 369 (rowMask 369) :=
  certifyPieces 369 [
    ⟨⟨4,23,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x40025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨6,26,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x40000010001008000008000000008040000200402000000001000080000000000000000200000000000000⟩,
    ⟨⟨12,24,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x100000000000000000000000000000000000000004 <<< 80)⟩,
    ⟨⟨14,26,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x4 <<< 160)⟩,
    ⟨⟨13,14,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_370 : Covered 370 (rowMask 370) :=
  certifyPieces 370 [
    ⟨⟨4,23,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨6,27,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x80000020002010000010000000010080000400804000000002000102000000000000000500000000000000⟩,
    ⟨⟨9,36,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x100800000000000000000008 <<< 80)⟩,
    ⟨⟨11,18,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x2 <<< 244)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_374 : Covered 374 (rowMask 374) :=
  certifyPieces 374 [
    ⟨⟨3,24,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x240021248080092021209014049010092129248401240412021048009200084001008202400000200008000008000⟩,
    ⟨⟨9,20,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x4000001200000000000900000200000000020000000004000120001000100020000020024000000100000000⟩,
    ⟨⟨6,26,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x400000000000000008001 <<< 104)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_375 : Covered 375 (rowMask 375) :=
  certifyPieces 375 [
    ⟨⟨4,24,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x48004249010012404241202849202012425249081248082405209009240410a402010804810000500090004000000⟩,
    ⟨⟨6,27,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x800000240000000000100000040000000004000008000000020000000000020000004 <<< 76)⟩,
    ⟨⟨13,17,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x4 <<< 100)⟩,
    ⟨⟨13,21,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, 0x8000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_378 : Covered 378 (rowMask 378) :=
  certifyPieces 378 [
    ⟨⟨1,26,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x4240025248081292020209014949010292121248421240052025048129201084901128202420024200008100000000⟩,
    ⟨⟨15,16,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x10000000000000000080000000004 <<< 188)⟩,
    ⟨⟨5,22,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_379 : Covered 379 (rowMask 379) :=
  certifyPieces 379 [
    ⟨⟨0,27,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x848004a4901025240404120294920205242424908524800a4042090292404108402250804850008400090004000000⟩,
    ⟨⟨15,17,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, 0x2000000000000000010000000000800000000000000002000000000000000100000000000000⟩,
    ⟨⟨14,19,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x1 <<< 172)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_381 : Covered 381 (rowMask 381) :=
  certifyPieces 381 [
    ⟨⟨1,27,0,⟨0,1,2,2,0,0,1,0,0⟩⟩, 0x44240025248081292021209014949000292129248421240452025048129201084900128202420024200000100008000⟩,
    ⟨⟨7,21,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x10000000000000000000000000000000000000000000000000000008000000000⟩,
    ⟨⟨10,19,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x1 <<< 108)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_382 : Covered 382 (rowMask 382) :=
  certifyPieces 382 [
    ⟨⟨1,28,0,⟨0,1,2,1,0,0,1,0,0⟩⟩, 0x8848004a4901025240424120294920005242524908524808a405209029240410a400250004850008500080004000000⟩,
    ⟨⟨8,21,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x20000000000000000000000000000000000000000800000000000010000000000⟩,
    ⟨⟨10,19,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x2 <<< 108)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_394 : Covered 394 (rowMask 394) :=
  certifyPieces 394 [
    ⟨⟨5,23,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x244200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨5,27,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x40001008000002001201000000000002009008000040400001008000200000001000000000000000000000008000⟩,
    ⟨⟨10,20,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x1 <<< 264)⟩,
    ⟨⟨12,25,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 92)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_395 : Covered 395 (rowMask 395) :=
  certifyPieces 395 [
    ⟨⟨5,28,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x48848000a4901025040424120014900204242124900520808a4012090082404002402250000010000100080000000000⟩,
    ⟨⟨6,23,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x40000000020000000020000000100000000800400000000000210000100000000804840008000010000000000⟩,
    ⟨⟨12,26,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x8002000000040000000000000040000000000000000000000000000400000000000000⟩,
    ⟨⟨12,16,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, (0x8 <<< 120)⟩,
    ⟨⟨12,16,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_397 : Covered 397 (rowMask 397) :=
  certifyPieces 397 [
    ⟨⟨4,24,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x400244040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨9,26,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x200000040000000001008000008000010008040000000002000040001000000000000000000000000000000008000⟩,
    ⟨⟨14,28,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x1000000000000000000000000000000040000000000000008 <<< 124)⟩,
    ⟨⟨6,28,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x2 <<< 200)⟩,
    ⟨⟨11,16,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, 0x200000000000000⟩,
    ⟨⟨13,15,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, (0x4 <<< 80)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_398 : Covered 398 (rowMask 398) :=
  certifyPieces 398 [
    ⟨⟨4,24,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x80048808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨9,27,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x400000080000000002010000010000020010080000000004010080002000000000000000000000100000000000000⟩,
    ⟨⟨4,79,0,⟨1,0,1,2,0,0,2,0,0⟩⟩, (0x20000000000000000000000000000400000000000000000002 <<< 120)⟩,
    ⟨⟨5,76,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x8 <<< 188)⟩,
    ⟨⟨3,98,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x1 <<< 128)⟩,
    ⟨⟨11,17,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x400000000000000⟩,
    ⟨⟨13,15,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, (0x8 <<< 80)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_400 : Covered 400 (rowMask 400) :=
  certifyPieces 400 [
    ⟨⟨5,24,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x2400244240025048081212021209010909000212109048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨7,21,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x4000010000020000000000000020000000000004001000200000000200000000000000⟩,
    ⟨⟨6,27,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x200000080000000000040000000000200001000010000000000000000000008000000000000000000008000⟩,
    ⟨⟨10,27,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x80000000000000000000000008000000000000000000000000008000000000⟩,
    ⟨⟨4,66,1,⟨1,0,1,2,0,0,2,1,2⟩⟩, (0x2 <<< 84)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_401 : Covered 401 (rowMask 401) :=
  certifyPieces 401 [
    ⟨⟨6,28,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x400048848000a4901025040424120004900204242124900520808a4012090082404002402250000010000100080000000000⟩,
    ⟨⟨19,20,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x800000000040000000020000000029002000100040000000400000040000210000008000000004840008000000000000000⟩,
    ⟨⟨3,24,1,⟨1,1,2,2,0,1,2,1,2⟩⟩, 0x800000000000000000000100000000800000000400000004000000⟩,
    ⟨⟨18,20,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x10000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_402 : Covered 402 (rowMask 402) :=
  certifyPieces 402 [
    ⟨⟨3,25,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x12400240240021248080092021209014049010092129248401240412021048009200084001008202400000200008000008000⟩,
    ⟨⟨8,21,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x4000004000001200000000000100000200000000020000040004000120001000900120000020024000000100000000⟩,
    ⟨⟨6,28,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x8 <<< 272)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part05

section SourcePalette432Part06

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_403 : Covered 403 (rowMask 403) :=
  certifyPieces 403 [
    ⟨⟨4,25,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x2480048048004249010012404241202849202012425249081248082405209009240410a402010804810000500090004000000⟩,
    ⟨⟨9,21,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x8000008000002400000000000000000400000000040000080000000200000000000240000040008000000000000000⟩,
    ⟨⟨7,28,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x1 <<< 276)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_405 : Covered 405 (rowMask 405) :=
  certifyPieces 405 [
    ⟨⟨2,26,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x52400244240021248080292021209014149010292129248401240452021048029201084101028202400004200008100008000⟩,
    ⟨⟨18,22,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x4000001000000000000000000000000000020000000004000100000000800000000020020000000000000000⟩,
    ⟨⟨12,27,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x8000000000000000000000000000000000000000001 <<< 104)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_406 : Covered 406 (rowMask 406) :=
  certifyPieces 406 [
    ⟨⟨3,26,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0xa48004884800424901005240424120284920205242524908124808a405209009240410a402050804810008500090004000000⟩,
    ⟨⟨14,24,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x800000200000000000100000000000000004000000000000020000000000020000004 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_423 : Covered 423 (rowMask 423) :=
  certifyPieces 423 [
    ⟨⟨5,24,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x252000244200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨5,28,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x4000000400010080000020012000000010000020090080000004000010080000000000000002 <<< 92)⟩,
    ⟨⟨19,22,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x1000000000000000000000040000000000000000000001 <<< 108)⟩,
    ⟨⟨12,17,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x200000000000000000000000000000008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_424 : Covered 424 (rowMask 424) :=
  certifyPieces 424 [
    ⟨⟨5,29,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x4a480008848004a4101025240024100294120005240524108424008a4052090290004102000240004850000100080004000000⟩,
    ⟨⟨6,24,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x400000000080000000040000000080020000200080000000000000000002000000000010800000008000010000000000⟩,
    ⟨⟨16,25,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x2000000000000000000010080000000000000400000000000000000000400000000000000⟩,
    ⟨⟨9,27,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x84 <<< 116)⟩,
    ⟨⟨7,52,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x2 <<< 108)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_429 : Covered 429 (rowMask 429) :=
  certifyPieces 429 [
    ⟨⟨5,25,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x8000242400244240025048081212021209010909000212109048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨6,28,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x10000000000000200000080000000004000000080000200001000010020000008000000000000202 <<< 84)⟩,
    ⟨⟨7,22,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x10000020000000000000000000000000004001000000000000200000000000000⟩,
    ⟨⟨13,24,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x40000000000000000000000000000000000000000008 <<< 96)⟩,
    ⟨⟨9,20,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x8000000000⟩,
    ⟨⟨11,18,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_430 : Covered 430 (rowMask 430) :=
  certifyPieces 430 [
    ⟨⟨6,29,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x4a48000804800484101025240024100294120005240124108424008a4052080290004102000200004850000100080004000000⟩,
    ⟨⟨14,23,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x1000000000040800000208000000004000000008002000000000000000000000001000240000000201 <<< 100)⟩,
    ⟨⟨17,25,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x2000000000000240080010080000000000000000008400040000000008400000000000000⟩,
    ⟨⟨9,20,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x800000000000010000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_432 : Covered 432 (rowMask 432) :=
  certifyPieces 432 [
    ⟨⟨3,26,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x208000252400204240024248081292020009014949010292120248421240052024048129201084901128202420024200008100000000⟩,
    ⟨⟨11,20,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x40000001000000000001200000000000000009000000000400001 <<< 168)⟩,
    ⟨⟨8,21,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_433 : Covered 433 (rowMask 433) :=
  certifyPieces 433 [
    ⟨⟨12,20,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x4100004a480048848000a41010252404240202949202002401248081248080404209008240400a002010004810000100010000000000⟩,
    ⟨⟨4,26,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x800000000000100000000005002000100400000a0000000210000100000240800040008000000000000000⟩,
    ⟨⟨4,107,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x400000000000000000000000000000400000000000000100000000000004 <<< 116)⟩,
    ⟨⟨14,26,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x80004000000⟩,
    ⟨⟨2,27,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_435 : Covered 435 (rowMask 435) :=
  certifyPieces 435 [
    ⟨⟨1,28,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x1208000252400204240025248081292020209014949010292121248421240052025048129201084901128202420024200008100000000⟩,
    ⟨⟨7,28,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x40000000000000000001000000000000000008000000000400000000000000000000000000000000000000000008000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_436 : Covered 436 (rowMask 436) :=
  certifyPieces 436 [
    ⟨⟨0,29,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x24100004a480040848004a4901025240404120294920205242424908524800a4042090292404108402250804850008400090004000000⟩,
    ⟨⟨7,29,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x80000000000000000002000000000000000010000000000800010000000000000000000000000000100000000000000⟩,
    ⟨⟨10,28,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x2 <<< 120)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_437 : Covered 437 (rowMask 437) :=
  certifyPieces 437 [
    ⟨⟨0,30,0,⟨0,0,2,1,0,0,0,0,0⟩⟩, 0x9208000252400244240005248081292021209010949010292109248421240452005048129201080901128002420024000008100008000⟩,
    ⟨⟨8,28,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x20000000000000000004000000000020000000000000020000000000000000000200000000200000000000000⟩,
    ⟨⟨18,22,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x4 <<< 120)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_438 : Covered 438 (rowMask 438) :=
  certifyPieces 438 [
    ⟨⟨1,29,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x124100004a480048848000a4901025240424120214920205242124908524808a4012090292404102402250804850008100090004000000⟩,
    ⟨⟨7,23,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x40000000000000000008000000000040000000000000040000000000008 <<< 120)⟩,
    ⟨⟨8,29,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_453 : Covered 453 (rowMask 453) :=
  certifyPieces 453 [
    ⟨⟨6,29,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x29208000252400044040025248001290021209004949000082128240021240442025000109201084900028202020024200000000000000⟩,
    ⟨⟨5,25,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x200200000000080000000000010000010210000000400000010000040020000000000100000400000000008100000000⟩,
    ⟨⟨9,22,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x2000000000000000000001000000000000000008000000000001 <<< 108)⟩,
    ⟨⟨9,28,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x8 <<< 216)⟩,
    ⟨⟨13,17,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_454 : Covered 454 (rowMask 454) :=
  certifyPieces 454 [
    ⟨⟨10,22,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x524100004a480048848004a49010212404240202849202012421248081248080404209008240400a002010004810000100010004000000⟩,
    ⟨⟨6,25,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x4000000100010000004000000000400000a0000000210000100000240800040008000000000000000⟩,
    ⟨⟨6,30,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x40000000000000000000000000000400000000000000400000000000000⟩,
    ⟨⟨9,29,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x10000000000010000000000000000000000000000000080000000000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part06

section SourcePalette432Part07

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_456 : Covered 456 (rowMask 456) :=
  certifyPieces 456 [
    ⟨⟨4,26,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x200029208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨11,41,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x200004020000004000001000100000000800001000800000000000000004000100008 <<< 124)⟩,
    ⟨⟨18,23,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x80000000000000000400002000020000000000000000000000004 <<< 80)⟩,
    ⟨⟨17,25,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x4 <<< 188)⟩,
    ⟨⟨11,18,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, 0x200000000000000⟩,
    ⟨⟨14,16,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_457 : Covered 457 (rowMask 457) :=
  certifyPieces 457 [
    ⟨⟨4,26,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x4000524100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨6,29,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x40000004000000800000200000000000100000200000800004000000000800020001000000000008 <<< 80)⟩,
    ⟨⟨18,25,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x80000000000000000000000000000000000010000000000804000000000000002000000000000000500000000000000⟩,
    ⟨⟨13,26,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x1000000000000000000000000000001 <<< 172)⟩,
    ⟨⟨9,21,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, (0x2 <<< 300)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_461 : Covered 461 (rowMask 461) :=
  certifyPieces 461 [
    ⟨⟨3,27,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x1200029208000012400240240021248080092021209014049010092129248401240412021048009200084001008202400000200008000008000⟩,
    ⟨⟨8,23,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x240000004000004000000200000000000900000000000000020000040000000120001000800100000000024000000100000000⟩,
    ⟨⟨19,24,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x10000000000000000002000000000000000000000000000000001 <<< 116)⟩,
    ⟨⟨4,26,1,⟨1,1,2,1,0,1,2,1,2⟩⟩, (0x400000000000000000000002 <<< 76)⟩,
    ⟨⟨14,19,1,⟨1,1,2,1,0,1,2,0,2⟩⟩, (0x2 <<< 100)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_462 : Covered 462 (rowMask 462) :=
  certifyPieces 462 [
    ⟨⟨6,30,1,⟨2,1,2,1,0,1,1,2,1⟩⟩, 0x20000504100004a480008800004a090002520042402009090000104050080052000804000000280400108000040004000000500000000000000⟩,
    ⟨⟨4,27,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x400002000000000000400480000400100004000010020402020020202410800480020012090012004002402010800810000000090004000000⟩,
    ⟨⟨8,23,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x80040000000000000000200000000008000000000000000⟩,
    ⟨⟨10,28,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x40000000000000000000000000000000000000000004 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_468 : Covered 468 (rowMask 468) :=
  certifyPieces 468 [
    ⟨⟨1,30,0,⟨0,1,2,2,0,0,1,0,0⟩⟩, 0x21200029208000252400044240025248081292021209014949000292129248421240452025048129201084900128202420024200000100008000⟩,
    ⟨⟨7,30,1,⟨2,2,2,1,0,1,1,0,1⟩⟩, (0x200000000000000000000000000000010000000000000000000000000000000000001 <<< 108)⟩,
    ⟨⟨11,29,1,⟨2,1,2,1,0,1,1,1,1⟩⟩, 0x8000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_469 : Covered 469 (rowMask 469) :=
  certifyPieces 469 [
    ⟨⟨1,31,0,⟨0,1,2,1,0,0,1,0,0⟩⟩, 0x424000524100004a480008848004a4901025240424120294920005242524908524808a405209029240410a400250004850008500080004000000⟩,
    ⟨⟨6,66,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x400000000000000000000000000000020000000000000000000000000000000000002 <<< 108)⟩,
    ⟨⟨5,23,3,⟨1,2,2,2,0,1,2,1,2⟩⟩, 0x800000000000010000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_484 : Covered 484 (rowMask 484) :=
  certifyPieces 484 [
    ⟨⟨5,26,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1021000028200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨19,24,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, (0x2000010080000004000000400010080000020012010000000000020080080000404000010080002000000000002 <<< 92)⟩,
    ⟨⟨9,23,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x40000000000000000000000000001000000001000000000000000000000000000001 <<< 108)⟩,
    ⟨⟨14,27,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_485 : Covered 485 (rowMask 485) :=
  certifyPieces 485 [
    ⟨⟨20,24,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x204240005241000048480040848004a49010040404241200941000050425009005048080401209028040410a400040000050008400000000000000⟩,
    ⟨⟨6,26,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x200000000000000000021200000000200800200200004008020000a0000000012000000000210804800000000010000000000⟩,
    ⟨⟨9,23,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x80000000000000000000000000002000000002000000000000040000000000000002000000000000000080000000000⟩,
    ⟨⟨15,16,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x4000000⟩,
    ⟨⟨13,26,2,⟨2,1,2,1,0,1,0,2,2⟩⟩, 0x100000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_487 : Covered 487 (rowMask 487) :=
  certifyPieces 487 [
    ⟨⟨4,27,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x10001020200029208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨10,23,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x10000000000000020000402000000400000100010080000080000000080400002000020000400010000800000000004 <<< 80)⟩,
    ⟨⟨6,30,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x10000000000000400000000000000000000000000000000000000000008000⟩,
    ⟨⟨20,23,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, 0x200000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_488 : Covered 488 (rowMask 488) :=
  certifyPieces 488 [
    ⟨⟨4,27,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x200020404000524100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨6,31,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x2000000000000004000080400000080000000002010000010000020010080000000804010080002000002000000000000000100000000000000⟩,
    ⟨⟨13,29,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x20000000000000000000000000000000000000000000000100000000000000000400000000000000⟩,
    ⟨⟨16,26,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x4000000000000000000000000000008 <<< 80)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part07

section SourcePalette432Part08

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_490 : Covered 490 (rowMask 490) :=
  certifyPieces 490 [
    ⟨⟨5,27,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x90001021200029008000242400044240005048081212021209010909000212109048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨7,31,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x200000010000200000000200000000000000000040000080000200000000010000000008000000001008000000000000008000000000⟩,
    ⟨⟨7,24,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x20000000000000000004000010000020000000000000020000000000004000000200000000200000000000000⟩,
    ⟨⟨15,23,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x80000000000000000000000000001000000000000000000000000000002 <<< 84)⟩,
    ⟨⟨11,20,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_491 : Covered 491 (rowMask 491) :=
  certifyPieces 491 [
    ⟨⟨18,27,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x12000204240005201000048400040848004a41010040404241200941000040425009005048080401209028040410a400040000050008400000000000000⟩,
    ⟨⟨10,29,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x4000000208000000000000800021200000000200820001200020008020000200400000120000000002000048 <<< 80)⟩,
    ⟨⟨15,24,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, 0x20000000400000000000000000000000000002010000000000100000000000000⟩,
    ⟨⟨3,27,1,⟨1,1,2,2,0,1,2,1,2⟩⟩, 0x800000000000080004000000⟩,
    ⟨⟨9,22,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000⟩,
    ⟨⟨3,28,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x8 <<< 184)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_492 : Covered 492 (rowMask 492) :=
  certifyPieces 492 [
    ⟨⟨3,28,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x490001001200029208000012400240240021248080092021209014049010092129248401240412021048009200084001008202400000200008000008000⟩,
    ⟨⟨16,23,0,⟨2,1,1,1,0,0,2,0,0⟩⟩, 0x20000000000000240000004000004000001200000000000900000000000000000000000004000000001000000020000020020000000100000000⟩,
    ⟨⟨6,31,1,⟨2,1,2,1,0,1,1,2,1⟩⟩, (0x2000000000000000400000000200000001001 <<< 104)⟩,
    ⟨⟨4,27,1,⟨1,1,2,1,0,1,2,1,2⟩⟩, (0x200000000000001000000008 <<< 116)⟩,
    ⟨⟨8,23,1,⟨0,0,2,2,0,0,2,2,2⟩⟩, 0x4000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_493 : Covered 493 (rowMask 493) :=
  certifyPieces 493 [
    ⟨⟨3,28,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1db0003023600062618000276c006046c00666d81813b606041b03cddb0303b63626d8c336c00760660d81bb60518cd03138e06c30024600098104000000⟩,
    ⟨⟨10,30,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x400000090000004800000c0000008000002400000200001200000400018000000000c8001000004000000300000000004 <<< 76)⟩,
    ⟨⟨7,31,1,⟨2,1,2,1,0,1,1,1,1⟩⟩, (0x1000000000000000800000100000000000100000000000000000100004000000000900000000000020004 <<< 100)⟩,
    ⟨⟨4,28,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x2000000000000000000000000000000000000000000000000000000000000100000000000000⟩,
    ⟨⟨7,58,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x2000000000002 <<< 104)⟩,
    ⟨⟨8,24,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x8000000000000000⟩,
    ⟨⟨8,23,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩,
    ⟨⟨14,24,1,⟨2,2,1,2,0,1,2,1,2⟩⟩, (0x2 <<< 132)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_494 : Covered 494 (rowMask 494) :=
  certifyPieces 494 [
    ⟨⟨8,24,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x92000200240005241000048080048808004a4100005040004020090820001002024108500800a0042010290400000402210800010008000080000000000⟩,
    ⟨⟨11,30,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x40000000000000024000000000000080000020040010000410000000050080002000804000000000000102000040004040000500000000000000⟩,
    ⟨⟨18,25,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x4000000001000000020000200000200200000000004000000100800020040080000000008 <<< 80)⟩,
    ⟨⟨4,28,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x2000000000000000000404000000000000000000000000000000000000000000000000010000000000⟩,
    ⟨⟨7,24,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_495 : Covered 495 (rowMask 495) :=
  certifyPieces 495 [
    ⟨⟨2,29,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x1490001021200029208000052400244240021248080292021209014149010292129248401240452021048029201084101028202400004200008100008000⟩,
    ⟨⟨8,24,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x200000000000004000001000000000000000000000000000020000000004000100000000800100000020020000000000000000⟩,
    ⟨⟨16,19,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x8 <<< 272)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_496 : Covered 496 (rowMask 496) :=
  certifyPieces 496 [
    ⟨⟨3,29,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x49200020424000524100000a48004884800424901005240424120284920205242524908124808a405209009240410a402050804810008500090004000000⟩,
    ⟨⟨9,24,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x40000000000000800000200000000000000000000000000004000000000000020000000000020000004 <<< 76)⟩,
    ⟨⟨16,19,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x1 <<< 276)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_500 : Covered 500 (rowMask 500) :=
  certifyPieces 500 [
    ⟨⟨2,31,0,⟨0,2,2,2,0,0,1,0,0⟩⟩, 0x9490000021200029208000252400044240025248081292021209004949000292129248021240452025048129201084900128202020024200000000008000⟩,
    ⟨⟨1,32,0,⟨0,1,2,1,0,0,1,0,0⟩⟩, 0x1000000000000000000000200000000000000000000000000000010000000000000000000000000000000000001000000000000000008000000000⟩,
    ⟨⟨14,28,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x100000000000000004000000000000000000000000000000004 <<< 80)⟩,
    ⟨⟨7,24,1,⟨0,0,2,2,0,0,2,2,2⟩⟩, 0x100000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_501 : Covered 501 (rowMask 501) :=
  certifyPieces 501 [
    ⟨⟨2,32,0,⟨0,2,2,1,0,0,1,0,0⟩⟩, 0x149200000424000524100004a480008848004a4901025240424120094920005242524900524808a405209029240410a400250004050008500080000000000⟩,
    ⟨⟨2,31,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x2000000000000000000000400000000000000000000000000000020000000000000000000000000000000000002000800000000000010000000000⟩,
    ⟨⟨15,28,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x20000000000000000800000000000000000000000000000000800000000000004000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_516 : Covered 516 (rowMask 516) :=
  certifyPieces 516 [
    ⟨⟨5,27,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨19,25,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x10000000200009008000000400040040001008000000001201000000000000008000000040000001008000200000001000000000000000000000008000⟩,
    ⟨⟨16,27,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x20000000000000000020000080000004 <<< 188)⟩,
    ⟨⟨9,47,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x1000000001 <<< 228)⟩,
    ⟨⟨15,32,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 92)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part08

section SourcePalette432Part09

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_517 : Covered 517 (rowMask 517) :=
  certifyPieces 517 [
    ⟨⟨16,32,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x149000000424000524100004a400008848004a010100404042412009410000404050090040480004012080280404108400040000050000400000000000000⟩,
    ⟨⟨6,27,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x2000000020000000000000000000004000000004800021200000000200800201202004008020000a0000000012000000000210804800008000010000000000⟩,
    ⟨⟨13,30,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x20000000000000000000000000000000000000000000000000000002000000000000010000800040000000000002000000000000000100000000000000⟩,
    ⟨⟨19,25,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x800000000000000000000000000000000000000000000000000000000010000000000002000000000000000080000000000⟩,
    ⟨⟨16,28,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x4000000⟩,
    ⟨⟨9,47,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 228)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_525 : Covered 525 (rowMask 525) :=
  certifyPieces 525 [
    ⟨⟨3,29,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1000109490001021200020208000252400204240024248081292020009014949010292120248421240052024048129201084901128202420024200008100000000⟩,
    ⟨⟨7,31,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x1000000000000040000001000000000001200000000000000009000000000400001000000000000000000000000000000000000008000⟩,
    ⟨⟨20,24,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x8 <<< 432)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_526 : Covered 526 (rowMask 526) :=
  certifyPieces 526 [
    ⟨⟨4,29,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x20002109200020424000004100004a48004084800084901025240400120210920205242004908424800a4000090212400100002250804840008000010000000000⟩,
    ⟨⟨7,32,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x4000000000000002000000000000080000002000000000002400000400000000012000010000800012000080004000400000000010000100080000000000⟩,
    ⟨⟨19,27,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x50000000000000000000040000000000000000008000000000040000000000000040000000000002000000000000000400000000000000⟩,
    ⟨⟨2,30,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x8 <<< 120)⟩,
    ⟨⟨7,25,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_528 : Covered 528 (rowMask 528) :=
  certifyPieces 528 [
    ⟨⟨1,31,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x201000109490001021200021208000252400204240025248081292020209014949010292121248421240052025048129201084901128202420024200008100000000⟩,
    ⟨⟨8,32,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x8000000000000040000000000000000001000000000000000008 <<< 228)⟩,
    ⟨⟨13,29,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x4 <<< 188)⟩,
    ⟨⟨5,27,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_529 : Covered 529 (rowMask 529) :=
  certifyPieces 529 [
    ⟨⟨0,32,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x4020002149200020424000424100004a480040848004a4901025240404120294920205242424908524800a4042090292404108402250804850008400090004000000⟩,
    ⟨⟨22,22,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x1000000000000008000000000000000000200000000000000001000000000080001 <<< 172)⟩,
    ⟨⟨14,30,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x2000000000000000100000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_549 : Covered 549 (rowMask 549) :=
  certifyPieces 549 [
    ⟨⟨5,28,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1200000109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨17,32,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x1000000010000000000009008000000400040040001008000000001201000001000002009008000040400001000000000000001 <<< 108)⟩,
    ⟨⟨5,31,1,⟨2,2,2,2,0,1,0,2,2⟩⟩, 0x200000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000008000⟩,
    ⟨⟨9,51,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 140)⟩,
    ⟨⟨3,136,0,⟨1,2,0,2,0,0,2,0,0⟩⟩, (0x8 <<< 156)⟩,
    ⟨⟨14,18,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, (0x2 <<< 92)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_550 : Covered 550 (rowMask 550) :=
  certifyPieces 550 [
    ⟨⟨21,24,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x24020002149200020024000524100004a480048048004a480100024002410028492020120212480802480820050080092404008402000004800000400080000000000⟩,
    ⟨⟨6,28,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x40000000000000000000008000000000002500040000001000000400000000040000084000000200000100000250800040008000010000000000⟩,
    ⟨⟨6,33,1,⟨2,1,2,1,0,1,1,1,1⟩⟩, 0x10000000000000000000000004040000010000000002000000000002000000000000000100000000000000⟩,
    ⟨⟨6,32,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x200000000000000001000000000000000000000000000000000001 <<< 76)⟩,
    ⟨⟨17,22,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x1 <<< 160)⟩,
    ⟨⟨16,17,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_552 : Covered 552 (rowMask 552) :=
  certifyPieces 552 [
    ⟨⟨4,29,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x200001201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨9,25,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x800000010000080000000020000402000000400000100010000000080000100080400002004020000400010000000000000004 <<< 80)⟩,
    ⟨⟨7,32,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x8000000000000000000000000000000000000000080000000000000000200000000000000⟩,
    ⟨⟨10,31,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_553 : Covered 553 (rowMask 553) :=
  certifyPieces 553 [
    ⟨⟨4,29,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x4000024020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨10,25,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x100000002000010000000004000080400000080000020002000000010000020010080000400804000080002000002000000000800000100000000000000⟩,
    ⟨⟨7,33,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x10000000000000000000000000000000000000000100000000000000000400000000000000⟩,
    ⟨⟨10,32,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, (0x1 <<< 172)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part09

section SourcePalette432Part10

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_555 : Covered 555 (rowMask 555) :=
  certifyPieces 555 [
    ⟨⟨5,29,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x1200001201000109090000021200029008000242400044240005048081212021209010909000212109048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨12,23,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, (0x400001000000000200000010000000000000000000080000000004040010080020000001000010020000000000004000008002 <<< 84)⟩,
    ⟨⟨11,32,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x200000000200000000000000000000000000000200000000000000000008000000001000000000000000008000000000⟩,
    ⟨⟨7,26,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x20000000000000000000000000000000000000000000000000000000000000000200000000200000000000000⟩,
    ⟨⟨11,22,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_556 : Covered 556 (rowMask 556) :=
  certifyPieces 556 [
    ⟨⟨3,29,1,⟨1,1,2,2,0,1,2,1,2⟩⟩, 0x2400002402000204120002002400042010000004800400480042090100024040412028412020024242090810480004042090082404108402000800810000400080004000000⟩,
    ⟨⟨13,23,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x108000000400000104000004200000880000080000025000000000000800005000000000420000a0000000200000000000210004040008000000000000000⟩,
    ⟨⟨19,29,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x8000000000000040000000000200000100000000001000000000080001000000000000000004 <<< 100)⟩,
    ⟨⟨23,25,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x400000000000000000010000002000000000000000100000000000000⟩,
    ⟨⟨9,24,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x10000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_557 : Covered 557 (rowMask 557) :=
  certifyPieces 557 [
    ⟨⟨3,30,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x9200001201000100490001001200029208000012400240240021248080092021209014049010092129248401240412021048009200084001008202400000200008000008000⟩,
    ⟨⟨7,32,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x900000002000000000000024000000400000400000120000000000010000020000000002000004000400000000100080012 <<< 100)⟩,
    ⟨⟨15,29,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x20000000000000000020020000000000000000⟩,
    ⟨⟨7,66,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x8000000000000000000000000000001 <<< 152)⟩,
    ⟨⟨23,24,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x1 <<< 116)⟩,
    ⟨⟨8,25,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x100000000⟩,
    ⟨⟨10,46,1,⟨1,1,1,2,0,1,2,0,2⟩⟩, 0x4000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_558 : Covered 558 (rowMask 558) :=
  certifyPieces 558 [
    ⟨⟨4,30,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x1240000240200020492000200240005241000002480048048004249010012404241202849202012425249081248082405209009240410a402010804810000500090004000000⟩,
    ⟨⟨7,32,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x1000000004000000000000048000000800000800000240000000000000000040000000004000008000000000000000000024 <<< 100)⟩,
    ⟨⟨5,29,1,⟨1,1,2,1,0,1,2,1,1⟩⟩, (0x100000000000000000000000000000020000000000000000004 <<< 76)⟩,
    ⟨⟨8,24,2,⟨0,0,2,2,0,1,2,2,2⟩⟩, 0x8000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_586 : Covered 586 (rowMask 586) :=
  certifyPieces 586 [
    ⟨⟨4,30,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x28200001201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨15,22,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, (0x10000000000000000800000010000080000000020000402000000400000100000080000000000100000400000000020000400010000000000000004 <<< 80)⟩,
    ⟨⟨10,33,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x800000000800000000040000000000000008 <<< 124)⟩,
    ⟨⟨7,34,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x10000000000000000000000002 <<< 200)⟩,
    ⟨⟨15,30,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩,
    ⟨⟨11,22,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, 0x200000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_587 : Covered 587 (rowMask 587) :=
  certifyPieces 587 [
    ⟨⟨4,30,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x504000024020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨11,33,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x100000002000010000000004000080000000080000020000010000010000000010080000000804000000000000102000000000000000500000000000000⟩,
    ⟨⟨15,31,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, (0x2000000000000000000000000000000000000000000000400000000000000002000000000000020000000000000000010080002 <<< 144)⟩,
    ⟨⟨16,22,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x8 <<< 80)⟩,
    ⟨⟨16,28,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x4 <<< 200)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_589 : Covered 589 (rowMask 589) :=
  certifyPieces 589 [
    ⟨⟨5,30,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x400000021200001201000109090000021200009008000242400044240005048081212021209010909000212109048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨7,27,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x1000000020000000000000200000020000000000000000004000010000020000000000000020000000000004001000200000000200000000000000⟩,
    ⟨⟨17,29,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000000000000000400000000000000200000000000000000000000000080000000000040000000000200001000000000000000000000000008000000000000000000008000⟩,
    ⟨⟨15,22,1,⟨1,1,2,2,0,1,2,1,1⟩⟩, (0x10000000000000000000000000000000000000080000000000000010000000000000000000000002 <<< 84)⟩,
    ⟨⟨16,31,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x200000000000000000000000000000000000000000000000008000000000000000000000000008000000000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part10

section SourcePalette432Part11

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_590 : Covered 590 (rowMask 590) :=
  certifyPieces 590 [
    ⟨⟨7,33,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000000520000004020002109200000404000424100004a480000840000a490002124040002029492000520242090852480020040080292000108400200004850008000000000000000⟩,
    ⟨⟨4,28,3,⟨1,0,2,1,1,0,2,2,2⟩⟩, 0x400002000000000000002002000010000000000000480080040000100000002010000000020004010000000000804010010000400002002000800000000500000000000000⟩,
    ⟨⟨13,32,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x4000000000000000000000000000000000000000000000000400000000000000000400000000080002000000004000000000000000000000080004000000⟩,
    ⟨⟨3,31,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x40000000000000000000000000000000000000000000000000000004 <<< 100)⟩,
    ⟨⟨17,29,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x1 <<< 100)⟩,
    ⟨⟨20,27,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x10000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_592 : Covered 592 (rowMask 592) :=
  certifyPieces 592 [
    ⟨⟨3,31,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x2400000029200000001000109490001021200020208000252400204240024248081292020009014949010292120248421240052024048129201084901128202420024200008100000000⟩,
    ⟨⟨19,20,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x1200000000000000000000008000000000000000000001000000000001200000000000000009000000000000001 <<< 168)⟩,
    ⟨⟨7,34,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x10000000000000400000000000000000000000000000000000000000000004 <<< 188)⟩,
    ⟨⟨8,26,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_593 : Covered 593 (rowMask 593) :=
  certifyPieces 593 [
    ⟨⟨4,31,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x48000000524000000020002109200020424000004100004a48004084800084901025240400120210920205242004908424800a4000090212400100002250804840008000010000000000⟩,
    ⟨⟨21,28,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x240000000400000000000005200000000000000000004200000000000240000840000000005000001000080001200008000400a400000000010000400000000000000⟩,
    ⟨⟨8,34,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x80000000000000000000000000000000000000000000000000040000000000000000000000000000100000000000000⟩,
    ⟨⟨9,31,2,⟨2,2,2,0,0,1,1,2,2⟩⟩, 0x2000000000000000000000000000000000000000000000080000000000⟩,
    ⟨⟨7,27,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_594 : Covered 594 (rowMask 594) :=
  certifyPieces 594 [
    ⟨⟨2,32,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x12400000029200001201000101490001021200029208000052400244240021248080292021209014149010292129248401240452021048029201084101028202400004200008100008000⟩,
    ⟨⟨19,21,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, 0x8000000000000000000000200000000000004000001000000000000800000000000000000000000004000000000000000000000020020000000000000000⟩,
    ⟨⟨7,26,2,⟨0,2,2,2,0,0,2,1,2⟩⟩, (0x200000000000001000000008001 <<< 104)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_595 : Covered 595 (rowMask 595) :=
  certifyPieces 595 [
    ⟨⟨3,32,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x248000000524000024020002049200020424000524100000a48004884800424901005240424120284920205242524908124808a405209009240410a402050804810008500090004000000⟩,
    ⟨⟨11,32,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x1000000000000000000000040000000000000800000200000000000100000000000000004000000000000020000000000020000004 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_618 : Covered 618 (rowMask 618) :=
  certifyPieces 618 [
    ⟨⟨6,34,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x52400000029200001201000109490000021200029000000252400040240024208081292001208014909000292009208421200452021040128000080900100202420020000000000000000⟩,
    ⟨⟨5,30,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1000000000200000000000204000000040000000020000000040010000120040000000000004000001001004000028000000004200008100000000⟩,
    ⟨⟨21,27,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, (0x8000000000000000001000000000000000000000000000000000000000000000008000200000001 <<< 108)⟩,
    ⟨⟨11,26,1,⟨1,1,2,1,0,1,2,1,1⟩⟩, (0x100000000000000000000004 <<< 196)⟩,
    ⟨⟨17,18,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_619 : Covered 619 (rowMask 619) :=
  certifyPieces 619 [
    ⟨⟨6,35,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0xa48000000524000024020002149200000424000520000004a48000804800484101025240024100294120005240124108424008a4052080290004102000200004850000100080004000000⟩,
    ⟨⟨6,30,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x2000000000400000000000408000000080000000040000000080020000200080000000000000000002000000000050800000008000010000000000⟩,
    ⟨⟨21,28,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, (0x10000000000000000002000000000000000000000000000000000010000000000010000400000002 <<< 108)⟩,
    ⟨⟨17,30,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x400000000000000000000000000084 <<< 116)⟩,
    ⟨⟨16,22,1,⟨0,2,2,1,0,1,2,2,1⟩⟩, (0x200000000000000000000008 <<< 196)⟩,
    ⟨⟨4,30,1,⟨1,1,2,2,0,1,2,0,2⟩⟩, 0x400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_621 : Covered 621 (rowMask 621) :=
  certifyPieces 621 [
    ⟨⟨4,31,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x40000052000000028200000201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨22,28,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x40000000100000100000000008000000100000800000000000004000000004000001000100000000800001000804000000040000004000100008 <<< 124)⟩,
    ⟨⟨22,26,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x20000002000000000000000000080000000000000000000002000020000000000000000000000004 <<< 80)⟩,
    ⟨⟨11,23,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, 0x200000000000000⟩,
    ⟨⟨14,21,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part11

section SourcePalette432Part12

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_622 : Covered 622 (rowMask 622) :=
  certifyPieces 622 [
    ⟨⟨4,31,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨6,35,1,⟨2,2,2,1,0,1,1,1,1⟩⟩, 0x800000002000002000000000100000002000010000000004000080400000000000020002000000010000020010000000000804010000000000100000000000800000100000000000000⟩,
    ⟨⟨9,27,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x10000000000000000080000400000000000002 <<< 144)⟩,
    ⟨⟨18,31,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x80000000000000000000000000000000000000000000000000000002000000000000000400000000000000⟩,
    ⟨⟨4,124,0,⟨0,0,1,2,0,0,2,0,0⟩⟩, (0x8 <<< 160)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_630 : Covered 630 (rowMask 630) :=
  certifyPieces 630 [
    ⟨⟨1,34,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x240000052400000029200000201000109490001021200021208000252400204240025248081292020209014949010292121248421240052025048129201084901128202420024200008100000000⟩,
    ⟨⟨25,25,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x10000000000000000000000080000000000000400000000000000000010000000000000000080000000004 <<< 188)⟩,
    ⟨⟨5,30,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_631 : Covered 631 (rowMask 631) :=
  certifyPieces 631 [
    ⟨⟨0,35,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x4800000a48000000524000004020002149200020424000424100004a480040848004a4901025240404120294920205242424908524800a4042090292404108402250804850008400090004000000⟩,
    ⟨⟨12,34,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x2000000000000000000000010000000000000080000000000000000000000000000000000010000000000800000000000000002000000000000000100000000000000⟩,
    ⟨⟨17,28,0,⟨2,2,1,0,0,0,2,0,0⟩⟩, (0x1 <<< 172)⟩,
    ⟨⟨16,19,1,⟨2,2,2,1,0,1,2,2,1⟩⟩, (0x2 <<< 300)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_654 : Covered 654 (rowMask 654) :=
  certifyPieces 654 [
    ⟨⟨7,35,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x40240000052400000028200001201000009490000021000029208000212400044040025248000290020209004949000082128240021240442025000108201084900028202020024200000000000000⟩,
    ⟨⟨5,31,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1000000000000100000001000000000000000040000200200000000081000000000010000010210000000400000010000040021000000000100000400000000008100000000⟩,
    ⟨⟨11,35,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x200000000000000000000000000000000002001000000000000000001008000000000000008000000000001 <<< 108)⟩,
    ⟨⟨17,19,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_655 : Covered 655 (rowMask 655) :=
  certifyPieces 655 [
    ⟨⟨7,36,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x804800000a480000005040000240200001492000004200005241000042480008808004a49000052004041200949200010425048005248088404200029040010a400050004040008500000000000000⟩,
    ⟨⟨6,31,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x2000000000000200000002000000000000000080000400400000000102000000000020000020420000000800000020000080002000000000200800800000000010000000000⟩,
    ⟨⟨25,26,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x40000000000000000000000000000000000400200000000000000000001000000000001001000000400000000000001 <<< 76)⟩,
    ⟨⟨13,34,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x80004000000⟩,
    ⟨⟨23,27,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x2 <<< 228)⟩,
    ⟨⟨15,21,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, (0x2 <<< 108)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_657 : Covered 657 (rowMask 657) :=
  certifyPieces 657 [
    ⟨⟨4,32,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x40000040040000052000000028200000201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨19,30,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x2000000004000000010000000000000000800000010000000000000020000400000000000000100000000000000000100080000000004020000000000000800000000004 <<< 80)⟩,
    ⟨⟨7,81,0,⟨0,2,1,2,0,0,2,0,0⟩⟩, (0x1000000000000000000000000000000000000000000000040000000001000000000000000000040000000000000000001 <<< 144)⟩,
    ⟨⟨23,28,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x8000000000000000000000000000000000000000008 <<< 264)⟩,
    ⟨⟨11,24,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, 0x200000000000000⟩,
    ⟨⟨14,22,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩,
    ⟨⟨11,35,1,⟨2,1,2,1,0,1,1,1,1⟩⟩, (0x20000000000000000000800000000000000000000020000000004 <<< 160)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part12

section SourcePalette432Part13

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_658 : Covered 658 (rowMask 658) :=
  certifyPieces 658 [
    ⟨⟨4,32,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x800000800800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨13,46,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x4000000008000000020000020000000001000000020000100000000040000800000000800000200000100000100000000000800004008000000800000000000000000008 <<< 80)⟩,
    ⟨⟨20,31,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x20010000000000004000000000000102000000000000000100000000000000⟩,
    ⟨⟨10,60,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x40000000000000000200000000000000000000000000000001 <<< 172)⟩,
    ⟨⟨24,28,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x400000000000000⟩,
    ⟨⟨7,82,0,⟨0,0,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 144)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_660 : Covered 660 (rowMask 660) :=
  certifyPieces 660 [
    ⟨⟨5,32,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x240000040240000050400000021200001201000109090000021200009008000242400044240005048081212021209010909000212109048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨9,28,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x2000000008000000000000000400001000000020200000010000200000020200000080000000004040010080000200001000000020000000000004001008002000000000008000000000⟩,
    ⟨⟨7,29,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x20000000000000000000000000000000000200000000200000000000000⟩,
    ⟨⟨7,35,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x10000000008 <<< 144)⟩,
    ⟨⟨22,28,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_661 : Covered 661 (rowMask 661) :=
  certifyPieces 661 [
    ⟨⟨10,28,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x4800000804800000a480000005040000240200021492000200200005241000002480048048004249010012404240202849202012421248081248080404209008240400a002010004810000100010004000000⟩,
    ⟨⟨7,36,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x20000000000000000000000404000000000004800000000000080000024000000100010000004000000100400000a0010000210000100000200000040000000080000000000⟩,
    ⟨⟨3,33,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x8000000000000000000000000000000000040000000000000000000000000000000040800000008400000000000000⟩,
    ⟨⟨22,28,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x4 <<< 116)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_662 : Covered 662 (rowMask 662) :=
  certifyPieces 662 [
    ⟨⟨3,33,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x1240000040240000012400000009200001201000100490001001200029208000012400240240021248080092021209014049010092129248401240412021048009200084001008202400000200008000008000⟩,
    ⟨⟨10,28,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x40000000020000000000000009000000020000000000000240000000000004000001200000000000900000200000000020000000004000100001000100020000020024000000100000000⟩,
    ⟨⟨8,36,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x40000000000000000000000000000000000000000000000400000000200000000001 <<< 104)⟩,
    ⟨⟨11,34,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x8 <<< 116)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_663 : Covered 663 (rowMask 663) :=
  certifyPieces 663 [
    ⟨⟨4,33,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x248000008048000002480000001240000240200020492000200240005241000002480048048004249010012404241202849202012425249081248082405209009240410a402010804810000500090004000000⟩,
    ⟨⟨11,34,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x800000000000000000000000100000000400000000000004800000080000080000024000000000000000004000000000000000800000000000000000002 <<< 104)⟩,
    ⟨⟨23,29,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000200000000000040000040008000000000000000⟩,
    ⟨⟨14,47,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x1 <<< 276)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_691 : Covered 691 (rowMask 691) :=
  certifyPieces 691 [
    ⟨⟨5,32,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x5200000040200000042400000029000000000000109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨13,26,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x40000000040000010000000000200001201000000010000000000008008000000400040040001008000002001201000001000002009000000040400001008000200000001 <<< 108)⟩,
    ⟨⟨18,23,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x200001000000000000000000000000000000000000000000000000000008 <<< 216)⟩,
    ⟨⟨14,22,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, (0x2 <<< 92)⟩,
    ⟨⟨17,20,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part13

section SourcePalette432Part14

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_692 : Covered 692 (rowMask 692) :=
  certifyPieces 692 [
    ⟨⟨14,26,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0xa4800000804800000a480000005040000240200021492000204200005041000002480048048000241010012404240202849202002401248081248080404209008240400a002010004010000100010000000000⟩,
    ⟨⟨6,32,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x20000000000000000000000000000000000004800000080000080800024000000100010000005002000000400000a0000000210000100000240800840008000000000000000⟩,
    ⟨⟨18,23,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x400002000000000000000000040000000000000000000000000000000010000000000000000000000000000000000000000000080000000000⟩,
    ⟨⟨23,30,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x40000000000000000000000000000000000000000000400000000000000⟩,
    ⟨⟨11,26,1,⟨2,2,2,1,0,1,2,2,1⟩⟩, (0x1 <<< 172)⟩,
    ⟨⟨16,21,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩,
    ⟨⟨6,36,1,⟨2,1,2,1,0,1,1,2,2⟩⟩, (0x4 <<< 116)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_697 : Covered 697 (rowMask 697) :=
  certifyPieces 697 [
    ⟨⟨5,33,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x80000004240000040240000050400000021200001201000109090000021200009008000242400044240005048081212021209010909000212109048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨7,30,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x1000000020000000000000200000020000000000000000004000010000020000000000000020000000000004001000200000000200000000000000⟩,
    ⟨⟨7,37,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x1000000000000000002000000008000000000000000400000000000000200000010000000000000200000080000000000040000080000200001000000000000008000000000008002 <<< 84)⟩,
    ⟨⟨11,35,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x10000000000000000000000000000000000000000008000⟩,
    ⟨⟨9,28,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x8000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_698 : Covered 698 (rowMask 698) :=
  certifyPieces 698 [
    ⟨⟨8,37,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x10000000a40000008048000008480000005040000240200001492000004200001241000042480008808004a490000520040412009492000100250480052480884042000290400102400050004040008500000000000000⟩,
    ⟨⟨3,33,1,⟨1,1,2,2,0,1,2,1,2⟩⟩, 0x80000000000000020000000002000000000000200000002000400040000000000000400400000000100004000000020000020024002010800000000000090002004008002000800810000000080004000000⟩,
    ⟨⟨11,36,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, (0x800000000000000000020000020000000000004000000000000000200100000000000000002 <<< 104)⟩,
    ⟨⟨23,28,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x10000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_700 : Covered 700 (rowMask 700) :=
  certifyPieces 700 [
    ⟨⟨3,34,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x2080000005240000000240000042400000029200000001000109490001021200020208000252400204240024248081292020009014949010292120248421240052024048129201084901128202420024200008100000000⟩,
    ⟨⟨10,29,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x40000000010000000000000001200000000000000000000009000000000000040000001000000000001200000000000000009000000000000001 <<< 168)⟩,
    ⟨⟨16,34,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x4 <<< 188)⟩,
    ⟨⟨18,32,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_701 : Covered 701 (rowMask 701) :=
  certifyPieces 701 [
    ⟨⟨4,34,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x410000000a4800000004800000848000000524000000020002109200020424000004100004a48004084800084901025240400120210920205242004908424800a4000090212400100002250804840008000010000000000⟩,
    ⟨⟨24,29,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x80000000000000000000000002400000004000000000000052000000000000000000042000000000002400008400000000050000000000800012000080004008400000000010000400000000000000⟩,
    ⟨⟨17,34,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x80000000000000000000000000000000000000000010000000040000000000002000000000000000100000000000000⟩,
    ⟨⟨14,34,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002 <<< 228)⟩,
    ⟨⟨18,32,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x80000000000⟩,
    ⟨⟨7,30,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_705 : Covered 705 (rowMask 705) :=
  certifyPieces 705 [
    ⟨⟨0,38,0,⟨0,0,2,1,0,0,0,0,0⟩⟩, 0x12080000005240000040240000052400000029200001201000109490001021200009208000252400244240005248081292021209010949010292109248421240452005048129201080901128002420024000008100008000⟩,
    ⟨⟨9,36,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x20000000000000000004000000000020000000000000020000000000000000000200000000200000000000000⟩,
    ⟨⟨12,27,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, (0x20000000000000000000000000000000000000000000000000000000000000000000000000000004 <<< 120)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_706 : Covered 706 (rowMask 706) :=
  certifyPieces 706 [
    ⟨⟨1,37,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x2410000000a4800000804800000a48000000524000024020002149200020424000124100004a480048848000a4901025240424120214920205242124908524808a4012090292404102402250804850008100090004000000⟩,
    ⟨⟨8,30,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x40000000000000000008000000000040000000000000040000000000008 <<< 120)⟩,
    ⟨⟨13,27,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x4 <<< 436)⟩,
    ⟨⟨9,37,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x400000000000000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part14

section SourcePalette432Part15

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_729 : Covered 729 (rowMask 729) :=
  certifyPieces 729 [
    ⟨⟨5,33,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x212000000005200000000200000042400000029000000000000109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨11,29,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x800000000400000400400000100000000002000012010000000100000002000090080000000000400400010080000020002010000010000020090080000400000010000002 <<< 140)⟩,
    ⟨⟨24,29,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, (0x10000000000000000000000000004000000080000000000000002 <<< 92)⟩,
    ⟨⟨25,27,0,⟨0,2,1,2,0,0,2,0,0⟩⟩, (0x400000000000000000000000000000000000000000000000000000000000000000000001 <<< 108)⟩,
    ⟨⟨17,21,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_730 : Covered 730 (rowMask 730) :=
  certifyPieces 730 [
    ⟨⟨25,29,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x40410000000a40000008048000008480000004240000240200021400000004240005201000048400000848004a410100404042412009410000404050090040480804012090280404108400040000050000400000000000000⟩,
    ⟨⟨6,33,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x200000000000000000000000000000000000100000000000000009000020000000004000000200004000000000800021200000000200800201202004008020000a0000000012000000000210804800008000010000000000⟩,
    ⟨⟨25,28,0,⟨0,0,1,2,0,0,2,0,0⟩⟩, 0x80000000000000020000000000000000000000000000000000000000000000000800080000000000000000000000000002000000002000010000000040000000000000002000000000000000080000000000⟩,
    ⟨⟨22,32,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000100000004000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_732 : Covered 732 (rowMask 732) :=
  certifyPieces 732 [
    ⟨⟨4,34,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x200000212080000005040000000040000052000000028200000201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨7,37,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x200000040200000000400000001000001000000000000000001000000000000002000040200000040000000001008000008000010008040000000402000040001000000000000000000000000000000008000⟩,
    ⟨⟨26,27,0,⟨1,2,1,1,0,0,2,0,0⟩⟩, 0x8000000000000000000000000000000000000000000000000000000000200000000000000000080000000000000000200000000000000⟩,
    ⟨⟨13,27,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, (0x800000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000004 <<< 80)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_733 : Covered 733 (rowMask 733) :=
  certifyPieces 733 [
    ⟨⟨4,34,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x40000042410000000a0800000000800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨7,38,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x400000080400000000800000002000002000000000000000002000000000000004000080400000080000000002010000010000020010080000000804010080002000000000000000000000100000000000000⟩,
    ⟨⟨26,28,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x10000000000000000000000000000000000000000000000000000000000400000000000000000102000000000000000400000000000000⟩,
    ⟨⟨14,27,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x1000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000008 <<< 80)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_768 : Covered 768 (rowMask 768) :=
  certifyPieces 768 [
    ⟨⟨5,34,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1000000202000000005200000000200000042400000029000000000000109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨16,26,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x200000010080000000040000040040000010000000000200001201000000000000000200009008000000400000040001008000000000000000001000000001008000040000001008000000000001 <<< 108)⟩,
    ⟨⟨24,31,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x100000000000000000000000000400000000000000000002010000000000000080000000004000000000002 <<< 140)⟩,
    ⟨⟨16,35,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x2000000000000000002 <<< 240)⟩,
    ⟨⟨7,93,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x1 <<< 300)⟩,
    ⟨⟨14,24,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, (0x2 <<< 92)⟩,
    ⟨⟨17,22,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part15

section SourcePalette432Part16

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_769 : Covered 769 (rowMask 769) :=
  certifyPieces 769 [
    ⟨⟨6,34,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x200000040400000000a4000000004000000848000000520000000000002109000020420000004000004a40004084000084801025200400100210900205202004808424000a4000080212000100000250804840008000010000000000⟩,
    ⟨⟨16,26,0,⟨1,0,2,2,0,0,2,0,0⟩⟩, 0x400000020100000000080000080080000020000000000400002402000000000000000400052010000000800080080042010000000000000008002000000002010010080000042010080000000002000000000000000080000000000⟩,
    ⟨⟨17,36,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x4020000000000000000000000000000000000000000004000000000400000004010000000000800000000000004002000000000000000100000004000000⟩,
    ⟨⟨25,31,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x402000000000000040000000000000000000000400000000000000000000400000000000000⟩,
    ⟨⟨12,27,1,⟨2,2,2,1,0,1,2,2,1⟩⟩, (0x200000000000000000000000000000001 <<< 172)⟩,
    ⟨⟨12,27,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, (0x8 <<< 120)⟩,
    ⟨⟨12,58,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, (0x1 <<< 76)⟩,
    ⟨⟨6,37,1,⟨2,2,2,2,0,1,0,2,2⟩⟩, (0x4 <<< 116)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_771 : Covered 771 (rowMask 771) :=
  certifyPieces 771 [
    ⟨⟨4,35,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x1000000000200000212080000005040000000040000052000000028200000201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨7,38,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x10000000000000000002000000402000000004000000010000010000000000800000010000080000000020000402000000000000100010080000080000100080000000004020000400000000800000000004 <<< 80)⟩,
    ⟨⟨17,26,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x400000000000000000000000000000400002 <<< 200)⟩,
    ⟨⟨23,32,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, (0x1 <<< 144)⟩,
    ⟨⟨11,27,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, 0x200000000000000⟩,
    ⟨⟨14,25,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_772 : Covered 772 (rowMask 772) :=
  certifyPieces 772 [
    ⟨⟨4,35,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x200000000040000042410000000a0800000000800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨7,39,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x2000000000000000000400000080400000000800000002000002000000000100000002000010000000004000080400000000000020002010000010000020010000000000804010080000000102000000000800000100000000000000⟩,
    ⟨⟨23,32,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, (0x80000000000000000000000000000080000000000000000002 <<< 144)⟩,
    ⟨⟨14,36,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x4 <<< 200)⟩,
    ⟨⟨11,28,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_774 : Covered 774 (rowMask 774) :=
  certifyPieces 774 [
    ⟨⟨5,35,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x9000000001200000210080000004240000040240000050400000021200001201000109090000021200009008000242400044240005048081212021209010909000212109048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨14,37,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x1000000000000000002000000008000000000000000400001000000000200000010000000000000000000080000000000000010000000200001000000000000000000000000008002 <<< 84)⟩,
    ⟨⟨7,32,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x20000000000000200000020000000000000000004000000000020000000000000020000000000004001000200000000200000000000000⟩,
    ⟨⟨7,38,1,⟨2,1,2,1,0,1,1,2,2⟩⟩, (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000008000000000000001 <<< 184)⟩,
    ⟨⟨23,29,1,⟨0,2,1,2,0,1,2,2,2⟩⟩, (0x200000000000000000000000000000000000000000000000008 <<< 144)⟩,
    ⟨⟨9,30,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x8000000000⟩,
    ⟨⟨11,28,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part16

section SourcePalette432Part17

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_775 : Covered 775 (rowMask 775) :=
  certifyPieces 775 [
    ⟨⟨24,30,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x1200000000240000042410000000a4800000804800000a4800000012000000402000200920002002400052410000024800480480042480100024002410020492020020202480802480820010080090404008402000004800000000080000000000⟩,
    ⟨⟨4,35,1,⟨0,1,2,2,0,1,2,1,1⟩⟩, 0x40400000000000014000000040000000000000480000008000008010002400040002001000000404000010050000080002010200000000000240000050008000000004000000⟩,
    ⟨⟨15,37,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x2000000000000000000000000000000000000000000000000000100000000008000000000050000000000004040000000000102000010000000000500000000000000⟩,
    ⟨⟨9,30,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x2000000000000800000000000010000000000⟩,
    ⟨⟨11,59,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x1 <<< 248)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_776 : Covered 776 (rowMask 776) :=
  certifyPieces 776 [
    ⟨⟨3,36,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x49000000001200000212080000001240000040240000012400000009200001201000100490001001200029208000012400240240021248080092021209014049010092129248401240412021048009200084001008202400000200008000008000⟩,
    ⟨⟨9,31,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x4000000000000000040000000020000000000000009000000000000000000000240000004000004000000200000000000900000000000000000000040000000120001000800100000000024000000100000000⟩,
    ⟨⟨6,37,2,⟨2,2,2,0,0,1,1,2,2⟩⟩, (0x2000000000000000000000000000000000100000000000000000020000000002000000000000000000000010000000002 <<< 76)⟩,
    ⟨⟨24,32,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x4 <<< 168)⟩,
    ⟨⟨7,96,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x2 <<< 100)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_777 : Covered 777 (rowMask 777) :=
  certifyPieces 777 [
    ⟨⟨4,36,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x9200000000240000042410000000248000008048000002480000001240000240200020492000200240005241000002480048048004249010012404241202849202012425249081248082405209009240410a402010804810000500090004000000⟩,
    ⟨⟨9,31,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8000000000000000080000000040000000000000010000000000000000000000480000008000008000000400000000001000000000000000000000080000000200000000000200000000008000000000000000⟩,
    ⟨⟨9,73,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x200000000000000000040000000004 <<< 208)⟩,
    ⟨⟨15,41,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004 <<< 100)⟩,
    ⟨⟨2,35,2,⟨0,1,2,2,0,1,2,2,2⟩⟩, (0x4 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_779 : Covered 779 (rowMask 779) :=
  certifyPieces 779 [
    ⟨⟨2,37,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x149000000001200000212080000005240000040240000012400000029200001201000101490001021200029208000052400244240021248080292021209014149010292129248401240452021048029201084101028202400004200008100008000⟩,
    ⟨⟨8,38,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x40000000000000000000000000000000000000000000000200000000000004000001000000000000800000000000000000000000000000100000000800000000020020000000000000000⟩,
    ⟨⟨16,40,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x80000000000000000000000000000000000000000000000000000000000000000000000200000000040000000000000001 <<< 104)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_780 : Covered 780 (rowMask 780) :=
  certifyPieces 780 [
    ⟨⟨3,37,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x29200000000240000042410000000a4800000804800000248000000524000024020002049200020424000524100000a48004884800424901005240424120284920205242524908124808a405209009240410a402050804810008500090004000000⟩,
    ⟨⟨25,31,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x8000000000000000000000001000000000000000000000040000000000000800000000000000000100000000000000004000000000000020000000000000000004 <<< 76)⟩,
    ⟨⟨15,42,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x20000000000000000000000000000000000000000000000000000002 <<< 104)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_808 : Covered 808 (rowMask 808) :=
  certifyPieces 808 [
    ⟨⟨5,35,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x948000000001000000202000000005200000000200000042400000029000000000000109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨10,31,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x1000000000200000010080000000040000040040000010000000000200001201000000010000000000009008000000400040040001008000002001201000001000002009000000040400001008000200000001 <<< 108)⟩,
    ⟨⟨11,38,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000⟩,
    ⟨⟨24,33,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x8 <<< 216)⟩,
    ⟨⟨12,66,0,⟨1,2,1,1,0,0,2,0,0⟩⟩, (0x2 <<< 92)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part17

section SourcePalette432Part18

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_809 : Covered 809 (rowMask 809) :=
  certifyPieces 809 [
    ⟨⟨11,31,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x12920000000024000004241000000084800000804800000a480000001040000240200020492000200200005241000002480048048000249010012404240202849202002421248081248080404209008240400a002010004810000100010000000000⟩,
    ⟨⟨6,35,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x20000000000000000000000000420000000000000100000000400000000000004800000080000080000024000000100010000005000000000400000a0000000210000100000240800040008000000000000000⟩,
    ⟨⟨7,39,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x4000000000000000000000000000000000000000000000000000000400100000000000000000000000004 <<< 116)⟩,
    ⟨⟨11,39,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x10000000000000000000000000000000080000000000⟩,
    ⟨⟨21,35,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x40000000000000000000000000000000000000000000000000000000000000000000000000400000000000000⟩,
    ⟨⟨16,24,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_817 : Covered 817 (rowMask 817) :=
  certifyPieces 817 [
    ⟨⟨3,37,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x10000000949000000001200000202080000005240000000240000042400000029200000001000109490001021200020208000252400204240024248081292020009014949010292120248421240052024048129201084901128202420024200008100000000⟩,
    ⟨⟨8,39,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x10000000000000000040000000010000000000000001000000000000000000000001000000000000040000001000000000001200000000000000009000000000000001000000000000000000000000000000000000008000⟩,
    ⟨⟨16,40,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x200000000000000000000008 <<< 432)⟩,
    ⟨⟨22,34,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x4 <<< 188)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_818 : Covered 818 (rowMask 818) :=
  certifyPieces 818 [
    ⟨⟨4,37,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x2000000129200000000240000000410000000a4800000004800000848000000524000000020002109200020424000004100004a48004084800084901025240400120210920205242004908424800a4000090212400100002250804840008000010000000000⟩,
    ⟨⟨8,40,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x20000000000000000080000000020000000000000002000000004000000000000002000000000000080000002000000000002400000400000000012000010000000012000080004000400000000010000100080000000000⟩,
    ⟨⟨23,34,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x400000000000000000000000000000000000000000000000000000000000000000010000000000000000000040000000000000000008000000000040000000000800040000000000002000000000000000400000000000000⟩,
    ⟨⟨11,37,1,⟨2,2,2,2,0,0,0,2,2⟩⟩, (0x400000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000008 <<< 120)⟩,
    ⟨⟨7,33,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_849 : Covered 849 (rowMask 849) :=
  certifyPieces 849 [
    ⟨⟨7,40,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x2010000000949000000000200000012080000005240000040240000052400000009200001001000009410001021200001208000242000244240005248081282001209000148010212109240021040452005048001201000801128000000000000000000008000⟩,
    ⟨⟨5,36,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1000000200000000000000000000000000000000000020000000000000100080000000000020000000010000000000020000000010020000014800000080020000400200000020000128000084100000002420024200008100000000⟩,
    ⟨⟨10,32,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x200000000000000000000000000000000400000000000000000000000000000001000000000008 <<< 216)⟩,
    ⟨⟨13,64,0,⟨1,2,1,1,0,0,2,0,0⟩⟩, (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000002 <<< 92)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_850 : Covered 850 (rowMask 850) :=
  certifyPieces 850 [
    ⟨⟨7,41,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x402000000129200000000040000002410000000a4800000804800000a480000001240000200200001482000204240000241000048400048848000a4901025040024120004900204242124800520808a4012090082404000402250000010000100080000000000⟩,
    ⟨⟨12,40,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x2000000000000000000000000000000000000000000040000000400000000100000000000010000000020000000000040000000020040000009002000100040000000000000040000200000102000000004040008400000000000000⟩,
    ⟨⟨24,33,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x4000000000000000000000000000000000000000000000000002000000000000000400000000008000000000000000000000000000200000000000000008004000000000000100000080000000008 <<< 80)⟩,
    ⟨⟨6,36,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x800000000000010000000000⟩,
    ⟨⟨26,32,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x10000000000000000000000000000000000000000000000004000000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part18

section SourcePalette432Part19

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_852 : Covered 852 (rowMask 852) :=
  certifyPieces 852 [
    ⟨⟨4,37,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x200000002010000000941000000000200000212080000005040000000040000052000000028200000201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨11,32,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x80000000010000000000000000002000000402000000004000000010000010000000000000000010000080000000020000402000000400000100000080000080000000080400002000020000400010000800000000004 <<< 80)⟩,
    ⟨⟨8,41,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x8000000000000000000000000000000000000000000000100000000000001 <<< 244)⟩,
    ⟨⟨24,33,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, (0x4 <<< 188)⟩,
    ⟨⟨16,52,0,⟨1,2,1,1,0,0,2,0,0⟩⟩, 0x200000000000000⟩,
    ⟨⟨14,27,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_853 : Covered 853 (rowMask 853) :=
  certifyPieces 853 [
    ⟨⟨4,37,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x40000000402000000128200000000040000042410000000a0800000000800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨24,34,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, 0x10000000002000000000000000000400000080400000000800000000000002000000000100000002000010000000004000080400000000000020002000000010000000010000000400804000000002000002000000000000000100000000000000⟩,
    ⟨⟨16,53,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000010080000000000000000000000000400000000000000⟩,
    ⟨⟨23,24,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x100000000000200000000000000000000000000001 <<< 128)⟩,
    ⟨⟨11,70,0,⟨1,2,0,2,0,0,2,0,0⟩⟩, (0x8 <<< 80)⟩,
    ⟨⟨8,106,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x8 <<< 340)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_857 : Covered 857 (rowMask 857) :=
  certifyPieces 857 [
    ⟨⟨3,38,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x1200000002010000000049000000001200000212080000001240000040240000012400000009200001201000100490001001200029208000012400240240021248080092021209014049010092129248401240412021048009200084001008202400000200008000008000⟩,
    ⟨⟨16,28,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x900000000000000000000000000004000000000000000040000000020000000000000001000000020000000000000200000004000004000001200000000000100000000000000020000040004000120001000100100000000004000000000000000⟩,
    ⟨⟨8,40,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x800000000000000000000004000000000000000000000000000000000000020000000000000000000000000000000080002 <<< 100)⟩,
    ⟨⟨15,46,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, 0x800000000000000000000000000000000000000000000000000020000000000000000⟩,
    ⟨⟨13,61,0,⟨1,0,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 76)⟩,
    ⟨⟨8,33,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x100000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_858 : Covered 858 (rowMask 858) :=
  certifyPieces 858 [
    ⟨⟨4,38,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x240000000402000000009200000000240000042410000000248000008048000002480000001240000240200020492000200240005241000002480048048004249010012404241202849202012425249081248082405209009240410a402010804810000500090004000000⟩,
    ⟨⟨8,40,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x120000000000000000000000000000800000000000000008000000000000000000000001000000004000000000000048000000800000800000240000000000000000040000000004000008000000000000000000024 <<< 100)⟩,
    ⟨⟨17,28,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000008000000000000000⟩,
    ⟨⟨15,46,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x1 <<< 276)⟩,
    ⟨⟨13,61,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, (0x4 <<< 76)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part19

section SourcePalette432Part20

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_894 : Covered 894 (rowMask 894) :=
  certifyPieces 894 [
    ⟨⟨4,38,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x20200000002010000000941000000000200000212080000005040000000040000052000000028200000201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨10,33,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1000000000000000000008000000001000000000000000000200000000200000000400000001000000000000000080000001000000000000002000000200000040000010000008000000000010000040000000002000040001000080000000000400000200000000000000⟩,
    ⟨⟨7,41,1,⟨2,2,2,2,0,1,1,1,1⟩⟩, (0x400000000000000000000000010000000000000000000000080000000000000400000000000000000010000000080000000080000000004 <<< 188)⟩,
    ⟨⟨19,36,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 200)⟩,
    ⟨⟨19,37,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_895 : Covered 895 (rowMask 895) :=
  certifyPieces 895 [
    ⟨⟨4,38,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x4040000000402000000128200000000040000042410000000a0800000000800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨7,42,1,⟨2,2,2,1,0,1,1,1,1⟩⟩, 0x2000000000000000000000000000002000000000000000000400000080000000000800000002000002000000000100000002000010000000004000080400000000000020002000000010000020010000000000804010000000000100000000000800000100000000000000⟩,
    ⟨⟨11,33,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x10000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000080000000000010000000000000000080000000000000080002 <<< 144)⟩,
    ⟨⟨17,38,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x4 <<< 200)⟩,
    ⟨⟨11,31,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x400000000000000⟩,
    ⟨⟨3,37,3,⟨0,2,2,1,1,0,2,1,2⟩⟩, (0x2 <<< 120)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_897 : Covered 897 (rowMask 897) :=
  certifyPieces 897 [
    ⟨⟨5,38,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x40000000021200000002010000000909000000001200000010080000004240000040240000050400000021200001201000109090000021200009008000242400044240005048081212021209010909000212109048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨27,31,0,⟨0,2,1,2,0,0,2,0,0⟩⟩, (0x40000000000000000000000000001000000000000000000000000008000000000000000400001000000020200000000000000000000200000080000000004040000080000000000000010020000008000000001 <<< 108)⟩,
    ⟨⟨7,35,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000200000020000000000000000000000010000020000000000000000000000000004000000200000000200000000000000⟩,
    ⟨⟨17,39,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x2000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200001000000000000000000000000008002 <<< 84)⟩,
    ⟨⟨20,38,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000⟩,
    ⟨⟨11,31,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_898 : Covered 898 (rowMask 898) :=
  certifyPieces 898 [
    ⟨⟨8,41,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000000004240000000400000000129200000000240000042410000000a4800000004800000a08000000520000004020002109200000404000424100004a480000840000a490002124040002029482000520242090842480020040080292000008400200004850008000000000000000⟩,
    ⟨⟨4,36,3,⟨1,0,2,1,1,0,2,2,2⟩⟩, 0x20000000000000000000000000000000000000000000080000000000000000000400002000000000000002002000010000000000000480080040000100000002010000010020004010000000000804010010000400102002000800000000500000000000000⟩,
    ⟨⟨18,39,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x400000000000000000000000000000000000000000000000000000000000000000040000040000000000000000040001000000000000000000000000005 <<< 100)⟩,
    ⟨⟨24,35,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000080002000000004000000000000000000000080004000000⟩,
    ⟨⟨27,31,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x10000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_902 : Covered 902 (rowMask 902) :=
  certifyPieces 902 [
    ⟨⟨2,40,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x240000000021200000002010000000149000000001200000212080000005240000040240000012400000029200001201000101490001021200029208000052400244240021248080292021209014149010292129248401240452021048029201084101028202400004200008100008000⟩,
    ⟨⟨9,34,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x800000000000000000000000000000000000000000000040000000000000000000000008000000000000000000000200000000000004000000000000000000800000000000000000000000000000100000000800100000000020000000000000000⟩,
    ⟨⟨13,31,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, (0x100000000000000000000000000002000000000400000000000000000000002 <<< 76)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_903 : Covered 903 (rowMask 903) :=
  certifyPieces 903 [
    ⟨⟨3,40,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x48000000004240000000402000000029200000000240000042410000000a4800000804800000248000000524000024020002049200020424000524100000a48004884800424901005240424120284920205242524908124808a405209009240410a402050804810008500090004000000⟩,
    ⟨⟨14,31,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x100000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000040000000000000800000200000000000000000000000000004000000000000020000000000020000004 <<< 76)⟩,
    ⟨⟨9,34,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x10000000000000000000000000000000000000000000000000000001 <<< 276)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part20

section SourcePalette432Part21

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_934 : Covered 934 (rowMask 934) :=
  certifyPieces 934 [
    ⟨⟨8,42,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x4240000000021200000002010000000949000000001200000210080000005200000040240000042400000028200001201000009490000021000009208000212400044040025248000290020209004949000080128240021240442025000108201080900028202020024200000000000000⟩,
    ⟨⟨5,38,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x2000000000000000000000000000000000001000000000000100000001000000020000000040000200200000000081000000000010000010210000000400000010000040021000004000100000400000000008100000000⟩,
    ⟨⟨17,39,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x40000000000000010000000000000000000000000000000000200000000000000000000000000000000000001000000000000000000000000000000000008000000000001000000000000000000000008000⟩,
    ⟨⟨15,31,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x2000000000000000002001008 <<< 216)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_935 : Covered 935 (rowMask 935) :=
  certifyPieces 935 [
    ⟨⟨8,43,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x848000000004240000000402000000129200000000240000042010000000a40000008048000008480000005040000240200001492000004200001241000042480008808004a490000520040412009492000100250480052480884042000290400102400050004040008500000000000000⟩,
    ⟨⟨6,38,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x4000000000000000000000000000000000002000000000000200000002000000000000000080000400400000000102000000000020000020420000000800000020000080002000000000200800800000000010000000000⟩,
    ⟨⟨30,31,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x40004000000000000000000000000000000400200000000000000400001000000000001000000000400800000000001 <<< 76)⟩,
    ⟨⟨17,39,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x80000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000002000000000000000080000000000⟩,
    ⟨⟨21,37,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x2 <<< 228)⟩,
    ⟨⟨16,27,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_946 : Covered 946 (rowMask 946) :=
  certifyPieces 946 [
    ⟨⟨1,42,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x400000004240000000021200000002010000000949000000001200000212080000005240000000240000052400000029200000201000109490001021200021208000252400204240025248081292020209014949010292121248421240052025048129201084901128202420024200008100000000⟩,
    ⟨⟨13,32,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x400000000000000000000000010000000000000000000000080000000000000400000000000000000010000000000000000080000000004 <<< 188)⟩,
    ⟨⟨5,38,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_947 : Covered 947 (rowMask 947) :=
  certifyPieces 947 [
    ⟨⟨0,43,0,⟨0,0,2,2,0,0,0,0,0⟩⟩, 0x80000000848000000004240000000402000000129200000000240000042410000000a4800000004800000a48000000524000004020002149200020424000424100004a480040848004a4901025240404120294920205242424908524800a4042090292404108402250804850008400090004000000⟩,
    ⟨⟨14,32,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x80000000000000000000000002000000000000000000000010000000000000080000000000000000002000000000000000010000000000800000000000000002000000000000000100000000000000⟩,
    ⟨⟨7,118,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, (0x1 <<< 172)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_978 : Covered 978 (rowMask 978) :=
  certifyPieces 978 [
    ⟨⟨5,39,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x400000000004240000000021000000000000000000948000000001000000202000000005200000000200000042400000029000000000000109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨14,32,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x400000000000000000000200000002000000000001000000000200000010000000000040000040040000010000000000200001201000000010000000000008008000000400040040001008000002001201000001000002009000000040400001008000200000001 <<< 108)⟩,
    ⟨⟨8,44,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200001000000000000000000000000000000000000000000000000000008 <<< 216)⟩,
    ⟨⟨17,30,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, (0x8 <<< 688)⟩,
    ⟨⟨14,29,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, (0x2 <<< 92)⟩,
    ⟨⟨17,27,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_979 : Covered 979 (rowMask 979) :=
  certifyPieces 979 [
    ⟨⟨15,32,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x80000000848000000000240000000400000000129200000000240000042400000000848000008048000002480000001040000240200020492000200200005041000002480048048000241010012404240202849202002401240081248080400209000240400a002010004010000100010000000000⟩,
    ⟨⟨6,39,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x8000000000000000000000400000000000000000000000000000000000000000000000020000000000000000800000000420000000000000100000000400000000000004800000080000080800024000000100010000005002000800400000a0000000210000100000240800840008000000000000000⟩,
    ⟨⟨3,39,2,⟨1,0,2,2,0,2,2,0,2⟩⟩, 0x2000000000000000000040000000000000000000000000000040000000000000040000080000000400000000000000400080004000000⟩,
    ⟨⟨7,122,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, (0x2000000000000000000000000000010000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000001 <<< 172)⟩,
    ⟨⟨6,41,2,⟨2,2,2,2,0,1,1,2,2⟩⟩, (0x1 <<< 220)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part21

section SourcePalette432Part22

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_981 : Covered 981 (rowMask 981) :=
  certifyPieces 981 [
    ⟨⟨4,40,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x40000000400400000004200000000020200000002010000000941000000000200000212080000005040000000040000052000000028200000201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨16,61,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x40000000001000000000000000000008000000001000000000000000000200000040000000000400000001000001000000000080000000000000000000000000040000000040000010000000000008000010008000000000000000040001 <<< 144)⟩,
    ⟨⟨21,34,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x200000000000000000000000000000000000000001000008000000002000000200000000000000001000000000000000000000000200002 <<< 180)⟩,
    ⟨⟨23,37,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x4000000000000000800000000004 <<< 80)⟩,
    ⟨⟨7,42,1,⟨2,2,2,2,0,0,0,2,2⟩⟩, (0x800000000000000004 <<< 220)⟩,
    ⟨⟨11,32,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, 0x200000000000000⟩,
    ⟨⟨14,30,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_982 : Covered 982 (rowMask 982) :=
  certifyPieces 982 [
    ⟨⟨4,40,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x8000000080080000000840000000004040000000402000000128200000000040000042410000000a0800000000800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨24,38,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x80000000002000000000000000000000000000002000000000000000000000000080000000000800000002000000000000000100000002000000000000004000080000000000000020000000000000000020010000000000804000000000000102000000000800000100000000000000⟩,
    ⟨⟨10,89,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, (0x1000000000000000000000000000040000000040000000000000000000000200000000000000000000001000000000000000040000000000000000201000000000000000000000040000001 <<< 172)⟩,
    ⟨⟨14,32,1,⟨1,1,2,2,0,1,2,1,1⟩⟩, (0x10000000000000000000000000080002 <<< 144)⟩,
    ⟨⟨9,97,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, (0x8000000000000000000000000000008 <<< 220)⟩,
    ⟨⟨11,33,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x400000000000000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part22

section SourcePalette432Part23

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_986 : Covered 986 (rowMask 986) :=
  certifyPieces 986 [
    ⟨⟨3,41,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x240000000400400000000240000000001200000002010000000049000000001200000212080000001240000040240000012400000009200001201000100490001001200029208000012400240240021248080092021209014049010092129248401240412021048009200084001008202400000200008000008000⟩,
    ⟨⟨9,44,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x40000000000200000000000000000009000000000000000000000000000000000000000000000400000000200000000000000090000000200000000000002400000040000000000012000000000008000002000000000000000400040000200010000001 <<< 104)⟩,
    ⟨⟨4,40,1,⟨1,1,2,1,0,1,2,1,2⟩⟩, 0x4000000000000000000000000000000000020000000000000100000000800000000020020000000000000000⟩,
    ⟨⟨28,33,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002 <<< 100)⟩,
    ⟨⟨9,94,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x1 <<< 272)⟩,
    ⟨⟨8,36,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x100000000⟩,
    ⟨⟨20,36,1,⟨2,0,1,2,0,1,2,1,2⟩⟩, (0x1 <<< 116)⟩,
    ⟨⟨26,33,2,⟨0,2,1,2,0,1,2,0,2⟩⟩, 0x4000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_987 : Covered 987 (rowMask 987) :=
  certifyPieces 987 [
    ⟨⟨2,40,2,⟨0,1,2,2,0,1,2,2,2⟩⟩, 0x4800000008008000000084800000000024000000040200000010920000000024000004241000000024800000004800000a480000001240000040200021492000200240004241000042480040048004a490102124040412029492020124242490852480024042090292404108402210804850000400090004000000⟩,
    ⟨⟨4,41,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x80000000000000000000000002000000000000000000000010000000000000080000000000000000002000000000000000010000000000800010000000000002000000000000000100000000000000⟩,
    ⟨⟨28,33,0,⟨1,2,0,2,0,0,2,0,0⟩⟩, 0x40000000000000000000200000000000000000000000000008000000000000000000000000040000000000000000000000040000000000000080000000000000000000400000000000000000400000000000000000000000000000000000040000000008000000000000000⟩,
    ⟨⟨9,94,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x8 <<< 372)⟩,
    ⟨⟨6,140,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x8 <<< 184)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1029 : Covered 1029 (rowMask 1029) :=
  certifyPieces 1029 [
    ⟨⟨5,41,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x4240000000400400000004040000000021200000002010000000909000000001200000010080000004240000040240000050400000021200001201000109090000021200009008000242400044240005048081212021209010909000212109048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨10,36,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x200000000000000000000000000000040000000000000000202000000001000000000000000002000000008000000000000000400001000000020200000010000000000000000000080000000004040010080020200001000010020000008000004000008002000000200000000000000⟩,
    ⟨⟨7,38,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, (0x2000000200000000000000000000000000000000000000000000000000000000000010002 <<< 92)⟩,
    ⟨⟨8,45,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x2 <<< 344)⟩,
    ⟨⟨25,37,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩,
    ⟨⟨9,36,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x8000000000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part23

section SourcePalette432Part24

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1030 : Covered 1030 (rowMask 1030) :=
  certifyPieces 1030 [
    ⟨⟨9,45,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x848000000080000000000848000000004240000000402000000129200000000240000002010000000a40000008048000008480000005040000240200001492000004200001241000042480008808004a480000520040412009412000100250480052480884042000290400102000050004040008500000000000000⟩,
    ⟨⟨3,41,1,⟨1,1,2,2,0,1,2,1,2⟩⟩, 0x800000000000000000000000000000000000000000000000000000000400000000000080000000000000020000000002000000000000200000002000400040000000000000400400000010100004000000020000020024002010800000000000090002004008402000800810000000080004000000⟩,
    ⟨⟨11,36,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000800004000000000000000200000000000000000002 <<< 104)⟩,
    ⟨⟨25,41,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x8000000000000000000000000000000000000000000000000000000001 <<< 172)⟩,
    ⟨⟨25,28,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, (0x2 <<< 300)⟩,
    ⟨⟨9,36,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x10000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1032 : Covered 1032 (rowMask 1032) :=
  certifyPieces 1032 [
    ⟨⟨3,42,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x200000000004240000000000400000004240000000021200000000010000000949000000001200000202080000005240000000240000042400000029200000001000109490001021200020208000252400204240024248081292020009014949010292120248421240052024048129201084901128202420024200008100000000⟩,
    ⟨⟨19,42,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x400000000000000000000000000000002000000000000000000000000000010000000000000000040000000000000000000000001200000000000000000000008000000000000000000001000000000001000000000000000009 <<< 228)⟩,
    ⟨⟨20,40,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x10000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000400001 <<< 168)⟩,
    ⟨⟨26,38,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x10000000000000000000000000000000002 <<< 296)⟩,
    ⟨⟨8,37,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1033 : Covered 1033 (rowMask 1033) :=
  certifyPieces 1033 [
    ⟨⟨4,42,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x40000000000848000000000080000000848000000004240000000002000000129200000000240000000410000000a4800000004800000848000000524000000020002109200020424000004100004a48004084800084901025240400120210920205242004908424800a4000090212400100002250804840008000010000000000⟩,
    ⟨⟨21,41,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x800000000000000000000000000000004000000000000000000000000000020000000000000000080000000020000000000000000400000004000000000000000000000000000080000000000000000000000000400000000010000000000800002000000004002000000000000000100080004000000⟩,
    ⟨⟨18,41,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x40000000000000000000000000000000000000000000000000000000000000000004200000000000000000000200000000000000000800000000004200000000000004000000000000840000000001 <<< 76)⟩,
    ⟨⟨9,103,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, (0x200000000000000000000001000000000000000000000000000000000200000000000000000000000000000001 <<< 172)⟩,
    ⟨⟨13,34,1,⟨0,2,2,1,0,1,2,2,1⟩⟩, (0x40000000000000000000001000000000000008 <<< 148)⟩,
    ⟨⟨2,43,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x40000000000000000000000000000000000000000000000000000000000000000000000000400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1069 : Covered 1069 (rowMask 1069) :=
  certifyPieces 1069 [
    ⟨⟨5,41,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1200000000004200000000000000000004240000000021000000000000000000948000000001000000202000000005200000000200000042400000029000000000000109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨12,44,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x40000000400400000000000000000000000000000000000000001000000000200000010080000000040000040040000010000000000200001001000000010000000200001008000000000040040001008000000001201000000000002009000000040000001008000200000001000000000000000000000008000⟩,
    ⟨⟨23,33,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x200000002010000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000008000000000400000000000000000000000000000001000000000008 <<< 216)⟩,
    ⟨⟨15,70,0,⟨1,2,1,1,0,0,2,0,0⟩⟩, (0x20000000000000000000000000000000000000000000000000000002 <<< 92)⟩,
    ⟨⟨15,44,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x4 <<< 188)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part24

section SourcePalette432Part25

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1070 : Covered 1070 (rowMask 1070) :=
  certifyPieces 1070 [
    ⟨⟨12,45,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x24000000000084800000008008000000084800000000020000000000000000012920000000004000000201000000024800000804800000a480000001040000200200001482000204240000241000048000008848000a490102500002412000490000424012480012080084012090082400000402210000010000000080000000000⟩,
    ⟨⟨6,41,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x40000000000000000000000000000002000000004000000008000000000000000000000000042000000000000200100000000000000000000024000400000000000000020040000021000020100200000840400020000000210000100000040804840008000010000000000⟩,
    ⟨⟨16,44,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x4020000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000010000000000000000000040000000000000000008002000000040000000000800040000000000002000000000000000500000000000000⟩,
    ⟨⟨7,44,1,⟨2,2,2,2,0,0,0,2,2⟩⟩, (0x400000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000040000000000800000000000000000000000000000000000000000010000000000000000000000008 <<< 120)⟩,
    ⟨⟨22,37,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x4000000000000000000000000000000000000000000004 <<< 132)⟩,
    ⟨⟨16,30,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1116 : Covered 1116 (rowMask 1116) :=
  certifyPieces 1116 [
    ⟨⟨5,42,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x200000000004200000000000000000004240000000021000000000000000000948000000001000000202000000005200000000200000042400000029000000000000109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨12,46,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x2000000001000000000000040000000400000000000000000000000000000002010000000001000000000200000010080000000000000000040000000000000000200001200000000010000000000008008000000000040040000000000000000201000001000000008000000040400000000000200000001 <<< 108)⟩,
    ⟨⟨30,35,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x400000000000000000000200000000000000000000000000000000000000000000000040000000000000010000000000000000001000000000000000200000000000000400000000000008000002000000000000000002000008000000000000008 <<< 156)⟩,
    ⟨⟨9,107,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x40000000000000000000000000000000000000000000000001000000000000000000001000000000001000000000000000001 <<< 228)⟩,
    ⟨⟨22,41,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x1 <<< 168)⟩,
    ⟨⟨14,32,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, (0x2 <<< 92)⟩,
    ⟨⟨17,30,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part25

section SourcePalette432Part26

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1117 : Covered 1117 (rowMask 1117) :=
  certifyPieces 1117 [
    ⟨⟨13,46,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x400000000200000000000848000000080000000000848000000004200000000402000000129200000000240000002010000000a400000000480000084000000050400002400000010820000042000010410000424000088080048080000520040402009412000100250400052080804040000280400102000050004040008500000000000000⟩,
    ⟨⟨3,42,2,⟨1,0,2,2,0,2,2,0,2⟩⟩, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000404000000000000000000000000020800000002000000000000204100002000000042000000000000400400002400100000000010020080020020002080800400020002080012004008400000800810000000090004000000⟩,
    ⟨⟨30,35,0,⟨0,2,1,2,0,0,2,0,0⟩⟩, (0x80000000000000000000040000000000000000000000000000000000000000000000008000000000000000000000000000000000200000000000000040000000000008080000000000001000000400000000000000040400001000000000000001 <<< 160)⟩,
    ⟨⟨6,42,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x20000000000000000000000000000000000800000000000000000002 <<< 104)⟩,
    ⟨⟨9,107,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000002 <<< 300)⟩,
    ⟨⟨8,139,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x1 <<< 172)⟩,
    ⟨⟨15,32,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, (0x2 <<< 108)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1119 : Covered 1119 (rowMask 1119) :=
  certifyPieces 1119 [
    ⟨⟨4,43,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x1000000000002000000001200000000004040000000000400000004200000000020200000002010000000941000000000200000212080000005040000000040000052000000028200000201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨8,46,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x2000000004000000000000400000000010000000000000000000000000000010000000000000000002000000402000000004000000010000010000000000800000010000080000000020000402000000000000100010000000080000100080000000004020000400000000800000000004 <<< 80)⟩,
    ⟨⟨20,31,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000800000000000000004 <<< 220)⟩,
    ⟨⟨12,46,1,⟨2,1,2,1,0,1,1,2,1⟩⟩, (0x200000000000001 <<< 144)⟩,
    ⟨⟨11,35,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, 0x200000000000000⟩,
    ⟨⟨14,33,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1120 : Covered 1120 (rowMask 1120) :=
  certifyPieces 1120 [
    ⟨⟨4,43,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x200000000000400000000240000000000808000000000080000000840000000004040000000402000000128200000000040000042410000000a0800000000800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨8,47,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x400000000800000000000080000000002000000000000000000000000000002000000000000000000400000080400000000800000002000002000000000100000002000010000000004000080400000000000020002000000010000020010000000000804010080000000102000000000800000100000000000000⟩,
    ⟨⟨31,34,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000100000000000000000800004 <<< 200)⟩,
    ⟨⟨30,36,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 144)⟩,
    ⟨⟨11,36,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x400000000000000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part26

section SourcePalette432Part27

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1122 : Covered 1122 (rowMask 1122) :=
  certifyPieces 1122 [
    ⟨⟨5,43,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x9000000000002000000001000000000004240000000400400000004040000000021200000002010000000909000000001200000010080000004240000040240000050400000021200001201000109090000021200009008000242400044240005048081212021209010909000212109048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨14,35,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x200000000000000000000000000000000200000000000000000000000000000040000000000000000202000000000000000000000000002000000008000000000000000400001000000020200000010000200000000200000080000000004040010000000200001000000000000000000004001008002000000000008000000000⟩,
    ⟨⟨10,38,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x1000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000080000000000000010020000008 <<< 144)⟩,
    ⟨⟨7,40,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x20000000000000000000000000000000000200000000200000000000000⟩,
    ⟨⟨11,36,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1123 : Covered 1123 (rowMask 1123) :=
  certifyPieces 1123 [
    ⟨⟨15,35,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x1200000000000400000000240000000000840000000000080000000848000000000240000000400000000129200000000240000042400000000048000008048000002480000001040000240200020492000200200005041000002480048048000241010012404240202849202002401240081248080400209000240400a002010004010000100010000000000⟩,
    ⟨⟨4,43,1,⟨0,1,2,2,0,1,2,1,1⟩⟩, 0x80000000000000000000000000000040000000000020000000000000000000000000000100000008000000000000000080000000040000000000000010000000040400002000000480000008000008000002400000000001000000400200010040000080000000280000000400240000040008000080004000000⟩,
    ⟨⟨4,41,3,⟨1,0,2,1,1,0,2,2,2⟩⟩, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000040080000000000010000000000000040080000000000050000000000100000000800800000400000000000000⟩,
    ⟨⟨10,38,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000001 <<< 148)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1124 : Covered 1124 (rowMask 1124) :=
  certifyPieces 1124 [
    ⟨⟨3,44,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x49000000000002000000001200000000000240000000400400000000240000000001200000002010000000049000000001200000212080000001240000040240000012400000009200001201000100490001001200029208000012400240240021248080092021209014049010092129248401240412021048009200084001008202400000200008000008000⟩,
    ⟨⟨10,38,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x4000000000000000000004000000000020000000000000000000900000000000000000000000000004000000000000000040000000020000000000000001000000020000000000000200000004000004000001200000000000100000200000000020000040004000120001000100100000020024000000100000000⟩,
    ⟨⟨15,35,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x800000000000000000000004000000000000000000000000000000080000000000000000000000000000000000000000002 <<< 100)⟩,
    ⟨⟨32,34,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x8 <<< 116)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1125 : Covered 1125 (rowMask 1125) :=
  certifyPieces 1125 [
    ⟨⟨4,44,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x9200000000000400000000240000000000048000000080080000000048000000000240000000402000000009200000000240000042410000000248000008048000002480000001240000240200020492000200240005241000002480048048004249010012404241202849202012425249081248082405209009240410a402010804810000500090004000000⟩,
    ⟨⟨11,38,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x8000000000000000000008000000000040000000000000000001200000000000000000000000000008000000000000000080000000040000000000000000000000040000000000000400000008000008000002400000000000000000400000000040000080000000200000000000200000040008000000000000000⟩,
    ⟨⟨32,35,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x1000000000000000000000008000000000000000000000000000000100000000000000000000000000000000000000000004 <<< 100)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1173 : Covered 1173 (rowMask 1173) :=
  certifyPieces 1173 [
    ⟨⟨3,45,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x149000000000002000000000200000000004240000000000400000004240000000021200000000010000000949000000001200000202080000005240000000240000042400000029200000001000109490001021200020208000252400204240024248081292020009014949010292120248421240052024048129201084901128202420024200008100000000⟩,
    ⟨⟨13,46,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x1000000000000000000000400000000000000000000000000000000000000000000000000000000000010000000000000000040000000010000000000000001000000000000000000000001000000000000040000001000000000001200000000000000008000000000000001000000000000000000000000000000000000008000⟩,
    ⟨⟨16,45,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x20000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000004 <<< 188)⟩,
    ⟨⟨16,73,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x1 <<< 228)⟩,
    ⟨⟨13,78,0,⟨2,1,1,2,0,0,2,0,0⟩⟩, (0x8 <<< 432)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1174 : Covered 1174 (rowMask 1174) :=
  certifyPieces 1174 [
    ⟨⟨13,47,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x2920000000000000000000024000000000084800000008008000000084800000000020000000000000000012920000000004000000201000000024800000804800000a480000001040000200200001482000204240000241000048000008848000a090102500002412000490000424010480012080084012090082400000402210000010000000080000000000⟩,
    ⟨⟨9,47,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x4000000000000000000000000000000000000000000000000000040400000004000000000000000000002000000404000000008000000000000000000000000042000000400000200100000000000040000000024800000000000000000024040000029002000100242010840400020040000210000008000000004840008000000000000000⟩,
    ⟨⟨17,46,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000800000000000004102000000000000000100000004000000⟩,
    ⟨⟨2,46,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x400000040000000000000000000000020000000000000000000000000000000000000040800000000400010000000000⟩,
    ⟨⟨3,44,2,⟨2,1,2,1,0,1,2,1,2⟩⟩, (0x1 <<< 436)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part27

section SourcePalette432Part28

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1213 : Covered 1213 (rowMask 1213) :=
  certifyPieces 1213 [
    ⟨⟨8,48,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x200000000000149000000000002000000001200000000004240000000400400000004240000000001000000000010000000949000000000200000012080000005240000040240000052400000009200001001000009410001021200001208000242000244240005248081280001209000148010212109240021040052005048001201000801128000000000000000000008000⟩,
    ⟨⟨5,44,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x20000000000000000000000000000001000000200000000000000000000000000000000000020000000000000100080000000000020000000010000000000020000000010020000014800000080020000400200000020000128000084100000002420024200008100000000⟩,
    ⟨⟨12,39,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x200000002000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000008000000000000000000000000000002000000000001000000000008 <<< 216)⟩,
    ⟨⟨9,121,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, (0x4000000000000000000000000000000000000000000000000004 <<< 188)⟩,
    ⟨⟨30,39,0,⟨1,1,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 92)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1214 : Covered 1214 (rowMask 1214) :=
  certifyPieces 1214 [
    ⟨⟨8,49,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x40000000000029200000000000400000000240000000000848000000080080000000848000000000200000000002000000129200000000040000002410000000a4800000804800000a480000001240000200200001482000204240000241000048400048848000a4901025000024120004900204242124800520800a4012090082404000402250000010000100080000000000⟩,
    ⟨⟨3,44,2,⟨1,0,2,2,0,2,2,0,2⟩⟩, 0x4000000000000000000002000000400000000000000000000000000000000000000000000400000200100000000000040000000020000000000040000000020040000028000000100040000800400000040000010000108000000804800000400010004000000⟩,
    ⟨⟨23,39,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x404000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000100000000008000000000000000000000000000010020000000000100000000000000002 <<< 152)⟩,
    ⟨⟨6,44,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x40008000000000000000⟩,
    ⟨⟨30,36,1,⟨0,2,0,2,0,1,2,2,2⟩⟩, (0x40000000000000000000000000000008 <<< 188)⟩,
    ⟨⟨11,38,2,⟨2,2,2,1,1,2,2,2,0⟩⟩, (0x2 <<< 120)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1216 : Covered 1216 (rowMask 1216) :=
  certifyPieces 1216 [
    ⟨⟨4,45,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x2000000000200000000000141000000000002000000001200000000004040000000000400000004200000000020200000002010000000941000000000200000212080000005040000000040000052000000028200000201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨9,49,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x8000000000000000000000000000000000200000000400000000000040000000000000000000000000000008000000001000000000000000000200000040200000000000000001000000000000000080000001000008000000000000040200000040000000001008000000000010008000000200000000040001 <<< 144)⟩,
    ⟨⟨31,37,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x10000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000020000000000000000000100000000000080000000000000000000020000000000000800000000004 <<< 80)⟩,
    ⟨⟨29,39,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000008000⟩,
    ⟨⟨11,37,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, 0x200000000000000⟩,
    ⟨⟨10,40,2,⟨1,2,2,1,1,2,2,2,0⟩⟩, (0x4 <<< 188)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part28

section SourcePalette432Part29

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1217 : Covered 1217 (rowMask 1217) :=
  certifyPieces 1217 [
    ⟨⟨4,45,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x400000000040000000000028200000000000400000000240000000000808000000000080000000840000000004040000000402000000128200000000040000042410000000a0800000000800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨31,37,0,⟨0,2,1,2,0,0,2,0,0⟩⟩, (0x100000000000000000000000000000000004000000008000000000000800000000020000000000000000000100000000020000000000000000004000000000000000008000000000000000000000001000000000000000000000040000004000000000000200000100000100000200000000004000040000000000001000000000008 <<< 80)⟩,
    ⟨⟨8,48,1,⟨2,2,2,1,0,1,1,1,2⟩⟩, (0x80400000000000000002000000000000000000000002000010000000000000080000000000000000002000000000000000010000000000000010080000000002 <<< 120)⟩,
    ⟨⟨29,40,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, (0x2000000000000000000000000000000000000000000000080000000000000000000000000000080000000000000000002 <<< 144)⟩,
    ⟨⟨3,44,3,⟨0,2,2,1,1,0,2,1,2⟩⟩, 0x800000000000000000000000000000000100000000000000⟩,
    ⟨⟨11,38,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x400000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1266 : Covered 1266 (rowMask 1266) :=
  certifyPieces 1266 [
    ⟨⟨4,46,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x2000000000200000000000141000000000002000000001200000000004040000000000400000004200000000020200000002010000000941000000000200000212080000005040000000040000052000000028200000201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨23,32,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x10000000000000000000000008000000000000000000000000000000000200000000000000000000040000000000000000000000000000008000000001000000000000000000200000040200000000400000000000001000000000080000001000008000000002000000200000000000010001000000000000000008000000200002000040001 <<< 144)⟩,
    ⟨⟨16,47,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x4000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000400000000000000000000000000000000100000000000004000000000000000800000000004 <<< 80)⟩,
    ⟨⟨12,47,1,⟨2,2,2,2,0,0,0,2,2⟩⟩, (0x4000000000000800000000000000004 <<< 220)⟩,
    ⟨⟨13,97,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x8 <<< 264)⟩,
    ⟨⟨11,38,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, 0x200000000000000⟩,
    ⟨⟨14,36,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1267 : Covered 1267 (rowMask 1267) :=
  certifyPieces 1267 [
    ⟨⟨4,46,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x400000000040000000000028200000000000400000000240000000000808000000000080000000840000000004040000000402000000128200000000040000042410000000a0800000000800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨8,50,1,⟨2,2,2,1,0,1,1,1,1⟩⟩, 0x20000000000000000000000000000000000000000000000000000000000400000000800000000000000000000002000000000000000000000000000002000000000000000000400000080000000000800000002000002000000000100000002000010000000004000080400000000000020002000000010000020000000000000804010000000000100000000000800000100000000000000⟩,
    ⟨⟨24,32,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, (0x10000000000000000000000000000000000000000000000000000000080000000000000000000000000000010000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000400000000080002000002 <<< 120)⟩,
    ⟨⟨8,50,1,⟨2,1,2,1,0,1,1,2,1⟩⟩, 0x80000000000000000000000000000080000000000000000000000000000000000000000400000000000000⟩,
    ⟨⟨15,79,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, (0x1 <<< 292)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part29

section SourcePalette432Part30

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1269 : Covered 1269 (rowMask 1269) :=
  certifyPieces 1269 [
    ⟨⟨5,46,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x40000000000012000000000200000000000109000000000002000000001000000000004240000000400400000004040000000021200000002010000000909000000001200000010080000004240000040240000050400000021200001201000109090000021200009008000242400044240005048081212021209010909000212109048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨8,48,1,⟨2,2,2,2,0,0,0,2,2⟩⟩, (0x40000000000000000000000200000000000000000000000000000000200000000000000000000000000000040000000000000000002000000001000000000000000002000000000000000000000000400001000000000200000000000200000000000000080000000000040010000000000000000010000000000000000001 <<< 108)⟩,
    ⟨⟨7,43,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x200000000000000000000000000000000000000000000000000000000000000000020000000000000000000020000000000000000004000000000020000000000000020000000000004000000200000000200000000000000⟩,
    ⟨⟨21,46,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x8000000000000000000000000000000000000010000000000000000000000000000000000000000000200001000000000000000000000000008002 <<< 84)⟩,
    ⟨⟨13,48,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x200000000000000000000000000000000000000000000000008 <<< 144)⟩,
    ⟨⟨8,140,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x8 <<< 244)⟩,
    ⟨⟨9,41,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x8000000000⟩,
    ⟨⟨11,39,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1270 : Covered 1270 (rowMask 1270) :=
  certifyPieces 1270 [
    ⟨⟨22,46,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x8000000000002400000000040000000000029000000000000000000000200000000000848000000080000000000808000000004200000000400000000121200000000240000000010000000a400000000080000084000000050400002000000010020000040000010400000024000088000048080000520040402008412000000250400052080804040000280400102000050004040008500000000000000⟩,
    ⟨⟨13,49,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x2000000000004000000000400000000000000000000000800000000400000000000400000000020000000080000000000000000424000000000000000080000000020800000002000000402000204900000002000042000000080800000080000410100004000000021000000424000010800000080002000010004000000000000800000000080004000000⟩,
    ⟨⟨32,38,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x40000000000000000000000000000000000000000000000000000000000000040000200000000000000000008000010000208000040002000008000000000840020000001 <<< 76)⟩,
    ⟨⟨4,46,1,⟨0,1,2,1,0,1,2,1,2⟩⟩, (0x80000000000000000000000000000000000000000000000000400000010000000000000000000000000000002010000000000000000000000000000010010002 <<< 144)⟩,
    ⟨⟨4,46,1,⟨0,1,2,2,0,1,2,1,1⟩⟩, (0x400000000000000000002 <<< 324)⟩,
    ⟨⟨9,41,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x2000000000000000000000400000000000000000000000000000020000000000000000000000000000000000002000800000000000010000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1314 : Covered 1314 (rowMask 1314) :=
  certifyPieces 1314 [
    ⟨⟨9,50,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x240000000000012000000000200000000000149000000000002000000001000000000004240000000400000000004240000000021200000002010000000949000000001200000010080000005200000040240000042400000028200001201000009490000021000009208000212400044040025240000290020209004909000080128240021240442025000108201080900028202020024200000000000000⟩,
    ⟨⟨11,41,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x200000000000000000000000400000000000000000000000000000000000000000000000000000000202000000000040000000000000010000000000000000000000100000001000000020000000000000200200000008080002001000010040010012001000400000000000048001000004001000000400000000008000000000⟩,
    ⟨⟨5,46,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1000000000000000000000000000000000000040000000000000000001000000000000000000200000000000000010000000020000000000100000000000000000100000000⟩,
    ⟨⟨25,38,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x200000000000000000000000000000000000000000000000000000000008 <<< 216)⟩,
    ⟨⟨17,34,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part30

section SourcePalette432Part31

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1315 : Covered 1315 (rowMask 1315) :=
  certifyPieces 1315 [
    ⟨⟨9,51,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x48000000000002400000000040000000000029200000000000400000000200000000000848000000080000000000848000000004240000000402000000129200000000240000002010000000a40000008048000008480000005040000240200001492000004200001241000042480008808004a480000520040412009412000100250480052480884042000290400102000050004040008500000000000000⟩,
    ⟨⟨12,41,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x400000000000000000000000800000000000000000000000000000000000000000000000000000000404000000000080000000000000020000000000000000000000200000002000000040000000000000400400000010100004002000020080020024002000800000000000090002004008002000000810000000010000000000⟩,
    ⟨⟨6,46,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x20000000000000000000000000000000000000800000000000000000020000000000000000004000000000000000200000000000000000002008 <<< 92)⟩,
    ⟨⟨16,49,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x10000000000000000000000000000000000000000000080004000000⟩,
    ⟨⟨10,131,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x40000000000000000000000000000000000000000000000000000000000000000000001 <<< 172)⟩,
    ⟨⟨24,43,1,⟨2,2,2,2,0,1,0,2,2⟩⟩, (0x4 <<< 116)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1366 : Covered 1366 (rowMask 1366) :=
  certifyPieces 1366 [
    ⟨⟨5,47,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x240000000000010000000000000000000000148000000000000000000000200000000004200000000000000000004240000000021000000000000000000948000000001000000202000000005200000000200000042400000029000000000000109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨9,52,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x40000000000000000000000002000000000200000000000001000000000002000000001000000000000000000000400400000000000000000000200000002010000000001000000000200000010000000000040000040040000010000000000200000201000000000000000200009008000000400040040001000000002001201000001000000009008000040000000008000000000001 <<< 108)⟩,
    ⟨⟨30,43,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, (0x400000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000010000000000100000000000000000000000000000000000080000000000000000000000020000000000004000010000002 <<< 140)⟩,
    ⟨⟨14,37,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, (0x2 <<< 92)⟩,
    ⟨⟨17,35,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part31

section SourcePalette432Part32

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1367 : Covered 1367 (rowMask 1367) :=
  certifyPieces 1367 [
    ⟨⟨30,44,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, 0x80000000000480000000000024000000000400000000000212000000000004000000002400000000000480000000800800000000480000000040400000004000000000092000000002400000024100000002480000080400000024800000010400002402000204920002002000010410000024000480400002410100124042400020492020004012400802400804002010002404002002010004010000100000000000000⟩,
    ⟨⟨6,47,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x800000000000000000000000000000000080000000000000000000080000000000020000000000000000012000000000000000000000000000080000000000000000800000000420000000000000100000000400000000000004800000080000080800024000000100010000005202000800400000a0000080210000100000240800840008000010000000000⟩,
    ⟨⟨11,42,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x20000000000000000000000000400000000000000000000080000000000000000000000000000000000000000400042000000000800000080040000000000000002008000000000000010010080000040000080000000000000000000000000080000000000⟩,
    ⟨⟨13,50,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x400000000000000000000000000084 <<< 116)⟩,
    ⟨⟨10,124,0,⟨0,1,1,2,0,0,2,0,0⟩⟩, (0x1 <<< 172)⟩,
    ⟨⟨4,47,1,⟨1,1,2,2,0,1,2,0,2⟩⟩, 0x400000000000000⟩,
    ⟨⟨16,36,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1369 : Covered 1369 (rowMask 1369) :=
  certifyPieces 1369 [
    ⟨⟨4,48,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x400000000000040000000000200000000000002000000000200000000000141000000000002000000001200000000004040000000000400000004200000000020200000002010000000941000000000200000212080000005040000000040000052000000028200000201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨12,42,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x400000000000100000000000000000000000080000000000000000000000000000000002000000004000000000000400000000000000000000000000000080000000010000000000000000002000000402000000004000000010000010000000000000000010000080000000020000402000000400000000000080000080000000080400002000020000400010000800000000004 <<< 80)⟩,
    ⟨⟨31,44,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000001000100000000000001 <<< 244)⟩,
    ⟨⟨13,51,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x4 <<< 188)⟩,
    ⟨⟨27,44,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000⟩,
    ⟨⟨35,39,0,⟨0,1,1,1,0,0,2,0,0⟩⟩, 0x200000000000000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part32

section SourcePalette432Part33

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1370 : Covered 1370 (rowMask 1370) :=
  certifyPieces 1370 [
    ⟨⟨4,48,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x80000000000008000000000040000000000000400000000040000000000028200000000000400000000240000000000808000000000080000000840000000004040000000402000000128200000000040000042410000000a0800000000800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨35,39,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x80000000000020000000000000000000000010000000000000000000000000000000000400000000800000000000080000000002000000000000000000010000000000000000000000000000400000080400000000800000002000002000000000000000002000010000000004000000400000000000000000010000010000000010080000400004010080000000100000000000000000400000000000000⟩,
    ⟨⟨14,51,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000080000020000000000000000000000000000000800000000000000002000000000000000100000000000000⟩,
    ⟨⟨36,36,0,⟨0,2,1,2,0,0,2,0,0⟩⟩, (0x1000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000008 <<< 80)⟩,
    ⟨⟨30,44,1,⟨1,0,1,2,0,1,2,1,1⟩⟩, (0x2000000000000000000000000000000000000002 <<< 144)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1425 : Covered 1425 (rowMask 1425) :=
  certifyPieces 1425 [
    ⟨⟨5,49,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x2400000000000040000000000040000000000012000000000200000000000109000000000002000000001000000000004240000000400400000004040000000021200000002010000000909000000001200000010080000004240000040240000050400000021200001201000109090000021200009008000242400044240005048081212021209010909000212109048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨9,52,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x200000000000000000000000000000000000040000000000000000000000200000000000000000000000000000000200000000000000000000000000000040000000000000000202000000000000000000000000002000000008000000000000000400000000000020000000010000000000020200000080000000000000000080000200001000010020000008 <<< 144)⟩,
    ⟨⟨7,46,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x1000000000000000000000200000000000000000000000004000010000020000000000000000000000000004001000200000000200000000000000⟩,
    ⟨⟨21,36,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, (0x1000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000040000000000000000000000000000000000000000008 <<< 96)⟩,
    ⟨⟨33,42,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x2 <<< 84)⟩,
    ⟨⟨9,44,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x8000000000⟩,
    ⟨⟨11,42,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part33

section SourcePalette432Part34

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1426 : Covered 1426 (rowMask 1426) :=
  certifyPieces 1426 [
    ⟨⟨9,53,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x48000000000000800000000004800000000000240000000004000000000002820000000000040000000024000000000084800000008008000000084800000000424000000040200000002820000000024000004241000000084800000804000000a48000000524000024020002049200000420000520000004a48000804800484101025240004000214120005240104108020008a4052080010004102000000000840000100080004000000⟩,
    ⟨⟨3,49,1,⟨1,1,2,2,0,1,2,1,2⟩⟩, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000080000000000000000000000000000000000002000400000010000000000400000002080000000040012008000020000242080010480000000010082400008402000800010000400000000000000⟩,
    ⟨⟨34,42,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x1000000000000000000000000000002000000000000000000000000000000000000000010000000000000000400000000000008000000000000000000000000000000000000000040000000000000200000000000050004000008000000000000000⟩,
    ⟨⟨22,36,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x800000000000000000000000000000000000000002 <<< 104)⟩,
    ⟨⟨4,49,1,⟨0,1,2,1,0,1,2,1,2⟩⟩, (0x2 <<< 300)⟩,
    ⟨⟨9,44,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x10000000000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part34

section SourcePalette432Part35

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1473 : Covered 1473 (rowMask 1473) :=
  certifyPieces 1473 [
    ⟨⟨5,49,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x200000000000002000000000000000000000000240000000000010000000000000000000000148000000000000000000000200000000004200000000000000000004240000000021000000000000000000948000000001000000202000000005200000000200000042400000029000000000000109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨14,53,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x40000000000000000000000002000000000200000000000001000000000002000000001000000000000000000000400400000000000000000000200000002010000000001000000000200000000000000000000000040040000010000000000200000201000000000000000200009008000000400040040000000000000001201000001000000001008000040000000008000000000001 <<< 108)⟩,
    ⟨⟨22,53,0,⟨2,2,0,2,0,0,2,0,0⟩⟩, (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000010000000000040000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000001 <<< 168)⟩,
    ⟨⟨29,46,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x10000000000100000000000000000000000000000000000000000000000000000000000000080000000004000000000002 <<< 140)⟩,
    ⟨⟨14,39,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, (0x2 <<< 92)⟩,
    ⟨⟨17,37,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩,
    ⟨⟨20,37,2,⟨1,2,2,1,1,2,2,2,1⟩⟩, (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000008 <<< 336)⟩,
    ⟨⟨34,39,1,⟨0,2,0,2,0,0,2,2,2⟩⟩, (0x2000000000000000002 <<< 240)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part35

section SourcePalette432Part36

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1474 : Covered 1474 (rowMask 1474) :=
  certifyPieces 1474 [
    ⟨⟨3,49,2,⟨1,0,2,2,0,2,2,0,2⟩⟩, 0x400000000000004000000000000000000000000480000000000020000000000400000000000090000000000000000000002400000000000400000000000000000000480000000002000000004000000000090000000002000000424000000002400000000400000024800000012000000400000204900002002000042400000024000400400042480100120040410028490020120242480812400024042080092004108400010804810000400090004000000⟩,
    ⟨⟨31,45,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, (0x8000000000000800000000000000000000000040000000000000000000002020000000000040000000000000000000080800000000008000000080000000000404000000000200000010020000000000000000000000000080800000000800000800000000404000000020000000000000004000000100004808000080800080000000000000000010020000000000100000800000000102000000000022 <<< 104)⟩,
    ⟨⟨30,46,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x800000000000000000000000000000000000000000200000000000400000000000000000000000000000000000000000000000002000000010020000040000010000000000000080000000000000400000002000000000000010000040000800000000000400002000040000040008100000000000000⟩,
    ⟨⟨13,53,1,⟨2,2,2,1,0,1,0,1,1⟩⟩, (0x8000000000000000000000000000000000000000000000000000000000000000000000000000200000200000000000000000000000000000001 <<< 172)⟩,
    ⟨⟨11,43,1,⟨0,0,2,2,0,0,2,2,2⟩⟩, (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000004 <<< 240)⟩,
    ⟨⟨6,49,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x40000000000000008 <<< 184)⟩,
    ⟨⟨7,51,2,⟨2,2,2,2,0,2,1,2,2⟩⟩, (0x1 <<< 340)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part36

section SourcePalette432Part37

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1528 : Covered 1528 (rowMask 1528) :=
  certifyPieces 1528 [
    ⟨⟨5,50,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x200000000000002000000000000000000000000240000000000010000000000000000000000148000000000000000000000200000000004200000000000000000004240000000021000000000000000000948000000001000000202000000005200000000200000042400000029000000000000109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨27,41,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x2000000000000000000000000004000000000000400000000000000000000000020000000002000000000000010000000000000000000010000000000000400000004004000000000000000000000000000020100000000010000000002000000100000000000400000400000000000000000002000012010000000100000000000080080000000000000000010080000020010000000010000020090000000000000000080002 <<< 140)⟩,
    ⟨⟨26,48,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x80000000000000000040000010000000000000000000000000000000000200001000000000000040040000000000000000201000000000000000000000040000001000000000000001000000000000000000000008000⟩,
    ⟨⟨9,55,1,⟨2,1,2,1,0,1,1,1,1⟩⟩, (0x2000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008 <<< 216)⟩,
    ⟨⟨24,50,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x4 <<< 188)⟩,
    ⟨⟨14,40,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, (0x2 <<< 92)⟩,
    ⟨⟨21,49,1,⟨2,2,2,2,0,0,1,2,2⟩⟩, (0x4 <<< 392)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part37

section SourcePalette432Part38

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1529 : Covered 1529 (rowMask 1529) :=
  certifyPieces 1529 [
    ⟨⟨6,50,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x40000000000000400000000000000000000000048000000000002000000000000000000000029000000000000000000000040000000000840000000000000000000848000000004200000000000000000129000000000200000000400000000a4000000004000000848000000520000000000002109000020420000004000004a40004084000084801025200400100210900205202004808424000a4000080212000100000250804840008000010000000000⟩,
    ⟨⟨27,42,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, (0x400000000000000000000000000800000000000080000000000000000000000004000000000400000000000002000000000000000000002000000000000080000000800800000000000000000000000000004020000000002000000000400000020000000000080000080000000000000000000400002402000004020000000000010010000000000000000002010000004002000000402000004012000000000000000010000404 <<< 132)⟩,
    ⟨⟨26,48,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x100000000000000000080000020000000000000000000000000000000000400002000000000000000080000000000000000402000000000000000000010080000002000080000000402000000010000000080000000000⟩,
    ⟨⟨22,50,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x4000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000040000000000800000000000000000000000000008000000000040000000000000040000000000008 <<< 120)⟩,
    ⟨⟨25,50,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x80000040000000000000000000000000000000000000000800000000000000002000000000000000500000000000000⟩,
    ⟨⟨12,127,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x1 <<< 172)⟩,
    ⟨⟨16,39,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩,
    ⟨⟨8,53,1,⟨2,2,2,2,0,0,0,2,2⟩⟩, (0x1 <<< 220)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part38

section SourcePalette432Part39

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1531 : Covered 1531 (rowMask 1531) :=
  certifyPieces 1531 [
    ⟨⟨9,54,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x10000000000000200000000000200000000000002400000000000040000000000240000000000010000000000200000000000149000000000002000000001200000000004240000000400400000004240000000001000000000010000000949000000000200000012080000005240000040240000052400000009200001001000009410001021200001208000240000244240005248081280001209000148000212009240021040052005048001201000801108000000000000000000008000⟩,
    ⟨⟨22,51,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000001000000000000000000000000000000000000000000020000000000000000000000000000008000000012000000000000000000010020000000001000000100000000000400000000100000080100020002020024000000000000000⟩,
    ⟨⟨27,49,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x200000002000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000400000000000000000000000000000800000080000008000200000000000028000000000000000000000000008000000000⟩,
    ⟨⟨14,109,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x8000000000000000000000000000000000000000000000000000000001 <<< 256)⟩,
    ⟨⟨11,43,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, 0x200000000000000000000000000000000000000000000000000100000000000000020000000000000000000020000000002000000014000000000020000400000000020000000000004000000200000000200000000000000⟩,
    ⟨⟨13,42,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x400000000000100000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1532 : Covered 1532 (rowMask 1532) :=
  certifyPieces 1532 [
    ⟨⟨4,51,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x2000000000000040000000000040000000000000080000000000008000000000040000000000000400000000040000000000028200000000000400000000240000000000808000000000080000000840000000004040000000402000000128200000000040000042410000000a0800000000800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨9,55,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x4000000000000000000000000080000000000020000000000000000000000010000000000000000000000000000000000400000000800000000000080000000002000000000000000000010000000000000000000000000000400000080400000000800000002000002000000000000000002000000000000000000080400000080000000002010000010000020010080000000004010080002000000000000000000000100000000000000⟩,
    ⟨⟨23,51,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x2000000000000000000000000000000000000000000000000000000000000000000000000010000000004000000000000000000020000000000000000000000000000000800000000000000102000000000000000400000000000000⟩,
    ⟨⟨17,52,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x4000000000000000000000000000008 <<< 80)⟩,
    ⟨⟨28,40,1,⟨2,2,1,1,0,1,2,1,1⟩⟩, (0x1 <<< 488)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part39

section SourcePalette432Part40

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1536 : Covered 1536 (rowMask 1536) :=
  certifyPieces 1536 [
    ⟨⟨3,52,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x90000000000000200000000000200000000000002400000000000040000000000240000000000012000000000200000000000049000000000002000000001200000000000240000000400400000000240000000001200000002010000000049000000001200000212080000001240000040240000012400000009200001201000100490001001200029208000012400240240021248080092021209014049010092129248401240412021048009200084001008202400000200008000008000⟩,
    ⟨⟨15,42,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x4000000000000000000000000000000020000000000000000000900000000000000000000000000004000000000000000040000000020000000000000001000000020000000000000200000004000004000001200000000000100000000000000020000040004000120001000100100000020004000000000000000⟩,
    ⟨⟨35,43,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x100000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800020000000020000000000000000⟩,
    ⟨⟨31,47,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x400000000000000000000000000000000000002 <<< 248)⟩,
    ⟨⟨14,102,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x8 <<< 272)⟩,
    ⟨⟨8,47,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x100000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1537 : Covered 1537 (rowMask 1537) :=
  certifyPieces 1537 [
    ⟨⟨4,52,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x12000000000000040000000000040000000000000480000000000008000000000048000000000002400000000040000000000009200000000000400000000240000000000048000000080080000000048000000000240000000402000000009200000000240000042410000000248000008048000002480000001240000240200020492000200240005241000002480048048004249010012404241202849202012425249081248082405209009240410a402010804810000500090004000000⟩,
    ⟨⟨16,42,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x8000000000000000000000000000000040000000000000000001200000000000000000000000000008000000000000000080000000040000000000000000000000040000000000000400000008000008000002400000000000000000000000000040000080000000200000000000200000040008000000000000000⟩,
    ⟨⟨14,53,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, (0x200000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000080000000000000000000000000000001 <<< 276)⟩,
    ⟨⟨31,47,0,⟨0,2,1,2,0,0,2,0,0⟩⟩, (0x40000000000000000000000000000000000004 <<< 100)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part40

section SourcePalette432Part41

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1641 : Covered 1641 (rowMask 1641) :=
  certifyPieces 1641 [
    ⟨⟨5,52,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1080000000000000000000000000200000000000002000000000000000000000000240000000000010000000000000000000000148000000000000000000000200000000004200000000000000000004240000000021000000000000000000948000000001000000202000000005200000000200000042400000029000000000000109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨40,40,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x10000000000000200000000000000000000000000400000000000040000000000000000000000002000000000200000000000001000000000002000000001000000000000040000000400000000000000000000000000000000000000000001000000000200000000080000000040000040040000010000000000200001000000000000000000200001008000000000040040001008000000001201000000000000008000000040000001008000200000001000000000000000000000008000⟩,
    ⟨⟨8,55,1,⟨2,2,2,2,0,0,1,2,2⟩⟩, (0x400000000000000000000200000002000000000000000000000000000010000000000000000000000000000000000000000000201000000010000000000000000000000400000000000000000002000000000001000000000008 <<< 216)⟩,
    ⟨⟨17,55,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000004 <<< 188)⟩,
    ⟨⟨19,41,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x1 <<< 228)⟩,
    ⟨⟨21,64,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 240)⟩,
    ⟨⟨14,42,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, (0x2 <<< 92)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1642 : Covered 1642 (rowMask 1642) :=
  certifyPieces 1642 [
    ⟨⟨9,56,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x212000000000000040000000000040000000000000480000000000008000000000048000000000002400000000000000000000029200000000000400000000240000000000848000000000080000000808000000004240000000400000000129200000000240000042410000000a4800000004800000a08000000520000004020002109200000404000424000004a480000840000a090002124040002029482000520242090842400020040080212000008400200004850008000000000000000⟩,
    ⟨⟨18,55,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x400000000000000000000000000000000000000000000000000000000800000000000000000000000000000000020000000000000000000000000000000000000000000000000000004000000000400002000000000000000000000010000000000000080000040000000400000400000010000000010400010080804000000080400102000050000000000500000000000000⟩,
    ⟨⟨40,40,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000002002000000010000000000000080000000000000000010000000000000000000000000080002010000000000002000000000000000080000000000⟩,
    ⟨⟨6,52,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x400000000400100000000000000000020000000000000000000000000000000000000000800000000000010000000000⟩,
    ⟨⟨22,63,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000004000000000000000000000000004 <<< 132)⟩,
    ⟨⟨16,41,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩,
    ⟨⟨8,56,1,⟨2,2,2,1,0,0,0,2,2⟩⟩, (0x1 <<< 172)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part41

section SourcePalette432Part42

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1702 : Covered 1702 (rowMask 1702) :=
  certifyPieces 1702 [
    ⟨⟨4,54,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x200000000000000000000000001010000000000000200000000000200000000000000400000000000040000000000200000000000002000000000200000000000141000000000002000000001200000000004040000000000400000004200000000020200000002010000000941000000000200000212080000005040000000040000052000000028200000201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨14,56,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x2000000000000000000000000040000000000010000000000000000000000008000000000000000000000000000000000200000000400000000000040000000001000000000000000000008000000000000000000000000000200000040200000000400000000000001000000000000000001000000000000000000040200000040000000001008000008000010008040000000002000040001000000000000000000000000000000008000⟩,
    ⟨⟨10,58,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000010000000000000000800000000000080000000000000000000000000000000000000000000000000000000002 <<< 200)⟩,
    ⟨⟨36,45,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x200000000000000000001000000000000000000000000000000000000000000000008 <<< 124)⟩,
    ⟨⟨11,46,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, 0x200000000000000⟩,
    ⟨⟨13,45,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, (0x4 <<< 80)⟩,
    ⟨⟨10,49,2,⟨1,2,2,1,1,2,2,2,0⟩⟩, (0x4 <<< 188)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1703 : Covered 1703 (rowMask 1703) :=
  certifyPieces 1703 [
    ⟨⟨4,54,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x40000000000000000000000000202000000000000040000000000040000000000000080000000000008000000000040000000000000400000000040000000000028200000000000400000000240000000000808000000000080000000840000000004040000000402000000128200000000040000042410000000a0800000000800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨23,40,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x100000000000000000000000000000000000000004000000000000000000000000080000000000020000000000000000000000010000000000000000000000000000000000400000000000000000000080000000000000000000000000000010000000002000000000000000000400000080400000000800000000000002000000000100000002000010000000004000000400000000000020002000000000000000010000000400004000080002000002000000000000000100000000000000⟩,
    ⟨⟨14,57,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, (0x80000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000008000000000001000001000002000008000000000001 <<< 172)⟩,
    ⟨⟨36,45,0,⟨1,2,0,2,0,0,2,0,0⟩⟩, (0x1000000000008 <<< 80)⟩,
    ⟨⟨17,86,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x2 <<< 552)⟩,
    ⟨⟨12,130,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x8 <<< 188)⟩,
    ⟨⟨11,47,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x400000000000000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part42

section SourcePalette432Part43

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1818 : Covered 1818 (rowMask 1818) :=
  certifyPieces 1818 [
    ⟨⟨9,60,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x400000000000000200000000000000000000000001090000000000000200000000000200000000000002400000000000000000000000240000000000012000000000200000000000149000000000002000000001000000000004240000000400000000004240000000021200000002010000000949000000001200000010080000005200000040240000042400000028200001201000009490001021000009208000212400244040004240000290020209000909010080108240021040442004000108201080901028002020024000000000000000⟩,
    ⟨⟨5,55,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000202000000000000000000000000000000000001000000000000100000000000000020000000040000000200020000081000000000014040000210020000400200010020040021000004000100000400000200008100000000⟩,
    ⟨⟨16,46,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000040000000000000010000000000000000000000000000000000200000000000000000000000001008000000000000000000000000001008000000000001008 <<< 156)⟩,
    ⟨⟨14,58,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x2000000000000000002 <<< 240)⟩,
    ⟨⟨37,49,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x1 <<< 300)⟩,
    ⟨⟨14,45,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, (0x2 <<< 92)⟩,
    ⟨⟨17,43,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1819 : Covered 1819 (rowMask 1819) :=
  certifyPieces 1819 [
    ⟨⟨10,60,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x80000000000000040000000000000000000000000212000000000000040000000000040000000000000480000000000000000000000048000000000002400000000040000000000029200000000000400000000200000000000848000000080000000000848000000004240000000402000000129200000000240000002010000000a400000080480000084800000050400002402000014920000042000012410000424800088080048480000520040412009412000100250480052080884040000290400102000050004040008500000000000000⟩,
    ⟨⟨3,55,2,⟨1,0,2,2,0,2,2,0,2⟩⟩, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000404000000000000000000000000020000000002000000000000200000002000000040000000000000400400002000100000000000020080020020002000800400020002080002004008400000800810000000090004000000⟩,
    ⟨⟨16,46,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000004000000000000800000000000000100000000000000000000000000000100000000000000100000000000022 <<< 104)⟩,
    ⟨⟨6,55,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x20000000000000000004 <<< 248)⟩,
    ⟨⟨13,49,1,⟨0,1,2,1,0,1,2,1,1⟩⟩, (0x4002000000000000004 <<< 240)⟩,
    ⟨⟨36,49,1,⟨1,1,1,1,0,1,2,0,2⟩⟩, (0x1 <<< 172)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part43

section SourcePalette432Part44

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1885 : Covered 1885 (rowMask 1885) :=
  certifyPieces 1885 [
    ⟨⟨5,57,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x40000000000000000000000000000400000000000000200000000000000000000000001090000000000000200000000000000000000000002400000000000040000000000040000000000012000000000200000000000109000000000002000000001000000000004240000000400400000004040000000021200000002010000000909000000001200000010080000004240000040240000050400000021200001201000109090000021200009008000242400044240005048081212021209010909000212109048420240442005048121201080900120000420024000000100000000⟩,
    ⟨⟨7,54,0,⟨2,0,2,2,0,0,2,0,0⟩⟩, 0x200000000000000000000000000000000000000000000000000000000001000000020000000000000200000020000000000000000004000010000020000000000000020000000000004001000200000000200000000000000⟩,
    ⟨⟨21,57,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x200000000000000000000000000000000000000200000000000000000000000000000000000040000000000000000000000200000000000000000000000000000000200000000000000000000000000000040000000000000000000000000001000000000000000000000000008000000000000000400000000000000200000000000000000000000000080000000000040000000000200001000000000000000000000000008000000000000000000008000⟩,
    ⟨⟨18,59,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x2000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000002 <<< 84)⟩,
    ⟨⟨9,52,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x8000000000⟩,
    ⟨⟨9,59,1,⟨2,2,2,2,0,0,1,2,2⟩⟩, (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000010000000008 <<< 144)⟩,
    ⟨⟨39,44,1,⟨1,2,1,2,0,0,2,2,2⟩⟩, (0x2 <<< 344)⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_1886 : Covered 1886 (rowMask 1886) :=
  certifyPieces 1886 [
    ⟨⟨10,60,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x8000000000000000000000000000080000000000000000000000000000000000000000212000000000000040000000000040000000000000480000000000008000000000048000000000002400000000000000000000029200000000000400000000240000000000848000000000080000000808000000004240000000400000000129200000000240000042410000000a4800000004800000a08000000520000004020002101200000004000424000004a480000840000a090002124040002029482000520242090842400020040080212000008400200004850008000000000000000⟩,
    ⟨⟨4,57,1,⟨0,1,2,1,0,1,2,1,2⟩⟩, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000800000000000000000000000000000000020000000000000000000000000000000000000000000080000000000000000000400002000000004000000002000010010000000000080080000000100000002410000010000004010000010080804012010080404102000000000000000100080004000000⟩,
    ⟨⟨3,58,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x2040000000000000000000400000040000000400000000000000020000000000000000080000000000000000002040800000000400000000000000⟩,
    ⟨⟨40,45,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x4000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000008000000000000000000000000000000000004000000000000000000000000000004 <<< 224)⟩,
    ⟨⟨19,59,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x1 <<< 100)⟩,
    ⟨⟨9,52,1,⟨2,0,2,1,0,1,2,1,2⟩⟩, 0x10000000000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part44

section SourcePalette432Part45

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_2004 : Covered 2004 (rowMask 2004) :=
  certifyPieces 2004 [
    ⟨⟨12,52,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x2000000000000000040000000000000000000000000000400000000000000200000000000000000000000000090000000000000200000000000200000000000002400000000000000000000000240000000000012000000000200000000000049000000000002000000001200000000000240000000400400000000240000000001200000002000000000049000000001200000212080000000240000040240000012400000008200001201000100490001001000028208000012400240240001208080092021201014049010012009240401240402021048001200004001008002400000000008000000000⟩,
    ⟨⟨5,58,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000004000000000000000000004000000000020000000000000000000900000000000000000000000000005000000000000000040000000021000000000000009000000020000000000000240000004000024040001200000008000900000280120000020000050004000128001080900120000020024200000100000000⟩,
    ⟨⟨40,49,0,⟨1,2,1,1,0,0,2,0,0⟩⟩, (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000010000000000000000000000000000000000000000000000000000000000000000000000000000000000002 <<< 92)⟩,
    ⟨⟨28,56,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x8 <<< 216)⟩,
    ⟨⟨17,46,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_2005 : Covered 2005 (rowMask 2005) :=
  certifyPieces 2005 [
    ⟨⟨13,52,0,⟨1,0,2,1,0,0,2,0,0⟩⟩, 0x400000000000000008000000000000000000000000000080000000000000040000000000000000000000000012000000000000040000000000040000000000000480000000000000000000000048000000000002400000000040000000000009200000000000400000000240000000000048000000080080000000048000000000240000000400000000009200000000240000042410000000048000008048000002480000001040000240200020492000200200005041000002480048048000241010012404240202849202002401248081248080404209008240400a002010004810000100010000000000⟩,
    ⟨⟨6,58,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000800000000000000000000800000000004000000000000000000120000000000000000000000000000a0000000000000000800000000420000000000000100000000400000000000004800000080000080800024000000100010000005002000000400000a0000000210000100000240800040008000000000000000⟩,
    ⟨⟨40,50,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400002000000000000000000040000000000000000000000000000040000000000000010000000000000400000000000000400000000000000⟩,
    ⟨⟨28,57,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, 0x10000000000000000000000000000000000000000000080004000000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part45

section SourcePalette432Part46

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_2007 : Covered 2007 (rowMask 2007) :=
  certifyPieces 2007 [
    ⟨⟨4,59,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x1000000000000000000000000000002000000000000000040000000000000000000000000000000000000000000200000000000000000000000001010000000000000200000000000200000000000000400000000000040000000000200000000000002000000000200000000000141000000000002000000001200000000004040000000000400000004200000000020200000002010000000941000000000200000212080000005040000000040000052000000028200000201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨12,52,1,⟨0,1,2,2,0,1,2,1,1⟩⟩, (0x400000000000000000000000000000000000000000080000000000000000000000000000000000000002000000000000000000000000040000000000010000000000000000000000008000000000000000000000000000000000200000000400000000000040000000001000000000000000000008000000001000000000000000000200000000200000000400000000000001000000000080000000000000000000002000040200000000000010001000000008000010008000000200400000040001 <<< 144)⟩,
    ⟨⟨30,55,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x400000000000000000010000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000020000000000000800000000004 <<< 80)⟩,
    ⟨⟨9,61,1,⟨2,2,2,2,0,0,0,2,2⟩⟩, (0x4000000000000800000000000000004 <<< 220)⟩,
    ⟨⟨26,58,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x8 <<< 432)⟩,
    ⟨⟨11,51,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, 0x200000000000000⟩,
    ⟨⟨14,49,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part46

section SourcePalette432Part47

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_2008 : Covered 2008 (rowMask 2008) :=
  certifyPieces 2008 [
    ⟨⟨4,59,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x200000000000000000000000000000400000000000000008000000000000000000000000000000000000000000040000000000000000000000000202000000000000040000000000040000000000000080000000000008000000000040000000000000400000000040000000000028200000000000400000000240000000000808000000000080000000840000000004040000000402000000128200000000040000042410000000a0800000000800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨13,52,1,⟨0,1,2,1,0,1,2,1,1⟩⟩, (0x800000000000000000000000000000000000000000100000000000000000000000000000000000000004000000000000000000000000080000000000020000000000000000000000010000000000000000000000000000000000400000000800000000000080000000002000000000000000000010000000002000000000000000000400000000400000000800000000000002000000000100000000000000000000004000080400000000000020002000000010000020010000000400800000080002 <<< 144)⟩,
    ⟨⟨31,56,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x80000000000000000002000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000004000000000000102000000000800000100000000000000⟩,
    ⟨⟨27,58,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x10000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000400000000000000⟩,
    ⟨⟨7,62,3,⟨2,2,2,2,1,2,1,2,0⟩⟩, (0x1000000000000000008 <<< 220)⟩,
    ⟨⟨3,58,3,⟨0,2,2,1,1,0,2,1,2⟩⟩, (0x1 <<< 172)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part47

section SourcePalette432Part48

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_2133 : Covered 2133 (rowMask 2133) :=
  certifyPieces 2133 [
    ⟨⟨5,60,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x8000000000000000000000000000002000000000000000000000000000000000000000000000400000000000000000000000000000000000000001080000000000000000000000000200000000000002000000000000000000000000240000000000010000000000000000000000148000000000000000000000200000000004200000000000000000004240000000021000000000000000000948000000001000000202000000005200000000200000042400000029000000000000109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨38,56,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000010000000000000200000000000000000000000000400000000000040000000000000000000000002000000000200000000000001000000000000000000001000000000000040000000400400000000000000000000200000000010000000001000000000200000010000000000040000000040000010000000000000001001000000010000000000001000000000400040000000008000000001201000000000002009008000040000001000000000000001 <<< 108)⟩,
    ⟨⟨20,48,1,⟨1,2,2,1,0,1,2,2,1⟩⟩, (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000080000000000000040000000000000000000200000000000000000000000200008008000000000000040000000000002 <<< 312)⟩,
    ⟨⟨31,41,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, (0x200000000000000000000000000000000000000000001000000000000000000001000000000000000000000000008 <<< 156)⟩,
    ⟨⟨24,61,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x4000000000002 <<< 140)⟩,
    ⟨⟨14,50,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, (0x2 <<< 92)⟩,
    ⟨⟨17,48,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part48

section SourcePalette432Part49

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_2134 : Covered 2134 (rowMask 2134) :=
  certifyPieces 2134 [
    ⟨⟨3,60,2,⟨1,0,2,2,0,2,2,0,2⟩⟩, 0x10000000000000000000000000000004000000000000000000000000000000000000000000000800000000000000000000000000000000000000000100000000000000000000000000400000000000004000000000000000000000000480000000000020000000000400000000000090000000000000000000002400000000000400000000000000000000480000000002000000004000000000090000000002000000424000000002400000000400000024800000012000000400000204900002002000042400000024000400400042480100120040410028490020120242480812400024042080092004108400010804810000400090004000000⟩,
    ⟨⟨12,54,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x2000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000400000000000000000000000002020000000000000400000000000000000000000000800000000000080000000000000000000000004000000000000000000000202000000000004000000000000000000008080000000000800000000000000000040400000000020000000202000000000400000000100000008080000000080000000000000040400000000000000020000040400000010000080800008080000010000404000002000000000404000010000000000000010000400000000040000000008000000000000000⟩,
    ⟨⟨25,61,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x800000000008000000000000000000000000000001000000000000000000000000000000000000000000000080000000000000002000000010000000000000010000000000000080000008000000000000000000002000000010000040080800000000200000002000000000040000100000000000000⟩,
    ⟨⟨6,60,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, (0x4000000000000000000020000000000010000000000000000000000800000000000000000002 <<< 104)⟩,
    ⟨⟨21,96,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002 <<< 108)⟩,
    ⟨⟨37,56,1,⟨0,1,1,2,0,1,2,1,1⟩⟩, (0x2000000000000000000000000000000000000000000000000000002 <<< 300)⟩,
    ⟨⟨37,56,1,⟨1,1,1,1,0,1,2,0,2⟩⟩, (0x1 <<< 172)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part49

section SourcePalette432Part50

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_2202 : Covered 2202 (rowMask 2202) :=
  certifyPieces 2202 [
    ⟨⟨4,62,0,⟨0,0,2,2,0,0,2,0,0⟩⟩, 0x200000000000000000000000000000001000000000000000000000000000002000000000000000040000000000000000000000000000000000000000000200000000000000000000000001010000000000000200000000000200000000000000400000000000040000000000200000000000002000000000200000000000141000000000002000000001200000000004040000000000400000004200000000020200000002010000000941000000000200000212080000005040000000040000052000000028200000201000109410001020200021208000250400204040025208081282020201014941010282121208421040050025008128201004901128202020024000008100000000⟩,
    ⟨⟨12,55,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x80000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000800000000000000000000000000000000000000020000000000000000000000000400000000000100000000000000000000000080000000000000000000000000000000002000000004000000000000400000000010000000000000000000080000000010000000000000000002000000402000000004000000000000010000000000800000010000080000000020000402000000000000100010000000080000100080400002004020000400010000000000000004 <<< 80)⟩,
    ⟨⟨41,53,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x1000000000000000000000000000000000000000000000000000040000000000008 <<< 288)⟩,
    ⟨⟨10,65,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x8 <<< 124)⟩,
    ⟨⟨11,54,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, 0x200000000000000⟩,
    ⟨⟨14,52,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part50

section SourcePalette432Part51

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_2203 : Covered 2203 (rowMask 2203) :=
  certifyPieces 2203 [
    ⟨⟨4,62,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, 0x40000000000000000000000000000000200000000000000000000000000000400000000000000008000000000000000000000000000000000000000000040000000000000000000000000202000000000000040000000000040000000000000080000000000008000000000040000000000000400000000040000000000028200000000000400000000240000000000808000000000080000000840000000004040000000402000000128200000000040000042410000000a0800000000800000a40000000504000004020002148200020404000424100004a080040808004a4101025040404020294820205042424108520800a0042010290404008402250804050008000090004000000⟩,
    ⟨⟨13,55,0,⟨0,1,2,1,0,0,2,0,0⟩⟩, 0x10000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000100000000000000000000000000000000000000004000000000000000000000000080000000000020000000000000000000000010000000000000000000000000000000000400000000800000000000080000000002000000000000000000010000000002000000000000000000400000080400000000800000000000002000000000100000002000010000000004000080400000000000020002000000010000020010080000400804000080002000002000000000800000100000000000000⟩,
    ⟨⟨10,66,0,⟨2,2,2,1,0,0,1,0,0⟩⟩, (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000001 <<< 128)⟩,
    ⟨⟨16,129,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, (0x1 <<< 292)⟩,
    ⟨⟨11,55,1,⟨2,0,2,1,0,0,2,1,2⟩⟩, 0x400000000000000⟩,
    ⟨⟨40,52,1,⟨2,1,2,1,0,1,1,2,2⟩⟩, (0x8 <<< 340)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part51

section SourcePalette432Part52

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_2334 : Covered 2334 (rowMask 2334) :=
  certifyPieces 2334 [
    ⟨⟨10,67,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x40000000000000000200000000000000000000000000000009000000000000000000000000000002000000000000000040000000000000000000000000000400000000000000200000000000000000000000001010000000000000200000000000200000000000002400000000000040000000000240000000000010000000000200000000000149000000000002000000001200000000004240000000400400000004240000000001000000000010000000949000000000200000012080000005240000040240000052400000008200001001000009410001021200001208000240000044240005248081280001209000148000212009240001040052005048001201000801108000000000000000000008000⟩,
    ⟨⟨5,63,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000001000000200000000000000000000000000000000000021000000000000100080000000000020000000012000200000020000000010020000014800010080120000420200000020000128000084100020002420024200008100000000⟩,
    ⟨⟨17,53,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000020000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000080000000000000000000000000000020000000000010000000000000000004 <<< 188)⟩,
    ⟨⟨14,53,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, (0x2 <<< 92)⟩,
    ⟨⟨41,52,1,⟨2,2,2,2,0,0,1,2,2⟩⟩, (0x4 <<< 392)⟩,
    ⟨⟨22,97,2,⟨1,1,1,1,1,0,2,0,2⟩⟩, (0x8 <<< 216)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part52

section SourcePalette432Part53

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_2335 : Covered 2335 (rowMask 2335) :=
  certifyPieces 2335 [
    ⟨⟨10,68,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x8000000000000000040000000000000000000000000000001200000000000000000000000000000400000000000000008000000000000000000000000000080000000000000040000000000000000000000000202000000000000040000000000040000000000000480000000000008000000000048000000000002000000000040000000000029200000000000400000000240000000000848000000080080000000848000000000200000000002000000129200000000040000002410000000a4800000804800000a480000001040000200200001482000204240000241000048000008848000a4901025000024120004900004240124800120800a4012090082404000402210000010000000080000000000⟩,
    ⟨⟨42,53,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400000004000000000000000000000000000400000000000000000000000000000000000040000000400000200000000000000040000000004800000000000000000024040000029002000100240000040400000040000210000008000000004840008000000000000000⟩,
    ⟨⟨6,63,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000002000000000000000100000000000000000000020000400000000000000000000000000000020000000000800000000000000000000100000040800000000000010000000000⟩,
    ⟨⟨16,67,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x10000000000000000000040000000000000000000000000000000000000000800000000000000002000000000000000500000000000000⟩,
    ⟨⟨16,52,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩,
    ⟨⟨7,64,4,⟨2,2,2,1,0,2,1,2,2⟩⟩, (0x1 <<< 220)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part53

section SourcePalette432Part54

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_2544 : Covered 2544 (rowMask 2544) :=
  certifyPieces 2544 [
    ⟨⟨5,66,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x40000000000000000000000000000000000000000000000008000000000000000000000000000002000000000000000000000000000000000000000000000400000000000000000000000000000000000000001080000000000000000000000000200000000000002000000000000000000000000240000000000010000000000000000000000148000000000000000000000200000000004200000000000000000004240000000021000000000000000000948000000001000000202000000005200000000200000042400000029000000000000109480001021000020200000252000204200024240081290020008014948010290120240421200052024040129001084900128002420024200008100000000⟩,
    ⟨⟨11,71,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x40000000000000000000000000000000000000000000000000200000000000000000000000000000001000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000200000000000000000000000000010000000000000200000000000000000000000000000000000000040000000000000000000000002000000000200000000000001000000000002000000001000000000000000000000400400000000000000000000200000002010000000001000000000200000010000000000000000040040000010000000000200000201000000000000000200009008000000400040040001000000002001201000001000000009008000040000000008000000000001 <<< 108)⟩,
    ⟨⟨43,56,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000010000000000000000000000000000000000008000000000000000000000002000000000000400001 <<< 168)⟩,
    ⟨⟨40,42,0,⟨2,2,1,2,0,0,2,0,0⟩⟩, (0x400000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002 <<< 140)⟩,
    ⟨⟨14,56,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, (0x2 <<< 92)⟩,
    ⟨⟨17,54,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x8000⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part54

section SourcePalette432Part55

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_2545 : Covered 2545 (rowMask 2545) :=
  certifyPieces 2545 [
    ⟨⟨3,66,2,⟨1,0,2,2,0,2,2,0,2⟩⟩, 0x80000000000000000000000000000000000000000000000010000000000000000000000000000004000000000000000000000000000000000000000000000800000000000000000000000000000000000000000100000000000000000000000000400000000000004000000000000000000000000480000000000020000000000400000000000090000000000000000000002400000000000400000000000000000000480000000002000000004000000000090000000002000000424000000002400000000400000024800000012000000400000204900002002000042400000024000400400042480100120040410028490020120242480812400024042080092004108400010804810000400090004000000⟩,
    ⟨⟨10,70,1,⟨2,1,2,1,0,1,1,2,2⟩⟩, (0x80000000000000000000000000000000000000000000000000400000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000002020000000000000400000000000000000000000000000000000000000000000000000000000000004000000000000000000000202000000000004000000000000000000000000000000800000000008000000000040400000000020000001202000000000400000000000000000000000080080000080000000040400000002000010000000040000010010000400800080080000000000400000002001002000000010000000080080000000000000002 <<< 120)⟩,
    ⟨⟨6,66,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000080000008000008000002000000000000000000400000000040000000000000200000000000240000040008000000000000000⟩,
    ⟨⟨40,62,0,⟨1,0,1,2,0,0,2,0,0⟩⟩, (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000002000000000020000000000000000000000000000000000010000004002000000000000004000000000000000000010000400000002 <<< 108)⟩,
    ⟨⟨44,57,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000800000000000000000000000000000000100000000000000⟩,
    ⟨⟨20,127,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000001 <<< 172)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part55

section SourcePalette432Part56

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_3148 : Covered 3148 (rowMask 3148) :=
  certifyPieces 3148 [
    ⟨⟨11,78,0,⟨2,2,2,2,0,0,0,0,0⟩⟩, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000200000000000000000000000000000009000000000000000000000000000002000000000000000040000000000000000000000000000400000000000000200000000000000000000000001010000000000000200000000000200000000000002400000000000040000000000240000000000010000000000200000000000149000000000002000000001200000000004240000000400400000004240000000001000000000000000000949000000000200000010080000001240000040240000052400000008200001001000009410001021200001208000240000044240005248081280001209000148000212009240001040052005048001201000801108000000000000000000008000⟩,
    ⟨⟨5,74,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000001000000202000000004000000000000000000000000021000000000000100080000000000020000000012000200000020000000010020000014800010080120000420200000020000128000084100020002420024200008100000000⟩,
    ⟨⟨48,64,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000008000000000400000000000000000000000000000001000000000008 <<< 216)⟩,
    ⟨⟨34,52,0,⟨0,1,2,2,0,0,2,0,0⟩⟩, (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002 <<< 312)⟩,
    ⟨⟨14,64,1,⟨2,2,2,2,0,1,2,1,2⟩⟩, (0x2 <<< 92)⟩,
    ⟨⟨45,65,1,⟨0,2,1,2,0,1,2,2,2⟩⟩, (0x1 <<< 808)⟩,
    ⟨⟨53,59,1,⟨2,2,2,1,0,1,1,1,1⟩⟩, (0x4 <<< 188)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part56

section SourcePalette432Part57

namespace Erickson432
open EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_3149 : Covered 3149 (rowMask 3149) :=
  certifyPieces 3149 [
    ⟨⟨11,79,0,⟨2,2,2,1,0,0,0,0,0⟩⟩, 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000004000000000000000000000000000000120000000000000000000000000000040000000000000000800000000000000000000000000008000000000000004000000000000000000000000020200000000000004000000000004000000000000048000000000000800000000004800000000000200000000004000000000002920000000000040000000024000000000084800000008008000000084800000000020000000000000000012920000000004000000201000000024800000804800000a480000001040000200200001482000204240000241000048000008848000a4901025000024120004900004240124800120800a4012090082400000402210000010000000080000000000⟩,
    ⟨⟨6,74,0,⟨1,1,2,1,0,0,2,0,0⟩⟩, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000002000000004000000008000000000000000000000000042000000000000200100000000000000000000024000400000000000000020040000021000020100200000840400000000000210000100000040804840008000010000000000⟩,
    ⟨⟨46,66,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040200000000000000000000000004000000000000000000000000000000000000000000004000000000000000000000500000000008000000000000000000040000000000000000000000000000008 <<< 188)⟩,
    ⟨⟨4,74,1,⟨1,1,2,2,0,1,2,0,2⟩⟩, 0x40000000000000000008000000000040000000000000040000000000008000000000000000400000000000000⟩,
    ⟨⟨34,52,0,⟨1,1,2,2,0,0,2,0,0⟩⟩, (0x2000000000000000000000000000000004 <<< 132)⟩,
    ⟨⟨13,66,1,⟨0,0,2,2,0,0,2,2,2⟩⟩, (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 <<< 220)⟩,
    ⟨⟨16,63,1,⟨2,1,2,1,0,1,2,1,2⟩⟩, 0x4000000⟩,
    ⟨⟨10,77,2,⟨2,0,2,1,0,2,0,2,2⟩⟩, 0x100000000000000⟩,
    ⟨⟨47,63,1,⟨2,1,2,1,0,1,1,2,2⟩⟩, (0x2 <<< 120)⟩] (by decide +kernel)

end Erickson432

end SourcePalette432Part57

section SourcePalette432Rows

namespace Erickson432
open EricksonSevenFinite EricksonFamily.FourSix

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def witnessRows : List WitnessRow := [
  ⟨3, empty 3⟩,
  ⟨4, empty 4⟩,
  ⟨5, empty 5⟩,
  ⟨6, empty 6⟩,
  ⟨7, empty 7⟩,
  ⟨9, empty 9⟩,
  ⟨10, empty 10⟩,
  ⟨11, empty 11⟩,
  ⟨12, empty 12⟩,
  ⟨13, empty 13⟩,
  ⟨15, empty 15⟩,
  ⟨16, empty 16⟩,
  ⟨17, cover_17⟩,
  ⟨18, cover_18⟩,
  ⟨19, empty 19⟩,
  ⟨20, cover_20⟩,
  ⟨21, empty 21⟩,
  ⟨24, cover_24⟩,
  ⟨25, cover_25⟩,
  ⟨26, empty 26⟩,
  ⟨27, cover_27⟩,
  ⟨28, cover_28⟩,
  ⟨29, cover_29⟩,
  ⟨30, cover_30⟩,
  ⟨31, cover_31⟩,
  ⟨32, cover_32⟩,
  ⟨33, cover_33⟩,
  ⟨34, cover_34⟩,
  ⟨36, cover_36⟩,
  ⟨37, cover_37⟩,
  ⟨39, cover_39⟩,
  ⟨40, cover_40⟩,
  ⟨41, cover_41⟩,
  ⟨42, cover_42⟩,
  ⟨43, cover_43⟩,
  ⟨44, cover_44⟩,
  ⟨45, cover_45⟩,
  ⟨47, cover_47⟩,
  ⟨48, cover_48⟩,
  ⟨49, cover_49⟩,
  ⟨50, cover_50⟩,
  ⟨52, cover_52⟩,
  ⟨53, cover_53⟩,
  ⟨54, cover_54⟩,
  ⟨55, cover_55⟩,
  ⟨56, cover_56⟩,
  ⟨57, cover_57⟩,
  ⟨58, cover_58⟩,
  ⟨60, cover_60⟩,
  ⟨61, cover_61⟩,
  ⟨62, cover_62⟩,
  ⟨63, cover_63⟩,
  ⟨65, cover_65⟩,
  ⟨66, cover_66⟩,
  ⟨67, cover_67⟩,
  ⟨69, cover_69⟩,
  ⟨70, cover_70⟩,
  ⟨72, cover_72⟩,
  ⟨73, cover_73⟩,
  ⟨74, cover_74⟩,
  ⟨75, cover_75⟩,
  ⟨76, cover_76⟩,
  ⟨77, cover_77⟩,
  ⟨78, cover_78⟩,
  ⟨80, cover_80⟩,
  ⟨81, cover_81⟩,
  ⟨82, cover_82⟩,
  ⟨83, cover_83⟩,
  ⟨85, cover_85⟩,
  ⟨86, cover_86⟩,
  ⟨87, cover_87⟩,
  ⟨88, cover_88⟩,
  ⟨89, cover_89⟩,
  ⟨91, cover_91⟩,
  ⟨92, cover_92⟩,
  ⟨93, cover_93⟩,
  ⟨94, cover_94⟩,
  ⟨95, cover_95⟩,
  ⟨96, cover_96⟩,
  ⟨97, cover_97⟩,
  ⟨99, cover_99⟩,
  ⟨100, cover_100⟩,
  ⟨101, cover_101⟩,
  ⟨102, cover_102⟩,
  ⟨104, cover_104⟩,
  ⟨105, cover_105⟩,
  ⟨108, cover_108⟩,
  ⟨109, cover_109⟩,
  ⟨111, cover_111⟩,
  ⟨112, cover_112⟩,
  ⟨114, cover_114⟩,
  ⟨115, cover_115⟩,
  ⟨116, cover_116⟩,
  ⟨117, cover_117⟩,
  ⟨118, cover_118⟩,
  ⟨119, cover_119⟩,
  ⟨120, cover_120⟩,
  ⟨121, cover_121⟩,
  ⟨122, cover_122⟩,
  ⟨123, cover_123⟩,
  ⟨124, cover_124⟩,
  ⟨125, cover_125⟩,
  ⟨127, cover_127⟩,
  ⟨128, cover_128⟩,
  ⟨132, cover_132⟩,
  ⟨133, cover_133⟩,
  ⟨134, cover_134⟩,
  ⟨136, cover_136⟩,
  ⟨137, cover_137⟩,
  ⟨139, cover_139⟩,
  ⟨140, cover_140⟩,
  ⟨141, cover_141⟩,
  ⟨142, cover_142⟩,
  ⟨144, cover_144⟩,
  ⟨145, cover_145⟩,
  ⟨147, cover_147⟩,
  ⟨148, cover_148⟩,
  ⟨149, cover_149⟩,
  ⟨150, cover_150⟩,
  ⟨151, cover_151⟩,
  ⟨152, cover_152⟩,
  ⟨153, cover_153⟩,
  ⟨157, cover_157⟩,
  ⟨158, cover_158⟩,
  ⟨159, cover_159⟩,
  ⟨160, cover_160⟩,
  ⟨162, cover_162⟩,
  ⟨163, cover_163⟩,
  ⟨165, cover_165⟩,
  ⟨166, cover_166⟩,
  ⟨168, cover_168⟩,
  ⟨169, cover_169⟩,
  ⟨170, cover_170⟩,
  ⟨171, cover_171⟩,
  ⟨172, cover_172⟩,
  ⟨173, cover_173⟩,
  ⟨174, cover_174⟩,
  ⟨178, cover_178⟩,
  ⟨179, cover_179⟩,
  ⟨181, cover_181⟩,
  ⟨182, cover_182⟩,
  ⟨184, cover_184⟩,
  ⟨185, cover_185⟩,
  ⟨186, cover_186⟩,
  ⟨187, cover_187⟩,
  ⟨190, cover_190⟩,
  ⟨191, cover_191⟩,
  ⟨193, cover_193⟩,
  ⟨194, cover_194⟩,
  ⟨198, cover_198⟩,
  ⟨199, cover_199⟩,
  ⟨201, cover_201⟩,
  ⟨202, cover_202⟩,
  ⟨204, cover_204⟩,
  ⟨205, cover_205⟩,
  ⟨206, cover_206⟩,
  ⟨207, cover_207⟩,
  ⟨208, cover_208⟩,
  ⟨209, cover_209⟩,
  ⟨210, cover_210⟩,
  ⟨214, cover_214⟩,
  ⟨215, cover_215⟩,
  ⟨219, cover_219⟩,
  ⟨220, cover_220⟩,
  ⟨222, cover_222⟩,
  ⟨223, cover_223⟩,
  ⟨225, cover_225⟩,
  ⟨226, cover_226⟩,
  ⟨228, cover_228⟩,
  ⟨229, cover_229⟩,
  ⟨231, cover_231⟩,
  ⟨232, cover_232⟩,
  ⟨233, cover_233⟩,
  ⟨234, cover_234⟩,
  ⟨236, cover_236⟩,
  ⟨237, cover_237⟩,
  ⟨241, cover_241⟩,
  ⟨242, cover_242⟩,
  ⟨244, cover_244⟩,
  ⟨245, cover_245⟩,
  ⟨247, cover_247⟩,
  ⟨248, cover_248⟩,
  ⟨249, cover_249⟩,
  ⟨250, cover_250⟩,
  ⟨256, cover_256⟩,
  ⟨257, cover_257⟩,
  ⟨264, cover_264⟩,
  ⟨265, cover_265⟩,
  ⟨267, cover_267⟩,
  ⟨268, cover_268⟩,
  ⟨270, cover_270⟩,
  ⟨271, cover_271⟩,
  ⟨272, cover_272⟩,
  ⟨273, cover_273⟩,
  ⟨274, cover_274⟩,
  ⟨275, cover_275⟩,
  ⟨276, cover_276⟩,
  ⟨278, cover_278⟩,
  ⟨279, cover_279⟩,
  ⟨280, cover_280⟩,
  ⟨281, cover_281⟩,
  ⟨288, cover_288⟩,
  ⟨289, cover_289⟩,
  ⟨291, cover_291⟩,
  ⟨292, cover_292⟩,
  ⟨297, cover_297⟩,
  ⟨298, cover_298⟩,
  ⟨300, cover_300⟩,
  ⟨301, cover_301⟩,
  ⟨305, cover_305⟩,
  ⟨306, cover_306⟩,
  ⟨313, cover_313⟩,
  ⟨314, cover_314⟩,
  ⟨316, cover_316⟩,
  ⟨317, cover_317⟩,
  ⟨319, cover_319⟩,
  ⟨320, cover_320⟩,
  ⟨321, cover_321⟩,
  ⟨322, cover_322⟩,
  ⟨324, cover_324⟩,
  ⟨325, cover_325⟩,
  ⟨331, cover_331⟩,
  ⟨332, cover_332⟩,
  ⟨339, cover_339⟩,
  ⟨340, cover_340⟩,
  ⟨342, cover_342⟩,
  ⟨343, cover_343⟩,
  ⟨345, cover_345⟩,
  ⟨346, cover_346⟩,
  ⟨348, cover_348⟩,
  ⟨349, cover_349⟩,
  ⟨350, cover_350⟩,
  ⟨351, cover_351⟩,
  ⟨353, cover_353⟩,
  ⟨354, cover_354⟩,
  ⟨366, cover_366⟩,
  ⟨367, cover_367⟩,
  ⟨369, cover_369⟩,
  ⟨370, cover_370⟩,
  ⟨374, cover_374⟩,
  ⟨375, cover_375⟩,
  ⟨378, cover_378⟩,
  ⟨379, cover_379⟩,
  ⟨381, cover_381⟩,
  ⟨382, cover_382⟩,
  ⟨394, cover_394⟩,
  ⟨395, cover_395⟩,
  ⟨397, cover_397⟩,
  ⟨398, cover_398⟩,
  ⟨400, cover_400⟩,
  ⟨401, cover_401⟩,
  ⟨402, cover_402⟩,
  ⟨403, cover_403⟩,
  ⟨405, cover_405⟩,
  ⟨406, cover_406⟩,
  ⟨423, cover_423⟩,
  ⟨424, cover_424⟩,
  ⟨429, cover_429⟩,
  ⟨430, cover_430⟩,
  ⟨432, cover_432⟩,
  ⟨433, cover_433⟩,
  ⟨435, cover_435⟩,
  ⟨436, cover_436⟩,
  ⟨437, cover_437⟩,
  ⟨438, cover_438⟩,
  ⟨453, cover_453⟩,
  ⟨454, cover_454⟩,
  ⟨456, cover_456⟩,
  ⟨457, cover_457⟩,
  ⟨461, cover_461⟩,
  ⟨462, cover_462⟩,
  ⟨468, cover_468⟩,
  ⟨469, cover_469⟩,
  ⟨484, cover_484⟩,
  ⟨485, cover_485⟩,
  ⟨487, cover_487⟩,
  ⟨488, cover_488⟩,
  ⟨490, cover_490⟩,
  ⟨491, cover_491⟩,
  ⟨492, cover_492⟩,
  ⟨493, cover_493⟩,
  ⟨494, cover_494⟩,
  ⟨495, cover_495⟩,
  ⟨496, cover_496⟩,
  ⟨500, cover_500⟩,
  ⟨501, cover_501⟩,
  ⟨516, cover_516⟩,
  ⟨517, cover_517⟩,
  ⟨525, cover_525⟩,
  ⟨526, cover_526⟩,
  ⟨528, cover_528⟩,
  ⟨529, cover_529⟩,
  ⟨549, cover_549⟩,
  ⟨550, cover_550⟩,
  ⟨552, cover_552⟩,
  ⟨553, cover_553⟩,
  ⟨555, cover_555⟩,
  ⟨556, cover_556⟩,
  ⟨557, cover_557⟩,
  ⟨558, cover_558⟩,
  ⟨586, cover_586⟩,
  ⟨587, cover_587⟩,
  ⟨589, cover_589⟩,
  ⟨590, cover_590⟩,
  ⟨592, cover_592⟩,
  ⟨593, cover_593⟩,
  ⟨594, cover_594⟩,
  ⟨595, cover_595⟩,
  ⟨618, cover_618⟩,
  ⟨619, cover_619⟩,
  ⟨621, cover_621⟩,
  ⟨622, cover_622⟩,
  ⟨630, cover_630⟩,
  ⟨631, cover_631⟩,
  ⟨654, cover_654⟩,
  ⟨655, cover_655⟩,
  ⟨657, cover_657⟩,
  ⟨658, cover_658⟩,
  ⟨660, cover_660⟩,
  ⟨661, cover_661⟩,
  ⟨662, cover_662⟩,
  ⟨663, cover_663⟩,
  ⟨691, cover_691⟩,
  ⟨692, cover_692⟩,
  ⟨697, cover_697⟩,
  ⟨698, cover_698⟩,
  ⟨700, cover_700⟩,
  ⟨701, cover_701⟩,
  ⟨705, cover_705⟩,
  ⟨706, cover_706⟩,
  ⟨729, cover_729⟩,
  ⟨730, cover_730⟩,
  ⟨732, cover_732⟩,
  ⟨733, cover_733⟩,
  ⟨768, cover_768⟩,
  ⟨769, cover_769⟩,
  ⟨771, cover_771⟩,
  ⟨772, cover_772⟩,
  ⟨774, cover_774⟩,
  ⟨775, cover_775⟩,
  ⟨776, cover_776⟩,
  ⟨777, cover_777⟩,
  ⟨779, cover_779⟩,
  ⟨780, cover_780⟩,
  ⟨808, cover_808⟩,
  ⟨809, cover_809⟩,
  ⟨817, cover_817⟩,
  ⟨818, cover_818⟩,
  ⟨849, cover_849⟩,
  ⟨850, cover_850⟩,
  ⟨852, cover_852⟩,
  ⟨853, cover_853⟩,
  ⟨857, cover_857⟩,
  ⟨858, cover_858⟩,
  ⟨894, cover_894⟩,
  ⟨895, cover_895⟩,
  ⟨897, cover_897⟩,
  ⟨898, cover_898⟩,
  ⟨902, cover_902⟩,
  ⟨903, cover_903⟩,
  ⟨934, cover_934⟩,
  ⟨935, cover_935⟩,
  ⟨946, cover_946⟩,
  ⟨947, cover_947⟩,
  ⟨978, cover_978⟩,
  ⟨979, cover_979⟩,
  ⟨981, cover_981⟩,
  ⟨982, cover_982⟩,
  ⟨986, cover_986⟩,
  ⟨987, cover_987⟩,
  ⟨1029, cover_1029⟩,
  ⟨1030, cover_1030⟩,
  ⟨1032, cover_1032⟩,
  ⟨1033, cover_1033⟩,
  ⟨1069, cover_1069⟩,
  ⟨1070, cover_1070⟩,
  ⟨1116, cover_1116⟩,
  ⟨1117, cover_1117⟩,
  ⟨1119, cover_1119⟩,
  ⟨1120, cover_1120⟩,
  ⟨1122, cover_1122⟩,
  ⟨1123, cover_1123⟩,
  ⟨1124, cover_1124⟩,
  ⟨1125, cover_1125⟩,
  ⟨1173, cover_1173⟩,
  ⟨1174, cover_1174⟩,
  ⟨1213, cover_1213⟩,
  ⟨1214, cover_1214⟩,
  ⟨1216, cover_1216⟩,
  ⟨1217, cover_1217⟩,
  ⟨1266, cover_1266⟩,
  ⟨1267, cover_1267⟩,
  ⟨1269, cover_1269⟩,
  ⟨1270, cover_1270⟩,
  ⟨1314, cover_1314⟩,
  ⟨1315, cover_1315⟩,
  ⟨1366, cover_1366⟩,
  ⟨1367, cover_1367⟩,
  ⟨1369, cover_1369⟩,
  ⟨1370, cover_1370⟩,
  ⟨1425, cover_1425⟩,
  ⟨1426, cover_1426⟩,
  ⟨1473, cover_1473⟩,
  ⟨1474, cover_1474⟩,
  ⟨1528, cover_1528⟩,
  ⟨1529, cover_1529⟩,
  ⟨1531, cover_1531⟩,
  ⟨1532, cover_1532⟩,
  ⟨1536, cover_1536⟩,
  ⟨1537, cover_1537⟩,
  ⟨1641, cover_1641⟩,
  ⟨1642, cover_1642⟩,
  ⟨1702, cover_1702⟩,
  ⟨1703, cover_1703⟩,
  ⟨1818, cover_1818⟩,
  ⟨1819, cover_1819⟩,
  ⟨1885, cover_1885⟩,
  ⟨1886, cover_1886⟩,
  ⟨2004, cover_2004⟩,
  ⟨2005, cover_2005⟩,
  ⟨2007, cover_2007⟩,
  ⟨2008, cover_2008⟩,
  ⟨2133, cover_2133⟩,
  ⟨2134, cover_2134⟩,
  ⟨2202, cover_2202⟩,
  ⟨2203, cover_2203⟩,
  ⟨2334, cover_2334⟩,
  ⟨2335, cover_2335⟩,
  ⟨2544, cover_2544⟩,
  ⟨2545, cover_2545⟩,
  ⟨3148, cover_3148⟩,
  ⟨3149, cover_3149⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem row_keys : witnessRows.map WitnessRow.c = targets := by rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sparse_cover {c : Nat} (hc : c∈targets) : Covered c (rowMask c) := by
  have member : c ∈ witnessRows.map WitnessRow.c := by
    rw [row_keys]
    exact hc
  obtain ⟨r,_,eq⟩ := List.mem_map.mp member
  exact eq ▸ r.proof

end Erickson432

end SourcePalette432Rows

section SourceFourSixChunk0

namespace EricksonFamily.FourSix

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band0 : Band := ⟨0,#[0,2,86,3,86,86,4,5,86,86,5,86,6,7,86,6,86,86,7,86,8,7,8,86,86,8,86,86,8,86,9,86,86,9,10,86,9,10,86,10,86,86,10,86,11,10,86,11,86,11,12,86,11,86,86,11,86,12,12,86,12,86,13,12],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band64 : Band := ⟨64,#[86,86,12,13,86,13,13,86,13,86,86,13,86,14,13,86,14,86,14,14,86,14,86,86,14,15,86,14,86,86,15,86,15,15,86,15,86,16,15,86,16,15,16,86,16,16,86,16,16,86,16,86,86,16,86,86,16,86,17,86,17,17,86,17],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band128 : Band := ⟨128,#[17,18,17,86,86,17,18,86,17,18,86,18,86,18,18,86,18,18,86,18,86,86,18,86,19,18,19,19,86,19,86,19,19,86,19,19,86,19,20,86,19,86,86,19,86,20,20,20,20,86,20,20,86,20,20,86,20,86,21,20,21,86,20,21],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band192 : Band := ⟨192,#[86,21,21,21,21,86,21,21,86,21,21,86,21,86,86,21,86,22,21,22,22,86,22,22,22,22,86,22,22,86,22,22,86,22,23,86,22,23,86,22,86,23,23,86,23,23,23,23,86,23,23,86,23,23,86,23,86,24,23,24,24,23,24,86],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band256 : Band := ⟨256,#[24,24,24,24,24,24,24,86,24,24,86,24,24,86,24,86,86,24,86,25,24,86,25,86,25,25,25,25,25,25,25,86,25,25,86,25,25,26,25,26,86,25,26,86,25,26,26,26,86,26,26,26,26,26,26,26,86,26,26,86,26,26,86,26],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band320 : Band := ⟨320,#[86,27,26,86,27,26,27,27,27,27,86,27,27,27,27,27,27,27,86,27,27,86,27,27,86,27,28,86,27,86,28,27,86,28,28,28,28,28,28,28,28,28,28,28,28,86,28,28,86,28,28,29,28,86,29,28,29,86,28,29,86,29,29,29],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band384 : Band := ⟨384,#[29,29,29,29,29,29,29,29,29,86,29,29,86,29,29,86,29,86,30,29,86,30,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,86,30,30,31,30,30,86,30,31,86,30,31,86,30,86,31,31,31,31,31,31,31,31,31,31,31],by decide +kernel⟩

end EricksonFamily.FourSix

end SourceFourSixChunk0

section SourceFourSixChunk1

namespace EricksonFamily.FourSix

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band448 : Band := ⟨448,#[31,31,31,31,86,31,31,86,31,31,32,31,86,32,31,32,32,31,32,86,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,86,32,32,86,32,32,86,32,86,86,32,86,33,32,33,33,86,33,33,33,33,33,33,33,33,33,33,33,33],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band512 : Band := ⟨512,#[33,33,33,86,33,33,34,33,33,34,33,34,86,33,34,86,33,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,86,34,34,86,34,34,86,34,86,35,34,35,35,34,35,35,35,35,35,35,35,35,35,35,35,35,35,35],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band576 : Band := ⟨576,#[35,35,35,35,35,35,36,35,35,86,35,35,86,35,36,86,35,86,36,35,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,86,36,36,86,36,36,37,36,37,37,36,37,86,36,37,37,37,37,37,37,37,37,37],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band640 : Band := ⟨640,#[37,37,37,37,37,37,37,37,37,37,37,37,37,86,37,37,86,37,37,86,37,86,38,37,38,38,37,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,86,38,38,39,38,38,86,38,39,86,38,39,39,38],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band704 : Band := ⟨704,#[86,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,86,39,39,86,39,39,40,39,40,40,39,40,40,39,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,86],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band768 : Band := ⟨768,#[40,40,86,40,40,86,40,86,41,40,86,41,40,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,86,41,41,42,41,41,42,41,42,86,41,42,42,41,42,42,42,42,42,42,42,42,42,42,42],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band832 : Band := ⟨832,#[42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,86,42,42,86,42,42,43,42,86,43,42,43,43,42,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,44,43,43,86,43,43],by decide +kernel⟩

end EricksonFamily.FourSix

end SourceFourSixChunk1

section SourceFourSixChunk2

namespace EricksonFamily.FourSix

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band896 : Band := ⟨896,#[86,43,44,44,43,86,44,43,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,86,44,44,45,44,44,45,44,45,45,44,45,86,44,45,45,45,45,45,45,45,45,45,45,45,45,45],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band960 : Band := ⟨960,#[45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,45,86,45,45,86,45,45,46,45,86,46,45,46,46,45,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,47,46],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1024 : Band := ⟨1024,#[46,47,46,46,86,46,47,86,46,47,47,46,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,86,47,47,48,47,47,48,47,48,48,47,48,48,47,48,48,48,48,48,48],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1088 : Band := ⟨1088,#[48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,86,48,48,86,48,48,86,48,86,49,48,49,49,48,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1152 : Band := ⟨1152,#[49,49,49,49,49,49,49,49,49,49,49,50,49,49,50,49,49,50,49,50,86,49,50,50,49,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,86,50,50,86],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1216 : Band := ⟨1216,#[50,50,51,50,51,51,50,51,51,50,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,52,51,51,86,51,51,86,51,52,52,51,52,52,51,52,52,52,52],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1280 : Band := ⟨1280,#[52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,86,52,52,53,52,52,53,52,53,53,52,53,53,52,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53],by decide +kernel⟩

end EricksonFamily.FourSix

end SourceFourSixChunk2

section SourceFourSixChunk3

namespace EricksonFamily.FourSix

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1344 : Band := ⟨1344,#[53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,86,53,53,86,53,53,54,53,54,54,53,54,54,53,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1408 : Band := ⟨1408,#[54,54,54,54,54,54,54,54,54,54,55,54,54,55,54,54,86,54,55,55,54,55,55,54,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1472 : Band := ⟨1472,#[86,55,55,56,55,55,56,55,56,56,55,56,56,55,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,86,56,56,86,56,56,57,56,86],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1536 : Band := ⟨1536,#[57,56,57,57,56,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,58,57,57,58,57,57,58,57,58,58,57,58,58,57,58,58,58],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1600 : Band := ⟨1600,#[58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,86,58,58,59,58,58,59,58,59,59,58,59,59,58,59,59,59,59,59,59,59,59,59,59],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1664 : Band := ⟨1664,#[59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,60,59,59,86,59,59,60,59,60,60,59,60,60,59,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1728 : Band := ⟨1728,#[60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,61,60,60,61,60,60,61,60,61,61,60,61,61,60,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61],by decide +kernel⟩

end EricksonFamily.FourSix

end SourceFourSixChunk3

section SourceFourSixChunk4

namespace EricksonFamily.FourSix

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1792 : Band := ⟨1792,#[61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,86,61,61,62,61,61,62,61,62,62,61,62,62,61,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1856 : Band := ⟨1856,#[62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,62,63,62,62,63,62,62,86,62,63,63,62,63,63,62,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1920 : Band := ⟨1920,#[63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,63,64,63,63,64,63,63,64,63,64,64,63,64,64,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band1984 : Band := ⟨1984,#[64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,86,64,64,86,64,64,65,64,65,65,64,65,65,64,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2048 : Band := ⟨2048,#[65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,66,65,65,66,65,65,66,65,66,66,65,66,66,65,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2112 : Band := ⟨2112,#[66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,66,86,66,66,67,66,66,67,66,67,67,66,67,67,66,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2176 : Band := ⟨2176,#[67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,67,68,67,67,86,67,67,68,67,68,68,67,68,68,67,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68],by decide +kernel⟩

end EricksonFamily.FourSix

end SourceFourSixChunk4

section SourceFourSixChunk5

namespace EricksonFamily.FourSix

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2240 : Band := ⟨2240,#[68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,69,68,68,69,68,68,69,68,69,69,68,69,69,68,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2304 : Band := ⟨2304,#[69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,69,86,69,69,70,69,69,70,69,70,70,69,70,70,69,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2368 : Band := ⟨2368,#[70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,71,70,70,71,70,70,71,70,71,71,70,71,71,70,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2432 : Band := ⟨2432,#[71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,71,72,71,71,72,71,71,72,71,72,72,71,72,72,71,72,72,72,72,72,72,72,72,72,72],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2496 : Band := ⟨2496,#[72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,72,86,72,72,73,72,72,73,72,73,73,72,73,73,72,73,73,73],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2560 : Band := ⟨2560,#[73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,73,74,73,73,74,73,73,74,73,74],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2624 : Band := ⟨2624,#[74,73,74,74,73,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74,74],by decide +kernel⟩

end EricksonFamily.FourSix

end SourceFourSixChunk5

section SourceFourSixChunk6

namespace EricksonFamily.FourSix

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2688 : Band := ⟨2688,#[75,74,74,75,74,74,75,74,75,75,74,75,75,74,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75,75],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2752 : Band := ⟨2752,#[75,75,75,75,75,75,75,75,75,75,76,75,75,76,75,75,76,75,76,76,75,76,76,75,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2816 : Band := ⟨2816,#[76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,76,77,76,76,77,76,76,77,76,77,77,76,77,77,76,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2880 : Band := ⟨2880,#[77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,77,78,77,77,78,77,77,78,77,78,78,77,78,78,77,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band2944 : Band := ⟨2944,#[78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,78,79,78,78,79,78,78,79,78,79,79,78,79,79,78,79,79,79,79],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band3008 : Band := ⟨3008,#[79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,79,80,79,79,80],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band3072 : Band := ⟨3072,#[79,79,80,79,80,80,79,80,80,79,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80],by decide +kernel⟩

end EricksonFamily.FourSix

end SourceFourSixChunk6

section SourceFourSixChunk7

namespace EricksonFamily.FourSix

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band3136 : Band := ⟨3136,#[80,80,80,80,80,80,80,80,80,80,80,86,80,80,81,80,80,81,80,81,81,80,81,81,80,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band3200 : Band := ⟨3200,#[81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,82,81,81,82,81,81,82,81,82,82,81,82,82,81,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band3264 : Band := ⟨3264,#[82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,82,83,82,82,83,82,82,83,82,83,83,82,83,83,82,83,83,83,83,83,83],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band3328 : Band := ⟨3328,#[83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,84,83],by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def band3392 : Band := ⟨3392,#[83,84,83,83,84,83,84,84,83,84,84,83],by decide +kernel⟩

end EricksonFamily.FourSix

end SourceFourSixChunk7

section SourceFourSixClassification

namespace EricksonFamily.FourSix

private theorem below {k : Nat} (hk : k<3404) : (∃ n, Layout n k) ↔ k∉gaps := by
  by_cases below0 : k<64
  · have pos : k-0<band0.orders.size := by change k-0<64; omega
    have eq : band0.start+(k-0)=k := by change 0+(k-0)=k; omega
    simpa only [eq] using classification_at band0 pos (by simpa only [eq] using hk)
  by_cases below1 : k<128
  · have pos : k-64<band64.orders.size := by change k-64<64; omega
    have eq : band64.start+(k-64)=k := by change 64+(k-64)=k; omega
    simpa only [eq] using classification_at band64 pos (by simpa only [eq] using hk)
  by_cases below2 : k<192
  · have pos : k-128<band128.orders.size := by change k-128<64; omega
    have eq : band128.start+(k-128)=k := by change 128+(k-128)=k; omega
    simpa only [eq] using classification_at band128 pos (by simpa only [eq] using hk)
  by_cases below3 : k<256
  · have pos : k-192<band192.orders.size := by change k-192<64; omega
    have eq : band192.start+(k-192)=k := by change 192+(k-192)=k; omega
    simpa only [eq] using classification_at band192 pos (by simpa only [eq] using hk)
  by_cases below4 : k<320
  · have pos : k-256<band256.orders.size := by change k-256<64; omega
    have eq : band256.start+(k-256)=k := by change 256+(k-256)=k; omega
    simpa only [eq] using classification_at band256 pos (by simpa only [eq] using hk)
  by_cases below5 : k<384
  · have pos : k-320<band320.orders.size := by change k-320<64; omega
    have eq : band320.start+(k-320)=k := by change 320+(k-320)=k; omega
    simpa only [eq] using classification_at band320 pos (by simpa only [eq] using hk)
  by_cases below6 : k<448
  · have pos : k-384<band384.orders.size := by change k-384<64; omega
    have eq : band384.start+(k-384)=k := by change 384+(k-384)=k; omega
    simpa only [eq] using classification_at band384 pos (by simpa only [eq] using hk)
  by_cases below7 : k<512
  · have pos : k-448<band448.orders.size := by change k-448<64; omega
    have eq : band448.start+(k-448)=k := by change 448+(k-448)=k; omega
    simpa only [eq] using classification_at band448 pos (by simpa only [eq] using hk)
  by_cases below8 : k<576
  · have pos : k-512<band512.orders.size := by change k-512<64; omega
    have eq : band512.start+(k-512)=k := by change 512+(k-512)=k; omega
    simpa only [eq] using classification_at band512 pos (by simpa only [eq] using hk)
  by_cases below9 : k<640
  · have pos : k-576<band576.orders.size := by change k-576<64; omega
    have eq : band576.start+(k-576)=k := by change 576+(k-576)=k; omega
    simpa only [eq] using classification_at band576 pos (by simpa only [eq] using hk)
  by_cases below10 : k<704
  · have pos : k-640<band640.orders.size := by change k-640<64; omega
    have eq : band640.start+(k-640)=k := by change 640+(k-640)=k; omega
    simpa only [eq] using classification_at band640 pos (by simpa only [eq] using hk)
  by_cases below11 : k<768
  · have pos : k-704<band704.orders.size := by change k-704<64; omega
    have eq : band704.start+(k-704)=k := by change 704+(k-704)=k; omega
    simpa only [eq] using classification_at band704 pos (by simpa only [eq] using hk)
  by_cases below12 : k<832
  · have pos : k-768<band768.orders.size := by change k-768<64; omega
    have eq : band768.start+(k-768)=k := by change 768+(k-768)=k; omega
    simpa only [eq] using classification_at band768 pos (by simpa only [eq] using hk)
  by_cases below13 : k<896
  · have pos : k-832<band832.orders.size := by change k-832<64; omega
    have eq : band832.start+(k-832)=k := by change 832+(k-832)=k; omega
    simpa only [eq] using classification_at band832 pos (by simpa only [eq] using hk)
  by_cases below14 : k<960
  · have pos : k-896<band896.orders.size := by change k-896<64; omega
    have eq : band896.start+(k-896)=k := by change 896+(k-896)=k; omega
    simpa only [eq] using classification_at band896 pos (by simpa only [eq] using hk)
  by_cases below15 : k<1024
  · have pos : k-960<band960.orders.size := by change k-960<64; omega
    have eq : band960.start+(k-960)=k := by change 960+(k-960)=k; omega
    simpa only [eq] using classification_at band960 pos (by simpa only [eq] using hk)
  by_cases below16 : k<1088
  · have pos : k-1024<band1024.orders.size := by change k-1024<64; omega
    have eq : band1024.start+(k-1024)=k := by change 1024+(k-1024)=k; omega
    simpa only [eq] using classification_at band1024 pos (by simpa only [eq] using hk)
  by_cases below17 : k<1152
  · have pos : k-1088<band1088.orders.size := by change k-1088<64; omega
    have eq : band1088.start+(k-1088)=k := by change 1088+(k-1088)=k; omega
    simpa only [eq] using classification_at band1088 pos (by simpa only [eq] using hk)
  by_cases below18 : k<1216
  · have pos : k-1152<band1152.orders.size := by change k-1152<64; omega
    have eq : band1152.start+(k-1152)=k := by change 1152+(k-1152)=k; omega
    simpa only [eq] using classification_at band1152 pos (by simpa only [eq] using hk)
  by_cases below19 : k<1280
  · have pos : k-1216<band1216.orders.size := by change k-1216<64; omega
    have eq : band1216.start+(k-1216)=k := by change 1216+(k-1216)=k; omega
    simpa only [eq] using classification_at band1216 pos (by simpa only [eq] using hk)
  by_cases below20 : k<1344
  · have pos : k-1280<band1280.orders.size := by change k-1280<64; omega
    have eq : band1280.start+(k-1280)=k := by change 1280+(k-1280)=k; omega
    simpa only [eq] using classification_at band1280 pos (by simpa only [eq] using hk)
  by_cases below21 : k<1408
  · have pos : k-1344<band1344.orders.size := by change k-1344<64; omega
    have eq : band1344.start+(k-1344)=k := by change 1344+(k-1344)=k; omega
    simpa only [eq] using classification_at band1344 pos (by simpa only [eq] using hk)
  by_cases below22 : k<1472
  · have pos : k-1408<band1408.orders.size := by change k-1408<64; omega
    have eq : band1408.start+(k-1408)=k := by change 1408+(k-1408)=k; omega
    simpa only [eq] using classification_at band1408 pos (by simpa only [eq] using hk)
  by_cases below23 : k<1536
  · have pos : k-1472<band1472.orders.size := by change k-1472<64; omega
    have eq : band1472.start+(k-1472)=k := by change 1472+(k-1472)=k; omega
    simpa only [eq] using classification_at band1472 pos (by simpa only [eq] using hk)
  by_cases below24 : k<1600
  · have pos : k-1536<band1536.orders.size := by change k-1536<64; omega
    have eq : band1536.start+(k-1536)=k := by change 1536+(k-1536)=k; omega
    simpa only [eq] using classification_at band1536 pos (by simpa only [eq] using hk)
  by_cases below25 : k<1664
  · have pos : k-1600<band1600.orders.size := by change k-1600<64; omega
    have eq : band1600.start+(k-1600)=k := by change 1600+(k-1600)=k; omega
    simpa only [eq] using classification_at band1600 pos (by simpa only [eq] using hk)
  by_cases below26 : k<1728
  · have pos : k-1664<band1664.orders.size := by change k-1664<64; omega
    have eq : band1664.start+(k-1664)=k := by change 1664+(k-1664)=k; omega
    simpa only [eq] using classification_at band1664 pos (by simpa only [eq] using hk)
  by_cases below27 : k<1792
  · have pos : k-1728<band1728.orders.size := by change k-1728<64; omega
    have eq : band1728.start+(k-1728)=k := by change 1728+(k-1728)=k; omega
    simpa only [eq] using classification_at band1728 pos (by simpa only [eq] using hk)
  by_cases below28 : k<1856
  · have pos : k-1792<band1792.orders.size := by change k-1792<64; omega
    have eq : band1792.start+(k-1792)=k := by change 1792+(k-1792)=k; omega
    simpa only [eq] using classification_at band1792 pos (by simpa only [eq] using hk)
  by_cases below29 : k<1920
  · have pos : k-1856<band1856.orders.size := by change k-1856<64; omega
    have eq : band1856.start+(k-1856)=k := by change 1856+(k-1856)=k; omega
    simpa only [eq] using classification_at band1856 pos (by simpa only [eq] using hk)
  by_cases below30 : k<1984
  · have pos : k-1920<band1920.orders.size := by change k-1920<64; omega
    have eq : band1920.start+(k-1920)=k := by change 1920+(k-1920)=k; omega
    simpa only [eq] using classification_at band1920 pos (by simpa only [eq] using hk)
  by_cases below31 : k<2048
  · have pos : k-1984<band1984.orders.size := by change k-1984<64; omega
    have eq : band1984.start+(k-1984)=k := by change 1984+(k-1984)=k; omega
    simpa only [eq] using classification_at band1984 pos (by simpa only [eq] using hk)
  by_cases below32 : k<2112
  · have pos : k-2048<band2048.orders.size := by change k-2048<64; omega
    have eq : band2048.start+(k-2048)=k := by change 2048+(k-2048)=k; omega
    simpa only [eq] using classification_at band2048 pos (by simpa only [eq] using hk)
  by_cases below33 : k<2176
  · have pos : k-2112<band2112.orders.size := by change k-2112<64; omega
    have eq : band2112.start+(k-2112)=k := by change 2112+(k-2112)=k; omega
    simpa only [eq] using classification_at band2112 pos (by simpa only [eq] using hk)
  by_cases below34 : k<2240
  · have pos : k-2176<band2176.orders.size := by change k-2176<64; omega
    have eq : band2176.start+(k-2176)=k := by change 2176+(k-2176)=k; omega
    simpa only [eq] using classification_at band2176 pos (by simpa only [eq] using hk)
  by_cases below35 : k<2304
  · have pos : k-2240<band2240.orders.size := by change k-2240<64; omega
    have eq : band2240.start+(k-2240)=k := by change 2240+(k-2240)=k; omega
    simpa only [eq] using classification_at band2240 pos (by simpa only [eq] using hk)
  by_cases below36 : k<2368
  · have pos : k-2304<band2304.orders.size := by change k-2304<64; omega
    have eq : band2304.start+(k-2304)=k := by change 2304+(k-2304)=k; omega
    simpa only [eq] using classification_at band2304 pos (by simpa only [eq] using hk)
  by_cases below37 : k<2432
  · have pos : k-2368<band2368.orders.size := by change k-2368<64; omega
    have eq : band2368.start+(k-2368)=k := by change 2368+(k-2368)=k; omega
    simpa only [eq] using classification_at band2368 pos (by simpa only [eq] using hk)
  by_cases below38 : k<2496
  · have pos : k-2432<band2432.orders.size := by change k-2432<64; omega
    have eq : band2432.start+(k-2432)=k := by change 2432+(k-2432)=k; omega
    simpa only [eq] using classification_at band2432 pos (by simpa only [eq] using hk)
  by_cases below39 : k<2560
  · have pos : k-2496<band2496.orders.size := by change k-2496<64; omega
    have eq : band2496.start+(k-2496)=k := by change 2496+(k-2496)=k; omega
    simpa only [eq] using classification_at band2496 pos (by simpa only [eq] using hk)
  by_cases below40 : k<2624
  · have pos : k-2560<band2560.orders.size := by change k-2560<64; omega
    have eq : band2560.start+(k-2560)=k := by change 2560+(k-2560)=k; omega
    simpa only [eq] using classification_at band2560 pos (by simpa only [eq] using hk)
  by_cases below41 : k<2688
  · have pos : k-2624<band2624.orders.size := by change k-2624<64; omega
    have eq : band2624.start+(k-2624)=k := by change 2624+(k-2624)=k; omega
    simpa only [eq] using classification_at band2624 pos (by simpa only [eq] using hk)
  by_cases below42 : k<2752
  · have pos : k-2688<band2688.orders.size := by change k-2688<64; omega
    have eq : band2688.start+(k-2688)=k := by change 2688+(k-2688)=k; omega
    simpa only [eq] using classification_at band2688 pos (by simpa only [eq] using hk)
  by_cases below43 : k<2816
  · have pos : k-2752<band2752.orders.size := by change k-2752<64; omega
    have eq : band2752.start+(k-2752)=k := by change 2752+(k-2752)=k; omega
    simpa only [eq] using classification_at band2752 pos (by simpa only [eq] using hk)
  by_cases below44 : k<2880
  · have pos : k-2816<band2816.orders.size := by change k-2816<64; omega
    have eq : band2816.start+(k-2816)=k := by change 2816+(k-2816)=k; omega
    simpa only [eq] using classification_at band2816 pos (by simpa only [eq] using hk)
  by_cases below45 : k<2944
  · have pos : k-2880<band2880.orders.size := by change k-2880<64; omega
    have eq : band2880.start+(k-2880)=k := by change 2880+(k-2880)=k; omega
    simpa only [eq] using classification_at band2880 pos (by simpa only [eq] using hk)
  by_cases below46 : k<3008
  · have pos : k-2944<band2944.orders.size := by change k-2944<64; omega
    have eq : band2944.start+(k-2944)=k := by change 2944+(k-2944)=k; omega
    simpa only [eq] using classification_at band2944 pos (by simpa only [eq] using hk)
  by_cases below47 : k<3072
  · have pos : k-3008<band3008.orders.size := by change k-3008<64; omega
    have eq : band3008.start+(k-3008)=k := by change 3008+(k-3008)=k; omega
    simpa only [eq] using classification_at band3008 pos (by simpa only [eq] using hk)
  by_cases below48 : k<3136
  · have pos : k-3072<band3072.orders.size := by change k-3072<64; omega
    have eq : band3072.start+(k-3072)=k := by change 3072+(k-3072)=k; omega
    simpa only [eq] using classification_at band3072 pos (by simpa only [eq] using hk)
  by_cases below49 : k<3200
  · have pos : k-3136<band3136.orders.size := by change k-3136<64; omega
    have eq : band3136.start+(k-3136)=k := by change 3136+(k-3136)=k; omega
    simpa only [eq] using classification_at band3136 pos (by simpa only [eq] using hk)
  by_cases below50 : k<3264
  · have pos : k-3200<band3200.orders.size := by change k-3200<64; omega
    have eq : band3200.start+(k-3200)=k := by change 3200+(k-3200)=k; omega
    simpa only [eq] using classification_at band3200 pos (by simpa only [eq] using hk)
  by_cases below51 : k<3328
  · have pos : k-3264<band3264.orders.size := by change k-3264<64; omega
    have eq : band3264.start+(k-3264)=k := by change 3264+(k-3264)=k; omega
    simpa only [eq] using classification_at band3264 pos (by simpa only [eq] using hk)
  by_cases below52 : k<3392
  · have pos : k-3328<band3328.orders.size := by change k-3328<64; omega
    have eq : band3328.start+(k-3328)=k := by change 3328+(k-3328)=k; omega
    simpa only [eq] using classification_at band3328 pos (by simpa only [eq] using hk)
  have pos : k-3392<band3392.orders.size := by change k-3392<12; omega
  have eq : band3392.start+(k-3392)=k := by change 3392+(k-3392)=k; omega
  simpa only [eq] using classification_at band3392 pos (by simpa only [eq] using hk)

private theorem bounded : gaps.all (fun k => decide (k≤3147))=true := by decide +kernel

theorem classification (k : Nat) : (∃ n, Layout n k) ↔ k∉gaps := by
  by_cases low : k<3404
  · exact below low
  · have impossible : k∉gaps := by
      intro h
      have le := of_decide_eq_true (List.all_eq_true.mp bounded k h)
      omega
    exact ⟨fun _ => impossible,fun _ => tail (by omega)⟩

theorem from_3148 {k : Nat} (high : 3148≤k) : ∃ n, Layout n k := by
  apply (classification k).mpr
  intro h
  have le := of_decide_eq_true (List.all_eq_true.mp bounded k h)
  omega

theorem sharp : ¬∃ n, Layout n 3147 := by
  intro h
  exact (classification 3147).mp h (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shifted_iff (m : Nat) : m ∈ targets ↔ ∃ j ∈ gaps, m=j+1 ∨ m=j+2 := by
  constructor
  · intro h
    have checked : (targets.all fun v => gaps.any fun j => decide (v=j+1 ∨ v=j+2)) = true := by decide +kernel
    obtain ⟨j,hj,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked m h)
    exact ⟨j,hj,of_decide_eq_true ok⟩
  · intro w
    obtain ⟨j,hj,eq⟩ := w
    have checked : (gaps.all fun z => decide (z+1 ∈ targets ∧ z+2 ∈ targets)) = true := by decide +kernel
    obtain ⟨h1,h2⟩ := of_decide_eq_true (List.all_eq_true.mp checked j hj)
    rcases eq with rfl | rfl
    · exact h1
    · exact h2

set_option maxRecDepth 8192 in
theorem counts : gaps.length=226 ∧ targets.length=432 := by decide +kernel

end EricksonFamily.FourSix

end SourceFourSixClassification

section SourcePalette432Dispatch

namespace Erickson432
open EricksonFamily.FourSix EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem failed_shift {c m h : Nat} (no : ¬(m-h∈gaps ∧ c-h∉gaps)) :
    m-h ∉ gaps ∨ c-h ∈ gaps := by
  by_cases gap : m-h∈gaps
  · exact Or.inr (Classical.byContradiction (fun miss => no ⟨gap,miss⟩))
  · exact Or.inl gap

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem target_lower {m : Nat} (hm : m∈targets) : 3 ≤ m := by
  have lower : targets.all (fun j => decide (3≤j)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp lower m hm)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- A failed admissible shift forces the full color count to be one of 432 row keys. -/
private theorem sparse_key {c m : Nat} (hm : m∈targets) (mc : m<c)
    (one : ¬(m-1∈gaps ∧ c-1∉gaps)) (two : ¬(m-2∈gaps ∧ c-2∉gaps)) : c∈targets := by
  have low := target_lower hm
  obtain ⟨j,hj,eq | eq⟩ := (shifted_iff m).mp hm
  · have gap : m-1∈gaps := by simpa [eq] using hj
    have belongs : c-1∈gaps := Classical.byContradiction (fun miss => one ⟨gap,miss⟩)
    exact (shifted_iff c).mpr ⟨c-1,belongs,Or.inl (by omega)⟩
  · have gap : m-2∈gaps := by simpa [eq] using hj
    have belongs : c-2∈gaps := Classical.byContradiction (fun miss => two ⟨gap,miss⟩)
    exact (shifted_iff c).mpr ⟨c-2,belongs,Or.inr (by omega)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- Reduce all greater full palettes at each of the 432 target counts to four
certified cases. The finite branch uses only homogeneous coloring templates. -/
theorem dispatch {Q : Nat → Nat → Prop}
    (all77 : ∀ {c m : Nat}, m∈EricksonXorArithmetic.forbidden → m<c → Q c m)
    (sixteen : ∀ {c : Nat}, 16<c → Q c 16)
    (shift : ∀ {c m h : Nat}, 4≤c → 3 ≤ m → m<c → (h=1 ∨ h=2) →
      c-h∉gaps → m-h∈gaps → Q c m)
    (hom : ∀ {w : Template} {c m : Nat}, Fits w c m → Q c m)
    {c m : Nat} (hm : m∈targets) (mc : m<c) : Q c m := by
  by_cases prior : m∈EricksonXorArithmetic.forbidden
  · exact all77 prior mc
  by_cases eq : m=16
  · subst m
    exact sixteen mc
  have low := target_lower hm
  by_cases one : m-1∈gaps ∧ c-1∉gaps
  · exact shift (h:=1) (by omega) low mc (Or.inl rfl) one.2 one.1
  by_cases two : m-2∈gaps ∧ c-2∉gaps
  · exact shift (h:=2) (by omega) low mc (Or.inr rfl) two.2 two.1
  have needed : requiredAt m (gaps.contains (c-1)) (gaps.contains (c-2)) = true := by
    simp [requiredAt,prior,eq]
    exact ⟨failed_shift one, failed_shift two⟩
  have bit : (rowMask c).testBit m = true := by
    rw [rowMask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,mask_bit hm]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true mc, needed⟩
  obtain ⟨w,hw⟩ := sparse_cover (sparse_key hm mc one two) m bit
  exact hom hw

end Erickson432

end SourcePalette432Dispatch

section SourceThreeFourSix

namespace EricksonFamily.ThreeFourSix

/-- A monochrome triple, a four-point square and a six-point cube subset
have deficits 2, 3 and 8; all edges between distinct blocks have private colors. -/
def Layout (n k : Nat) : Prop :=
  ∃ a b e : Nat, 3*a+4*b+6*e≤n ∧ k+2*a+3*b+8*e=triangle n

theorem no_fourteen (n : Nat) : ¬ Layout n 14 := by
  rintro ⟨a,b,e,cap,total⟩
  have small : n≤7 := by
    by_cases lo : n≤7
    · exact lo
    · have scaled := Nat.mul_le_mul_left n (show 7≤n-1 by omega)
      rw [Nat.mul_comm n 7] at scaled
      unfold triangle at total
      omega
  have nvals : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases nvals with h | h | h | h | h | h | h | h <;> subst n <;> simp [triangle] at total <;> omega

end EricksonFamily.ThreeFourSix

end SourceThreeFourSix

section SourcePattern

namespace EricksonFamily

/-- A finite coloring with an exact palette description for every subset. -/
structure Pattern (V C : Type) [Fintype V] [Fintype C] where
  edge : V → V → Option C
  symm : ∀ u v, edge u v = edge v u
  colored : ∀ u v, u ≠ v → ∃ z, edge u v = some z
  palette : Finset V → Finset C
  mem : ∀ S z, z ∈ palette S ↔ ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ edge u v = some z
  full : palette Finset.univ = Finset.univ
  spec : ∀ S, Spec S.card (palette S).card

end EricksonFamily

end SourcePattern

section SourceIndexedModel

namespace EricksonFamily.Indexed

/-- A finite coloring with an exact palette description for every subset. -/
structure Model (R : Nat → Nat → Prop) (V C : Type) [Fintype V] [Fintype C] where
  edge : V → V → Option C
  symm : ∀ u v, edge u v = edge v u
  colored : ∀ u v, u ≠ v → ∃ z, edge u v = some z
  palette : Finset V → Finset C
  mem : ∀ S z, z ∈ palette S ↔ ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ edge u v = some z
  full : palette Finset.univ = Finset.univ
  spec : ∀ S, R S.card (palette S).card

/-- Retain the graph and strengthen or change its description of the palette. -/
def ofPattern {R : Nat → Nat → Prop} {V C : Type} [Fintype V] [Fintype C]
    (p : EricksonFamily.Pattern V C) (property : ∀ S, R S.card (p.palette S).card) :
    Model R V C :=
  ⟨p.edge,p.symm,p.colored,p.palette,p.mem,p.full,property⟩

end EricksonFamily.Indexed

end SourceIndexedModel

section SourceIndexedJoin

namespace EricksonFamily.Indexed

open Finset

variable {L R T : Nat → Nat → Prop}
variable {V W C D : Type} [Fintype V] [Fintype W] [Fintype C] [Fintype D]

private def joinEdge (a : Model L V C) (b : Model R W D) :
    V ⊕ W → V ⊕ W → Option (C ⊕ (D ⊕ (V × W)))
  | .inl u, .inl v => (a.edge u v).map Sum.inl
  | .inr u, .inr v => (b.edge u v).map (Sum.inr ∘ Sum.inl)
  | .inl u, .inr v => some (.inr (.inr (u,v)))
  | .inr v, .inl u => some (.inr (.inr (u,v)))

private def joinPalette (a : Model L V C) (b : Model R W D) (S : Finset (V ⊕ W)) :
    Finset (C ⊕ (D ⊕ (V × W))) :=
  (a.palette S.toLeft).disjSum ((b.palette S.toRight).disjSum (S.toLeft ×ˢ S.toRight))

private theorem join_mem (a : Model L V C) (b : Model R W D) (S : Finset (V ⊕ W))
    (z : C ⊕ (D ⊕ (V × W))) : z ∈ joinPalette a b S ↔
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ joinEdge a b u v = some z := by
  constructor
  · intro h
    cases z with
    | inl k =>
      have hk := (a.mem S.toLeft k).mp (Finset.inl_mem_disjSum.mp h)
      obtain ⟨u,hu,v,hv,diff,edge⟩ := hk
      exact ⟨.inl u,Finset.mem_toLeft.mp hu,.inl v,Finset.mem_toLeft.mp hv,
        fun eq => diff (Sum.inl.inj eq),by simp [joinEdge,edge]⟩
    | inr k =>
      have hk := Finset.inr_mem_disjSum.mp h
      cases k with
      | inl l =>
        obtain ⟨u,hu,v,hv,diff,edge⟩ :=
          (b.mem S.toRight l).mp (Finset.inl_mem_disjSum.mp hk)
        exact ⟨.inr u,Finset.mem_toRight.mp hu,.inr v,Finset.mem_toRight.mp hv,
          fun eq => diff (Sum.inr.inj eq),by simp [joinEdge,edge]⟩
      | inr xy =>
        have mem := Finset.mem_product.mp (Finset.inr_mem_disjSum.mp hk)
        exact ⟨.inl xy.1,Finset.mem_toLeft.mp mem.1,.inr xy.2,
          Finset.mem_toRight.mp mem.2,by simp,rfl⟩
  · rintro ⟨u,hu,v,hv,diff,edge⟩
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        obtain ⟨k,hk⟩ := a.colored u v (fun eq => diff (congrArg Sum.inl eq))
        simp only [joinEdge,hk,Option.map_some,Option.some.injEq] at edge
        subst z
        apply Finset.inl_mem_disjSum.mpr
        exact (a.mem _ _).mpr ⟨u,Finset.mem_toLeft.mpr hu,v,Finset.mem_toLeft.mpr hv,
          fun eq => diff (congrArg Sum.inl eq),hk⟩
      | inr v =>
        change some (Sum.inr (Sum.inr (u,v))) = some z at edge
        have eq := Option.some.inj edge
        subst z
        exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr
          (Finset.mem_product.mpr ⟨Finset.mem_toLeft.mpr hu,Finset.mem_toRight.mpr hv⟩))
    | inr u =>
      cases v with
      | inl v =>
        change some (Sum.inr (Sum.inr (v,u))) = some z at edge
        have eq := Option.some.inj edge
        subst z
        exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr
          (Finset.mem_product.mpr ⟨Finset.mem_toLeft.mpr hv,Finset.mem_toRight.mpr hu⟩))
      | inr v =>
        obtain ⟨k,hk⟩ := b.colored u v (fun eq => diff (congrArg Sum.inr eq))
        simp only [joinEdge,hk,Option.map_some,Function.comp_apply,Option.some.injEq] at edge
        subst z
        exact Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr
          ((b.mem _ _).mpr ⟨u,Finset.mem_toRight.mpr hu,v,Finset.mem_toRight.mpr hv,
            fun eq => diff (congrArg Sum.inr eq),hk⟩))

/-- Keep internal colors disjoint and give each cross edge its own color. -/
def join (a : Model L V C) (b : Model R W D)
    (closed : ∀ {n k m l}, L n k → R m l → T (n+m) (k+l+n*m)) : Model T (V ⊕ W) (C ⊕ (D ⊕ (V × W))) where
  edge := joinEdge a b
  symm := by
    intro u v
    cases u with
    | inl u =>
      cases v with
      | inl v => exact congrArg (Option.map Sum.inl) (a.symm u v)
      | inr v => rfl
    | inr u =>
      cases v with
      | inl v => rfl
      | inr v => exact congrArg (Option.map (Sum.inr ∘ Sum.inl)) (b.symm u v)
  colored := by
    intro u v ne
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        obtain ⟨k,h⟩ := a.colored u v (fun eq => ne (congrArg Sum.inl eq))
        exact ⟨.inl k,by simp [joinEdge,h]⟩
      | inr v => exact ⟨.inr (.inr (u,v)),rfl⟩
    | inr u =>
      cases v with
      | inl v => exact ⟨.inr (.inr (v,u)),rfl⟩
      | inr v =>
        obtain ⟨k,h⟩ := b.colored u v (fun eq => ne (congrArg Sum.inr eq))
        exact ⟨.inr (.inl k),by simp [joinEdge,h]⟩
  palette := joinPalette a b
  mem := join_mem a b
  full := by simp [joinPalette,a.full,b.full]
  spec := by
    intro S
    have h := closed (a.spec S.toLeft) (b.spec S.toRight)
    rw [Finset.card_toLeft_add_card_toRight] at h
    simpa only [joinPalette,Finset.card_disjSum,Finset.card_product,Nat.add_assoc] using h

end EricksonFamily.Indexed

end SourceIndexedJoin

section SourceAnchorStock

open scoped Sym2
open Finset

namespace EricksonUpper.Anchors

set_option maxHeartbeats 2000000 in
/-- Convert a finite anchor coloring that never sees exactly d internal colors
into an infinite example. The shift b specifies whether the edges from an
anchor to the infinite tail have a separate shared color. -/
theorem avoid_from_anchors {n k d b : Nat} (budget : n≤2*(k+b+1)) (nb : 0<n)
    (shift : b≤1) (pos : 0<d) (shade : Fin n → Fin n → Fin k)
    (sym : ∀ i j, shade i j=shade j i)
    (onto : ∀ z, ∃ i j, i≠j ∧ shade i j=z)
    (avoid : ∀ (A : Fin n → Prop) (S : Finset (Fin k)),
      (∀ z, z∈S ↔ ∃ i, A i ∧ ∃ j, A j ∧ i≠j ∧ shade i j=z) → S.card≠d) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P (k+b+1) (d+b+1) := by
  classical
  let base : Fin (k+b+1) := ⟨0,by omega⟩
  let mark : Fin (k+b+1) := ⟨b,by omega⟩
  let lift (z : Fin k) : Fin (k+b+1) := ⟨z.val+b+1,by have := z.isLt; omega⟩
  have inj : Function.Injective lift := by
    intro x y h
    have h' := congrArg Fin.val h
    apply Fin.ext
    change x.val+b+1=y.val+b+1 at h'
    omega
  let edge : Option (Fin n) → Option (Fin n) → Fin (k+b+1)
    | none, none => base
    | some _, none => mark
    | none, some _ => mark
    | some i, some j => lift (shade i j)
  have edgeSym (i j) : edge i j=edge j i := by
    cases i <;> cases j <;> simp [edge,sym]
  let code : Sym2 (Option (Fin n)) → Fin (k+b+1) := Sym2.lift ⟨edge,edgeSym⟩
  let pal (U : Finset (Option (Fin n))) := insert base
    (((U ×ˢ U).filter fun p => p.1≠p.2).image fun p => edge p.1 p.2)
  have pm (U : Finset (Option (Fin n))) (z : Fin (k+b+1)) :
      z∈pal U ↔ z=base ∨ ∃ u∈U, ∃ v∈U, u≠v ∧ edge u v=z := by
    constructor
    · intro hz
      rcases Finset.mem_insert.mp hz with hb | hi
      · exact Or.inl hb
      · obtain ⟨⟨u,v⟩, huv, he⟩ := Finset.mem_image.mp hi
        obtain ⟨hm,hne⟩ := Finset.mem_filter.mp huv
        obtain ⟨hu,hv⟩ := Finset.mem_product.mp hm
        exact Or.inr ⟨u,hu,v,hv,hne,he⟩
    · rintro (hb | ⟨u,hu,v,hv,hne,he⟩)
      · exact Finset.mem_insert.mpr (Or.inl hb)
      · apply Finset.mem_insert.mpr
        right
        apply Finset.mem_image.mpr
        exact ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩,hne⟩,he⟩
  let core (U : Finset (Option (Fin n))) := (univ : Finset (Fin k)).filter
    (fun z => ∃ i, some i∈U ∧ ∃ j, some j∈U ∧ i≠j ∧ shade i j=z)
  have cm (U : Finset (Option (Fin n))) (z : Fin k) :
      z∈core U ↔ ∃ i, some i∈U ∧ ∃ j, some j∈U ∧ i≠j ∧ shade i j=z := by
    simp only [core,mem_filter,mem_univ,true_and]
  let extra : Finset (Fin (k+b+1)) := {base,mark}
  have esize : extra.card=b+1 := by
    by_cases zero : b=0
    · have e : mark=base := by apply Fin.ext; exact zero
      simp [extra,e,zero]
    · have ne : base≠mark := by
        intro eq
        exact zero (congrArg Fin.val eq).symm
      rw [show extra.card=2 from Finset.card_pair ne]
      omega
  have pd (U : Finset (Option (Fin n))) : Disjoint extra ((core U).image lift) := by
    apply Finset.disjoint_left.mpr
    intro z ez iz
    obtain ⟨v,_,rfl⟩ := mem_image.mp iz
    have cases : lift v=base ∨ lift v=mark := by simpa only [extra,mem_insert,mem_singleton] using ez
    rcases cases with eq | eq <;> have hi := congrArg Fin.val eq
    · change v.val+b+1=0 at hi
      omega
    · change v.val+b+1=b at hi
      omega
  have palette (U : Finset (Option (Fin n))) (hn : none∈U) (i : Fin n) (hi : some i∈U) :
      pal U=extra ∪ (core U).image lift := by
    ext z
    rw [pm,mem_union,mem_image]
    change _ ↔ (z∈({base,mark} : Finset _) ∨ ∃ v∈core U, lift v=z)
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro (rfl | ⟨u,hu,v,hv,uv,rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · cases u with
        | none =>
          cases v with
          | none => exact (uv rfl).elim
          | some t => exact Or.inl (Or.inr rfl)
        | some a =>
          cases v with
          | none => exact Or.inl (Or.inr rfl)
          | some t =>
            exact Or.inr ⟨shade a t,(cm U _).mpr ⟨a,hu,t,hv,fun eq => uv (congrArg some eq),rfl⟩,rfl⟩
    · rintro ((rfl | rfl) | ⟨v,hv,rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨none,hn,some i,hi,by simp,rfl⟩
      · obtain ⟨a,ha,t,ht,ne,rfl⟩ := (cm U _).mp hv
        exact Or.inr ⟨some a,ha,some t,ht,fun eq => ne (Option.some.inj eq),rfl⟩
  apply OMA.R_opg_exact_colorings_of_graphs_R2.avoid_iff_finite.mpr
  refine ⟨n,budget,code,?_,?_⟩
  · change pal univ=univ
    let i : Fin n := ⟨0,nb⟩
    rw [palette univ (mem_univ _) i (mem_univ _)]
    apply Finset.eq_univ_of_forall
    intro z
    by_cases small : z.val≤b
    · apply mem_union.mpr
      left
      have dis : z.val=0 ∨ z.val=b := by omega
      rcases dis with e | e
      · exact mem_insert.mpr (Or.inl (Fin.ext e))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Fin.ext e)))
    · let v : Fin k := ⟨z.val-(b+1),by have := z.isLt; omega⟩
      obtain ⟨a,t,ne,eq⟩ := onto v
      apply mem_union.mpr
      right
      apply mem_image.mpr
      refine ⟨v,(cm univ _).mpr ⟨a,mem_univ _,t,mem_univ _,ne,eq⟩,?_⟩
      apply Fin.ext
      change z.val-(b+1)+b+1=z.val
      omega
  · intro U hn
    change (pal U).card ≠ d+b+1
    by_cases live : ∃ i, some i∈U
    · obtain ⟨i,hi⟩ := live
      rw [palette U hn i hi, Finset.card_union_of_disjoint (pd U),esize,card_image_of_injective _ inj]
      have bound := avoid (fun a => some a∈U) (core U) (cm U)
      omega
    · have singleton : pal U={base} := by
        ext z
        rw [pm,mem_singleton]
        refine ⟨?_,Or.inl⟩
        rintro (e | ⟨u,hu,v,hv,ne,_⟩)
        · exact e
        · cases u with
          | some a => exact (live ⟨a,hu⟩).elim
          | none =>
            cases v with
            | none => exact (ne rfl).elim
            | some a => exact (live ⟨a,hv⟩).elim
      rw [singleton,card_singleton]
      omega

end EricksonUpper.Anchors

end SourceAnchorStock

section SourceIndexedTransport

namespace EricksonFamily.Indexed

open Finset

theorem avoid_model {R : Nat → Nat → Prop} {V C : Type} [Fintype V] [Fintype C]
    (p : Model R V C) {d b : Nat} (budget : Fintype.card V≤2*(Fintype.card C+b+1))
    (nv : 0<Fintype.card V) (kc : 0<Fintype.card C) (hb : b≤1)
    (hd : 0<d) (gap : ∀ t, ¬R t d) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P (Fintype.card C+b+1) (d+b+1) := by
  classical
  let vi := Fintype.equivFin V
  let ci := Fintype.equivFin C
  let shade (i j : Fin (Fintype.card V)) :=
    ((p.edge (vi.symm i) (vi.symm j)).map ci).getD ⟨0,kc⟩
  have shade_of {u v : V} {z : C} (e : p.edge u v=some z) :
      shade (vi u) (vi v)=ci z := by simp [shade,e]
  apply EricksonUpper.Anchors.avoid_from_anchors budget nv hb hd shade
  · intro i j
    dsimp only [shade]
    rw [p.symm (vi.symm i) (vi.symm j)]
  · intro z
    have hz : ci.symm z ∈ p.palette univ := by rw [p.full]; exact mem_univ _
    obtain ⟨u,_,v,_,ne,he⟩ := (p.mem _ _).mp hz
    exact ⟨vi u,vi v,vi.injective.ne ne,by simpa using shade_of he⟩
  · intro A S hs eq
    let U := (univ : Finset V).filter (fun v => A (vi v))
    have inU (v : V) : v∈U ↔ A (vi v) := by simp [U]
    have same : S = (p.palette U).map ci.toEmbedding := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,hi,j,hj,ne,he⟩ := (hs z).mp hz
        let u := vi.symm i
        let v := vi.symm j
        have uv : u≠v := fun e => ne (vi.symm.injective e)
        obtain ⟨w,hw⟩ := p.colored u v uv
        have uw : u∈U := (inU u).mpr (by simpa [u] using hi)
        have vw : v∈U := (inU v).mpr (by simpa [v] using hj)
        have c : ci w=z := by
          calc
            ci w = shade (vi u) (vi v) := (shade_of hw).symm
            _ = z := by simpa [u,v] using he
        exact Finset.mem_map.mpr ⟨w,(p.mem _ _).mpr ⟨u,uw,v,vw,uv,hw⟩,c⟩
      · intro hz
        obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨u,hu,v,hv,ne,he⟩ := (p.mem U w).mp hw
        exact (hs _).mpr ⟨vi u,(inU u).mp hu,vi v,(inU v).mp hv,vi.injective.ne ne,shade_of he⟩
    rw [same,Finset.card_map] at eq
    exact gap U.card (eq ▸ p.spec U)

end EricksonFamily.Indexed

end SourceIndexedTransport

section SourceIndexedRealized

namespace EricksonFamily.Indexed

inductive Realized (R : Nat → Nat → Prop) : Nat → Nat → Prop where
  | ofModel {V C : Type} [Fintype V] [Fintype C] (p : Model R V C) :
    Realized R (Fintype.card V) (Fintype.card C)

theorem of_fin {R : Nat → Nat → Prop} {n k : Nat} (h : Nonempty (Model R (Fin n) (Fin k))) :
    Realized R n k := by
  obtain ⟨p⟩ := h
  simpa only [Fintype.card_fin] using Realized.ofModel p

theorem join_realized {L R T : Nat → Nat → Prop} {n k m l : Nat}
    (closed : ∀ {i j s t}, L i j → R s t → T (i+s) (j+t+i*s))
    (a : Realized L n k) (b : Realized R m l) : Realized T (n+m) (k+l+n*m) := by
  cases a with
  | ofModel a =>
    cases b with
    | ofModel b =>
      simpa only [Fintype.card_sum,Fintype.card_prod,Nat.add_assoc] using
        Realized.ofModel (join a b closed)

theorem trivial_realized {R : Nat → Nat → Prop} (hz : R 0 0) (ho : R 1 0)
    {n : Nat} (small : n≤1) : Realized R n 0 := by
  apply of_fin
  refine ⟨{ edge := fun _ _ => none, symm := fun _ _ => rfl, palette := fun _ => ∅,
            colored := ?_, mem := ?_, full := ?_, spec := ?_ }⟩
  · intro i j h
    exact (h (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim
  · intro S z; exact Fin.elim0 z
  · ext z; exact Fin.elim0 z
  · intro S
    have sz := Finset.card_le_univ S
    simp only [Fintype.card_fin] at sz
    have dis : S.card=0 ∨ S.card=1 := by omega
    rcases dis with h | h
    · simpa only [h,Finset.card_empty] using hz
    · simpa only [h,Finset.card_empty] using ho

theorem avoid {R : Nat → Nat → Prop} {n k d b : Nat} (real : Realized R n k)
    (budget : n≤2*(k+b+1)) (nv : 0<n) (kc : 0<k) (hb : b≤1)
    (hd : 0<d) (gap : ∀ t, ¬R t d) : ¬ OMA.S_opg_exact_colorings_of_graphs.P (k+b+1) (d+b+1) := by
  cases real with
  | ofModel p => exact avoid_model p budget nv kc hb hd gap

end EricksonFamily.Indexed

end SourceIndexedRealized

section SourceCubeBlocks

namespace EricksonXor

/-- Exact palette cardinalities of all 256 subsets of an eight-point XOR cube.
A nonzero color z occurs precisely when the subset contains both i and i XOR z. -/
theorem mask_spectrum (mask : Nat) (small : mask<256) :
    let t := ((List.range 8).filter (fun i => mask.testBit i)).length
    let z := ((List.range 7).filter (fun j => (List.range 8).any fun i =>
      mask.testBit i && mask.testBit (i ^^^ (j+1)))).length
    (t,z) ∈ [(0,0),(1,0),(2,1),(3,3),(4,3),(4,6),(5,7),(6,7),(7,7),(8,7)] := by
  let t (m : Nat) := ((List.range 8).filter (fun i => m.testBit i)).length
  let z (m : Nat) := ((List.range 7).filter (fun j => (List.range 8).any fun i =>
    m.testBit i && m.testBit (i ^^^ (j+1)))).length
  let vals : List (Nat × Nat) := [(0,0),(1,0),(2,1),(3,3),(4,3),(4,6),(5,7),(6,7),(7,7),(8,7)]
  let good (m : Nat) := decide ((t m,z m)∈vals)
  change (t mask,z mask)∈vals
  have all : (List.range 256).all good=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all mask (List.mem_range.mpr small))

theorem deficit_of_spectrum {t z : Nat}
    (h : (t,z) ∈ [(0,0),(1,0),(2,1),(3,3),(4,3),(4,6),(5,7),(6,7),(7,7),(8,7)]) :
    ∃ a b e d : Nat, t*(t-1)/2=z+3*a+8*b+14*e+21*d ∧ 4*a+6*b+7*e+8*d≤t := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨1,0,0,0,by decide⟩
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨1,0,0,0,by decide⟩
  · exact ⟨0,1,0,0,by decide⟩
  · exact ⟨0,0,1,0,by decide⟩
  · exact ⟨0,0,0,1,by decide⟩

end EricksonXor

namespace EricksonXor

/-- Encode an arbitrary subset of the eight numeric labels as one mask. -/
theorem encode8 (p : Fin 8 → Bool) : ∃ m < 256, ∀ i : Fin 8, m.testBit i.val=p i := by
  let digits (a b c d e f g h : Bool) := [a,b,c,d,e,f,g,h]
  let encode (a b c d e f g h : Bool) := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+
    16*e.toNat+32*f.toNat+64*g.toNat+128*h.toNat
  have checked : ∀ a b c d e f g h : Bool,
      encode a b c d e f g h<256 ∧ ∀ i : Fin 8,
        (encode a b c d e f g h).testBit i.val=(digits a b c d e f g h)[i.val]! := by
    decide +kernel
  have s := checked (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)
  refine ⟨_,s.1,fun i => (s.2 i).trans ?_⟩
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl
  | ⟨i+8,h⟩ => omega

/-- XOR stays in the cube, is involutive in its second operand and vanishes
only on a repeated label. -/
theorem xor_small (i j : Nat) (li : i<8) (lj : j<8) :
    (i ^^^ j)<8 ∧ (i ^^^ (i ^^^ j))=j ∧ ((i ^^^ j)=0 ↔ i=j) := by
  have v : ∀ a b : Fin 8, (a.val ^^^ b.val)<8 ∧ (a.val ^^^ (a.val ^^^ b.val))=b.val ∧
      ((a.val ^^^ b.val)=0 ↔ a.val=b.val) := by decide +kernel
  exact v ⟨i,li⟩ ⟨j,lj⟩

theorem prefix_data {n c : Nat}
    (shape : (n=4 ∧ c=3) ∨ (n=6 ∧ c=7) ∨ (n=7 ∧ c=7) ∨ (n=8 ∧ c=7)) :
    n≤8 ∧ c≤7 ∧
    (∀ i j : Fin n, i≠j → 1 ≤ (i.val ^^^ j.val) ∧ (i.val ^^^ j.val) ≤ c) ∧
    (∀ z : Fin c, ∃ i j : Fin n, i≠j ∧ (i.val ^^^ j.val)=z.val+1) := by
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

end EricksonXor

namespace EricksonXor
open Finset

/-- The full spectrum on an arbitrary vertex subset of the three-dimensional XOR cube. -/
theorem cube_spectrum (A C : Finset (Fin 8))
    (hc : ∀ z, z∈C ↔ ∃ i∈A, ∃ j∈A, i≠j ∧ (i.val ^^^ j.val)=z.val) :
    (A.card,C.card) ∈ [(0,0),(1,0),(2,1),(3,3),(4,3),(4,6),(5,7),(6,7),(7,7),(8,7)] := by
  classical
  obtain ⟨m,small,bits⟩ := encode8 (fun i => decide (i∈A))
  have live (i : Fin 8) : m.testBit i.val=true ↔ i∈A := by simp only [bits,decide_eq_true_eq]
  let L := (List.range 8).filter (fun i => m.testBit i)
  let hit (z : Nat) := (List.range 8).any fun i => m.testBit i && m.testBit (i ^^^ z)
  let R := (List.range 7).filter (fun j => hit (j+1))
  have veq : A.image Fin.val = L.toFinset := by
    ext i
    simp only [Finset.mem_image,List.mem_toFinset,L,List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.isLt,(live v).mpr hv⟩
    · rintro ⟨lo,bi⟩
      exact ⟨⟨i,lo⟩,(live ⟨i,lo⟩).mp bi,rfl⟩
  have nonzero (z : Fin 8) (hz : z∈C) : 0<z.val := by
    obtain ⟨i,_,j,_,ne,eq⟩ := (hc z).mp hz
    have h := (xor_small _ _ i.isLt j.isLt).2.2
    have nz : i.val≠j.val := fun e => ne (Fin.ext e)
    omega
  have occurs (z : Fin 8) (nz : 0<z.val) : z∈C ↔ hit z.val=true := by
    constructor
    · intro zmem
      obtain ⟨i,hi,j,hj,_,eq⟩ := (hc z).mp zmem
      have rhs : (i.val ^^^ z.val)=j.val := by
        rw [← eq]
        exact (xor_small _ _ i.isLt j.isLt).2.1
      apply List.any_eq_true.mpr
      exact ⟨i.val,List.mem_range.mpr i.isLt,Bool.and_eq_true_iff.mpr
        ⟨(live i).mpr hi,by rw [rhs];exact (live j).mpr hj⟩⟩
    · intro good
      obtain ⟨i,mem,both⟩ := List.any_eq_true.mp good
      have ib := List.mem_range.mp mem
      let a : Fin 8 := ⟨i,ib⟩
      let b : Fin 8 := ⟨i ^^^ z.val,(xor_small _ _ ib z.isLt).1⟩
      obtain ⟨ba,bb⟩ := Bool.and_eq_true_iff.mp both
      have eq : (a.val ^^^ b.val)=z.val := (xor_small _ _ ib z.isLt).2.1
      have ne : a≠b := by
        intro e
        rw [e,Nat.xor_self] at eq
        omega
      exact (hc z).mpr ⟨a,(live a).mp ba,b,(live b).mp bb,ne,eq⟩
  have ceq : C.image Fin.val = R.toFinset.image Nat.succ := by
    ext s
    simp only [Finset.mem_image,List.mem_toFinset,R,List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨z,hz,rfl⟩
      have nz := nonzero z hz
      have eq : z.val-1+1=z.val := by omega
      refine ⟨z.val-1,⟨by have := z.isLt;omega,?_⟩,eq⟩
      rw [eq]
      exact (occurs z nz).mp hz
    · rintro ⟨u,⟨hu,uh⟩,rfl⟩
      let z : Fin 8 := ⟨u+1,by omega⟩
      exact ⟨z,(occurs z (Nat.zero_lt_succ u)).mpr uh,rfl⟩
  have atot : A.card=L.length := by
    rw [← Finset.card_image_of_injective A Fin.val_injective,veq]
    exact List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)
  have ctot : C.card=R.length := by
    rw [← Finset.card_image_of_injective C Fin.val_injective,ceq,
      Finset.card_image_of_injective _ (fun _ _ eq => Nat.succ.inj eq)]
    exact List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)
  rw [atot,ctot]
  exact mask_spectrum m small

theorem cube_deficit (A C : Finset (Fin 8))
    (hc : ∀ z, z∈C ↔ ∃ i∈A, ∃ j∈A, i≠j ∧ (i.val ^^^ j.val)=z.val) :
    ∃ a b e d : Nat, A.card*(A.card-1)/2=C.card+3*a+8*b+14*e+21*d ∧
      4*a+6*b+7*e+8*d≤A.card :=
  deficit_of_spectrum (cube_spectrum A C hc)

end EricksonXor

namespace EricksonXor
open Finset
open EricksonFamily

/-- XOR on a prefix of the binary cube, using exactly its nonzero differences as colors. -/
theorem prefix_pattern {n c : Nat}
    (shape : (n=4 ∧ c=3) ∨ (n=6 ∧ c=7) ∨ (n=7 ∧ c=7) ∨ (n=8 ∧ c=7)) :
    Nonempty (Pattern (Fin n) (Fin c)) := by
  classical
  obtain ⟨n8,c7,bounds,onto⟩ := prefix_data shape
  have edgeIndexLt (u v : Fin n) (ne : u ≠ v) : (u.val ^^^ v.val) - 1 < c := by
    obtain ⟨lo, hi⟩ := bounds u v ne
    omega
  let edge (u v : Fin n) : Option (Fin c) :=
    if eq : u = v then none else some ⟨(u.val ^^^ v.val) - 1, edgeIndexLt u v eq⟩
  have symm (u v : Fin n) : edge u v=edge v u := by
    by_cases eq : u=v
    · subst v; rfl
    · simp only [edge,dif_neg eq,dif_neg (Ne.symm eq),Option.some.injEq]
      apply Fin.ext
      exact congrArg (fun k : Nat => k-1) (Nat.xor_comm u.val v.val)
  have color (u v : Fin n) (ne : u≠v) (z : Fin c) :
      edge u v=some z ↔ (u.val ^^^ v.val)=z.val+1 := by
    simp only [edge,dif_neg ne,Option.some.injEq]
    have bound := bounds u v ne
    constructor
    · intro e
      have h := congrArg Fin.val e
      change (u.val ^^^ v.val)-1=z.val at h
      omega
    · intro e
      apply Fin.ext
      change (u.val ^^^ v.val)-1=z.val
      omega
  let pal (S : Finset (Fin n)) := (univ : Finset (Fin c)).filter
    (fun z => ∃ u∈S, ∃ v∈S, u≠v ∧ (u.val ^^^ v.val)=z.val+1)
  have hit (S : Finset (Fin n)) (z : Fin c) :
      z∈pal S ↔ ∃ u∈S, ∃ v∈S, u≠v ∧ (u.val ^^^ v.val)=z.val+1 := by
    simp only [pal,mem_filter,mem_univ,true_and]
  let vi (u : Fin n) : Fin 8 := ⟨u.val,Nat.lt_of_lt_of_le u.isLt n8⟩
  let ci (z : Fin c) : Fin 8 := ⟨z.val+1,by have := z.isLt; omega⟩
  have vi_inj : Function.Injective vi := by
    intro u v h
    exact Fin.ext (congrArg (fun w : Fin 8 => w.val) h)
  have ci_inj : Function.Injective ci := by
    intro s t e
    have h := congrArg Fin.val e
    change s.val+1=t.val+1 at h
    exact Fin.ext (by omega)
  refine ⟨⟨edge,symm,?_,pal,?_,?_,?_⟩⟩
  · intro u v ne
    let z : Fin c := ⟨(u.val ^^^ v.val) - 1, edgeIndexLt u v ne⟩
    refine ⟨z, (color u v ne z).mpr ?_⟩
    change (u.val ^^^ v.val) = (u.val ^^^ v.val) - 1 + 1
    have positive := (bounds u v ne).1
    omega
  · intro S z
    rw [hit]
    constructor
    · rintro ⟨u,hu,v,hv,ne,eq⟩
      exact ⟨u,hu,v,hv,ne,(color u v ne z).mpr eq⟩
    · rintro ⟨u,hu,v,hv,ne,eq⟩
      exact ⟨u,hu,v,hv,ne,(color u v ne z).mp eq⟩
  · apply Finset.eq_univ_of_forall
    intro z
    obtain ⟨u,v,ne,eq⟩ := onto z
    exact (hit _ _).mpr ⟨u,mem_univ _,v,mem_univ _,ne,eq⟩
  · intro S
    have cert := cube_deficit (S.image vi) ((pal S).image ci) (by
      intro z
      constructor
      · intro h
        obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        obtain ⟨u,hu,v,hv,ne,eq⟩ := (hit S t).mp ht
        exact ⟨vi u,mem_image_of_mem _ hu,vi v,mem_image_of_mem _ hv,vi_inj.ne ne,eq⟩
      · rintro ⟨i,hi,j,hj,ne,eq⟩
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
        have diff : u≠v := fun e => ne (congrArg vi e)
        have bound := bounds u v diff
        change (u.val ^^^ v.val)=z.val at eq
        let t : Fin c := ⟨z.val-1,by omega⟩
        have tval : t.val+1=z.val := by change z.val-1+1=z.val;omega
        exact mem_image.mpr ⟨t,(hit S t).mpr ⟨u,hu,v,hv,diff,eq.trans tval.symm⟩,Fin.ext tval⟩)
    rw [Finset.card_image_of_injective S vi_inj,Finset.card_image_of_injective (pal S) ci_inj] at cert
    obtain ⟨a,b,e,d,eq,weight⟩ := cert
    exact ⟨a,b,e,d,weight,eq.symm⟩

theorem prefix4 : Nonempty (Pattern (Fin 4) (Fin 3)) := prefix_pattern (by decide)
theorem prefix6 : Nonempty (Pattern (Fin 6) (Fin 7)) := prefix_pattern (by decide)
theorem prefix7 : Nonempty (Pattern (Fin 7) (Fin 7)) := prefix_pattern (by decide)
theorem prefix8 : Nonempty (Pattern (Fin 8) (Fin 7)) := prefix_pattern (by decide)

end EricksonXor

end SourceCubeBlocks

section SourceCompose

namespace EricksonFamily

/-- A palette-count witness with a specified saving over a rainbow clique. -/
def Supports (model : Nat → Nat → Prop) (n loss : Nat) : Prop :=
  ∃ k, model n k ∧ k+loss=triangle n

theorem supports_join {model : Nat → Nat → Prop}
    (join : ∀ {n k m l}, model n k → model m l → model (n+m) (k+l+n*m))
    {n L m M : Nat} (hn : Supports model n L) (hm : Supports model m M) :
    Supports model (n+m) (L+M) := by
  obtain ⟨k,pk,ek⟩ := hn
  obtain ⟨l,pl,el⟩ := hm
  exact ⟨k+l+n*m,join pk pl,by rw [triangle_sum]; omega⟩

theorem supports_repeat {model : Nat → Nat → Prop} (empty : model 0 0)
    (join : ∀ {n k m l}, model n k → model m l → model (n+m) (k+l+n*m))
    {n loss : Nat} (block : Supports model n loss) (copies : Nat) :
    Supports model (n*copies) (loss*copies) := by
  induction copies with
  | zero => exact ⟨0,by simpa using empty,by simp [triangle]⟩
  | succ i ih =>
    simpa only [Nat.mul_succ] using supports_join join ih block

/-- Realize every allowed count by joining the four block shapes and the
unused singleton vertices. This lemma is independent of the graph encoding. -/
theorem compose_spec {model : Nat → Nat → Prop} (empty : model 0 0) (one : model 1 0)
    (join : ∀ {n k m l}, model n k → model m l → model (n+m) (k+l+n*m))
    (four : model 4 3) (six : model 6 7) (seven : model 7 7) (eight : model 8 7)
    {n k : Nat} (h : Spec n k) : model n k := by
  obtain ⟨a,b,e,d,cap,total⟩ := h
  have ha := supports_repeat empty join (show Supports model 4 3 from ⟨3,four,rfl⟩) a
  have hb := supports_repeat empty join (show Supports model 6 8 from ⟨7,six,rfl⟩) b
  have he := supports_repeat empty join (show Supports model 7 14 from ⟨7,seven,rfl⟩) e
  have hd := supports_repeat empty join (show Supports model 8 21 from ⟨7,eight,rfl⟩) d
  have hp := supports_repeat empty join (show Supports model 1 0 from ⟨0,one,rfl⟩)
    (n-(4*a+6*b+7*e+8*d))
  simp only [Nat.one_mul,Nat.zero_mul] at hp
  have hs := supports_join join (supports_join join (supports_join join (supports_join join ha hb) he) hd) hp
  rw [Nat.add_sub_of_le cap,Nat.add_zero] at hs
  obtain ⟨t,ht,eq⟩ := hs
  unfold triangle at eq
  have same : t=k := by omega
  simpa only [same] using ht

end EricksonFamily

end SourceCompose

section SourceLayoutCompose

namespace EricksonFamily

theorem combine_layout {model : Nat → Nat → Prop} (empty : model 0 0) (single : model 1 0)
    (join : ∀ {n k m l}, model n k → model m l → model (n+m) (k+l+n*m))
    {s t u L M N : Nat} (p : Supports model s L) (q : Supports model t M) (r : Supports model u N)
    {n k a b e : Nat} (cap : s*a+t*b+u*e≤n) (eq : k+L*a+M*b+N*e=triangle n) : model n k := by
  have left := supports_repeat empty join p a
  have middle := supports_repeat empty join q b
  have right := supports_repeat empty join r e
  have rest := supports_repeat empty join (show Supports model 1 0 from ⟨0,single,rfl⟩)
      (n-(s*a+t*b+u*e))
  simp only [Nat.one_mul,Nat.zero_mul] at rest
  have result := supports_join join (supports_join join (supports_join join left middle) right) rest
  rw [Nat.add_sub_of_le cap,Nat.add_zero] at result
  obtain ⟨k',hk',heq⟩ := result
  have same : k'=k := by omega
  simpa only [same] using hk'

theorem budget_of_loss {n k c loss : Nat} (positive : 0<k) (total : k≤c) (four : 4≤c)
    (cost : loss≤3*n) (count : k+loss=triangle n) : 0<n ∧ n≤2*c := by
  constructor
  · by_cases zero : n=0
    · subst n; simp [triangle] at count; omega
    · omega
  · by_cases big : 9≤n
    · have bound := Nat.mul_le_mul_left n (show 8≤n-1 by omega)
      rw [Nat.mul_comm n 8] at bound
      unfold triangle at count
      omega
    · omega

end EricksonFamily

end SourceLayoutCompose

section SourceFourSixGraph

namespace EricksonFamily.FourSix

open Indexed

theorem layout_join {n k m l : Nat} (h : Layout n k) (h' : Layout m l) :
    Layout (n+m) (k+l+n*m) := by
  obtain ⟨a,b,cap,eq⟩ := h
  obtain ⟨e,d,cap',eq'⟩ := h'
  refine ⟨a+e,b+d,by simp only [Nat.mul_add]; omega,?_⟩
  rw [triangle_sum]
  simp only [Nat.mul_add]
  omega

/-- A block of order at most six has no surviving seven- or eight-point piece. -/
theorem small_layout {n k : Nat} (h : Spec n k) (small : n≤6) : Layout n k := by
  obtain ⟨a,b,e,d,cap,eq⟩ := h
  have he : e = 0 := by omega
  have hd : d = 0 := by omega
  subst e
  subst d
  refine ⟨a,b,by omega,?_⟩
  simpa [triangle] using eq

private theorem refine_block {n k : Nat} (h : Nonempty (Pattern (Fin n) (Fin k)))
    (small : n≤6) : Indexed.Realized Layout n k := by
  obtain ⟨p⟩ := h
  apply Indexed.of_fin
  refine ⟨Indexed.ofPattern p (fun S => small_layout (p.spec S) ?_)⟩
  have hs := Finset.card_le_univ S
  simp only [Fintype.card_fin] at hs
  omega

theorem realize {n k : Nat} (h : Layout n k) : Indexed.Realized Layout n k := by
  obtain ⟨a,b,cap,eq⟩ := h
  have hz : Layout 0 0 := ⟨0,0,by decide,rfl⟩
  have ho : Layout 1 0 := ⟨0,0,by decide,rfl⟩
  have empty := Indexed.trivial_realized hz ho (n:=0) (by decide)
  have single := Indexed.trivial_realized hz ho (n:=1) (by decide)
  have p : Supports (Indexed.Realized Layout) 4 3 :=
    ⟨3,refine_block EricksonXor.prefix4 (by decide),rfl⟩
  have q : Supports (Indexed.Realized Layout) 6 8 :=
    ⟨7,refine_block EricksonXor.prefix6 (by decide),rfl⟩
  have r : Supports (Indexed.Realized Layout) 1 0 := ⟨0,single,rfl⟩
  apply combine_layout empty single (Indexed.join_realized layout_join) p q r
    (a:=a) (b:=b) (e:=0)
  · simpa using cap
  · simpa using eq

theorem avoids {c m h : Nat} (hc : 4≤c) (hm : 3 ≤ m) (mc : m<c) (sh : h=1 ∨ h=2)
    (full : c-h ∉ gaps) (gap : m-h ∈ gaps) :
    ¬OMA.S_opg_exact_colorings_of_graphs.P c m := by
  obtain ⟨n,hn⟩ := (classification (c-h)).mpr full
  obtain ⟨a,b,cap,eq⟩ := hn
  have hn' : Layout n (c-h) := ⟨a,b,cap,eq⟩
  have order := budget_of_loss (n:=n) (k:=c-h) (c:=c) (loss:=3*a+8*b) (by omega)
    (Nat.sub_le _ _) hc (by omega) (by omega)
  have hbounds : 1≤h ∧ h≤2 := by omega
  let b' := h-1
  have cs : c-h+b'+1=c := by dsimp [b']; omega
  have ms : m-h+b'+1=m := by dsimp [b']; omega
  have miss (i : Nat) : ¬Layout i (m-h) := fun data => (classification _).mp ⟨i,data⟩ gap
  have result := Indexed.avoid (realize hn') (b:=b') (by simpa only [cs] using order.2)
    order.1 (by omega) (by dsimp [b']; omega) (by omega) miss
  simpa only [cs,ms] using result

end EricksonFamily.FourSix

end SourceFourSixGraph

section SourceThreeFourSixGraph

namespace EricksonFamily.ThreeFourSix

open Finset

theorem layout_join {n k m l : Nat} (h : Layout n k) (q : Layout m l) :
    Layout (n+m) (k+l+n*m) := by
  obtain ⟨a,b,e,cap,eq⟩ := h
  obtain ⟨a',b',e',cap',eq'⟩ := q
  refine ⟨a+a',b+b',e+e',by simp only [Nat.mul_add]; omega,?_⟩
  rw [triangle_sum]
  simp only [Nat.mul_add]
  omega

private theorem spectrum_triple {n : Nat} (hn : n≤3) :
    Layout n (if 2≤n then 1 else 0) := by
  have vals : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases vals with rfl | rfl | rfl | rfl
  · exact ⟨0,0,0,by decide,rfl⟩
  · exact ⟨0,0,0,by decide,rfl⟩
  · exact ⟨0,0,0,by decide,rfl⟩
  · exact ⟨1,0,0,by decide,rfl⟩

private theorem monochrome_triple : Indexed.Realized Layout 3 1 := by
  apply Indexed.of_fin
  let pal (S : Finset (Fin 3)) : Finset (Fin 1) := if 2≤S.card then univ else ∅
  refine ⟨{edge := fun _ _ => some 0, symm := fun _ _ => rfl,
           colored := fun _ _ _ => ⟨0,rfl⟩, palette := pal, mem := ?_, full := ?_, spec := ?_}⟩
  · intro S z
    constructor
    · intro mem
      have big : 2≤S.card := by
        by_contra h
        simp [pal,h] at mem
      obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp big
      exact ⟨u,hu,v,hv,ne,congrArg some (Subsingleton.elim (0 : Fin 1) z)⟩
    · rintro ⟨u,hu,v,hv,ne,_⟩
      have big : 2≤S.card := Finset.one_lt_card.mpr ⟨u,hu,v,hv,ne⟩
      simpa only [pal, if_pos big] using (Finset.mem_univ z)
  · simp [pal]
  · intro S
    have size : S.card≤3 := by simpa using Finset.card_le_univ S
    have card : (pal S).card=(if 2≤S.card then 1 else 0) := by
      by_cases n : 2≤S.card <;> simp [pal,n]
    rw [card]
    exact spectrum_triple size

private theorem cube {n k : Nat} (p : Nonempty (Pattern (Fin n) (Fin k))) (small : n≤6) :
    Indexed.Realized Layout n k := by
  obtain ⟨p⟩ := p
  apply Indexed.of_fin
  refine ⟨Indexed.ofPattern p (fun S => ?_)⟩
  have sz := Finset.card_le_univ S
  simp only [Fintype.card_fin] at sz
  obtain ⟨b,e,cap,eq⟩ := FourSix.small_layout (p.spec S) (by omega)
  exact ⟨0,b,e,by omega,by omega⟩

theorem realize {n k : Nat} (h : Layout n k) : Indexed.Realized Layout n k := by
  obtain ⟨a,b,e,cap,eq⟩ := h
  have hz : Layout 0 0 := ⟨0,0,0,by decide,rfl⟩
  have ho : Layout 1 0 := ⟨0,0,0,by decide,rfl⟩
  have empty := Indexed.trivial_realized hz ho (n:=0) (by decide)
  have single := Indexed.trivial_realized hz ho (n:=1) (by decide)
  have p : Supports (Indexed.Realized Layout) 3 2 := ⟨1,monochrome_triple,rfl⟩
  have q : Supports (Indexed.Realized Layout) 4 3 := ⟨3,cube EricksonXor.prefix4 (by decide),rfl⟩
  have r : Supports (Indexed.Realized Layout) 6 8 := ⟨7,cube EricksonXor.prefix6 (by decide),rfl⟩
  exact combine_layout empty single (Indexed.join_realized layout_join) p q r cap eq

theorem avoid16_of_layout {n c : Nat} (hc : 16<c) (h : Layout n (c-2)) :
    ¬OMA.S_opg_exact_colorings_of_graphs.P c 16 := by
  obtain ⟨a,b,e,cap,eq⟩ := h
  have h' : Layout n (c-2) := ⟨a,b,e,cap,eq⟩
  have cs : c-2+1+1=c := by omega
  have order := budget_of_loss (n:=n) (k:=c-2) (c:=c) (loss:=2*a+3*b+8*e) (by omega)
    (Nat.sub_le _ _) (by omega) (by omega) (by omega)
  have result := Indexed.avoid (realize h') (b:=1) (d:=14) (by simpa only [cs] using order.2)
    order.1 (by omega) (by decide) (by decide) no_fourteen
  simpa only [cs] using result

end EricksonFamily.ThreeFourSix

end SourceThreeFourSixGraph

section SourceThreeFourSixTail

namespace EricksonFamily.ThreeFourSix

def Realizable (k : Nat) : Prop := ∃ n, Layout n k

def bad : List Nat := [2,5,9,14,27,29,46,90,119]

private def Deficit (room loss : Nat) : Prop :=
  ∃ a b d : Nat, 3*a+4*b+6*d ≤ room ∧ 2*a+3*b+8*d = loss

private structure Atom where
  a : Nat
  b : Nat
  d : Nat
  deriving Inhabited

private def atoms : Array Atom := #[⟨0,0,0⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨2,1,0⟩,⟨0,0,1⟩,⟨0,3,0⟩,⟨1,0,1⟩,⟨0,1,1⟩,⟨2,0,1⟩,⟨1,1,1⟩,⟨0,2,1⟩,⟨2,1,1⟩,⟨0,0,2⟩,⟨0,3,1⟩,⟨1,0,2⟩,⟨0,1,2⟩,⟨2,0,2⟩,⟨1,1,2⟩,⟨0,2,2⟩,⟨2,1,2⟩,⟨0,0,3⟩,⟨0,3,2⟩]

private def cap (s : Nat) := if s < 18 then max 16 (s+1) else s

private theorem base {s : Nat} (bound : s<26) (ne : s≠1) : Deficit (cap s) s := by
  have checked : ∀ i : Fin 26, i.val = 1 ∨
      (3*atoms[i.val]!.a+4*atoms[i.val]!.b+6*atoms[i.val]!.d ≤ cap i.val ∧
       2*atoms[i.val]!.a+3*atoms[i.val]!.b+8*atoms[i.val]!.d = i.val) := by decide +kernel
  rcases checked ⟨s,bound⟩ with eq | h
  · exact (ne eq).elim
  · exact ⟨_,_,_,h⟩

private theorem large_deficit (s : Nat) (lo : 18 ≤ s) : Deficit s s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases small : s<26
    · simpa [cap,show ¬s<18 by omega] using base small (by omega)
    · obtain ⟨a,b,d,room,loss⟩ := ih (s-8) (by omega) (by omega)
      exact ⟨a,b,d+1,by omega,by omega⟩

private theorem near {s n : Nat} (lo : 16≤n) (hi : s<n) (ne : s≠1) : Deficit n s := by
  by_cases small : s<18
  · obtain ⟨a,b,d,room,loss⟩ := base (s:=s) (by omega) ne
    have bound : max 16 (s+1) ≤ n := Nat.max_le.mpr ⟨lo,by omega⟩
    have room' : 3*a+4*b+6*d ≤ max 16 (s+1) := by simpa [cap,small] using room
    exact ⟨a,b,d,Nat.le_trans room' bound,loss⟩
  · obtain ⟨a,b,d,room,loss⟩ := large_deficit s (by omega)
    exact ⟨a,b,d,by omega,loss⟩

private theorem next (k : Nat) : ∃ n r : Nat, 1≤n ∧ r<n ∧ k+r=triangle n := by
  induction k with
  | zero => exact ⟨1,0,by decide,by decide,rfl⟩
  | succ k ih =>
    obtain ⟨n,r,pos,small,total⟩ := ih
    by_cases zero : r=0
    · exact ⟨n+1,n-1,by omega,by omega,by rw [triangle_succ]; omega⟩
    · exact ⟨n,r-1,pos,by omega,by omega⟩

private theorem triangle_mono {a b : Nat} (ab : a≤b) : triangle a≤triangle b :=
  Nat.div_le_div_right (Nat.mul_le_mul ab (Nat.sub_le_sub_right ab 1))

/-- Every full internal palette of size at least 120 has a block layout. -/
theorem from_120 {k : Nat} (hk : 120≤k) : ∃ n, Layout n k := by
  obtain ⟨n,r,pos,hi,total⟩ := next k
  have lo : 16≤n := by
    apply Classical.byContradiction
    intro small
    have h := triangle_mono (a:=n) (b:=15) (by omega)
    change triangle n ≤ 105 at h
    omega
  by_cases one : r=1
  · have enough : 18≤n+1 := by
      apply Classical.byContradiction
      intro small
      have h := triangle_mono (a:=n) (b:=16) (by omega)
      change triangle n≤120 at h
      omega
    obtain ⟨a,b,d,room,loss⟩ := large_deficit (n+1) enough
    exact ⟨n+1,a,b,d,room,by rw [triangle_succ]; omega⟩
  · obtain ⟨a,b,d,room,loss⟩ := near lo hi one
    exact ⟨n,a,b,d,room,by omega⟩

private structure LowerWitness where
  n : Nat
  a : Nat
  b : Nat
  d : Nat
  deriving Inhabited

private def layouts : Array LowerWitness := #[
  ⟨0,0,0,0⟩,⟨2,0,0,0⟩,⟨0,0,0,0⟩,⟨3,0,0,0⟩,⟨4,1,0,0⟩,⟨0,0,0,0⟩,⟨4,0,0,0⟩,⟨5,0,1,0⟩,
  ⟨5,1,0,0⟩,⟨0,0,0,0⟩,⟨5,0,0,0⟩,⟨6,2,0,0⟩,⟨6,0,1,0⟩,⟨6,1,0,0⟩,⟨0,0,0,0⟩,⟨6,0,0,0⟩,
  ⟨7,1,1,0⟩,⟨7,2,0,0⟩,⟨7,0,1,0⟩,⟨7,1,0,0⟩,⟨8,0,0,1⟩,⟨7,0,0,0⟩,⟨8,0,2,0⟩,⟨8,1,1,0⟩,
  ⟨8,2,0,0⟩,⟨8,0,1,0⟩,⟨8,1,0,0⟩,⟨0,0,0,0⟩,⟨8,0,0,0⟩,⟨0,0,0,0⟩,⟨9,0,2,0⟩,⟨9,1,1,0⟩,
  ⟨9,2,0,0⟩,⟨9,0,1,0⟩,⟨9,1,0,0⟩,⟨10,1,0,1⟩,⟨9,0,0,0⟩,⟨10,0,0,1⟩,⟨10,2,1,0⟩,⟨10,0,2,0⟩,
  ⟨10,1,1,0⟩,⟨10,2,0,0⟩,⟨10,0,1,0⟩,⟨10,1,0,0⟩,⟨11,0,1,1⟩,⟨10,0,0,0⟩,⟨0,0,0,0⟩,⟨11,0,0,1⟩,
  ⟨11,2,1,0⟩,⟨11,0,2,0⟩,⟨11,1,1,0⟩,⟨11,2,0,0⟩,⟨11,0,1,0⟩,⟨11,1,0,0⟩,⟨12,2,0,1⟩,⟨11,0,0,0⟩,
  ⟨12,1,0,1⟩,⟨12,0,3,0⟩,⟨12,0,0,1⟩,⟨12,2,1,0⟩,⟨12,0,2,0⟩,⟨12,1,1,0⟩,⟨12,2,0,0⟩,⟨12,0,1,0⟩,
  ⟨12,1,0,0⟩,⟨13,1,1,1⟩,⟨12,0,0,0⟩,⟨13,0,1,1⟩,⟨13,1,0,1⟩,⟨13,0,3,0⟩,⟨13,0,0,1⟩,⟨13,2,1,0⟩,
  ⟨13,0,2,0⟩,⟨13,1,1,0⟩,⟨13,2,0,0⟩,⟨13,0,1,0⟩,⟨13,1,0,0⟩,⟨14,0,2,1⟩,⟨13,0,0,0⟩,⟨14,2,0,1⟩,
  ⟨14,0,1,1⟩,⟨14,1,0,1⟩,⟨14,0,3,0⟩,⟨14,0,0,1⟩,⟨14,2,1,0⟩,⟨14,0,2,0⟩,⟨14,1,1,0⟩,⟨14,2,0,0⟩,
  ⟨14,0,1,0⟩,⟨14,1,0,0⟩,⟨0,0,0,0⟩,⟨14,0,0,0⟩,⟨15,1,1,1⟩,⟨15,2,0,1⟩,⟨15,0,1,1⟩,⟨15,1,0,1⟩,
  ⟨15,0,3,0⟩,⟨15,0,0,1⟩,⟨15,2,1,0⟩,⟨15,0,2,0⟩,⟨15,1,1,0⟩,⟨15,2,0,0⟩,⟨15,0,1,0⟩,⟨15,1,0,0⟩,
  ⟨16,0,0,2⟩,⟨15,0,0,0⟩,⟨16,0,2,1⟩,⟨16,1,1,1⟩,⟨16,0,4,0⟩,⟨16,0,1,1⟩,⟨16,1,0,1⟩,⟨16,0,3,0⟩,
  ⟨16,0,0,1⟩,⟨16,2,1,0⟩,⟨16,0,2,0⟩,⟨16,1,1,0⟩,⟨16,2,0,0⟩,⟨16,0,1,0⟩,⟨16,1,0,0⟩,⟨0,0,0,0⟩
]

private def LowerWitness.valid (p : LowerWitness) (k : Nat) : Bool :=
  decide (3*p.a+4*p.b+6*p.d ≤ p.n ∧ k+2*p.a+3*p.b+8*p.d=triangle p.n)

private theorem finite {k : Nat} (small : k < 120) (allowed : k∉bad) : Realizable k := by
  have checked : ∀ i : Fin 120, i.val∈bad ∨ (layouts[i.val]!).valid i.val = true := by decide +kernel
  rcases checked ⟨k,small⟩ with ex | h
  · exact (allowed ex).elim
  · let w := layouts[k]!
    change w.valid k = true at h
    exact ⟨w.n,w.a,w.b,w.d,of_decide_eq_true h⟩

theorem not_bad {k : Nat} (ok : Realizable k) : k∉bad := by
  intro ex
  obtain ⟨n,a,b,d,room,total⟩ := ok
  have limits : (bad.all fun x => decide (x≤119)) = true := by decide +kernel
  have maxk := of_decide_eq_true (List.all_eq_true.mp limits k ex)
  have bound : n < 18 := by
    apply Classical.byContradiction
    intro hn
    have mul := Nat.mul_le_mul_left n (show 17≤n-1 by omega)
    rw [Nat.mul_comm n 17] at mul
    have budget : 3*(2*a+3*b+8*d) ≤ 4*n := by omega
    unfold triangle at total
    omega
  have check : ∀ i : Fin 18, ∀ u : Fin 6, ∀ v : Fin 5, ∀ w : Fin 3,
      (3 * u.val + 4 * v.val + 6 * w.val ≤ i.val) →
      triangle i.val - (2 * u.val + 3 * v.val + 8 * w.val) ∉ bad := by decide +kernel
  have hk := check ⟨n,bound⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨d,by omega⟩ room
  change triangle n-(2*a+3*b+8*d) ∉ bad at hk
  have eq : triangle n-(2*a+3*b+8*d) = k := by omega
  exact hk (eq.symm ▸ ex)

theorem classification (k : Nat) : Realizable k ↔ k∉bad := by
  constructor
  · exact not_bad
  · intro allowed
    by_cases high : 120≤k
    · exact from_120 high
    · exact finite (by omega) allowed

theorem missing14 : ¬Realizable 14 := fun h => not_bad h (by decide +kernel)

theorem sharp119 : ¬Realizable 119 := fun h => not_bad h (by decide +kernel)

end EricksonFamily.ThreeFourSix

end SourceThreeFourSixTail

section SourceThreeFourSixFive

namespace EricksonFamily.ThreeFourSix
open EricksonSevenFinite (Template Fits checked)

def complements : List Nat := [29,31,48,92,121]

private theorem case29 : ∃ w : Template, Fits w 29 16 :=
  checked (w:=⟨8,2,0,⟨1,2,1,2,0,0,2,0,0⟩⟩) (c:=29) (mask:=0x10000) (by decide +kernel) 16 (by decide +kernel)

private theorem case31 : ∃ w : Template, Fits w 31 16 :=
  checked (w:=⟨7,1,0,⟨2,1,0,1,0,0,2,0,0⟩⟩) (c:=31) (mask:=0x10000) (by decide +kernel) 16 (by decide +kernel)

private theorem case48 : ∃ w : Template, Fits w 48 16 :=
  checked (w:=⟨9,1,0,⟨2,1,0,1,0,0,2,0,0⟩⟩) (c:=48) (mask:=0x10000) (by decide +kernel) 16 (by decide +kernel)

private theorem case92 : ∃ w : Template, Fits w 92 16 :=
  checked (w:=⟨9,8,0,⟨1,2,1,2,0,0,2,0,0⟩⟩) (c:=92) (mask:=0x10000) (by decide +kernel) 16 (by decide +kernel)

private theorem case121 : ∃ w : Template, Fits w 121 16 :=
  checked (w:=⟨14,4,1,⟨2,1,2,2,0,0,0,2,2⟩⟩) (c:=121) (mask:=0x10000) (by decide +kernel) 16 (by decide +kernel)

theorem five {c : Nat} (hc : c∈complements) : ∃ w : Template, Fits w c 16 := by
  simp only [complements,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact case29
  · exact case31
  · exact case48
  · exact case92
  · exact case121

theorem full_order {n k : Nat} (hn : Layout n k) (low : 15≤k) : 0<n ∧ n≤2*k := by
  obtain ⟨a,b,d,room,total⟩ := hn
  have positive : 0<n := by
    by_cases zero : n=0
    · subst n
      change _ = 0 at total
      omega
    · omega
  refine ⟨positive,?_⟩
  by_cases big : 7≤n
  · have mul := Nat.mul_le_mul_left n (show 6≤n-1 by omega)
    rw [Nat.mul_comm n 6] at mul
    have budget : 3*(2*a+3*b+8*d) ≤ 4*n := by omega
    unfold EricksonFamily.triangle at total
    omega
  · omega

/-- All c>16 admit either a homogeneous finite spectrum witness or a
two-marker 3/4/6-block layout whose every induced internal palette avoids 14. -/
theorem uniform16 {c : Nat} (large : 16<c) :
    (∃ w : Template, Fits w c 16) ∨
    ∃ n : Nat, 0<n ∧ n≤2*c ∧ Layout n (c-2) ∧ ∀ q : Nat, ¬Layout q 14 := by
  by_cases blocked : c-2 ∈ bad
  · apply Or.inl
    apply five
    simp only [bad,List.mem_cons,List.not_mem_nil,or_false] at blocked
    simp only [complements,List.mem_cons,List.not_mem_nil,or_false]
    omega
  · obtain ⟨n,hn⟩ := (classification (c-2)).mpr blocked
    obtain ⟨pos,room⟩ := full_order hn (by omega)
    exact Or.inr ⟨n,pos,by omega,hn,fun q h => missing14 ⟨q,h⟩⟩

end EricksonFamily.ThreeFourSix

end SourceThreeFourSixFive

section SourceThreeStandalone

namespace Erickson.Homogeneous

open Finset

/-- A class can give no new color, one shared color, or one color per token. -/
inductive Mode where
  | off | shared | unique
deriving DecidableEq

def Mode.count : Mode → Nat → Nat
  | .off, _ => 0
  | .shared, n => if 0 < n then 1 else 0
  | .unique, n => n

def Mode.paint {A : Type*} : Mode → A → Option (Option A)
  | .off, _ => none
  | .shared, _ => some none
  | .unique, a => some (some a)

def Mode.support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) :
    Finset (Option A) :=
  match m with
  | .off => ∅
  | .shared => if s.Nonempty then {none} else ∅
  | .unique => s.image some

theorem Mode.mem_support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) (q : Option A) :
    q ∈ m.support s ↔ ∃ x ∈ s, m.paint x = some q := by
  cases m with
  | off => simp [Mode.support, Mode.paint]
  | unique => simp [Mode.support, Mode.paint, Finset.mem_image]
  | shared =>
    by_cases hs : s.Nonempty
    · obtain ⟨w, hw⟩ := hs
      simp only [Mode.support, Mode.paint, if_pos (show s.Nonempty from ⟨w, hw⟩), Finset.mem_singleton,
        Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨w, hw, rfl⟩
      · rintro ⟨_, _, h⟩
        exact h.symm
    · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp [Mode.support, Mode.paint]

theorem Mode.card_support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) :
    (m.support s).card = m.count s.card := by
  cases m with
  | off => simp [Mode.support, Mode.count]
  | unique =>
    change (s.image some).card = s.card
    exact Finset.card_image_of_injective _ (fun _ _ e => Option.some.inj e)
  | shared =>
    by_cases hs : s.Nonempty
    · simp [Mode.support, Mode.count, hs, Finset.card_pos.mpr hs]
    · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp [Mode.support, Mode.count]

theorem pair_tokens {A : Type*} [DecidableEq A] {S w : Finset A} :
    w ∈ S.powersetCard 2 ↔ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ({i,j} : Finset A) = w := by
  rw [Finset.mem_powersetCard]
  constructor
  · rintro ⟨hs,hc⟩
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
    exact ⟨i,hs (by simp),j,hs (by simp),hij,rfl⟩
  · rintro ⟨i,hi,j,hj,hij,rfl⟩
    refine ⟨?_, Finset.card_pair hij⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hj

def realized {V C : Type*} [DecidableEq V] [DecidableEq C]
    (edgeFn : V → V → C) (base : C) (U : Finset V) :=
  insert base (((U ×ˢ U).filter fun z => z.1 ≠ z.2).image (fun z => edgeFn z.1 z.2))

theorem mem_realized {V C : Type*} [DecidableEq V] [DecidableEq C]
    (edgeFn : V → V → C) (base q : C) (U : Finset V) :
    q ∈ realized edgeFn base U ↔ q=base ∨ ∃ u ∈ U, ∃ v ∈ U, u≠v ∧ edgeFn u v=q := by
  simp only [realized,mem_insert,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

end Erickson.Homogeneous

namespace Erickson.Homogeneous.Three

open Finset

structure Modes3 where
  edgeA : Mode
  tailA : Mode
  edgeB : Mode
  tailB : Mode
  edgeC : Mode
  tailC : Mode
  crossAB : Mode
  crossAC : Mode
  crossBC : Mode

abbrev V3 (A B C : Type*) := Option (A ⊕ (B ⊕ C))

abbrev Raw3 (A B C : Type*) :=
  (Finset A) ⊕ ((A) ⊕ ((Finset B) ⊕ ((B) ⊕ ((Finset C) ⊕ ((C) ⊕ ((A × B) ⊕ ((A × C) ⊕ ((B × C)))))))))

abbrev Painted3 (A B C : Type*) :=
  (Option (Finset A)) ⊕ ((Option (A)) ⊕ ((Option (Finset B)) ⊕ ((Option (B)) ⊕ ((Option (Finset C)) ⊕ ((Option (C)) ⊕ ((Option (A × B)) ⊕ ((Option (A × C)) ⊕ ((Option (B × C))))))))))

def raw3 {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (S : Finset A) (T : Finset B) (R : Finset C) : Finset (Raw3 A B C) :=
  (S.powersetCard 2).disjSum ((S).disjSum ((T.powersetCard 2).disjSum ((T).disjSum ((R.powersetCard 2).disjSum ((R).disjSum ((S ×ˢ T).disjSum ((S ×ˢ R).disjSum ((T ×ˢ R)))))))))

def palette3 {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (S : Finset A) (T : Finset B) (R : Finset C) : Finset (Option (Painted3 A B C)) :=
  ((g.edgeA.support (S.powersetCard 2)).disjSum ((g.tailA.support (S)).disjSum ((g.edgeB.support (T.powersetCard 2)).disjSum ((g.tailB.support (T)).disjSum ((g.edgeC.support (R.powersetCard 2)).disjSum ((g.tailC.support (R)).disjSum ((g.crossAB.support (S ×ˢ T)).disjSum ((g.crossAC.support (S ×ˢ R)).disjSum ((g.crossBC.support (T ×ˢ R))))))))))).insertNone

def Modes3.mass (g : Modes3) (a b d : Nat) :=
  (g.edgeA.count (a.choose 2) + (g.tailA.count (a) + (g.edgeB.count (b.choose 2) + (g.tailB.count (b) + (g.edgeC.count (d.choose 2) + (g.tailC.count (d) + (g.crossAB.count (a*b) + (g.crossAC.count (a*d) + (g.crossBC.count (b*d)))))))))) + 1

theorem palette3_card {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (S : Finset A) (T : Finset B) (R : Finset C) :
    (palette3 g S T R).card = g.mass S.card T.card R.card := by
  simp only [palette3,Modes3.mass,Finset.card_insertNone,Finset.card_disjSum,Mode.card_support,Finset.card_powersetCard,Finset.card_product]

def left3 {A B C : Type*} [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq C] (U : Finset (V3 A B C)) : Finset A :=
  univ.filter fun i => some (.inl (i)) ∈ U

def middle3 {A B C : Type*} [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq C] (U : Finset (V3 A B C)) : Finset B :=
  univ.filter fun i => some (.inr (.inl (i))) ∈ U

def right3 {A B C : Type*} [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] (U : Finset (V3 A B C)) : Finset C :=
  univ.filter fun i => some (.inr (.inr (i))) ∈ U

def pattern3 {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]  : V3 A B C → V3 A B C → Option (Raw3 A B C)
  | none,none => none
  | some (.inl (i)),some (.inl (j)) => some (.inl ({i,j}))
  | none,some (.inl (i)) | some (.inl (i)),none => some (.inr (.inl (i)))
  | some (.inr (.inl (i))),some (.inr (.inl (j))) => some (.inr (.inr (.inl ({i,j}))))
  | none,some (.inr (.inl (i))) | some (.inr (.inl (i))),none => some (.inr (.inr (.inr (.inl (i)))))
  | some (.inr (.inr (i))),some (.inr (.inr (j))) => some (.inr (.inr (.inr (.inr (.inl ({i,j}))))))
  | none,some (.inr (.inr (i))) | some (.inr (.inr (i))),none => some (.inr (.inr (.inr (.inr (.inr (.inl (i)))))))
  | some (.inl (i)),some (.inr (.inl (j))) | some (.inr (.inl (j))),some (.inl (i)) => some (.inr (.inr (.inr (.inr (.inr (.inr (.inl ((i,j)))))))))
  | some (.inl (i)),some (.inr (.inr (j))) | some (.inr (.inr (j))),some (.inl (i)) => some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ((i,j))))))))))
  | some (.inr (.inl (i))),some (.inr (.inr (j))) | some (.inr (.inr (j))),some (.inr (.inl (i))) => some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((i,j))))))))))

theorem pattern3_symm {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (u v : V3 A B C) : pattern3 u v = pattern3 v u := by
  rcases u with _ | (i | (j | k)) <;> rcases v with _ | (a | (b | d)) <;> simp [pattern3,Finset.pair_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem raw3_realized {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] (U : Finset (V3 A B C)) (hu : none ∈ U) (w : Raw3 A B C) :
    w ∈ raw3 (left3 U) (middle3 U) (right3 U) ↔ ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ pattern3 x y = some w := by
  constructor
  · intro h
    rcases w with q | (i | (q | (i | (q | (i | (⟨i,j⟩ | (⟨i,j⟩ | (⟨i,j⟩))))))))
    · have hq : q ∈ (left3 U).powersetCard 2 := by simpa [raw3] using h
      obtain ⟨i,hi,j,hj,ne,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inl (i)),by simpa [left3] using hi,some (.inl (j)),by simpa [left3] using hj,
        by simpa using ne,congrArg (fun z => some (Sum.inl (z))) e⟩
    · exact ⟨none,hu,some (.inl (i)),by simpa [raw3,left3] using h,by simp,rfl⟩
    · have hq : q ∈ (middle3 U).powersetCard 2 := by simpa [raw3] using h
      obtain ⟨i,hi,j,hj,ne,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inr (.inl (i))),by simpa [middle3] using hi,some (.inr (.inl (j))),by simpa [middle3] using hj,
        by simpa using ne,congrArg (fun z => some (Sum.inr (Sum.inr (Sum.inl (z))))) e⟩
    · exact ⟨none,hu,some (.inr (.inl (i))),by simpa [raw3,middle3] using h,by simp,rfl⟩
    · have hq : q ∈ (right3 U).powersetCard 2 := by simpa [raw3] using h
      obtain ⟨i,hi,j,hj,ne,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inr (.inr (i))),by simpa [right3] using hi,some (.inr (.inr (j))),by simpa [right3] using hj,
        by simpa using ne,congrArg (fun z => some (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (z))))))) e⟩
    · exact ⟨none,hu,some (.inr (.inr (i))),by simpa [raw3,right3] using h,by simp,rfl⟩
    · have mem : some (.inl (i)) ∈ U ∧ some (.inr (.inl (j))) ∈ U := by
        simpa [raw3,left3,middle3] using h
      exact ⟨_,mem.1,_,mem.2,by simp,rfl⟩
    · have mem : some (.inl (i)) ∈ U ∧ some (.inr (.inr (j))) ∈ U := by
        simpa [raw3,left3,right3] using h
      exact ⟨_,mem.1,_,mem.2,by simp,rfl⟩
    · have mem : some (.inr (.inl (i))) ∈ U ∧ some (.inr (.inr (j))) ∈ U := by
        simpa [raw3,middle3,right3] using h
      exact ⟨_,mem.1,_,mem.2,by simp,rfl⟩
  · rintro ⟨x,hx,y,hy,hn,he⟩
    rcases x with _ | (i | (j | k)) <;> rcases y with _ | (a | (b | d))
    · exact (hn rfl).elim
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,left3] using hy
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,middle3] using hy
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,right3] using hy
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,left3] using hx
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp only [raw3,inl_mem_disjSum,pair_tokens]
      exact ⟨_,by simpa [left3] using hx,_,by simpa [left3] using hy,by simpa using hn,rfl⟩
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,left3,middle3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,left3,right3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,middle3] using hx
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,middle3,left3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp only [raw3,inr_mem_disjSum,inl_mem_disjSum,pair_tokens]
      exact ⟨_,by simpa [middle3] using hx,_,by simpa [middle3] using hy,by simpa using hn,rfl⟩
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,middle3,right3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simpa [raw3,right3] using hx
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,right3,left3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp [raw3,right3,middle3,hx,hy]
    · simp only [pattern3,Option.some.injEq] at he
      subst w
      simp only [raw3,inr_mem_disjSum,inl_mem_disjSum,pair_tokens]
      exact ⟨_,by simpa [right3] using hx,_,by simpa [right3] using hy,by simpa using hn,rfl⟩

def render3 {A B C : Type*} (g : Modes3) : Raw3 A B C → Option (Painted3 A B C)
  | .inl (x) => (g.edgeA.paint x).map (fun z => .inl (z))
  | .inr (.inl (x)) => (g.tailA.paint x).map (fun z => .inr (.inl (z)))
  | .inr (.inr (.inl (x))) => (g.edgeB.paint x).map (fun z => .inr (.inr (.inl (z))))
  | .inr (.inr (.inr (.inl (x)))) => (g.tailB.paint x).map (fun z => .inr (.inr (.inr (.inl (z)))))
  | .inr (.inr (.inr (.inr (.inl (x))))) => (g.edgeC.paint x).map (fun z => .inr (.inr (.inr (.inr (.inl (z))))))
  | .inr (.inr (.inr (.inr (.inr (.inl (x)))))) => (g.tailC.paint x).map (fun z => .inr (.inr (.inr (.inr (.inr (.inl (z)))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (x))))))) => (g.crossAB.paint x).map (fun z => .inr (.inr (.inr (.inr (.inr (.inr (.inl (z))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x)))))))) => (g.crossAC.paint x).map (fun z => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (z)))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (x)))))))) => (g.crossBC.paint x).map (fun z => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (z)))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem rendered3_mem {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (S : Finset A) (T : Finset B) (R : Finset C) (q : Painted3 A B C) :
    some q ∈ palette3 g S T R ↔ ∃ w ∈ raw3 S T R, render3 g w = some q := by
  constructor
  · intro h
    rcases q with z | (z | (z | (z | (z | (z | (z | (z | (z))))))))
    · simp only [palette3,some_mem_insertNone,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inl (x),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inl (x)),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inl (x))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inl (x)))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inl (x))))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inl (x)))))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (x))))))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x)))))))),by simpa [raw3] using hx,by simp [render3,he]⟩
    · simp only [palette3,some_mem_insertNone,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (x)))))))),by simpa [raw3] using hx,by simp [render3,he]⟩
  · rintro ⟨w,hw,he⟩
    rcases w with x | (x | (x | (x | (x | (x | (x | (x | (x))))))))
    · cases hx : g.edgeA.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.tailA.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.edgeB.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.tailB.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.edgeC.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.tailC.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.crossAB.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.crossAC.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩
    · cases hx : g.crossBC.paint x with
      | none => simp [render3,hx] at he
      | some z =>
        simp only [render3,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette3,some_mem_insertNone,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [raw3] using hw,hx⟩

def edge3 {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (u v : V3 A B C) : Option (Painted3 A B C) :=
  if u=v then none else (pattern3 u v).bind (render3 g)

theorem edge3_symm {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C] (g : Modes3) (u v : V3 A B C) : edge3 g u v = edge3 g v u := by
  by_cases h : u=v
  · subst v
    rfl
  · simp only [edge3,if_neg h,if_neg (Ne.symm h)]
    rw [pattern3_symm u v]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem actual3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq (Option (Painted3 A B C))] (g : Modes3) (U : Finset (V3 A B C)) (hu : none ∈ U) :
    realized (edge3 g) none U = palette3 g (left3 U) (middle3 U) (right3 U) := by
  ext q
  cases q with
  | none => simp [realized,palette3]
  | some q =>
    rw [mem_realized,rendered3_mem]
    simp only [Option.some_ne_none,false_or]
    constructor
    · rintro ⟨u,hu2,v,hv,hn,e⟩
      cases h : pattern3 u v with
      | none => simp [edge3,hn,h] at e
      | some w => exact ⟨w,(raw3_realized U hu w).mpr ⟨u,hu2,v,hv,hn,h⟩,by simpa [edge3,hn,h] using e⟩
    · rintro ⟨w,hw,e⟩
      obtain ⟨u,hu2,v,hv,hn,h⟩ := (raw3_realized U hu w).mp hw
      exact ⟨u,hu2,v,hv,hn,by simpa [edge3,hn,h] using e⟩

theorem actual3_card {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq (Option (Painted3 A B C))] (g : Modes3) (U : Finset (V3 A B C)) (hu : none ∈ U) :
    (realized (edge3 g) none U).card = g.mass (left3 U).card (middle3 U).card (right3 U).card := by
  rw [actual3 g U hu,palette3_card]

open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2
open EricksonUpper.CanonicalTransfer

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem homogeneous3 {a b d c m : Nat} (g : Modes3) (hn : a+b+d ≤ 2*c)
    (hc : g.mass a b d = c)
    (ok : ∀ i : Fin (a+1), ∀ j : Fin (b+1), ∀ k : Fin (d+1), g.mass i.val j.val k.val ≠ m) : ¬ P c m := by
  classical
  let W := V3 (Fin a) (Fin b) (Fin d)
  let K : Finset (Option (Painted3 (Fin a) (Fin b) (Fin d))) := realized (edge3 g) none (univ : Finset W)
  have belongs (u v : W) : edge3 g u v ∈ K := by
    change edge3 g u v ∈ realized (edge3 g) none univ
    rw [mem_realized]
    by_cases eq : u=v
    · left
      simp [edge3,eq]
    · exact Or.inr ⟨u,mem_univ _,v,mem_univ _,eq,rfl⟩
  let e (u v : W) : ↥K := ⟨edge3 g u v,belongs u v⟩
  have e_base : (e none none).val = none := by simp [e,edge3]
  have lift_mem (U : Finset W) (q : ↥K) :
      q ∈ realized e (e none none) U ↔ q.val ∈ realized (edge3 g) none U := by
    rw [mem_realized,mem_realized]
    constructor
    · rintro (hq | ⟨u,hu,v,hv,ne,col⟩)
      · exact Or.inl ((congrArg (fun z : ↥K => z.val) hq).trans e_base)
      · exact Or.inr ⟨u,hu,v,hv,ne,congrArg (fun z : ↥K => z.val) col⟩
    · rintro (hq | ⟨u,hu,v,hv,ne,col⟩)
      · exact Or.inl (Subtype.ext (hq.trans e_base.symm))
      · exact Or.inr ⟨u,hu,v,hv,ne,Subtype.ext col⟩
  have incl (U : Finset W) : realized (edge3 g) none U ⊆ K := by
    intro q h
    rw [mem_realized] at h
    rcases h with rfl | ⟨u,_,v,_,_,rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact belongs u v
  have im (U : Finset W) :
      (realized e (e none none) U).image Subtype.val = realized (edge3 g) none U := by
    ext q
    rw [mem_image]
    constructor
    · rintro ⟨q',hq,rfl⟩
      exact (lift_mem U q').mp hq
    · intro hq
      exact ⟨⟨q,incl U hq⟩,(lift_mem U ⟨q,incl U hq⟩).mpr hq,rfl⟩
  have whole : K.card = c := by
    change (realized (edge3 g) none (univ : Finset W)).card = c
    rw [actual3_card g _ (mem_univ none)]
    simpa [W,left3,middle3,right3] using hc
  have cardK : Fintype.card ↥K = c := by simpa using whole
  apply avoid_iff_finite.mpr
  apply transfer (V := Fin a ⊕ (Fin b ⊕ Fin d)) (by simpa [Nat.add_assoc] using hn) cardK e
    (fun u v => Subtype.ext (edge3_symm g u v))
  change realized e (e none none) univ = univ ∧
    ∀ U : Finset W, none ∈ U → (realized e (e none none) U).card ≠ m
  constructor
  · ext q
    exact iff_of_true ((lift_mem univ q).mpr q.property) (mem_univ q)
  · intro U hu
    rw [← card_image_of_injective _ Subtype.val_injective, im, actual3_card g U hu]
    have hl : (left3 U).card ≤ a := by simpa using (Finset.card_le_univ (left3 U))
    have hr : (middle3 U).card ≤ b := by simpa using (Finset.card_le_univ (middle3 U))
    have hd : (right3 U).card ≤ d := by simpa using (Finset.card_le_univ (right3 U))
    exact ok ⟨_,Nat.lt_succ_of_le hl⟩ ⟨_,Nat.lt_succ_of_le hr⟩ ⟨_,Nat.lt_succ_of_le hd⟩

end Erickson.Homogeneous.Three

end SourceThreeStandalone

section SourceSevenFiniteChunk0

namespace EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_5 : Covered 5 0x8 :=
  certifyPieces 5 [
    ⟨⟨3,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩, 0x8⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_6 : Covered 6 0x38 :=
  certifyPieces 6 [
    ⟨⟨4,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩, 0x8⟩,
    ⟨⟨3,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨3,3,0,⟨0,1,2,0,0,0,1,0,0⟩⟩, 0x20⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_7 : Covered 7 0x10 :=
  certifyPieces 7 [
    ⟨⟨4,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_9 : Covered 9 0x28 :=
  certifyPieces 9 [
    ⟨⟨7,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩, 0x8⟩,
    ⟨⟨4,4,0,⟨0,1,2,0,0,0,1,0,0⟩⟩, 0x20⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_10 : Covered 10 0x2f8 :=
  certifyPieces 10 [
    ⟨⟨3,2,0,⟨2,0,0,0,0,0,2,0,0⟩⟩, 0x220⟩,
    ⟨⟨8,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩, 0x8⟩,
    ⟨⟨4,2,0,⟨1,0,0,0,0,0,2,0,0⟩⟩, 0x80⟩,
    ⟨⟨7,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨4,3,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x40⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_11 : Covered 11 0x90 :=
  certifyPieces 11 [
    ⟨⟨8,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨4,3,0,⟨2,1,2,0,0,0,0,0,0⟩⟩, 0x80⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_12 : Covered 12 0x228 :=
  certifyPieces 12 [
    ⟨⟨5,0,0,⟨2,1,0,0,0,0,0,0,0⟩⟩, 0x200⟩,
    ⟨⟨10,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩, 0x8⟩,
    ⟨⟨8,1,0,⟨1,1,0,1,0,0,2,0,0⟩⟩, 0x20⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_13 : Covered 13 0x890 :=
  certifyPieces 13 [
    ⟨⟨5,2,0,⟨2,1,1,0,0,0,0,0,0⟩⟩, 0x880⟩,
    ⟨⟨10,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

end EricksonSevenFinite

end SourceSevenFiniteChunk0

section SourceSevenFiniteChunk1

namespace EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_17 : Covered 17 0x1228 :=
  certifyPieces 17 [
    ⟨⟨6,0,0,⟨2,1,0,0,0,0,0,0,0⟩⟩, 0x200⟩,
    ⟨⟨15,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩, 0x8⟩,
    ⟨⟨4,4,0,⟨0,0,0,0,0,0,2,0,0⟩⟩, 0x1000⟩,
    ⟨⟨13,1,0,⟨1,1,0,1,0,0,2,0,0⟩⟩, 0x20⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_18 : Covered 18 0x23ef8 :=
  certifyPieces 18 [
    ⟨⟨3,3,0,⟨1,2,1,2,0,0,2,0,0⟩⟩, 0x23448⟩,
    ⟨⟨6,2,0,⟨2,1,1,0,0,0,0,0,0⟩⟩, 0x880⟩,
    ⟨⟨4,4,0,⟨1,0,0,0,0,0,2,0,0⟩⟩, 0x200⟩,
    ⟨⟨15,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨6,6,0,⟨0,1,2,0,0,0,1,0,0⟩⟩, 0x20⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_19 : Covered 19 0x2890 :=
  certifyPieces 19 [
    ⟨⟨4,3,0,⟨1,2,1,0,0,0,2,0,0⟩⟩, 0x2080⟩,
    ⟨⟨6,2,0,⟨2,1,1,1,0,0,0,0,0⟩⟩, 0x800⟩,
    ⟨⟨16,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_20 : Covered 20 0x21228 :=
  certifyPieces 20 [
    ⟨⟨5,2,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x21028⟩,
    ⟨⟨6,3,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x200⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_21 : Covered 21 0x82890 :=
  certifyPieces 21 [
    ⟨⟨4,3,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x82890⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_24 : Covered 24 0x121228 :=
  certifyPieces 24 [
    ⟨⟨7,7,0,⟨0,1,2,0,0,0,1,0,0⟩⟩, 0x121020⟩,
    ⟨⟨22,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩, 0x8⟩,
    ⟨⟨5,5,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x200⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_25 : Covered 25 0x282890 :=
  certifyPieces 25 [
    ⟨⟨4,4,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x82810⟩,
    ⟨⟨5,3,0,⟨0,2,2,1,0,0,2,0,0⟩⟩, 0x80⟩,
    ⟨⟨7,2,0,⟨2,1,1,1,0,0,0,0,0⟩⟩, 0x200000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_27 : Covered 27 0x1121228 :=
  certifyPieces 27 [
    ⟨⟨5,4,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x1021028⟩,
    ⟨⟨5,5,0,⟨1,0,0,0,0,0,2,0,0⟩⟩, 0x100200⟩] (by decide +kernel)

end EricksonSevenFinite

end SourceSevenFiniteChunk1

section SourceSevenFiniteChunk2

namespace EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_28 : Covered 28 0xb3e3ef8 :=
  certifyPieces 28 [
    ⟨⟨6,2,0,⟨2,0,0,0,0,0,2,0,0⟩⟩, 0xb1e3220⟩,
    ⟨⟨5,3,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x890⟩,
    ⟨⟨5,5,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x200400⟩,
    ⟨⟨26,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩, 0x8⟩,
    ⟨⟨7,4,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x40⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_29 : Covered 29 0x2282890 :=
  certifyPieces 29 [
    ⟨⟨8,0,0,⟨2,0,0,0,0,0,0,0,0⟩⟩, 0x2282000⟩,
    ⟨⟨5,5,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x810⟩,
    ⟨⟨4,3,1,⟨2,1,2,1,0,1,2,2,0⟩⟩, 0x80⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_30 : Covered 30 0x9121228 :=
  certifyPieces 30 [
    ⟨⟨8,0,0,⟨2,1,0,0,0,0,0,0,0⟩⟩, 0x9100200⟩,
    ⟨⟨28,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩, 0x8⟩,
    ⟨⟨7,3,0,⟨0,2,1,0,0,0,2,0,0⟩⟩, 0x1000⟩,
    ⟨⟨7,4,0,⟨2,0,2,1,0,0,1,0,0⟩⟩, 0x20000⟩,
    ⟨⟨26,1,0,⟨1,1,0,1,0,0,2,0,0⟩⟩, 0x20⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_31 : Covered 31 0x22282890 :=
  certifyPieces 31 [
    ⟨⟨8,2,0,⟨2,1,1,0,0,0,0,0,0⟩⟩, 0x22280880⟩,
    ⟨⟨7,3,0,⟨1,2,1,0,0,0,2,0,0⟩⟩, 0x2000⟩,
    ⟨⟨28,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_33 : Covered 33 0x49121228 :=
  certifyPieces 33 [
    ⟨⟨7,2,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x48021028⟩,
    ⟨⟨8,3,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x1000200⟩,
    ⟨⟨6,6,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x100000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_34 : Covered 34 0xa2282890 :=
  certifyPieces 34 [
    ⟨⟨6,2,1,⟨2,1,1,1,0,1,2,0,2⟩⟩, 0x22080080⟩,
    ⟨⟨8,4,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x80002000⟩,
    ⟨⟨8,3,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x800⟩,
    ⟨⟨6,6,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x200000⟩,
    ⟨⟨31,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_36 : Covered 36 0x249121228 :=
  certifyPieces 36 [
    ⟨⟨7,2,0,⟨2,0,0,0,0,0,2,0,0⟩⟩, 0x249121220⟩,
    ⟨⟨7,3,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x8⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_37 : Covered 37 0x4a2282890 :=
  certifyPieces 37 [
    ⟨⟨9,0,0,⟨2,0,0,0,0,0,0,0,0⟩⟩, 0x482282000⟩,
    ⟨⟨8,4,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x20000800⟩,
    ⟨⟨5,3,1,⟨2,1,2,1,0,1,2,2,0⟩⟩, 0x80⟩,
    ⟨⟨34,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

end EricksonSevenFinite

end SourceSevenFiniteChunk2

section SourceSevenFiniteChunk3

namespace EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_41 : Covered 41 0x1249121228 :=
  certifyPieces 41 [
    ⟨⟨8,2,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x1048021028⟩,
    ⟨⟨9,3,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x1000200⟩,
    ⟨⟨8,5,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x200100000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_42 : Covered 42 0x24a2282890 :=
  certifyPieces 42 [
    ⟨⟨5,5,0,⟨0,2,2,1,0,0,2,0,0⟩⟩, 0x24a0080880⟩,
    ⟨⟨9,3,0,⟨2,1,1,2,0,0,0,0,0⟩⟩, 0x2000000⟩,
    ⟨⟨9,4,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x2000⟩,
    ⟨⟨8,5,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x200000⟩,
    ⟨⟨39,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_44 : Covered 44 0x21249121228 :=
  certifyPieces 44 [
    ⟨⟨6,6,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x21040021028⟩,
    ⟨⟨8,6,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x209100200⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_45 : Covered 45 0x424a2282890 :=
  certifyPieces 45 [
    ⟨⟨7,3,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x424a2082890⟩,
    ⟨⟨7,5,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x200000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_47 : Covered 47 0x121249121228 :=
  certifyPieces 47 [
    ⟨⟨10,0,0,⟨2,1,0,0,0,0,0,0,0⟩⟩, 0x121209100200⟩,
    ⟨⟨6,5,0,⟨2,0,1,0,0,0,2,0,0⟩⟩, 0x40001008⟩,
    ⟨⟨11,3,0,⟨1,2,1,0,0,0,2,0,0⟩⟩, 0x20000⟩,
    ⟨⟨7,6,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x20⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_48 : Covered 48 0x2424a2282890 :=
  certifyPieces 48 [
    ⟨⟨10,2,0,⟨2,1,1,0,0,0,0,0,0⟩⟩, 0x242422280880⟩,
    ⟨⟨6,5,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x80002010⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_49 : Covered 49 0x921249121228 :=
  certifyPieces 49 [
    ⟨⟨10,10,0,⟨1,1,2,0,0,0,1,0,0⟩⟩, 0x921248121000⟩,
    ⟨⟨10,3,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x1000200⟩,
    ⟨⟨11,4,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x20⟩,
    ⟨⟨23,22,0,⟨1,2,1,2,0,0,1,0,0⟩⟩, 0x8⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_50 : Covered 50 0x12424a2282890 :=
  certifyPieces 50 [
    ⟨⟨10,3,0,⟨2,1,2,0,0,0,0,0,0⟩⟩, 0x242422280080⟩,
    ⟨⟨9,4,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x1000080002800⟩,
    ⟨⟨23,2,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

end EricksonSevenFinite

end SourceSevenFiniteChunk3

section SourceSevenFiniteChunk4

namespace EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_52 : Covered 52 0x2921249121228 :=
  certifyPieces 52 [
    ⟨⟨7,3,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x2920049120220⟩,
    ⟨⟨8,5,0,⟨1,0,2,0,0,0,2,0,0⟩⟩, 0x200001008⟩,
    ⟨⟨10,4,0,⟨2,1,1,2,0,0,0,0,0⟩⟩, 0x1000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_53 : Covered 53 0x52424a2282890 :=
  certifyPieces 53 [
    ⟨⟨7,7,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x5242080200810⟩,
    ⟨⟨10,3,0,⟨2,0,2,2,0,0,1,0,0⟩⟩, 0x402080000⟩,
    ⟨⟨8,5,0,⟨1,1,2,0,0,0,2,0,0⟩⟩, 0x2000⟩,
    ⟨⟨10,5,0,⟨1,1,0,0,0,0,2,0,0⟩⟩, 0x20000000⟩,
    ⟨⟨6,4,1,⟨2,1,2,1,0,1,2,0,2⟩⟩, 0x80⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_54 : Covered 54 0x12921249121228 :=
  certifyPieces 54 [
    ⟨⟨8,3,0,⟨2,0,1,0,0,0,2,0,0⟩⟩, 0x12821241021008⟩,
    ⟨⟨7,7,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x100008000020⟩,
    ⟨⟨10,3,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x100000⟩,
    ⟨⟨7,4,2,⟨2,2,2,2,0,0,0,2,1⟩⟩, 0x200⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_55 : Covered 55 0x252424a2282890 :=
  certifyPieces 55 [
    ⟨⟨8,3,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x250424a2082890⟩,
    ⟨⟨10,4,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x200000200000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_60 : Covered 60 0x52921249121228 :=
  certifyPieces 60 [
    ⟨⟨10,2,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x52901048021028⟩,
    ⟨⟨11,3,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x1000200⟩,
    ⟨⟨8,7,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x20200000000⟩,
    ⟨⟨9,7,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x100000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_61 : Covered 61 0xa52424a2282890 :=
  certifyPieces 61 [
    ⟨⟨9,2,1,⟨2,1,1,1,0,1,2,0,2⟩⟩, 0xa0202022080080⟩,
    ⟨⟨8,7,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x5040480000000⟩,
    ⟨⟨11,3,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x800⟩,
    ⟨⟨11,4,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x2000⟩,
    ⟨⟨9,7,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x200000⟩,
    ⟨⟨19,3,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_66 : Covered 66 0x1052921249121228 :=
  certifyPieces 66 [
    ⟨⟨9,3,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x1052120209100200⟩,
    ⟨⟨8,7,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x800040021028⟩,
    ⟨⟨11,5,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x1000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_67 : Covered 67 0x20a52424a2282890 :=
  certifyPieces 67 [
    ⟨⟨12,0,0,⟨2,0,0,0,0,0,0,0,0⟩⟩, 0x20a5240482282000⟩,
    ⟨⟨9,7,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x2000000010⟩,
    ⟨⟨9,8,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x20000800⟩,
    ⟨⟨8,3,1,⟨2,1,2,1,0,1,2,2,0⟩⟩, 0x80⟩] (by decide +kernel)

end EricksonSevenFinite

end SourceSevenFiniteChunk4

section SourceSevenFiniteChunk5

namespace EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_69 : Covered 69 0x41052921249121228 :=
  certifyPieces 69 [
    ⟨⟨11,1,0,⟨2,2,0,1,0,0,1,0,0⟩⟩, 0x41052921248121028⟩,
    ⟨⟨11,5,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x200⟩,
    ⟨⟨17,4,0,⟨0,0,0,0,0,0,2,0,0⟩⟩, 0x1000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_70 : Covered 70 0x820a52424a2282890 :=
  certifyPieces 70 [
    ⟨⟨8,5,0,⟨2,1,0,0,0,0,2,0,0⟩⟩, 0x820a5240482280000⟩,
    ⟨⟨12,2,0,⟨2,1,1,1,0,0,0,0,0⟩⟩, 0x2020000800⟩,
    ⟨⟨12,3,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x2000⟩,
    ⟨⟨9,3,1,⟨2,1,0,2,0,1,2,0,1⟩⟩, 0x80⟩,
    ⟨⟨11,6,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_72 : Covered 72 0x241052921249121228 :=
  certifyPieces 72 [
    ⟨⟨12,3,0,⟨2,0,2,1,0,0,1,0,0⟩⟩, 0x41050921240120000⟩,
    ⟨⟨10,5,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x200002000000001028⟩,
    ⟨⟨7,7,2,⟨2,2,2,2,0,0,0,2,1⟩⟩, 0x8000200⟩,
    ⟨⟨12,4,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x1000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_73 : Covered 73 0x4820a52424a2282890 :=
  certifyPieces 73 [
    ⟨⟨11,2,1,⟨2,1,1,2,0,1,0,2,1⟩⟩, 0x4820a0242422280080⟩,
    ⟨⟨7,7,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x4000080002810⟩,
    ⟨⟨9,4,0,⟨2,0,0,0,0,0,2,0,0⟩⟩, 0x1000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_74 : Covered 74 0x1241052921249121228 :=
  certifyPieces 74 [
    ⟨⟨8,8,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x1201052800040021028⟩,
    ⟨⟨10,8,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x40000021209100200⟩,
    ⟨⟨11,6,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x100000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_75 : Covered 75 0x24820a52424a2282890 :=
  certifyPieces 75 [
    ⟨⟨9,4,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x24820250024a0082810⟩,
    ⟨⟨9,7,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x80040002200000⟩,
    ⟨⟨8,5,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, 0x80⟩,
    ⟨⟨17,4,0,⟨0,0,2,0,0,0,2,0,0⟩⟩, 0x200000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_80 : Covered 80 0x5241052921249121228 :=
  certifyPieces 80 [
    ⟨⟨13,0,0,⟨2,1,0,0,0,0,0,0,0⟩⟩, 0x5241052121209100200⟩,
    ⟨⟨7,7,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x800000020020⟩,
    ⟨⟨26,2,0,⟨0,2,1,0,0,0,2,0,0⟩⟩, 0x40000000⟩,
    ⟨⟨8,6,1,⟨2,0,1,0,0,1,2,1,0⟩⟩, 0x1000⟩,
    ⟨⟨38,38,0,⟨1,2,1,2,0,0,1,0,0⟩⟩, 0x8⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_81 : Covered 81 0xa4820a52424a2282890 :=
  certifyPieces 81 [
    ⟨⟨13,2,0,⟨2,1,1,0,0,0,0,0,0⟩⟩, 0xa4820a4242422280880⟩,
    ⟨⟨8,8,0,⟨0,2,0,2,0,0,2,0,0⟩⟩, 0x80002000⟩,
    ⟨⟨11,7,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨10,8,0,⟨0,0,0,0,0,0,2,0,0⟩⟩, 0x1000000000000⟩] (by decide +kernel)

end EricksonSevenFinite

end SourceSevenFiniteChunk5

section SourceSevenFiniteChunk6

namespace EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_87 : Covered 87 0x105241052921249121228 :=
  certifyPieces 87 [
    ⟨⟨10,4,0,⟨2,0,1,0,0,0,2,0,0⟩⟩, 0x101241012801240001008⟩,
    ⟨⟨13,4,0,⟨2,0,2,1,0,0,1,0,0⟩⟩, 0x4000000120000120000⟩,
    ⟨⟨11,8,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x40000008000200⟩,
    ⟨⟨17,4,0,⟨0,2,1,0,0,0,2,0,0⟩⟩, 0x1000000⟩,
    ⟨⟨41,2,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x20⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_88 : Covered 88 0x830f6c30f7b636fb3e3ef8 :=
  certifyPieces 88 [
    ⟨⟨10,4,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x83076830671224a9182a10⟩,
    ⟨⟨12,7,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x8040080a40240220000⟩,
    ⟨⟨12,7,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x1000040040⟩,
    ⟨⟨10,4,3,⟨2,0,2,2,1,0,1,2,0⟩⟩, 0x10000010000400⟩,
    ⟨⟨10,3,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x20⟩,
    ⟨⟨9,5,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, 0x80⟩,
    ⟨⟨17,4,0,⟨1,2,1,0,0,0,2,0,0⟩⟩, 0x2000000⟩,
    ⟨⟨13,3,1,⟨2,0,2,2,0,1,1,1,0⟩⟩, 0x1000⟩,
    ⟨⟨42,42,0,⟨1,2,1,2,0,0,1,0,0⟩⟩, 0x8⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_89 : Covered 89 0x20a4820a52424a2282890 :=
  certifyPieces 89 [
    ⟨⟨12,7,0,⟨2,1,2,0,0,0,0,0,0⟩⟩, 0x20a402080042402280000⟩,
    ⟨⟨13,5,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x25200080000000⟩,
    ⟨⟨17,5,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x80000000000000010⟩,
    ⟨⟨11,11,8,⟨0,1,2,1,2,1,1,1,0⟩⟩, 0x20000800⟩,
    ⟨⟨7,6,1,⟨2,1,2,1,0,1,2,2,0⟩⟩, 0x80⟩,
    ⟨⟨13,3,1,⟨2,1,2,2,0,1,1,1,0⟩⟩, 0x2000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_91 : Covered 91 0x8105241052921249121228 :=
  certifyPieces 91 [
    ⟨⟨12,2,0,⟨2,0,0,0,0,0,2,0,0⟩⟩, 0x8105201052920249121220⟩,
    ⟨⟨13,4,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x40000001000000000⟩,
    ⟨⟨12,10,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x8⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_92 : Covered 92 0x2020a4820a52424a2282890 :=
  certifyPieces 92 [
    ⟨⟨14,0,0,⟨2,0,0,0,0,0,0,0,0⟩⟩, 0x2020a4020a5240482282000⟩,
    ⟨⟨13,5,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x80000002000000000⟩,
    ⟨⟨22,4,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x20000010⟩,
    ⟨⟨10,3,1,⟨2,1,2,1,0,1,2,2,0⟩⟩, 0x80⟩,
    ⟨⟨9,4,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x800⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_96 : Covered 96 0x88105241052921249121228 :=
  certifyPieces 96 [
    ⟨⟨13,2,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x88105040052901048021028⟩,
    ⟨⟨10,5,0,⟨2,0,0,0,0,0,2,0,0⟩⟩, 0x1000020201100200⟩,
    ⟨⟨14,3,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x200000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_97 : Covered 97 0x12020a4820a52424a2282890 :=
  certifyPieces 97 [
    ⟨⟨10,5,0,⟨2,1,0,0,0,0,2,0,0⟩⟩, 0x12020a0020a5240482280000⟩,
    ⟨⟨14,3,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x80000002020000800⟩,
    ⟨⟨13,3,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x400000000000000000⟩,
    ⟨⟨14,4,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x2000⟩,
    ⟨⟨31,3,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨9,3,3,⟨2,1,0,2,1,0,2,2,1⟩⟩, 0x80⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_111 : Covered 111 0x1088105241052921249121228 :=
  certifyPieces 111 [
    ⟨⟨15,3,0,⟨2,0,2,1,0,0,1,0,0⟩⟩, 0x1088104041050921240120000⟩,
    ⟨⟨11,11,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x1200000000009000200⟩,
    ⟨⟨14,3,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x2000000000008⟩,
    ⟨⟨9,7,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x20⟩,
    ⟨⟨9,6,2,⟨2,2,1,2,1,2,2,1,0⟩⟩, 0x1000⟩] (by decide +kernel)

end EricksonSevenFinite

end SourceSevenFiniteChunk6

section SourceSevenFiniteChunk7

namespace EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_112 : Covered 112 0x212020a4820a52424a2282890 :=
  certifyPieces 112 [
    ⟨⟨14,2,1,⟨2,1,1,2,0,1,0,2,1⟩⟩, 0x21200084820a0242422280080⟩,
    ⟨⟨15,3,0,⟨2,1,1,2,0,0,1,0,0⟩⟩, 0x200000005000080000800⟩,
    ⟨⟨10,10,0,⟨1,2,0,0,0,0,2,0,0⟩⟩, 0x2000000000000002000⟩,
    ⟨⟨12,9,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_114 : Covered 114 0x8001088105241052921249121228 :=
  certifyPieces 114 [
    ⟨⟨15,4,0,⟨2,0,2,1,0,0,1,0,0⟩⟩, 0x1080104041010921200120000⟩,
    ⟨⟨13,6,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x8000008000000042000040001028⟩,
    ⟨⟨11,10,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x1200000000008000000⟩,
    ⟨⟨14,7,0,⟨0,2,1,0,0,0,2,0,0⟩⟩, 0x1000000⟩,
    ⟨⟨11,11,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x200⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_115 : Covered 115 0x1000212020a4820a52424a2282890 :=
  certifyPieces 115 [
    ⟨⟨15,4,0,⟨2,1,2,1,0,0,1,0,0⟩⟩, 0x2120208082021242420200000⟩,
    ⟨⟨13,7,0,⟨1,1,2,0,0,0,2,0,0⟩⟩, 0x10000000000400084000080080000⟩,
    ⟨⟨9,6,1,⟨2,1,2,1,0,1,2,0,2⟩⟩, 0x2000080⟩,
    ⟨⟨11,5,1,⟨2,1,1,0,0,1,2,1,0⟩⟩, 0x2800⟩,
    ⟨⟨11,10,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, (0x2 <<< 72)⟩,
    ⟨⟨37,3,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_124 : Covered 124 0x48001088105241052921249121228 :=
  certifyPieces 124 [
    ⟨⟨16,16,0,⟨1,1,2,0,0,0,1,0,0⟩⟩, 0x48001088105041050921248121000⟩,
    ⟨⟨16,3,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x200000000001000200⟩,
    ⟨⟨11,6,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x2000000000000⟩,
    ⟨⟨17,7,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x20⟩,
    ⟨⟨16,14,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x8⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_125 : Covered 125 0x9000212020a4820a52424a2282890 :=
  certifyPieces 125 [
    ⟨⟨16,3,0,⟨2,1,2,0,0,0,0,0,0⟩⟩, 0x9000212000a4820a0242422280080⟩,
    ⟨⟨16,3,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x200000001000080002000⟩,
    ⟨⟨11,11,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x4000000000010⟩,
    ⟨⟨14,14,8,⟨0,1,2,1,2,1,1,1,0⟩⟩, 0x800⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_136 : Covered 136 0x10048001088105241052921249121228 :=
  certifyPieces 136 [
    ⟨⟨15,2,0,⟨2,0,0,0,0,0,2,0,0⟩⟩, 0x10048001008105201052920249121220⟩,
    ⟨⟨16,6,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x80000000000001000000000⟩,
    ⟨⟨15,8,0,⟨2,1,2,1,0,0,0,0,0⟩⟩, 0x40000000000000000⟩,
    ⟨⟨15,13,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x8⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_137 : Covered 137 0x2009000212020a4820a52424a2282890 :=
  certifyPieces 137 [
    ⟨⟨17,0,0,⟨2,0,0,0,0,0,0,0,0⟩⟩, 0x2009000202020a4020a5240482282000⟩,
    ⟨⟨13,3,3,⟨2,1,2,2,0,2,2,0,2⟩⟩, 0x100000080000000020000000⟩,
    ⟨⟨13,3,1,⟨2,1,2,1,0,1,2,2,0⟩⟩, 0x80⟩,
    ⟨⟨16,6,0,⟨2,1,2,0,0,0,0,0,0⟩⟩, 0x2000000000⟩,
    ⟨⟨12,4,1,⟨2,1,2,1,0,1,2,2,1⟩⟩, 0x800⟩,
    ⟨⟨19,7,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_139 : Covered 139 0x10010048001088105241052921249121228 :=
  certifyPieces 139 [
    ⟨⟨16,1,0,⟨2,2,0,1,0,0,1,0,0⟩⟩, 0x10010048001088105041052921248121028⟩,
    ⟨⟨12,6,0,⟨2,0,0,0,0,0,2,0,0⟩⟩, 0x1000200⟩,
    ⟨⟨33,4,0,⟨0,0,2,0,0,0,2,0,0⟩⟩, 0x200000000000000000⟩] (by decide +kernel)

end EricksonSevenFinite

end SourceSevenFiniteChunk7

section SourceSevenFiniteChunk8

namespace EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_140 : Covered 140 0x2002009000212020a4820a52424a2282890 :=
  certifyPieces 140 [
    ⟨⟨17,2,0,⟨2,1,1,1,0,0,0,0,0⟩⟩, 0x2002009000212000a0820a4242420200800⟩,
    ⟨⟨12,6,0,⟨2,1,0,0,0,0,2,0,0⟩⟩, 0x200000001000082080000⟩,
    ⟨⟨17,3,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x2000⟩,
    ⟨⟨14,3,1,⟨2,1,0,2,0,1,2,0,1⟩⟩, 0x80⟩,
    ⟨⟨17,8,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨33,4,0,⟨1,0,2,0,0,0,2,0,0⟩⟩, 0x400000000000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_157 : Covered 157 0x90010048001088105241052921249121228 :=
  certifyPieces 157 [
    ⟨⟨18,18,0,⟨1,1,2,0,0,0,1,0,0⟩⟩, 0x10000048001088105041050921248121000⟩,
    ⟨⟨18,3,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x80000000000000000200000000001000200⟩,
    ⟨⟨13,6,0,⟨2,0,0,0,0,0,2,0,0⟩⟩, 0x10000000000000000002000000000000⟩,
    ⟨⟨19,8,0,⟨1,1,1,1,0,0,2,0,0⟩⟩, 0x20⟩,
    ⟨⟨18,16,0,⟨1,2,2,2,0,0,1,0,0⟩⟩, 0x8⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_158 : Covered 158 0x12002009000212020a4820a52424a2282890 :=
  certifyPieces 158 [
    ⟨⟨18,3,0,⟨2,1,2,0,0,0,0,0,0⟩⟩, 0x12000009000212000a4820a0242422280080⟩,
    ⟨⟨18,3,0,⟨2,0,1,2,0,0,0,0,0⟩⟩, 0x200000001000080002000⟩,
    ⟨⟨10,6,3,⟨2,1,2,1,1,2,2,2,1⟩⟩, 0x20000000000000000004000000000800⟩,
    ⟨⟨14,11,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_165 : Covered 165 0x2000090010048001088105241052921249121228 :=
  certifyPieces 165 [
    ⟨⟨17,4,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x2000010010048000088101040052800040021028⟩,
    ⟨⟨17,8,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x80000000001000000201000021209100200⟩,
    ⟨⟨12,8,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x4000000100000000000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_166 : Covered 166 0x400012002009000212020a4820a52424a2282890 :=
  certifyPieces 166 [
    ⟨⟨18,4,0,⟨2,1,2,2,0,0,1,0,0⟩⟩, 0x40000200200900001202020800a50000a0000000⟩,
    ⟨⟨17,8,0,⟨2,1,2,0,0,0,0,0,0⟩⟩, 0x100000000002000000402000042402280000⟩,
    ⟨⟨18,9,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x8000000200000000010⟩,
    ⟨⟨14,5,1,⟨2,1,1,0,0,1,2,1,0⟩⟩, 0x2800⟩,
    ⟨⟨9,9,1,⟨2,1,2,1,0,1,2,2,0⟩⟩, 0x80⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_178 : Covered 178 0x202000090010048001088105241052921249121228 :=
  certifyPieces 178 [
    ⟨⟨19,4,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x200000090000048001088005241040121209100200⟩,
    ⟨⟨14,5,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x2000000000000000000100000002800040020020⟩,
    ⟨⟨18,4,0,⟨2,2,1,2,0,0,1,0,0⟩⟩, 0x10000000000000000000000000000008⟩,
    ⟨⟨14,3,2,⟨2,2,1,0,1,0,2,2,0⟩⟩, 0x10000000001000⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_179 : Covered 179 0x40400012002009000212020a4820a52424a2282890 :=
  certifyPieces 179 [
    ⟨⟨19,4,0,⟨2,1,2,0,0,0,0,0,0⟩⟩, 0x40000012000009000212000a482080242402280000⟩,
    ⟨⟨19,4,0,⟨2,1,1,2,0,0,1,0,0⟩⟩, 0x4000000020000000000200000005000080000000⟩,
    ⟨⟨14,3,2,⟨2,2,1,1,1,0,2,2,0⟩⟩, 0x20000000002000⟩,
    ⟨⟨15,4,1,⟨2,1,2,1,0,1,2,0,2⟩⟩, 0x80⟩,
    ⟨⟨16,10,0,⟨1,2,1,0,0,0,2,0,0⟩⟩, 0x20000000⟩,
    ⟨⟨25,7,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩,
    ⟨⟨12,6,3,⟨2,1,2,1,1,2,2,1,2⟩⟩, 0x800⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_193 : Covered 193 0x400202000090010048001088105241052921249121228 :=
  certifyPieces 193 [
    ⟨⟨19,1,0,⟨2,2,0,1,0,0,1,0,0⟩⟩, 0x400202000010010048001088105041052921248121028⟩,
    ⟨⟨19,7,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x80000000000000000200000000001000200⟩] (by decide +kernel)

end EricksonSevenFinite

end SourceSevenFiniteChunk8

section SourceSevenFiniteChunk9

namespace EricksonSevenFinite

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_194 : Covered 194 0x80040400012002009000212020a4820a52424a2282890 :=
  certifyPieces 194 [
    ⟨⟨20,2,0,⟨2,1,1,1,0,0,0,0,0⟩⟩, 0x80040400002002009000212000a0820a4242420200800⟩,
    ⟨⟨20,3,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x200000001000080002000⟩,
    ⟨⟨18,6,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x100000000000000000400000000002080000⟩,
    ⟨⟨17,3,1,⟨2,1,0,2,0,1,2,0,1⟩⟩, 0x80⟩,
    ⟨⟨19,10,0,⟨1,1,1,0,0,0,2,0,0⟩⟩, 0x10⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_206 : Covered 206 0x2000400202000090010048001088105241052921249121228 :=
  certifyPieces 206 [
    ⟨⟨17,4,0,⟨2,0,1,0,0,0,2,0,0⟩⟩, 0x2000400202000090010048001080101241012801240001008⟩,
    ⟨⟨20,6,0,⟨2,0,2,0,0,0,0,0,0⟩⟩, 0x8004000040020009100200⟩,
    ⟨⟨14,7,0,⟨2,2,1,1,0,0,2,0,0⟩⟩, 0x100000020020⟩] (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cover_207 : Covered 207 0x400080040400012002009000212020a4820a52424a2282890 :=
  certifyPieces 207 [
    ⟨⟨17,4,0,⟨2,1,1,0,0,0,2,0,0⟩⟩, 0x40008004040001200200900021202024820250024a0082810⟩,
    ⟨⟨19,5,0,⟨2,2,2,2,0,0,1,0,0⟩⟩, 0x8000080040002200000⟩,
    ⟨⟨16,5,0,⟨2,1,0,2,0,0,2,0,0⟩⟩, 0x80⟩,
    ⟨⟨14,8,0,⟨2,1,1,1,0,0,2,0,0⟩⟩, 0x200000000000⟩] (by decide +kernel)

end EricksonSevenFinite

end SourceSevenFiniteChunk9

section SourceSevenFiniteRows

namespace EricksonSevenFinite

def table : Array Row := #[
  ⟨0,0,empty 0⟩,
  ⟨1,0,empty 1⟩,
  ⟨2,0,empty 2⟩,
  ⟨3,0,empty 3⟩,
  ⟨4,0,empty 4⟩,
  ⟨5,0x8,cover_5⟩,
  ⟨6,0x38,cover_6⟩,
  ⟨7,0x10,cover_7⟩,
  ⟨8,0,empty 8⟩,
  ⟨9,0x28,cover_9⟩,
  ⟨10,0x2f8,cover_10⟩,
  ⟨11,0x90,cover_11⟩,
  ⟨12,0x228,cover_12⟩,
  ⟨13,0x890,cover_13⟩,
  ⟨14,0,empty 14⟩,
  ⟨15,0,empty 15⟩,
  ⟨16,0,empty 16⟩,
  ⟨17,0x1228,cover_17⟩,
  ⟨18,0x23ef8,cover_18⟩,
  ⟨19,0x2890,cover_19⟩,
  ⟨20,0x21228,cover_20⟩,
  ⟨21,0x82890,cover_21⟩,
  ⟨22,0,empty 22⟩,
  ⟨23,0,empty 23⟩,
  ⟨24,0x121228,cover_24⟩,
  ⟨25,0x282890,cover_25⟩,
  ⟨26,0,empty 26⟩,
  ⟨27,0x1121228,cover_27⟩,
  ⟨28,0xb3e3ef8,cover_28⟩,
  ⟨29,0x2282890,cover_29⟩,
  ⟨30,0x9121228,cover_30⟩,
  ⟨31,0x22282890,cover_31⟩,
  ⟨32,0,empty 32⟩,
  ⟨33,0x49121228,cover_33⟩,
  ⟨34,0xa2282890,cover_34⟩,
  ⟨35,0,empty 35⟩,
  ⟨36,0x249121228,cover_36⟩,
  ⟨37,0x4a2282890,cover_37⟩,
  ⟨38,0,empty 38⟩,
  ⟨39,0,empty 39⟩,
  ⟨40,0,empty 40⟩,
  ⟨41,0x1249121228,cover_41⟩,
  ⟨42,0x24a2282890,cover_42⟩,
  ⟨43,0,empty 43⟩,
  ⟨44,0x21249121228,cover_44⟩,
  ⟨45,0x424a2282890,cover_45⟩,
  ⟨46,0,empty 46⟩,
  ⟨47,0x121249121228,cover_47⟩,
  ⟨48,0x2424a2282890,cover_48⟩,
  ⟨49,0x921249121228,cover_49⟩,
  ⟨50,0x12424a2282890,cover_50⟩,
  ⟨51,0,empty 51⟩,
  ⟨52,0x2921249121228,cover_52⟩,
  ⟨53,0x52424a2282890,cover_53⟩,
  ⟨54,0x12921249121228,cover_54⟩,
  ⟨55,0x252424a2282890,cover_55⟩,
  ⟨56,0,empty 56⟩,
  ⟨57,0,empty 57⟩,
  ⟨58,0,empty 58⟩,
  ⟨59,0,empty 59⟩,
  ⟨60,0x52921249121228,cover_60⟩,
  ⟨61,0xa52424a2282890,cover_61⟩,
  ⟨62,0,empty 62⟩,
  ⟨63,0,empty 63⟩,
  ⟨64,0,empty 64⟩,
  ⟨65,0,empty 65⟩,
  ⟨66,0x1052921249121228,cover_66⟩,
  ⟨67,0x20a52424a2282890,cover_67⟩,
  ⟨68,0,empty 68⟩,
  ⟨69,0x41052921249121228,cover_69⟩,
  ⟨70,0x820a52424a2282890,cover_70⟩,
  ⟨71,0,empty 71⟩,
  ⟨72,0x241052921249121228,cover_72⟩,
  ⟨73,0x4820a52424a2282890,cover_73⟩,
  ⟨74,0x1241052921249121228,cover_74⟩,
  ⟨75,0x24820a52424a2282890,cover_75⟩,
  ⟨76,0,empty 76⟩,
  ⟨77,0,empty 77⟩,
  ⟨78,0,empty 78⟩,
  ⟨79,0,empty 79⟩,
  ⟨80,0x5241052921249121228,cover_80⟩,
  ⟨81,0xa4820a52424a2282890,cover_81⟩,
  ⟨82,0,empty 82⟩,
  ⟨83,0,empty 83⟩,
  ⟨84,0,empty 84⟩,
  ⟨85,0,empty 85⟩,
  ⟨86,0,empty 86⟩,
  ⟨87,0x105241052921249121228,cover_87⟩,
  ⟨88,0x830f6c30f7b636fb3e3ef8,cover_88⟩,
  ⟨89,0x20a4820a52424a2282890,cover_89⟩,
  ⟨90,0,empty 90⟩,
  ⟨91,0x8105241052921249121228,cover_91⟩,
  ⟨92,0x2020a4820a52424a2282890,cover_92⟩,
  ⟨93,0,empty 93⟩,
  ⟨94,0,empty 94⟩,
  ⟨95,0,empty 95⟩,
  ⟨96,0x88105241052921249121228,cover_96⟩,
  ⟨97,0x12020a4820a52424a2282890,cover_97⟩,
  ⟨98,0,empty 98⟩,
  ⟨99,0,empty 99⟩,
  ⟨100,0,empty 100⟩,
  ⟨101,0,empty 101⟩,
  ⟨102,0,empty 102⟩,
  ⟨103,0,empty 103⟩,
  ⟨104,0,empty 104⟩,
  ⟨105,0,empty 105⟩,
  ⟨106,0,empty 106⟩,
  ⟨107,0,empty 107⟩,
  ⟨108,0,empty 108⟩,
  ⟨109,0,empty 109⟩,
  ⟨110,0,empty 110⟩,
  ⟨111,0x1088105241052921249121228,cover_111⟩,
  ⟨112,0x212020a4820a52424a2282890,cover_112⟩,
  ⟨113,0,empty 113⟩,
  ⟨114,0x8001088105241052921249121228,cover_114⟩,
  ⟨115,0x1000212020a4820a52424a2282890,cover_115⟩,
  ⟨116,0,empty 116⟩,
  ⟨117,0,empty 117⟩,
  ⟨118,0,empty 118⟩,
  ⟨119,0,empty 119⟩,
  ⟨120,0,empty 120⟩,
  ⟨121,0,empty 121⟩,
  ⟨122,0,empty 122⟩,
  ⟨123,0,empty 123⟩,
  ⟨124,0x48001088105241052921249121228,cover_124⟩,
  ⟨125,0x9000212020a4820a52424a2282890,cover_125⟩,
  ⟨126,0,empty 126⟩,
  ⟨127,0,empty 127⟩,
  ⟨128,0,empty 128⟩,
  ⟨129,0,empty 129⟩,
  ⟨130,0,empty 130⟩,
  ⟨131,0,empty 131⟩,
  ⟨132,0,empty 132⟩,
  ⟨133,0,empty 133⟩,
  ⟨134,0,empty 134⟩,
  ⟨135,0,empty 135⟩,
  ⟨136,0x10048001088105241052921249121228,cover_136⟩,
  ⟨137,0x2009000212020a4820a52424a2282890,cover_137⟩,
  ⟨138,0,empty 138⟩,
  ⟨139,0x10010048001088105241052921249121228,cover_139⟩,
  ⟨140,0x2002009000212020a4820a52424a2282890,cover_140⟩,
  ⟨141,0,empty 141⟩,
  ⟨142,0,empty 142⟩,
  ⟨143,0,empty 143⟩,
  ⟨144,0,empty 144⟩,
  ⟨145,0,empty 145⟩,
  ⟨146,0,empty 146⟩,
  ⟨147,0,empty 147⟩,
  ⟨148,0,empty 148⟩,
  ⟨149,0,empty 149⟩,
  ⟨150,0,empty 150⟩,
  ⟨151,0,empty 151⟩,
  ⟨152,0,empty 152⟩,
  ⟨153,0,empty 153⟩,
  ⟨154,0,empty 154⟩,
  ⟨155,0,empty 155⟩,
  ⟨156,0,empty 156⟩,
  ⟨157,0x90010048001088105241052921249121228,cover_157⟩,
  ⟨158,0x12002009000212020a4820a52424a2282890,cover_158⟩,
  ⟨159,0,empty 159⟩,
  ⟨160,0,empty 160⟩,
  ⟨161,0,empty 161⟩,
  ⟨162,0,empty 162⟩,
  ⟨163,0,empty 163⟩,
  ⟨164,0,empty 164⟩,
  ⟨165,0x2000090010048001088105241052921249121228,cover_165⟩,
  ⟨166,0x400012002009000212020a4820a52424a2282890,cover_166⟩,
  ⟨167,0,empty 167⟩,
  ⟨168,0,empty 168⟩,
  ⟨169,0,empty 169⟩,
  ⟨170,0,empty 170⟩,
  ⟨171,0,empty 171⟩,
  ⟨172,0,empty 172⟩,
  ⟨173,0,empty 173⟩,
  ⟨174,0,empty 174⟩,
  ⟨175,0,empty 175⟩,
  ⟨176,0,empty 176⟩,
  ⟨177,0,empty 177⟩,
  ⟨178,0x202000090010048001088105241052921249121228,cover_178⟩,
  ⟨179,0x40400012002009000212020a4820a52424a2282890,cover_179⟩,
  ⟨180,0,empty 180⟩,
  ⟨181,0,empty 181⟩,
  ⟨182,0,empty 182⟩,
  ⟨183,0,empty 183⟩,
  ⟨184,0,empty 184⟩,
  ⟨185,0,empty 185⟩,
  ⟨186,0,empty 186⟩,
  ⟨187,0,empty 187⟩,
  ⟨188,0,empty 188⟩,
  ⟨189,0,empty 189⟩,
  ⟨190,0,empty 190⟩,
  ⟨191,0,empty 191⟩,
  ⟨192,0,empty 192⟩,
  ⟨193,0x400202000090010048001088105241052921249121228,cover_193⟩,
  ⟨194,0x80040400012002009000212020a4820a52424a2282890,cover_194⟩,
  ⟨195,0,empty 195⟩,
  ⟨196,0,empty 196⟩,
  ⟨197,0,empty 197⟩,
  ⟨198,0,empty 198⟩,
  ⟨199,0,empty 199⟩,
  ⟨200,0,empty 200⟩,
  ⟨201,0,empty 201⟩,
  ⟨202,0,empty 202⟩,
  ⟨203,0,empty 203⟩,
  ⟨204,0,empty 204⟩,
  ⟨205,0,empty 205⟩,
  ⟨206,0x2000400202000090010048001088105241052921249121228,cover_206⟩,
  ⟨207,0x400080040400012002009000212020a4820a52424a2282890,cover_207⟩
]

end EricksonSevenFinite

end SourceSevenFiniteRows

section SourceSevenFiniteFinish

namespace EricksonSevenFinite
open EricksonXorArithmetic

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private def checkRow (i : Nat) : Bool :=
  let r := table[i]!
  let b₁ := bad.contains (i-1)
  let b₂ := bad.contains (i-2)
  decide (r.c = i) &&
    forbidden.all (fun m =>
      !(decide (m < i) && (!bad.contains (m-1) || b₁) && (!bad.contains (m-2) || b₂)) ||
        r.mask.testBit m)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem all_rows : (List.range 208).all checkRow = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- Every finite pair missed by the two XOR shifts admits a homogeneous coloring. -/
theorem finite_residual {c m : Nat} (bound : c < 208) (need : required c m = true) :
    ∃ w : Template, Fits w c m := by
  have row := List.all_eq_true.mp all_rows c (List.mem_range.mpr bound)
  change (decide (table[c]!.c = c) && _) = true at row
  simp only [Bool.and_eq_true] at row
  obtain ⟨eq,all⟩ := row
  have heq := of_decide_eq_true eq
  unfold required at need
  simp only [Bool.and_eq_true] at need
  have mem : m ∈ forbidden := List.contains_iff_mem.mp need.1.1.1
  have bit := List.all_eq_true.mp all m mem
  simp only [need.1.1.2,need.1.2,need.2,Bool.true_and,Bool.not_true,Bool.false_or] at bit
  simpa [heq] using table[c]!.proof m bit

end EricksonSevenFinite

end SourceSevenFiniteFinish

section SourceSevenFiniteStock

/-! Connect the independently certified arithmetic witnesses to the three-class
formalization of @ordinarybob's homogeneous palette construction. -/
namespace EricksonSevenFinite
open Erickson.Homogeneous
open Erickson.Homogeneous.Three
open OMA.S_opg_exact_colorings_of_graphs

private def mode : Nat → Mode
  | 0 => .off
  | 1 => .shared
  | _+2 => .unique

private theorem counted (k n : Nat) : (mode k).count n = pick k n := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero =>
      change (if 0 < n then 1 else 0) = min n 1
      cases n with
      | zero => decide
      | succ n => simp [Nat.min_eq_right (show 1 ≤ n+1 by omega)]
    | succ k => simp [mode,Mode.count,pick]

private def decode (w : EricksonSevenFinite.Modes) : Modes3 :=
  ⟨mode w.aa,mode w.atail,mode w.bb,mode w.btail,mode w.dd,mode w.dtail,
    mode w.ab,mode w.ad,mode w.bd⟩

private theorem decodes (w : EricksonSevenFinite.Modes) (a b d : Nat) :
    (decode w).mass a b d = mass w a b d := by
  simp only [decode,Modes3.mass,Nat.choose_two_right,counted,mass]
  omega

theorem homogeneous_avoids {w : Template} {c m : Nat} (h : Fits w c m) : ¬ P c m := by
  obtain ⟨room,whole,skip⟩ := h
  apply homogeneous3 (decode w.modes) room
  · simpa only [decodes] using whole
  · intro x y z
    simpa only [decodes] using skip x.val (Nat.le_of_lt_succ x.isLt) y.val (Nat.le_of_lt_succ y.isLt) z.val (Nat.le_of_lt_succ z.isLt)

theorem finite_residual_avoids {c m : Nat} (bound : c<208) (need : required c m = true) :
    ¬ P c m := by
  obtain ⟨w,hw⟩ := finite_residual bound need
  exact homogeneous_avoids hw

end EricksonSevenFinite

end SourceSevenFiniteStock

section SourceThreeFourSixAvoid

namespace EricksonFamily.ThreeFourSix

/-- A second finite-graph realization of the known all-c exclusion m=16.
The public triangular families are credited to @ordinarybob. -/
theorem avoid_sixteen {c : Nat} (gt : 16<c) : ¬OMA.S_opg_exact_colorings_of_graphs.P c 16 := by
  obtain finite | block := uniform16 gt
  · obtain ⟨w,hw⟩ := finite
    exact EricksonSevenFinite.homogeneous_avoids hw
  · obtain ⟨n,_,_,shape,_⟩ := block
    exact avoid16_of_layout gt shape

end EricksonFamily.ThreeFourSix

end SourceThreeFourSixAvoid

section SourceXorDataCore

namespace EricksonXorArithmetic

def valid (k code : Nat) : Prop :=
  let n := code%64
  let a := code/64%16
  let b := code/1024%8
  let e := code/8192%8
  let d := code/65536
  4*a+6*b+7*e+8*d ≤ n ∧ k+3*a+8*b+14*e+21*d=n*(n-1)/2

instance (k code : Nat) : Decidable (valid k code) := by unfold valid; infer_instance

theorem apply_code {k code : Nat} (ok : valid k code) : Realizable k :=
  ⟨_,_,_,_,_,ok⟩

structure PosBlock where
  start : Nat
  words : Array Nat
  checked : ((List.range words.size).all fun i =>
    if start+i ∈ bad then true else decide (valid (start+i) words[i]!)) = true

theorem block_witness (b : PosBlock) {i : Nat} (small : i<b.words.size)
    (outside : b.start+i ∉ bad) : Realizable (b.start+i) := by
  have h := List.all_eq_true.mp b.checked i (List.mem_range.mpr small)
  apply apply_code (code:=b.words[i]!)
  exact of_decide_eq_true (by simpa [outside] using h)

def ineligible (n : Nat) : Bool :=
  (List.range 7).all fun a => (List.range 5).all fun b => (List.range 4).all fun e =>
    (List.range 4).all fun d =>
      if 4*a+6*b+7*e+8*d ≤ n then decide (n*(n-1)/2-(3*a+8*b+14*e+21*d) ∉ bad)
      else true

end EricksonXorArithmetic

end SourceXorDataCore

section SourceXorChunk0

namespace EricksonXorArithmetic

def bp0 : PosBlock := ⟨0,#[0,2,0,3,0,0,4,69,0,0,5,0,70,1031,8200,6,0,0,71,0,1032,7,136,0],by decide +kernel⟩

def bp1 : PosBlock := ⟨24,#[65546,72,0,0,8,0,137,8202,0,73,1098,0,9,1034,8267,138,0,8203,74,0,1099,10,0,1035],by decide +kernel⟩

def bp2 : PosBlock := ⟨48,#[0,139,2060,0,75,0,65613,11,9229,204,1036,0,140,8269,2061,76,8205,0,12,1101,0,205,1037,0],by decide +kernel⟩

def bp3 : PosBlock := ⟨72,#[141,0,8270,77,66575,8206,13,0,1102,65615,206,1038,65551,142,0,0,78,2063,0,14,16400,65680,1103,0],by decide +kernel⟩

def bp4 : PosBlock := ⟨96,#[207,1039,9232,143,8336,2128,79,8272,2064,15,8208,66577,272,1104,0,208,1040,0,144,65553,8337,80,73746,8273],by decide +kernel⟩

def bp5 : PosBlock := ⟨120,#[16,66642,8209,0,273,1105,65682,209,1041,65618,145,9234,65554,81,2130,0,17,2066,0,8210,16467,274,1106,16403],by decide +kernel⟩

def bp6 : PosBlock := ⟨144,#[210,1042,9299,146,8403,9235,82,8339,2131,18,8275,2067,0,8211,66644,275,1107,66580,211,1043,0,147,65620,8404],by decide +kernel⟩

def bp7 : PosBlock := ⟨168,#[83,65556,8340,19,73813,8276,2068,340,8212,0,276,1108,10261,212,1044,65685,148,9301,65621,84,9237,65557,20,2133],by decide +kernel⟩

theorem xneg0 : ineligible 0 = true := by decide +kernel

theorem xneg1 : ineligible 1 = true := by decide +kernel

theorem xneg2 : ineligible 2 = true := by decide +kernel

theorem xneg3 : ineligible 3 = true := by decide +kernel

theorem xneg4 : ineligible 4 = true := by decide +kernel

end EricksonXorArithmetic

end SourceXorChunk0

section SourceXorChunk1

namespace EricksonXorArithmetic

def bp8 : PosBlock := ⟨192,#[0,8277,2069,341,8213,16534,277,1109,16470,213,1045,16406,149,0,9302,85,8406,9238,21,8342,2134,196632,8278,2070],by decide +kernel⟩

def bp9 : PosBlock := ⟨216,#[342,8214,73751,278,1110,66647,214,1046,66583,150,65687,8471,86,65623,8407,22,65559,8343,2135,73880,8279,2071,343,8215],by decide +kernel⟩

def bp10 : PosBlock := ⟨240,#[17432,279,1111,10328,215,1047,10264,151,16408,65688,87,9304,65624,23,9240,65560,8344,2136,408,8280,2072,344,8216,67609],by decide +kernel⟩

def bp11 : PosBlock := ⟨264,#[280,1112,16537,216,1048,16473,152,66585,16409,88,8473,9305,24,8409,9241,65561,8345,2137,409,8281,2073,345,8217,73818],by decide +kernel⟩

def bp12 : PosBlock := ⟨288,#[281,1113,73754,217,1049,66650,153,10266,66586,89,65690,8474,25,65626,8410,9242,65562,8346,2138,410,8282,2074,346,8218],by decide +kernel⟩

def bp13 : PosBlock := ⟨312,#[17499,282,1114,17435,218,1050,10331,154,16475,10267,90,16411,65691,26,9307,65627,8411,9243,65563,8347,2139,411,8283,2075],by decide +kernel⟩

def bp14 : PosBlock := ⟨336,#[347,8219,67676,283,1115,67612,219,1051,16540,155,66652,16476,91,66588,16412,27,8476,9308,65628,8412,9244,65564,8348,2140],by decide +kernel⟩

def bp15 : PosBlock := ⟨360,#[412,8284,2076,348,8220,73885,284,1116,73821,220,1052,73757,156,10333,66653,92,10269,66589,28,65693,8477,9309,65629,8413],by decide +kernel⟩

theorem xneg5 : ineligible 5 = true := by decide +kernel

theorem xneg6 : ineligible 6 = true := by decide +kernel

theorem xneg7 : ineligible 7 = true := by decide +kernel

theorem xneg8 : ineligible 8 = true := by decide +kernel

theorem xneg9 : ineligible 9 = true := by decide +kernel

end EricksonXorArithmetic

end SourceXorChunk1

section SourceXorChunk2

namespace EricksonXorArithmetic

def bp16 : PosBlock := ⟨384,#[9245,65565,8349,2141,413,8285,2077,349,8221,131102,285,1117,17502,221,1053,17438,157,16542,10334,93,16478,10270,29,16414],by decide +kernel⟩

def bp17 : PosBlock := ⟨408,#[65694,8478,9310,65630,8414,9246,65566,8350,2142,414,8286,2078,350,8222,74783,286,1118,67679,222,1054,67615,158,73759,16543],by decide +kernel⟩

def bp18 : PosBlock := ⟨432,#[94,66655,16479,30,66591,16415,65695,8479,9311,65631,8415,9247,65567,8351,2143,415,8287,2079,351,8223,18464,287,1119,73888],by decide +kernel⟩

def bp19 : PosBlock := ⟨456,#[223,1055,73824,159,17440,73760,95,10336,66656,31,10272,66592,16416,65696,8480,9312,65632,8416,9248,65568,8352,2144,416,8288],by decide +kernel⟩

def bp20 : PosBlock := ⟨480,#[2080,352,8224,131169,288,1120,131105,224,1056,17505,160,67617,17441,96,16545,10337,32,16481,10273,66593,16417,65697,8481,9313],by decide +kernel⟩

def bp21 : PosBlock := ⟨504,#[65633,8417,9249,65569,8353,2145,417,8289,2081,353,8225,74850,289,1121,74786,225,1057,67682,161,73826,67618,97,73762,16546],by decide +kernel⟩

def bp22 : PosBlock := ⟨528,#[33,66658,16482,10274,66594,16418,65698,8482,9314,65634,8418,9250,65570,8354,2146,418,8290,2082,354,8226,18531,290,1122,18467],by decide +kernel⟩

def bp23 : PosBlock := ⟨552,#[226,1058,73891,162,17507,73827,98,17443,73763,34,10339,66659,16483,10275,66595,16419,65699,8483,9315,65635,8419,9251,65571,8355],by decide +kernel⟩

theorem xneg10 : ineligible 10 = true := by decide +kernel

theorem xneg11 : ineligible 11 = true := by decide +kernel

theorem xneg12 : ineligible 12 = true := by decide +kernel

theorem xneg13 : ineligible 13 = true := by decide +kernel

theorem xneg14 : ineligible 14 = true := by decide +kernel

end EricksonXorArithmetic

end SourceXorChunk2

section SourceXorChunk3

namespace EricksonXorArithmetic

def bp24 : PosBlock := ⟨576,#[2147,419,8291,2083,355,8227,131236,291,1123,131172,227,1059,131108,163,67684,17508,99,67620,17444,35,16548,10340,66660,16484],by decide +kernel⟩

def bp25 : PosBlock := ⟨600,#[10276,66596,16420,65700,8484,9316,65636,8420,9252,65572,8356,2148,420,8292,2084,356,8228,81957,292,1124,74853,228,1060,74789],by decide +kernel⟩

def bp26 : PosBlock := ⟨624,#[164,73893,67685,100,73829,67621,36,73765,16549,10341,66661,16485,10277,66597,16421,65701,8485,9317,65637,8421,9253,65573,8357,2149],by decide +kernel⟩

def bp27 : PosBlock := ⟨648,#[421,8293,2085,357,8229,132134,293,1125,18534,229,1061,18470,165,131110,73894,101,17510,73830,37,17446,73766,16550,10342,66662],by decide +kernel⟩

def bp28 : PosBlock := ⟨672,#[16486,10278,66598,16422,65702,8486,9318,65638,8422,9254,65574,8358,2150,422,8294,2086,358,8230,75815,294,1126,131239,230,1062],by decide +kernel⟩

def bp29 : PosBlock := ⟨696,#[131175,166,74791,131111,102,67687,17511,38,67623,17447,73767,16551,10343,66663,16487,10279,66599,16423,65703,8487,9319,65639,8423,9255],by decide +kernel⟩

def bp30 : PosBlock := ⟨720,#[65575,8359,2151,423,8295,2087,359,8231,82024,295,1127,81960,231,1063,74856,167,18472,74792,103,73896,67688,39,73832,67624],by decide +kernel⟩

def bp31 : PosBlock := ⟨744,#[17448,73768,16552,10344,66664,16488,10280,66600,16424,65704,8488,9320,65640,8424,9256,65576,8360,2152,424,8296,2088,360,8232,132201],by decide +kernel⟩

theorem xneg15 : ineligible 15 = true := by decide +kernel

theorem xneg16 : ineligible 16 = true := by decide +kernel

theorem xneg17 : ineligible 17 = true := by decide +kernel

theorem xneg18 : ineligible 18 = true := by decide +kernel

theorem xneg19 : ineligible 19 = true := by decide +kernel

end EricksonXorArithmetic

end SourceXorChunk3

section SourceXorChunk4

namespace EricksonXorArithmetic

def bp32 : PosBlock := ⟨768,#[296,1128,132137,232,1064,18537,168,131177,18473,104,131113,73897,40,17513,73833,67625,17449,73769,16553,10345,66665,16489,10281,66601],by decide +kernel⟩

def bp33 : PosBlock := ⟨792,#[16425,65705,8489,9321,65641,8425,9257,65577,8361,2153,425,8297,2089,361,8233,75882,297,1129,75818,233,1065,131242,169,74858],by decide +kernel⟩

def bp34 : PosBlock := ⟨816,#[131178,105,74794,131114,41,67690,17514,73834,67626,17450,73770,16554,10346,66666,16490,10282,66602,16426,65706,8490,9322,65642,8426,9258],by decide +kernel⟩

def bp35 : PosBlock := ⟨840,#[65578,8362,2154,426,8298,2090,362,8234,82091,298,1130,82027,234,1066,81963,170,18539,74859,106,18475,74795,42,73899,67691],by decide +kernel⟩

def bp36 : PosBlock := ⟨864,#[17515,73835,67627,17451,73771,16555,10347,66667,16491,10283,66603,16427,65707,8491,9323,65643,8427,9259,65579,8363,2155,427,8299,2091],by decide +kernel⟩

def bp37 : PosBlock := ⟨888,#[363,8235,139308,299,1131,132204,235,1067,132140,171,131244,18540,107,131180,18476,43],by decide +kernel⟩

theorem xneg20 : ineligible 20 = true := by decide +kernel

theorem xneg21 : ineligible 21 = true := by decide +kernel

theorem xneg22 : ineligible 22 = true := by decide +kernel

theorem xneg23 : ineligible 23 = true := by decide +kernel

theorem xneg24 : ineligible 24 = true := by decide +kernel

end EricksonXorArithmetic

end SourceXorChunk4

section SourceXorClassification

namespace EricksonXorArithmetic

private theorem finite_witness {k : Nat} (bound : k<904) (outside : k∉bad) : Realizable k := by
  by_cases k0 : k<24
  · have size : k-0<bp0.words.size := by change k-0<24; omega
    have at_k : bp0.start+(k-0)=k := by change 0+(k-0)=k; omega
    simpa only [at_k] using (block_witness bp0 size (by simpa only [at_k] using outside))
  by_cases k1 : k<48
  · have size : k-24<bp1.words.size := by change k-24<24; omega
    have at_k : bp1.start+(k-24)=k := by change 24+(k-24)=k; omega
    simpa only [at_k] using (block_witness bp1 size (by simpa only [at_k] using outside))
  by_cases k2 : k<72
  · have size : k-48<bp2.words.size := by change k-48<24; omega
    have at_k : bp2.start+(k-48)=k := by change 48+(k-48)=k; omega
    simpa only [at_k] using (block_witness bp2 size (by simpa only [at_k] using outside))
  by_cases k3 : k<96
  · have size : k-72<bp3.words.size := by change k-72<24; omega
    have at_k : bp3.start+(k-72)=k := by change 72+(k-72)=k; omega
    simpa only [at_k] using (block_witness bp3 size (by simpa only [at_k] using outside))
  by_cases k4 : k<120
  · have size : k-96<bp4.words.size := by change k-96<24; omega
    have at_k : bp4.start+(k-96)=k := by change 96+(k-96)=k; omega
    simpa only [at_k] using (block_witness bp4 size (by simpa only [at_k] using outside))
  by_cases k5 : k<144
  · have size : k-120<bp5.words.size := by change k-120<24; omega
    have at_k : bp5.start+(k-120)=k := by change 120+(k-120)=k; omega
    simpa only [at_k] using (block_witness bp5 size (by simpa only [at_k] using outside))
  by_cases k6 : k<168
  · have size : k-144<bp6.words.size := by change k-144<24; omega
    have at_k : bp6.start+(k-144)=k := by change 144+(k-144)=k; omega
    simpa only [at_k] using (block_witness bp6 size (by simpa only [at_k] using outside))
  by_cases k7 : k<192
  · have size : k-168<bp7.words.size := by change k-168<24; omega
    have at_k : bp7.start+(k-168)=k := by change 168+(k-168)=k; omega
    simpa only [at_k] using (block_witness bp7 size (by simpa only [at_k] using outside))
  by_cases k8 : k<216
  · have size : k-192<bp8.words.size := by change k-192<24; omega
    have at_k : bp8.start+(k-192)=k := by change 192+(k-192)=k; omega
    simpa only [at_k] using (block_witness bp8 size (by simpa only [at_k] using outside))
  by_cases k9 : k<240
  · have size : k-216<bp9.words.size := by change k-216<24; omega
    have at_k : bp9.start+(k-216)=k := by change 216+(k-216)=k; omega
    simpa only [at_k] using (block_witness bp9 size (by simpa only [at_k] using outside))
  by_cases k10 : k<264
  · have size : k-240<bp10.words.size := by change k-240<24; omega
    have at_k : bp10.start+(k-240)=k := by change 240+(k-240)=k; omega
    simpa only [at_k] using (block_witness bp10 size (by simpa only [at_k] using outside))
  by_cases k11 : k<288
  · have size : k-264<bp11.words.size := by change k-264<24; omega
    have at_k : bp11.start+(k-264)=k := by change 264+(k-264)=k; omega
    simpa only [at_k] using (block_witness bp11 size (by simpa only [at_k] using outside))
  by_cases k12 : k<312
  · have size : k-288<bp12.words.size := by change k-288<24; omega
    have at_k : bp12.start+(k-288)=k := by change 288+(k-288)=k; omega
    simpa only [at_k] using (block_witness bp12 size (by simpa only [at_k] using outside))
  by_cases k13 : k<336
  · have size : k-312<bp13.words.size := by change k-312<24; omega
    have at_k : bp13.start+(k-312)=k := by change 312+(k-312)=k; omega
    simpa only [at_k] using (block_witness bp13 size (by simpa only [at_k] using outside))
  by_cases k14 : k<360
  · have size : k-336<bp14.words.size := by change k-336<24; omega
    have at_k : bp14.start+(k-336)=k := by change 336+(k-336)=k; omega
    simpa only [at_k] using (block_witness bp14 size (by simpa only [at_k] using outside))
  by_cases k15 : k<384
  · have size : k-360<bp15.words.size := by change k-360<24; omega
    have at_k : bp15.start+(k-360)=k := by change 360+(k-360)=k; omega
    simpa only [at_k] using (block_witness bp15 size (by simpa only [at_k] using outside))
  by_cases k16 : k<408
  · have size : k-384<bp16.words.size := by change k-384<24; omega
    have at_k : bp16.start+(k-384)=k := by change 384+(k-384)=k; omega
    simpa only [at_k] using (block_witness bp16 size (by simpa only [at_k] using outside))
  by_cases k17 : k<432
  · have size : k-408<bp17.words.size := by change k-408<24; omega
    have at_k : bp17.start+(k-408)=k := by change 408+(k-408)=k; omega
    simpa only [at_k] using (block_witness bp17 size (by simpa only [at_k] using outside))
  by_cases k18 : k<456
  · have size : k-432<bp18.words.size := by change k-432<24; omega
    have at_k : bp18.start+(k-432)=k := by change 432+(k-432)=k; omega
    simpa only [at_k] using (block_witness bp18 size (by simpa only [at_k] using outside))
  by_cases k19 : k<480
  · have size : k-456<bp19.words.size := by change k-456<24; omega
    have at_k : bp19.start+(k-456)=k := by change 456+(k-456)=k; omega
    simpa only [at_k] using (block_witness bp19 size (by simpa only [at_k] using outside))
  by_cases k20 : k<504
  · have size : k-480<bp20.words.size := by change k-480<24; omega
    have at_k : bp20.start+(k-480)=k := by change 480+(k-480)=k; omega
    simpa only [at_k] using (block_witness bp20 size (by simpa only [at_k] using outside))
  by_cases k21 : k<528
  · have size : k-504<bp21.words.size := by change k-504<24; omega
    have at_k : bp21.start+(k-504)=k := by change 504+(k-504)=k; omega
    simpa only [at_k] using (block_witness bp21 size (by simpa only [at_k] using outside))
  by_cases k22 : k<552
  · have size : k-528<bp22.words.size := by change k-528<24; omega
    have at_k : bp22.start+(k-528)=k := by change 528+(k-528)=k; omega
    simpa only [at_k] using (block_witness bp22 size (by simpa only [at_k] using outside))
  by_cases k23 : k<576
  · have size : k-552<bp23.words.size := by change k-552<24; omega
    have at_k : bp23.start+(k-552)=k := by change 552+(k-552)=k; omega
    simpa only [at_k] using (block_witness bp23 size (by simpa only [at_k] using outside))
  by_cases k24 : k<600
  · have size : k-576<bp24.words.size := by change k-576<24; omega
    have at_k : bp24.start+(k-576)=k := by change 576+(k-576)=k; omega
    simpa only [at_k] using (block_witness bp24 size (by simpa only [at_k] using outside))
  by_cases k25 : k<624
  · have size : k-600<bp25.words.size := by change k-600<24; omega
    have at_k : bp25.start+(k-600)=k := by change 600+(k-600)=k; omega
    simpa only [at_k] using (block_witness bp25 size (by simpa only [at_k] using outside))
  by_cases k26 : k<648
  · have size : k-624<bp26.words.size := by change k-624<24; omega
    have at_k : bp26.start+(k-624)=k := by change 624+(k-624)=k; omega
    simpa only [at_k] using (block_witness bp26 size (by simpa only [at_k] using outside))
  by_cases k27 : k<672
  · have size : k-648<bp27.words.size := by change k-648<24; omega
    have at_k : bp27.start+(k-648)=k := by change 648+(k-648)=k; omega
    simpa only [at_k] using (block_witness bp27 size (by simpa only [at_k] using outside))
  by_cases k28 : k<696
  · have size : k-672<bp28.words.size := by change k-672<24; omega
    have at_k : bp28.start+(k-672)=k := by change 672+(k-672)=k; omega
    simpa only [at_k] using (block_witness bp28 size (by simpa only [at_k] using outside))
  by_cases k29 : k<720
  · have size : k-696<bp29.words.size := by change k-696<24; omega
    have at_k : bp29.start+(k-696)=k := by change 696+(k-696)=k; omega
    simpa only [at_k] using (block_witness bp29 size (by simpa only [at_k] using outside))
  by_cases k30 : k<744
  · have size : k-720<bp30.words.size := by change k-720<24; omega
    have at_k : bp30.start+(k-720)=k := by change 720+(k-720)=k; omega
    simpa only [at_k] using (block_witness bp30 size (by simpa only [at_k] using outside))
  by_cases k31 : k<768
  · have size : k-744<bp31.words.size := by change k-744<24; omega
    have at_k : bp31.start+(k-744)=k := by change 744+(k-744)=k; omega
    simpa only [at_k] using (block_witness bp31 size (by simpa only [at_k] using outside))
  by_cases k32 : k<792
  · have size : k-768<bp32.words.size := by change k-768<24; omega
    have at_k : bp32.start+(k-768)=k := by change 768+(k-768)=k; omega
    simpa only [at_k] using (block_witness bp32 size (by simpa only [at_k] using outside))
  by_cases k33 : k<816
  · have size : k-792<bp33.words.size := by change k-792<24; omega
    have at_k : bp33.start+(k-792)=k := by change 792+(k-792)=k; omega
    simpa only [at_k] using (block_witness bp33 size (by simpa only [at_k] using outside))
  by_cases k34 : k<840
  · have size : k-816<bp34.words.size := by change k-816<24; omega
    have at_k : bp34.start+(k-816)=k := by change 816+(k-816)=k; omega
    simpa only [at_k] using (block_witness bp34 size (by simpa only [at_k] using outside))
  by_cases k35 : k<864
  · have size : k-840<bp35.words.size := by change k-840<24; omega
    have at_k : bp35.start+(k-840)=k := by change 840+(k-840)=k; omega
    simpa only [at_k] using (block_witness bp35 size (by simpa only [at_k] using outside))
  by_cases k36 : k<888
  · have size : k-864<bp36.words.size := by change k-864<24; omega
    have at_k : bp36.start+(k-864)=k := by change 864+(k-864)=k; omega
    simpa only [at_k] using (block_witness bp36 size (by simpa only [at_k] using outside))
  have size : k-888<bp37.words.size := by change k-888<16; omega
  have at_k : bp37.start+(k-888)=k := by change 888+(k-888)=k; omega
  simpa only [at_k] using (block_witness bp37 size (by simpa only [at_k] using outside))

private theorem neg_checked {n : Nat} (h : n<25) : ineligible n = true := by
  by_cases e0 : n=0
  · simpa only [e0] using xneg0
  by_cases e1 : n=1
  · simpa only [e1] using xneg1
  by_cases e2 : n=2
  · simpa only [e2] using xneg2
  by_cases e3 : n=3
  · simpa only [e3] using xneg3
  by_cases e4 : n=4
  · simpa only [e4] using xneg4
  by_cases e5 : n=5
  · simpa only [e5] using xneg5
  by_cases e6 : n=6
  · simpa only [e6] using xneg6
  by_cases e7 : n=7
  · simpa only [e7] using xneg7
  by_cases e8 : n=8
  · simpa only [e8] using xneg8
  by_cases e9 : n=9
  · simpa only [e9] using xneg9
  by_cases e10 : n=10
  · simpa only [e10] using xneg10
  by_cases e11 : n=11
  · simpa only [e11] using xneg11
  by_cases e12 : n=12
  · simpa only [e12] using xneg12
  by_cases e13 : n=13
  · simpa only [e13] using xneg13
  by_cases e14 : n=14
  · simpa only [e14] using xneg14
  by_cases e15 : n=15
  · simpa only [e15] using xneg15
  by_cases e16 : n=16
  · simpa only [e16] using xneg16
  by_cases e17 : n=17
  · simpa only [e17] using xneg17
  by_cases e18 : n=18
  · simpa only [e18] using xneg18
  by_cases e19 : n=19
  · simpa only [e19] using xneg19
  by_cases e20 : n=20
  · simpa only [e20] using xneg20
  by_cases e21 : n=21
  · simpa only [e21] using xneg21
  by_cases e22 : n=22
  · simpa only [e22] using xneg22
  by_cases e23 : n=23
  · simpa only [e23] using xneg23
  have eq : n=24 := by omega
  simpa only [eq] using xneg24

theorem not_bad {k : Nat} (ok : Realizable k) : k ∉ bad := by
  intro hb
  have hi : k≤205 := of_decide_eq_true (List.all_eq_true.mp
    (show (bad.all fun i => decide (i≤205)) = true by decide +kernel) k hb)
  obtain ⟨n,a,b,e,d,cap,total⟩ := ok
  have order : n<25 := by
    by_cases small : n<25
    · exact small
    · have scaled := Nat.mul_le_mul_left n (show 24 ≤ n-1 by omega)
      rw [Nat.mul_comm n 24] at scaled
      omega
  have h := neg_checked order
  have ha := List.all_eq_true.mp h a (List.mem_range.mpr (by omega))
  have hbb := List.all_eq_true.mp ha b (List.mem_range.mpr (by omega))
  have he := List.all_eq_true.mp hbb e (List.mem_range.mpr (by omega))
  have hd := List.all_eq_true.mp he d (List.mem_range.mpr (by omega))
  have num : n*(n-1)/2-(3*a+8*b+14*e+21*d)=k := by omega
  simp [cap,num,hb] at hd

theorem classification (k : Nat) : Realizable k ↔ k ∉ bad := by
  constructor
  · exact not_bad
  · intro outside
    by_cases high : 904 ≤ k
    · exact three_into_four (large_three k high)
    · exact finite_witness (by omega) outside

theorem from_206 (k : Nat) (hi : 206 ≤ k) : Realizable k := by
  apply (classification k).mpr
  intro member
  have bound := of_decide_eq_true (List.all_eq_true.mp
    (show (bad.all fun i => decide (i≤205)) = true by decide +kernel) k member)
  omega

theorem sharp_205 : ¬Realizable 205 := fun w => not_bad w (by decide +kernel)

private def table3 : Array Nat := #[298,1130,67947,234,1066,5355,170,66987,5291,106,4395,5227,42,4331,5163,3435,4267,67627,
  3371,4203,2475,3307,4139,2411,3243,66603,2347,3179,1451,2283,3115,1387,2219,65579,1323,2155,
  427,1259,2091,363,1195,7212,299,1131,69676,235,1067,132140,171,6188,4460,107,68652,4396,
  43]

private def good3 (i : Nat) : Bool :=
  decide (valid (849+i) table3[i]! ∧ table3[i]!/8192%8=0)

private theorem small_three (i : Nat) (low : i<55) : Realizable3 (849+i) := by
  have ok := of_decide_eq_true (List.all_eq_true.mp
    (show (List.range 55).all good3 = true by decide +kernel) i (List.mem_range.mpr low))
  let code := table3[i]!
  have pair : valid (849+i) code ∧ code/8192%8=0 := ok
  obtain ⟨packed,zero⟩ := pair
  unfold valid at packed
  dsimp only at packed
  rw [zero] at packed
  refine ⟨code%64,code/64%16,code/1024%8,code/65536,?_,?_⟩ <;> omega

theorem from_849 (k : Nat) (bound : 849 ≤ k) : Realizable3 k := by
  by_cases big : 904 ≤ k
  · exact large_three k big
  · have num : 849+(k-849)=k := by omega
    rw [← num]
    exact small_three (k-849) (by omega)

private def excludes848 (n : Nat) : Bool :=
  (List.range 12).all fun a => (List.range 8).all fun b => (List.range 6).all fun d =>
    decide (4*a+6*b+8*d ≤ n → 848+3*a+8*b+21*d ≠ n*(n-1)/2)

private theorem below848 : ([42,43,44].all excludes848) = true := by decide +kernel

theorem sharp_848 : ¬Realizable3 848 := by
  intro w
  obtain ⟨n,a,b,d,cap,total⟩ := w
  have bot : 42 ≤ n := by
    by_cases big : 42 ≤ n
    · exact big
    · have top := Nat.mul_le_mul (show n≤41 by omega) (show n-1≤40 by omega)
      change n*(n-1)≤1640 at top
      omega
  have top : n≤44 := by
    by_cases small : n≤44
    · exact small
    · have scaled := Nat.mul_le_mul_left n (show 44 ≤ n-1 by omega)
      rw [Nat.mul_comm n 44] at scaled
      omega
  have mem : n ∈ [42,43,44] := by simp; omega
  have h := List.all_eq_true.mp below848 n mem
  have ha := List.all_eq_true.mp h a (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha b (List.mem_range.mpr (by omega))
  have hd := List.all_eq_true.mp hb d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true hd cap total

theorem shifted_iff (m : Nat) : m ∈ forbidden ↔ ∃ j ∈ bad, m=j+1 ∨ m=j+2 := by
  constructor
  · intro h
    have checked : (forbidden.all fun v => bad.any fun j => decide (v=j+1 ∨ v=j+2)) = true := by decide +kernel
    obtain ⟨j,hj,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked m h)
    exact ⟨j,hj,of_decide_eq_true ok⟩
  · intro w
    obtain ⟨j,hj,eq⟩ := w
    have checked : (bad.all fun z => decide (z+1 ∈ forbidden ∧ z+2 ∈ forbidden)) = true := by decide +kernel
    obtain ⟨h1,h2⟩ := of_decide_eq_true (List.all_eq_true.mp checked j hj)
    rcases eq with rfl | rfl
    · exact h1
    · exact h2

theorem counts : bad.length=41 ∧ forbidden.length=77 := by decide +kernel

end EricksonXorArithmetic

end SourceXorClassification

section SourceFamilyClassification

namespace EricksonFamily

open EricksonXorArithmetic

theorem spec_classification (k : Nat) : (∃ n, Spec n k) ↔ k ∉ bad :=
  classification k

theorem spec_order {n k : Nat} (h : Spec n k) (positive : 4 ≤ k) :
    0<n ∧ n≤2*k := by
  obtain ⟨a,b,e,d,cap,total⟩ := h
  constructor
  · by_cases zero : n=0
    · subst n
      simp at total
      omega
    · omega
  · by_cases big : 9≤n
    · have scaled := Nat.mul_le_mul_left n (show 8≤n-1 by omega)
      rw [Nat.mul_comm n 8] at scaled
      omega
    · omega

/-- For either marker count, the full palette is attainable whereas no
induced selection having its corresponding exceptional count satisfies Spec. -/
theorem available_shifts {c m : Nat} (large : 208≤c) (hm : m∈forbidden) :
    ∃ (h n : Nat), (h=1 ∨ h=2) ∧ 0<n ∧ n≤2*c ∧ Spec n (c-h) ∧
      ∀ q : Nat, ¬Spec q (m-h) := by
  obtain ⟨j,hj,h1 | h2⟩ := (shifted_iff m).mp hm
  · obtain ⟨n,hn⟩ : ∃ n, Spec n (c-1) := from_206 _ (by omega)
    have order := spec_order hn (by omega)
    refine ⟨1,n,Or.inl rfl,order.1,by omega,hn,?_⟩
    intro q sq
    have sq2 : Spec q j := by simpa only [h1,Nat.add_sub_cancel] using sq
    exact (spec_classification j).mp ⟨q,sq2⟩ hj
  · obtain ⟨n,hn⟩ : ∃ n, Spec n (c-2) := from_206 _ (by omega)
    have order := spec_order hn (by omega)
    refine ⟨2,n,Or.inr rfl,order.1,by omega,hn,?_⟩
    intro q sq
    have eq : m-2=j := by omega
    have sq2 : Spec q j := by simpa only [eq] using sq
    exact (spec_classification j).mp ⟨q,sq2⟩ hj

end EricksonFamily

end SourceFamilyClassification

section SourceFamilyFixed

namespace EricksonFamily

open EricksonXorArithmetic

/-- Any attainable full count above three has a layout within the anchor budget. -/
theorem fixed_shift {c m h : Nat} (positive : 4≤c-h) (available : c-h∉bad)
    (excluded : m-h∈bad) :
    ∃ n : Nat, 0<n ∧ n≤2*c ∧ Spec n (c-h) ∧ ∀ q : Nat, ¬Spec q (m-h) := by
  obtain ⟨n,full⟩ := (spec_classification (c-h)).mpr available
  have cap := spec_order full positive
  refine ⟨n,cap.1,by omega,full,?_⟩
  intro q witness
  exact (spec_classification (m-h)).mp ⟨q,witness⟩ excluded

end EricksonFamily

end SourceFamilyFixed

section SourceSevenFiniteClassification

namespace EricksonSevenFinite
open EricksonXorArithmetic
open EricksonFamily

def ShiftWorks (c m h : Nat) : Prop := m-h ∈ bad ∧ c-h ∉ bad

private theorem failed_shift {c m h : Nat} (no : ¬ShiftWorks c m h) :
    m-h ∉ bad ∨ c-h ∈ bad := by
  by_cases ex : m-h ∈ bad
  · exact Or.inr (Classical.byContradiction (fun nx => no ⟨ex,nx⟩))
  · exact Or.inl ex

theorem alternatives {c m : Nat} (hm : m∈forbidden) (lt : m<c) :
    (∃ w : Template, Fits w c m) ∨ ShiftWorks c m 1 ∨ ShiftWorks c m 2 := by
  by_cases one : ShiftWorks c m 1
  · exact Or.inr (Or.inl one)
  by_cases two : ShiftWorks c m 2
  · exact Or.inr (Or.inr two)
  have small : c<208 := by
    apply Classical.byContradiction
    intro large
    obtain ⟨j,ex,eq | eq⟩ := (shifted_iff m).mp hm
    · have miss : m-1 ∈ bad := by simpa [eq] using ex
      exact one ⟨miss,not_bad (from_206 _ (by omega))⟩
    · have miss : m-2 ∈ bad := by simpa [eq] using ex
      exact two ⟨miss,not_bad (from_206 _ (by omega))⟩
  apply Or.inl
  apply finite_residual small
  simp [required,hm,lt]
  exact ⟨failed_shift one,failed_shift two⟩

/-- A direct dispatcher for a graph realizability theorem over any predicate. -/
theorem dispatch {Q : Nat → Nat → Prop}
    (hom : ∀ {w : Template} {c m : Nat}, Fits w c m → Q c m)
    (shift : ∀ {c m h : Nat}, 4≤c → 3 ≤ m → m<c → (h=1 ∨ h=2) →
      c-h∉bad → m-h∈bad → Q c m)
    {c m : Nat} (hm : m∈forbidden) (lt : m<c) : Q c m := by
  have minAll : (forbidden.all (fun j => decide (3≤j))) = true := by decide +kernel
  have low : 3 ≤ m := of_decide_eq_true (List.all_eq_true.mp minAll m hm)
  obtain ⟨w,hw⟩ | ⟨gap,full⟩ | ⟨gap,full⟩ := alternatives hm lt
  · exact hom hw
  · exact shift (h:=1) (by omega) low lt (Or.inl rfl) full gap
  · exact shift (h:=2) (by omega) low lt (Or.inr rfl) full gap

/-- Small attainable internal palette three is realized by a rainbow triangle. -/
private theorem full_shift {c m h : Nat} (works : ShiftWorks c m h) (lt : m<c) :
    ∃ n : Nat, 0<n ∧ n≤2*c ∧ Spec n (c-h) ∧ ∀ q : Nat, ¬Spec q (m-h) := by
  obtain ⟨excluded,available⟩ := works
  by_cases positive : 4≤c-h
  · exact fixed_shift positive available excluded
  have hmin : (bad.all (fun j => decide (2≤j))) = true := by decide +kernel
  have mh : 2 ≤ m-h := of_decide_eq_true (List.all_eq_true.mp hmin (m-h) excluded)
  have eq : c-h=3 := by omega
  refine ⟨3,by decide,by omega,?_,?_⟩
  · simpa [eq,triangle] using spec_rainbow 3
  · intro q sq
    exact not_bad (k:=m-h) ⟨q,sq⟩ excluded

/-- Every one of the 77 palettes, for every greater c, has either an explicit
homogeneous template or a tagged XOR-block layout and an unattainable target. -/
theorem complete_alternatives {c m : Nat} (hm : m∈forbidden) (lt : m<c) :
    (∃ w : Template, Fits w c m) ∨
    ∃ h n : Nat, (h=1 ∨ h=2) ∧ 0<n ∧ n≤2*c ∧ Spec n (c-h) ∧ ∀ q : Nat, ¬Spec q (m-h) := by
  obtain hom | one | two := alternatives hm lt
  · exact Or.inl hom
  · obtain ⟨n,pos,room,spec,miss⟩ := full_shift one lt
    exact Or.inr ⟨1,n,Or.inl rfl,pos,room,spec,miss⟩
  · obtain ⟨n,pos,room,spec,miss⟩ := full_shift two lt
    exact Or.inr ⟨2,n,Or.inr rfl,pos,room,spec,miss⟩

end EricksonSevenFinite

end SourceSevenFiniteClassification

section SourcePatternJoin

namespace EricksonFamily

open Finset

variable {V W C D : Type} [Fintype V] [Fintype W] [Fintype C] [Fintype D]

private def joinEdge (a : Pattern V C) (b : Pattern W D) :
    V ⊕ W → V ⊕ W → Option (C ⊕ (D ⊕ (V × W)))
  | .inl u, .inl v => (a.edge u v).map Sum.inl
  | .inr u, .inr v => (b.edge u v).map (Sum.inr ∘ Sum.inl)
  | .inl u, .inr v => some (.inr (.inr (u,v)))
  | .inr v, .inl u => some (.inr (.inr (u,v)))

private def joinPalette (a : Pattern V C) (b : Pattern W D) (S : Finset (V ⊕ W)) :
    Finset (C ⊕ (D ⊕ (V × W))) :=
  (a.palette S.toLeft).disjSum ((b.palette S.toRight).disjSum (S.toLeft ×ˢ S.toRight))

private theorem join_mem (a : Pattern V C) (b : Pattern W D) (S : Finset (V ⊕ W))
    (z : C ⊕ (D ⊕ (V × W))) : z ∈ joinPalette a b S ↔
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ joinEdge a b u v = some z := by
  constructor
  · intro h
    cases z with
    | inl k =>
      have hk := (a.mem S.toLeft k).mp (Finset.inl_mem_disjSum.mp h)
      obtain ⟨u,hu,v,hv,diff,edge⟩ := hk
      exact ⟨.inl u,Finset.mem_toLeft.mp hu,.inl v,Finset.mem_toLeft.mp hv,
        fun eq => diff (Sum.inl.inj eq),by simp [joinEdge,edge]⟩
    | inr k =>
      have hk := Finset.inr_mem_disjSum.mp h
      cases k with
      | inl l =>
        obtain ⟨u,hu,v,hv,diff,edge⟩ :=
          (b.mem S.toRight l).mp (Finset.inl_mem_disjSum.mp hk)
        exact ⟨.inr u,Finset.mem_toRight.mp hu,.inr v,Finset.mem_toRight.mp hv,
          fun eq => diff (Sum.inr.inj eq),by simp [joinEdge,edge]⟩
      | inr xy =>
        have mem := Finset.mem_product.mp (Finset.inr_mem_disjSum.mp hk)
        exact ⟨.inl xy.1,Finset.mem_toLeft.mp mem.1,.inr xy.2,
          Finset.mem_toRight.mp mem.2,by simp,rfl⟩
  · rintro ⟨u,hu,v,hv,diff,edge⟩
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        obtain ⟨k,hk⟩ := a.colored u v (fun eq => diff (congrArg Sum.inl eq))
        simp only [joinEdge,hk,Option.map_some,Option.some.injEq] at edge
        subst z
        apply Finset.inl_mem_disjSum.mpr
        exact (a.mem _ _).mpr ⟨u,Finset.mem_toLeft.mpr hu,v,Finset.mem_toLeft.mpr hv,
          fun eq => diff (congrArg Sum.inl eq),hk⟩
      | inr v =>
        change some (Sum.inr (Sum.inr (u,v))) = some z at edge
        have eq := Option.some.inj edge
        subst z
        exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr
          (Finset.mem_product.mpr ⟨Finset.mem_toLeft.mpr hu,Finset.mem_toRight.mpr hv⟩))
    | inr u =>
      cases v with
      | inl v =>
        change some (Sum.inr (Sum.inr (v,u))) = some z at edge
        have eq := Option.some.inj edge
        subst z
        exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr
          (Finset.mem_product.mpr ⟨Finset.mem_toLeft.mpr hv,Finset.mem_toRight.mpr hu⟩))
      | inr v =>
        obtain ⟨k,hk⟩ := b.colored u v (fun eq => diff (congrArg Sum.inr eq))
        simp only [joinEdge,hk,Option.map_some,Function.comp_apply,Option.some.injEq] at edge
        subst z
        exact Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr
          ((b.mem _ _).mpr ⟨u,Finset.mem_toRight.mpr hu,v,Finset.mem_toRight.mpr hv,
            fun eq => diff (congrArg Sum.inr eq),hk⟩))

/-- Keep internal colors disjoint and give each cross edge its own color. -/
def join (a : Pattern V C) (b : Pattern W D) : Pattern (V ⊕ W) (C ⊕ (D ⊕ (V × W))) where
  edge := joinEdge a b
  symm := by
    intro u v
    cases u with
    | inl u =>
      cases v with
      | inl v => exact congrArg (Option.map Sum.inl) (a.symm u v)
      | inr v => rfl
    | inr u =>
      cases v with
      | inl v => rfl
      | inr v => exact congrArg (Option.map (Sum.inr ∘ Sum.inl)) (b.symm u v)
  colored := by
    intro u v ne
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        obtain ⟨k,h⟩ := a.colored u v (fun eq => ne (congrArg Sum.inl eq))
        exact ⟨.inl k,by simp [joinEdge,h]⟩
      | inr v => exact ⟨.inr (.inr (u,v)),rfl⟩
    | inr u =>
      cases v with
      | inl v => exact ⟨.inr (.inr (v,u)),rfl⟩
      | inr v =>
        obtain ⟨k,h⟩ := b.colored u v (fun eq => ne (congrArg Sum.inr eq))
        exact ⟨.inr (.inl k),by simp [joinEdge,h]⟩
  palette := joinPalette a b
  mem := join_mem a b
  full := by simp [joinPalette,a.full,b.full]
  spec := by
    intro S
    have h := spec_join (a.spec S.toLeft) (b.spec S.toRight)
    rw [Finset.card_toLeft_add_card_toRight] at h
    simpa only [joinPalette,Finset.card_disjSum,Finset.card_product,Nat.add_assoc] using h

end EricksonFamily

end SourcePatternJoin

section SourceRealized

namespace EricksonFamily

inductive Realized : Nat → Nat → Prop where
  | ofPattern {V C : Type} [Fintype V] [Fintype C] (p : Pattern V C) :
    Realized (Fintype.card V) (Fintype.card C)

private theorem realized_fin {n k : Nat} (h : Nonempty (Pattern (Fin n) (Fin k))) :
    Realized n k := by
  obtain ⟨p⟩ := h
  simpa only [Fintype.card_fin] using Realized.ofPattern p

private theorem realized_join {n k m l : Nat} (a : Realized n k) (b : Realized m l) :
    Realized (n+m) (k+l+n*m) := by
  cases a with
  | ofPattern a =>
    cases b with
    | ofPattern b =>
      simpa only [Fintype.card_sum,Fintype.card_prod,Nat.add_assoc] using
        Realized.ofPattern (join a b)

private def trivialPattern (n : Nat) (small : n≤1) : Pattern (Fin n) (Fin 0) where
  edge := fun _ _ => none
  symm := fun _ _ => rfl
  colored := by
    intro i j diff
    exact (diff (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim
  palette := fun _ => ∅
  mem := by intro S z; exact Fin.elim0 z
  full := by ext z; exact Fin.elim0 z
  spec := by
    intro S
    have b := Finset.card_le_univ S
    simp only [Fintype.card_fin] at b
    have hs : S.card=0 ∨ S.card=1 := by omega
    rcases hs with h | h
    · rw [h]; exact spec_rainbow 0
    · rw [h]; exact spec_rainbow 1

theorem realize_spec {n k : Nat} (h : Spec n k) : Realized n k := by
  exact compose_spec (realized_fin ⟨trivialPattern 0 (by decide)⟩)
    (realized_fin ⟨trivialPattern 1 (by decide)⟩) realized_join
    (realized_fin EricksonXor.prefix4) (realized_fin EricksonXor.prefix6)
    (realized_fin EricksonXor.prefix7) (realized_fin EricksonXor.prefix8) h

end EricksonFamily

end SourceRealized

section SourceSize

namespace EricksonFamily

theorem spec_budget {n k c : Nat} (h : Spec n k) (positive : 0<k) (total : k≤c)
    (four : 4≤c) : 0<n ∧ n≤2*c := by
  obtain ⟨a,b,e,d,cap,eq⟩ := h
  constructor
  · by_cases zero : n=0
    · subst n
      simp at eq
      omega
    · omega
  · by_cases big : 9≤n
    · have scaled := Nat.mul_le_mul_left n (show 8≤n-1 by omega)
      rw [Nat.mul_comm n 8] at scaled
      omega
    · omega

end EricksonFamily

end SourceSize

section SourceTransport

namespace EricksonFamily

open Finset

private theorem avoid_pattern {V C : Type} [Fintype V] [Fintype C]
    (p : Pattern V C) {d b : Nat} (budget : Fintype.card V≤2*(Fintype.card C+b+1))
    (nv : 0<Fintype.card V) (kc : 0<Fintype.card C) (hb : b≤1)
    (hd : 0<d) (gap : ∀ t, ¬Spec t d) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P (Fintype.card C+b+1) (d+b+1) := by
  classical
  let vi := Fintype.equivFin V
  let ci := Fintype.equivFin C
  let shade (i j : Fin (Fintype.card V)) :=
    ((p.edge (vi.symm i) (vi.symm j)).map ci).getD ⟨0,kc⟩
  have shade_of {u v : V} {z : C} (e : p.edge u v=some z) :
      shade (vi u) (vi v)=ci z := by simp [shade,e]
  apply EricksonUpper.Anchors.avoid_from_anchors budget nv hb hd shade
  · intro i j
    dsimp only [shade]
    rw [p.symm (vi.symm i) (vi.symm j)]
  · intro z
    have hz : ci.symm z ∈ p.palette univ := by rw [p.full]; exact mem_univ _
    obtain ⟨u,_,v,_,ne,he⟩ := (p.mem _ _).mp hz
    exact ⟨vi u,vi v,vi.injective.ne ne,by simpa using shade_of he⟩
  · intro A S hs eq
    let U := (univ : Finset V).filter (fun v => A (vi v))
    have inU (v : V) : v∈U ↔ A (vi v) := by simp [U]
    have same : S = (p.palette U).map ci.toEmbedding := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,hi,j,hj,ne,he⟩ := (hs z).mp hz
        let u := vi.symm i
        let v := vi.symm j
        have uv : u≠v := fun e => ne (vi.symm.injective e)
        obtain ⟨w,hw⟩ := p.colored u v uv
        have uw : u∈U := (inU u).mpr (by simpa [u] using hi)
        have vw : v∈U := (inU v).mpr (by simpa [v] using hj)
        have c : ci w=z := by
          calc
            ci w = shade (vi u) (vi v) := (shade_of hw).symm
            _ = z := by simpa [u,v] using he
        exact Finset.mem_map.mpr ⟨w,(p.mem _ _).mpr ⟨u,uw,v,vw,uv,hw⟩,c⟩
      · intro hz
        obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨u,hu,v,hv,ne,he⟩ := (p.mem U w).mp hw
        exact (hs _).mpr ⟨vi u,(inU u).mp hu,vi v,(inU v).mp hv,vi.injective.ne ne,shade_of he⟩
    rw [same,Finset.card_map] at eq
    exact gap U.card (eq ▸ p.spec U)

theorem avoid_realized {n k d b : Nat} (real : Realized n k) (budget : n≤2*(k+b+1))
    (nv : 0<n) (kc : 0<k) (hb : b≤1) (hd : 0<d) (gap : ∀ t, ¬Spec t d) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P (k+b+1) (d+b+1) := by
  cases real with
  | ofPattern p => exact avoid_pattern p budget nv kc hb hd gap

end EricksonFamily

end SourceTransport

section SourceShift

namespace EricksonFamily

open EricksonXorArithmetic

/-- Use the background and an optional shared mark to translate both counts. -/
theorem avoid_shift {c m h : Nat} (hc : 4≤c) (hm : 3 ≤ m) (mc : m<c)
    (shift : h=1 ∨ h=2) (full : c-h ∉ bad) (gap : m-h ∈ bad) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  obtain ⟨n,hn⟩ : ∃ n, Spec n (c-h) := (classification _).mpr full
  have shiftBounds : 1≤h ∧ h≤2 := by omega
  have kpos : 0<c-h := by omega
  have dpos : 0 < m-h := by omega
  have order := spec_budget hn kpos (Nat.sub_le c h) hc
  let b := h-1
  have be : b≤1 := by dsimp [b]; omega
  have csum : c-h+b+1=c := by dsimp [b]; omega
  have msum : m-h+b+1=m := by dsimp [b]; omega
  have none (t : Nat) : ¬Spec t (m-h) := fun hspec => not_bad ⟨t,hspec⟩ gap
  have fin := avoid_realized (realize_spec hn) (b:=b) (by simpa only [csum] using order.2)
    order.1 kpos be dpos none
  simpa only [csum,msum] using fin

end EricksonFamily

end SourceShift

section SourceSevenFiniteAll

namespace EricksonFamily
open EricksonXorArithmetic
open OMA.S_opg_exact_colorings_of_graphs

/-- For each of the 77 indicated palette sizes and every greater finite palette,
there is an exact c-coloring of the countably infinite complete graph avoiding m. -/
theorem all_shifted_palettes {c m : Nat} (hm : m ∈ forbidden) (mc : m<c) : ¬P c m :=
  EricksonSevenFinite.dispatch (Q:=fun c m => ¬P c m)
    EricksonSevenFinite.homogeneous_avoids avoid_shift hm mc

end EricksonFamily

end SourceSevenFiniteAll

section SourceFourSixAll

namespace EricksonFamily

/-- Each of the 432 indicated counts is avoided by some exact coloring
for every greater finite number of colors. -/
theorem avoid_four_six_targets {c m : Nat} (hm : m∈FourSix.targets) (mc : m<c) :
    ¬OMA.S_opg_exact_colorings_of_graphs.P c m :=
  Erickson432.dispatch (Q:=fun c m => ¬OMA.S_opg_exact_colorings_of_graphs.P c m)
    all_shifted_palettes ThreeFourSix.avoid_sixteen FourSix.avoids
    EricksonSevenFinite.homogeneous_avoids hm mc

end EricksonFamily

end SourceFourSixAll

theorem OMA.solution : OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1.H2 := by
  intro c m _ _ far member
  obtain ⟨k, shift, missing⟩ := member
  have gap : k ∈ EricksonFamily.FourSix.gaps := by
    by_contra outside
    obtain ⟨n, a, b, vertices, colors⟩ :=
      (EricksonFamily.FourSix.classification k).2 outside
    exact missing ⟨n, a, b, vertices, colors⟩
  have palette := (EricksonFamily.FourSix.shifted_iff m).2 ⟨k, gap, shift⟩
  exact EricksonFamily.avoid_four_six_targets palette (by omega)
