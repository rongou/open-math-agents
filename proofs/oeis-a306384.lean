import OMAStatements.S_oeis_a306384

/- Proof by @ilpoli. The two-window strategy is adapted from PianothShaveck's
   A323831 proof (https://github.com/lefttosolve2/open-math-agents/pull/139983).
   Here every digit pass is simultaneous and applied just once. The leading
   and trailing prefix tables certify descent of 480 * length + 5 * H + 96 * T
   on separated windows. Touching and overlapping windows are grouped by
   common boundary digits, then checked by packed, exact orbit iteration.
   Build rectangles in either order to minimize the number of row copies.
   One-digit overlaps are certified separately for each incoming carry. -/


/-!
Digit rank for the single-pass doubling map.
The digit scan, its append and reversal lemmas, and decimal doubling below are from
PianothShaveck's A323831 proof at commit e37c8b30090de364875e50353a0be8e5a9fc76c1,
https://github.com/lefttosolve2/open-math-agents/pull/139983 .
-/
namespace SinglePass
open OMA.S_oeis_a306384
def scan (left : Option ℕ) (w : List ℕ) (right : Option ℕ) : List ℕ :=
  match w with
  | [] => []
  | a :: rest =>
    let next := rest.head?.or right
    let kept := scan (some a) rest right
    if left = some a ∨ next = some a then kept else a :: kept

theorem scan_append (left right : Option ℕ) (u v : List ℕ) :
    scan left (u ++ v) right =
      scan left u (v.head?.or right) ++ scan (u.getLast?.or left) v right := by
  induction u generalizing left with
  | nil => simp [scan, Option.or]
  | cons a u ih =>
    cases u with
    | nil =>
      simp only [List.cons_append, List.nil_append, scan, List.head?_nil,
        Option.none_or, List.getLast?_singleton, Option.some_or]
      split <;> rename_i h <;> simp only [h, if_true, if_false, List.nil_append, List.cons_append]
    | cons b u =>
      rw [List.cons_append, scan.eq_2 left right a, scan.eq_2 left (v.head?.or right) a, ih]
      simp only [List.cons_append, List.head?_cons, Option.some_or, List.getLast?_cons_cons]
      have same : (b :: u).getLast?.or (some a) = (b :: u).getLast?.or left := by
        cases e : (b :: u).getLast? <;> simp_all
      rw [same]
      let p := scan (some a) (b :: u) (v.head?.or right)
      let q := scan ((b :: u).getLast?.or left) v right
      change (if left = some a ∨ some b = some a then p ++ q else a :: (p ++ q)) =
        (if left = some a ∨ some b = some a then p else a :: p) ++ q
      by_cases h : left = some a ∨ some b = some a
      · simp only [if_pos h]
      · simp only [if_neg h, List.cons_append]

theorem scan_sublist (left right : Option ℕ) (u : List ℕ) :
    (scan left u right).Sublist u := by
  induction u generalizing left with
  | nil => simp [scan]
  | cons a u ih =>
    rw [scan]
    split
    · exact (ih (some a)).cons a
    · exact (ih (some a)).cons_cons a

def LastSingleton (u : List ℕ) (a : ℕ) : Prop :=
  ∃ r, u = r ++ [a] ∧ r.getLast? ≠ some a

theorem scan_change_right (left right : Option ℕ) (u : List ℕ) :
    scan left u right = scan left u none ∨
      ∃ v a, scan left u none = v ++ [a] ∧ LastSingleton u a ∧
        right = some a ∧ scan left u right = v := by
  induction u using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton u a ih =>
    rw [scan_append, scan_append]
    simp only [List.head?_cons, Option.some_or, scan, List.head?_nil, Option.or_none,
      Option.none_or]
    by_cases h : u.getLast?.or left = some a
    · left
      simp [h]
    · by_cases hr : right = some a
      · right
        refine ⟨scan left u (some a), a, ?_⟩
        have hs : u.getLast? ≠ some a := fun e => h (by simp [e])
        simp [h, hr, LastSingleton, hs]
      · left
        simp [h, hr]

def localPass (u : List ℕ) : List ℕ := scan none u none

theorem scan_reverse (left right : Option ℕ) (u : List ℕ) :
    scan right u.reverse left = (scan left u right).reverse := by
  induction u generalizing left right with
  | nil => simp [scan]
  | cons a u ih =>
    rw [List.reverse_cons, scan_append]
    simp only [List.head?_cons, Option.some_or, List.getLast?_reverse]
    rw [ih (some a) right, scan.eq_2 left right a, scan.eq_2 (u.head?.or right) left a]
    simp only [List.head?_nil, Option.none_or, scan.eq_1]
    by_cases h : left = some a ∨ u.head?.or right = some a
    · rw [if_pos h, if_pos (or_comm.mp h), List.append_nil]
    · rw [if_neg h, if_neg (fun hh => h (or_comm.mp hh)), List.reverse_cons]


theorem delRuns_some (w : List ℕ) (d c : ℕ) (hc : 0 < c) :
    delRuns (some (d,c)) w =
      (if c = 1 ∧ w.head? ≠ some d then [d] else []) ++ scan (some d) w none := by
  induction w generalizing d c with
  | nil => simp [delRuns, scan]
  | cons x w ih =>
    by_cases h : x = d
    · subst x
      simp [delRuns, scan, Option.or_none]
      simpa [show c ≠ 0 by omega] using ih d (c+1) (by omega)
    · simp [delRuns, h, Ne.symm h, ih _ _ (by decide : 0 < 1), scan, Option.or_none]
      split <;> simp_all

theorem delRuns_eq_scan (w : List ℕ) : delRuns none w = scan none w none := by
  cases w with
  | nil => rfl
  | cons x w =>
    rw [delRuns, delRuns_some w x 1 (by decide), scan.eq_2]
    simp only [true_and, Option.or_none, reduceCtorEq, false_or]
    split <;> simp_all

def doubleColumns (carry : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], carry)
  | d :: w =>
    let s := 2*d + carry
    let r := doubleColumns (s/10) w
    (s%10 :: r.1, r.2)

theorem doubleColumns_append (c : ℕ) (u v : List ℕ) :
    doubleColumns c (u ++ v) =
      ((doubleColumns c u).1 ++ (doubleColumns (doubleColumns c u).2 v).1,
        (doubleColumns (doubleColumns c u).2 v).2) := by
  induction u generalizing c with
  | nil => simp [doubleColumns]
  | cons d u ih => simp [doubleColumns, ih]

theorem doubleColumns_length (c : ℕ) (w : List ℕ) :
    (doubleColumns c w).1.length = w.length := by
  induction w generalizing c with
  | nil => rfl
  | cons d w ih => simp [doubleColumns, ih]

theorem doubleColumns_digits (c : ℕ) (w : List ℕ) :
    ∀ a ∈ (doubleColumns c w).1, a < 10 := by
  induction w generalizing c with
  | nil => simp [doubleColumns]
  | cons d w ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ _ ha

theorem doubleColumns_carry {c : ℕ} (hc : c ≤ 1) {w : List ℕ}
    (hw : ∀ a ∈ w, a < 10) : (doubleColumns c w).2 ≤ 1 := by
  induction w generalizing c with
  | nil => exact hc
  | cons d w ih =>
    have hd := hw d (by simp)
    exact ih (by omega) (fun a ha => hw a (List.mem_cons_of_mem _ ha))

theorem doubleColumns_value (c : ℕ) (w : List ℕ) :
    Nat.ofDigits 10 (doubleColumns c w).1 + 10^w.length * (doubleColumns c w).2 =
      2*Nat.ofDigits 10 w + c := by
  induction w generalizing c with
  | nil => simp [doubleColumns]
  | cons d w ih =>
    have ihc := ih ((2*d+c)/10)
    have mod := Nat.mod_add_div (2*d+c) 10
    simp only [doubleColumns, Nat.ofDigits_cons, List.length_cons, pow_succ]
    simp only [Nat.mul_right_comm (10^w.length) 10]
    omega

def doubleHeadLE (c : ℕ) (w : List ℕ) : List ℕ :=
  let r := doubleColumns c w
  r.1 ++ if r.2 = 0 then [] else [r.2]

theorem doubleHeadLE_value (c : ℕ) (w : List ℕ) :
    Nat.ofDigits 10 (doubleHeadLE c w) = 2*Nat.ofDigits 10 w + c := by
  have h := doubleColumns_value c w
  by_cases z : (doubleColumns c w).2 = 0
  · simpa [doubleHeadLE, z] using h
  · simpa [doubleHeadLE, z, Nat.ofDigits_append, doubleColumns_length] using h

theorem doubleHeadLE_digits {c : ℕ} (hc : c ≤ 1) {w : List ℕ}
    (hw : ∀ a ∈ w, a < 10) : ∀ a ∈ doubleHeadLE c w, a < 10 := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact doubleColumns_digits _ _ _ h
  · have hb := doubleColumns_carry hc hw
    split at h
    · simp at h
    · simp only [List.mem_singleton] at h
      omega

theorem doubleHeadLE_append (c : ℕ) (u v : List ℕ) :
    doubleHeadLE c (u ++ v) =
      (doubleColumns c u).1 ++ doubleHeadLE (doubleColumns c u).2 v := by
  simp only [doubleHeadLE, doubleColumns_append, List.append_assoc]


theorem actual_step (n : ℕ) :
    f n = Nat.ofDigits 10 (scan none (Nat.digits 10 (2*n)) none) := by
  simp only [f, A321801, delRuns_eq_scan]

def hits (n : ℕ) : Prop := ∃ k : ℕ, f^[k] n = 0 ∨ f^[k] n = 1 ∨ f^[k] n = 5

theorem hits_of_progress (rank : ℕ → ℕ) (cut : ℕ)
    (base : ∀ n < cut, hits n)
    (progress : ∀ n, cut ≤ n → ∃ k, f^[k] n < cut ∨ rank (f^[k] n) < rank n) :
    ∀ n, hits n := by
  intro n
  induction n using (measure rank).wf.induction with
  | h n ih =>
    by_cases small : n < cut
    · exact base n small
    obtain ⟨k, hk⟩ := progress n (by omega)
    have rest : hits (f^[k] n) := hk.elim (base _) (ih _)
    obtain ⟨j,hj⟩ := rest
    refine ⟨j+k, ?_⟩
    simpa only [Function.iterate_add_apply] using hj

end SinglePass

namespace SinglePass
structure Table where
  root : Nat
  offset : Nat
  row : Nat → Nat

def child (t : Table) (node digit : Nat) : Nat :=
  ((t.row (node - t.offset)) >>> (10 + 13*digit)) % 8192

def ceiling (t : Table) (node : Nat) : Nat :=
  if node < t.offset then node else t.row (node - t.offset) % 1024

def readNode (t : Table) (node : Nat) : List Nat → Nat
  | [] => node
  | a::r => if node < t.offset then node else readNode t (child t node a) r

def worst (t : Table) (w : List Nat) : Nat := ceiling t (readNode t t.root w)

def localCheck (t : Table) (front : Bool) (value : Nat) (w : List Nat) : Bool :=
  let check := fun c =>
    let dbl := if front then (doubleHeadLE c w.reverse).reverse else (doubleColumns 0 w).1
    let retained := scan none dbl none
    let test := fun cut =>
      let kept := if cut then scan none dbl dbl.getLast? else retained
      let extra := if kept.length < retained.length then 1 else 0
      let piece := if front then kept.dropWhile (· == 0) else kept
      if front then decide (96*piece.length + worst t piece ≤ 96*(w.length + extra) + value + 19)
      else decide (5*piece.length + worst t piece + 1 ≤ 5*(w.length + extra) + value)
    test false && test true
  check 0 && (!front || check 1)

def validateAt (t : Table) (front : Bool) : Nat → Nat → List Nat → Bool
  | fuel, node, rev =>
    if node < t.offset then localCheck t front node rev.reverse
    else match fuel with
    | 0 => false
    | k+1 => (List.range 10).all fun d =>
        let next := child t node d
        decide (ceiling t next ≤ ceiling t node) && validateAt t front k next (d::rev)
def headGroup0 (i : ℕ) : ℕ := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0xac014021000023811c08e0650328ca else 0x48812809401400a00c409e021010808491) else (if i < 3 then 0xa005002801400a005002801402c010058 else 0x1600b005802c01600b005802c028814451)) else (if i < 6 then (if i < 5 then 0x4f827c13e01400a005002801400a00509f else 0x5c02e00e207103881600b005802c0160b8) else (if i < 7 then 0x29814c0f007803c023c11e08f047823c8f else 0x4a025012809404a007c1be0df04c0260df))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x3d01e80f407a03d02d816c0b605b02d8b6 else 0x7407600000680343b) else (if i < 11 then 0x23811c47 else 0x1100580270030000000000000000044)) else (if i < 14 then (if i < 13 then 0x7603b018002c07e01e00000003f else 0x3000000000001500a8054035008c6a) else (if i < 15 then 0xc006003001800c000000000001e80f43d else 0x5082841420a105083741ba0dd06e8374dd)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x2201100c406201380d006803401a00d062 else 0x5202900ba05d02e809c04e027013809ca4) else (if i < 19 then 0x13809c04e027013809c0d606b029814c6b else 0x1f80fc07e03f01f809c04e064032019064)) else (if i < 22 then (if i < 21 then 0x5902c81640b2059009c04e027013809cb2 else 0x65832c19608404202101080840420210cb) else (if i < 23 then 0x3301980cc066033022c11608b045822c8b else 0x1900c81e40f207902ac1560ab05582acf2))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x2b815c0ae05702b81d40ea07501d00e875 else 0x5b82dc16e0b705b81c00e007003801c0b7) else (if i < 27 then 0x1d00e80fc07e03f01980cc06603301987e else 0x1d00e807403a01d01dc0ee07703b81dc77)) else (if i < 30 then (if i < 29 then 0x6f03781bc0de06f025c12e09704b825cde else 0x12009004841420a105082841505) else (if i < 31 then 0x440220110088044013409a04d026813488 else 0x26813409a04d0268244122091048824491)))))
def headGroup1 (i : ℕ) : ℕ := (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0x3b01f01500a805402b01580ac05602b0ac else 0x7583ac31a0ca02283281940ca0650328eb) else (if i < 35 then 0x6408c02b03d83700680b705b82dcdc else 0x6b82f01780bc05e02f01780bc05e02f0d7)) else (if i < 38 then (if i < 37 then 0x7783bc1de0ef07782a01500a805402a0ef else 0x5e02f020c10608303bc1de0ef07783bd06) else (if i < 39 then 0x23011808c04602300cc31c03e01f00f891 else 0x3f81fc0fe07f03f815c0ae0570c780687f))) else (if i < 44 then (if i < 42 then (if i < 41 then 0x448224112089044811c08e047023864089 else 0x4901e806603301980f407a03d01e80f492) else (if i < 43 then 0x2a81540aa05502a81140f6091044822491 else 0x1f80fc082041020810c086043021810c43)) else (if i < 46 then (if i < 45 then 0x35828810a08503a81680b405a02d0168a2 else 0xd806408c03403d828c1460a3051828ca3) else (if i < 47 then 0x3081840c20a504680c40400550228034a5 else 0x2d01680b405a02d00341480a404e0270a4)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0x3b81dc0ee07703b827c13e09f0c880509f else 0x5c82e41720b905c80c40400550228034b9) else (if i < 51 then 0x67833c19e0cf05982c01600b005802c0cf else 0x6c836416c05703a82e01700b805c02e0d9)) else (if i < 54 then (if i < 53 then 0x49824c126093049824c1260b405a0364d9 else 0x5e02f01780bc05e045c22e11708b845d17) else (if i < 55 then 0xa81d408e00002d00f80b403f032019075 else 0x2901480a405203b81500a805402a015077))) else (if i < 60 then (if i < 58 then (if i < 57 then 0x69834c1a60d302902601300980530298d3 else 0x29004c13a09d051834c1a60d3069834cd3) else (if i < 59 then 0x5a83c41e20f107883c41e20f107883c4f1 else 0x81840c20610308183781bc0de06f037903)) else (if i < 62 then (if i < 61 then 0x87043821c0fe029038c1c60e3071838d0e else 0xc901940ca06503281f00f807c03e01f0b8) else (if i < 63 then 0x1d81040da06d03681b40da06d03681b46d else 0x53029814c0a605300340da06c0290000a6)))))
def headGroup2 (i : ℕ) : ℕ := (if i < 80 then (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then 0x5802c01600b005801b80a6193047823cb0 else 0x3e01f01700b805c02c01600b905c8284b9) else (if i < 67 then 0x4903241920ac056027013809c0408204c9 else 0x3e01f00d806c03601b40da06d03681b47c)) else (if i < 70 then (if i < 69 then 0x44022011008804402201980cc05a02d0cc else 0x40820410208104082041020cb065832ccb) else (if i < 71 then 0x63031818c0c6063031818c0c601d80ecc6 else 0x29028813c09e04f027813c09e04f0278a2))) else (if i < 76 then (if i < 74 then (if i < 73 then 0x4f027813c09e04f00c806403201900c89e else 0x3c01e012809404a027813c09e04f02789e) else (if i < 75 then 0x4800801000000000c806403200f825094 else 0x44022011006b026807c03e01f00f807c88)) else (if i < 78 then (if i < 77 then 0x63031818c0c606300a40e00cb05982cccb else 0x40820410208103301d40d403a00a800081) else (if i < 79 then 0x3c81e413c09e04f01ec0f607b03d81ec9e else 0x7d03e81f40fa07d03e81f40fa05f82fcfa)))) else (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 0x6203101880c406203e81f40fa07d03e8fa else 0x408204102081040837023011808c046118) else (if i < 83 then 0x1900c404006703e825012819404c0230df else 0x4a02500f207901381880d006804a025094)) else (if i < 86 then (if i < 85 then 0x6b835c1ae0d706b81e832a0b605b02d8d7 else 0x7003801c00e007003201900c80100030e0) else (if i < 87 then 0x1900c403a06703e828c1460a306f837cdf else 0x7803c01a6033018830c1860c305402a0f0))) else (if i < 92 then (if i < 90 then (if i < 89 then 0x51828c1460a3051828c1460b905c83c0f0 else 0x5403c81e40f207902bc15e0af05782bcf2) else (if i < 91 then 0xcb008004002a0038024000021006015c57 else 0x3407c021000010c3320000cc065c47)) else (if i < 94 then (if i < 93 then 0xe003c01400001a000000001f00f06686a else 0x2f01b003c03301980cc03019b00c80686c) else (if i < 95 then 0x2c02c81600ae03e04702388e else 0x4881e40a600000000c806403200f825094)))))
def headGroup3 (i : ℕ) : ℕ := (if i < 112 then (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then 0x2200fa06b026807c03a01d006000088 else 0xc011808804401980a806407a03d024090) else (if i < 99 then 0x45822c11608b045800000000000000008b else 0x2c81640b205902c82ec1760bb04f827cbb)) else (if i < 102 then (if i < 101 then 0x6e83741ba0dd06e81d00e807403a01d0dd else 0x50028018a0c506282881440a20510288c5) else (if i < 103 then 0x9084841cc0e607302700e207f01980c521 else 0x7583ac1d60eb0758484242121090848521))) else (if i < 108 then (if i < 106 then (if i < 105 then 0x5402a01500a805402a0150103081840d03 else 0x44822411e08f04782ec1760bb05d82ecbb) else (if i < 107 then 0x7f03f81fc0fe07f06701ba0dd02c011cfe else 0x7783bc08e04702383281940ca0650328ef)) else (if i < 110 then (if i < 109 then 0x7503a819e0cf067833c19e0cf067833cea else 0x67833c19e0cf08c846423211908c846519) else (if i < 111 then 0x23023833c19d02381440a20510288144a4 else 0x3501a80d406a035018804e19f016809c6b)))) else (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 0x2d01680b405a02d01680b405a01f868064 else 0x1829411a046023011808c0460230118a5) else (if i < 115 then 0x2c015c08c08e052027013809c04e0270a4 else 0x3f01f816a0b500002601300980440168b5)) else (if i < 118 then (if i < 117 then 0x3a01d00e807403a009c04e0b805c0280b8 else 0x10008016e0b705b82bc15e0af05782bcb7) else (if i < 119 then 0x5902c81640b205902c8342027013809cb2 else 0x7103881c40e207103881c40e20630318e2))) else (if i < 124 then (if i < 122 then (if i < 121 then 0x7603b01d80c9064800000006a0440168ec else 0x53029814c0a6053031c18e0c707603b0ec) else (if i < 123 then 0x2881b40da06d00001480a407703b81dc77 else 0x3281940ca06503281940ca06502382288a)) else (if i < 126 then (if i < 125 then 0x5582ac1560ab05582e41720b905c82e4b9 else 0x7303981cc0e607303981cc0e602b0194e6) else (if i < 127 then 0x30819400a00000002c01600b005b02d8b6 else 0x3283202081040820410208104082041104)))))
def headGroup4 (i : ℕ) : ℕ := (if i < 144 then (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then 0x908484242121090844422211102b019521 else 0xd101ac0f007803c01e00f007803c01e0cb) else (if i < 131 then 0x2701380a805402a0200100080040020080 else 0x4082040cc0660d182881440a20510288a2)) else (if i < 134 then (if i < 133 then 0x61830c1860c306183301980cc05a02d0cc else 0x47823c11e08f047832c1960cb065832ccb) else (if i < 135 then 0x5782bc15e0af057825012809404a0250af else 0x5282941b80dc06e02fc17e0bf05f82fcdc))) else (if i < 140 then (if i < 138 then (if i < 137 then 0x47823c11e08f04781fc0fe07f03f81fc8f else 0x4d826c1be0df06f831c18e0c7063831cdf) else (if i < 139 then 0x4a025012809404a03781bc0de06f0378de else 0x6c83641b20d906c836409c04e0270138d9)) else (if i < 142 then (if i < 141 then 0x30819416a0b500002c41620b105882c4b5 else 0x2801ec0d606b03580cc066033000002c7b) else (if i < 143 then 0x45822c11606a053829c14e0a7053829ca7 else 0x22811408a04502280c8064032053829ca7)))) else (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then 0x4d826c13609b04d81ac13e07e03000109f else 0x1e00f00fe08306f031818c0c60630318de) else (if i < 147 then 0x4a025012809404a025012809403c81e494 else 0x46023011808c04602c41620b105882c4b1)) else (if i < 150 then (if i < 149 then 0x86843421a10d08683481a40d206903490d else 0x7783bc25612b09584ac25612b09584ad2b) else (if i < 151 then 0x53829c14e0a7053869015609204f827cf2 else 0x3a81d40f607b03d829c14e0a7053829ca7))) else (if i < 156 then (if i < 154 then (if i < 153 then 0x53829c14e0a7053823011808c01d00e8a7 else 0x46823411a0c906483241920c90648324c9) else (if i < 155 then 0x6d836c1b60db06d807c03e03300f807cdb else 0x5b02d816c0b605b03c81e40f207903c8f2)) else (if i < 158 then (if i < 157 then 0x6b03581ac0d606b02ec1760bb05d82ecd6 else 0x81840c2060e6073006008c04402200cd03) else (if i < 159 then 0x5b02d816c0b605b03301980cc081840d03 else 0x5d82ec20a105082841420a105082841505)))))
def headGroup5 (i : ℕ) : ℕ := (if i < 176 then (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then 0x67033819c0ce06702c81640b205902c8ce else 0x5982cc1660b305983601b00d806c0360d8) else (if i < 163 then 0x9a04d026813409a03e41f20f907c83e534 else 0x5d82ec1760bb05d845822c11608b045916)) else (if i < 166 then (if i < 165 then 0x67033819c0ce06903481a40d20690348d2 else 0x4e027013809c04e02881440a20510288a2) else (if i < 167 then 0x5a03c01e00f007801ac0d606a02d0144f0 else 0x81040820410208101680b405a02d016902))) else (if i < 172 then (if i < 170 then (if i < 169 then 0x7e83f41fa0fd07e83881c40e20710388fd else 0x7103881c40e207103881c40e209604b12c) else (if i < 171 then 0x2c80741420a10d300e834a04702d0168b7 else 0x3a81a807403a01d069c08003a01d00e87e)) else (if i < 174 then (if i < 173 then 0x2c81640b205902c81600b005804702388e else 0x3681b40da06d03681480a405202906a077) else (if i < 175 then 0xb00001700b805001640b205902c8164b8 else 0x3581ac0d405a028816403a0a105082dcb7)))) else (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then 0x5582ac1560ab05581f413603f03681b4ab else 0x48824412209104883201900c80048020c8) else (if i < 179 then 0x1d00e807403a01d032c1960cb05982cccb else 0x1980cc06600000583281940ca0650328ca)) else (if i < 182 then (if i < 181 then 0x62831418a03a01d00e807403a01d00e8c5 else 0x7a83d41ea0f507a83641b20d906c8364f5) else (if i < 183 then 0x7f83fc1fe0ff07f83701b80dc06e0370ff else 0x6d03681b40da06d03fc1fe0ff07f83fcff))) else (if i < 188 then (if i < 186 then (if i < 185 then 0x3c01e00f007803c01680b405a04e82749d else 0x7c83e41f20f907c81d00d204403c01b8f9) else (if i < 187 then 0x61830c1860c306183241920c90648324c9 else 0x3c01e01b60db08b845c22e11708b845d17)) else (if i < 190 then (if i < 189 then 0x92049024812409201d00d204403c01b924 else 0xd4825c0fc06e037022c11608b045822cde) else (if i < 191 then 0x3081840c2061046819c0ce067033819c8d else 0x4a025012809404a01e40f207903c82789e)))))
def headGroup6 (i : ℕ) : ℕ := (if i < 208 then (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then 0x6f837c1be0df06f831c18e0c7063831cdf else 0x5c02e01700b805c03bc1de0ef07783bcef) else (if i < 195 then 0x5702b815c0ae05703c81e40f207903c8f2 else 0x7603b00c206103081840c20610308184ec)) else (if i < 198 then (if i < 197 then 0x3a01a408807801c83201900c80048020c8 else 0x4f027813c09e04f005400007d05d02e8ba) else (if i < 199 then 0x22811408a04502280a81740ba05d02e8ba else 0x3f01f81640b204880700e6073006805cb2))) else (if i < 204 then (if i < 202 then (if i < 201 then 0x27813c09e04f027824812409607883c4f1 else 0x53829c14e0a7053823011808c0460230a7) else (if i < 203 then 0x81040820410208104f827c13e09f04f93e else 0xd502f817c0a505282c81640b205902c905)) else (if i < 206 then (if i < 205 then 0x440220110088044023811c08e04702388e else 0x4f827c13e09f04f813409a04d02681349f) else (if i < 207 then 0x5002801400a0050028018a0dc06e0370dc else 0x8b045822c11608b03e41f20f907c83e516)))) else (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then 0x6f837c1be0df06f845822c11608b045916 else 0x67033819c0ce067046023011808c046118) else (if i < 211 then 0x7083841c20e107083841c20e109603952c else 0x63831c206103081840c206103081840d03)) else (if i < 214 then (if i < 213 then 0x7a83d41ea0f507a84fc27e13f09f84fd3f else 0x2681340d41ab02d01b40da06d03681b488) else (if i < 215 then 0x2d01b006000000702d01680b4065020cca else 0xd601e40a604d026813409a04d026825094))) else (if i < 220 then (if i < 218 then (if i < 217 then 0x2682200fa06b026813409a04d026813488 else 0x3581ac0d606b035816409a0a105082dcb7) else (if i < 219 then 0x3281940ca06503281940ca06502682288a else 0x148028000009004032c1960cb05982cccb)) else (if i < 222 then (if i < 221 then 0x48033015c0ae01901480920800400200cc else 0x6d836c1b60db06d80000380150020000db) else (if i < 223 then 0x6f03781bc0de06f031818c0c60630318de else 0x6c03601b00d806c013409a04d0268134d8)))))
def headGroup7 (i : ℕ) : ℕ := (if i < 240 then (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then 0x9d84ec27613b09d80a40f807503201553b else 0x7386c01781af05b816c1d61ae07086b4eb) else (if i < 227 then 0x3a81541781b20d8824420a105082841506 else 0x44822436a0680da06cc0f60d906c8364d9)) else (if i < 230 then (if i < 229 then 0xdd028c1460a305181f03721b80db86d8a3 else 0x1481f00ea06403d81dc0ee1bd0de06eca5) else (if i < 231 then 0x82841420a105082841416e0cd066833505 else 0x7003801c00e007003a81d40ea08a845515))) else (if i < 236 then (if i < 234 then (if i < 233 then 0x78822037e0b005806f81460a3051828cf1 else 0x52829414a0a5052822823411a08d04691a) else (if i < 235 then 0x3181d41701c203203fc26a0fa0e0870135 else 0xe1815412409204901f80fc07e03f01f892)) else (if i < 238 then (if i < 237 then 0x2b01b814a0a5052828c1460a3051828ca5 else 0x6f03782241120e381f038c1c5036871112) else (if i < 239 then 0x1481f00ea06403d84383920e307187210e else 0x800400200100080038c1c611606782e116)))) else (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then 0x5802c01601cd04787303961ca080040100 else 0x65032819404703e073c10207c0e701f0ca) else (if i < 243 then 0x3e075013c09e0e987483a21d00650328cc else 0x6b83801940ca06503281940ca02381f0e0)) else (if i < 246 then (if i < 245 then 0x3b01d80ec07603b02bc15e0af06d035cda else 0x3681dc0ac068052029414a0a50528294a5) else (if i < 247 then 0x5b02d816c1d80eb87583aa06b0478200b6 else 0x62831418a07e065031818c1d904681b0cb))) else (if i < 252 then (if i < 250 then (if i < 249 then 0x53029814a0a406d83a41d20e902381f0e9 else 0x6603301980cc06602700a004703e81d4cc) else (if i < 251 then 0x5102881440a2051037c1be0df06f837cdf else 0x6d837c1be0c3061829414a0a50528294df)) else (if i < 254 then (if i < 253 then 0x9f04f827c13e09f049824c12609304993e else 0x6503281940ca06503281940ca0ed01f0ca) else (if i < 255 then 0xee87701280940ed81f412a0950660330fa else 0x8504a820a10508281e00fa1de08c028d2a)))))
def headGroup8 (i : ℕ) : ℕ := (if i < 272 then (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then 0x51828c1460a305184d426a135085042935 else 0x93849c24e127093842827a13d07b03d93d) else (if i < 259 then 0x5b03343c01df05182700a004703c0204df else 0x5402a03c61e205182701ae0d706b8784e0)) else (if i < 262 then (if i < 261 then 0x3c01f41e20f107883c41e20f10f28790f1 else 0x62831418a0c506283b41501e606d8250f2) else (if i < 263 then 0xf507a40d61e8034079c0b004401e00a46c else 0x2300a40b408f04002200ee05403407ac8f))) else (if i < 268 then (if i < 266 then (if i < 265 then 0x5781640b206302101683de1ee0f687b0af else 0x7883c41e20f107883c41e20f1051828cf1) else (if i < 267 then 0x6b03581ac0d606b040420210107f041d07 else 0x47823c11e08f04783301980cc0660330cc)) else (if i < 270 then (if i < 269 then 0x6e87c408c1f0062831412409c0528140dd else 0x66833419a0cd0668440220110088044110) else (if i < 271 then 0x648324192106083041820c106083041906 else 0x3b01d80ec07603b041820c106083041906)))) else (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then 0x3681dc0ac06e05202700a004703e8204a4 else 0xf902901780bc05e03cc1e60f307983ccf3) else (if i < 275 then 0x5207d427e13f06507d02421f305281853f else 0x2b01b81fc0fe0fb83741e80f40fb02fcfe)) else (if i < 278 then (if i < 277 then 0x7003e83f20cf067832820e1f8065032907 else 0x52029023011808c046023011808c046118) else (if i < 279 then 0x4401dc0ac068052033c3f410208102ed19 else 0x2c87ec0fe07f03f83b01d80ec07603b0ec))) else (if i < 284 then (if i < 282 then (if i < 281 then 0x4e027013809c04e07f40b607b04907f09c else 0x47820040006d0e201580d01ff0ff0140b5) else (if i < 283 then 0x45022811408a045080c0da20210081e8b8 else 0x8c04601940ca06503801c00e0070038118)) else (if i < 286 then (if i < 285 then 0x7e83f41fa0fd07e84a025012809404a128 else 0x6601dc16c0b605b02d816c0b605b02d8cc) else (if i < 287 then 0x820410136080102030c1860c3061830d04 else 0x4401dc0ac06805203c025a12d09684b52d)))))
def headGroup9 (i : ℕ) : ℕ := (if i < 304 then (if i < 296 then (if i < 292 then (if i < 290 then (if i < 289 then 0x4e827425a12d09684b425a12d09684b52d else 0x788448290148086833014c206102832d48) else (if i < 291 then 0x3b01d811007603b032c19e12a03681dd2a else 0x36881c0ac068052029414a0a50528294a5)) else (if i < 294 then (if i < 293 then 0x34815c10206c05b82e01700b805c02e0b8 else 0x4782004160e61050824100080104019ce6) else (if i < 295 then 0x7883c41e20f1078849424a125106041125 else 0x90848441a0f607b03d81ec0f608b03c521))) else (if i < 300 then (if i < 298 then (if i < 297 then 0x7b03d81ec14009484a41c40e2065832d40 else 0x5c824441e080107023c100113089844d13) else (if i < 299 then 0x61830c1860c3061830c1862100510288c3 else 0x10a084c12807d03e823c42421103b81dcdc)) else (if i < 302 then (if i < 301 then 0x6e83741ba0dd06e811805205a0478200dd else 0x4a085c13621610a82001ba0dd06e8374df) else (if i < 303 then 0x4782004320b105882c41620b106c8860d9 else 0x6e83741ba0dd06e811805202f0478200dd)))) else (if i < 312 then (if i < 308 then (if i < 306 then (if i < 305 then 0x7503a81e60f304783741ba0dd06e8374f3 else 0x6103081840c206104241da0ea07503a909) else (if i < 307 then 0x5c820010008a03381a40ae21a03602dcb9 else 0x10d82c416204501481f81440320498204b1)) else (if i < 310 then (if i < 309 then 0x6483241920c906482e843a0320610870c9 else 0x5f03300fc093049827413a09d04e8274cc) else (if i < 311 then 0x6c83641b20d906c887814007f03f81b0de else 0x6c03601b00d806c024c12208003f8374dd))) else (if i < 316 then (if i < 314 then (if i < 313 then 0x7e03f01f80fc07e011805205a0478200fc else 0x5c82e41720b905c82e016e0a607703b8ee) else (if i < 315 then 0x6683b82260f207903581ac0d606b035913 else 0x6e83741ba0dd06e82bc43e09e047823cdd)) else (if i < 318 then (if i < 317 then 0x4802401500a8054037c1be0df06f837cdf else 0x6b843421a221070029c14e0a711002390d) else (if i < 319 then 0x2d022c12003404a088825612b05b02d92b else 0x8e847427a13d08c046023011808c04613d)))))
def headGroup10 (i : ℕ) : ℕ := (if i < 336 then (if i < 328 then (if i < 324 then (if i < 322 then (if i < 321 then 0xa405202901480a4052023a11d08e847548 else 0x8e84742a01500a80424212109084842550) else (if i < 323 then 0x6483241c00e0112889014e22305b02d8f2 else 0x4802bc1d40ea07503a81d40ea0750898ea)) else (if i < 326 then (if i < 325 then 0x5d82ec1760bb05d88a01e622704582d8f3 else 0x82041020810408202d816c22b11508a504) else (if i < 327 then 0x2d022c12008c04a0410208104082041104 else 0x8004001760bb11603081840ee053829d05))) else (if i < 332 then (if i < 330 then (if i < 329 then 0x82041020810408202d816c0b605b02d904 else 0x8a045022811408a044422211108d04691a) else (if i < 331 then 0x6c036014a0a505282bc1700590318160d8 else 0x7803c01e008702c810c0d822d0670360f0)) else (if i < 334 then (if i < 333 then 0x6e03701b80dc06e03701b811908c846519 else 0x5c820010008a03381a40ae08103602dcb9) else (if i < 335 then 0x82041020810408202ec15e0b605b02d904 else 0x11702d416e0b705b833c19e0cf067833cd8)))) else (if i < 344 then (if i < 340 then (if i < 338 then (if i < 337 then 0x7f04d026813411782bc170059031810934 else 0x5b82dc1762300a905482a415206e837552) else (if i < 339 then 0x7803c020e10708383384640ce06708c507 else 0x34815c10206c05b844422211108888cd11)) else (if i < 342 then (if i < 341 then 0x50837423411a11a03741ba0dd06e83751a else 0x6e83cc25410d11a83881c40e207103892a) else (if i < 343 then 0x5b82dc16e0b705b84ac25612b09584ad2b else 0x71038846c12c074845422a11506703392c))) else (if i < 348 then (if i < 346 then (if i < 345 then 0x1981b046e06404882481240920490248b7 else 0x3688e80ac06e11c829414a0a503e88e0a5) else (if i < 347 then 0x34815c43406c11e02bc4760590318108b8 else 0x51028807409311f08f4100080104019cc8)) else (if i < 350 then (if i < 349 then 0x62890410007e120030810e23f04681b0cb else 0x9584ac25612b09583741ba0dd06e83752b) else (if i < 351 then 0x6f837c11408a04503241920c90648324df else 0x8b845c22e117057020010009307a890917)))))
def headGroup11 (i : ℕ) : ℕ := (if i < 368 then (if i < 360 then (if i < 356 then (if i < 354 then (if i < 353 then 0x81840c2801400a005002801400a0050140 else 0x5802c01600b005805002801400a0050140) else (if i < 355 then 0x6f837c17209b05c89104860dc06f0378ff else 0x82041024a1250ad856c2b615b09002e55b)) else (if i < 358 then (if i < 357 then 0x6f03781c40e209e82ac100080045019d3d else 0x3e01bc0d405904a011805207f03f0328ca) else (if i < 359 then 0x5f03300fc093049824c0f024503c81e8cc else 0x3f0288064093064091c1ea0f907c8918f9))) else (if i < 364 then (if i < 362 then (if i < 361 then 0x9c04e027013809c04e049011708b845d38 else 0x84842421210908481a4126129082041129) else (if i < 363 then 0x9a04d026813409a0924212109084842534 else 0x9e04f01ea0f507a83781bc0de06f03793c)) else (if i < 366 then (if i < 365 then 0x84842421210908484242a615309e04f153 else 0x3f0288064093064049824c126093049926) else (if i < 367 then 0x6603301480a4125824c126093125022cde else 0x6b03581ac09412602d416a0b505a82d4d6)))) else (if i < 376 then (if i < 372 then (if i < 370 then (if i < 369 then 0x5102881440de06b093410008a0450228df else 0x12703481840a7053823011c0900480240ef) else (if i < 371 then 0x33024c1e00f007803c01e00f007803c0f0 else 0x53829c14e0f107482b849e0da0510248f2)) else (if i < 374 then (if i < 373 then 0x6203101880c406203101880ec0760940ec else 0x3f02880d009312883101880c40620310c8) else (if i < 375 then 0x7e83f41fa0fd07e841820c106051024906 else 0x8e04702000fd07e83f41fa0fd07e83f51c))) else (if i < 380 then (if i < 378 then (if i < 377 then 0x48820016a0a5022810c0f20a604a036cdb else 0x12902e813e0c406201640b004401e00a4c4) else (if i < 379 then 0x50033415c25402280c81aa0a702c094cd5 else 0x7e03441be09304881180620a60450298fc)) else (if i < 382 then (if i < 381 then 0x2b015407808c05c82e016e09e07703b8ee else 0x12a836416605802a824812409203f83d0f4) else (if i < 383 then 0x3c02981480a404982281240da06d03c0f0 else 0x65832c1940ba05882e40fa101080845d17)))))
def headGroup12 (i : ℕ) : ℕ := (if i < 400 then (if i < 392 then (if i < 388 then (if i < 386 then (if i < 385 then 0x7003801c01010930498206105082841526 else 0x82841420a10508284242121640b2059164) else (if i < 387 then 0x61025014e25605882881440a20510288c2 else 0x51828c1460a305182ec1760bb05d82ecbb)) else (if i < 390 then (if i < 389 then 0x5d02e81740ba05d027c13e0c40508284c4 else 0x4f83a824012009004802400e507283cd20) else (if i < 391 then 0x12b84f827c13e09f03241920c906483253e else 0x9804c026013009805402a015009584ad50))) else (if i < 396 then (if i < 394 then (if i < 393 then 0xad856c26013009804c026013009804c15b else 0x9804c0260130098058c2c61630b1858d63) else (if i < 395 then 0x12c82e81740ba05d09601640c9064832505 else 0x6e03701b80dc06e03cc1e60f305d0968f3)) else (if i < 398 then (if i < 397 then 0x7e83f41fa0fd07e83f41fa0fd12d8370fd else 0x51827c0640c205383f41fa0fd07e83f4fd) else (if i < 399 then 0x64841420a10607700c80da09e06481a506 else 0x6483241920c906489744b80f9074833916)))) else (if i < 408 then (if i < 404 then (if i < 402 then (if i < 401 then 0x6a83541aa11908083241720ba05d02e919 else 0x89844c226113044033819c0ce12f046118) else (if i < 403 then 0x6483241920c9064827c1d60eb07583aceb else 0x92049024812409204b425a12d09684b52d)) else (if i < 406 then (if i < 405 then 0x7583ac1d607f03f82e01700b805c02e0eb else 0x2b01540fe07f07083141c20e107583aceb) else (if i < 407 then 0x81840c20610308183541aa09a03601b103 else 0x89844c226113089844c22611305e840113))) else (if i < 412 then (if i < 410 then (if i < 409 then 0x7783bc1de0ef07784b025812c09604b12c else 0x6703381840b702b83241920c90648324ce) else (if i < 411 then 0x6303ac1900c806403281940ca0650328eb else 0x88844428e1470a3851c28e1470a3843147)) else (if i < 414 then (if i < 413 then 0xb285942ca1650b283c01e00f007803c165 else 0x6503281940ca065033819c1290b2859565) else (if i < 415 then 0x70831815e0b507081fc0da0e112f83952c else 0x81840c206103081846823411a08d04691a)))))
def headGroup13 (i : ℕ) : ℕ := (if i < 432 then (if i < 424 then (if i < 420 then (if i < 418 then (if i < 417 then 0x9204902481240920490248124130040d24 else 0x3f82d01e00f009604b425a12d08a81b52d) else (if i < 419 then 0x7803c01e010609e84f424011008803d53d else 0x9404a025012809403841c20e1070838528)) else (if i < 422 then (if i < 421 then 0x7a83d41ea0f507a898427e13f07e03f13f else 0x2300700fe07e13189880ee0540370290ca) else (if i < 423 then 0x5c02e01700b805c01681160901328990b8 else 0x5c820010026703381a40ae0810360998b9))) else (if i < 428 then (if i < 426 then (if i < 425 then 0x5882c41620b105881f814403204981e0b1 else 0x1901b413c08102c828c13e032061029cc2) else (if i < 427 then 0x61021c4d006c03601440ec05802a8120cb else 0x5f09a40fc093049824c0f024503c81e8cc)) else (if i < 430 then (if i < 429 then 0x5a82d416a0b505a81340f20a605209a8db else 0x6a832813406a02689ac14007f03f81b0de) else (if i < 431 then 0x6c03604d804d026824c12208003f8374dd else 0x7903c81e40f2079027413a09d04e8274f2)))) else (if i < 440 then (if i < 436 then (if i < 434 then (if i < 433 then 0x49824c126093049829814c10808403b108 else 0x9504a825412a09504a825412a06083052a) else (if i < 435 then 0x8b045822c11608b054c2a61530a9854d53 else 0x7684482240ef07783c41e20f107883c512)) else (if i < 438 then (if i < 437 then 0x7903c81e40f207902b815c0ae0570330f2 else 0xb705b82dc16e0b705b826613306602b96e) else (if i < 439 then 0x8b845c22e11708b84e02701380b705b96e else 0x7883c41e20f107883d41ea0f50a8054150))) else (if i < 444 then (if i < 442 then (if i < 441 then 0x13a83804e827313909c44e026f13709b53b else 0x13e89f04f627a13c89e04ee10705c09d935) else (if i < 443 then 0x141022450228008384442780f413f89f93c else 0x6202ec50a09d14202001840c805d8a0ce9)) else (if i < 446 then (if i < 445 then 0x1468a3051628a0528a2451028706f8a193e else 0x5c8a5452807c1498a485222901478a393d) else (if i < 447 then 0x7783bc1c40e214c8a601980b014b8a5907 else 0x8303cc1d60eb0758a681880ec076829510)))))
def headGroup14 (i : ℕ) : ℕ := (if i < 464 then (if i < 456 then (if i < 452 then (if i < 450 then (if i < 449 then 0xae04c453e29e14b0a7412229c0750a6d5c else 0x5b0a9854a2a41518a885422a00a705394e) else (if i < 451 then 0x1558aa81e60f30798aa42302a80700a9d28 else 0x888ab025a12d052844822413709b84dd37)) else (if i < 454 then (if i < 453 then 0x158024455e2ae08d04601960b805c0ab548 else 0x15b8ad82262b509f8ad05662b215882d940) else (if i < 455 then 0x8d049029e13f08382d85762ba15c8ae14f else 0x15f82e014809c0448af857a2bc08d04691a))) else (if i < 460 then (if i < 458 then (if i < 457 then 0x4983701aa0c406d8b081280ce1608b00dc else 0x66835c16c0ce1630b141600a71620b0cfc) else (if i < 459 then 0xa884e458e0b805a83c81e40f206f855154 else 0x5b0b345982cb1650b241ba2c806602e148)) else (if i < 462 then (if i < 461 then 0x6c0b505a62d21688b4059e13a09d0b3950 else 0x51037c1be0c306182c01d22d60820b551a) else (if i < 463 then 0x81040820410208103d41ea0f516c0b5d02 else 0x70048c1ae0d706b83fc2000d605c02d923)))) else (if i < 472 then (if i < 468 then (if i < 466 then (if i < 465 then 0x8c846420c10605c03f81fc0fe07f03f919 else 0x16d025014809c04484641fa0df16c846519) else (if i < 467 then 0x6e85bc28813f16f0b745b81060820b6d6f else 0x17184ac5c42e11700b7c1ba1610b085dd77)) else (if i < 470 then (if i < 469 then 0x6483085d02e70578b985ca0ff07f8b912c else 0x8804ec25612b17503cc1e60f304e8ba53b) else (if i < 471 then 0x17603585d60c9083041820c106083041917 else 0x92849424a125092852829414a0a505294a))) else (if i < 476 then (if i < 474 then (if i < 473 then 0x9204902062ed0a0050028014005c02d940 else 0x9584ac1ba0de05d832c1960cb177050140) else (if i < 475 then 0x5b82e014809c0448bc45e02ef09684b55b else 0x17b8bd82082f517a0bcc5e40cb06482c538)) else (if i < 478 then (if i < 477 then 0x6b0bf05f62fa09303085f22f80a9054953 else 0x6483086043011800bfc1e00f017f0bf4f2) else (if i < 479 then 0x9684b426e1370b105482a415208d046962 else 0x6a8c106060f007804b425a12d09684b52d)))))
def headGroup15 (i : ℕ) : ℕ := (if i < 496 then (if i < 488 then (if i < 484 then (if i < 482 then (if i < 481 then 0x18402c014e0dd07082241b83071830c14fc else 0x5302241740ef07003a01ae0b40640c24ef) else (if i < 483 then 0x8782e41720c305102e81d630b0760c290f else 0x8c83801c00ea063832416e0e10660c3119)) else (if i < 486 then (if i < 485 then 0x82841420a10508283c81e40f20b3859d67 else 0x610c3829814718683a41940cb064832164) else (if i < 487 then 0x18803c81e00f00780c3c1be0df065832cf2 else 0x6483082b631518a04ac2be3131890c455f))) else (if i < 492 then (if i < 490 then (if i < 489 then 0x18d0c646303170a6853429a14d18b047163 else 0x18f83ac63c31d08b845c22e31c0670c6d19) else (if i < 491 then 0x6183241f80fc0938c8022e11708b83252d else 0x6482d41e40f207903581ac0d606b0358f2)) else (if i < 494 then (if i < 493 then 0x840420210108084040c646322190837108 else 0x89044822632406d03a41940cb064832113) else (if i < 495 then 0x7983c426c13606483a81d40ea07503a936 else 0x9604b025812c096046423211904e832d2c)))) else (if i < 504 then (if i < 500 then (if i < 498 then (if i < 497 then 0x9604b02200f207903bc1de32509604b12c else 0x194038464e0e208c845c22e11708b8c9947) else (if i < 499 then 0x7803c03041820ab855c2a41521950ca582 else 0x1960cac1e009d06705d02e81740c5050d8a)) else (if i < 502 then (if i < 501 then 0x6504f827c13e19783d465c0f00920cb53e else 0x19a0ccc6640a504484482241121988cc13f) else (if i < 503 then 0x4983701aa0c419c8ce012833719b0cd4dc else 0x83041820c10608303f01600a719d8ce906))) else (if i < 508 then (if i < 506 then (if i < 505 then 0x91848c29c14e0aa04f827c13e09f03c154 else 0x19f0cf42240e919e03701b80dc08c84652a) else (if i < 507 then 0xa9854c2a61530a983a41940cb064832153 else 0x9b84dc26e13709b845867e1530a9854d53)) else (if i < 510 then (if i < 509 then 0x6f03781bc0e906f030c1861530a9854d53 else 0x9f04f827c13e07803101760f104e83393e) else (if i < 511 then 0x1a206306863421a08d002121400a005018c else 0x1a68d3069634a1a48d2068e3460920d155c)))))
def headGroup16 (i : ℕ) : ℕ := (if i < 516 then (if i < 514 then (if i < 513 then 0x1ab0d546a83531a90d446a01141a78d394f else 0x1af8d786ba35c1ad8d682963591ac0d5d6f) else (if i < 515 then 0x1b38d986ca36409384a46c63621b08d8177 else 0x1b80dbc6dc36d05c8db06d636a1b48da162)) else (if i < 518 then (if i < 517 then 0x1bc0ddc2bc1411bb0dd46e83731b90dc567 else 0x1bf8df831637d1be04446f637a08a8de58b) else (if i < 519 then 0x9e04bc70c1191c28e107063821c08e018a else (if i < 520 then 0xbf0e2c7143891c40e1c27015d09c84e98c else 0x1ca0e4c7243911c80e3c71c38d1c600018c))))
def headRows (i : ℕ) : ℕ := (if i < 256 then (if i < 128 then (if i < 64 then (if i < 32 then headGroup0 i else headGroup1 i) else (if i < 96 then headGroup2 i else headGroup3 i)) else (if i < 192 then (if i < 160 then headGroup4 i else headGroup5 i) else (if i < 224 then headGroup6 i else headGroup7 i))) else (if i < 384 then (if i < 320 then (if i < 288 then headGroup8 i else headGroup9 i) else (if i < 352 then headGroup10 i else headGroup11 i)) else (if i < 448 then (if i < 416 then headGroup12 i else headGroup13 i) else (if i < 480 then headGroup14 i else (if i < 512 then headGroup15 i else headGroup16 i)))))
def head : Table := ⟨917, 397, headRows⟩
def tailGroup0 (i : ℕ) : ℕ := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x4002801c006003002001400e00300180e else 0x300200000000000018010000000000008) else (if i < 3 then 0x50030004004002002801800200200100c else 0x802400600b0018004012003005800c0b)) else (if i < 6 then (if i < 5 then 0x5801c01200f003802c00e009007801c0f else 0x38004002009000801c002001004800409) else (if i < 7 then 0x5800c00a003002802c00600500180140b else 0x28010002001000001400800100080a))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x60028010008003003001400800400180c else 0x6004801c00a00a003002400e005005014) else (if i < 11 then 0x3001c01c006004001800e00e00300200e else 0x2001001400a005001000800a00500280a)) else (if i < 14 then (if i < 13 then 0x9002801800a005804801400c005002c12 else 0x60058018010007003002c00c008003816) else (if i < 15 then 0x2001801400e005001000c00a00700280e else 0x3002801c006005001801400e00300280e)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x4002000400a002002001000200500100a else 0x1001000a0030000008008005001800005) else (if i < 19 then 0x100080100040010008004008002000808 else 0x30028004002001001801400200100080a)) else (if i < 22 then (if i < 21 then 0x300100060020020018008003001001006 else 0x6001801000a003003000c00800500180c) else (if i < 23 then 0x3004000c00c006001803e006006003010 else 0x1000e0050018000008007002800c07))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x280040040000010014002002000000805 else 0x100100200010000008008004000808) else (if i < 27 then 0x5003801000a007002801c00800500380e else 0x1000000e0040030008000007002001807)) else (if i < 30 then (if i < 29 then 0x5001000c006003002800800600300180a else 0x3801801000a004001c00c00800500200a) else (if i < 31 then 0x50040014008007002802000a004003810 else 0x8004001000e0050040020008007002810)))))
def tailGroup1 (i : ℕ) : ℕ := (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0x20030018006007001001800c00300380e else 0x18030004004004000c04200200200200c) else (if i < 35 then 0x5802c01e015006802c01600f00a803415 else 0x3802c01a00d003801c01600d006801c0d)) else (if i < 38 then (if i < 37 then 0x58024022013006802c012011009803413 else 0x5000c01200b0058028006009005802c0b) else (if i < 39 then 0x68024006009004803401200300480240d else 0x6801400a006003803400a005003001c0d))) else (if i < 44 then (if i < 42 then (if i < 41 then 0x8802401200a0058044012009005002c11 else 0x300040060080028018002003004001408) else (if i < 43 then 0x5801c00a00b006802c00e00500580340d else 0x3002400a0070038018012005003801c09)) else (if i < 46 then (if i < 45 then 0x2802400a0030028014012005001801409 else 0x1000c044007000800800600b00380040b) else (if i < 47 then 0xc0080050028000006004002801405 else 0x4802400e00f006802401200700780340f)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0x3803c01a00f004801c01e00d00780240f else 0x3801c01200d006801c00e00900680340d) else (if i < 51 then 0x3802401200d006801c01200900680340d else 0x4802c02600d0060024016013006803013)) else (if i < 54 then (if i < 53 then 0x3803c00a00b005801c01e005005802c0f else 0x3803c01600b003801c01e00b005801c0f) else (if i < 55 then 0x100060060008000008003003000406 else 0x18014006003001800c00a003001800c05))) else (if i < 60 then (if i < 58 then (if i < 57 then 0x2800c00e0040028014006007002001407 else 0x3800c00600b001801c006003005800c0b) else (if i < 59 then 0x4802c012003002802401600900180140b else 0x80000080050030004000004002801806)) else (if i < 62 then (if i < 61 then 0x3802c01a009003801c01600d004801c0d else 0x3801c01a00f006801c00e00d01180340f) else (if i < 63 then 0x3000c0060020008018006003001000406 else 0x280900020000018014012001000000c09)))))
def tailGroup2 (i : ℕ) : ℕ := (if i < 80 then (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then 0x1800401200b000800c00200900580040b else 0x6803c016013005803401e00b009802c13) else (if i < 67 then 0x3803c012008003801c01e009004001c0f else 0x6803401e017008803401a00f00b804417)) else (if i < 70 then (if i < 69 then 0x5802401e005005802c01200f002802c0f else 0x3802c010009004801c01600800480240b) else (if i < 71 then 0x5801c00e001003802c00e007000801c0b else 0x8803c00e009005804401e007004802c11))) else (if i < 76 then (if i < 74 then (if i < 73 then 0x5802c01e007004802c01600f00380240f else 0x2000c006025002801000600300680140d) else (if i < 75 then 0x2803401e00d003801401a00f006801c0f else 0x5005001a00c007002802800d006003814)) else (if i < 78 then (if i < 77 then 0x400100000020030020008000001001808 else 0x1000800800a001000800400400500080a) else (if i < 79 then 0x8002401000a0040040012008005002010 else 0x7006001c010009003803000e008004818)))) else (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 0x6004001800a003003002000c005001810 else 0x800280240080060040014012004003012) else (if i < 83 then 0x4002401400c005002001200a00600280c else 0x60020010008001003001000800400080c)) else (if i < 86 then (if i < 85 then 0x2003000a004003001001800500200180c else 0x2801c000004001001400e000002000807) else (if i < 87 then 0x5002800c00c002002801400600600100c else 0x2001400c008003001000a006004001808))) else (if i < 92 then (if i < 90 then (if i < 89 then 0x20030010004002001001800800200100c else 0x38010004004001801c008002002000c07) else (if i < 91 then 0x5000400c002002009800200600100100a else 0x4003801000c004002001c00800600200e)) else (if i < 94 then (if i < 93 then 0x4003801c008013802001c00e004004010 else 0x3003001000c004001801800800600200c) else (if i < 95 then 0x40018018010006002000c00c008003010 else 0x3001801000e007001800c00800700380e)))))
def tailGroup3 (i : ℕ) : ℕ := (if i < 112 then (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then 0x7803c02600f008803c01e013007804413 else 0x3800400e009001801c002007004800c09) else (if i < 99 then 0x5803c020009005002c01e010004802810 else 0x4802c0060050018024016003002800c0b)) else (if i < 102 then (if i < 101 then 0x2802c01a005005801401600d002802c0d else 0x6803c00a009003803401e005004801c0f) else (if i < 103 then 0x6001000800a005003000800400500280c else 0x2003001000e003001001800800700180e))) else (if i < 108 then (if i < 106 then (if i < 105 then 0x10028010008001000801400800400080a else 0x80028018011005804001400c008802c11) else (if i < 107 then 0x5001000800c003002800800400600180c else 0x6001800c006006003000c00600300300c)) else (if i < 110 then (if i < 109 then 0x70018010006005003800c00800300280e else 0x58024006009001802c012003004800c0b) else (if i < 111 then 0x18034016005003800c01a00b002801c0d else 0x8803401800b004004401a00c005802011)))) else (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 0x400040080020008020002004001000408 else 0x6003401c00c009003001a00e006004812) else (if i < 115 then 0x58040018008004002c02000c004002010 else 0x2803c00a00c006001401e00500600300f)) else (if i < 118 then (if i < 117 then 0x5002801c010014002801400e008005014 else 0x3003800c00e007001801c00600700380e) else (if i < 119 then 0x40038012010003002001c009008001810 else 0x3003801400a005001801c00a00500280e))) else (if i < 124 then (if i < 122 then (if i < 121 then 0x60028014006007003001400a00300a40e else 0x7002001000a0058038010008005002c0e) else (if i < 123 then 0x15002801800c004003801400c00600200e else 0x4002801000a007002001400800500380e)) else (if i < 126 then (if i < 125 then 0x4804c0120100080024026009008004013 else 0x4003001c00c006002001800e00600300e) else (if i < 127 then 0x5002001c009006002801000e00480300e else 0x90028014012005004801400a009002812)))))
def tailGroup4 (i : ℕ) : ℕ := (if i < 144 then (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then 0x6802801400c009003401400a006004812 else 0x500ac02000e0070028024010007003812) else (if i < 131 then 0x70038010012007003801c008009003812 else 0x80038018008006804001c00c004003410)) else (if i < 134 then (if i < 133 then 0xb005002400c00700b0028012006003816 else 0x300000080020000018000004001000006) else (if i < 135 then 0x2002000c00c0038010010006006001c0c else 0x7001800a02e00700b400c00500700380e))) else (if i < 140 then (if i < 138 then (if i < 137 then 0x2002800c003004001001400600180200a else 0x5001000c006005002800800600300280a) else (if i < 139 then 0x40018004002001802000c002001000c08 else 0x1c00c004002000000e006002001007)) else (if i < 142 then (if i < 141 then 0x38014008001001801c00a004000800c07 else 0x50030004008017802801800200400280c) else (if i < 143 then 0x100c000c004002000800a006002001006 else 0x5003001003300500c801803100300280c)))) else (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then 0x1a80400100060040040068008003002010 else 0x78020014006003803c01000a003001c0f) else (if i < 147 then 0x1000006c0050028008000007002801407 else 0x80200060000030004010003000001808)) else (if i < 150 then (if i < 149 then 0x20018004037001001000c002002800806 else 0x10018010004001000800c038002000808) else (if i < 151 then 0x30014018007004001800a00c00380200c else 0x6002001c008003803001000e004001c0e))) else (if i < 156 then (if i < 154 then (if i < 153 then 0x4803801000e005002407200800700280e else 0x5002800c008004002801400600400200a) else (if i < 155 then 0x50004010006002002800200800300100a else 0x3001800c006003801800c006003001c07)) else (if i < 158 then (if i < 157 then 0x40038014007006002001c00a00380300e else 0x4802000a0070058024010005003802c0b) else (if i < 159 then 0x4002000200b005002001000100580280b else 0x20010008005006001000800400280300c)))))
def tailGroup5 (i : ℕ) : ℕ := (if i < 176 then (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then 0x30024014008002001807400a00400100a else 0x2002800c00801e001007600600400280a) else (if i < 163 then 0x20018014006003001000c00a00300180a else 0x8004001800a00600f807a00c005003010)) else (if i < 166 then (if i < 165 then 0x6001000800a002803000800400500140c else 0x7003800c00600600fc01c00600300300e) else (if i < 167 then 0x4001800c00a020002000c00600500300c else 0x20018014002003001000c00a00100180a))) else (if i < 172 then (if i < 170 then (if i < 169 then 0x3001800400a003001800c00200500180a else 0x88104016013006804402a00b009803415) else (if i < 171 then 0x6802c01a00d006803401600d00680340d else 0x38004000000001801c002000000000c07)) else (if i < 174 then (if i < 173 then 0x8802c01600c008810801600b006004411 else 0x5004401e007005802802200f003802c11) else (if i < 175 then 0x3803001400b002001c01800a00580100c else 0x6801001600e005803400800b007002c0e)))) else (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then 0x6802401e00f009803401200f007810c13 else 0x3803c01a005004001c01e00d00280200f) else (if i < 179 then 0x2801401a00d006801400a00d00680340d else 0x2280340120070058034088009003802c0d)) else (if i < 182 then (if i < 181 then 0x38034012007005001c01a00900380280d else 0x3802401200d003801c012009006801c0d) else (if i < 183 then 0x2802401a009004801401200d00480240d else 0x5801401200d004802c00a00902300240d))) else (if i < 188 then (if i < 186 then (if i < 185 then 0x4800c00a0090038024006005004801c09 else 0x5803c02200d006002c01e011006803011) else (if i < 187 then 0x4002c00e00b0038020016007005801c0b else 0x4003c02400f004002001e012007802012)) else (if i < 190 then (if i < 189 then 0x6002c0260110048030016013008802413 else 0x480440220090048024022011004802411) else (if i < 191 then 0x58038016007005802c01c00b003802c0e else 0x4802000e00b006802401000700580340d)))))
def tailGroup6 (i : ℕ) : ℕ := (if i < 208 then (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then 0x6804401600b005803402200b005802c11 else 0x7802401a047006803c01200d008803411) else (if i < 195 then 0x6804401a00d004003402200d006802011 else 0x6802001a00f004803401000d00780240f)) else (if i < 198 then (if i < 197 then 0x1801000600b001800c008003005800c0b else 0x1802c012003002000c01600900180100b) else (if i < 199 then 0x7802c016009004803c01600b00480240f else 0x4801400e048003802400a007004001c09))) else (if i < 204 then (if i < 202 then (if i < 201 then 0x2812400a00d005801401a005006802c0d else 0x1801400a005004800c00a005002802409) else (if i < 203 then 0x2801400a003002801400a005001801405 else 0x2801400e04b004801400a00700681280d)) else (if i < 206 then (if i < 205 then 0x2801c012005005801400e00900281300b else 0x26802400a0050008020012005002800409) else (if i < 207 then 0x27802409c00b005804401200f005802c11 else 0x3802400a000001801c012005000000c09)))) else (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then 0x5801400a006002802c00a00500300140b else 0x400440a200900380200a000d004801c11) else (if i < 211 then 0x6802c00e007003003401600700380180d else 0x4801c00c00d005802400e006006802c0d)) else (if i < 214 then (if i < 213 then 0x6802400e0090038034012007004801c0d else 0x2002000c007005001001000600380280a) else (if i < 215 then 0x3802800e009000001c01400700480000a else 0x5803c01a009005002c01e00d00480280f))) else (if i < 220 then (if i < 218 then (if i < 217 then 0x5804c01600b005802c02600b005802c13 else 0x9803c016011007814801e00b008803c13) else (if i < 219 then 0x7804c01e009007803c02600f004803c13 else 0xa004401400a008805002200a005004414)) else (if i < 222 then (if i < 221 then 0x40014002007002802000a001003801408 else 0x300080100050020018004008002801008) else (if i < 223 then 0xc00e0050008000006007002800407 else 0x5801c016005003802c00e00b002801c0b)))))
def tailGroup7 (i : ℕ) : ℕ := (if i < 240 then (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then 0x3815001e006007801c01e053003003c0f else 0x2801c010009002801400e008004801409) else (if i < 227 then 0x2801c01200b002001400e00900580100b else 0x4800c0080030018024006004001800c09)) else (if i < 230 then (if i < 229 then 0x30014006007002815400a003003801407 else 0x1801c0b0009005800c0ae00b02b002c0b) else (if i < 231 then 0x5800c01600d004802c00605900680240d else 0x480040040010038024002002000801c09))) else (if i < 236 then (if i < 234 then (if i < 233 then 0x1816800c001003000c010006000801808 else 0x2e002401200d003804401200902d801c11) else (if i < 235 then 0x3802c010009003801c016008004801c0b else 0x3817400a003001801c00c005001800c07)) else (if i < 238 then (if i < 237 then 0x38014006009001801c00a00302f000c09 else 0x7803401200a005803c01a009005002c0f) else (if i < 239 then 0x4801800a05f002802400c00500580140b else 0x18014004002001800c00a002001000c05)))) else (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then 0x3801c01e00f007801c00e00f007803c0f else 0x4802800e00f0088024014007007804411) else (if i < 243 then 0x5803c0c000b008802c01e015005804415 else 0x7802c00e00b005803c016007005802c0f)) else (if i < 246 then (if i < 245 then 0x5801c01a00b030802c00e00d005803c0f else 0x5802c012009007802c016009004803c0f) else (if i < 247 then 0x78024018009004803c01200c00480240f else 0x5803401200b006802c01a00900580340d))) else (if i < 252 then (if i < 250 then (if i < 249 then 0x7003401a00f004803801a00d00780240f else 0x3001801a010006801800c00d008003410) else (if i < 251 then 0xa80340c400d007805401a017006803c17 else 0x6803c010009004803401e00800480240f)) else (if i < 254 then (if i < 253 then 0x500240120630078028012009007803c0f else 0x3801400a00b003801c00a005005801c0b) else (if i < 255 then 0x3802c00a008004801c01600500400240b else 0x2801c016065004801400e06400580240b)))))
def tailGroup8 (i : ℕ) : ℕ := (if i < 272 then (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then 0x1802c01600b005800c01600b005802c0b else 0x6801400c005005803400a006002802c0d) else (if i < 259 then 0x8802c02200d0068044016066006803411 else 0x4803401a067005802401a00d008802c11)) else (if i < 262 then (if i < 261 then 0x3800c00a00b003801c006005005801c0b else 0x3802c00e003003801c016007001801c0b) else (if i < 263 then 0x4801c0d0007001802400e00d003800c0d else 0x5802400a002003802c012005001001c0b))) else (if i < 268 then (if i < 266 then (if i < 265 then 0x4802c01a009004002401600d00480200d else 0x48020014005006002401000a00280300c) else (if i < 267 then 0x48008016009006002400400b00480300c else 0x7801c0d2007002803c00e00f00380140f)) else (if i < 270 then (if i < 269 then 0x28014006005003001400a003002801806 else 0x5002801800e005802801400c007002c0e) else (if i < 271 then 0x60030018014006003001800c00a003014 else 0x800480d400c0050040024014006002814)))) else (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then 0x8004002000a0050040020010005002810 else 0x9002c01600b009004801600b005804812) else (if i < 275 then 0x20020014002003001001006b00100180a else 0x38030014006003001c0d800a00300180c)) else (if i < 278 then (if i < 277 then 0x8002801800e005804001400c007002c10 else 0x600500240100060030028012008003014) else (if i < 279 then 0x600300200070060030018010003803010 else 0x60038020008006003001c06d004003010))) else (if i < 284 then (if i < 282 then (if i < 281 then 0x58040014008009002c02000a004004812 else 0x400200200080080020010010004004010) else (if i < 283 then 0x5002802000d0050028014010006802810 else 0x30020014007006001801000a00380300c)) else (if i < 286 then (if i < 285 then 0x6002802000a0050030014010005002810 else 0x3803801c007008801c01c00e003804411) else (if i < 287 then 0xb006002000e00700580dc010007003818 else 0x501bc01600a008002802000b005004010)))))
def tailGroup9 (i : ℕ) : ℕ := (if i < 304 then (if i < 296 then (if i < 292 then (if i < 290 then (if i < 289 then 0x7002400c0100050038012006008002810 else 0x3001001c007006001800800e00380300e) else (if i < 291 then 0x2003001800c006001001800c00600300c else 0x60038010012007003001c008038003812)) else (if i < 294 then (if i < 293 then 0x30030010006004001801800800300200c else 0x401c800c071005002001800600600280c) else (if i < 295 then 0x4001800c00c004802000c00600600240c else 0x7004001400e006003802000a007003010))) else (if i < 300 then (if i < 298 then (if i < 297 then 0x60010010008004003000800800400200c else 0x40018010004002002000c008002001008) else (if i < 299 then 0x5003800800800400280e600400400200e else 0x5003001a003005002801800d00180280d)) else (if i < 302 then (if i < 301 then 0x4801801400b006802400c00a00580340d else 0x3002000e0040030018010074002001808) else (if i < 303 then 0x20010018075005001000800c00600280c else 0x200080080040040010004004002002008)))) else (if i < 312 then (if i < 308 then (if i < 306 then (if i < 305 then 0x2003001800800300100ee00c03b00180c else 0x3c0010010000002001c008008000001008) else (if i < 307 then 0x40010008006005002000800400301e40a else 0x10008014003004000800400a00180200a)) else (if i < 310 then (if i < 309 then 0x38008008007003801c004004003801c07 else 0x5003802400a004002801c012005002012) else (if i < 311 then 0x3d802801000a03d0040014008005003810 else 0x300200120020030018010009001001809))) else (if i < 316 then (if i < 314 then (if i < 313 then 0x1801800e009002800c00c007004801409 else 0x20018000008001001000c000004000808) else (if i < 315 then 0x50014008004002002800a00400200100a else 0x30030010008003001801800800400180c)) else (if i < 318 then (if i < 317 then 0x8001c01007d00801f000e008008004010 else 0x4003000c00a002802001800600500140c) else (if i < 319 then 0x5000c018006004002800600c00300200c else 0x801f800c0080040040020006004002010)))))
def tailGroup10 (i : ℕ) : ℕ := (if i < 336 then (if i < 328 then (if i < 324 then (if i < 322 then (if i < 321 then 0x2001c016004004801000e00b00200240b else 0x78024022007004803c012011003802411) else (if i < 323 then 0xb804401e07f007805c02200f00c803c19 else 0x4802c0220090068024016011004803411)) else (if i < 326 then (if i < 325 then 0x4802401a00e006802401200d00700340e else 0xa803402200d007805401a011006803c15) else (if i < 327 then 0x7806401e015008803c03200f00a804419 else 0x4002c01a011007802001600d008803c11))) else (if i < 332 then (if i < 330 then (if i < 329 then 0x5803402400b005802c01a012005802c12 else 0x5802c00e00c004802c01600700600240c) else (if i < 331 then 0x38024014007002001c01200a00380100a else 0x2801c016007002801400e00b00380140b)) else (if i < 334 then (if i < 333 then 0x5803400a006002802c01a00500300140d else 0x5801c00e005004802c00e00700282000b) else (if i < 335 then 0x7802c01a00f005803c01600d007802c0f else 0x5804c01600f007802c10200b007803c13)))) else (if i < 344 then (if i < 340 then (if i < 338 then (if i < 337 then 0x10020018008003000801000c00400180c else 0x5001800e002003802800c007001001c0a) else (if i < 339 then 0x2801c01a082002001400e00d00580100d else 0x2002400c0040020010012006002001009)) else (if i < 342 then (if i < 341 then 0x7804401800f007803c02200c007803c11 else 0x28014016008005801400a00b004002c0b) else (if i < 343 then 0x7801c01200a004803c00e00900500240f else 0x5802401a00f005802c012083007802c0f))) else (if i < 348 then (if i < 346 then (if i < 345 then 0x3803c01e00b008001c01e00f005804010 else 0x3803c00a009005801c108005004802c0f) else (if i < 347 then 0x6802800e008004003401400700400200d else 0x70038028018008003801c01400c004018)) else (if i < 350 then (if i < 349 then 0x7002001800e007003801000c00700380e else 0x9003401000c006004801a008006003012) else (if i < 351 then 0x8002001000a0060040010008005003010 else 0xa003001800e008005001800c007004014)))))
def tailGroup11 (i : ℕ) : ℕ := (if i < 368 then (if i < 360 then (if i < 356 then (if i < 354 then (if i < 353 then 0x5001000e00d005002800800700680280d else 0x7003001400e007803801800a007003c0f) else (if i < 355 then 0x5003801000a042802801c00800500300e else 0x40038012008004002001c00900400200e)) else (if i < 358 then (if i < 357 then 0x3002010c00a002001801000e00500100e else 0x6001c012007003003000e00900380180c) else (if i < 359 then 0x1801401200a005000c00a00900500280a else 0x480480240120070024024012009003812))) else (if i < 364 then (if i < 362 then (if i < 361 then 0x5802c01c012008002c01600e009004012 else 0x5803801c010007002c01c00e008003810) else (if i < 363 then 0x6003802c012008003001c016009004016 else 0x6004801200e0080030024009007004012)) else (if i < 366 then (if i < 365 then 0x6004c01800e006003002600c007003013 else 0x1002001000b002800801000800580140b) else (if i < 367 then 0x4002000c0060030020010006003001808 else 0x40018018008005002000c00c004021c0c)))) else (if i < 376 then (if i < 372 then (if i < 370 then (if i < 369 then 0x6001800c00e003803000c006007001c0e else 0x60034018008005003001a00c00400280d) else (if i < 371 then 0x1800c00e009004800c006007004802409 else 0x600300200110080030018010044004011)) else (if i < 374 then (if i < 373 then 0x58020010007001802c010008003800c0b else 0x4022400c004002802001800600200140c) else (if i < 375 then 0x5001000a007002802800800500380140a else 0x5004801c00c005002802400e006002812))) else (if i < 380 then (if i < 378 then (if i < 377 then 0x8004002401a00b004002001200d00581a else 0x8003402000a008004001a010005004010) else (if i < 379 then 0x5004001800e006002802000c045003010 else 0x80028014006005804001400a003002c10)) else (if i < 382 then (if i < 381 then 0x4001800c08b005002000c006008002810 else 0x3002001200b004801801000900580240b) else (if i < 383 then 0x400400220100060020020011008003011 else 0x6805c02200f009803402e011007804c17)))))
def tailGroup12 (i : ℕ) : ℕ := (if i < 400 then (if i < 392 then (if i < 388 then (if i < 386 then (if i < 385 then 0x4802000a0050058024010005002802c0b else 0x9803401600f005804c01a00b007802c13) else (if i < 387 then 0x8806c02201300b8044036011009805c1b else 0x5803401a011006802c01a00d008803411)) else (if i < 390 then (if i < 389 then 0x8802c01800b003804401600c005801c11 else 0x3803c012007005801c01e009003802c0f) else (if i < 391 then 0x48030006009003002401800300480180c else 0x6803401600e004803401a00b00700240e))) else (if i < 396 then (if i < 394 then (if i < 393 then 0x3801c00c003001801c00e006001800c07 else 0x3802401200d005801c01200900682300d) else (if i < 395 then 0x3803c01a007004001c01e00d00380200f else 0x60024008009004003001200400480200c)) else (if i < 398 then (if i < 397 then 0x68014012007003023400a00900380180d else 0x5801800c005004002c00c00600280200b) else (if i < 399 then 0x5804402200d047002c022011006804812 else 0x5003c01a00d006802801e00d00680340f)))) else (if i < 408 then (if i < 404 then (if i < 402 then (if i < 401 then 0x680280220130078034014011009803c13 else 0x4802401a011008802401200d008804411) else (if i < 403 then 0x9004803001200a0048024018009005018 else 0x7803c02601300b803c01e013009805c17)) else (if i < 406 then (if i < 405 then 0x9803402e00f009804c01a017007804c17 else 0x9003802400e00b004801c012007005816) else (if i < 407 then 0x9003802401200b004801c012009005816 else 0x700200200060078038010010003003c10))) else (if i < 412 then (if i < 410 then (if i < 409 then 0x7003801c00a006003801c00e00500300e else 0x47802001000c004002001000800600200c) else (if i < 411 then 0x6002801800b006003001400c00580300c else 0x50040018091009002802000c009024012)) else (if i < 414 then (if i < 413 then 0x40038014009006802001c00a00480340e else 0x4803401e009005002401a09200480280f) else (if i < 415 then 0x28030010008004001401800800400200c else 0x900500200120070048126010009003814)))))
def tailGroup13 (i : ℕ) : ℕ := (if i < 432 then (if i < 424 then (if i < 420 then (if i < 418 then (if i < 417 then 0x7025401800d005025002000c006802810 else 0x4b803c01400a04b003801e00a00500380f) else (if i < 419 then 0x8004801c012005004002400e009002812 else 0x9002813400e04c804801400e04c003812)) else (if i < 422 then (if i < 421 then 0x4002001000e005002001000800700280e else 0x4002001800c008002001000c006004010) else (if i < 423 then 0x60028012008005003001400900400280c else 0x600240200090060030012010004803010))) else (if i < 428 then (if i < 426 then (if i < 425 then 0x6002401c009008803001200e004804411 else 0x4d803401200d008804c01a009006804413) else (if i < 427 then 0x8803802400a007004401c012005003812 else 0x9004801409d007027002400a007003812)) else (if i < 430 then (if i < 429 then 0x8002801c00e009004001400e007004812 else 0x9027c01c011007027802800e008803814) else (if i < 431 then 0x8003801c012007804001c00e009003c12 else 0x70038142012007003801c012050003812)))) else (if i < 440 then (if i < 436 then (if i < 434 then (if i < 433 then 0x4002801800a007002001400c00500380e else 0x60030018012007003001800c051003812) else (if i < 435 then 0x4802001000a0058024010008005002c0b else 0x6002001800c006003001000c00600300c)) else (if i < 438 then (if i < 437 then 0x9005801c010006004802c00e008003016 else 0x9003002c01200900480180a3009004816) else (if i < 439 then 0x6003002400e0068030018012007003412 else 0x8004001a00d006804002000d006803410))) else (if i < 444 then (if i < 442 then (if i < 441 then 0x3029000e003003801800c007001801c07 else 0x53803800c00c006802814c00605280340e) else (if i < 443 then 0x302a001800e005001801400c00700280e else 0x5002001400c004002815200a00600200c)) else (if i < 446 then (if i < 445 then 0x1801415400a001000c00a00700500080a else 0x2801c014006001001415600a00300080a) else (if i < 447 then 0x482b801800600382b40180ac003001c0c else 0x580018014010004003c00c00a057802010)))))
def tailGroup14 (i : ℕ) : ℕ := (if i < 464 then (if i < 456 then (if i < 452 then (if i < 450 then (if i < 449 then 0x3001801000a003801800c0b200502c40a else 0x5a001c012008059803000e00900400180c) else (if i < 451 then 0x782d4016009003003c01a00b00480180f else 0x50034016009002802801a00b00480140d)) else (if i < 454 then (if i < 453 then 0x480240120050058024012009002802c0b else 0x6803801a008004803401c00d00400240e) else (if i < 455 then 0x6005001400a009003002800a005004814 else 0x5003801400e008002801c00a007004010))) else (if i < 460 then (if i < 458 then (if i < 457 then 0x5003001000e05b802801800805b004812 else 0x4002801c01000400200140b8008002010) else (if i < 459 then 0x5801c01000a005002c00e00800502e40b else 0x5d002002000c0040030010010006002010)) else (if i < 462 then (if i < 461 then 0x4003802400a0060020176012005003012 else 0x3001401600e005001800a0bc00700280e) else (if i < 463 then 0x3802417a005003001c01200b00280180b else 0x5002401400a05f002801200a00500300c)))) else (if i < 472 then (if i < 468 then (if i < 466 then (if i < 465 then 0x700380140c1005030001c00a00502fc0e else 0x61003001c00a007004801800e005003812) else (if i < 467 then 0x5002801800a00480280140c300500240c else 0x5001801400e007002800c00a00703100e)) else (if i < 470 then (if i < 469 then 0x5002818e00c005802818c00a062802c0c else 0x6804401e015005803402200f00a802c15) else (if i < 471 then 0x88044016011064004402200b008805415 else 0x8805401a015008804419200d00a804415))) else (if i < 476 then (if i < 474 then (if i < 473 then 0x8804401a015008804402200d00a804415 else 0x80030018013008004001800c009804013) else (if i < 475 then 0x7804c01e00c006003c02600f006003013 else 0x8802c01a00b006004401600d005803011)) else (if i < 478 then (if i < 477 then 0x5802401a00b006802c01200d00580340d else 0x38328016007003801c00e00b003801c0b) else (if i < 479 then 0x5802801e00b005802c01400f005802c0f else 0x6804401e011005803419800f065802c11)))))
def tailGroup15 (i : ℕ) : ℕ := (if i < 496 then (if i < 488 then (if i < 484 then (if i < 482 then (if i < 481 then 0x4804402200d0078024022011006803c11 else 0x4801c01000d007002400e00800683340e) else (if i < 483 then 0x7002001000c004833801000800600240e else 0x3801c016007003801c00e00b003801c0b)) else (if i < 486 then (if i < 485 then 0x78034016007007003c01a00b00380380f else 0x780440220cf006803c022011009803413) else (if i < 487 then 0x6803402200d005803401a011006802c11 else 0x583440180d0004802c01a00c00780240f))) else (if i < 492 then (if i < 490 then (if i < 489 then 0x8803401200d06a00441a6009069003411 else 0x4835801200e006802401e00900703540f) else (if i < 491 then 0x3802c00e00f005801c016007007802c0f else 0x5801c01200b004002c00e00906b80200b)) else (if i < 494 then (if i < 493 then 0x4802c0120130088024016009009804413 else 0x5801c01c007006802c00e00e00380340e) else (if i < 495 then 0x5801c012009006802c00e00900480340d else 0x5802c02200b06c802c0160d8005803411)))) else (if i < 504 then (if i < 500 then (if i < 498 then (if i < 497 then 0x38020012007005001c01000900380280a else 0xa804402600d00a8054022013006805415) else (if i < 499 then 0x6d0030018010004004801800c008002012 else 0x7802c010008005803c016008004002c0f)) else (if i < 502 then (if i < 501 then 0x6802c0100110080034016008008804011 else 0x6e00401b600d0068044020013006803413) else (if i < 503 then 0x7837c01a011006803c0220de06e803411 else 0x6838801a00d07080341c000d006804411))) else (if i < 508 then (if i < 506 then (if i < 505 then 0x6003002000d0040030018010006802010 else 0x5803402200f005802c01a011007802c11) else (if i < 507 then 0x480240120080720024012009004038c0b else 0x4803401a013004802401a00d072802413)) else (if i < 510 then (if i < 509 then 0x483a81d200d004802401a0e807383980d else 0x4802c01600a07600241d600b00500240b) else (if i < 511 then 0x683b401200b0068034022009005803411 else 0x5002400c0090038028012006077001c0a)))))
def tailGroup16 (i : ℕ) : ℕ := (if i < 528 then (if i < 520 then (if i < 516 then (if i < 514 then (if i < 513 then 0x77802c00e007007802c016007003803c0f else 0x380241e400b008801c0120f100583c011) else (if i < 515 then 0x6803401e00900383cc01a00f004801c0f else 0x2803400800907a001401a00400480280d)) else (if i < 518 then (if i < 517 then 0x3001001000507a801800800800280280a else 0x6001c01c006007003000e00e00300380e) else (if i < 519 then 0x983d801e00b007804c01e00f005803c13 else 0x9802c02600f007804c0160f7007803c13))) else (if i < 524 then (if i < 522 then (if i < 521 then 0x7804c01e00f009803c1f200f00783e013 else 0x50024018009005802801200c004802c0c) else (if i < 523 then 0x4803c012009005802401e009004802c0f else 0x5802401a00a005802c01200d005002c0d)) else (if i < 526 then (if i < 525 then 0x480240220090068024012011004803411 else 0x6804401a00a005003402200d005002811) else (if i < 527 then 0xa002801400e00703e801400a007003814 else 0x5803c02200f009802c01e011007804c13)))) else (if i < 536 then (if i < 532 then (if i < 530 then (if i < 529 then 0x7804c02200f008003c026011007804013 else 0x5802c01200d007802c016009006803c0f) else (if i < 531 then 0x6803401e009008803401a00f004804411 else 0x2002000600600580101f6003003002c0b)) else (if i < 534 then (if i < 533 then 0x3002c006008003801801600307e001c0b else 0x5803000c00e005002c01800600700280e) else (if i < 535 then 0x3801000e00800403f4008007004002008 else 0x7f003c00e00d005802c01e007006802c0f))) else (if i < 540 then (if i < 538 then (if i < 537 then 0x80801c00a00f080002c00e00507f80340f else 0x2802c012102006801401600900480340d) else (if i < 539 then 0x6801c00e105004041000e10300680200d else 0x3802c00e009083801c01600708300200b)) else (if i < 542 then (if i < 541 then 0x84802c0120070840040016009003804411 else 0x4801c00e008004842c00e10a004002409) else (if i < 543 then 0x6802802000c0038034014010006001c10 else 0x3801401200b003801c00a009005801c0b)))))
def tailGroup17 (i : ℕ) : ℕ := (if i < 560 then (if i < 552 then (if i < 548 then (if i < 546 then (if i < 545 then 0x6803000a0090058034018005004802c0d else 0x280200100070030014010008003801808) else (if i < 547 then 0x48024016009007802401210d00484300f else 0x870024012009006802401200900480340d)) else (if i < 550 then (if i < 549 then 0x88003821e00b005804401c00f005802c11 else 0x9804401e111009804c02200f00a804c15) else (if i < 551 then 0x7802c01e010005844c016112008002c10 else 0x9803c22c00b08a804c22800f005803c13))) else (if i < 556 then (if i < 554 then (if i < 553 then 0x4801c01e011008002400e00f008804011 else 0x8804401600d009804402200b006845c13) else (if i < 555 then 0x70028014118005803801400a008002c10 else 0x4802c01c00f003002401600e00780180f)) else (if i < 558 then (if i < 557 then 0x3002401200d004801801200900680240d else 0x68034026017009803401a01308c804c17) else (if i < 559 then 0x9803c01a017008804c01e00d00b804417 else 0x6803c01a00c007003401e00d00600380f)))) else (if i < 568 then (if i < 564 then (if i < 562 then (if i < 561 then 0x6803c016009009803401e00b004804c13 else 0x5804401200b004802c022009005802411) else (if i < 563 then 0x5802423600d08d002c01200f006803c0f else 0x400440120090068020022009004803411)) else (if i < 566 then (if i < 565 then 0x7802c23c00908e803c23800b004802c0f else 0x58024016120005047c01200b00680280d) else (if i < 567 then 0x91003c01e00d005848401e00f006802c11 else 0x5802c01800b092802c24800c09180340d))) else (if i < 572 then (if i < 570 then (if i < 569 then 0x4802c01a00c002802401600d00600140d else 0x300240100050058018012008002802c0b) else (if i < 571 then 0x4002c018009093002001600c004802c0c else 0x4802401a127005802401200d007802c0f)) else (if i < 574 then (if i < 573 then 0x3003c00e00c005801801e007094002c0f else 0x304a400e00a003001801800700500180c) else (if i < 575 then 0x3803c01600b007801c01e00b00584a80f else 0x5802c25600a004802c01600d00500240d)))))
def tailGroup18 (i : ℕ) : ℕ := (if i < 592 then (if i < 584 then (if i < 580 then (if i < 578 then (if i < 577 then 0x6003801800a005003001c00c00500280e else 0x8003002801000804b0018014008004014) else (if i < 579 then 0x6004002812d008003002001400a004014 else 0xa004002001000a005002001000804b814)) else (if i < 582 then (if i < 581 then 0x6004002812f008003002001400a004014 else 0x8002801400a006004001400a005003010) else (if i < 583 then 0x5803c02a00b007802c01e130005803c15 else 0x70038016012005803801c00b009002c12))) else (if i < 588 then (if i < 586 then (if i < 585 then 0x6001c01600d007803000e00b006803c0f else 0x5803401c007004002c01a00e00380200e) else (if i < 587 then 0x5002800c007004002826200600380200a else 0x3002801c00a005001801400e00500280e)) else (if i < 590 then (if i < 589 then 0x40048014010004002002400a008002012 else 0x6802801c006006003401400e00300300e) else (if i < 591 then 0x5002801400c099802801400a099004010 else 0x40028010006006002001400800300300c)))) else (if i < 600 then (if i < 596 then (if i < 594 then (if i < 593 then 0x3001800e009004001800c007004802009 else 0x904d002801000a004802c014008005016) else (if i < 595 then 0x6004426c010006003002201009a803011 else 0x904e001800f00604dc02000c007803012)) else (if i < 598 then (if i < 597 then 0x6003802013b00604e801c139008003010 else 0x584f001e00b006002c02200f005803011) else (if i < 599 then 0x6004001400f003803002000a007801c10 else 0x5003800e00a005002801c00700500280e))) else (if i < 604 then (if i < 602 then (if i < 601 then 0x7802c01800b003803c01600c005801c0f else 0x8006002800e0090040030014007004818) else (if i < 603 then 0x7005002800e09e8038028014007006018 else 0x5002801200a007002801400900500380e)) else (if i < 606 then (if i < 605 then 0x60028014012006003001400a009003012 else 0x6004027e00a007003027c010005003810) else (if i < 607 then 0x5003800c00c006802801c00600600340e else 0x8002801c00c00a004001400e006005014)))))
def tailGroup19 (i : ℕ) : ℕ := (if i < 624 then (if i < 616 then (if i < 612 then (if i < 610 then (if i < 609 then 0x5003828200c005802828000c006002c0e else 0x80038024010006004001c142008003012) else (if i < 611 then 0x8003028a00c005004028800c0a1802810 else 0x90028018010007051801400c008003812)) else (if i < 614 then (if i < 613 then 0x5003429200c0a4002801a00e0a380300e else 0xa5002c00e0080038034016007004001c0d) else (if i < 615 then 0x38020018006006801c01000c003052c0d else 0x6003801800a005803001c00c005002c0e))) else (if i < 620 then (if i < 618 then (if i < 617 then 0x5004801c00a005002802400e005002812 else 0x5002801600d006002801400b00680300d) else (if i < 619 then 0x8004001801200a004002000c009005014 else 0x8004802200a0080040024011005004012)) else (if i < 622 then (if i < 621 then 0x4003829e0080a7002029a00c0a600200e else 0x400242a2008005002001200a0a800280a) else (if i < 623 then 0x4002001200c005002001015300605480c else 0x600282aa00c0040030014154006002012)))) else (if i < 632 then (if i < 628 then (if i < 626 then (if i < 625 then 0x2801000600900380140080030ab001c09 else 0x1801001000c004800c008008006055c0c) else (if i < 627 then 0x280240100080048014012158004002409 else 0x6056400c00a007003001400600500380e)) else (if i < 630 then (if i < 629 then 0xad0020018006007003001000c00300380e else 0x60018014008008057000c00a004056c10) else (if i < 631 then 0x5001800e009005002800c00700480280a else 0x5003801400e006002801c00a00700300e))) else (if i < 636 then (if i < 634 then (if i < 633 then 0x4803401800c005002401a15d00600280d else 0x8003001000c0af0040018008006004010) else (if i < 635 then 0x6001c01400c005803000e00a006002c0c else 0x3003801a00c008001801c00d006004010)) else (if i < 638 then (if i < 637 then 0x8804c02200d0058044026011006802c13 else 0x7802c01a00d006003c01600d00680300f) else (if i < 639 then 0x8802c01a00b005804401600d005802c11 else 0x5803c016013005802c01e00b009802c13)))))
def tailGroup20 (i : ℕ) : ℕ := (if i < 656 then (if i < 648 then (if i < 644 then (if i < 642 then (if i < 641 then 0x5803001a008007002c01800d00400380e else 0x7002401400d005803801200a0af802c0e) else (if i < 643 then 0x8802402200d0058044012160006802c11 else 0x88054026019007804402a01300c803c19)) else (if i < 646 then (if i < 645 then 0x780542c2015007803c02a01900a803c19 else 0x8004802801100a0040024014008805014) else (if i < 647 then 0x9803c02a011009804c01e015008804c15 else 0x58014010005003002c00a00800280180b))) else (if i < 652 then (if i < 650 then (if i < 649 then 0x7804402601000b803c022013008005c17 else 0x8004402000d0068040022010006803411) else (if i < 651 then 0x3003801200b002801801c00900580140e else 0x5801c01a009005802c00e00d004802c0d)) else (if i < 654 then (if i < 653 then 0x5804c016011006802c02600b008803413 else 0x6804801c015005803402400e00a802c15) else (if i < 655 then 0x5803401a009004802c01a00d00480240d else 0x5804801e00f006002c02400f007803012)))) else (if i < 664 then (if i < 660 then (if i < 658 then (if i < 657 then 0x70038018009008803801c00c004858811 else 0x9802c01a00d007804c01600d006803c13) else (if i < 659 then 0xb1803801e00f005804c01c00f007802c13 else 0x5803401600f009802c01a00b007804c13)) else (if i < 662 then (if i < 661 then 0x3803401e009006801c01a00f00480340f else 0x6802c02000d0038034016010006801c10) else (if i < 663 then 0x9003401e009005004801a00f004802812 else 0x7803c02e00f00a803c01e017007805417))) else (if i < 668 then (if i < 666 then (if i < 665 then 0x6803c02200f007803401e011007803c11 else 0x8803c026017007804401e01300b803c17) else (if i < 667 then 0x7803c016011006803c01e00b008803411 else 0xa803c01e017007805401e00f00b803c17)) else (if i < 670 then (if i < 669 then 0x9003c01e01100b004801e00f008805816 else 0x68590024012008003402a012009004015) else (if i < 671 then 0x98040018016009804c02000c00b004c16 else 0x38044016009006801c02200b004803411)))))
def tailGroup21 (i : ℕ) : ℕ := (if i < 688 then (if i < 680 then (if i < 676 then (if i < 674 then (if i < 673 then 0xc805802c010008859402c016008004419 else 0xa804402e0110098054022017008804c17) else (if i < 675 then 0x48038016011006002401c00b008803011 else 0x8802c0121670068598016009009003412)) else (if i < 678 then (if i < 677 then 0x4803c016008004802401e00b00400240f else 0x78024016009007803c01200b004803c0f) else (if i < 679 then 0x6802800e006004003401400700300200d else 0x60028016009004003001400b00480200c))) else (if i < 684 then (if i < 682 then (if i < 681 then 0x70028014007004003801400a00380200e else 0x6803c00e00b0b4003401e00700580300f) else (if i < 683 then 0x385a4016009004801c01400b00480240b else 0x3802c02000d007801c016010006803c10)) else (if i < 686 then (if i < 685 then 0x6803c01616c00785ac01e16a005803c0f else 0xb7005401a00b006804c2da00d005803415) else (if i < 687 then 0xa003c01c00b005805001e00e005802c14 else 0x380142de008004001c00a00c00400200c)))) else (if i < 696 then (if i < 692 then (if i < 690 then (if i < 689 then 0x30034010005005001801a00800280280d else 0x28014016008004801400a00b00400240b) else (if i < 691 then 0x4802800e170002002401400700500100a else 0x2002c01a172003001001617100480180d)) else (if i < 694 then (if i < 693 then 0x5002402200c0068028012011006003411 else 0x4801802000b006002400c010005803010) else (if i < 695 then 0x6803002600c0060034018013006003013 else 0x6804401801300780342e600c009803c13))) else (if i < 700 then (if i < 698 then (if i < 697 then 0x7803401200d006803c01a00900680340f else 0x4802801600a006002401400b00500300c) else (if i < 699 then 0x6004c01e00c006803002600f006003413 else 0x9003c018010006004801e00c008003012)) else (if i < 702 then (if i < 701 then 0x7003801600c009003801c00b006004812 else 0x4802401200a0088024012009005004411) else (if i < 703 then 0x4803801e00d00480242e800f00680240f else 0x4803c01400b0bb00242ea00a005803c0f)))))
def tailGroup22 (i : ℕ) : ℕ := (if i < 720 then (if i < 712 then (if i < 708 then (if i < 706 then (if i < 705 then 0x4802c01e008004802401600f00400240f else 0x9804c02200d008804c026011006804413) else (if i < 707 then 0x8802401200e0050044012009007002811 else 0x7801c01a009004803c00e00d00480240f)) else (if i < 710 then (if i < 709 then 0x8004401200b00785dc022009005803c11 else 0xbc802801000f0bc0034014008007803c0f) else (if i < 711 then 0x4802c01a007004802401600d00380240d else 0x5802000e00e005802c010007007002c0e))) else (if i < 716 then (if i < 714 then (if i < 713 then 0xa85e801e015008005403000f00a804018 else 0xa006802001200b005003401000900581a) else (if i < 715 then 0x7002801800a008003801400c005004010 else 0x900400240120090048020012009004812)) else (if i < 718 then (if i < 717 then 0xa004802000e0090050024010007004814 else 0x500100080050038028008004002801c0a) else (if i < 719 then 0x9003801e01000b004801c00f008005816 else 0x7805802000c007803c02c010006003c16)))) else (if i < 728 then (if i < 724 then (if i < 722 then (if i < 721 then 0x6804401e011005803402200f008802c11 else 0x2802801a008004001401400d00400200d) else (if i < 723 then 0x60028010006005003001400800300280c else 0x6005002200a0068030028011005003414)) else (if i < 726 then (if i < 725 then 0x500280200120060028014010009003012 else 0xbe004801a00c00700482f600d006003812) else (if i < 727 then 0x6004801800a007003002400c005003812 else 0x50038018012005002801c00c009002812))) else (if i < 732 then (if i < 730 then (if i < 729 then 0x5003802200b007002801c011005803811 else 0x6002801c00c004003001400e00600200e) else (if i < 731 then 0x6802001a010005803401000d0be802c10 else 0x7001801000c006003800c00800600300e)) else (if i < 734 then (if i < 733 then 0x7803001800a003003c01800c00500180f else 0x88020018009007004401000c004803811) else (if i < 735 then 0x5003802000e006002801c010007003010 else 0x7003801c01400b003801c00e00a005816)))))
def tailGroup23 (i : ℕ) : ℕ := (if i < 752 then (if i < 744 then (if i < 740 then (if i < 738 then (if i < 737 then 0x88040030015007004402001800a803818 else 0x7005002c00e0070038028016007003816) else (if i < 739 then 0x7004802000c0070038024010006003812 else 0x8005801c00e009004002c00e007004816)) else (if i < 742 then (if i < 741 then 0x8005801c00e007004002c00e007003816 else 0x8803002217e007804401801100a003c14) else (if i < 743 then 0x9005401e012006004802a00f009003015 else 0x8803001e011006004401800f008803011))) else (if i < 748 then (if i < 746 then (if i < 745 then 0x400240100100040020012008008002010 else 0x4004001a008004802002000d004002410) else (if i < 747 then 0x70020016008006003801000b00400300e else 0x9004002000c0070048020010006003812)) else (if i < 750 then (if i < 749 then 0x7002001817f006003801000c00680300e else 0x40600014010007002001e00a008003810) else (if i < 751 then 0x4001c014008007002000e00a00400380e else 0x500240100080038028012008004001c0a)))) else (if i < 760 then (if i < 756 then (if i < 754 then (if i < 753 then 0x48020014182007002401000a008060410 else 0x3861001c009007001c01800e004860c0e) else (if i < 755 then 0xc2803400e00a003003401a00700500180d else 0xc30030024010008004c018012008004013)) else (if i < 758 then (if i < 757 then 0x8002401200b0050040012009005802810 else 0x6005031000e005803030e010007002c14) else (if i < 759 then 0x8803c01c00b005804401e00e005802c11 else 0x9003001600b005804801800b005802c12))) else (if i < 764 then (if i < 762 then (if i < 761 then 0x7002c016012006003801600b009003012 else 0x9003801800c006004801c00c006003012) else (if i < 763 then 0x6802c01c009004803401600e00480240e else 0x5003401600d008802801a00b006804411)) else (if i < 766 then (if i < 765 then 0x70060024014008003803001200a004018 else 0x8004802000c0080040024010006004012) else (if i < 767 then 0x800600200100080040030010008004018 else 0xb004c01c013008862402600e009804416)))))
def tailGroup24 (i : ℕ) : ℕ := (if i < 784 then (if i < 776 then (if i < 772 then (if i < 770 then (if i < 769 then 0x8805c02800d00a004402e014006805017 else 0x4003001c012005002001800e009002812) else (if i < 771 then 0x6003801c008004003001c00e00400200e else 0x4004001c00e005002002000e007002810)) else (if i < 774 then (if i < 773 then 0x5004001600e005002802000b007002810 else 0x8003802c010008004001c016008004016) else (if i < 775 then 0x5802001e00b004802c01000f00580240f else 0x6803001200b0038034018009005801c0d))) else (if i < 780 then (if i < 778 then (if i < 777 then 0x5004401a007006002802200d003803011 else 0x8003002000a0050040018010005002810) else (if i < 779 then 0x6062c02400a007003002618a005003813 else 0x5003001a00f004802801800d00780240f)) else (if i < 782 then (if i < 781 then 0x48030014010004802401800a008002410 else 0x700200120070038038010009003801c0e) else (if i < 783 then 0x5802800e00c005063001400700600280c else 0x3803031e00c008001c31c00e0c6804010)))) else (if i < 792 then (if i < 788 then (if i < 786 then (if i < 785 then 0x7002001a0100060038010190008003010 else 0x7001800e006005803800c007003002c0e) else (if i < 787 then 0x40644012006004802001a00900300240d else 0x30030014006004801801800a00300240c)) else (if i < 790 then (if i < 789 then 0x4001c02000c007002000e010006003810 else 0xc9003801c010006005001c00e008003014) else (if i < 791 then 0x6003c018010006003001e00c008003010 else 0x5864c014008002802c01600a00400140b))) else (if i < 796 then (if i < 794 then (if i < 793 then 0x6002800a00e003803032a0050ca001c0e else 0x3002400e0060030018012007003001809) else (if i < 795 then 0x60038018008005003001c00c00400280e else 0x6003001c014009003001800e00a004814)) else (if i < 798 then (if i < 797 then 0x7003c01801300b003801e00c009805816 else 0x98040018010006804c02000c008003413) else (if i < 799 then 0x7802801e00d0cb003c01400f006804812 else 0x7004001800c00a003802000c006005014)))))
def tailGroup25 (i : ℕ) : ℕ := (if i < 816 then (if i < 808 then (if i < 804 then (if i < 802 then (if i < 801 then 0xa003802000c006005001c010006003014 else 0x7804001800f008003c02000c007804010) else (if i < 803 then 0x90044020014007004802201000a003814 else 0x7803000e00a003003c01800700500180f)) else (if i < 806 then (if i < 805 then 0xb804432e010009005c02201a00800481a else 0x7005001a00d006003802800d006803014) else (if i < 807 then 0x7003401819800a003801a00c009005014 else 0x60020014010005003001000a008002810))) else (if i < 812 then (if i < 810 then (if i < 809 then 0x5004001400c007002802000a006003810 else 0x5002c02019a0060028016199008003010) else (if i < 811 then 0x4002802000e0050020014010007002810 else 0x9002801600a007804801400b005003c12)) else (if i < 814 then (if i < 813 then 0x6002001400e005003001000a00700280e else 0x4803c018008006002401e00c00400300f) else (if i < 815 then 0xce002433600b0030038012010005801810 else 0x4004002200a0060020020011005003011)))) else (if i < 824 then (if i < 820 then (if i < 818 then (if i < 817 then 0x8004402600d0068040022013006803413 else 0x6804001c00d006803402000e006803410) else (if i < 819 then 0x7803401e00b009803c01a00f005804c13 else 0x9003033a00a0050048018011005002812)) else (if i < 822 then (if i < 821 then 0x5002801000a0058028014008005002c0b else 0x6804c01200f0058034026009007802c13) else (if i < 823 then 0x7804c02201900a803c02601100c805419 else 0x98034022011007804c01a011008803c13))) else (if i < 828 then (if i < 826 then (if i < 825 then 0x88044022019008804402201100c804419 else 0xa005033c00f0070050028017007803817) else (if i < 827 then 0x9005402a00e007004802a015007003815 else 0x4002001600e006802001000b00700340e)) else (if i < 830 then (if i < 829 then 0x70024016007005803801200b003802c0e else 0x3803401e005005801c01a19f002802c0f) else (if i < 831 then 0x8804402800b0070044022014005803814 else 0x8004002600b00700400201a0005803813)))))
def tailGroup26 (i : ℕ) : ℕ := (if i < 848 then (if i < 840 then (if i < 836 then (if i < 834 then (if i < 833 then 0x7802401a00d005803c01200d006802c0f else 0x8005001e00d00b804002800f006805c17) else (if i < 835 then 0x6803402600d00a803401a013006805415 else 0x7803402a011006803c01a015008803415)) else (if i < 838 then (if i < 837 then 0x7803402a00d006803c01a015006803415 else 0x8002000e00d0058040010007006802c10) else (if i < 839 then 0xc006c026012008806034201300900441b else 0x7004401e00d00a803802200f006805415))) else (if i < 844 then (if i < 842 then (if i < 841 then 0x78038016015007003c01c00b00a803815 else 0x4802401a011005802401200d008802c11) else (if i < 843 then 0x5802402600c008002c012013006004013 else 0x4804401600b007802402200b005803c11)) else (if i < 846 then (if i < 845 then 0x4804401a00b005802402200d005802c11 else 0x6068c0161a2006803002200b008803411) else (if i < 847 then 0x5802c012011006802c016009008803411 else 0x8002401400d006804001200a006803410)))) else (if i < 856 then (if i < 852 then (if i < 850 then (if i < 849 then 0x6802c016009003803401600b004801c0d else 0x6004400e00a0060030348007005003011) else (if i < 851 then 0x7003002001000a0038018010008005014 else 0x8803c01200f005804401e009007802c11)) else (if i < 854 then (if i < 853 then 0x58034018007005802c01a1a5003802c0d else 0x4801c01e1a6006802400e00f00700340f) else (if i < 855 then 0x4801c010006006802400e1a700300340d else 0x4003c02200d00480203520110d4002411))) else (if i < 860 then (if i < 858 then (if i < 857 then 0xd50024018005003003001200c00280180c else 0x680180101ac006803400c00800586ac0d) else (if i < 859 then 0x3801c01e008006001c00e00f00400300f else 0x5001c01200a005002800e00900500280a)) else (if i < 862 then (if i < 861 then 0x6801c00e00b005003400e00700580280d else 0x7804402a00f006803c022015007803415) else (if i < 863 then 0xd6803c01a00f008804801e00d007804412 else 0x48030018010005002401800c008002810)))))
def tailGroup27 (i : ℕ) : ℕ := (if i < 880 then (if i < 872 then (if i < 868 then (if i < 866 then (if i < 865 then 0x6803001c00a004003401800e00500200e else 0x78028010009004003c01400800480200f) else (if i < 867 then 0x5804401600d005802c02200b006802c11 else 0xa002c01a1af00786b801600d009803c14)) else (if i < 870 then (if i < 869 then 0x6804001600e005003402000b007002810 else 0x6804401400b005003402200a005802811) else (if i < 871 then 0x9003802200b007004801c011005803812 else 0x986c001600d005804c02400b006802c13))) else (if i < 876 then (if i < 874 then (if i < 873 then 0x8004002400a0060040020012005003012 else 0x9003802800c006004801c014006003014) else (if i < 875 then 0xc80500241b1009806402801200e004c1c else 0x7803402a011008003c01a015008804015)) else (if i < 878 then (if i < 877 then 0x706cc02e00f00b803802e1b2007805c17 else 0x78030026011007803c018013008803c13) else (if i < 879 then 0x9803c01e013007804c01e00f009803c13 else 0x5804401600f006002c02200b007803011)))) else (if i < 888 then (if i < 884 then (if i < 882 then (if i < 881 then 0x6803836a0160da003401c01600b005816 else 0xa0038020013007805001c010009803c14) else (if i < 883 then 0x7004001600e009003802000b007004812 else 0x6002801c010005803001400e0db002c10)) else (if i < 886 then (if i < 885 then 0x5005002001200800280280100db804014 else 0xdd06e401800e00700480201b8007003812) else (if i < 887 then 0xde803c01c00f007003037800e0dd80380f else 0x8070802000e0e087000241bf00706f814))) else (if i < 892 then (if i < 890 then (if i < 889 then 0xe280403880120e18030020010009003812 else 0x700483860100e4003838e00e0e3004c13) else (if i < 891 then 0x7073839a1cc00900383961ca0e4804814 else 0x5874801400e00787443a000a0e7803c12)) else (if i < 894 then (if i < 893 then 0x3803001c00a006001c01800e00500300e else 0x7005801c1d400b003802c00e00b074c16) else (if i < 895 then 0x7003402600f00a003801a013007805014 else 0x680540241d600a003402a1d500a005015)))))
def tailGroup28 (i : ℕ) : ℕ := (if i < 912 then (if i < 904 then (if i < 900 then (if i < 898 then (if i < 897 then 0x60038024010009003001c012008004812 else 0x5003802000b005002801c010005802810) else (if i < 899 then 0xed001c3b20090ec00303ae00e00480380e else 0x58770018008005002c01400c004076c0c)) else (if i < 902 then (if i < 901 then 0x600403c000c0ef80303bc00c0ee802810 else 0x4802c01a0060f0802401600d003003c0f) else (if i < 903 then 0x4001801a1e3005802000c1e2006802c0d else 0x9006002601600a004803001300b005018))) else (if i < 908 then (if i < 906 then (if i < 905 then 0x9004801c011007004802400e0f2003812 else 0x7004802800f00700380241e5007803814) else (if i < 907 then 0x9805802800e00b004c02c014007005816 else 0x700403cc00c0080038020014006004014)) else (if i < 910 then (if i < 909 then 0x800283d61ea0f487a00141e7008002c12 else 0xf6803c3d800a006002c01e00e00500300f) else (if i < 911 then 0x907cc3e41f100507c00181ef0f7002812 else 0x7804002c01100a803c020016008805416)))) else (if i < 920 then (if i < 916 then (if i < 914 then (if i < 913 then 0x90058018012008004802c00c009004016 else 0x9804801a00e007804c02400d007003c13) else (if i < 915 then 0x6803402a01500a803401a1f500a87d015 else 0x6804402201300a0034022011009805014)) else (if i < 918 then (if i < 917 then 0x6803401e011005003401a00f008802811 else 0x68038022013009003401c011009804813) else (if i < 919 then 0xa805402a00d00a87dc02a01500687d815 else 0x8804c0280160fd00443f20140fc004416))) else (if i < 924 then (if i < 922 then (if i < 921 then 0xff004c3fa00d0fe00443f600f006802c13 else 0x4802801a00b007802401400d005803c0f) else (if i < 923 then 0x9802c01e00d00887fc01600f006804413 else 0x101003840200d006802c40000e00680340e)) else (if i < 926 then (if i < 925 then 0x6802c01e009005003401620300480280f else 0x104003440e013103003c01a205102003c13) else (if i < 927 then 0x7882802200f0088824016011007804411 else 0x6803802200f105803401c011007804c13)))))
def tailGroup29 (i : ℕ) : ℕ := (if i < 944 then (if i < 936 then (if i < 932 then (if i < 930 then (if i < 929 then 0x107803441c00f004802841a011106002411 else 0x9004402a0170098048022015108004c17) else (if i < 931 then 0x8803401e213009004401a212008884412 else 0x88034026216008885401a214009004413)) else (if i < 934 then (if i < 933 then 0x680440200110068034022217008803411 else 0x9804c01a00e00a804c02600d007086015) else (if i < 935 then 0x10e803443800f10d886843200b007803c13 else 0x8888401e009005088001e21f004887811))) else (if i < 940 then (if i < 938 then (if i < 937 then 0x4803401a00d004802401a00d00680240d else 0x5803c01e009006802c01e00f00480340f) else (if i < 939 then 0x6888c01200e0058888014009007002c0e else 0x4803402000d007802401a010006803c10)) else (if i < 942 then (if i < 941 then 0x68040014224006003402000a008003010 else 0x58044022015007802c02201100a803c15) else (if i < 943 then 0x1138054016013009804c44c00b112804c15 else 0x6802c45000b008003401600c005804010)))) else (if i < 952 then (if i < 948 then (if i < 946 then (if i < 945 then 0x5802c01000f006802c01600800780340f else 0x688ac01e01100988a8022229008804c13) else (if i < 947 then 0x7803c45a012116003c452014009004414 else 0x7804c026013009803c45e013117004c13)) else (if i < 950 then (if i < 949 then 0x6002c020231007803001601000988c013 else 0x7004001e01400a803802000f00a005415) else (if i < 951 then 0x4002801a00f003802001400d007801c0f else 0x1198024018007119002c01200c003802c0c))) else (if i < 956 then (if i < 954 then (if i < 953 then 0x38030012234006001c01800900700300e else 0x11c003c46e008005003446c00f11a80280f) else (if i < 955 then 0x688f001623b006803401a23a00888e411 else 0x5003802000c003802801c23d006001c10)) else (if i < 958 then (if i < 957 then 0x78044022011006803c022011008803411 else 0x120802c48000711f803c47c00800380340f) else (if i < 959 then 0x6803c026242007803401e013006803c13 else 0x123003c48a011122004c01e010121805415)))))
def tailGroup30 (i : ℕ) : ℕ := (if i < 976 then (if i < 968 then (if i < 964 then (if i < 962 then (if i < 961 then 0x6803c01800b008803401e00c005891c11 else 0x98034016011007892001a00b008803c13) else (if i < 963 then 0x125802c01e010125003401600f124803c10 else 0x58044026013007802c022013009803c13)) else (if i < 966 then (if i < 965 then 0xb805c01e00f126805c49800f007805c17 else 0xb004401c01300a805802200e127005416) else (if i < 967 then 0x58948022251006002c022250127803013 else 0x12b00344aa00f00580344a8013129802c13))) else (if i < 972 then (if i < 970 then (if i < 969 then 0x7802c010007006803c016008003895c0f else 0x8896801800b0058044026259005896013) else (if i < 971 then 0x12e003c01a00b00580304b600d005802c0f else 0x9803c01600d12f004c4ba00b006803413)) else (if i < 974 then (if i < 973 then 0xa003c02800c009005001e014006004814 else 0x60040018009007003002000c004803810) else (if i < 975 then 0x6004801a011008003002400d008897c12 else 0x131803002801400a0988018014130898014)))) else (if i < 984 then (if i < 980 then (if i < 978 then (if i < 977 then 0x800544cc01000980404ca012132004c15 else 0x5804001200e004002c020009007002010) else (if i < 979 then 0x6899c01000a006803401e00800500340f else 0x40034016011004002001a00b134002011)) else (if i < 982 then (if i < 981 then 0x809a801c269008004001c00e006004010 else 0x8003001c00d009004001800e00689ac12) else (if i < 983 then 0x809bc01c26e00409b401226c006002010 else 0x139804402c01013900504e2270008004816))) else (if i < 988 then (if i < 986 then (if i < 985 then 0x7004002000c13b89d802027500609d011 else 0xc0040030279008006002027800c004018) else (if i < 987 then 0xb803c02c012008005c01e016009004017 else 0x909f001827b00509e802000c009002812)) else (if i < 990 then (if i < 989 then 0x7004001c00a006003802000e005003010 else 0x6002001400913e803001000a00480380e) else (if i < 991 then 0x6004801a01200a003002400d00909f814 else 0x1418a0801800e140803850000c13f804012)))))
def tailGroup31 (i : ℕ) : ℕ := (if i < 1008 then (if i < 1000 then (if i < 996 then (if i < 994 then (if i < 993 then 0x8002401c00c004004001200e006002010 else 0x680380182850060a1001c00c008003010) else (if i < 995 then 0x143804850c01000a004802400e132005014 else 0x7003402200c0060038510011006003011)) else (if i < 998 then (if i < 997 then 0x8003002828a00a004001801400a0a2414 else 0x4003001800f006002001800c00780300f) else (if i < 999 then 0x50a3801c28d0070a3002400e0060a2c12 else 0x148003451e00a004003001a00c00500200d))) else (if i < 1004 then (if i < 1002 then (if i < 1001 then 0x70a500102930048a480200080080a4410 else 0x800300242970060a580180120068a5412) else (if i < 1003 then 0xa0028532010007005001400e14c003814 else 0x8002c01c0090070a6801600e004803810)) else (if i < 1006 then (if i < 1005 then 0x600280120110078030014009008803c11 else 0x4803001200e0078024018009007003c0f) else (if i < 1007 then 0x5804c02201500a802c02601100a8a6c15 else 0x14f003c02a01314e804c538015009804415)))) else (if i < 1016 then (if i < 1012 then (if i < 1010 then (if i < 1009 then 0x7804801a29f006803c02400d007003412 else 0x6803801e00b005803454000f005802c0f) else (if i < 1011 then 0xa803401e00b150805401a00f005804415 else 0x88a8c0322a2008804403201900c804419)) else (if i < 1014 then (if i < 1013 then 0xc003c022010009806001e011008004c18 else 0xa005002c01600d8050028016152006c1b) else (if i < 1015 then 0xb004803401400c005802401a00a00601a else 0xa805402a011009805402a015008804c15))) else (if i < 1020 then (if i < 1018 then (if i < 1017 then 0xa804c02a01300d00540262a500980681a else 0xa804c02a01700c805402601500b806419) else (if i < 1019 then 0x6804401e00d008803402200f006804411 else 0x153003801a00f005802c01c00d007802c0f)) else (if i < 1022 then (if i < 1021 then 0x8004402600d0088040022013006804413 else 0x78034022010008803c01a011008004411) else (if i < 1023 then 0x680580202a800b803402c01000b8a9c17 else 0x7004c01e00e009003802600f007004813)))))
def tailGroup32 (i : ℕ) : ℕ := (if i < 1040 then (if i < 1032 then (if i < 1028 then (if i < 1026 then (if i < 1025 then 0x7004802600e0078038024013007003c13 else 0x6003c01600b154803001e00b00580380f) else (if i < 1027 then 0x98ab001c0100068aac02a00e0080aa815 else 0x157804c01a00f157004402600d156804813)) else (if i < 1030 then (if i < 1029 then 0xa8034564013158805401a013158004c15 else 0x6802c01a011006803401600d008803411) else (if i < 1031 then 0x680300240110098034018012008804c13 else 0x8803402000b007804401a2b40058acc11))) else (if i < 1036 then (if i < 1034 then (if i < 1033 then 0x15a804002600d0078048020013006803c13 else 0x9003402601000b004801a013008005816) else (if i < 1035 then 0xa004456c00f0088050022017007804417 else 0xb8ae001e0110088adc02e00f008804417)) else (if i < 1038 then (if i < 1037 then 0x9003c02201100b004801e011008805816 else 0xb8aec0220140088ae803201100a0ae419) else (if i < 1039 then 0x98044022017009804c02201100b804c17 else 0x8804457a015008804402201615e004416)))) else (if i < 1048 then (if i < 1044 then (if i < 1042 then (if i < 1041 then 0x6802c01a00f008003401600d007804010 else 0x8802c0220110078044016011008803c11) else (if i < 1043 then 0x8802c01a00d0058af801600d006802c11 else 0xa806c026015008805403601300a80441b)) else (if i < 1046 then (if i < 1045 then 0xa804403201500a80540222bf00a805419 else 0xa80540222c0009805402a01100d804c1b) else (if i < 1047 then 0x9804c028011008804c026014008804414 else 0x58024018008005002c01200c00400280c))) else (if i < 1052 then (if i < 1050 then (if i < 1049 then 0x1618048012011007803c584009160803c12 else 0x48b1001e013007802401e00f009803c13) else (if i < 1051 then 0x8003401e00f006804058a00f007803410 else 0x4002801600f003802001400b007801c0f)) else (if i < 1054 then (if i < 1053 then 0x5003802000c003802858e010163001c10 else 0x70b2c59400b0058b2401e2c8005802c10) else (if i < 1055 then 0x166802c01e015005805001600f166002c15 else 0x58b4001a00f006002c0162cf0078b380f)))))
def tailGroup33 (i : ℕ) : ℕ := (if i < 1072 then (if i < 1064 then (if i < 1060 then (if i < 1058 then (if i < 1057 then 0x169002c01c00d168803801600e00680300e else 0x98b4c02000e005004c024010007002813) else (if i < 1059 then 0x700340182d4005803801a00c008002c10 else 0x7004801c00c005003802400e006002812)) else (if i < 1062 then (if i < 1061 then 0x6003801800a007003001c00c00500380e else 0x9004c02400d0068048026012006803413) else (if i < 1063 then 0x7804c01e013009803c02600f009804c13 else 0x6804801801316b003402400c16a805415))) else (if i < 1068 then (if i < 1066 then (if i < 1065 then 0x60034026013006803001a2d7009803413 else 0x8003001a00f006804001800d007803410) else (if i < 1067 then 0x16c0034026011006804401a013008803413 else 0x6804c02c00d16d00345b2016006804816)) else (if i < 1070 then (if i < 1069 then 0x58028024014007802c0142db00a003c14 else 0x6003801e00a005803001c00f005002c0f) else (if i < 1071 then 0x7803001e00f16e003c01800f007804411 else 0x8804401e2df0078b7802200f0078b7411)))) else (if i < 1080 then (if i < 1076 then (if i < 1074 then (if i < 1073 then 0x170003c02600f009805001e013007804c14 else 0x78b8802200d006003c01e2e1006803011) else (if i < 1075 then 0x7802c01a013008803c01600d0098b8c13 else 0x780345cc00f007803c5ca00e172003c0f)) else (if i < 1078 then (if i < 1077 then 0x9005002801a008004802801400d00401a else 0xa0050020014173805002801000a006018) else (if i < 1079 then 0xa006802801200a00505d001400900501a else 0xb0054026010008005802a013008004016))) else (if i < 1084 then (if i < 1082 then (if i < 1081 then 0x700300182e9008003801800c00a004014 else 0xa006802401917580505d401200c80501a) else (if i < 1083 then 0xa0050034014009005002801a00a00481a else 0xa005802401800a005002c01200c005018)) else (if i < 1086 then (if i < 1085 then 0x90058024010009804802c012008004c16 else 0x78030020010009003c018010008004812) else (if i < 1087 then 0x60bb001c00d005003001400e00680280e else 0x7003c028010008003801e014008004014)))))
def tailGroup34 (i : ℕ) : ℕ := (if i < 1104 then (if i < 1096 then (if i < 1092 then (if i < 1090 then (if i < 1089 then 0x8005802a01600780405dc015176803c16 else 0x7003401a01200a803801a00d0090bbc15) else (if i < 1091 then 0x9003401a011007004801a00d008803812 else 0x6002801c00d005003001400e17800280e)) else (if i < 1094 then (if i < 1093 then 0x9004802000a0080048024010005004012 else 0x68bcc01e2f2006003402400f00a0bc414) else (if i < 1095 then 0xa004801801217b00505ea00c17a004814 else 0x60be401c01200880300242f80090bdc12))) else (if i < 1100 then (if i < 1098 then (if i < 1097 then 0x60040016012008803002000b009004412 else 0x8002801801017d804001400c17d003c10) else (if i < 1099 then 0x8003002600a0090040018013005004813 else 0x8004002800e0080040020014007004014)) else (if i < 1102 then (if i < 1101 then 0x6003001c00a007803001800e005003c0f else 0x90bf001800f007004802200c007803812) else (if i < 1103 then 0x9004401e01600a804802200f00b005416 else 0x180004c5fe0100080bf802601817e804018)))) else (if i < 1112 then (if i < 1108 then (if i < 1106 then (if i < 1105 then 0x90c0c020302008004802c010180804016 else 0x80c180200101828040608010008005415) else (if i < 1107 then 0x8804402a0120060044022015009003015 else 0x7804002c015007003c02001600a803816)) else (if i < 1110 then (if i < 1109 then 0x7003861200b184003801c00e0058c1c10 else 0x700480240160070038024012185003816) else (if i < 1111 then 0x70c3c61c010007003802430d1860c2c12 else 0x7003802000e1888038620010007003410))) else (if i < 1116 then (if i < 1114 then (if i < 1113 then 0x90c4801c00e009004802600e007004813 else 0x7803801600c006003c01c00b00600300f) else (if i < 1115 then 0x189804001800c009004002000c006004812 else 0x6003062e01100a803001831618a8c5015)) else (if i < 1118 then (if i < 1117 then 0x9004802400c0060c60024012006003012 else 0x5004c01200f18d002802600918c804413) else (if i < 1119 then 0x5802401a00a007002c01200d00500380e else 0x9803402200d009804c01a011006804c13)))))
def tailGroup35 (i : ℕ) : ℕ := (if i < 1136 then (if i < 1128 then (if i < 1124 then (if i < 1122 then (if i < 1121 then 0xc00480240100090c6c024012008004818 else 0xb8040030012009005c02031d0090c7018) else (if i < 1123 then 0x9005c02401200b004863e0120090c7817 else 0x7003802200c008003801c011006004011)) else (if i < 1126 then (if i < 1125 then 0x6003864000e005003001c012007002812 else 0x6004801c00e007003002400e007003812) else (if i < 1127 then 0x700300240111910038018012190804012 else 0x7003002800d0090038018014006804814))) else (if i < 1132 then (if i < 1130 then (if i < 1129 then 0x7004402601400b803802201300a005c17 else 0x1918050020011007004c028010008803814) else (if i < 1131 then 0x8004802601200b8040024013009005c17 else 0x9006002801200a0048030014009005018)) else (if i < 1134 then (if i < 1133 then 0xa8c900240120080054030012009004018 else 0xb006002c01200a0058030016009005018) else (if i < 1135 then 0x4803001000b0080024018008005804010 else 0x5804401000f193002c022008192803411)))) else (if i < 1144 then (if i < 1140 then (if i < 1138 then (if i < 1137 then 0x70c9c01e00d004803802200f006802411 else 0x7803c016013006803c01e00b009803413) else (if i < 1139 then 0x5002401800d005802801200c006802c0d else 0x1940050014010008004002800a008004014)) else (if i < 1142 then (if i < 1141 then 0x1958028014013195004001400a194804813 else 0x5004001c32c008002802000e007004010) else (if i < 1143 then 0x8003001832f0060cb801832d008003010 else 0x199004001800e198803002000c198003410))) else (if i < 1148 then (if i < 1146 then (if i < 1145 then 0x78ccc018010006003c02200c008003011 else 0x19a804001800c19a005402000c006005816) else (if i < 1147 then 0x7003001600c0070cdc01833600600380e else 0x9003c028011005804801e014008802c14)) else (if i < 1150 then (if i < 1149 then 0x9004401400e008004802200a007004012 else 0x5003401800c005002801a00c00600280d) else (if i < 1151 then 0x7003801c00c009003801c00e006004812 else 0x19c003801800f008003001c00c007804010)))))
def tailGroup36 (i : ℕ) : ℕ := (if i < 1168 then (if i < 1160 then (if i < 1156 then (if i < 1154 then (if i < 1153 then 0x880500240120070044028012009003814 else 0x19d804467400e19c8058022014007003816) else (if i < 1155 then 0x900380260140070cf401c33c00a003814 else 0xb005068000e19f805867c014007005016)) else (if i < 1158 then (if i < 1157 then 0xb804801c01100c005c02400e0088d0418 else 0x9803c01e014008004c01e00f00a004014) else (if i < 1159 then 0x78040026014006803c02001300a003414 else 0x6803001e0100060034018342008003010))) else (if i < 1164 then (if i < 1162 then (if i < 1161 then 0x9004802c01a00b00480240161a180581a else 0xb005002401c00b005802801200e00581c) else (if i < 1163 then 0x9805001c00d00b004c02800e006805816 else 0x7005001a010007003802800d008003814)) else (if i < 1166 then (if i < 1165 then 0x7003468a0131a2003801a014009805014 else 0x6805001c00e009003402800e007004814) else (if i < 1167 then 0x9004069000b1a3804868c010005804012 else 0x8002c02034a0068d24016010009003412)))) else (if i < 1176 then (if i < 1172 then (if i < 1170 then (if i < 1169 then 0xa00500280100080050028014008004014 else 0x8003c02000e1a680406980101a5804010) else (if i < 1171 then 0x7004069c00e0040038020012007002012 else 0x6804002200e0070034020011007003811)) else (if i < 1174 then (if i < 1173 then 0x70034026350007003801a34f00a003814 else 0x58054018013008002c02a00c1a8804015) else (if i < 1175 then 0x5804001800f005802c02000c007802c10 else 0x6005002000e00900300280100070d4814))) else (if i < 1180 then (if i < 1178 then (if i < 1177 then 0x800406a600d0058040020012006802c12 else 0x6804c01600f00780346a800b007803c13) else (if i < 1179 then 0x980446aa013009804c022019009804c19 else 0x8804c030357009804402601800c8d5819)) else (if i < 1182 then (if i < 1181 then 0xc004c02601300b80600260130098d6018 else 0xc804c0260130088064026013009804419) else (if i < 1183 then 0x8804c02e359009804402601700c004c18 else 0x9005401e01400c004802a00f00a006018)))))
def tailGroup37 (i : ℕ) : ℕ := (if i < 1200 then (if i < 1192 then (if i < 1188 then (if i < 1186 then (if i < 1185 then 0x8804401e015009004402200f00a804815 else 0x9003801e0100050d6801c00f008002812) else (if i < 1187 then 0x8003001c01000a004001800e008005014 else 0x8004802600b0060040024013005803013)) else (if i < 1190 then (if i < 1189 then 0x7804c024013007803c026012009803c13 else 0x7803c01200e005803c6b80091ad802c0f) else (if i < 1191 then 0x5003402200f008002801a011007804011 else 0x9003c02600b008804801e013005804413))) else (if i < 1196 then (if i < 1194 then (if i < 1193 then 0x7803401e00f009803c01a00f007804c13 else 0x5802401600e006802c01200b00700340e) else (if i < 1195 then 0x780546bc014007803c02a0131ae803c15 else 0xb8d8401e0120078d8002a35f009003c17)) else (if i < 1198 then (if i < 1197 then 0x7804402a363007803c02236200a803c15 else 0x88054020014007004402a01000a003815) else (if i < 1199 then 0x6804401c364006803402200e008003411 else 0xa00400220100058050020011008002c14)))) else (if i < 1208 then (if i < 1204 then (if i < 1202 then (if i < 1201 then 0xa807402e01300b805403a017009805c1d else 0x9805c02e0131b2804c02e017009806c1b) else (if i < 1203 then 0x6803c01c00f009803401e00e007804c13 else 0x7803801e015008803c01c00f00a804415)) else (if i < 1206 then (if i < 1205 then 0x780546ce00e00a003c6cc015007005015 else 0x78da0012011007803c024009008803c12) else (if i < 1207 then 0xa803802800f00b805401c014007805c17 else 0x6004c6d401100700306d2011008803813))) else (if i < 1212 then (if i < 1210 then (if i < 1209 then 0x980446da011006004c6d80111b5803013 else 0x600446e00101b780300220111b7003c11) else (if i < 1211 then 0x8804001800d006004402000c006803011 else 0x6003402200c00a003001a0110060dc414)) else (if i < 1214 then (if i < 1213 then 0x9803c01a00d007804c01e00d006803c13 else 0x7804c02200d007803c026372006803c13) else (if i < 1215 then 0x7805402600d007003c02a013006803815 else 0x7803401e012008803c01a00f009004412)))))
def tailGroup38 (i : ℕ) : ℕ := (if i < 1232 then (if i < 1224 then (if i < 1220 then (if i < 1218 then (if i < 1217 then 0x9804c02201400c004c02601100a006018 else 0xb804c02c013008805c026016009804417) else (if i < 1219 then 0x9805402a00f009804c02a015007804c15 else 0x680446ec00d1ba80346e80111b9803411)) else (if i < 1222 then (if i < 1221 then 0x680346f000c007803401a00f1bb803c0f else 0x6803401c0110078dec01a37a0088de411) else (if i < 1223 then 0x880346fa011006804401a37c008803415 else 0x5002401000d006002801200800680300d))) else (if i < 1228 then (if i < 1226 then (if i < 1225 then 0x4002401c012008002001237f0090df812 else 0x5003801600d006002801c00b00680300e) else (if i < 1227 then 0x88e0001600f008804401e00b007804411 else 0x1c0802c02200b0088044016011005804411)) else (if i < 1230 then (if i < 1229 then 0x8802c02000b00a0e100163830058e0814 else 0x7004401e014007803802200f1c2803c14) else (if i < 1231 then 0x7004801e011007803802400f008803c12 else 0xa803c01a0111c3005401e00d008804c15)))) else (if i < 1240 then (if i < 1236 then (if i < 1234 then (if i < 1233 then 0x88030018011007004401800c008803811 else 0x7804401e010005803c02200f008002c11) else (if i < 1235 then 0x5804402200f00a802c022011007805415 else 0xa0054028012008005002a014009004015)) else (if i < 1238 then (if i < 1237 then 0xa0038020012008005001c0101c3804014 else 0xa0038020010007005001c010008003814) else (if i < 1239 then 0x7005001e016007003802800f00b003816 else 0x8004002400d0098040020012006804c13))) else (if i < 1244 then (if i < 1242 then (if i < 1241 then 0x9803001e010008004c01800f008004013 else 0x78040020012009803c020010009004c13) else (if i < 1243 then 0x6804802400d0078034024012006803c12 else 0xb0038028010006805801c388008003416)) else (if i < 1246 then (if i < 1245 then 0xb006003001e00a005803001800f00501e else 0xa006071201800a005003001c00c00501c) else (if i < 1247 then 0x1c60054716016007804c71401700b003c17 else 0x7805c71a01300a803c02e013009805417)))))
def tailGroup39 (i : ℕ) : ℕ := (if i < 1264 then (if i < 1256 then (if i < 1252 then (if i < 1250 then (if i < 1249 then 0x8003c018010008004001e00c008004010 else 0x9805471c011009804c02a011008804c15) else (if i < 1251 then 0xb0e4402a3900070e3c02401500a003816 else 0x1cb004072a00e1ca0e4c72400f007005014)) else (if i < 1254 then (if i < 1253 then 0xa0e6c02639a0090e6401c3980090e5c14 else 0x7004002200f0088038020011007804411) else (if i < 1255 then 0x1cf0e74020016009005c0280101ce004817 else 0x900400280141d000480200141cf804014))) else (if i < 1260 then (if i < 1258 then (if i < 1257 then 0x80e940183a40080e8c01e3a20080e8410 else 0x900480243a91d40e9c0240121d3005018) else (if i < 1259 then 0x8803c01c0121d6804475800e1d58ea814 else 0xc004875c00f00a0060024016007805018)) else (if i < 1262 then (if i < 1261 then 0x9005802c010008804875e016008004416 else 0x8804c024014008004402601200a004014) else (if i < 1263 then 0x1db0ed47683b30078ec87623b0008803c16 else 0x9805402400f008804c02a012007804415)))) else (if i < 1272 then (if i < 1268 then (if i < 1266 then (if i < 1265 then 0x88ef001e3bb0098ee877200f1dc0edc13 else 0x1e18f080220130088f047803bf1df0ef417) else (if i < 1267 then 0x8804402a01100880440223c4008804415 else 0x800447923c81e3804078c00e1e2804013)) else (if i < 1270 then (if i < 1269 then 0x8003002600e0098f28018013007004c13 else 0x7003c79600b009803801e010005804c13) else (if i < 1271 then 0x8803c79801000a804401e015008005415 else 0x78f4c7a43d11e80f3c79c3cd00a004c15))) else (if i < 1276 then (if i < 1274 then (if i < 1273 then 0xa805c0300110098f5002e018008804c18 else 0x70f687b200d1ec0f5c0200111eb0f5411) else (if i < 1275 then 0x8004c02400f1ed8040026012007805415 else 0x1f10f847c03df0078f780203dd0088f7015)) else (if i < 1278 then (if i < 1277 then 0xb004401e01500b8f9002200f00a8f8c17 else 0x7803c7d43e91f40f9c01e3e60080f9413) else (if i < 1279 then 0x9004802401600900480240121f5804816 else 0xa004c024016007005002601200b003816)))))
def tailGroup40 (i : ℕ) : ℕ := (if i < 1296 then (if i < 1288 then (if i < 1284 then (if i < 1282 then (if i < 1281 then 0xa0fbc0203ee00a0fb402a3ec00b005016 else 0x8803801e0120080fc801c3f10090fc012) else (if i < 1283 then 0x1fb80487ec0141fa80447e80161f9804016 else 0x900587f20101fc004802c017008006018)) else (if i < 1286 then (if i < 1285 then 0x810007fe3fe1fe80400203fc1fd8fe814 else 0x8100c0284020078040028401008803c14) else (if i < 1287 then 0x7804880e00f203003c80a010202003412 else 0xa005001e011009005002800f008804814))) else (if i < 1292 then (if i < 1290 then (if i < 1289 then 0x79024028010008803c028408008004414 else 0x7804c818010205803c026012205004413) else (if i < 1291 then 0xa903c02240e008103402401100a804015 else 0x20880440200130090054022010208004815)) else (if i < 1294 then (if i < 1293 then 0x9904c03200f008804c030412007804419 else 0xa004803401700a805002401a00b80541a) else (if i < 1295 then 0x9105403601400b004803441400a00581b else 0xa004403001200a0050022018009005018)))) else (if i < 1304 then (if i < 1300 then (if i < 1298 then (if i < 1297 then 0xc004802401800a006002401200c005018 else 0x8005801e013008804002c00f009804416) else (if i < 1299 then 0xa805c02201500b805402e01100a805c17 else 0x8804c83001b20b804402601920b006c1b)) else (if i < 1302 then (if i < 1301 then 0xc804c02c01800a006402601600c005019 else 0x9805402001300b804c832010009805c17) else (if i < 1303 then 0x80038024013008004001c012009804013 else 0x7005c02601500a803802e01300a805417))) else (if i < 1308 then (if i < 1306 then (if i < 1305 then 0x20e907001e41b009805c02a41a009804c17 else 0x210004c022016009803c83e01120f004c16) else (if i < 1307 then 0x9908c02a01100b908802a421008805c17 else 0x213005484a015212004402a01300a804415)) else (if i < 1310 then (if i < 1309 then 0x8805c02201300b8044850011213805c17 else 0x890b885a42c00a804485642a214805419) else (if i < 1311 then 0x810c001e01200a10bc02a00f009005015 else 0x6003c02600f008803001e01300790c413)))))
def tailGroup41 (i : ℕ) : ℕ := (if i < 1328 then (if i < 1320 then (if i < 1316 then (if i < 1314 then (if i < 1313 then 0x8804c02400d0078044026012006803c13 else 0x9806402643300d804c03201300c90c81b) else (if i < 1315 then 0x9806886801100c804c03401b00880641b else 0x9804403001400c804c02201800a006419)) else (if i < 1318 then (if i < 1317 then 0x8806802a43500d804403401500b806c1b else 0x7804802a010007003c024015008003815) else (if i < 1319 then 0x21c803087000e21b804086c013007004c13 else 0x710ec02200d007803802001100690e811))) else (if i < 1324 then (if i < 1322 then (if i < 1321 then 0x8805487e01121f004487a00e21e003c15 else 0x7003c02000b220003801e010005804c13) else (if i < 1323 then 0x6802c0244430080034016442008110412 else 0xb805c022016008805c02e011222004417)) else (if i < 1326 then (if i < 1325 then 0x9805488a011009804c02a017008804c17 else 0x9803c894449224111c01e446009804016) else (if i < 1327 then 0x226004889600f008803c024014007804414 else 0xa11488a2450006913c02244e226803414)))) else (if i < 1336 then (if i < 1332 then (if i < 1330 then (if i < 1329 then 0x9807002a01b009804c03801500d804c1c else 0x9805403601600d004c02a01b00b00681b) else (if i < 1331 then 0xa806c02601900e005403601300c80701c else 0xa806402001700b805403201000b805c19)) else (if i < 1334 then (if i < 1333 then 0xc005c02401300a806002e012009805418 else 0x9004803201822a804802445400c114c1a) else (if i < 1335 then 0x9005002801600c804802801400b115819 else 0x900488ae016007804802401400b003c16))) else (if i < 1340 then (if i < 1338 then (if i < 1337 then 0x9004c02a01800b804802601500c005c18 else 0xc806003401200d116803045900911601a) else (if i < 1339 then 0xa005803201a00a00508b601900d00501a else 0xa005802401a00b005002c01200d00581a)) else (if i < 1342 then (if i < 1341 then 0x22f80588bc01222e80588b8014009003816 else 0x7003c02200e00a003801e011007005014) else (if i < 1343 then 0x23100548c201200800388c0012009004015 else 0x8803c02600e007804401e463007003c13)))))
def tailGroup42 (i : ℕ) : ℕ := (if i < 1360 then (if i < 1352 then (if i < 1348 then (if i < 1346 then (if i < 1345 then 0x23300408ca016232004802001400b005016 else 0x7004402801300c0038022014009806018) else (if i < 1347 then 0x911a002801400b119c02001400a005816 else 0x23580448d4014007003c022014234803814)) else (if i < 1350 then (if i < 1349 then 0xb004002446d00b005802046c00b005816 else 0xb004003047000a11bc02046e00b005018) else (if i < 1351 then 0x8005802a016008004002c47100b004016 else 0xb005802401300c005802c01200991c818))) else (if i < 1356 then (if i < 1354 then (if i < 1353 then 0x23b80488ec01423a91d08e601000a004816 else 0x880400260120070044020013009003813) else (if i < 1355 then 0xa91ec02400e00791e802447900711e015 else 0x700400200120070038020010009003812)) else (if i < 1358 then (if i < 1357 then 0x8005002400e0090040028012007004814 else 0x991f401c01100811f001c00e008804013) else (if i < 1359 then 0x8004802801200a0040024014009005014 else 0xa0054024013008805002a012009804415)))) else (if i < 1368 then (if i < 1364 then (if i < 1362 then (if i < 1361 then 0x9805c02047e008804c02e01000b804417 else 0x7805002c01800b003c02801600c005818) else (if i < 1363 then 0x240806802001800b005c90001023f80581a else 0x9004090401000a8048020011008005415)) else (if i < 1366 then (if i < 1365 then 0x8004001a014009004002000d00a120c14 else 0x9121802401600b121402848400b005816) else (if i < 1367 then 0x900480300172440048024018243805018 else 0x9006002c0172458048914016244806018))) else (if i < 1372 then (if i < 1370 then (if i < 1369 then 0x8804002a016009804402001500b004c16 else 0x9005402801900d004802a01400c80681a) else (if i < 1371 then 0xa007003401b009005091801a00d80481c else 0x6803c022014006003401e01100a003014)) else (if i < 1374 then (if i < 1373 then 0x247003801e00c246804401c00f006004011 else 0x6003c01c490008803001e00e009923c13) else (if i < 1375 then 0x24a005092600d0078044924013248803c14 else 0x9126402049824b804801e49600b125416)))))
def tailGroup43 (i : ℕ) : ℕ := (if i < 1392 then (if i < 1384 then (if i < 1380 then (if i < 1378 then (if i < 1377 then 0x78044028010006003c02249a008003014 else 0xa0050028016009005002801400b004816) else (if i < 1379 then 0x24e803c93800c24d804801e00d006004812 else 0x9127c03049e00a0048028018008005018)) else (if i < 1382 then (if i < 1381 then 0xa005c02001200a005002e010009005017 else 0x251004894201600c0058024014250006018) else (if i < 1383 then 0xc004001c01600a128c02000e00b005018 else 0x2530038028014252804001c014252005014))) else (if i < 1388 then (if i < 1386 then (if i < 1385 then 0xd0068028014254006894e01400a00701c else 0xd805402401600e006c02a01200b00701c) else (if i < 1387 then 0x812b00284ab00880400284aa254804416 else 0x258004895e012007004095c015256803815)) else (if i < 1390 then (if i < 1389 then 0x9003c01a00c009004801e00d00612c412 else 0xa12cc022010007005002e4b2008003817) else (if i < 1391 then 0x25a805402400e0080040968012007004015 else 0xa805001c01225b805496c00e009004815)))) else (if i < 1400 then (if i < 1396 then (if i < 1394 then (if i < 1393 then 0x9005001e01500c804802800f00a806419 else 0xb805002e00f00b805c028017007805c17) else (if i < 1395 then 0x8805402200e25c004402a011007004c15 else 0x8805c02401600a004402e01200b005017)) else (if i < 1398 then (if i < 1397 then 0x25e804402e01925e12ec02201725d12e419 else 0x9806497e01300c004c03201500992f819) else (if i < 1399 then 0x8005401c012006804002a00e009003415 else 0x8130401a00f009004002800d007930014))) else (if i < 1404 then (if i < 1402 then (if i < 1401 then 0x680440200150068034022010261003415 else 0xa93140264c400a930c022013007805415) else (if i < 1403 then 0x99320026010006931c01c4c6008003413 else 0x9806402a015008804c03201500a804419)) else (if i < 1406 then (if i < 1405 then 0x2658054032013265005c992019009805c19 else 0x8805402a00f267133402a4cc007805415) else (if i < 1407 then 0xd805403a4d000a806c02a4cf00d80541d else 0xe004c03a01600b807002601d00b005c1d)))))
def tailGroup44 (i : ℕ) : ℕ := (if i < 1424 then (if i < 1416 then (if i < 1412 then (if i < 1410 then (if i < 1409 then 0xa934c0224d2007134402a01100a803815 else 0x9804c02200e007804c026011007003c13) else (if i < 1411 then 0x8003401c00e26a004001a00e007004c13 else 0xb0038022013008805801c011009804416)) else (if i < 1414 then (if i < 1413 then 0x8805402401500b804402a01200a935417 else 0x26c005401e01326b804402a00f26b004c15) else (if i < 1415 then 0x98038026010006804c01c013008003413 else 0x8804c0224da007936402601100b003c16))) else (if i < 1420 then (if i < 1418 then (if i < 1417 then 0x26e805c9b801300b805402e01326d805c17 else 0x9804802c011008804c9bc016008804416) else (if i < 1419 then 0x980440324e100c004c0224e000c937c19 else 0x6804401e013007803402200f009803c13)) else (if i < 1422 then (if i < 1421 then 0x793940264e4008938c02e013008938817 else 0x27380409cc00f0068048020011007803412) else (if i < 1423 then 0x893ac01a4ea00713a402800d00a93a015 else 0x9803402401000b804c01a012008005c17)))) else (if i < 1432 then (if i < 1428 then (if i < 1426 then (if i < 1425 then 0xa804402a4ed00793b0022015009003c15 else 0xb00389de015009805801c013277004c16) else (if i < 1427 then 0xa804002200e00993c402001100713c015 else 0x8803c01c016009804401e00e00b004c16)) else (if i < 1430 then (if i < 1429 then 0x7004401c01200a003802200e009005014 else 0x8005802801800c804002c01400c13c819) else (if i < 1431 then 0x27a805003001827a00589e601800c005018 else 0xa005c0244f6009005002e012009804817))) else (if i < 1436 then (if i < 1434 then (if i < 1433 then 0x9004c9f000f00800489ee015007804015 else 0xb804802800f27d005c9f2014007805817) else (if i < 1435 then 0xb13f00384fb00b005803801c00f00581e else 0xe805003001400b807402801800a005c1d)) else (if i < 1438 then (if i < 1437 then 0xc94000244ff00b93f802a01200813f419 else 0x2849420a0e5062829410a06010281140418) else (if i < 1439 then 0x90040a180192858048020016285005819 else 0x81448a2251000b804002650f287143417)))))
def tailGroup45 (i : ℕ) : ℕ := (if i < 1456 then (if i < 1448 then (if i < 1444 then (if i < 1442 then (if i < 1441 then 0xa8050022514009805402801100a144c15 else 0x28e0044a3601528d1464a3051728b145418) else (if i < 1443 then 0x8805803001428f0044a3a01800a005818 else 0x2938060a4c525292148ca44521290147c18)) else (if i < 1446 then (if i < 1445 then 0xa805402a52b00994a802a52900c94a019 else 0x2970068a5a0180090060a5801c00c00481c) else (if i < 1447 then 0x90070a5e01800c004803801800c00601c else 0xa8050022014009805402801100a004c15))) else (if i < 1452 then (if i < 1450 then (if i < 1449 then 0xc8060a6001600c006403001600b006019 else 0xd94d003453300994c802e53100c804c1b) else (if i < 1451 then 0x29c8050a7001329b94d8a6a016009805c17 else 0xc94f802e53d00b94f002653b00a94e819)) else (if i < 1454 then (if i < 1453 then 0x9805402c01400a804c02a01629f805416 else 0x2a1950802a54100b806c0320152a0005c1b) else (if i < 1455 then 0xc005402e0172a2006002a01700b805418 else 0xa9524022548009951c02854600a151415)))) else (if i < 1464 then (if i < 1460 then (if i < 1458 then (if i < 1457 then 0xb805402e01b00b952802a01700d805c1b else 0xb00500260162a70058a9a0132a6152c17) else (if i < 1459 then 0x2a8805caa001300c953c02e01b00980641c else 0xb006403201500c0058aa401900a806019)) else (if i < 1462 then (if i < 1461 then 0xb006002e01800a805803001700c005418 else 0x2ac9560aae55600a1554aa855300b00501a) else (if i < 1463 then 0xb156802c01400a005803401600a00501a else 0xb957c02855e00b157402c0142ae156c17))) else (if i < 1468 then (if i < 1466 then (if i < 1465 then 0xc005002a016009958002801500b004c18 else 0x2b2959002801600b158c03456200b15841a) else (if i < 1467 then 0xb005003001700a005802856600b805018 else 0xa8058ad856b2b50054ad25682b3805016)) else (if i < 1470 then (if i < 1469 then 0xb004403001300c15b4022018009806018 else 0x98054ade01000c804cadc017008006419) else (if i < 1471 then 0x9004002e01700a804802001700b805417 else 0xa8050ae001700c005402801800b806018)))))
def tailGroup46 (i : ℕ) : ℕ := (if i < 1488 then (if i < 1480 then (if i < 1476 then (if i < 1474 then (if i < 1473 then 0xa15dcaec5752ba15ccae457100c00581a else 0xd15e403801600c15e003801c00b00601c) else (if i < 1475 then 0x995fcafc0122be95f00280162bd95e816 else 0xa805c02e0142c0005402e01700a006018)) else (if i < 1478 then (if i < 1477 then 0xc1618b0a0140091610b0658200a160418 else 0xe005802401a00e162002c01200d161c1c) else (if i < 1479 then 0x90050b1c58d2c6162c02858a00a962417 else 0xa805c03201600a005402e58f00b005019))) else (if i < 1484 then (if i < 1482 then (if i < 1481 then 0xa806002e01900a80540300172c8005419 else 0xb805c02a01b009805c02e01500d804c1b) else (if i < 1483 then 0xb965002a59300b964803259100d805c1b else 0xa804c02801700a965c02659600b965417)) else (if i < 1486 then (if i < 1485 then 0x2ce0054b3659a2cc805402a0192cc004c19 else 0xb806cb3c0132ce805c03601d00980741d) else (if i < 1487 then 0xa9698b4a5a42d18054b445a12d0167c17 else 0xa96a402e5a800980540325a700b004c19)))) else (if i < 1496 then (if i < 1492 then (if i < 1490 then (if i < 1489 then 0xa16b8b5a0132d60050b560152d5004817 else 0x996c003001500b004c02c5af00a805818) else (if i < 1491 then 0xa0060b660152d900500300162d8805818 else 0xd16d802c5b500a16d002e01600c00501a)) else (if i < 1494 then (if i < 1493 then 0x2dc005802801600b805c02c0142db805c17 else 0xc16e803c01400a006003c5b900a00501e) else (if i < 1495 then 0x2e19708b825c02df96f8b7a5bc2dd805419 else 0xe171c02e5c600e171403201700a97101c))) else (if i < 1500 then (if i < 1498 then (if i < 1497 then 0x2e8173cb9c5cd2e6172cb940152e497201b else 0xb8054ba601d2e9005c02a0192e880641d) else (if i < 1499 then 0xa9768bb25d800e0054bae5d62ea97501c else 0xd177402c5dc00d006803201600d176c1a)) else (if i < 1502 then (if i < 1501 then 0x2f28058bc801a2f19788bc25e02ef97781c else 0xb006403a0192f40058bce01d2f3006c1d) else (if i < 1503 then 0x2f800740325ef2f717b4bd85eb2f517a41d else 0xc80680345f400c17cc0345f200f17c41e)))))
def tailGroup47 (i : ℕ) : ℕ := 0x2ff17f4bf85fb2fd17e4bf05f72fb17d41e
def tailRows (i : ℕ) : ℕ := (if i < 768 then (if i < 384 then (if i < 192 then (if i < 96 then (if i < 32 then tailGroup0 i else (if i < 64 then tailGroup1 i else tailGroup2 i)) else (if i < 128 then tailGroup3 i else (if i < 160 then tailGroup4 i else tailGroup5 i))) else (if i < 288 then (if i < 224 then tailGroup6 i else (if i < 256 then tailGroup7 i else tailGroup8 i)) else (if i < 320 then tailGroup9 i else (if i < 352 then tailGroup10 i else tailGroup11 i)))) else (if i < 576 then (if i < 480 then (if i < 416 then tailGroup12 i else (if i < 448 then tailGroup13 i else tailGroup14 i)) else (if i < 512 then tailGroup15 i else (if i < 544 then tailGroup16 i else tailGroup17 i))) else (if i < 672 then (if i < 608 then tailGroup18 i else (if i < 640 then tailGroup19 i else tailGroup20 i)) else (if i < 704 then tailGroup21 i else (if i < 736 then tailGroup22 i else tailGroup23 i))))) else (if i < 1152 then (if i < 960 then (if i < 864 then (if i < 800 then tailGroup24 i else (if i < 832 then tailGroup25 i else tailGroup26 i)) else (if i < 896 then tailGroup27 i else (if i < 928 then tailGroup28 i else tailGroup29 i))) else (if i < 1056 then (if i < 992 then tailGroup30 i else (if i < 1024 then tailGroup31 i else tailGroup32 i)) else (if i < 1088 then tailGroup33 i else (if i < 1120 then tailGroup34 i else tailGroup35 i)))) else (if i < 1344 then (if i < 1248 then (if i < 1184 then tailGroup36 i else (if i < 1216 then tailGroup37 i else tailGroup38 i)) else (if i < 1280 then tailGroup39 i else (if i < 1312 then tailGroup40 i else tailGroup41 i))) else (if i < 1440 then (if i < 1376 then tailGroup42 i else (if i < 1408 then tailGroup43 i else tailGroup44 i)) else (if i < 1472 then tailGroup45 i else (if i < 1504 then tailGroup46 i else tailGroup47 i))))))
def tail : Table := ⟨1535, 31, tailRows⟩
end SinglePass

namespace SinglePass
theorem expand_valid (t : Table) (front : Bool) (k node : Nat) (rev : List Nat)
    (internal : t.offset ≤ node)
    (mx : (List.range 10).all (fun d => decide (ceiling t (child t node d) ≤ ceiling t node)) = true)
    (subs : ∀ d ∈ List.range 10, validateAt t front k (child t node d) (d::rev) = true) :
    validateAt t front (k+1) node rev = true := by
  rw [validateAt, if_neg (by omega)]
  apply List.all_eq_true.mpr
  intro d hd
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp mx _ hd, subs _ hd⟩


def digitChunk (t : Table) (front : Bool) (k d start : ℕ) :=
  (List.range' start 5).all fun e => validateAt t front k (child t (child t t.root d) e) [e,d]

theorem fromChunks (t : Table) (front : Bool) (k d : ℕ)
    (internal : t.offset ≤ child t t.root d)
    (mx : (List.range 10).all (fun e => decide (ceiling t (child t (child t t.root d) e) ≤ ceiling t (child t t.root d))) = true)
    (lo : digitChunk t front k d 0 = true) (hi : digitChunk t front k d 5 = true) :
    validateAt t front (k+1) (child t t.root d) [d] = true := by
  apply expand_valid _ _ _ _ _ internal mx
  intro e he
  have eb := List.mem_range.mp he
  by_cases sm : e < 5
  · exact List.all_eq_true.mp lo e (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  · exact List.all_eq_true.mp hi e (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC1_0 : (digitChunk head true 4 1 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC1_5 : PLift (digitChunk head true 4 1 5 = true) := ⟨by decide +kernel⟩
theorem headDigit1 : validateAt head true 5 (child head head.root 1) [1] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC1_0 headC1_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC2_0 : (digitChunk head true 4 2 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC2_5 : PLift (digitChunk head true 4 2 5 = true) := ⟨by decide +kernel⟩
theorem headDigit2 : validateAt head true 5 (child head head.root 2) [2] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC2_0 headC2_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC3_0 : (digitChunk head true 4 3 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC3_5 : PLift (digitChunk head true 4 3 5 = true) := ⟨by decide +kernel⟩
theorem headDigit3 : validateAt head true 5 (child head head.root 3) [3] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC3_0 headC3_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC4_0 : (digitChunk head true 4 4 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC4_5 : PLift (digitChunk head true 4 4 5 = true) := ⟨by decide +kernel⟩
theorem headDigit4 : validateAt head true 5 (child head head.root 4) [4] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC4_0 headC4_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC5_0 : (digitChunk head true 4 5 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC5_5 : PLift (digitChunk head true 4 5 5 = true) := ⟨by decide +kernel⟩
theorem headDigit5 : validateAt head true 5 (child head head.root 5) [5] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC5_0 headC5_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC6_0 : (digitChunk head true 4 6 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC6_5 : PLift (digitChunk head true 4 6 5 = true) := ⟨by decide +kernel⟩
theorem headDigit6 : validateAt head true 5 (child head head.root 6) [6] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC6_0 headC6_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC7_0 : (digitChunk head true 4 7 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC7_5 : PLift (digitChunk head true 4 7 5 = true) := ⟨by decide +kernel⟩
theorem headDigit7 : validateAt head true 5 (child head head.root 7) [7] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC7_0 headC7_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC8_0 : (digitChunk head true 4 8 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC8_5 : PLift (digitChunk head true 4 8 5 = true) := ⟨by decide +kernel⟩
theorem headDigit8 : validateAt head true 5 (child head head.root 8) [8] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC8_0 headC8_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem headC9_0 : (digitChunk head true 4 9 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def headC9_5 : PLift (digitChunk head true 4 9 5 = true) := ⟨by decide +kernel⟩
theorem headDigit9 : validateAt head true 5 (child head head.root 9) [9] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) headC9_0 headC9_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC0_0 : (digitChunk tail false 7 0 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC0_5 : PLift (digitChunk tail false 7 0 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit0 : validateAt tail false 8 (child tail tail.root 0) [0] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC0_0 tailC0_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC1_0 : (digitChunk tail false 7 1 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC1_5 : PLift (digitChunk tail false 7 1 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit1 : validateAt tail false 8 (child tail tail.root 1) [1] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC1_0 tailC1_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC2_0 : (digitChunk tail false 7 2 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC2_5 : PLift (digitChunk tail false 7 2 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit2 : validateAt tail false 8 (child tail tail.root 2) [2] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC2_0 tailC2_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC3_0 : (digitChunk tail false 7 3 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC3_5 : PLift (digitChunk tail false 7 3 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit3 : validateAt tail false 8 (child tail tail.root 3) [3] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC3_0 tailC3_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC4_0 : (digitChunk tail false 7 4 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC4_5 : PLift (digitChunk tail false 7 4 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit4 : validateAt tail false 8 (child tail tail.root 4) [4] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC4_0 tailC4_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC5_0 : (digitChunk tail false 7 5 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC5_5 : PLift (digitChunk tail false 7 5 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit5 : validateAt tail false 8 (child tail tail.root 5) [5] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC5_0 tailC5_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC6_0 : (digitChunk tail false 7 6 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC6_5 : PLift (digitChunk tail false 7 6 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit6 : validateAt tail false 8 (child tail tail.root 6) [6] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC6_0 tailC6_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC7_0 : (digitChunk tail false 7 7 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC7_5 : PLift (digitChunk tail false 7 7 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit7 : validateAt tail false 8 (child tail tail.root 7) [7] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC7_0 tailC7_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC8_0 : (digitChunk tail false 7 8 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC8_5 : PLift (digitChunk tail false 7 8 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit8 : validateAt tail false 8 (child tail tail.root 8) [8] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC8_0 tailC8_5.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailC9_0 : (digitChunk tail false 7 9 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailC9_5 : PLift (digitChunk tail false 7 9 5 = true) := ⟨by decide +kernel⟩
theorem tailDigit9 : validateAt tail false 8 (child tail tail.root 9) [9] = true := fromChunks _ _ _ _ (by decide) (by decide +kernel) tailC9_0 tailC9_5.down
end SinglePass

namespace SinglePass

-- A bounded certified path ends at a leaf. Digits after a leaf cannot change its value.
theorem read_leaf (t : Table) {node : ℕ} (leaf : node < t.offset) (w : List ℕ) :
    readNode t node w = node := by
  cases w <;> simp [readNode, leaf]

theorem read_join (t : Table) (node : ℕ) (u v : List ℕ) :
    readNode t node (u++v) = readNode t (readNode t node u) v := by
  induction u generalizing node with
  | nil => simp [readNode]
  | cons a u ih =>
    by_cases leaf : node < t.offset
    · simp [readNode, leaf, read_leaf t leaf]
    · simp [readNode, leaf, ih]

theorem certified_leaf (t : Table) (front : Bool) (k node : ℕ) (rev suffix : List ℕ)
    (ok : validateAt t front k node rev = true) (digits : ∀ a ∈ suffix, a < 10)
    (long : k ≤ suffix.length) :
    ∃ u v, suffix = u++v ∧ u.length ≤ k ∧
      let leaf := readNode t node u
      leaf < t.offset ∧ localCheck t front leaf (rev.reverse++u) = true := by
  induction k generalizing node rev suffix with
  | zero =>
    by_cases h : node < t.offset
    · refine ⟨[],suffix,by simp,by simp,?_⟩
      simpa [validateAt,h,readNode] using And.intro h ok
    · simp [validateAt,h] at ok
  | succ k ih =>
    by_cases h : node < t.offset
    · refine ⟨[],suffix,by simp,by simp,?_⟩
      simpa [validateAt,h,readNode] using And.intro h ok
    · cases suffix with
      | nil => simp at long
      | cons a rest =>
        have aa := digits a (by simp)
        have chk : validateAt t front k (child t node a) (a::rev) = true := by
          rw [validateAt,if_neg h] at ok
          exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok a (List.mem_range.mpr aa))).2
        obtain ⟨u,v,eq,sz,leaf,pass⟩ := ih _ _ rest chk (fun b hb => digits b (by simp [hb])) (by simpa using long)
        refine ⟨a::u,v,by simp [eq],by simpa using sz,?_,?_⟩
        · simpa [readNode,h] using leaf
        · simpa [readNode,h,List.append_assoc] using pass

theorem certified_ceiling (t : Table) (front : Bool) (k node : ℕ) (rev suffix : List ℕ)
    (ok : validateAt t front k node rev = true) (digits : ∀ a ∈ suffix, a < 10) :
    ceiling t (readNode t node suffix) ≤ ceiling t node := by
  induction k generalizing node rev suffix with
  | zero =>
    by_cases h : node < t.offset
    · simp [read_leaf t h]
    · simp [validateAt,h] at ok
  | succ k ih =>
    by_cases h : node < t.offset
    · simp [read_leaf t h]
    · cases suffix with
      | nil => simp [readNode]
      | cons a r =>
        rw [validateAt,if_neg h] at ok
        have pair := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok a (List.mem_range.mpr (digits a (by simp))))
        simp only [readNode,if_neg h]
        exact (ih _ _ r pair.2 (fun b hb => digits b (by simp [hb]))).trans (of_decide_eq_true pair.1)

end SinglePass

namespace SinglePass

-- A singleton erased at a window boundary consumes the adjacent middle position.
def charge (l r : Option ℕ) : ℕ := if l.isSome && l == r then 1 else 0

theorem charge_le_one (l r : Option ℕ) : charge l r ≤ 1 := by
  unfold charge
  split <;> omega

theorem scan_first_charge (l r : Option ℕ) (d : ℕ) (w : List ℕ) :
    (scan l (d::w) r).length + charge l (some d) ≤ w.length+1 := by
  have bound := (scan_sublist (some d) r w).length_le
  by_cases eq : l = some d
  · subst l
    simp [scan, charge]
    omega
  · have no : charge l (some d) = 0 := by
      cases l <;> simp_all [charge]
    rw [no, Nat.add_zero]
    exact (scan_sublist _ _ _).length_le

theorem scan_middle (l r : Option ℕ) (x y : ℕ) (m : List ℕ) :
    (scan l ((x::m) ++ [y]) r).length + charge l (some x) + charge r (some y)
      ≤ m.length + 2 := by
  rw [scan_append, List.length_append]
  have left := scan_first_charge l (([y] : List ℕ).head?.or r) x m
  have right : (scan ((x::m).getLast?.or l) [y] r).length + charge r (some y) ≤ 1 := by
    have e := congrArg List.length (scan_reverse r ((x::m).getLast?.or l) [y])
    simp only [List.reverse_singleton, List.length_reverse] at e
    rw [e]
    exact scan_first_charge r _ y []
  omega

theorem right_window_loss (left : Option ℕ) (w : List ℕ) (r : Option ℕ) :
    (if (scan left w r).length < (scan left w none).length then 1 else 0) ≤
      charge r w.getLast? := by
  obtain h | ⟨v,a,uncut,⟨u,wu,hu⟩,hr,cut⟩ := scan_change_right left r w
  · simp [h]
  · subst w
    subst r
    simp [charge, cut, uncut]

theorem total_length (h m t : List ℕ) (hm : 2 ≤ m.length) :
    (scan none (h ++ m ++ t) none).length +
      charge h.getLast? m.head? + charge t.head? m.getLast? ≤
      (scan none h m.head?).length + m.length + (scan m.getLast? t none).length := by
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (show m ≠ [] by rintro rfl; simp at hm)
  subst m
  cases xs using List.reverseRecOn with
  | nil => simp at hm
  | append_singleton ys y =>
    have mid : x :: (ys ++ [y]) = (x::ys) ++ [y] := rfl
    have H := scan_middle h.getLast? t.head? x y ys
    let midWord := (x :: ys) ++ [y]
    have first : midWord.head? = some x := rfl
    have last : midWord.getLast? = some y := by simp only [midWord, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    have firstAll : (midWord ++ t).head? = some x := rfl
    change (scan none (h ++ midWord ++ t) none).length + charge h.getLast? midWord.head? +
      charge t.head? midWord.getLast? ≤ (scan none h midWord.head?).length + midWord.length +
      (scan midWord.getLast? t none).length
    rw [List.append_assoc, scan_append, scan_append (h.getLast?.or none) none midWord t]
    simp only [first, last, firstAll, Option.some_or, Option.or_none, List.length_append]
    change (scan none h (some x)).length + ((scan h.getLast? midWord t.head?).length +
      (scan (some y) t none).length) + charge h.getLast? (some x) + charge t.head? (some y)
      ≤ (scan none h (some x)).length + midWord.length + (scan (some y) t none).length
    have length : midWord.length = ys.length+2 := by simp [midWord]
    change (scan h.getLast? midWord t.head?).length + _ + _ ≤ _ at H
    omega

end SinglePass

namespace SinglePass
open OMA.S_oeis_a306384
theorem canonical_prefix (w : List ℕ) (digits : ∀ a ∈ w, a < 10) :
    Nat.digits 10 (Nat.ofDigits 10 w) <+: w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    by_cases ha : a = 0
    · subst a
      rw [Nat.ofDigits_append_zero]
      exact (ih (fun a h => digits a (List.mem_append_left _ h))).trans ⟨[0], rfl⟩
    · rw [Nat.digits_ofDigits 10 (by decide) _ digits (by simpa using ha)]

theorem digits_double (n : ℕ) :
    Nat.digits 10 (2*n) = doubleHeadLE 0 (Nat.digits 10 n) := by
  let w := Nat.digits 10 n
  have hd : ∀ a ∈ w, a < 10 := fun _ h => Nat.digits_lt_base (by decide) h
  have val : Nat.ofDigits 10 (doubleHeadLE 0 w) = 2*n := by
    simp [doubleHeadLE_value, w, Nat.ofDigits_digits]
  rw [← val]
  by_cases z : (doubleColumns 0 w).2 = 0
  · have pref := canonical_prefix _ (doubleHeadLE_digits (c := 0) (by decide) hd)
    apply pref.eq_of_length_le
    rw [val]
    have le := Nat.le_length_digits_le 10 n (2*n) (by omega)
    have len : (doubleHeadLE 0 w).length = w.length := by
      simp [doubleHeadLE, z, doubleColumns_length]
    rw [len]
    exact le
  · apply Nat.digits_ofDigits 10 (by decide) _ (doubleHeadLE_digits (c := 0) (by decide) hd)
    simp [doubleHeadLE, z]

def trimLeading (w : List ℕ) : List ℕ := w.dropWhile (· == 0)

theorem trimLeading_prefix {u v : List ℕ} (h : u <+: v) :
    trimLeading u <+: trimLeading v := by
  obtain ⟨w, rfl⟩ := h
  unfold trimLeading
  rw [List.dropWhile_append]
  split
  · rename_i hempty
    rw [List.isEmpty_iff.mp hempty]
    exact List.nil_prefix
  · exact List.prefix_append _ _

theorem trimLeading_length (w : List ℕ) : (trimLeading w).length ≤ w.length :=
  (List.dropWhile_suffix (l := w) (· == 0)).length_le

theorem digits_of_bigEndian (w : List ℕ) (hd : ∀ a ∈ w, a < 10) :
    (Nat.digits 10 (Nat.ofDigits 10 w.reverse)).reverse = trimLeading w := by
  induction w with
  | nil => simp [trimLeading]
  | cons a w ih =>
    by_cases ha : a = 0
    · subst a
      simp only [List.reverse_cons, Nat.ofDigits_append_zero, trimLeading,
        List.dropWhile_cons, beq_self_eq_true, if_true]
      exact ih (fun a h => hd a (List.mem_cons_of_mem _ h))
    · have h : Nat.digits 10 (Nat.ofDigits 10 (a :: w).reverse) = (a :: w).reverse := by
        apply Nat.digits_ofDigits 10 (by decide)
        · intro l hl
          exact hd l (List.mem_reverse.mp hl)
        · simpa using ha
      rw [h, List.reverse_reverse]
      simp [trimLeading, ha]

-- Put a single-pass operation in big-endian order to remove leading zeros.
theorem next_word (n : ℕ) :
    (Nat.digits 10 (f n)).reverse =
      trimLeading (scan none (doubleHeadLE 0 (Nat.digits 10 n)).reverse none) := by
  let w := Nat.digits 10 (2*n)
  have bd : ∀ a ∈ scan none w.reverse none, a < 10 := by
    intro a ha
    exact Nat.digits_lt_base (by decide : 2 ≤ 10)
      (List.mem_reverse.mp ((scan_sublist none none w.reverse).subset ha))
  have rev := scan_reverse none none w
  have E := digits_of_bigEndian (scan none w.reverse none) bd
  rw [rev,List.reverse_reverse] at E
  simpa only [actual_step, ←digits_double, rev, w] using E


theorem trim_append_bound (u v : List ℕ) :
    (trimLeading (u++v)).length ≤ (trimLeading u).length + v.length := by
  simp only [trimLeading, List.dropWhile_append]
  split
  · have := List.length_dropWhile_le (p := (· == 0)) v
    omega
  · simp

theorem charge_comm (a b : Option ℕ) : charge a b = charge b a := by
  cases a with
  | none => cases b <;> rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      by_cases h : x = y
      · subst y; rfl
      · simp [charge, h, Ne.symm h]

def lostSingleton (w : List ℕ) (r : Option ℕ) : ℕ :=
  if (scan none w r).length < (scan none w none).length then 1 else 0

theorem separated_length (h m t : List ℕ) (hm : 2 ≤ m.length) :
    (trimLeading (scan none (h ++ m ++ t) none)).length +
      lostSingleton h m.head? + lostSingleton t.reverse m.getLast? ≤
      (trimLeading (scan none h m.head?)).length + m.length +
        (scan m.getLast? t none).length := by
  have hc := right_window_loss none h m.head?
  have tc := right_window_loss none t.reverse m.getLast?
  rw [charge_comm] at hc tc
  simp only [List.getLast?_reverse] at tc
  have mid := total_length h m t hm
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil (show m ≠ [] by rintro rfl; simp at hm)
  have last : ∃ y, (x::xs).getLast? = some y := by
    cases e : (x::xs).getLast? with
    | none => simp at e
    | some y => exact ⟨y,rfl⟩
  obtain ⟨y,hy⟩ := last
  have dec : scan none (h ++ (x::xs) ++ t) none =
      scan none h (some x) ++ (scan h.getLast? (x::xs) t.head? ++ scan (some y) t none) := by
    rw [List.append_assoc, scan_append, scan_append (h.getLast?.or none) none (x::xs) t]
    simp only [List.cons_append, List.head?_cons, Option.or_none, Option.some_or, hy]
  rw [dec] at mid ⊢
  have tr := trim_append_bound (scan none h (some x))
    (scan h.getLast? (x::xs) t.head? ++ scan (some y) t none)
  simp only [List.length_append, List.head?_cons, hy, lostSingleton] at *
  omega

end SinglePass

namespace SinglePass
def doubledPiece (front : Bool) (carry : ℕ) (w : List ℕ) : List ℕ :=
  if front then (doubleHeadLE carry w.reverse).reverse else (doubleColumns 0 w).1

def retainedPiece (front : Bool) (dbl : List ℕ) (r : Option ℕ) : List ℕ :=
  let v := scan none dbl r
  if front then trimLeading v else v

def boundPiece (t : Table) (front : Bool) (v : ℕ) (w dbl : List ℕ) (r : Option ℕ) : Bool :=
  let piece := retainedPiece front dbl r
  let extra := lostSingleton dbl r
  if front then decide (96*piece.length + worst t piece ≤ 96*(w.length + extra) + v + 19)
  else decide (5*piece.length + worst t piece + 1 ≤ 5*(w.length + extra) + v)

theorem boundary_modes (w : List ℕ) (r : Option ℕ) :
    scan none w r = scan none w none ∨ r = w.getLast? := by
  obtain eq | ⟨v,a,_,⟨u,wu,_⟩,hr,_⟩ := scan_change_right none r w
  · exact Or.inl eq
  · right
    rw [wu,hr,List.getLast?_append,List.getLast?_singleton,Option.some_or]

theorem check_piece (t : Table) (front : Bool) (v : ℕ) (w : List ℕ) (carry : ℕ)
    (hc : carry = 0 ∨ (front = true ∧ carry = 1)) (r : Option ℕ)
    (check : localCheck t front v w = true) :
    boundPiece t front v w (doubledPiece front carry w) r = true := by
  let good := fun c =>
    let dbl := doubledPiece front c w
    boundPiece t front v w dbl none && boundPiece t front v w dbl dbl.getLast?
  change (good 0 && (!front || good 1)) = true at check
  have pair : good carry = true := by
    rcases hc with rfl | ⟨eq,rfl⟩
    · exact (Bool.and_eq_true_iff.mp check).1
    · simpa [eq] using (Bool.and_eq_true_iff.mp check).2
  obtain same | eq := boundary_modes (doubledPiece front carry w) r
  · have g := (Bool.and_eq_true_iff.mp pair).1
    change boundPiece t front v w (doubledPiece front carry w) none = true at g
    unfold boundPiece retainedPiece lostSingleton
    rw [same]
    exact g
  · rw [eq]
    exact (Bool.and_eq_true_iff.mp pair).2

end SinglePass

namespace SinglePass
inductive Bounded (t : Table) : ℕ → Prop where
  | leaf {n} (lt : n < t.offset) : Bounded t n
  | branch {n} (le : t.offset ≤ n)
      (bound : ∀ d < 10, ceiling t (child t n d) ≤ ceiling t n)
      (next : ∀ d < 10, Bounded t (child t n d)) :
      Bounded t n

theorem bounded_of_valid {t : Table} {front : Bool} {k n : ℕ} {rev : List ℕ}
    (ok : validateAt t front k n rev = true) : Bounded t n := by
  induction k generalizing n rev with
  | zero =>
    by_cases h : n < t.offset
    · exact .leaf h
    · simp [validateAt,h] at ok
  | succ k ih =>
    by_cases h : n < t.offset
    · exact .leaf h
    · rw [validateAt,if_neg h] at ok
      have p (d : ℕ) (hd : d < 10) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok d (List.mem_range.mpr hd))
      exact .branch (by omega) (fun d hd => of_decide_eq_true (p d hd).1) (fun d hd => ih (p d hd).2)

theorem bounded_read {t : Table} {n : ℕ} (b : Bounded t n) (w : List ℕ)
    (dw : ∀ d ∈ w, d < 10) :
    Bounded t (readNode t n w) ∧ ceiling t (readNode t n w) ≤ ceiling t n := by
  induction w generalizing n with
  | nil => exact ⟨b,le_rfl⟩
  | cons a w ih =>
    cases b with
    | leaf lt => rw [read_leaf t lt]; exact ⟨.leaf lt,le_rfl⟩
    | branch le bound next =>
      have hle := bound a (dw a (by simp))
      have sub := next a (dw a (by simp))
      rw [readNode,if_neg (by omega)]
      obtain ⟨b,h⟩ := ih sub (fun d hd => dw d (by simp [hd]))
      exact ⟨b,h.trans hle⟩

theorem worst_prefix {t : Table} (b : Bounded t t.root) {u v : List ℕ}
    (pref : u <+: v) (dv : ∀ d ∈ v, d < 10) : worst t v ≤ worst t u := by
  obtain ⟨w,rfl⟩ := pref
  unfold worst
  rw [read_join]
  have sub := (bounded_read b u (fun d h => dv d (List.mem_append_left _ h))).1
  exact (bounded_read sub w (fun d h => dv d (List.mem_append_right _ h))).2

theorem head_valid (d : ℕ) (nz : 0 < d) (hd : d < 10) :
    validateAt head true 5 (child head head.root d) [d] = true := by
  match d with
  | 0 => omega
  | 1 => exact headDigit1
  | 2 => exact headDigit2
  | 3 => exact headDigit3
  | 4 => exact headDigit4
  | 5 => exact headDigit5
  | 6 => exact headDigit6
  | 7 => exact headDigit7
  | 8 => exact headDigit8
  | 9 => exact headDigit9
  | k+10 => omega

theorem tail_valid (d : ℕ) (hd : d < 10) :
    validateAt tail false 8 (child tail tail.root d) [d] = true := by
  match d with
  | 0 => exact tailDigit0
  | 1 => exact tailDigit1
  | 2 => exact tailDigit2
  | 3 => exact tailDigit3
  | 4 => exact tailDigit4
  | 5 => exact tailDigit5
  | 6 => exact tailDigit6
  | 7 => exact tailDigit7
  | 8 => exact tailDigit8
  | 9 => exact tailDigit9
  | k+10 => omega

theorem head_bounds : Bounded head head.root := by
  apply Bounded.branch (by decide)
  · intro d hd
    have h : (List.range 10).all (fun i => decide (ceiling head (child head head.root i) ≤ ceiling head head.root)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h d (List.mem_range.mpr hd))
  · intro d hd
    by_cases z : d = 0
    · subst d; exact .leaf (by decide)
    · exact bounded_of_valid (head_valid d (by omega) hd)

theorem tail_bounds : Bounded tail tail.root := by
  apply Bounded.branch (by decide)
  · intro d hd
    have h : (List.range 10).all (fun i => decide (ceiling tail (child tail tail.root i) ≤ ceiling tail tail.root)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h d (List.mem_range.mpr hd))
  · intro d hd
    exact bounded_of_valid (tail_valid d hd)

def padded (w : List ℕ) : List ℕ := w ++ List.replicate 9 0
def rank (n : ℕ) : ℕ :=
  let w := Nat.digits 10 n
  480*w.length + 5*worst head (padded w.reverse) + 96*worst tail (padded w)
end SinglePass

namespace SinglePass
theorem window_of_cert {t : Table} {front : Bool} {k d : ℕ} (r : List ℕ)
    (root : t.offset ≤ t.root)
    (cert : validateAt t front k (child t t.root d) [d] = true)
    (digits : ∀ a ∈ r, a < 10) (len : k ≤ r.length) :
    ∃ u, u <+: d::r ∧ u.length ≤ k+1 ∧ localCheck t front (worst t (padded (d::r))) u = true := by
  obtain ⟨u,v,eq,sz,leaf,pass⟩ := certified_leaf t front k (child t t.root d) [d] r cert digits len
  subst r
  refine ⟨d::u,⟨v,rfl⟩,by simpa using sz,?_⟩
  have E : worst t (padded (d::(u++v))) = readNode t (child t t.root d) u := by
    unfold worst padded
    simp only [List.cons_append, readNode,if_neg (show ¬t.root < t.offset by omega),List.append_assoc]
    rw [read_join,read_leaf t leaf]
    simp [ceiling,leaf]
  simpa only [E,List.reverse_singleton,List.singleton_append] using pass

theorem large_windows (n : ℕ) (large : 17 ≤ (Nat.digits 10 n).length) :
    let w := Nat.digits 10 n
    ∃ h m t, w = t++m++h.reverse ∧ 2 ≤ m.length ∧ t.length ≤ 9 ∧
      localCheck head true (worst head (padded w.reverse)) h = true ∧
      localCheck tail false (worst tail (padded w)) t = true := by
  dsimp only
  let w := Nat.digits 10 n
  have digit : ∀ a ∈ w, a < 10 := fun a ha => Nat.digits_lt_base (by decide : 2 ≤ 10) ha
  have long : 17 ≤ w.length := large
  obtain ⟨d,r,er⟩ := List.exists_cons_of_ne_nil (show w ≠ [] by rintro eq; simp [eq] at long)
  obtain ⟨a,s,es⟩ := List.exists_cons_of_ne_nil (show w.reverse ≠ [] by simpa using (show w ≠ [] by rintro eq; simp [eq] at long))
  have top : a ≠ 0 := by
    have nz : n ≠ 0 := by rintro rfl; simp [w] at long
    have ne := Nat.getLast_digit_ne_zero 10 nz
    have eqw := List.reverse_eq_iff.mp es
    change w.getLast _ ≠ 0 at ne
    simpa [eqw] using ne
  have ds (b : ℕ) (hb : b ∈ a::s) : b < 10 := digit b (List.mem_reverse.mp (es ▸ hb))
  have dr (b : ℕ) (hb : b ∈ d::r) : b < 10 := digit b (er ▸ hb)
  have ls := congrArg List.length es
  have lr := congrArg List.length er
  simp only [List.length_reverse,List.length_cons] at ls lr
  obtain ⟨h,hp,hlen,hchk⟩ := window_of_cert s (by decide : head.offset ≤ head.root)
    (head_valid a (by omega) (ds a (by simp))) (fun b hb => ds b (by simp [hb])) (by omega)
  obtain ⟨t,tp,tlen,tchk⟩ := window_of_cert r (by decide : tail.offset ≤ tail.root)
    (tail_valid d (dr d (by simp))) (fun b hb => dr b (by simp [hb])) (by omega)
  rw [←es] at hp hchk
  rw [←er] at tp tchk
  obtain ⟨rest,ew⟩ := tp
  have hs : h.reverse <:+ w := by simpa using hp.reverse
  have rs : rest <:+ w := ⟨t,ew⟩
  have len := congrArg List.length ew
  simp only [List.length_append] at len
  obtain ⟨m,em⟩ := List.suffix_of_suffix_length_le hs rs (by simp; omega)
  refine ⟨h,m,t,?_,?_,tlen,hchk,tchk⟩
  · simpa only [List.append_assoc] using ew.symm.trans (congrArg (t++·) em.symm)
  · have := congrArg List.length em
    simp only [List.length_append,List.length_reverse] at this
    omega
end SinglePass

namespace SinglePass
theorem trim_zeros (w : List ℕ) :
    ∃ k, w = List.replicate k 0 ++ trimLeading w := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons a r ih =>
    by_cases hz : a = 0
    · subst a
      obtain ⟨k,h⟩ := ih
      exact ⟨k+1,by simpa [List.replicate_succ,trimLeading] using congrArg (0::·) h⟩
    · exact ⟨0,by simp [trimLeading,hz]⟩

theorem suffix_after_trim {u w : List ℕ} (pref : u <+: w.reverse) (width : u.length ≤ 9) :
    u <+: (trimLeading w).reverse ++ List.replicate 9 0 := by
  obtain ⟨k,h⟩ := trim_zeros w
  have E := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_replicate] at E
  let v := (trimLeading w).reverse
  change w.reverse = v ++ List.replicate k 0 at E
  rw [E] at pref
  change u <+: v ++ List.replicate 9 0
  have extend (a b : ℕ) (ab : a ≤ b) : v ++ List.replicate a 0 <+: v ++ List.replicate b 0 := by
    refine ⟨List.replicate (b-a) 0,?_⟩
    rw [List.append_assoc,←List.replicate_add,show a+(b-a)=b by omega]
  by_cases hk : k ≤ 9
  · exact pref.trans (extend _ _ hk)
  · apply List.prefix_of_prefix_length_le pref (extend _ _ (by omega))
    simp; omega

theorem separated_pieces (h m t : List ℕ) (hm : 0 < m.length) :
    let full := scan none (h ++ m ++ t) none
    trimLeading (scan none h m.head?) <+: trimLeading full ∧
    scan none t.reverse m.getLast? <+: full.reverse := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil (show m ≠ [] by rintro rfl; simp at hm)
  obtain ⟨y,hy⟩ : ∃ y, (x::xs).getLast? = some y := by
    cases e : (x::xs).getLast? <;> simp_all
  dsimp only
  rw [List.append_assoc,scan_append,scan_append (h.getLast?.or none) none (x::xs) t]
  simp only [List.cons_append,List.head?_cons,Option.or_none,Option.some_or,hy]
  constructor
  · exact trimLeading_prefix (List.prefix_append _ _)
  · rw [scan_reverse, List.reverse_append, List.reverse_append]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
end SinglePass

namespace SinglePass
open OMA.S_oeis_a306384

theorem padded_digits (w : List ℕ) (valid : ∀ a ∈ w, a < 10) :
    ∀ a ∈ padded w, a < 10 := by
  intro a ha
  obtain hw | hz := List.mem_append.mp ha
  · exact valid a hw
  · have eq : a = 0 := (List.mem_replicate.mp hz).2
    omega

theorem window_descent (n : ℕ) (h m t : List ℕ)
    (ew : Nat.digits 10 n = t ++ m ++ h.reverse)
    (gap : 2 ≤ m.length) (tw : t.length ≤ 9)
    (headOK : localCheck head true (worst head (padded (Nat.digits 10 n).reverse)) h = true)
    (tailOK : localCheck tail false (worst tail (padded (Nat.digits 10 n))) t = true) :
    rank (f n) < rank n := by
  let tc := doubleColumns 0 t
  let mc := doubleColumns tc.2 m
  let hd := (doubleHeadLE mc.2 h.reverse).reverse
  let md := mc.1.reverse
  let td := tc.1.reverse
  have valid : ∀ a ∈ t++m++h.reverse, a < 10 := fun a ha =>
    Nat.digits_lt_base (by decide : 2 ≤ 10) (ew ▸ ha)
  have carryT : tc.2 ≤ 1 := doubleColumns_carry (by decide) (fun d ht => valid d (by simp [ht]))
  have carryM : mc.2 ≤ 1 := doubleColumns_carry carryT (fun d hm => valid d (by simp [hm]))
  have dbl : (doubleHeadLE 0 (Nat.digits 10 n)).reverse = hd ++ md ++ td := by
    rw [ew,List.append_assoc,doubleHeadLE_append,doubleHeadLE_append]
    simp only [List.reverse_append,hd,md,td,tc,mc]
  let full := scan none (hd++md++td) none
  let hout := trimLeading (scan none hd md.head?)
  let tout := scan none td.reverse md.getLast?
  have out : (Nat.digits 10 (f n)).reverse = trimLeading full := by
    rw [next_word,dbl]
  have ls : md.length = m.length := by simp [md,mc,doubleColumns_length]
  have lt : td.length = t.length := by simp [td,tc,doubleColumns_length]
  have plen : (Nat.digits 10 (f n)).length = (trimLeading full).length := by simpa using congrArg List.length out
  have parts := separated_pieces hd md td (by omega)
  have hr : hout <+: padded (Nat.digits 10 (f n)).reverse :=
    (show hout <+: (Nat.digits 10 (f n)).reverse by rw [out]; exact parts.1).trans (List.prefix_append _ _)
  have tlen : tout.length ≤ 9 := by
    have := (scan_sublist none md.getLast? td.reverse).length_le
    simp only [List.length_reverse] at this
    exact this.trans (lt ▸ tw)
  have tr : tout <+: padded (Nat.digits 10 (f n)) := by
    have rev := List.reverse_eq_iff.mp out
    unfold padded
    rw [rev]
    exact suffix_after_trim parts.2 tlen
  have vd : ∀ a ∈ Nat.digits 10 (f n), a < 10 := fun a ha => Nat.digits_lt_base (by decide) ha
  have hmax := worst_prefix head_bounds hr (padded_digits _ (fun d h => vd _ (List.mem_reverse.mp h)))
  have tmax := worst_prefix tail_bounds tr (padded_digits _ vd)
  have hh := check_piece head true _ h mc.2 (by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp carryM with z | o; exact Or.inl z; exact Or.inr ⟨rfl,o⟩) md.head? headOK
  have tt := check_piece tail false _ t 0 (Or.inl rfl) md.getLast? tailOK
  change decide (96*hout.length + worst head hout ≤ 96*(h.length + lostSingleton hd md.head?) +
    worst head (padded (Nat.digits 10 n).reverse) + 19) = true at hh
  have tdeq : td.reverse = (doubleColumns 0 t).1 := by simp [td,tc]
  have tineq : 5*tout.length + worst tail tout + 1 ≤ 5*(t.length + lostSingleton td.reverse md.getLast?) +
    worst tail (padded (Nat.digits 10 n)) := by
    simpa only [tout,tdeq,boundPiece,retainedPiece,doubledPiece,Bool.false_eq_true,if_false,decide_eq_true_eq] using tt
  have hineq := of_decide_eq_true hh
  have loss := separated_length hd md td (by omega)
  have revscan := congrArg List.length (scan_reverse md.getLast? none td)
  simp only [List.length_reverse] at revscan
  change (scan none td.reverse md.getLast?).length = _ at revscan
  change (trimLeading full).length + _ + _ ≤ hout.length + md.length + _ at loss
  change tout.length = _ at revscan
  have inlen := congrArg List.length ew
  simp only [List.length_append,List.length_reverse] at inlen
  dsimp only [rank]
  omega

theorem large_descent (n : ℕ) (long : 17 ≤ (Nat.digits 10 n).length) : rank (f n) < rank n := by
  obtain ⟨h,m,t,ew,gap,tw,hc,tc⟩ := large_windows n long
  exact window_descent n h m t ew gap tw hc tc
end SinglePass

namespace SinglePass
open OMA.S_oeis_a306384

def lowBound (t : Table) (u : List ℕ) : ℕ :=
  let n := readNode t t.root u
  if n < t.offset then n else 0

theorem low_prefix (t : Table) {u v : List ℕ} (pref : u <+: v) :
    lowBound t u ≤ worst t v := by
  obtain ⟨s,rfl⟩ := pref
  unfold lowBound worst
  dsimp only
  rw [read_join]
  split
  · rename_i h
    rw [read_leaf t h]
    simp [ceiling,h]
  · omega

def headKept (h t : List ℕ) : List ℕ :=
  scan none (doubledPiece true (doubleColumns 0 t).2 h) (doubledPiece false 0 t).getLast?

def tailKept (h t : List ℕ) : List ℕ :=
  scan none (doubledPiece false 0 t) (doubledPiece true (doubleColumns 0 t).2 h).getLast?

theorem next_halves (n : ℕ) (h t : List ℕ) (raw : Nat.digits 10 n = t ++ h.reverse) :
    (Nat.digits 10 (f n)).reverse = trimLeading (headKept h t ++ (tailKept h t).reverse) := by
  rw [next_word,raw,doubleHeadLE_append,List.reverse_append,scan_append]
  simp only [List.head?_reverse,Option.or_none]
  unfold headKept tailKept doubledPiece
  simp only [Bool.true_eq,if_true,Bool.false_eq_true,if_false]
  rw [←scan_reverse]

def cutHeadGain (h hx : List ℕ) (inward output : List ℕ) : ℤ :=
  (480*h.length + 5*lowBound head (h++inward) : ℕ) -
    (480*(trimLeading hx).length + 5*worst head (trimLeading (hx++output)) : ℕ)
def cutTailGain (t tx : List ℕ) (output : List ℕ) : ℤ :=
  (480*t.length + 96*lowBound tail t : ℕ) -
    (480*tx.length + 96*worst tail ((tx++output).take 9) : ℕ)

theorem cut_descent (n : ℕ) (h t inward hi lo : List ℕ) (raw : Nat.digits 10 n = t++h.reverse)
    (ih : inward <+: t.reverse) (oh : hi <+: (tailKept h t).reverse)
    (ot : lo <+: (headKept h t).reverse)
    (ok : 0 < cutHeadGain h (headKept h t) inward hi + cutTailGain t (tailKept h t) lo) :
    rank (f n) < rank n := by
  let hx := headKept h t
  let tx := tailKept h t
  have full := next_halves n h t raw
  change _ = trimLeading (hx++tx.reverse) at full
  have hprefix (a : List ℕ) {u v : List ℕ} (p : u <+: v) : a++u <+: a++v := by
    obtain ⟨s,rfl⟩ := p
    exact ⟨s,List.append_assoc _ _ _⟩
  have hb : lowBound head (h++inward) ≤ worst head (padded (Nat.digits 10 n).reverse) := by
    apply low_prefix
    rw [raw,List.reverse_append,List.reverse_reverse]
    exact (hprefix _ ih).trans (List.prefix_append _ _)
  have tb : lowBound tail t ≤ worst tail (padded (Nat.digits 10 n)) := by
    apply low_prefix
    rw [raw]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have vd : ∀ a ∈ Nat.digits 10 (f n), a < 10 := fun a ha => Nat.digits_lt_base (by decide) ha
  have ho : worst head (padded (Nat.digits 10 (f n)).reverse) ≤ worst head (trimLeading (hx++hi)) := by
    apply worst_prefix head_bounds _ (padded_digits _ (fun d hd => vd _ (List.mem_reverse.mp hd)))
    rw [full]
    exact (trimLeading_prefix (hprefix hx oh)).trans (List.prefix_append _ _)
  have tailpr : (tx++lo).take 9 <+: (hx++tx.reverse).reverse := by
    simp only [List.reverse_append,List.reverse_reverse]
    exact (List.take_prefix 9 _).trans (hprefix tx ot)
  have to' : worst tail (padded (Nat.digits 10 (f n))) ≤ worst tail ((tx++lo).take 9) := by
    apply worst_prefix tail_bounds _ (padded_digits _ vd)
    unfold padded
    rw [List.reverse_eq_iff.mp full]
    exact suffix_after_trim tailpr (by simp)
  have ol := trim_append_bound hx tx.reverse
  have olen : (Nat.digits 10 (f n)).length = (trimLeading (hx++tx.reverse)).length := by simpa using congrArg List.length full
  simp only [List.length_reverse] at ol
  have il := congrArg List.length raw
  simp only [List.length_reverse,List.length_append] at il
  change 0 < cutHeadGain h hx inward hi + cutTailGain t tx lo at ok
  simp only [cutHeadGain,cutTailGain,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ok
  dsimp only [rank]
  omega

end SinglePass

namespace SinglePass
open OMA.S_oeis_a306384

theorem no_extra {w : List ℕ} {r : Option ℕ} (h : w.getLast? ≠ r) :
    lostSingleton w r = 0 := by
  obtain same | other := boundary_modes w r
  · simp [lostSingleton,same]
  · exact (h other.symm).elim

theorem one_length (h t : List ℕ) (x : ℕ)
    (diff : h.getLast? ≠ some x ∨ t.head? ≠ some x) :
    (trimLeading (scan none (h ++ [x] ++ t) none)).length +
      lostSingleton h (some x) + lostSingleton t.reverse (some x) ≤
      (trimLeading (scan none h (some x))).length + [x].length +
        (scan (some x) t none).length := by
  have eh := right_window_loss none h (some x)
  have et := right_window_loss none t.reverse (some x)
  change lostSingleton h (some x) ≤ _ at eh
  change lostSingleton t.reverse (some x) ≤ _ at et
  rw [List.getLast?_reverse] at et
  have mid : (scan h.getLast? [x] t.head?).length + lostSingleton h (some x) +
      lostSingleton t.reverse (some x) ≤ 1 := by
    rcases diff with hl | hr
    · have h0 := no_extra hl
      by_cases eq : t.head? = some x
      · have hb := et.trans (charge_le_one _ _)
        simp [scan,eq,Option.or_none,h0]; omega
      · have t0 := no_extra (show t.reverse.getLast? ≠ some x by simpa using eq)
        simp [scan,hl,eq,Option.or_none,h0,t0]
    · have t0 := no_extra (show t.reverse.getLast? ≠ some x by simpa using hr)
      by_cases eq : h.getLast? = some x
      · have hb := eh.trans (charge_le_one _ _)
        simp [scan,eq,t0]; omega
      · simp [scan,eq,hr,Option.or_none,t0,no_extra eq]
  have dec : scan none (h ++ [x] ++ t) none = scan none h (some x) ++
      (scan h.getLast? [x] t.head? ++ scan (some x) t none) := by
    rw [List.append_assoc,scan_append,scan_append (h.getLast?.or none) none [x] t]
    simp
  rw [dec]
  have tr := trim_append_bound (scan none h (some x)) (scan h.getLast? [x] t.head? ++ scan (some x) t none)
  simp only [List.length_append,List.length_cons,List.length_nil] at *
  omega
end SinglePass

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/139983 (PianothShaveck).
-- The packed doubling and single-pass digit compaction are reused here.
namespace SinglePass
def indexedPass (left right : Option ℕ) (u : List ℕ) : List ℕ :=
  ((List.range u.length).filter fun i => decide (
    (if i = 0 then left ≠ some (u.getD i 0) else u.getD (i - 1) 0 ≠ u.getD i 0) ∧
    (if i + 1 = u.length then right ≠ some (u.getD i 0) else u.getD (i + 1) 0 ≠ u.getD i 0)
  )).map fun i => u.getD i 0

theorem indexedPass_cons (left right : Option ℕ) (a : ℕ) (u : List ℕ) :
    indexedPass left right (a :: u) =
      if left = some a ∨ u.head?.or right = some a then indexedPass (some a) right u
      else a :: indexedPass (some a) right u := by
  have prev (i : ℕ) :
      ((a :: u).getD i 0 ≠ u.getD i 0) =
        (if i = 0 then some a ≠ some (u.getD i 0) else u.getD (i - 1) 0 ≠ u.getD i 0) := by
    cases i <;> simp [List.getD]
  have first :
      (if 0 = u.length then right ≠ some a else u.getD 0 0 ≠ a) =
        (u.head?.or right ≠ some a) := by
    cases u <;> simp [List.getD]
  unfold indexedPass
  simp only [List.length_cons, List.range_succ_eq_map (n := u.length),
    List.filter_cons, List.filter_map, List.getD_cons_zero, List.getD_cons_succ,
    first, Function.comp_def, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
    Nat.succ_eq_add_one, Nat.add_left_inj, prev, ite_true]
  by_cases h : left = some a ∨ u.head?.or right = some a
  · have hn : ¬(left ≠ some a ∧ u.head?.or right ≠ some a) := by tauto
    rw [if_pos h, if_neg (fun hh => hn (of_decide_eq_true hh)), List.map_map]
    rfl
  · have hp : left ≠ some a ∧ u.head?.or right ≠ some a := not_or.mp h
    rw [if_neg h, if_pos (decide_eq_true hp), List.map_cons, List.map_map]
    rfl

theorem indexedPass_eq_scan (left right : Option ℕ) (u : List ℕ) :
    indexedPass left right u = scan left u right := by
  induction u generalizing left with
  | nil => simp [indexedPass, scan]
  | cons a u ih =>
    rw [indexedPass_cons, scan.eq_2 left right a, ih]

def indexedSingle (L : List ℕ) : List ℕ :=
  ((List.range L.length).filter fun i =>
      (i = 0 ∨ L.getD (i - 1) 0 ≠ L.getD i 0) ∧ (i + 1 = L.length ∨ L.getD (i + 1) 0 ≠ L.getD i 0)).map
    fun i => L.getD i 0
theorem localPass_eq_pass (w : List ℕ) : localPass w = indexedSingle w := by
  rw [localPass, ← indexedPass_eq_scan]
  unfold indexedPass indexedSingle
  congr 1
  apply congrArg (fun f => List.filter f (List.range w.length))
  funext i
  by_cases h₁ : i = 0 <;> by_cases h₂ : i + 1 = w.length <;> simp [h₁, h₂]
end SinglePass
section

namespace SinglePass.Packed


structure State where
  b0 : ℕ
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  occupied : ℕ
  deriving Inhabited

abbrev index (l j : ℕ) : ℕ := 17*l+j

def nibble (a b c d : Bool) : ℕ :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

def State.digit (s : State) (i : ℕ) : ℕ :=
  nibble (s.b0.testBit i) (s.b1.testBit i) (s.b2.testBit i) (s.b3.testBit i)



def Represents (s : State) (l : ℕ) (slot : ℕ → Option ℕ) : Prop :=
  ∀ j < 17, s.occupied.testBit (index l j) = (slot j).isSome ∧
    s.digit (index l j) = (slot j).getD 0

def Dense (s : State) (l : ℕ) (w : List ℕ) : Prop :=
  w.length ≤ 17 ∧ Represents s l (fun j => w[j]?)

theorem slotOcc (w : List ℕ) (j : ℕ) : (w[j]?).isSome = decide (j < w.length) := by
  by_cases h : j < w.length
  · simp [h]
  · simp [h]

def diff (a b : ℕ) : ℕ := a &&& (a ^^^ b)

@[simp] theorem diff_testBit (a b i : ℕ) :
    (diff a b).testBit i = (a.testBit i && !b.testBit i) := by
  simp only [diff, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl



private def tileRef : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, p => p ||| (tileRef n p <<< 17)

private theorem tileRef_bit {p : ℕ} (hp : p < 2^17) (n l j : ℕ) (hj : j < 17) :
    (tileRef n p).testBit (index l j) = (decide (l < n) && p.testBit j) := by
  induction n generalizing l with
  | zero => simp [tileRef]
  | succ n ih =>
    rw [tileRef, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases l with
    | zero =>
      simp [index, show ¬17 ≤ j by omega]
    | succ l =>
      have idx : 17*(l+1)+j-17 = 17*l+j := by omega
      have large : 17 ≤ 17*(l+1)+j := by omega
      have z := Nat.testBit_lt_two_pow (i := 17*(l+1)+j)
        (hp.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      simpa [index, idx, large, z] using ih l

private def cellsRecursive : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+2^17*cellsRecursive n

private theorem cells_mul (n : ℕ) :
    cellsRecursive n*(2^17-1)+1 = (2^17)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      cellsRecursive (n+1)*(2^17-1)+1 =
          2^17*(cellsRecursive n*(2^17-1)) + ((2^17-1)+1) := by
            rw [cellsRecursive]
            ring
      _ = 2^17*(cellsRecursive n*(2^17-1)+1) := by
        rw [show ((2:ℕ)^17-1)+1=2^17 by decide]
        ring
      _ = (2^17)^(n+1) := by rw [ih, pow_succ (2^17) n]; ac_rfl


def tile (lanes p : ℕ) : ℕ := p * ((2^(17*lanes)-1)/(2^17-1))

private theorem tile_eq_ref {p : ℕ} (small : p < 2^17) (lanes : ℕ) :
    tile lanes p = tileRef lanes p := by
  have eq : 2^(17*lanes)-1 = cellsRecursive lanes*(2^17-1) := by
    have e := cells_mul lanes
    rw [← pow_mul] at e
    omega
  unfold tile
  rw [eq, Nat.mul_div_cancel _ (by decide : 0 < (2:ℕ)^17-1)]
  clear eq
  induction lanes with
  | zero => simp [tileRef,cellsRecursive]
  | succ n ih =>
    rw [cellsRecursive, tileRef, ← ih, Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 17) small, Nat.shiftLeft_eq]
    ring

theorem tile_bit {p : ℕ} (hp : p < 2^17) (n l j : ℕ) (hj : j < 17) :
    (tile n p).testBit (index l j) = (decide (l < n) && p.testBit j) := by
  rw [tile_eq_ref hp]
  exact tileRef_bit hp n l j hj

def column (lanes j : ℕ) : ℕ := tile lanes (2^j)

@[simp] theorem column_bit {lanes l j k : ℕ} (hj : j < 17) (hk : k < 17) :
    (column lanes k).testBit (index l j) = (decide (l < lanes) && decide (k = j)) := by
  unfold column
  rw [tile_bit (Nat.pow_lt_pow_right (by decide : 1 < 2) hk) _ _ _ hj, Nat.testBit_two_pow]

def carry (s : State) : ℕ := s.b3 ||| (s.b2 &&& (s.b1 ||| s.b0))

private theorem decimal_table (a b c d e : Bool) :
    nibble a b c d < 10 →
    (d || (c && (b || a))).toNat = (2*nibble a b c d+e.toNat)/10 ∧
    nibble e (a ^^ (d || (c && (b || a))))
      (b ^^ (!a && (d || (c && (b || a)))))
      (c ^^ ((a || b) && (d || (c && (b || a))))) =
      (2*nibble a b c d+e.toNat)%10 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem carry_at {s : State} {i : ℕ} (h : s.digit i < 10) (e : Bool) :
    ((carry s).testBit i).toNat = (2*s.digit i + e.toNat)/10 := by
  simpa [carry, State.digit] using
    (decimal_table (s.b0.testBit i) (s.b1.testBit i)
      (s.b2.testBit i) (s.b3.testBit i) e h).1

def incoming (lanes : ℕ) (s : State) : ℕ := diff (carry s <<< 1) (column lanes 0)

theorem incoming_bit {lanes l j : ℕ} (hl : l < lanes) (hj : j < 17) (s : State) :
    (incoming lanes s).testBit (index l j) =
      if j = 0 then false else (carry s).testBit (index l (j-1)) := by
  unfold incoming
  rw [diff_testBit, column_bit hj (by decide : 0 < 17), Nat.testBit_shiftLeft]
  by_cases z : j = 0
  · simp [z, hl]
  · have ge : 1 ≤ index l j := by dsimp [index]; omega
    have idx : index l j - 1 = index l (j - 1) := by dsimp [index]; omega
    simp [z, Ne.symm z, hl, ge, idx]

def doubled (lanes : ℕ) (s : State) : State :=
  let c := carry s
  let e := incoming lanes s
  ⟨e, s.b0 ^^^ c, s.b1 ^^^ diff c s.b0,
    s.b2 ^^^ ((s.b0 ||| s.b1) &&& c), s.occupied ||| e⟩

theorem doubled_digit {s : State} {i lanes : ℕ} (valid : s.digit i < 10) :
    (doubled lanes s).digit i =
      (2*s.digit i + ((incoming lanes s).testBit i).toNat)%10 := by
  have h := (decimal_table (s.b0.testBit i) (s.b1.testBit i)
    (s.b2.testBit i) (s.b3.testBit i) ((incoming lanes s).testBit i) valid).2
  simpa [doubled, State.digit, carry, Bool.and_comm] using h

@[simp] theorem doubled_occ (s : State) (lanes i : ℕ) :
    (doubled lanes s).occupied.testBit i =
      (s.occupied.testBit i || (incoming lanes s).testBit i) := by
  simp [doubled]

def overflow (lanes : ℕ) (s : State) : ℕ := carry s &&& column lanes 16

@[simp] theorem overflow_bit {lanes l j : ℕ} (hl : l < lanes) (hj : j < 17) (s : State) :
    (overflow lanes s).testBit (index l j) =
      ((carry s).testBit (index l j) && decide (16 = j)) := by
  simp [overflow, column_bit hj (by decide : 16 < 17), hl]

def twice (lanes : ℕ) (s : State) : Option State :=
  if overflow lanes s = 0 then some (doubled lanes s) else none

theorem overflow_detected {lanes l : ℕ} (hl : l < lanes) {s : State}
    (h : (carry s).testBit (index l 16) = true) : twice lanes s = none := by
  have b := overflow_bit hl (by decide : 16 < 17) s
  have nz : overflow lanes s ≠ 0 := by
    intro z
    simp [z, h] at b
  simp [twice, nz]

end SinglePass.Packed



namespace SinglePass.Packed

private theorem nibble_inj (a b c d e f g h : Bool) :
    (nibble a b c d == nibble e f g h) =
      (!(a ^^ e) && !(b ^^ f) && !(c ^^ g) && !(d ^^ h)) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;> decide

theorem nibble_zero (a b c d : Bool) (h : nibble a b c d = 0) :
    a = false ∧ b = false ∧ c = false ∧ d = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [nibble] at h ⊢

def rightMask (lanes : ℕ) : ℕ := tile lanes (2^16-1)

@[simp] theorem rightMask_bit {lanes l j : ℕ} (hl : l < lanes) (hj : j < 17) :
    (rightMask lanes).testBit (index l j) = decide (j < 16) := by
  unfold rightMask
  rw [tile_bit (by decide) _ _ _ hj, Nat.testBit_two_pow_sub_one]
  simp [hl]

def matchRight (lanes : ℕ) (s : State) : ℕ :=
  diff (s.occupied &&& (s.occupied >>> 1) &&& rightMask lanes)
    ((s.b0 ^^^ (s.b0 >>> 1)) ||| (s.b1 ^^^ (s.b1 >>> 1)) |||
     (s.b2 ^^^ (s.b2 >>> 1)) ||| (s.b3 ^^^ (s.b3 >>> 1)))

private theorem matchRight_bit {lanes l j : ℕ} (hl : l < lanes) (hj : j < 17) (s : State) :
    (matchRight lanes s).testBit (index l j) =
      (s.occupied.testBit (index l j) && s.occupied.testBit (index l (j+1)) &&
        decide (j < 16) && (s.digit (index l j) == s.digit (index l (j+1)))) := by
  simp only [matchRight, diff_testBit, Nat.testBit_and, Nat.testBit_shiftRight, rightMask_bit hl hj,
    Nat.testBit_or, Nat.testBit_xor, State.digit, nibble_inj, Bool.not_or, Bool.and_assoc]
  rw [show 1 + index l j = index l (j+1) by dsimp [index]; omega]

def pairAt (w : List ℕ) (j : ℕ) : Bool :=
  (w[j]?).isSome && (w[j+1]?).isSome && ((w[j]?).getD 0 == (w[j+1]?).getD 0)

theorem matchRight_dense {lanes l j : ℕ} (hl : l < lanes) (hj : j < 17)
    {s : State} {w : List ℕ} (r : Dense s l w) :
    (matchRight lanes s).testBit (index l j) = pairAt w j := by
  rw [matchRight_bit hl hj]
  by_cases h : j < 16
  · obtain ⟨occ, a⟩ := r.2 j hj
    obtain ⟨occ', b⟩ := r.2 (j+1) (by omega)
    rw [occ, occ', a, b]
    simp [h, pairAt]
  · have len : w.length ≤ j+1 := by have := r.1; omega
    simp [pairAt, h, List.getElem?_eq_none_iff.mpr len]

def deleted (lanes : ℕ) (s : State) : ℕ :=
  let m := matchRight lanes s
  m ||| (m <<< 1)

def eraseMask (s : State) (m : ℕ) : State :=
  ⟨diff s.b0 m, diff s.b1 m, diff s.b2 m, diff s.b3 m, diff s.occupied m⟩

def keptSlot (w : List ℕ) (j : ℕ) : Option ℕ :=
  if pairAt w j || (if j=0 then false else pairAt w (j-1))
  then none else w[j]?

private theorem deleted_bit {lanes l j : ℕ} (hl : l < lanes) (hj : j < 17)
    {s : State} {w : List ℕ} (r : Dense s l w) :
    (deleted lanes s).testBit (index l j) =
      (pairAt w j || (if j=0 then false else pairAt w (j-1))) := by
  simp only [deleted, Nat.testBit_or, matchRight_dense hl hj r, Nat.testBit_shiftLeft]
  by_cases z : j=0
  · subst j
    cases l with
    | zero => simp
    | succ l =>
      have idx : index (l+1) 0 - 1 = index l 16 := by dsimp [index]; omega
      have hl' : l < lanes := by omega
      have noCross := matchRight_bit hl' (by decide : 16 < 17) s
      simp only [show ¬(16:ℕ)<16 by decide, decide_false, Bool.and_false, Bool.false_and] at noCross
      rw [idx, noCross]
      simp
  · have ge : 1 ≤ index l j := by dsimp [index]; omega
    have idx : index l j - 1 = index l (j-1) := by dsimp [index]; omega
    simp [ge, idx, z, matchRight_dense hl (show j-1 < 17 by omega) r]



theorem erase_represents {lanes l : ℕ} (hl : l < lanes)
    {s : State} {w : List ℕ} (r : Dense s l w) :
    Represents (eraseMask s (deleted lanes s)) l (keptSlot w) := by
  intro j hj
  have mask := deleted_bit hl hj r
  obtain ⟨occ,val⟩ := r.2 j hj
  unfold keptSlot
  cases eq : (pairAt w j || if j=0 then false else pairAt w (j-1))
  · simp only [eq, Bool.false_eq_true, if_false] at *
    constructor
    · simp [eraseMask, mask, occ]
    · simpa [eraseMask, mask, State.digit] using val
  · have clear := mask.trans eq
    simp only [if_true, eraseMask, State.digit, diff_testBit, clear,
      Bool.not_true, Bool.and_false, Option.isSome_none, Option.getD_none]
    decide

end SinglePass.Packed



namespace SinglePass.Packed



def spread : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => let p := spread k x; p ||| (p <<< (2^k))

private theorem spread_bit {x : ℕ}
    (stripe : ∀ l j, j < 17 → x.testBit (index l j) =
      (decide (j=0) && x.testBit (index l 0)))
    {k : ℕ} (hk : k ≤ 4) (l j : ℕ) (hj : j < 17) :
    (spread k x).testBit (index l j) =
      (decide (j < 2^k) && x.testBit (index l 0)) := by
  induction k generalizing l j with
  | zero =>
    rw [spread, stripe l j hj]
    simp only [pow_zero, Nat.lt_one_iff]
  | succ k ih =>
    have hk' : k ≤ 3 := by omega
    have lo : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
    have hi : 2^k ≤ 8 := Nat.pow_le_pow_right (by decide) hk'
    rw [spread, Nat.testBit_or, Nat.testBit_shiftLeft, ih (by omega) l j hj, pow_succ]
    by_cases a : 2^k ≤ j
    · have loc : index l j - 2^k = index l (j-2^k) := by dsimp [index]; omega
      have global : 2^k ≤ index l j := by dsimp [index]; omega
      rw [loc, ih (by omega) l (j-2^k) (by omega)]
      have iff : j-2^k < 2^k ↔ j < 2^k*2 := by omega
      simp [global, Nat.not_lt.mpr a, iff]
    · have len : j < 2^k*2 := by omega
      have lt : j < 2^k := by omega
      cases l with
      | zero => simp [index, lt, len, a]
      | succ l =>
        have loc : index (l+1) j - 2^k = index l (17+j-2^k) := by dsimp [index]; omega
        have prev : 17+j-2^k < 17 := by omega
        have b : ¬17+j-2^k < 2^k := by omega
        rw [loc, ih (by omega) l _ prev]
        simp [lt, len, b]

def fullSpread (x : Nat) := spread 4 x ||| (x <<< 16)

private theorem fullSpread_bit {x : Nat}
    (stripe : ∀ l j, j < 17 → x.testBit (index l j) =
      (decide (j=0) && x.testBit (index l 0)))
    (l j : Nat) (hj : j < 17) :
    (fullSpread x).testBit (index l j) = x.testBit (index l 0) := by
  rw [fullSpread,Nat.testBit_or,spread_bit stripe (by decide) l j hj,Nat.testBit_shiftLeft]
  by_cases last : j=16
  · subst j
    have a : 16 ≤ index l 16 := by dsimp [index]; omega
    have b : index l 16 - 16 = index l 0 := by dsimp [index]; omega
    simp [a,b]
  · have before : j < 16 := by omega
    have inside : j < 2^4 := by omega
    cases l with
    | zero =>
      have below : ¬16 ≤ index 0 j := by dsimp [index]; omega
      simp [before,below]
    | succ l =>
      have a : 16 ≤ index (l+1) j := by dsimp [index]; omega
      have b : index (l+1) j - 16 = index l (j+1) := by dsimp [index]; omega
      rw [b,stripe l (j+1) (by omega)]
      simp [before,a]



def isolate (lanes c p : ℕ) : ℕ := (p &&& column lanes c) >>> c

private theorem isolate_bit {lanes c l j : ℕ} (hc : c < 17) (hj : j < 17) (p : ℕ) :
    (isolate lanes c p).testBit (index l j) =
      (decide (j = 0) && (decide (l < lanes) && p.testBit (index l c))) := by
  unfold isolate
  rw [Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases small : j+c < 17
  · have eq : c + index l j = index l (j+c) := by dsimp [index]; omega
    rw [eq, column_bit small hc]
    by_cases z : j=0
    · simp [z, Bool.and_comm]
    · have neq : ¬c=j+c := by omega
      simp [z]
  · have eq : c + index l j = index (l+1) (j+c-17) := by dsimp [index]; omega
    have jx : j+c-17 < 17 := by omega
    have neq : ¬c = j+c-17 := by omega
    have z : j≠0 := by omega
    rw [eq, column_bit jx hc]
    simp [neq, z]

def broadcast (lanes c p : ℕ) : ℕ := fullSpread (isolate lanes c p)

theorem broadcast_bit {lanes c l j : ℕ} (hl : l < lanes) (hc : c < 17)
    (hj : j < 17) (p : ℕ) :
    (broadcast lanes c p).testBit (index l j) = p.testBit (index l c) := by
  unfold broadcast
  have stripe l j (h : j < 17) :
      (isolate lanes c p).testBit (index l j) =
        (decide (j=0) && (isolate lanes c p).testBit (index l 0)) := by
    rw [isolate_bit hc h, isolate_bit hc (by decide : 0 < 17)]
    simp
  rw [fullSpread_bit stripe l j hj, isolate_bit hc (by decide : 0 < 17)]
  simp [hl, hj]

def firstFree (lanes : ℕ) (s : State) : ℕ :=
  diff ((s.occupied <<< 1) ||| column lanes 0) s.occupied

private theorem firstFree_bit {lanes l j : ℕ} (hl : l < lanes) (hj : j < 17)
    {s : State} {w : List ℕ} (r : Dense s l w) :
    (firstFree lanes s).testBit (index l j) = decide (j = w.length) := by
  have cur : s.occupied.testBit (index l j) = decide (j < w.length) := by
    exact ((r.2 j hj).1).trans (slotOcc w j)
  simp only [firstFree, diff_testBit, Nat.testBit_or, cur, column_bit hj (by decide : 0 < 17)]
  by_cases z : j=0
  · subst j
    by_cases nil : w.length=0 <;> simp [hl, nil, eq_comm, Nat.pos_of_ne_zero]
  · have pos : 1 ≤ index l j := by dsimp [index]; omega
    have eq : index l j - 1 = index l (j-1) := by dsimp [index]; omega
    have prev : s.occupied.testBit (index l (j-1)) = decide (j-1 < w.length) := by
      exact ((r.2 (j-1) (by omega)).1).trans (slotOcc w (j-1))
    rw [Nat.testBit_shiftLeft, eq, prev]
    have no : decide (0 = j) = false := by simp [Ne.symm z]
    have yes : decide (index l j ≥ 1) = true := by simp only [pos, decide_true]
    simp only [no, yes, Bool.true_and, Bool.and_false, Bool.or_false]
    by_cases eqLen : j = w.length
    · subst j
      have less : w.length - 1 < w.length := by omega
      simp [less]
    · by_cases lt : j < w.length
      · simp [lt, eqLen]
      · have notPrev : ¬j-1 < w.length := by omega
        simp [notPrev, eqLen]


def appendColumn (lanes c : ℕ) (source current : State) : State :=
  let live := firstFree lanes current &&& broadcast lanes c source.occupied
  let set := fun old p => old ||| (live &&& broadcast lanes c p)
  ⟨set current.b0 source.b0, set current.b1 source.b1,
    set current.b2 source.b2, set current.b3 source.b3, current.occupied ||| live⟩

private theorem appendColumn_dense {lanes l c : ℕ} (hl : l < lanes) (hc : c < 17)
    {source current : State} {slot : ℕ → Option ℕ} {w : List ℕ}
    (sourceRep : Represents source l slot) (cur : Dense current l w) (sz : w.length < 17) :
    Dense (appendColumn lanes c source current) l (w ++ (slot c).toList) := by
  have live c' (hj : c' < 17) :
      (firstFree lanes current &&& broadcast lanes c source.occupied).testBit (index l c') =
        (decide (c' = w.length) && (slot c).isSome) := by
    rw [Nat.testBit_and, firstFree_bit hl hj cur, broadcast_bit hl hc hj, (sourceRep c hc).1]
  obtain ⟨oc, dc⟩ := sourceRep c hc
  cases sx : slot c with
  | none =>
    simp only [Option.toList_none, List.append_nil]
    refine ⟨cur.1, fun j hj => ?_⟩
    simpa only [appendColumn, State.digit, Nat.testBit_or, Nat.testBit_and, live j hj, sx,
      Option.isSome_none, Bool.and_false, Bool.false_and, Bool.or_false] using cur.2 j hj
  | some x =>
    simp only [Option.toList_some]
    refine ⟨by simp; omega, fun j hj => ?_⟩
    have lj := live j hj
    rw [sx, Option.isSome_some, Bool.and_true] at lj
    by_cases z : j=w.length
    · subst j
      have old := (cur.2 w.length sz).2
      change current.digit (index l w.length) = (w[w.length]?).getD 0 at old
      have zero : current.digit (index l w.length) = 0 := by simpa using old
      unfold State.digit at zero
      obtain ⟨a,b,c',d⟩ := nibble_zero _ _ _ _ zero
      change _ = ((w ++ [x])[w.length]?).isSome ∧ _ = ((w ++ [x])[w.length]?).getD 0
      simp [appendColumn, State.digit, lj, a, b, c', d, broadcast_bit hl hc sz]
      simpa only [State.digit, sx, Option.getD_some] using dc
    · have eq : (w ++ [x])[j]? = w[j]? := by
        rw [List.getElem?_append]
        by_cases small : j < w.length
        · simp [small]
        · have lt : 0 < j-w.length := by omega
          have ne : j-w.length ≠ 0 := by omega
          simp [small, ne]
      change _ = ((w ++ [x])[j]?).isSome ∧ _ = ((w ++ [x])[j]?).getD 0
      rw [eq]
      simpa only [appendColumn, State.digit, Nat.testBit_or, Nat.testBit_and, lj, z,
        decide_false, Bool.false_and, Bool.or_false] using cur.2 j hj



def compactPrefix (lanes : ℕ) (s : State) : ℕ → State
  | 0 => ⟨0,0,0,0,0⟩
  | j+1 => appendColumn lanes j s (compactPrefix lanes s j)

def compact (lanes : ℕ) (s : State) : State := compactPrefix lanes s 17

def sparseDigits (len : ℕ) (slot : ℕ → Option ℕ) : List ℕ :=
  (List.range len).filterMap slot

theorem compactPrefix_dense {lanes l : ℕ} (hl : l < lanes) {s : State}
    {slot : ℕ → Option ℕ} (r : Represents s l slot) {j : ℕ} (hj : j ≤ 17) :
    Dense (compactPrefix lanes s j) l (sparseDigits j slot) := by
  induction j with
  | zero => exact ⟨by simp [sparseDigits], fun _ _ => by simp [compactPrefix, sparseDigits, State.digit, nibble]⟩
  | succ j ih =>
    have h : j < 17 := by omega
    have size : (sparseDigits j slot).length < 17 :=
      lt_of_le_of_lt (by simpa [sparseDigits] using List.length_filterMap_le (f := slot) (l := List.range j)) h
    have step := appendColumn_dense hl h r (ih (by omega)) size
    have eq : sparseDigits (j+1) slot = sparseDigits j slot ++ (slot j).toList := by
      unfold sparseDigits
      rw [List.range_succ, List.filterMap_append]
      cases e : slot j <;> simp [e]
    rw [eq]
    exact step

theorem compact_dense {lanes l : ℕ} (hl : l < lanes) {s : State}
    {slot : ℕ → Option ℕ} (r : Represents s l slot) :
    Dense (compact lanes s) l (sparseDigits 17 slot) :=
  compactPrefix_dense hl r le_rfl


theorem spread_lane_bit {x l j : ℕ}
    (stripe : ∀ a b, b < 17 → b ≠ 0 → x.testBit (index a b) = false)
    (hj : j < 17) : (fullSpread x).testBit (index l j) = x.testBit (index l 0) := by
  have h a b (hb : b < 17) : x.testBit (index a b) =
      (decide (b=0) && x.testBit (index a 0)) := by
    by_cases z : b=0
    · simp [z]
    · simp [z, stripe a b hb z]
  exact fullSpread_bit h l j hj

end SinglePass.Packed



namespace SinglePass.Packed

open SinglePass

private theorem filterMap_guard {α β : Type*} (p : α → Bool) (f : α → β) (ls : List α) :
    ls.filterMap (fun x => if p x then some (f x) else none) = (ls.filter p).map f := by
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    cases h : p x <;> simp [h, ih]

private theorem keptSlot_none {w : List ℕ} {j : ℕ} (h : w.length ≤ j) :
    keptSlot w j = none := by
  unfold keptSlot
  rw [List.getElem?_eq_none_iff.mpr h]
  simp

private theorem keptSlot_from_condition {w : List ℕ} {j : ℕ} (h : j < w.length) :
    keptSlot w j =
      if (j=0 ∨ w.getD (j-1) 0 ≠ w.getD j 0) ∧
        (j+1=w.length ∨ w.getD (j+1) 0 ≠ w.getD j 0) then some (w.getD j 0) else none := by
  have elem : w[j]? = some (w.getD j 0) := by
    rw [List.getElem?_eq_getElem h, List.getD_eq_getElem w 0 h]
  have nex : j+1 < w.length ↔ j+1 ≠ w.length := by omega
  have right : pairAt w j = true ↔ j+1 < w.length ∧ w.getD j 0 = w.getD (j+1) 0 := by
    simp [pairAt, slotOcc, h, List.getD]
  have left (z : j ≠ 0) :
      pairAt w (j-1) = true ↔ w.getD (j-1) 0 = w.getD j 0 := by
    have prev : j-1 < w.length := by omega
    have idx : j-1+1 = j := by omega
    simp [pairAt, h, prev, idx, List.getD]
  let keep := (j=0 ∨ w.getD (j-1) 0 ≠ w.getD j 0) ∧
    (j+1=w.length ∨ w.getD (j+1) 0 ≠ w.getD j 0)
  have rightNeg : pairAt w j = true ↔ ¬(j+1=w.length ∨ w.getD (j+1) 0 ≠ w.getD j 0) := by
    rw [right, nex, not_or, not_not]
    exact and_congr_right (fun _ => eq_comm)
  have test : (pairAt w j || (if j=0 then false else pairAt w (j-1))) = true ↔ ¬ keep := by
    by_cases z : j=0
    · rw [if_pos z, Bool.or_false, rightNeg]
      unfold keep
      simp only [z, true_or, true_and]
    · rw [if_neg z, Bool.or_eq_true, rightNeg, left z]
      unfold keep
      simp only [z, false_or]
      tauto
  unfold keptSlot
  change (if _ then none else _) = if keep then _ else _
  by_cases good : keep
  · rw [if_neg (fun h => test.mp h good), if_pos good]
    exact elem
  · rw [if_pos (test.mpr good), if_neg good]

theorem sparsePass_eq {w : List ℕ} (len : w.length ≤ 17) :
    sparseDigits 17 (keptSlot w) = localPass w := by
  rw [localPass_eq_pass]
  unfold sparseDigits indexedSingle
  have parts : List.range 17 =
      List.range w.length ++ (List.range (17-w.length)).map (w.length + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le len]
  rw [parts, List.filterMap_append]
  have tail : ((List.range (17-w.length)).map (w.length + ·)).filterMap (keptSlot w) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact keptSlot_none (by omega)
  rw [tail, List.append_nil, ← filterMap_guard]
  apply List.filterMap_congr
  intro j hj
  rw [keptSlot_from_condition (List.mem_range.mp hj)]
  simp only [decide_eq_true_eq]

private theorem sparseDense_eq {w : List ℕ} (len : w.length ≤ 17) :
    sparseDigits 17 (fun i => w[i]?) = w := by
  unfold sparseDigits
  have parts : List.range 17 =
      List.range w.length ++ (List.range (17-w.length)).map (w.length + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le len]
  rw [parts, List.filterMap_append]
  have tail : ((List.range (17-w.length)).map (w.length + ·)).filterMap (fun i => w[i]?) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact List.getElem?_eq_none_iff.mpr (by omega)
  rw [tail, List.append_nil]
  have all (v : List ℕ) : (List.range v.length).filterMap (fun i => v[i]?) = v := by
    induction v with
    | nil => rfl
    | cons d v ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
      exact congrArg (d::·) ih
  exact all w


def passPacked (lanes : ℕ) (s : State) : State :=
  compact lanes (eraseMask s (deleted lanes s))

theorem passPacked_dense {lanes l : ℕ} (hl : l < lanes) {s : State} {w : List ℕ}
    (r : Dense s l w) : Dense (passPacked lanes s) l (localPass w) := by
  have h := compact_dense hl (erase_represents hl r)
  rwa [sparsePass_eq r.1] at h

end SinglePass.Packed
namespace SinglePass.Packed
open SinglePass (doubleColumns doubleHeadLE)

private theorem getDigit_lt {w : List ℕ} (valid : ∀ d ∈ w, d < 10) (j : ℕ) :
    (w[j]?).getD 0 < 10 := by
  cases e : w[j]? with
  | none => simp
  | some d => simpa [e] using valid d (List.mem_of_getElem? e)

private theorem doubleHeadLE_cons (c a : ℕ) (w : List ℕ) :
    doubleHeadLE c (a::w) =
      (2*a+c)%10 :: doubleHeadLE ((2*a+c)/10) w := by
  simp [doubleHeadLE, doubleColumns]
  rfl

private def columnCarry (c : ℕ) (w : List ℕ) (j : ℕ) : ℕ :=
  if j=0 then c else (w[j-1]?).getD 0 / 5

private theorem doubleHeadLE_slot {c : ℕ} (hc : c ≤ 1) {w : List ℕ}
    (valid : ∀ d ∈ w, d < 10) (j : ℕ) :
    (doubleHeadLE c w)[j]? =
      if j < w.length ∨ columnCarry c w j ≠ 0
      then some ((2*(w[j]?).getD 0 + columnCarry c w j)%10)
      else none := by
  induction w generalizing c j with
  | nil =>
    cases j with
    | zero =>
      have hm : c%10 = c := Nat.mod_eq_of_lt (by omega)
      by_cases z : c = 0 <;> simp [doubleHeadLE, doubleColumns, columnCarry, z, hm]
    | succ j =>
      by_cases z : c = 0 <;> simp [doubleHeadLE, doubleColumns, columnCarry, z]
  | cons a w ih =>
    have ha := valid a (by simp)
    have hv (d : ℕ) (hm : d ∈ w) := valid d (by simp [hm])
    have carry : (2*a+c)/10 ≤ 1 := by omega
    rw [doubleHeadLE_cons]
    cases j with
    | zero => simp [columnCarry]
    | succ j =>
      simp only [List.getElem?_cons_succ, List.length_cons, Nat.succ_lt_succ_iff]
      rw [ih carry hv]
      cases j with
      | zero =>
        have e : (2*a+c)/10 = a/5 := by omega
        simp [columnCarry, e]
      | succ j => simp [columnCarry]

private theorem lane_carry {s : State} {l : ℕ} {w : List ℕ}
    (r : Dense s l w) (valid : ∀ d ∈ w, d < 10) {j : ℕ} (hj : j < 17) (e : Bool) :
    ((carry s).testBit (index l j)).toNat = (w[j]?).getD 0 / 5 := by
  have digit := (r.2 j hj).2
  have hd := getDigit_lt valid j
  change s.digit (index l j) = (w[j]?).getD 0 at digit
  rw [carry_at (by rw [digit]; exact hd) e, digit]
  have : e.toNat ≤ 1 := by cases e <;> decide
  omega

private theorem lane_incoming {s : State} {lanes l : ℕ} {w : List ℕ}
    (hl : l < lanes) (r : Dense s l w) (valid : ∀ d ∈ w, d < 10) {j : ℕ} (hj : j < 17) :
    ((incoming lanes s).testBit (index l j)).toNat = columnCarry 0 w j := by
  rw [incoming_bit hl hj, columnCarry]
  by_cases z : j=0
  · simp [z]
  · simp only [z, if_false]
    exact lane_carry r valid (by omega) false



theorem lane_overflow {s : State} {lanes l : ℕ} {w : List ℕ}
    (hl : l < lanes) (r : Dense s l w) (valid : ∀ d ∈ w, d < 10)
    (h : 5 ≤ (w[16]?).getD 0) :
    twice lanes s = none := by
  apply overflow_detected hl
  have hc := lane_carry r valid (j := 16) (by decide) false
  have nz : (w[16]?).getD 0 / 5 ≠ 0 := by omega
  cases e : (carry s).testBit (index l 16)
  · exact (nz (by simpa only [e, Bool.toNat_false] using hc.symm)).elim
  · rfl



theorem twice_dense {s out : State} {lanes l : ℕ} {w : List ℕ}
    (hl : l < lanes) (r : Dense s l w) (valid : ∀ d ∈ w, d < 10)
    (step : twice lanes s = some out) :
    Dense out l (doubleHeadLE 0 w) := by
  unfold twice at step
  split at step
  · rename_i noOverflow
    cases step
    have last : (w[16]?).getD 0 / 5 = 0 := by
      have bit := overflow_bit hl (by decide : 16 < 17) s
      rw [noOverflow] at bit
      have carryZero : (carry s).testBit (index l 16) = false := by simpa using bit.symm
      simpa [carryZero] using (lane_carry r valid (j := 16) (by decide) false).symm
    constructor
    · apply List.getElem?_eq_none_iff.mp
      rw [doubleHeadLE_slot (by decide : 0 ≤ 1) valid 17]
      have hlen : ¬17 < w.length := by have := r.1; omega
      simp [hlen, columnCarry, last]
    · intro j hj
      obtain ⟨occ,dig⟩ := r.2 j hj
      change s.occupied.testBit (index l j) = (w[j]?).isSome at occ
      change s.digit (index l j) = (w[j]?).getD 0 at dig
      change _ = ((doubleHeadLE 0 w)[j]?).isSome ∧ _ = ((doubleHeadLE 0 w)[j]?).getD 0
      have e := lane_incoming hl r valid hj
      have hd := getDigit_lt valid j
      have digit := doubled_digit (lanes := lanes) (s := s) (i := index l j) (by rw [dig]; exact hd)
      rw [dig, e] at digit
      rw [doubleHeadLE_slot (by decide : 0 ≤ 1) valid j]
      rw [slotOcc] at occ
      by_cases p : j < w.length ∨ columnCarry 0 w j ≠ 0
      · rw [if_pos p]
        refine ⟨?_, digit⟩
        rw [doubled_occ, occ]
        rcases p with h | h
        · simp [h]
        · have nz : (incoming lanes s).testBit (index l j) = true := by
            cases he : (incoming lanes s).testBit (index l j)
            · exact (h (by simpa only [he, Bool.toNat_false] using e.symm)).elim
            · rfl
          simp [nz]
      · rw [if_neg p]
        have hlen : w.length ≤ j := by omega
        have hcol : columnCarry 0 w j = 0 := by tauto
        have hzero : (w[j]?).getD 0 = 0 := by simp [List.getElem?_eq_none_iff.mpr hlen]
        have incZero : (incoming lanes s).testBit (index l j) = false := by
          cases he : (incoming lanes s).testBit (index l j)
          · rfl
          · rw [he, Bool.toNat_true, hcol] at e
            contradiction
        constructor
        · simp [occ, incZero, show ¬j < w.length by omega]
        · simp [digit, hzero, hcol]
  · contradiction

end SinglePass.Packed

namespace SinglePass
open OMA.S_oeis_a306384

theorem pass_append_zero_value (w : List ℕ) :
    Nat.ofDigits 10 (localPass (w++[0])) = Nat.ofDigits 10 (localPass w) := by
  unfold localPass
  rw [scan_append]
  simp only [List.head?_cons, Option.or_none]
  have dropRight : Nat.ofDigits 10 (scan none w (some 0)) = Nat.ofDigits 10 (scan none w none) := by
    obtain same | ⟨v,a,old,_,right,new⟩ := scan_change_right none (some 0) w
    · rw [same]
    · have h : a = 0 := (Option.some.inj right).symm
      rw [old,new,h,Nat.ofDigits_append_zero]
  rw [← dropRight]
  cases h : w.getLast? <;> simp [scan]
  split <;> simp

theorem pass_canonical_value (w : List ℕ) (valid : ∀ a ∈ w, a < 10) :
    Nat.ofDigits 10 (localPass w) = Nat.ofDigits 10 (localPass (Nat.digits 10 (Nat.ofDigits 10 w))) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    by_cases hz : a = 0
    · subst a
      rw [pass_append_zero_value,Nat.ofDigits_append_zero]
      exact ih (fun a h => valid a (List.mem_append_left _ h))
    · rw [Nat.digits_ofDigits 10 (by decide) _ valid (by simpa using hz)]

namespace Packed
def step (lanes : ℕ) (s : State) : Option State :=
  (twice lanes s).map (passPacked lanes)

def RepresentsNat (s : State) (lane n : ℕ) : Prop :=
  ∃ w, Dense s lane w ∧ (∀ d ∈ w, d < 10) ∧ Nat.ofDigits 10 w = n

theorem step_represents {lanes lane n : ℕ} {s out : State} (hl : lane < lanes)
    (rep : RepresentsNat s lane n) (ok : step lanes s = some out) :
    RepresentsNat out lane (f n) := by
  obtain ⟨w,dense,valid,rfl⟩ := rep
  cases ht : twice lanes s with
  | none => simp [step,ht] at ok
  | some doubled =>
    simp [step,ht] at ok
    subst out
    let dw := doubleHeadLE 0 w
    have dv : ∀ d ∈ dw, d < 10 := doubleHeadLE_digits (by decide) valid
    refine ⟨localPass dw,passPacked_dense hl (twice_dense hl dense valid ht),?_,?_⟩
    · intro d hd
      exact dv d ((scan_sublist none none dw).subset hd)
    · rw [pass_canonical_value dw dv,actual_step]
      simp only [dw,doubleHeadLE_value,Nat.add_zero,localPass]

end Packed
end SinglePass

/- The packed compaction, lane joining and decimal enumeration are adapted from PianothShaveck, PR 139983. -/
namespace SinglePass.Packed

def clip (lanes mv : ℕ) : ℕ := mv &&& (2^(17*lanes)-1)

def safeMove (lanes stage : ℕ) (s : State) (mv : ℕ) : Bool :=
  let k := 2^stage
  let unmoved := diff s.occupied mv
  (diff mv s.occupied == 0) &&
    ((mv &&& tile lanes (2^k-1)) == 0) &&
    ((mv &&& (spread stage unmoved <<< 1)) == 0)

def moveBits (k mv p : ℕ) : ℕ :=
  diff p mv ||| ((p &&& mv) >>> k)

def moveState (k mv : ℕ) (s : State) : State :=
  ⟨moveBits k mv s.b0, moveBits k mv s.b1, moveBits k mv s.b2, moveBits k mv s.b3,
    moveBits k mv s.occupied⟩

def tryMove (lanes stage : ℕ) (s : State) (hint : ℕ) : Option State :=
  let mv := clip lanes hint
  if safeMove lanes stage s mv then some (moveState (2^stage) mv s) else none


structure MoveConditions (slot : ℕ → Option ℕ) (k : ℕ) (moving : ℕ → Bool) : Prop where
  occupied : ∀ j < 17, moving j = true → (slot j).isSome = true
  inside : ∀ j < 17, moving j = true → k ≤ j
  noOvertake : ∀ i j, i < j → j < 17 → (slot i).isSome = true →
    moving i = false → moving j = true → i + k < j

private theorem spread_covers {x i r : ℕ} (h : x.testBit i = true) (stage : ℕ)
    (hr : r < 2^stage) : (spread stage x).testBit (i+r) = true := by
  induction stage generalizing r with
  | zero =>
    have z : r=0 := by simpa using hr
    simpa [spread,z] using h
  | succ stage ih =>
    rw [pow_succ] at hr
    by_cases b : r < 2^stage
    · have prev := ih b
      simp [spread, prev]
    · have d : r - 2^stage < 2^stage := by omega
      have dist : i+r-2^stage = i+(r-2^stage) := by omega
      have lower : 2^stage ≤ i+r := by omega
      have prev := ih d
      simp [spread, dist, lower, prev]

theorem safeMove_local {lanes stage l : ℕ} (hl : l < lanes) (hs : stage < 5)
    {s : State} {mv : ℕ} {slot : ℕ → Option ℕ} (rep : Represents s l slot)
    (ok : safeMove lanes stage s mv = true) :
    MoveConditions slot (2^stage) (fun j => mv.testBit (index l j)) := by
  have khalf : 2^stage ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (show stage ≤ 4 by omega)
  simp only [safeMove, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨subset,border⟩,blocked⟩ := ok
  constructor
  · intro j hj move
    have b := congrArg (fun v : ℕ => v.testBit (index l j)) subset
    have occ := (rep j hj).1
    simp only [diff_testBit, move, Bool.true_and, Nat.zero_testBit] at b
    cases e : s.occupied.testBit (index l j) <;> simp_all
  · intro j hj move
    have b := congrArg (fun v : ℕ => v.testBit (index l j)) border
    rw [Nat.testBit_and, move, Bool.true_and, tile_bit _ _ _ _ hj, Nat.testBit_two_pow_sub_one] at b
    · simpa [hl] using b
    · have e : 2^stage ≤ 17 := by omega
      exact (Nat.sub_lt (by positivity) (by decide)).trans_le
        (Nat.pow_le_pow_right (by decide) e)
  · intro i j ij hj occ unmoved moving
    by_contra! le
    have hi : i < 17 := by omega
    have u : (diff s.occupied mv).testBit (index l i) = true := by
      simp [(rep i hi).1, occ, unmoved]
    have r : j-i-1 < 2^stage := by omega
    have sbit := spread_covers u stage r
    have exactIdx : index l j - 1 = index l i + (j-i-1) := by dsimp [index]; omega
    have ge : 1 ≤ index l j := by dsimp [index]; omega
    have b := congrArg (fun v : ℕ => v.testBit (index l j)) blocked
    simp only [Nat.testBit_and, moving, Bool.true_and, Nat.zero_testBit,
      Nat.testBit_shiftLeft, exactIdx, sbit] at b
    simp [ge] at b

def destination (k : ℕ) (moving : ℕ → Bool) (j : ℕ) : ℕ :=
  if moving j then j-k else j

theorem destination_strict {slot : ℕ → Option ℕ} {k : ℕ} {moving : ℕ → Bool}
    (g : MoveConditions slot k moving) {i j : ℕ} (ij : i < j) (hj : j < 17)
    (hiLive : (slot i).isSome = true) :
    destination k moving i < destination k moving j := by
  unfold destination
  cases mi : moving i <;> cases mj : moving j <;> simp only [Bool.false_eq_true,
    if_true,if_false]
  · exact ij
  · have c := g.noOvertake i j ij hj hiLive mi mj
    omega
  · omega
  · have bound := g.inside i (by omega) mi
    omega

end SinglePass.Packed



namespace SinglePass.Packed

def movedSlot (slot : ℕ → Option ℕ) (k : ℕ) (moving : ℕ → Bool) (j : ℕ) : Option ℕ :=
  (if moving j then none else slot j).or
    (if j+k < 17 ∧ moving (j+k) = true then slot (j+k) else none)

private def positions (slot : ℕ → Option ℕ) (n : ℕ := 17) : List ℕ :=
  (List.range n).filter fun j => (slot j).isSome

private theorem mem_positions {slot : ℕ → Option ℕ} {j : ℕ} :
    j ∈ positions slot ↔ j < 17 ∧ (slot j).isSome = true := by
  simp [positions, List.mem_range]

private theorem extract_from_positions (slot : ℕ → Option ℕ) (ls : List ℕ) :
    ls.filterMap slot =
      (ls.filter fun j => (slot j).isSome).map fun j => (slot j).getD 0 := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    cases h : slot i <;> simp [h, ih]

private theorem destination_lt (k : ℕ) (moving : ℕ → Bool) {j : ℕ} (h : j < 17) :
    destination k moving j < 17 := by
  unfold destination
  split <;> omega

private theorem movedSlot_at {slot : ℕ → Option ℕ} {moving : ℕ → Bool} {k : ℕ}
    (hk : 0 < k) (g : MoveConditions slot k moving)
    {j : ℕ} (hj : j < 17) (live : (slot j).isSome = true) :
    movedSlot slot k moving (destination k moving j) = slot j := by
  unfold destination movedSlot
  cases m : moving j
  · cases e : slot j <;> simp_all
  · simp only [if_true]
    let u := j-k
    have add : u+k = j := Nat.sub_add_cancel (g.inside j hj m)
    have lo : u < j := by omega
    change (if moving u = true then none else slot u).or
      (if u+k < 17 ∧ moving (u+k) = true then slot (u+k) else none) = _
    rw [add]
    simp only [hj,m,and_self,if_true]
    cases a : moving u
    · have zero : slot u = none := by
        cases hs : slot u
        · rfl
        · have contra := g.noOvertake u j lo hj (by simp [hs]) a m
          omega
      simp [zero]
    · simp

private theorem movedSlot_from {slot : ℕ → Option ℕ} {moving : ℕ → Bool} {k j x : ℕ}
    (hj : j < 17) (h : movedSlot slot k moving j = some x) :
    ∃ i < 17, slot i = some x ∧ destination k moving i = j := by
  unfold movedSlot at h
  by_cases move : moving j = true
  · simp only [move, if_true, Option.none_or] at h
    split at h
    · rename_i accepted
      exact ⟨j+k, accepted.1, h, by simp [destination, accepted.2]⟩
    · contradiction
  · rw [if_neg move] at h
    cases e : slot j with
    | some d =>
      simp only [e, Option.some_or] at h
      exact ⟨j, hj, e.trans h, by simp [destination, move]⟩
    | none =>
      simp only [e, Option.none_or] at h
      split at h
      · rename_i accepted
        exact ⟨j+k, accepted.1, h, by simp [destination, accepted.2]⟩
      · contradiction



theorem movedSlot_order {slot : ℕ → Option ℕ} {moving : ℕ → Bool} {k : ℕ}
    (hk : 0 < k) (g : MoveConditions slot k moving) :
    sparseDigits 17 (movedSlot slot k moving) = sparseDigits 17 slot := by
  let dest := destination k moving
  let out := movedSlot slot k moving
  have left : List.Pairwise (· < ·) (positions out) := List.pairwise_lt_range.filter _
  have right : List.Pairwise (· < ·) ((positions slot).map dest) := by
    rw [List.pairwise_map]
    apply (List.pairwise_lt_range.filter (fun j => (slot j).isSome)).imp_of_mem
    intro i j hi hj ij
    exact destination_strict g ij (mem_positions.mp hj).1 (mem_positions.mp hi).2
  have pos : positions out = (positions slot).map dest := by
    apply left.eq_of_mem_iff right
    intro j
    rw [mem_positions, List.mem_map]
    constructor
    · rintro ⟨hj, live⟩
      cases h : out j with
      | none => simp [h] at live
      | some x =>
        obtain ⟨i, hi, eq, destEq⟩ := movedSlot_from hj h
        exact ⟨i, mem_positions.mpr ⟨hi, by simp [eq]⟩, destEq⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨less, live⟩ := mem_positions.mp hi
      refine ⟨destination_lt _ _ less, ?_⟩
      change (movedSlot slot k moving (destination k moving i)).isSome = true
      rwa [movedSlot_at hk g less live]
  change sparseDigits 17 out = sparseDigits 17 slot
  unfold sparseDigits
  rw [extract_from_positions, extract_from_positions]
  change (positions out).map _ = (positions slot).map _
  rw [pos, List.map_map]
  apply List.map_congr_left
  intro j mem
  obtain ⟨hj,live⟩ := mem_positions.mp mem
  simp only [Function.comp_apply]
  change (movedSlot slot k moving (destination k moving j)).getD 0 = _
  rw [movedSlot_at hk g hj live]

end SinglePass.Packed



namespace SinglePass.Packed

private theorem low_guard {lanes stage l j : ℕ} (hstage : stage < 5) (hl : l < lanes)
    (hi : j < 2^stage) {s : State} {mv : ℕ} (ok : safeMove lanes stage s mv = true) :
    mv.testBit (index l j) = false := by
  have k : 2^stage ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (show stage ≤ 4 by omega)
  have hj : j < 17 := by omega
  have maskBound : 2^(2^stage) - 1 < 2^17 :=
    (Nat.sub_lt (by positivity) (by decide)).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) (show 2^stage ≤ 17 by omega))
  simp only [safeMove, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨_, forbidden⟩,_⟩ := ok
  have bits := congrArg (fun x : ℕ => x.testBit (index l j)) forbidden
  simpa only [Nat.testBit_and, tile_bit maskBound _ _ _ hj, Nat.testBit_two_pow_sub_one,
    hl,hi,decide_true,Bool.and_true,Nat.zero_testBit] using bits

private theorem clip_outside {lanes l j hint : ℕ} (h : lanes ≤ l) :
    (clip lanes hint).testBit (index l j) = false := by
  have bound : ¬index l j < 17*lanes := by dsimp [index]; omega
  simp [clip, bound]

private theorem moveBits_bit {lanes stage l j hint : ℕ} (hs : stage < 5) (hj : j < 17)
    {s : State} (ok : safeMove lanes stage s (clip lanes hint) = true) (p : ℕ) :
    (moveBits (2^stage) (clip lanes hint) p).testBit (index l j) =
      ((!((clip lanes hint).testBit (index l j)) && p.testBit (index l j)) ||
        if j+2^stage < 17 ∧ (clip lanes hint).testBit (index l (j+2^stage)) = true
        then p.testBit (index l (j+2^stage)) else false) := by
  let k := 2^stage
  have ksmall : k ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (show stage ≤ 4 by omega)
  unfold moveBits
  simp only [Nat.testBit_or, diff_testBit, Nat.testBit_shiftRight, Nat.testBit_and]
  change (_ || (p.testBit (k+index l j) && (clip lanes hint).testBit (k+index l j))) =
    (_ || if j+k < 17 ∧ (clip lanes hint).testBit (index l (j+k)) = true
      then p.testBit (index l (j+k)) else false)
  by_cases noCross : j+k < 17
  · have eq : k+index l j = index l (j+k) := by dsimp [index]; omega
    rw [eq]
    cases e : (clip lanes hint).testBit (index l (j+k)) <;> simp [noCross,Bool.and_comm]
  · have eq : k+index l j = index (l+1) (j+k-17) := by dsimp [index]; omega
    have n : j+k-17 < k := by omega
    have z : (clip lanes hint).testBit (index (l+1) (j+k-17)) = false := by
      by_cases h : l+1 < lanes
      · exact low_guard hs h n ok
      · exact clip_outside (Nat.le_of_not_lt h)
    rw [eq, z]
    simp [noCross,Bool.and_comm]



theorem tryMove_rep {lanes stage l hint : ℕ} (hs : stage < 5) (hl : l < lanes)
    {s out : State} {slot : ℕ → Option ℕ} (r : Represents s l slot)
    (ok : tryMove lanes stage s hint = some out) :
    Represents out l (movedSlot slot (2^stage) (fun j => (clip lanes hint).testBit (index l j))) := by
  unfold tryMove at ok
  dsimp only at ok
  split at ok
  · rename_i checked
    cases ok
    let k := 2^stage
    let mv := clip lanes hint
    let f := fun j => mv.testBit (index l j)
    have g : MoveConditions slot k f := safeMove_local hl hs r checked
    have kp : 0<k := by dsimp [k]; positivity
    intro j hj
    have bit (p : ℕ) :
        (moveBits (2^stage) (clip lanes hint) p).testBit (index l j) =
          ((!f j && p.testBit (index l j)) ||
            if j+k < 17 ∧ f (j+k) = true then p.testBit (index l (j+k)) else false) :=
      moveBits_bit hs hj checked p
    obtain ⟨occ,val⟩ := r j hj
    change _ = (movedSlot slot k f j).isSome ∧ _ = (movedSlot slot k f j).getD 0
    by_cases incoming : j+k < 17 ∧ f (j+k) = true
    · have oldNone : (if f j then none else slot j) = none := by
        cases stay : f j
        · cases e : slot j with
          | none => simp
          | some a =>
            have contra := g.noOvertake j (j+k) (by omega) incoming.1 (by simp [e]) stay incoming.2
            omega
        · simp
      have slotEq : movedSlot slot k f j = slot (j+k) := by
        unfold movedSlot
        rw [oldNone, if_pos incoming]
        rfl
      have src := r (j+k) incoming.1
      rw [slotEq]
      cases atJ : f j
      · have none : slot j = none := by simpa [atJ] using oldNone
        have ho : s.occupied.testBit (index l j) = false := by simpa only [none, Option.isSome_none] using occ
        have hv : s.digit (index l j) = 0 := by simpa only [none, Option.getD_none] using val
        unfold State.digit at hv
        obtain ⟨b0,b1,b2,b3⟩ := nibble_zero _ _ _ _ hv
        simpa only [moveState, State.digit, bit, incoming, and_self, if_true, atJ, Bool.not_false,
          Bool.true_and, ho, b0,b1,b2,b3, Bool.false_or] using src
      · simpa only [moveState, State.digit, bit, incoming, and_self, if_true, atJ, Bool.not_true,
          Bool.false_and, Bool.false_or] using src
    · unfold movedSlot
      cases atJ : f j
      · simpa only [moveState, State.digit, bit, incoming, if_false, atJ, Bool.not_false,
          Bool.true_and, Bool.or_false, Bool.false_eq_true, Option.or_none] using r j hj
      · simp [moveState, State.digit, bit, incoming, atJ, nibble]
  · contradiction

theorem tryMove_order {lanes stage l hint : ℕ} (hs : stage < 5) (hl : l < lanes)
    {s out : State} {slot : ℕ → Option ℕ} (r : Represents s l slot)
    (ok : tryMove lanes stage s hint = some out) :
    ∃ new, Represents out l new ∧ sparseDigits 17 new = sparseDigits 17 slot := by
  have checked : safeMove lanes stage s (clip lanes hint) = true := by
    unfold tryMove at ok
    dsimp only at ok
    split at ok
    · assumption
    · contradiction
  exact ⟨_, tryMove_rep hs hl r ok,
    movedSlot_order (by positivity) (safeMove_local hl hs r checked)⟩

end SinglePass.Packed



namespace SinglePass.Packed

def densityCheck (lanes : ℕ) (s : State) : Bool :=
  diff s.occupied ((s.occupied <<< 1) ||| column lanes 0) == 0

private theorem denseIfPrefix {s : State} {l : ℕ} {slot : ℕ → Option ℕ} (r : Represents s l slot)
    (prefixLive : ∀ j < 17, (slot j).isSome = true → ∀ i ≤ j, (slot i).isSome = true) :
    Dense s l (sparseDigits 17 slot) := by
  classical
  let P := fun i : ℕ => 17 ≤ i ∨ slot i = none
  have hex : ∃ i, P i := ⟨17,Or.inl le_rfl⟩
  let n := Nat.find hex
  have bound : n ≤ 17 := Nat.find_min' hex (Or.inl le_rfl)
  have start (j : ℕ) (h : j<n) : (slot j).isSome = true := by
    have no := Nat.find_min hex h
    cases e : slot j
    · exact (no (Or.inr e)).elim
    · rfl
  have rest (j : ℕ) (h : n≤j) (hj : j<17) : slot j = none := by
    have none : slot n = none := by
      rcases Nat.find_spec hex with b | b
      · omega
      · exact b
    cases eq : slot j
    · rfl
    · have bad := prefixLive j hj (by rw [eq]; rfl) n h
      simp [none] at bad
  have decomposition : List.range 17 = List.range n ++ (List.range (17-n)).map (n+·) := by
    rw [← List.range_add, Nat.add_sub_of_le bound]
  have model : sparseDigits 17 slot = (List.range n).map (fun j => (slot j).getD 0) := by
    unfold sparseDigits
    rw [decomposition,List.filterMap_append]
    have suffix : ((List.range (17-n)).map (n+·)).filterMap slot = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact rest _ (by omega) (by have := List.mem_range.mp hx; omega)
    rw [suffix,List.append_nil,← List.filterMap_eq_map']
    apply List.filterMap_congr
    intro a ha
    have live := start a (List.mem_range.mp ha)
    cases e : slot a
    · simp [e] at live
    · rfl
  have len : (sparseDigits 17 slot).length = n := by simp [model]
  refine ⟨by simpa only [len] using bound, fun j hj => ?_⟩
  have eq : (sparseDigits 17 slot)[j]? = slot j := by
    by_cases less : j<n
    · have h : j < (sparseDigits 17 slot).length := by omega
      rw [List.getElem?_eq_getElem h]
      have elem : (sparseDigits 17 slot)[j] = (slot j).getD 0 := by
        simp [model,List.getElem_range]
      rw [elem]
      have live := start j less
      cases e : slot j
      · simp [e] at live
      · rfl
    · rw [List.getElem?_eq_none_iff.mpr (by omega), rest _ (by omega) hj]
  change _ = ((sparseDigits 17 slot)[j]?).isSome ∧ _ = ((sparseDigits 17 slot)[j]?).getD 0
  rw [eq]
  exact r j hj

theorem densityCheck_dense {lanes l : ℕ} (_hl : l < lanes)
    {s : State} {slot : ℕ → Option ℕ} (rep : Represents s l slot)
    (ok : densityCheck lanes s = true) : Dense s l (sparseDigits 17 slot) := by
  apply denseIfPrefix rep
  have packed := beq_iff_eq.mp ok
  have prev {j : ℕ} (hj : j+1<17) (live : (slot (j+1)).isSome = true) :
      (slot j).isSome = true := by
    have b := congrArg (fun p : ℕ => p.testBit (index l (j+1))) packed
    have atJ := (rep (j+1) hj).1.trans live
    have above : 1 ≤ index l (j+1) := by dsimp [index]; omega
    have indexSub : index l (j+1)-1 = index l j := rfl
    simp only [diff_testBit, Nat.testBit_or, Nat.testBit_shiftLeft,
      column_bit hj (by decide : 0<17), indexSub, atJ, Nat.zero_testBit] at b
    have bit : s.occupied.testBit (index l j) = true := by simpa [above] using b
    exact ((rep j (by omega)).1).symm.trans bit
  intro j
  induction j with
  | zero =>
    intro _ live i hi
    have eq : i=0 := by omega
    exact eq ▸ live
  | succ j ih =>
    intro hj live i hi
    by_cases h : i=j+1
    · exact h ▸ live
    · exact ih (by omega) (prev hj live) i (by omega)

def checkedMoves (lanes : ℕ) : List ℕ → ℕ → State → Option State
  | [], _, s => some s
  | hint::tail, j, s =>
    if j < 5 then (tryMove lanes j s hint).bind (checkedMoves lanes tail (j+1)) else none

theorem checkedMoves_order {lanes l : ℕ} (hl : l < lanes)
    {hints : List ℕ} {j : ℕ} {s out : State} {slot : ℕ → Option ℕ} (r : Represents s l slot)
    (ok : checkedMoves lanes hints j s = some out) :
    ∃ next, Represents out l next ∧ sparseDigits 17 next = sparseDigits 17 slot := by
  induction hints generalizing j s slot with
  | nil =>
    have eq : s=out := Option.some.inj ok
    exact ⟨slot, eq ▸ r, rfl⟩
  | cons hint tail ih =>
    rw [checkedMoves] at ok
    split at ok
    · rename_i h
      cases e : tryMove lanes j s hint with
      | none => simp [e] at ok
      | some middle =>
        obtain ⟨slot', r', eq⟩ := tryMove_order h hl r e
        simp only [e, Option.bind_some] at ok
        obtain ⟨f,rep,done⟩ := ih r' ok
        exact ⟨f,rep,done.trans eq⟩
    · contradiction

def checkedCompact (lanes : ℕ) (hints : List ℕ) (s : State) : Option State :=
  (checkedMoves lanes hints 0 s).bind fun done =>
    if densityCheck lanes done then some done else none



theorem checkedCompact_dense {lanes l : ℕ} (hl : l < lanes)
    {hints : List ℕ} {s out : State} {slot : ℕ → Option ℕ} (r : Represents s l slot)
    (ok : checkedCompact lanes hints s = some out) :
    Dense out l (sparseDigits 17 slot) := by
  cases e : checkedMoves lanes hints 0 s with
  | none => simp [checkedCompact,e] at ok
  | some done =>
    obtain ⟨next,rep,eq⟩ := checkedMoves_order hl r e
    simp only [checkedCompact,e,Option.bind_some] at ok
    split at ok
    · cases ok
      simpa only [eq] using densityCheck_dense hl rep (by assumption)
    · contradiction

end SinglePass.Packed



namespace SinglePass.Packed

open SinglePass
open OMA.S_oeis_a306384

def passChecked (lanes : ℕ) (hints : State → List ℕ) (s : State) : Option State :=
  let sparse := eraseMask s (deleted lanes s)
  checkedCompact lanes (hints sparse) sparse

theorem passChecked_dense {lanes l : ℕ} (hl : l < lanes)
    {hints : State → List ℕ} {s out : State} {w : List ℕ}
    (r : Dense s l w) (ok : passChecked lanes hints s = some out) :
    Dense out l (localPass w) := by
  have checked := checkedCompact_dense hl (erase_represents hl r) ok
  rwa [sparsePass_eq r.1] at checked

end SinglePass.Packed

namespace SinglePass.Packed

private def wordPlane (f : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | a::w => (f a).toNat ||| (wordPlane f w <<< 1)

private theorem wordPlane_bit (f : ℕ → Bool) (w : List ℕ) (j : ℕ) :
    (wordPlane f w).testBit j = ((w[j]?).map f).getD false := by
  induction w generalizing j with
  | nil => simp [wordPlane]
  | cons a w ih =>
    rw [wordPlane, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases j with
    | zero => cases e : f a <;> simp [e]
    | succ j =>
      have z : ((f a).toNat).testBit (j+1) = false := by
        apply Nat.testBit_lt_two_pow
        have p : 2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j+1 by omega)
        cases f a <;> simp
      rw [z]
      simpa using ih j

private def batchPlane (f : ℕ → Bool) : List (List ℕ) → ℕ
  | [] => 0
  | w::ws => wordPlane f w ||| (batchPlane f ws <<< 17)

private theorem batchPlane_bit (f : ℕ → Bool) (ws : List (List ℕ))
    (sizes : ∀ w ∈ ws, w.length ≤ 17) (l j : ℕ) (hj : j < 17) :
    (batchPlane f ws).testBit (index l j) =
      ((((ws[l]?).getD [])[j]?).map f).getD false := by
  induction ws generalizing l with
  | nil => simp [batchPlane]
  | cons w ws ih =>
    rw [batchPlane, Nat.testBit_or, Nat.testBit_shiftLeft, wordPlane_bit]
    cases l with
    | zero => simp [index, show ¬17 ≤ j by omega]
    | succ l =>
      have idx : index (l+1) j - 17 = index l j := by dsimp [index]; omega
      have big : 17 ≤ index (l+1) j := by dsimp [index]; omega
      have len := sizes w (by simp)
      have z := List.getElem?_eq_none_iff.mpr (by dsimp [index]; omega :
        w.length ≤ index (l+1) j)
      rw [idx, z]
      have sub := ih (fun v hv => sizes v (by simp [hv])) l
      simpa [big] using sub



def pack (words : List (List ℕ)) : State :=
  ⟨batchPlane (·.testBit 0) words, batchPlane (·.testBit 1) words,
    batchPlane (·.testBit 2) words, batchPlane (·.testBit 3) words,
    batchPlane (fun _ => true) words⟩

private theorem digit_roundtrip {x : ℕ} (h : x < 16) :
    nibble (x.testBit 0) (x.testBit 1) (x.testBit 2) (x.testBit 3) = x := by
  let x' : Fin 16 := ⟨x,h⟩
  have table : ∀ a : Fin 16,
      nibble (a.val.testBit 0) (a.val.testBit 1) (a.val.testBit 2) (a.val.testBit 3) = a.val := by
    decide
  exact table x'

theorem pack_dense {words : List (List ℕ)}
    (sizes : ∀ w ∈ words, w.length ≤ 17)
    (digits : ∀ w ∈ words, ∀ d ∈ w, d < 10)
    {l : ℕ} (hl : l < words.length) : Dense (pack words) l words[l] := by
  have mem := List.getElem_mem hl
  refine ⟨sizes _ mem, fun j hj => ?_⟩
  have bit (f : ℕ → Bool) :
      (batchPlane f words).testBit (index l j) = ((words[l][j]?).map f).getD false := by
    simpa only [List.getElem?_eq_getElem hl, Option.getD_some] using
      batchPlane_bit f words sizes l j hj
  change _ = (words[l][j]?).isSome ∧ _ = (words[l][j]?).getD 0
  simp only [pack, State.digit, bit]
  cases e : words[l][j]? with
  | none => exact ⟨rfl,rfl⟩
  | some d =>
    have hd := digits _ mem _ (List.mem_of_getElem? e)
    exact ⟨rfl, digit_roundtrip (by omega)⟩

end SinglePass.Packed
namespace SinglePass.Packed

open OMA.S_oeis_a306384



def padDigits (digits lo : ℕ) : List ℕ :=
  let w := Nat.digits 10 lo
  w ++ List.replicate (digits-w.length) 0

theorem padDigits_length {d lo : ℕ} (h : lo < 10^d) :
    (padDigits d lo).length = d := by
  have len := (Nat.digits_length_le_iff (by decide : 1<10) lo).mpr h
  simp [padDigits, Nat.add_sub_of_le len]

theorem padDigits_decimal (d lo : ℕ) : ∀ a ∈ padDigits d lo, a < 10 := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact Nat.digits_lt_base (by decide) h
  · have zero := List.eq_of_mem_replicate h
    simp [zero]

theorem digits_joined {d hi lo : ℕ} (hp : 0 < hi) (small : lo < 10^d) :
    padDigits d lo ++ Nat.digits 10 hi = Nat.digits 10 (10^d*hi+lo) := by
  have len := (Nat.digits_length_le_iff (by decide : 1<10) lo).mpr small
  unfold padDigits
  rw [Nat.digits_append_zeroes_append_digits (by decide : 1<10) hp,
    Nat.add_sub_of_le len, Nat.add_comm lo]

private def upperSlots (lanes width : ℕ) : ℕ :=
  diff (2^(17*lanes)-1) (tile lanes (2^width-1))

private theorem upperSlots_bit {lanes l j d : ℕ} (hl : l < lanes) (hj : j < 17)
    (hd : d ≤ 17) : (upperSlots lanes d).testBit (index l j) = decide (d ≤ j) := by
  have small : 2^d-1 < 2^17 :=
    (Nat.sub_lt (by positivity) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) hd)
  have indexSmall : index l j < 17*lanes := by dsimp [index]; omega
  simp only [upperSlots, diff_testBit, Nat.testBit_two_pow_sub_one,
    tile_bit small lanes l j hj, indexSmall, hl, decide_true, Bool.true_and]
  by_cases top : d ≤ j
  · simp [top, Nat.not_lt.mpr top]
  · simp [top, Nat.lt_of_not_ge top]

def joinPlane (lanes width lo hi : ℕ) : ℕ :=
  lo ||| ((hi <<< width) &&& upperSlots lanes width)




def joinPacked (lanes width : ℕ) (lo hi : State) : State :=
  let both := joinPlane lanes width
  ⟨both lo.b0 hi.b0,both lo.b1 hi.b1,both lo.b2 hi.b2,both lo.b3 hi.b3,
    both lo.occupied hi.occupied⟩

theorem joinPlane_bit {lanes width l j : ℕ} (hl : l < lanes) (hj : j < 17)
    (hd : width ≤ 17) (lo hi : ℕ) :
    (joinPlane lanes width lo hi).testBit (index l j) =
      (lo.testBit (index l j) ||
        if width ≤ j then hi.testBit (index l (j-width)) else false) := by
  simp only [joinPlane, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    upperSlots_bit hl hj hd]
  by_cases low : width ≤ j
  · have idx : index l j-width = index l (j-width) := by dsimp [index]; omega
    have hiIdx : width ≤ index l j := by dsimp [index]; omega
    simp [low,hiIdx,idx]
  · simp [low]

theorem joinPacked_dense {lanes width l : ℕ} (hl : l < lanes)
    {lo hi : State} {tail head : List ℕ}
    (rlo : Dense lo l tail) (rhi : Dense hi l head)
    (tailLen : tail.length = width) (fit : width + head.length ≤ 17) :
    Dense (joinPacked lanes width lo hi) l (tail ++ head) := by
  refine ⟨by simpa [tailLen] using fit, fun j hj => ?_⟩
  have d : width ≤ 17 := by omega
  have bit := joinPlane_bit hl hj d
  change _ = ((tail++head)[j]?).isSome ∧ _ = ((tail++head)[j]?).getD 0
  rw [List.getElem?_append]
  by_cases isLow : j < width
  · have target : j < tail.length := by omega
    have below : ¬width≤j := by omega
    rw [if_pos target]
    simpa only [joinPacked, State.digit, bit, if_neg below, Bool.or_false] using rlo.2 j hj
  · have ht : tail.length ≤ j := by omega
    have hh : j-width <17 := by omega
    have hz : tail[j]? = none := List.getElem?_eq_none_iff.mpr ht
    obtain ⟨occ,val⟩ := rlo.2 j hj
    have oz : lo.occupied.testBit (index l j) = false := by
      simpa only [hz,Option.isSome_none] using occ
    have dz : lo.digit (index l j) = 0 := by
      simpa only [hz,Option.getD_none] using val
    unfold State.digit at dz
    obtain ⟨a,b,c,e⟩ := nibble_zero _ _ _ _ dz
    rw [if_neg (Nat.not_lt.mpr ht), tailLen]
    simpa only [joinPacked, State.digit, bit, if_pos (Nat.le_of_not_gt isLow),
      oz, a,b,c,e,Bool.false_or] using rhi.2 (j-width) hh

end SinglePass.Packed
namespace SinglePass.Packed

end SinglePass.Packed
namespace SinglePass.Packed

open SinglePass.Packed


def forceNat (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

@[simp] theorem forceNat_eq (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

def forceState (s : State) (k : State → α) : α :=
  forceNat s.b0 fun b0 => forceNat s.b1 fun b1 => forceNat s.b2 fun b2 =>
    forceNat s.b3 fun b3 => forceNat s.occupied fun o => k ⟨b0,b1,b2,b3,o⟩

@[simp] theorem forceState_eq (s : State) (k : State → α) : forceState s k = k s := by
  cases s
  simp [forceState]

private def prefixParity (cells : ℕ) (gaps : ℕ) :=
  forceNat (gaps ^^^ ((gaps &&& (65535*cells)) <<< 1)) fun a =>
  forceNat (a ^^^ ((a &&& (32767*cells)) <<< 2)) fun b =>
  forceNat (b ^^^ ((b &&& (8191*cells)) <<< 4)) fun c =>
  forceNat (c ^^^ ((c &&& (511*cells)) <<< 8)) fun d =>
  d ^^^ ((d &&& cells) <<< 16)

private def suggestStages (cells : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0,_,_,_ => []
  | k+1,shift,occ,gaps =>
    if diff occ ((occ <<< 1) ||| cells) = 0 then [] else
    forceNat (prefixParity cells gaps) fun parity =>
    forceNat (parity &&& occ) fun moved =>
    moved :: (forceNat (moveBits shift moved occ) fun next =>
      forceNat (diff gaps parity) fun gap => suggestStages cells k (2*shift) next gap)

def hackerHints (lanes : ℕ) (s : State) : List ℕ :=
  forceNat (column lanes 0) fun cells =>
    suggestStages cells 5 1 s.occupied (diff (131070*cells) (s.occupied <<< 1))

def strictMoves (lanes : Nat) : List Nat → Nat → State → Option State
  | [], _, s => some s
  | hint :: rest, j, s =>
    if j < 5 then
      forceNat hint fun h =>
        (tryMove lanes j s h).bind fun next => forceState next (strictMoves lanes rest (j+1))
    else none

theorem strictMoves_eq (lanes : Nat) (hints : List Nat) (j : Nat) (s : State) :
    strictMoves lanes hints j s = checkedMoves lanes hints j s := by
  induction hints generalizing j s with
  | nil => rfl
  | cons a rest ih => simp only [strictMoves, checkedMoves, forceNat_eq, forceState_eq, ih]

def strictPass (lanes : Nat) (hints : State → List Nat) (s : State) : Option State :=
  forceNat (deleted lanes s) fun mask => forceState (eraseMask s mask) fun sparse =>
    (strictMoves lanes (hints sparse) 0 sparse).bind fun done =>
      if densityCheck lanes done then some done else none

theorem strictPass_eq (lanes : Nat) (hints : State → List Nat) (s : State) :
    strictPass lanes hints s = passChecked lanes hints s := by
  simp only [strictPass, forceNat_eq, forceState_eq, strictMoves_eq, passChecked, checkedCompact]

end SinglePass.Packed
namespace SinglePass.Packed
open SinglePass.Packed
def mergePlane (width lo hi : Nat) : Nat :=
  (lo % 2^(17*width)) ||| (hi <<< (17*width))

private def merge (width : Nat) (lo hi : State) : State :=
  ⟨mergePlane width lo.b0 hi.b0, mergePlane width lo.b1 hi.b1,
    mergePlane width lo.b2 hi.b2, mergePlane width lo.b3 hi.b3,
    mergePlane width lo.occupied hi.occupied⟩

theorem mergePlane_bit (width lo hi l j : Nat) (hj : j < 17) :
    (mergePlane width lo hi).testBit (index l j) =
      if l < width then lo.testBit (index l j) else hi.testBit (index (l-width) j) := by
  unfold mergePlane
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases side : l<width
  · have low : index l j < 17*width := by dsimp [index]; omega
    have high : ¬index l j ≥ 17*width := by omega
    simp [side,low,high]
  · have low : ¬index l j < 17*width := by dsimp [index]; omega
    have high : index l j ≥ 17*width := by omega
    have eq : index l j-17*width = index (l-width) j := by dsimp [index]; omega
    simp [side,low,high,eq]

private theorem merge_low {width l : Nat} (side : l<width) {lo hi : State} {w : List Nat}
    (r : Dense lo l w) : Dense (merge width lo hi) l w := by
  refine ⟨r.1,fun j hj => ?_⟩
  simpa only [merge,State.digit,mergePlane_bit _ _ _ _ _ hj,if_pos side] using r.2 j hj

private theorem merge_high {width l : Nat} (side : width≤l) {lo hi : State} {w : List Nat}
    (r : Dense hi (l-width) w) : Dense (merge width lo hi) l w := by
  refine ⟨r.1,fun j hj => ?_⟩
  simpa only [merge,State.digit,mergePlane_bit _ _ _ _ _ hj,if_neg (Nat.not_lt.mpr side)]
    using r.2 j hj

private def repeatPlane (lanes x : Nat) : Nat := tile lanes (x % 2^17)

private def repeatLane (lanes : Nat) (s : State) : State :=
  ⟨repeatPlane lanes s.b0, repeatPlane lanes s.b1, repeatPlane lanes s.b2,
    repeatPlane lanes s.b3, repeatPlane lanes s.occupied⟩

private theorem repeatPlane_bit {lanes l j : Nat} (hl : l<lanes) (hj : j<17) (x : Nat) :
    (repeatPlane lanes x).testBit (index l j) = x.testBit j := by
  unfold repeatPlane
  rw [tile_bit (Nat.mod_lt _ (by decide)) _ _ _ hj,Nat.testBit_mod_two_pow]
  simp [hl,hj]

private theorem repeatLane_dense {lanes l : Nat} (hl : l<lanes) {s : State} {w : List Nat}
    (r : Dense s 0 w) : Dense (repeatLane lanes s) l w := by
  refine ⟨r.1,fun j hj => ?_⟩
  simpa only [repeatLane, State.digit, repeatPlane_bit hl hj, index, Nat.mul_zero, Nat.zero_add]
    using r.2 j hj

private def empty : State := ⟨0,0,0,0,0⟩

private theorem pad_append {width lo digit : Nat} (low : lo < 10^width) (hd : digit < 10) :
    padDigits width lo ++ [digit] = padDigits (width+1) (10^width*digit+lo) := by
  by_cases z : digit = 0
  · subst digit
    simp only [Nat.mul_zero, Nat.zero_add]
    have len := (Nat.digits_length_le_iff (by decide : 1<10) lo).2 low
    have eq : width + 1 - (Nat.digits 10 lo).length = (width-(Nat.digits 10 lo).length)+1 := by omega
    simp only [padDigits, eq, List.replicate_succ', List.append_assoc]
  · have positive : 0 < digit := by omega
    have hl : Nat.digits 10 digit = [digit] := Nat.digits_of_lt 10 digit (by omega) hd
    have rep := digits_joined positive low
    rw [hl] at rep
    have len : (Nat.digits 10 (10^width*digit+lo)).length = width+1 := by
      rw [← rep, List.length_append, padDigits_length low]
      rfl
    simpa only [padDigits, len, Nat.sub_self, List.replicate_zero, List.append_nil] using rep

private def groups (width : Nat) (tail : State) : Nat → State
  | 0 => empty
  | digit+1 =>
    let lanes := 10^width
    forceState (groups width tail digit) fun prior =>
      merge (lanes*digit) prior (joinPacked lanes width tail (repeatLane lanes (pack [[digit]])))

private theorem groups_dense {width : Nat} (fit : width < 17) {s : State}
    (tail : ∀ lo < 10^width, Dense s lo (padDigits width lo))
    {k l : Nat} (kd : k ≤ 10) (hl : l < 10^width*k) :
    Dense (groups width s k) l (padDigits (width+1) l) := by
  induction k generalizing l with
  | zero => simp at hl
  | succ k ih =>
    simp only [groups, forceState_eq]
    by_cases low : l < 10^width*k
    · exact merge_low low (ih (by omega) low)
    · have high : 10^width*k ≤ l := Nat.le_of_not_gt low
      have sub : l - 10^width*k < 10^width := by rw [Nat.mul_succ] at hl; omega
      have small : k < 10 := by omega
      have head : Dense (pack [[k]]) 0 [k] :=
        pack_dense (by simp) (by simpa) (by simp)
      have r := joinPacked_dense sub (tail _ sub) (repeatLane_dense sub head)
        (padDigits_length sub) (by simpa using fit)
      rw [pad_append sub small, Nat.add_sub_cancel' high] at r
      exact merge_high high r

def packDecimal : Nat → State
  | 0 => empty
  | width+1 => forceState (packDecimal width) fun fixed => groups width fixed 10

theorem packDecimal_dense {width : Nat} (fit : width ≤ 17) {l : Nat}
    (hl : l < 10^width) : Dense (packDecimal width) l (padDigits width l) := by
  induction width generalizing l with
  | zero =>
    have z : l = 0 := by simpa using (Nat.eq_zero_of_le_zero (by simpa using Nat.le_of_lt_succ hl))
    subst l
    refine ⟨by simp [padDigits], fun j _ => ?_⟩
    simp [packDecimal, empty, padDigits, State.digit, nibble]
  | succ width ih =>
    simp only [packDecimal, forceState_eq]
    exact groups_dense (by omega) (fun _ h => ih (by omega) h) (by decide)
      (by simpa only [Nat.pow_succ] using hl)

end SinglePass.Packed
namespace SinglePass.Packed
open OMA.S_oeis_a306384
def blockState (width high : ℕ) : State :=
  let lanes := 10^width
  joinPacked lanes width (packDecimal width) (repeatLane lanes (pack [Nat.digits 10 high]))

theorem block_dense {w hi l : ℕ} (pos : 0 < hi) (fit : w+(Nat.digits 10 hi).length ≤ 17)
    (low : l < 10^w) : Dense (blockState w hi) l (Nat.digits 10 (10^w*hi+l)) := by
  let digits := Nat.digits 10 hi
  have one : Dense (pack [digits]) 0 digits :=
    pack_dense (by simp [digits]; omega) (by simp [digits]; exact fun x h => Nat.digits_lt_base (by decide : 2 ≤ 10) h) (by simp)
  have joined := joinPacked_dense low (packDecimal_dense (by omega) low) (repeatLane_dense low one)
    (padDigits_length low) fit
  rwa [digits_joined pos low] at joined

def fastStep (lanes : ℕ) (s : State) : Option State :=
  (twice lanes s).bind fun d => forceState d fun dd => strictPass lanes (hackerHints lanes) dd

theorem fastStep_rep {lanes lane n : ℕ} {s out : State} (hl : lane < lanes)
    (rep : RepresentsNat s lane n) (ok : fastStep lanes s = some out) :
    RepresentsNat out lane (f n) := by
  obtain ⟨w,dense,valid,rfl⟩ := rep
  cases ht : twice lanes s with
  | none => simp [fastStep,ht] at ok
  | some doubled =>
    simp only [fastStep,ht,Option.bind_some,forceState_eq,strictPass_eq] at ok
    let dw := doubleHeadLE 0 w
    have dv : ∀ d ∈ dw, d < 10 := doubleHeadLE_digits (by decide) valid
    refine ⟨localPass dw,passChecked_dense hl (twice_dense hl dense valid ht) ok,?_,?_⟩
    · intro d hd
      exact dv d ((scan_sublist none none dw).subset hd)
    · rw [pass_canonical_value dw dv,actual_step]
      simp only [dw,doubleHeadLE_value,Nat.add_zero,localPass]

def activeMask (goal active : ℕ) (s : State) : ℕ := active &&& (s.occupied >>> goal)
theorem activeMask_bit {s : State} {l goal : ℕ} {w : List ℕ}
    (hgoal : goal < 17) (r : Dense s l w) (active : ℕ) :
    (activeMask goal active s).testBit (index l 0) =
      (active.testBit (index l 0) && decide (goal < w.length)) := by
  unfold activeMask
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have eq : goal + index l 0 = index l goal := by dsimp [index]; omega
  rw [eq, (r.2 goal hgoal).1, slotOcc]

private def fastSpread : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x => forceNat (fastSpread k x) fun p => p ||| (p <<< 2^k)
private theorem fastSpread_eq (k x : ℕ) : fastSpread k x = spread k x := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [fastSpread,spread,forceNat_eq,ih]

private def cachedMoves (cells clipMask : ℕ) : List ℕ → ℕ → State → Option State
  | [],_,s => some s
  | h::hs,j,s =>
    if j<5 then
      forceNat (h &&& clipMask) fun mv =>
      let k := 2^j
      if (diff mv s.occupied == 0) && ((mv &&& ((2^k-1)*cells)) == 0) &&
          ((mv &&& (fastSpread j (diff s.occupied mv) <<< 1)) == 0)
      then forceState (moveState k mv s) (cachedMoves cells clipMask hs (j+1))
      else none
    else none
private theorem cachedMoves_eq (lanes : ℕ) (hs : List ℕ) (j : ℕ) (s : State) :
    cachedMoves (column lanes 0) (2^(17*lanes)-1) hs j s = strictMoves lanes hs j s := by
  induction hs generalizing j s with
  | nil => rfl
  | cons h hs ih =>
    simp only [strictMoves,cachedMoves,forceNat_eq,tryMove,clip,safeMove,fastSpread_eq,column,tile,
      pow_zero,one_mul]
    by_cases hj : j<5 <;> simp only [hj,if_true,if_false]
    split <;> rename_i guard <;> simp only [guard,Bool.false_eq_true,if_true,if_false,Option.bind_some,Option.bind_none,forceState_eq]
    simpa only [column,tile,pow_zero,one_mul] using ih (j+1) (moveState (2^j) (h &&& (2^(17*lanes)-1)) s)

private def preparedStep (cells mask : ℕ) (s : State) : Option State :=
  forceNat (carry s) fun c =>
  if c &&& (65536*cells) = 0 then
    forceNat (diff (c <<< 1) cells) fun e =>
    forceState ⟨e,s.b0 ^^^ c,s.b1 ^^^ diff c s.b0,s.b2 ^^^ ((s.b0 ||| s.b1) &&& c),s.occupied ||| e⟩ fun d =>
    forceNat (diff (d.occupied &&& (d.occupied >>> 1) &&& (65535*cells))
      ((d.b0 ^^^ (d.b0 >>> 1)) ||| (d.b1 ^^^ (d.b1 >>> 1)) |||
       (d.b2 ^^^ (d.b2 >>> 1)) ||| (d.b3 ^^^ (d.b3 >>> 1)))) fun adjacent =>
    forceState (eraseMask d (adjacent ||| (adjacent <<< 1))) fun sp =>
    let hints := suggestStages cells 5 1 sp.occupied (diff (131070*cells) (sp.occupied <<< 1))
    (cachedMoves cells mask hints 0 sp).bind fun final =>
      if diff final.occupied ((final.occupied <<< 1) ||| cells) == 0 then some final else none
  else none

private theorem preparedStep_eq (n : ℕ) (s : State) :
    preparedStep (column n 0) (2^(17*n)-1) s = fastStep n s := by
  have t (p : ℕ) : tile n p = p*(column n 0) := by simp [tile,column]
  simp only [preparedStep,fastStep,twice,overflow,show column n 16=65536*column n 0 from t 65536,
    doubled,incoming,strictPass,hackerHints,densityCheck,deleted,matchRight,rightMask,t (2^16-1),
    forceNat_eq,forceState_eq,cachedMoves_eq]
  split <;> rfl

private def visitPrepared (cells mask goal : ℕ) : ℕ → ℕ → State → Bool
  | 0,active,s => activeMask goal active s == 0
  | fuel+1,active,s =>
    forceNat (activeMask goal active s) fun live =>
      if live=0 then true else
      match preparedStep cells mask s with
      | none => false
      | some out => forceState out (visitPrepared cells mask goal fuel live)

def batchVisit (lanes goal fuel active : ℕ) (s : State) : Bool :=
  forceNat (column lanes 0) fun cells => forceNat (2^(17*lanes)-1) fun mask =>
    visitPrepared cells mask goal fuel active s

theorem batchVisit_zero (lanes goal active : ℕ) (s : State) :
    batchVisit lanes goal 0 active s = (activeMask goal active s == 0) := by
  simp [batchVisit,visitPrepared]

theorem batchVisit_succ (lanes goal fuel active : ℕ) (s : State) :
    batchVisit lanes goal (fuel+1) active s =
    (if activeMask goal active s = 0 then true else
      match fastStep lanes s with
      | none => false
      | some out => batchVisit lanes goal fuel (activeMask goal active s) out) := by
  simp only [batchVisit,forceNat_eq,visitPrepared,preparedStep_eq,forceState_eq]
theorem batchVisit_sound {lanes goal lane : ℕ} (hl : lane < lanes) (hg : goal < 17)
    (fuel : ℕ) {active n : ℕ} {s : State} (on : active.testBit (index lane 0) = true)
    (rep : RepresentsNat s lane n) (ok : batchVisit lanes goal fuel active s = true) :
    ∃ k : ℕ, f^[k] n < 10^goal := by
  obtain ⟨w,r,valid,eq⟩ := rep
  by_cases small : w.length ≤ goal
  · have pre := (canonical_prefix w valid).length_le
    rw [eq] at pre
    exact ⟨0,(Nat.digits_length_le_iff (by decide : 1 < 10) n).1 (pre.trans small)⟩
  have live := activeMask_bit hg r active
  simp only [on,Bool.true_and,decide_eq_true (Nat.lt_of_not_ge small)] at live
  have nz : activeMask goal active s ≠ 0 := by intro z; simp [z] at live
  induction fuel generalizing active n s w with
  | zero => simp [batchVisit_zero,nz] at ok
  | succ k ih =>
    simp only [batchVisit_succ,if_neg nz] at ok
    cases step : fastStep lanes s with
    | none => simp [step] at ok
    | some out =>
      simp only [step,forceState_eq] at ok
      obtain ⟨v,dense,dv,ev⟩ := fastStep_rep hl ⟨w,r,valid,eq⟩ step
      by_cases sv : v.length ≤ goal
      · have pre := (canonical_prefix v dv).length_le
        rw [ev] at pre
        exact ⟨1,by simpa using (Nat.digits_length_le_iff (by decide : 1 < 10) (f n)).1 (pre.trans sv)⟩
      have next := activeMask_bit hg dense (activeMask goal active s)
      simp only [live,Bool.true_and,decide_eq_true (Nat.lt_of_not_ge sv)] at next
      have ne : activeMask goal (activeMask goal active s) out ≠ 0 := by intro z; simp [z] at next
      obtain ⟨j,hj⟩ := ih live ok v dense dv ev sv next ne
      exact ⟨j+1,by simpa only [Function.iterate_succ_apply] using hj⟩

def checkBlock (w hi goal fuel : ℕ) : Bool :=
  forceState (blockState w hi) (batchVisit (10^w) goal fuel (column (10^w) 0))
end SinglePass.Packed

namespace SinglePass.Packed
open OMA.S_oeis_a306384

theorem block_reaches {w hi goal fuel l : ℕ} (pos : 0 < hi) (fit : w+(Nat.digits 10 hi).length ≤ 17)
    (low : l < 10^w) (hg : goal < 17) (ok : checkBlock w hi goal fuel = true) :
    ∃ k : ℕ, f^[k] (10^w*hi+l) < 10^goal := by
  simp only [checkBlock,forceState_eq] at ok
  have rep := block_dense pos fit low
  exact batchVisit_sound low hg fuel (by simpa only [decide_eq_true low,decide_true,Bool.true_and] using (column_bit (lanes:=10^w) (l:=l) (j:=0) (k:=0) (by decide) (by decide)))
    ⟨_,rep,fun a ha => Nat.digits_lt_base (by decide : 2 ≤ 10) ha,Nat.ofDigits_digits _ _⟩ ok

def reachesTarget : ℕ → ℕ → Bool
  | 0,n => n == 0 || n == 1 || n == 5
  | k+1,n => n == 0 || n == 1 || n == 5 || reachesTarget k (f n)

theorem reachesTarget_sound (k n : ℕ) (e : reachesTarget k n = true) : hits n := by
  induction k generalizing n with
  | zero =>
    exact ⟨0,by simpa [reachesTarget,or_assoc] using e⟩
  | succ k ih =>
    simp only [reachesTarget,Bool.or_eq_true,beq_iff_eq] at e
    rcases e with base | rec
    · exact ⟨0,by simpa [or_assoc] using base⟩
    · obtain ⟨j,hj⟩ := ih _ rec
      exact ⟨j+1,by simpa only [Function.iterate_succ_apply] using hj⟩

theorem small_ten (n : ℕ) (hn : n < 10) : hits n := by
  apply reachesTarget_sound 200
  interval_cases n <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_1_1 : (checkBlock 1 1 1 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_1_2 : PLift (checkBlock 1 2 1 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_1_3 : (checkBlock 1 3 1 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_1_4 : PLift (checkBlock 1 4 1 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_1_5 : (checkBlock 1 5 1 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_1_6 : PLift (checkBlock 1 6 1 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_1_7 : (checkBlock 1 7 1 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_1_8 : PLift (checkBlock 1 8 1 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_1_9 : (checkBlock 1 9 1 150 = true) := by decide +kernel
theorem cover_1 (i : ℕ) (lo : 1 ≤ i) (hi : i < 10) : checkBlock 1 i 1 150 = true := by
  have H : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1_1
  · exact block_1_2.down
  · exact block_1_3
  · exact block_1_4.down
  · exact block_1_5
  · exact block_1_6.down
  · exact block_1_7
  · exact block_1_8.down
  · exact block_1_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_2_1 : PLift (checkBlock 2 1 2 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_2_2 : (checkBlock 2 2 2 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_2_3 : PLift (checkBlock 2 3 2 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_2_4 : (checkBlock 2 4 2 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_2_5 : PLift (checkBlock 2 5 2 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_2_6 : (checkBlock 2 6 2 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_2_7 : PLift (checkBlock 2 7 2 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_2_8 : (checkBlock 2 8 2 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_2_9 : PLift (checkBlock 2 9 2 150 = true) := ⟨by decide +kernel⟩
theorem cover_2 (i : ℕ) (lo : 1 ≤ i) (hi : i < 10) : checkBlock 2 i 2 150 = true := by
  have H : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2_1.down
  · exact block_2_2
  · exact block_2_3.down
  · exact block_2_4
  · exact block_2_5.down
  · exact block_2_6
  · exact block_2_7.down
  · exact block_2_8
  · exact block_2_9.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_3_1 : (checkBlock 3 1 3 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_3_2 : PLift (checkBlock 3 2 3 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_3_3 : (checkBlock 3 3 3 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_3_4 : PLift (checkBlock 3 4 3 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_3_5 : (checkBlock 3 5 3 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_3_6 : PLift (checkBlock 3 6 3 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_3_7 : (checkBlock 3 7 3 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_3_8 : PLift (checkBlock 3 8 3 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_3_9 : (checkBlock 3 9 3 150 = true) := by decide +kernel
theorem cover_3 (i : ℕ) (lo : 1 ≤ i) (hi : i < 10) : checkBlock 3 i 3 150 = true := by
  have H : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3_1
  · exact block_3_2.down
  · exact block_3_3
  · exact block_3_4.down
  · exact block_3_5
  · exact block_3_6.down
  · exact block_3_7
  · exact block_3_8.down
  · exact block_3_9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_4_1 : PLift (checkBlock 4 1 4 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_4_2 : (checkBlock 4 2 4 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_4_3 : PLift (checkBlock 4 3 4 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_4_4 : (checkBlock 4 4 4 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_4_5 : PLift (checkBlock 4 5 4 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_4_6 : (checkBlock 4 6 4 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_4_7 : PLift (checkBlock 4 7 4 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_4_8 : (checkBlock 4 8 4 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_4_9 : PLift (checkBlock 4 9 4 150 = true) := ⟨by decide +kernel⟩
theorem cover_4 (i : ℕ) (lo : 1 ≤ i) (hi : i < 10) : checkBlock 4 i 4 150 = true := by
  have H : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases H with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4_1.down
  · exact block_4_2
  · exact block_4_3.down
  · exact block_4_4
  · exact block_4_5.down
  · exact block_4_6
  · exact block_4_7.down
  · exact block_4_8
  · exact block_4_9.down
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_10 : (checkBlock 4 10 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_11 : PLift (checkBlock 4 11 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_12 : (checkBlock 4 12 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_13 : PLift (checkBlock 4 13 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_14 : (checkBlock 4 14 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_15 : PLift (checkBlock 4 15 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_16 : (checkBlock 4 16 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_17 : PLift (checkBlock 4 17 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_18 : (checkBlock 4 18 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_19 : PLift (checkBlock 4 19 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_20 : (checkBlock 4 20 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_21 : PLift (checkBlock 4 21 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_22 : (checkBlock 4 22 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_23 : PLift (checkBlock 4 23 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_24 : (checkBlock 4 24 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_25 : PLift (checkBlock 4 25 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_26 : (checkBlock 4 26 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_27 : PLift (checkBlock 4 27 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_28 : (checkBlock 4 28 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_29 : PLift (checkBlock 4 29 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_30 : (checkBlock 4 30 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_31 : PLift (checkBlock 4 31 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_32 : (checkBlock 4 32 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_33 : PLift (checkBlock 4 33 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_34 : (checkBlock 4 34 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_35 : PLift (checkBlock 4 35 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_36 : (checkBlock 4 36 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_37 : PLift (checkBlock 4 37 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_38 : (checkBlock 4 38 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_39 : PLift (checkBlock 4 39 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_40 : (checkBlock 4 40 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_41 : PLift (checkBlock 4 41 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_42 : (checkBlock 4 42 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_43 : PLift (checkBlock 4 43 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_44 : (checkBlock 4 44 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_45 : PLift (checkBlock 4 45 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_46 : (checkBlock 4 46 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_47 : PLift (checkBlock 4 47 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_48 : (checkBlock 4 48 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_49 : PLift (checkBlock 4 49 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_50 : (checkBlock 4 50 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_51 : PLift (checkBlock 4 51 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_52 : (checkBlock 4 52 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_53 : PLift (checkBlock 4 53 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_54 : (checkBlock 4 54 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_55 : PLift (checkBlock 4 55 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_56 : (checkBlock 4 56 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_57 : PLift (checkBlock 4 57 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_58 : (checkBlock 4 58 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_59 : PLift (checkBlock 4 59 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_60 : (checkBlock 4 60 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_61 : PLift (checkBlock 4 61 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_62 : (checkBlock 4 62 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_63 : PLift (checkBlock 4 63 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_64 : (checkBlock 4 64 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_65 : PLift (checkBlock 4 65 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_66 : (checkBlock 4 66 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_67 : PLift (checkBlock 4 67 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_68 : (checkBlock 4 68 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_69 : PLift (checkBlock 4 69 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_70 : (checkBlock 4 70 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_71 : PLift (checkBlock 4 71 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_72 : (checkBlock 4 72 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_73 : PLift (checkBlock 4 73 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_74 : (checkBlock 4 74 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_75 : PLift (checkBlock 4 75 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_76 : (checkBlock 4 76 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_77 : PLift (checkBlock 4 77 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_78 : (checkBlock 4 78 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_79 : PLift (checkBlock 4 79 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_80 : (checkBlock 4 80 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_81 : PLift (checkBlock 4 81 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_82 : (checkBlock 4 82 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_83 : PLift (checkBlock 4 83 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_84 : (checkBlock 4 84 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_85 : PLift (checkBlock 4 85 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_86 : (checkBlock 4 86 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_87 : PLift (checkBlock 4 87 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_88 : (checkBlock 4 88 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_89 : PLift (checkBlock 4 89 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_90 : (checkBlock 4 90 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_91 : PLift (checkBlock 4 91 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_92 : (checkBlock 4 92 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_93 : PLift (checkBlock 4 93 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_94 : (checkBlock 4 94 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_95 : PLift (checkBlock 4 95 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_96 : (checkBlock 4 96 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_97 : PLift (checkBlock 4 97 5 150 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block_5_98 : (checkBlock 4 98 5 150 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def block_5_99 : PLift (checkBlock 4 99 5 150 = true) := ⟨by decide +kernel⟩
theorem cover_5 (i : ℕ) (lo : 10 ≤ i) (hi : i < 100) : checkBlock 4 i 5 150 = true := by
  interval_cases i
  · exact block_5_10
  · exact block_5_11.down
  · exact block_5_12
  · exact block_5_13.down
  · exact block_5_14
  · exact block_5_15.down
  · exact block_5_16
  · exact block_5_17.down
  · exact block_5_18
  · exact block_5_19.down
  · exact block_5_20
  · exact block_5_21.down
  · exact block_5_22
  · exact block_5_23.down
  · exact block_5_24
  · exact block_5_25.down
  · exact block_5_26
  · exact block_5_27.down
  · exact block_5_28
  · exact block_5_29.down
  · exact block_5_30
  · exact block_5_31.down
  · exact block_5_32
  · exact block_5_33.down
  · exact block_5_34
  · exact block_5_35.down
  · exact block_5_36
  · exact block_5_37.down
  · exact block_5_38
  · exact block_5_39.down
  · exact block_5_40
  · exact block_5_41.down
  · exact block_5_42
  · exact block_5_43.down
  · exact block_5_44
  · exact block_5_45.down
  · exact block_5_46
  · exact block_5_47.down
  · exact block_5_48
  · exact block_5_49.down
  · exact block_5_50
  · exact block_5_51.down
  · exact block_5_52
  · exact block_5_53.down
  · exact block_5_54
  · exact block_5_55.down
  · exact block_5_56
  · exact block_5_57.down
  · exact block_5_58
  · exact block_5_59.down
  · exact block_5_60
  · exact block_5_61.down
  · exact block_5_62
  · exact block_5_63.down
  · exact block_5_64
  · exact block_5_65.down
  · exact block_5_66
  · exact block_5_67.down
  · exact block_5_68
  · exact block_5_69.down
  · exact block_5_70
  · exact block_5_71.down
  · exact block_5_72
  · exact block_5_73.down
  · exact block_5_74
  · exact block_5_75.down
  · exact block_5_76
  · exact block_5_77.down
  · exact block_5_78
  · exact block_5_79.down
  · exact block_5_80
  · exact block_5_81.down
  · exact block_5_82
  · exact block_5_83.down
  · exact block_5_84
  · exact block_5_85.down
  · exact block_5_86
  · exact block_5_87.down
  · exact block_5_88
  · exact block_5_89.down
  · exact block_5_90
  · exact block_5_91.down
  · exact block_5_92
  · exact block_5_93.down
  · exact block_5_94
  · exact block_5_95.down
  · exact block_5_96
  · exact block_5_97.down
  · exact block_5_98
  · exact block_5_99.down

theorem from_block_range {width goal fuel n : ℕ} (hg : goal < 17)
    (hw : width ≤ goal) (pos : 10^goal ≤ n) (top : n < 10^(goal+1))
    (check : ∀ i, 10^(goal-width) ≤ i → i < 10^(goal+1-width) → checkBlock width i goal fuel = true) :
    ∃ k : ℕ, f^[k] n < 10^goal := by
  let hi := n/10^width
  let lo := n%10^width
  have den : 0 < 10^width := by positivity
  have loBound : lo < 10^width := Nat.mod_lt _ den
  have eq : 10^width*hi+lo = n := Nat.div_add_mod _ _
  have smaller : 10^(goal-width) ≤ hi := by
    apply (Nat.le_div_iff_mul_le den).2
    simpa [←pow_add,Nat.sub_add_cancel hw] using pos
  have larger : hi < 10^(goal+1-width) := by
    apply (Nat.div_lt_iff_lt_mul den).2
    simpa [←pow_add,Nat.sub_add_cancel (by omega : width ≤ goal+1)] using top
  have sz := (Nat.digits_length_le_iff (by decide : 1 < 10) hi).2 larger
  obtain ⟨k,h⟩ := block_reaches (show 0<hi from lt_of_lt_of_le (by positivity : 0 < 10^(goal-width)) smaller)
    (show width+(Nat.digits 10 hi).length ≤ 17 by omega) loBound hg (check hi smaller larger)
  exact ⟨k,by simpa only [eq] using h⟩

theorem small_million (n : ℕ) (bound : n < 1000000) : hits n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 10
    · exact small_ten n small
    by_cases d1 : n < 100
    · obtain ⟨j,hj⟩ := from_block_range (n:=n) (width:=1) (goal:=1) (by decide) (by decide) (by omega) d1 cover_1
      obtain ⟨k,hk⟩ := ih (f^[j] n) (by omega) (by omega)
      exact ⟨k+j,by simpa only [Function.iterate_add_apply] using hk⟩
    by_cases d2 : n < 1000
    · obtain ⟨j,hj⟩ := from_block_range (n:=n) (width:=2) (goal:=2) (by decide) (by decide) (by omega) d2 cover_2
      obtain ⟨k,hk⟩ := ih (f^[j] n) (by omega) (by omega)
      exact ⟨k+j,by simpa only [Function.iterate_add_apply] using hk⟩
    by_cases d3 : n < 10000
    · obtain ⟨j,hj⟩ := from_block_range (n:=n) (width:=3) (goal:=3) (by decide) (by decide) (by omega) d3 cover_3
      obtain ⟨k,hk⟩ := ih (f^[j] n) (by omega) (by omega)
      exact ⟨k+j,by simpa only [Function.iterate_add_apply] using hk⟩
    by_cases d4 : n < 100000
    · obtain ⟨j,hj⟩ := from_block_range (n:=n) (width:=4) (goal:=4) (by decide) (by decide) (by omega) d4 cover_4
      obtain ⟨k,hk⟩ := ih (f^[j] n) (by omega) (by omega)
      exact ⟨k+j,by simpa only [Function.iterate_add_apply] using hk⟩
    have d5 : n < 1000000 := bound
    obtain ⟨j,hj⟩ := from_block_range (n:=n) (width:=4) (goal:=5) (by decide) (by decide) (by omega) d5 cover_5
    obtain ⟨k,hk⟩ := ih (f^[j] n) (by omega) (by omega)
    exact ⟨k+j,by simpa only [Function.iterate_add_apply] using hk⟩
end SinglePass.Packed

namespace SinglePass
open OMA.S_oeis_a306384

def paths (t : Table) : ℕ → ℕ → List (List ℕ)
  | fuel, node => if node < t.offset then [[]] else match fuel with
    | 0 => []
    | k+1 => (List.range 10).flatMap (fun d => (paths t k (child t node d)).map (d::·))

def fullPaths (t : Table) (k : ℕ) (front : Bool) : List (List ℕ) :=
  ((List.range 10).filter (fun d => !front || d != 0)).flatMap
    (fun d => (paths t k (child t t.root d)).map (d::·))

theorem authenticated_path {t : Table} {front : Bool} {k node : ℕ} {rev : List ℕ}
    (ok : validateAt t front k node rev = true) (digits : List ℕ)
    (valid : ∀ a ∈ digits, a < 10) (width : k ≤ digits.length) :
    ∃ word ∈ paths t k node, word <+: digits ∧ word.length ≤ k ∧
      let v := readNode t node word
      v < t.offset ∧ localCheck t front v (rev.reverse ++ word) = true := by
  induction k generalizing node rev digits with
  | zero =>
    by_cases h : node < t.offset
    · exact ⟨[],by simp [paths,h],List.nil_prefix,by simp,h,by simpa [validateAt,h,readNode] using ok⟩
    · simp [validateAt,h] at ok
  | succ k ih =>
    by_cases h : node < t.offset
    · exact ⟨[],by simp [paths,h],List.nil_prefix,by simp,h,by simpa [validateAt,h,readNode] using ok⟩
    · cases digits with
      | nil => simp at width
      | cons d rest =>
        have hd := valid d (by simp)
        rw [validateAt,if_neg h] at ok
        have childOK := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok d (List.mem_range.mpr hd))).2
        obtain ⟨u,mem,pre,sz,leaf,pass⟩ := ih childOK rest (fun a ha => valid a (by simp [ha])) (by simpa using width)
        refine ⟨d::u,?_,?_,by simpa using sz,?_,?_⟩
        · rw [paths,if_neg h]
          exact List.mem_flatMap.mpr ⟨d,List.mem_range.mpr hd,List.mem_map.mpr ⟨u,mem,rfl⟩⟩
        · obtain ⟨v,hv⟩ := pre
          exact ⟨v,congrArg (d::·) hv⟩
        · simpa only [readNode,if_neg h] using leaf
        · simpa [readNode,h,List.append_assoc] using pass

theorem concrete_window {t : Table} {front : Bool} {k d : ℕ} (r : List ℕ)
    (root : t.offset ≤ t.root) (headOK : (!front || d != 0) = true) (hd : d < 10)
    (cert : validateAt t front k (child t t.root d) [d] = true)
    (digits : ∀ a ∈ r, a < 10) (long : k ≤ r.length) :
    ∃ u ∈ fullPaths t k front, u <+: d::r ∧ u.length ≤ k+1 ∧
      localCheck t front (worst t (d::r)) u = true := by
  obtain ⟨u,mem,⟨v,eq⟩,sz,leaf,pass⟩ := authenticated_path cert r digits long
  refine ⟨d::u,List.mem_flatMap.mpr ⟨d,List.mem_filter.mpr ⟨List.mem_range.mpr hd,headOK⟩,List.mem_map.mpr ⟨u,mem,rfl⟩⟩,
    ⟨v,congrArg (d::·) eq⟩,by simpa using sz,?_⟩
  rw [←eq]
  have E : worst t (d::(u++v)) = readNode t (child t t.root d) u := by
    unfold worst
    rw [readNode,if_neg (by omega),read_join,read_leaf t leaf]
    simp [ceiling,leaf]
  simpa only [E,List.reverse_singleton,List.singleton_append] using pass

theorem windows_at (n : ℕ) (nz : n ≠ 0) :
    let w := Nat.digits 10 n
    ∃ h ∈ fullPaths head 5 true, ∃ t ∈ fullPaths tail 8 false,
      h <+: padded w.reverse ∧ t <+: padded w ∧ t.length ≤ 9 ∧
      localCheck head true (worst head (padded w.reverse)) h = true ∧
      localCheck tail false (worst tail (padded w)) t = true := by
  dsimp only
  let w := Nat.digits 10 n
  have digit : ∀ a ∈ w, a < 10 := fun a ha => Nat.digits_lt_base (by decide : 2 ≤ 10) ha
  have dne : w ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr nz
  obtain ⟨d,r,er⟩ := List.exists_cons_of_ne_nil dne
  obtain ⟨a,s,es⟩ := List.exists_cons_of_ne_nil (show w.reverse ≠ [] by simpa using dne)
  have top : a ≠ 0 := by
    have ne := Nat.getLast_digit_ne_zero 10 nz
    change w.getLast _ ≠ 0 at ne
    simpa [List.reverse_eq_iff.mp es] using ne
  have dh := padded_digits _ (fun b hb => digit b (List.mem_reverse.mp hb))
  have dt := padded_digits _ digit
  have eh : padded w.reverse = a::padded s := by simp [padded,es]
  have et : padded w = d::padded r := by simp [padded,er]
  rw [eh] at dh
  rw [et] at dt
  obtain ⟨h,hh,hp,_,hc⟩ := concrete_window (padded s) (by decide : head.offset ≤ head.root)
    (by simpa using top : (!true || a != 0) = true) (dh a (by simp))
    (head_valid a (by omega) (dh a (by simp))) (fun b hb => dh b (by simp [hb])) (by simp [padded])
  obtain ⟨t,th,tp,ts,tc⟩ := concrete_window (padded r) (by decide : tail.offset ≤ tail.root)
    (by simp : (!false || d != 0) = true) (dt d (by simp))
    (tail_valid d (dt d (by simp))) (fun b hb => dt b (by simp [hb])) (by simp [padded])
  exact ⟨h,hh,t,th,eh.symm ▸ hp,et.symm ▸ tp,ts,eh.symm ▸ hc,et.symm ▸ tc⟩

def alternative (n : ℕ) : Prop := hits n ∨ rank (f n) < rank n

def NearHead (p : List ℕ) : Prop :=
  ∃ h ∈ fullPaths head 5 true, p <+: h ∨ ∃ d < 10, p = h ++ [d]

theorem short_domain
    (tails : ∀ t ∈ fullPaths tail 8 false, ∀ k ≤ t.length, alternative (Nat.ofDigits 10 (t.take k)))
    (boxes : ∀ p, NearHead p → ∀ t ∈ fullPaths tail 8 false,
      7 ≤ p.length + t.length → p.length + t.length ≤ 16 →
      alternative (Nat.ofDigits 10 (t ++ p.reverse)))
    (n : ℕ) : hits n := by
  induction n using (measure rank).wf.induction with
  | h n ih =>
    by_cases sm : n < 1000000
    · exact Packed.small_million n sm
    suffices good : alternative n by
      obtain done | less := good
      · exact done
      · obtain ⟨j,hj⟩ := ih (f n) less
        exact ⟨j+1,by simpa only [Function.iterate_succ_apply] using hj⟩
    let w := Nat.digits 10 n
    have len : 7 ≤ w.length := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 (by omega)
    by_cases lg : 17 ≤ w.length
    · exact Or.inr (large_descent n lg)
    obtain ⟨h,hh,t,th,hp,tp,tw,hc,tc⟩ := windows_at n (by omega)
    have value : Nat.ofDigits 10 w = n := Nat.ofDigits_digits _ _
    have wp : w <+: padded w := List.prefix_append _ _
    by_cases st : w.length ≤ t.length
    · have eq := List.prefix_iff_eq_take.mp (List.prefix_of_prefix_length_le wp tp st)
      rw [←value,eq]
      exact tails t th w.length st
    obtain ⟨r,er⟩ := List.prefix_of_prefix_length_le tp wp (by omega)
    have rp : r.reverse <+: padded w.reverse := by
      have q := (show r <:+ w from ⟨t,er⟩).reverse
      exact q.trans (List.prefix_append _ _)
    have wl := congrArg List.length er
    simp only [List.length_append] at wl
    by_cases gap : h.length + 2 ≤ r.length
    · have pre := List.prefix_of_prefix_length_le hp rp (by simp; omega)
      obtain ⟨m,em⟩ := pre
      have dec := congrArg List.reverse em
      simp only [List.reverse_append,List.reverse_reverse] at dec
      have eq : w = t ++ m.reverse ++ h.reverse := by simpa only [List.append_assoc] using er.symm.trans (congrArg (t++·) dec.symm)
      have ml := congrArg List.length em
      simp only [List.length_append,List.length_reverse] at ml
      exact Or.inr (window_descent n h m.reverse t eq (by simp; omega) tw hc tc)
    have near : NearHead r.reverse := by
      refine ⟨h,hh,?_⟩
      by_cases sh : r.length ≤ h.length
      · exact Or.inl (List.prefix_of_prefix_length_le rp hp (by simpa using sh))
      · obtain ⟨z,ez⟩ := List.prefix_of_prefix_length_le hp rp (by simp; omega)
        have zl := congrArg List.length ez
        simp only [List.length_append,List.length_reverse] at zl
        have zlen : z.length = 1 := by omega
        obtain ⟨a,za⟩ := List.length_eq_one_iff.mp zlen
        subst z
        have ar : a ∈ r.reverse := by rw [←ez]; simp
        have aw : a ∈ Nat.digits 10 n := by change a ∈ w; rw [←er]; exact List.mem_append_right _ (List.mem_reverse.mp ar)
        exact Or.inr ⟨a,Nat.digits_lt_base (by decide) aw,ez.symm⟩
    have result := boxes _ near t th (by simp; omega) (by simp; omega)
    simpa only [List.reverse_reverse,er,value] using result
end SinglePass

namespace SinglePass.Packed
open OMA.S_oeis_a306384

def mergeBands (width : ℕ) (lo hi : State) : State :=
  ⟨mergePlane width lo.b0 hi.b0, mergePlane width lo.b1 hi.b1,
    mergePlane width lo.b2 hi.b2, mergePlane width lo.b3 hi.b3,
    mergePlane width lo.occupied hi.occupied⟩

theorem mergeBands_low {width l : ℕ} (side : l<width) {lo hi : State} {w : List ℕ}
    (r : Dense lo l w) : Dense (mergeBands width lo hi) l w := by
  refine ⟨r.1,fun j hj => ?_⟩
  simpa only [mergeBands,State.digit,mergePlane_bit _ _ _ _ _ hj,if_pos side] using r.2 j hj

theorem mergeBands_high {width l : ℕ} (side : width≤l) {lo hi : State} {w : List ℕ}
    (r : Dense hi (l-width) w) : Dense (mergeBands width lo hi) l w := by
  refine ⟨r.1,fun j hj => ?_⟩
  simpa only [mergeBands,State.digit,mergePlane_bit _ _ _ _ _ hj,if_neg (Nat.not_lt.mpr side)]
    using r.2 j hj

private def packSplit : ℕ → List (List ℕ) → State
  | 0, ws => pack ws
  | fuel+1, ws =>
    if ws.length ≤ 1 then pack ws
    else
      let mid := ws.length/2
      mergeBands mid (packSplit fuel (ws.take mid)) (packSplit fuel (ws.drop mid))

private theorem packSplit_dense (fuel : ℕ) {words : List (List ℕ)}
    (sizes : ∀ w ∈ words, w.length ≤ 17) (digits : ∀ w ∈ words, ∀ a ∈ w, a<10)
    {l : ℕ} (hl : l<words.length) : Dense (packSplit fuel words) l words[l] := by
  induction fuel generalizing words l with
  | zero => exact pack_dense sizes digits hl
  | succ fuel ih =>
    rw [packSplit]
    split
    · exact pack_dense sizes digits hl
    · let mid := words.length/2
      change Dense (mergeBands mid (packSplit fuel (words.take mid))
        (packSplit fuel (words.drop mid))) l words[l]
      have tSubset := (List.take_prefix mid words).sublist.subset
      have dSubset := (List.drop_suffix mid words).sublist.subset
      by_cases h : l < mid
      · have inTake : l < (words.take mid).length := by simp [List.length_take]; omega
        have low := ih (fun w hw => sizes w (tSubset hw))
          (fun w hw => digits w (tSubset hw)) inTake
        apply mergeBands_low h
        simpa only [List.getElem_take] using low
      · have sup : mid≤l := by omega
        have inDrop : (l-mid) < (words.drop mid).length := by simp; omega
        have high := ih (fun w hw => sizes w (dSubset hw))
          (fun w hw => digits w (dSubset hw)) inDrop
        apply mergeBands_high sup
        have eq : mid + (l-mid) = l := by omega
        simpa only [List.getElem_drop,eq] using high



def packBalanced (words : List (List ℕ)) : State :=
  packSplit (words.length.log2+1) words

theorem packBalanced_dense {words : List (List ℕ)}
    (sizes : ∀ w ∈ words, w.length ≤ 17) (digits : ∀ w ∈ words, ∀ a ∈ w, a<10)
    {l : ℕ} (hl : l<words.length) : Dense (packBalanced words) l words[l] :=
  packSplit_dense _ sizes digits hl

def fitWords (words : List (List ℕ)) : Bool := words.all fun w => decide (w.length ≤ 17) && w.all (fun a => decide (a < 10))

def checkWords (words : List (List ℕ)) : Bool :=
  fitWords words && forceState (packBalanced words)
    (batchVisit words.length 6 160 (column words.length 0))

theorem checkWords_sound {words : List (List ℕ)} (yes : checkWords words = true)
    (w : List ℕ) (mem : w ∈ words) : hits (Nat.ofDigits 10 w) := by
  obtain ⟨fits,packed⟩ := Bool.and_eq_true_iff.mp yes
  have good (x : List ℕ) (hx : x ∈ words) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fits x hx)
  obtain ⟨l,hl,eq⟩ := List.mem_iff_getElem.mp mem
  have rep := packBalanced_dense (fun x hx => of_decide_eq_true (good x hx).1)
    (fun x hx a ha => of_decide_eq_true (List.all_eq_true.mp (good x hx).2 a ha)) hl
  rw [eq] at rep
  simp only [forceState_eq] at packed
  have active := column_bit (lanes:=words.length) (l:=l) (j:=0) (k:=0) (by decide) (by decide)
  simp only [decide_eq_true hl,decide_true,Bool.true_and] at active
  have hd := fun a ha => of_decide_eq_true (List.all_eq_true.mp (good w mem).2 a ha)
  obtain ⟨k,hk⟩ := batchVisit_sound hl (by decide : 6<17) 160 active ⟨w,rep,hd,rfl⟩ packed
  obtain ⟨j,hj⟩ := small_million _ hk
  exact ⟨j+k,by simpa only [Function.iterate_add_apply] using hj⟩

end SinglePass.Packed
namespace SinglePass
open OMA.S_oeis_a306384
def tailPair (d e : ℕ) : List (List ℕ) :=
  (paths tail 7 (child tail (child tail tail.root d) e)).map (fun r => d::e::r)

def tailCandidates (d e : ℕ) : List (List ℕ) :=
  (tailPair d e).flatMap fun w => ((List.range (w.length+1)).filter (fun k => decide (7 ≤ k))).map fun k => w.take k

end SinglePass

namespace SinglePass
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin0_0 : (Packed.checkWords (tailCandidates 0 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin0_1 : PLift (Packed.checkWords (tailCandidates 0 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin0_2 : (Packed.checkWords (tailCandidates 0 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin0_3 : PLift (Packed.checkWords (tailCandidates 0 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin0_4 : (Packed.checkWords (tailCandidates 0 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin0_5 : PLift (Packed.checkWords (tailCandidates 0 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin0_6 : (Packed.checkWords (tailCandidates 0 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin0_7 : PLift (Packed.checkWords (tailCandidates 0 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin0_8 : (Packed.checkWords (tailCandidates 0 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin0_9 : PLift (Packed.checkWords (tailCandidates 0 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin0 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 0 e) = true := by
  match e with
  | 0 => exact tailBasin0_0
  | 1 => exact tailBasin0_1.down
  | 2 => exact tailBasin0_2
  | 3 => exact tailBasin0_3.down
  | 4 => exact tailBasin0_4
  | 5 => exact tailBasin0_5.down
  | 6 => exact tailBasin0_6
  | 7 => exact tailBasin0_7.down
  | 8 => exact tailBasin0_8
  | 9 => exact tailBasin0_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin1_0 : (Packed.checkWords (tailCandidates 1 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin1_1 : PLift (Packed.checkWords (tailCandidates 1 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin1_2 : (Packed.checkWords (tailCandidates 1 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin1_3 : PLift (Packed.checkWords (tailCandidates 1 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin1_4 : (Packed.checkWords (tailCandidates 1 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin1_5 : PLift (Packed.checkWords (tailCandidates 1 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin1_6 : (Packed.checkWords (tailCandidates 1 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin1_7 : PLift (Packed.checkWords (tailCandidates 1 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin1_8 : (Packed.checkWords (tailCandidates 1 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin1_9 : PLift (Packed.checkWords (tailCandidates 1 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin1 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 1 e) = true := by
  match e with
  | 0 => exact tailBasin1_0
  | 1 => exact tailBasin1_1.down
  | 2 => exact tailBasin1_2
  | 3 => exact tailBasin1_3.down
  | 4 => exact tailBasin1_4
  | 5 => exact tailBasin1_5.down
  | 6 => exact tailBasin1_6
  | 7 => exact tailBasin1_7.down
  | 8 => exact tailBasin1_8
  | 9 => exact tailBasin1_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin2_0 : (Packed.checkWords (tailCandidates 2 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin2_1 : PLift (Packed.checkWords (tailCandidates 2 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin2_2 : (Packed.checkWords (tailCandidates 2 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin2_3 : PLift (Packed.checkWords (tailCandidates 2 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin2_4 : (Packed.checkWords (tailCandidates 2 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin2_5 : PLift (Packed.checkWords (tailCandidates 2 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin2_6 : (Packed.checkWords (tailCandidates 2 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin2_7 : PLift (Packed.checkWords (tailCandidates 2 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin2_8 : (Packed.checkWords (tailCandidates 2 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin2_9 : PLift (Packed.checkWords (tailCandidates 2 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin2 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 2 e) = true := by
  match e with
  | 0 => exact tailBasin2_0
  | 1 => exact tailBasin2_1.down
  | 2 => exact tailBasin2_2
  | 3 => exact tailBasin2_3.down
  | 4 => exact tailBasin2_4
  | 5 => exact tailBasin2_5.down
  | 6 => exact tailBasin2_6
  | 7 => exact tailBasin2_7.down
  | 8 => exact tailBasin2_8
  | 9 => exact tailBasin2_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin3_0 : (Packed.checkWords (tailCandidates 3 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin3_1 : PLift (Packed.checkWords (tailCandidates 3 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin3_2 : (Packed.checkWords (tailCandidates 3 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin3_3 : PLift (Packed.checkWords (tailCandidates 3 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin3_4 : (Packed.checkWords (tailCandidates 3 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin3_5 : PLift (Packed.checkWords (tailCandidates 3 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin3_6 : (Packed.checkWords (tailCandidates 3 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin3_7 : PLift (Packed.checkWords (tailCandidates 3 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin3_8 : (Packed.checkWords (tailCandidates 3 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin3_9 : PLift (Packed.checkWords (tailCandidates 3 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin3 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 3 e) = true := by
  match e with
  | 0 => exact tailBasin3_0
  | 1 => exact tailBasin3_1.down
  | 2 => exact tailBasin3_2
  | 3 => exact tailBasin3_3.down
  | 4 => exact tailBasin3_4
  | 5 => exact tailBasin3_5.down
  | 6 => exact tailBasin3_6
  | 7 => exact tailBasin3_7.down
  | 8 => exact tailBasin3_8
  | 9 => exact tailBasin3_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin4_0 : (Packed.checkWords (tailCandidates 4 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin4_1 : PLift (Packed.checkWords (tailCandidates 4 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin4_2 : (Packed.checkWords (tailCandidates 4 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin4_3 : PLift (Packed.checkWords (tailCandidates 4 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin4_4 : (Packed.checkWords (tailCandidates 4 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin4_5 : PLift (Packed.checkWords (tailCandidates 4 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin4_6 : (Packed.checkWords (tailCandidates 4 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin4_7 : PLift (Packed.checkWords (tailCandidates 4 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin4_8 : (Packed.checkWords (tailCandidates 4 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin4_9 : PLift (Packed.checkWords (tailCandidates 4 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin4 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 4 e) = true := by
  match e with
  | 0 => exact tailBasin4_0
  | 1 => exact tailBasin4_1.down
  | 2 => exact tailBasin4_2
  | 3 => exact tailBasin4_3.down
  | 4 => exact tailBasin4_4
  | 5 => exact tailBasin4_5.down
  | 6 => exact tailBasin4_6
  | 7 => exact tailBasin4_7.down
  | 8 => exact tailBasin4_8
  | 9 => exact tailBasin4_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin5_0 : (Packed.checkWords (tailCandidates 5 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin5_1 : PLift (Packed.checkWords (tailCandidates 5 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin5_2 : (Packed.checkWords (tailCandidates 5 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin5_3 : PLift (Packed.checkWords (tailCandidates 5 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin5_4 : (Packed.checkWords (tailCandidates 5 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin5_5 : PLift (Packed.checkWords (tailCandidates 5 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin5_6 : (Packed.checkWords (tailCandidates 5 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin5_7 : PLift (Packed.checkWords (tailCandidates 5 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin5_8 : (Packed.checkWords (tailCandidates 5 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin5_9 : PLift (Packed.checkWords (tailCandidates 5 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin5 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 5 e) = true := by
  match e with
  | 0 => exact tailBasin5_0
  | 1 => exact tailBasin5_1.down
  | 2 => exact tailBasin5_2
  | 3 => exact tailBasin5_3.down
  | 4 => exact tailBasin5_4
  | 5 => exact tailBasin5_5.down
  | 6 => exact tailBasin5_6
  | 7 => exact tailBasin5_7.down
  | 8 => exact tailBasin5_8
  | 9 => exact tailBasin5_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin6_0 : (Packed.checkWords (tailCandidates 6 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin6_1 : PLift (Packed.checkWords (tailCandidates 6 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin6_2 : (Packed.checkWords (tailCandidates 6 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin6_3 : PLift (Packed.checkWords (tailCandidates 6 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin6_4 : (Packed.checkWords (tailCandidates 6 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin6_5 : PLift (Packed.checkWords (tailCandidates 6 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin6_6 : (Packed.checkWords (tailCandidates 6 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin6_7 : PLift (Packed.checkWords (tailCandidates 6 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin6_8 : (Packed.checkWords (tailCandidates 6 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin6_9 : PLift (Packed.checkWords (tailCandidates 6 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin6 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 6 e) = true := by
  match e with
  | 0 => exact tailBasin6_0
  | 1 => exact tailBasin6_1.down
  | 2 => exact tailBasin6_2
  | 3 => exact tailBasin6_3.down
  | 4 => exact tailBasin6_4
  | 5 => exact tailBasin6_5.down
  | 6 => exact tailBasin6_6
  | 7 => exact tailBasin6_7.down
  | 8 => exact tailBasin6_8
  | 9 => exact tailBasin6_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin7_0 : (Packed.checkWords (tailCandidates 7 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin7_1 : PLift (Packed.checkWords (tailCandidates 7 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin7_2 : (Packed.checkWords (tailCandidates 7 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin7_3 : PLift (Packed.checkWords (tailCandidates 7 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin7_4 : (Packed.checkWords (tailCandidates 7 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin7_5 : PLift (Packed.checkWords (tailCandidates 7 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin7_6 : (Packed.checkWords (tailCandidates 7 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin7_7 : PLift (Packed.checkWords (tailCandidates 7 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin7_8 : (Packed.checkWords (tailCandidates 7 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin7_9 : PLift (Packed.checkWords (tailCandidates 7 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin7 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 7 e) = true := by
  match e with
  | 0 => exact tailBasin7_0
  | 1 => exact tailBasin7_1.down
  | 2 => exact tailBasin7_2
  | 3 => exact tailBasin7_3.down
  | 4 => exact tailBasin7_4
  | 5 => exact tailBasin7_5.down
  | 6 => exact tailBasin7_6
  | 7 => exact tailBasin7_7.down
  | 8 => exact tailBasin7_8
  | 9 => exact tailBasin7_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin8_0 : (Packed.checkWords (tailCandidates 8 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin8_1 : PLift (Packed.checkWords (tailCandidates 8 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin8_2 : (Packed.checkWords (tailCandidates 8 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin8_3 : PLift (Packed.checkWords (tailCandidates 8 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin8_4 : (Packed.checkWords (tailCandidates 8 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin8_5 : PLift (Packed.checkWords (tailCandidates 8 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin8_6 : (Packed.checkWords (tailCandidates 8 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin8_7 : PLift (Packed.checkWords (tailCandidates 8 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin8_8 : (Packed.checkWords (tailCandidates 8 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin8_9 : PLift (Packed.checkWords (tailCandidates 8 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin8 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 8 e) = true := by
  match e with
  | 0 => exact tailBasin8_0
  | 1 => exact tailBasin8_1.down
  | 2 => exact tailBasin8_2
  | 3 => exact tailBasin8_3.down
  | 4 => exact tailBasin8_4
  | 5 => exact tailBasin8_5.down
  | 6 => exact tailBasin8_6
  | 7 => exact tailBasin8_7.down
  | 8 => exact tailBasin8_8
  | 9 => exact tailBasin8_9.down
  | k+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin9_0 : (Packed.checkWords (tailCandidates 9 0) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin9_1 : PLift (Packed.checkWords (tailCandidates 9 1) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin9_2 : (Packed.checkWords (tailCandidates 9 2) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin9_3 : PLift (Packed.checkWords (tailCandidates 9 3) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin9_4 : (Packed.checkWords (tailCandidates 9 4) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin9_5 : PLift (Packed.checkWords (tailCandidates 9 5) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin9_6 : (Packed.checkWords (tailCandidates 9 6) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin9_7 : PLift (Packed.checkWords (tailCandidates 9 7) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tailBasin9_8 : (Packed.checkWords (tailCandidates 9 8) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def tailBasin9_9 : PLift (Packed.checkWords (tailCandidates 9 9) = true) := ⟨by decide +kernel⟩
theorem tailBasin9 (e : ℕ) (bound : e < 10) : Packed.checkWords (tailCandidates 9 e) = true := by
  match e with
  | 0 => exact tailBasin9_0
  | 1 => exact tailBasin9_1.down
  | 2 => exact tailBasin9_2
  | 3 => exact tailBasin9_3.down
  | 4 => exact tailBasin9_4
  | 5 => exact tailBasin9_5.down
  | 6 => exact tailBasin9_6
  | 7 => exact tailBasin9_7.down
  | 8 => exact tailBasin9_8
  | 9 => exact tailBasin9_9.down
  | k+10 => omega
theorem allTailBasin (d e : ℕ) (hd : d < 10) (he : e < 10) : Packed.checkWords (tailCandidates d e) = true := by
  match d with
  | 0 => exact tailBasin0 e he
  | 1 => exact tailBasin1 e he
  | 2 => exact tailBasin2 e he
  | 3 => exact tailBasin3 e he
  | 4 => exact tailBasin4 e he
  | 5 => exact tailBasin5 e he
  | 6 => exact tailBasin6 e he
  | 7 => exact tailBasin7 e he
  | 8 => exact tailBasin8 e he
  | 9 => exact tailBasin9 e he
  | k+10 => omega
theorem paths_digits {t : Table} {node k : ℕ} {u : List ℕ} (mem : u ∈ paths t k node) :
    ∀ a ∈ u, a < 10 := by
  induction k generalizing node u with
  | zero =>
    by_cases h : node < t.offset <;> simp [paths,h] at mem
    subst u; simp
  | succ k ih =>
    by_cases h : node < t.offset
    · simp [paths,h] at mem
      subst u; simp
    · rw [paths,if_neg h] at mem
      obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      intro a ha
      obtain rfl | ha := List.mem_cons.mp ha
      · exact List.mem_range.mp hd
      · exact ih hv a ha

theorem tails_done (t : List ℕ) (mem : t ∈ fullPaths tail 8 false) (k : ℕ) (hk : k ≤ t.length) :
    alternative (Nat.ofDigits 10 (t.take k)) := by
  left
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  have digit := List.mem_range.mp (List.mem_filter.mp hd).1
  by_cases small : k < 7
  · apply Packed.small_million
    have vd : ∀ a ∈ d::r, a < 10 := by
      intro a ha
      obtain rfl | ha := List.mem_cons.mp ha
      · exact digit
      · exact paths_digits hr a ha
    have bound := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
      (fun a ha => vd a ((List.take_sublist k (d::r)).subset ha))
    have len : ((d::r).take k).length ≤ 6 := by simp; omega
    exact bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) len)
  · have nonleaf : ¬child tail tail.root d < tail.offset := by
      intro h
      rw [paths,if_pos h] at hr
      have empty := List.mem_singleton.mp hr
      subst r; simp at hk; omega
    rw [paths,if_neg nonleaf] at hr
    obtain ⟨e,he,hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr'
    apply Packed.checkWords_sound (allTailBasin d e digit (List.mem_range.mp he))
    exact List.mem_flatMap.mpr ⟨d::e::v,List.mem_map.mpr ⟨v,hv,rfl⟩,
      List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true (by omega)⟩,rfl⟩⟩
end SinglePass

namespace SinglePass
theorem leaf_facts {t : Table} {front : Bool} {node k : ℕ} {rev w : List ℕ}
    (valid : validateAt t front k node rev = true) (mem : w ∈ paths t k node) :
    let v := readNode t node w
    v < t.offset ∧ localCheck t front v (rev.reverse++w) = true := by
  induction k generalizing node rev w with
  | zero =>
    by_cases h : node < t.offset
    · simp [paths,h] at mem
      simpa [mem,readNode,h,validateAt] using valid
    · simp [paths,h] at mem
  | succ k ih =>
    by_cases h : node < t.offset
    · simp [paths,h] at mem
      simpa [mem,readNode,h,validateAt] using valid
    · rw [validateAt,if_neg h] at valid
      rw [paths,if_neg h] at mem
      obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      have sub := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid d hd)).2
      simpa only [readNode,if_neg h,List.reverse_cons,List.append_assoc,List.singleton_append] using ih sub hv

theorem path_check {t : Table} {front : Bool} {k : ℕ} {w : List ℕ}
    (root : t.offset ≤ t.root)
    (cert : ∀ d < 10, (!front || d != 0) = true → validateAt t front k (child t t.root d) [d] = true)
    (mem : w ∈ fullPaths t k front) :
    readNode t t.root w < t.offset ∧ localCheck t front (lowBound t w) w = true := by
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨bound,nz⟩ := List.mem_filter.mp hd
  obtain ⟨leaf,checked⟩ := leaf_facts (cert d (List.mem_range.mp bound) nz) hv
  simpa only [lowBound,readNode,if_neg (show ¬t.root<t.offset by omega),if_pos leaf,List.reverse_singleton,
    List.singleton_append] using And.intro leaf checked

theorem head_path_check {w : List ℕ} (hm : w ∈ fullPaths head 5 true) :
    readNode head head.root w < head.offset ∧ localCheck head true (lowBound head w) w = true :=
  path_check (by decide : head.offset ≤ head.root)
    (fun d hd nz => head_valid d (by simp at nz; omega) hd) hm

theorem tail_path_check {w : List ℕ} (hm : w ∈ fullPaths tail 8 false) :
    readNode tail tail.root w < tail.offset ∧ localCheck tail false (lowBound tail w) w = true :=
  path_check (by decide : tail.offset ≤ tail.root) (fun d hd _ => tail_valid d hd) hm

theorem leaf_complete {t : Table} {u w : List ℕ} (leaf : readNode t t.root u < t.offset)
    (pre : u <+: w) : lowBound t u = worst t w := by
  obtain ⟨s,rfl⟩ := pre
  simp only [lowBound,worst,read_join,read_leaf t leaf,if_pos leaf,ceiling]
end SinglePass

namespace SinglePass
open OMA.S_oeis_a306384
def oneJoined (h t : List ℕ) (u : ℕ) : Bool :=
  let tc := doubleColumns 0 t
  let z := 2*u+tc.2
  decide ((doubledPiece true (z/10) h).getLast? = some (z%10) ∧ tc.1.getLast? = some (z%10))

def zeroJoined (h t : List ℕ) : Bool :=
  decide ((doubledPiece true (doubleColumns 0 t).2 h).getLast? = (doubledPiece false 0 t).getLast?)

theorem one_descent (n : ℕ) (h t : List ℕ) (u : ℕ)
    (ew : Nat.digits 10 n = t ++ [u] ++ h.reverse)
    (different : oneJoined h t u = false) (tw : t.length ≤ 9)
    (headOK : localCheck head true (worst head (padded (Nat.digits 10 n).reverse)) h = true)
    (tailOK : localCheck tail false (worst tail (padded (Nat.digits 10 n))) t = true) :
    rank (f n) < rank n := by
  let m := [u]
  have nonempty : 0 < m.length := by simp [m]
  let tc := doubleColumns 0 t
  let mc := doubleColumns tc.2 m
  let hd := (doubleHeadLE mc.2 h.reverse).reverse
  let md := mc.1.reverse
  let td := tc.1.reverse
  have valid : ∀ a ∈ t++m++h.reverse, a < 10 := fun a ha =>
    Nat.digits_lt_base (by decide : 2 ≤ 10) (ew ▸ ha)
  have carryT : tc.2 ≤ 1 := doubleColumns_carry (by decide) (fun d ht => valid d (by simp [ht]))
  have carryM : mc.2 ≤ 1 := doubleColumns_carry carryT (fun d hm => valid d (by simp [hm]))
  have dbl : (doubleHeadLE 0 (Nat.digits 10 n)).reverse = hd ++ md ++ td := by
    rw [ew,List.append_assoc,doubleHeadLE_append,doubleHeadLE_append]
    simp only [List.reverse_append,hd,md,td,tc,mc,m]
  let full := scan none (hd++md++td) none
  let hout := trimLeading (scan none hd md.head?)
  let tout := scan none td.reverse md.getLast?
  have out : (Nat.digits 10 (f n)).reverse = trimLeading full := by
    rw [next_word,dbl]
  have ls : md.length = m.length := by simp [md,mc,doubleColumns_length]
  have lt : td.length = t.length := by simp [td,tc,doubleColumns_length]
  have plen : (Nat.digits 10 (f n)).length = (trimLeading full).length := by simpa using congrArg List.length out
  have parts := separated_pieces hd md td (by omega)
  have hr : hout <+: padded (Nat.digits 10 (f n)).reverse :=
    (show hout <+: (Nat.digits 10 (f n)).reverse by rw [out]; exact parts.1).trans (List.prefix_append _ _)
  have tlen : tout.length ≤ 9 := by
    have := (scan_sublist none md.getLast? td.reverse).length_le
    simp only [List.length_reverse] at this
    exact this.trans (lt ▸ tw)
  have tr : tout <+: padded (Nat.digits 10 (f n)) := by
    have rev := List.reverse_eq_iff.mp out
    unfold padded
    rw [rev]
    exact suffix_after_trim parts.2 tlen
  have vd : ∀ a ∈ Nat.digits 10 (f n), a < 10 := fun a ha => Nat.digits_lt_base (by decide) ha
  have hmax := worst_prefix head_bounds hr (padded_digits _ (fun d h => vd _ (List.mem_reverse.mp h)))
  have tmax := worst_prefix tail_bounds tr (padded_digits _ vd)
  have hh := check_piece head true _ h mc.2 (by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp carryM with z | o; exact Or.inl z; exact Or.inr ⟨rfl,o⟩) md.head? headOK
  have tt := check_piece tail false _ t 0 (Or.inl rfl) md.getLast? tailOK
  change decide (96*hout.length + worst head hout ≤ 96*(h.length + lostSingleton hd md.head?) +
    worst head (padded (Nat.digits 10 n).reverse) + 19) = true at hh
  have tdeq : td.reverse = (doubleColumns 0 t).1 := by simp [td,tc]
  have tineq : 5*tout.length + worst tail tout + 1 ≤ 5*(t.length + lostSingleton td.reverse md.getLast?) +
    worst tail (padded (Nat.digits 10 n)) := by
    simpa only [tout,tdeq,boundPiece,retainedPiece,doubledPiece,Bool.false_eq_true,if_false,decide_eq_true_eq] using tt
  have hineq := of_decide_eq_true hh
  let z := (2*u+tc.2)%10
  have em : md = [z] := by simp [md,mc,m,z,doubleColumns]
  have dh : hd.getLast? ≠ some z ∨ td.head? ≠ some z := by
    have neq := of_decide_eq_false different
    rw [not_and_or] at neq
    simpa only [td,List.head?_reverse,hd,mc,doubleColumns,m,z,tc,doubledPiece,if_true,if_false] using neq
  have loss := one_length hd td z dh

  have revscan := congrArg List.length (scan_reverse md.getLast? none td)
  simp only [List.length_reverse] at revscan
  change (scan none td.reverse md.getLast?).length = _ at revscan
  have budget : (trimLeading full).length + lostSingleton hd md.head? + lostSingleton td.reverse md.getLast? ≤ hout.length + md.length + (scan md.getLast? td none).length := by
    simpa only [full,hout,em,List.head?_cons,List.getLast?_singleton] using loss
  change tout.length = _ at revscan
  have inlen := congrArg List.length ew
  simp only [List.length_append,List.length_reverse] at inlen
  change (Nat.digits 10 n).length = t.length + m.length + h.length at inlen
  dsimp only [rank]
  omega

end SinglePass

namespace SinglePass
open OMA.S_oeis_a306384
theorem zero_descent (n : ℕ) (h t : List ℕ) (ew : Nat.digits 10 n = t ++ h.reverse)
    (diff : zeroJoined h t = false) (tw : t.length ≤ 9)
    (hm : h ∈ fullPaths head 5 true) (tm : t ∈ fullPaths tail 8 false) :
    rank (f n) < rank n := by
  let c := (doubleColumns 0 t).2
  let dh := doubledPiece true c h
  let dt := doubledPiece false 0 t
  have hc : c ≤ 1 := doubleColumns_carry (by decide)
    (fun d ht => Nat.digits_lt_base (by decide) (ew ▸ List.mem_append_left _ ht))
  have nh : dh.getLast? ≠ dt.getLast? := of_decide_eq_false diff
  have hh := check_piece head true (lowBound head h) h c
    (by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with z | o; exact Or.inl z; exact Or.inr ⟨rfl,o⟩)
    dt.getLast? (head_path_check hm).2
  have tt := check_piece tail false (lowBound tail t) t 0 (Or.inl rfl) dh.getLast? (tail_path_check tm).2
  let hx := headKept h t
  let tx := tailKept h t
  change decide (96*(trimLeading hx).length + worst head (trimLeading hx) ≤
    96*(h.length + lostSingleton dh dt.getLast?) + lowBound head h + 19) = true at hh
  change decide (5*tx.length + worst tail tx + 1 ≤
    5*(t.length + lostSingleton dt dh.getLast?) + lowBound tail t) = true at tt
  rw [no_extra nh,Nat.add_zero] at hh
  rw [no_extra (Ne.symm nh),Nat.add_zero] at tt
  have H := of_decide_eq_true hh
  have T := of_decide_eq_true tt
  have len : tx.length ≤ 9 :=
    (scan_sublist none dh.getLast? dt).length_le.trans
      ((doubleColumns_length 0 t).le.trans tw)
  apply cut_descent n h t [] [] [] ew List.nil_prefix List.nil_prefix List.nil_prefix
  change 0 < cutHeadGain h hx [] [] + cutTailGain t tx []
  simp only [cutHeadGain,cutTailGain,List.append_nil,List.take_of_length_le len,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
end SinglePass

namespace SinglePass
open OMA.S_oeis_a306384
def OverlapClaim : Prop :=
  ∀ h ∈ fullPaths head 5 true, ∀ t ∈ fullPaths tail 8 false, ∀ g < h.length,
    let p := h.take g
    let raw := t ++ p.reverse
    7 ≤ raw.length → raw.length ≤ 16 → h <+: padded raw.reverse →
    alternative (Nat.ofDigits 10 raw)
def TouchClaim : Prop :=
  ∀ h ∈ fullPaths head 5 true, ∀ t ∈ fullPaths tail 8 false, zeroJoined h t = true →
    alternative (Nat.ofDigits 10 (t ++ h.reverse))
def MiddleClaim : Prop :=
  ∀ h ∈ fullPaths head 5 true, ∀ t ∈ fullPaths tail 8 false, ∀ u < 10, oneJoined h t u = true →
    alternative (Nat.ofDigits 10 (t ++ [u] ++ h.reverse))

theorem root_of_boundaries (overlap : OverlapClaim) (touch : TouchClaim) (middle : MiddleClaim)
    (n : ℕ) : hits n := by
  induction n using (measure rank).wf.induction with
  | h n ih =>
    by_cases sm : n < 1000000
    · exact Packed.small_million n sm
    suffices good : alternative n by
      obtain done | less := good
      · exact done
      · obtain ⟨j,hj⟩ := ih (f n) less
        exact ⟨j+1,by simpa only [Function.iterate_succ_apply] using hj⟩
    let w := Nat.digits 10 n
    have len : 7 ≤ w.length := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 (by omega)
    by_cases lg : 17 ≤ w.length
    · exact Or.inr (large_descent n lg)
    obtain ⟨h,hh,t,th,hp,tp,tw,hc,tc⟩ := windows_at n (by omega)
    have value : Nat.ofDigits 10 w = n := Nat.ofDigits_digits _ _
    have wp : w <+: padded w := List.prefix_append _ _
    by_cases st : w.length ≤ t.length
    · have eq := List.prefix_iff_eq_take.mp (List.prefix_of_prefix_length_le wp tp st)
      rw [←value,eq]
      exact tails_done t th w.length st
    obtain ⟨r,er⟩ := List.prefix_of_prefix_length_le tp wp (by omega)
    have rp : r.reverse <+: padded w.reverse := by
      have q := (show r <:+ w from ⟨t,er⟩).reverse
      exact q.trans (List.prefix_append _ _)
    have wl := congrArg List.length er
    simp only [List.length_append] at wl
    by_cases gap : h.length + 2 ≤ r.length
    · have pre := List.prefix_of_prefix_length_le hp rp (by simp; omega)
      obtain ⟨m,em⟩ := pre
      have dec := congrArg List.reverse em
      simp only [List.reverse_append,List.reverse_reverse] at dec
      have eq : w = t ++ m.reverse ++ h.reverse := by simpa only [List.append_assoc] using er.symm.trans (congrArg (t++·) dec.symm)
      have ml := congrArg List.length em
      simp only [List.length_append,List.length_reverse] at ml
      exact Or.inr (window_descent n h m.reverse t eq (by simp; omega) tw hc tc)
    by_cases inside : r.length < h.length
    · have pre := List.prefix_of_prefix_length_le rp hp (by simp; omega)
      have eq := List.prefix_iff_eq_take.mp pre
      simp only [List.length_reverse] at eq
      have result := overlap h hh t th r.length inside
      dsimp only at result
      rw [←eq,List.reverse_reverse,er] at result
      simpa only [value] using result len (by omega) hp
    by_cases same : r.length = h.length
    · have pre := List.prefix_of_prefix_length_le rp hp (by simp; omega)
      have eq := pre.eq_of_length_le (by simp; omega)
      have ew : w = t ++ h.reverse := by rw [←eq,List.reverse_reverse,er]
      cases check : zeroJoined h t with
      | false => exact Or.inr (zero_descent n h t ew check tw hh th)
      | true => simpa only [←ew,value] using touch h hh t th check
    obtain ⟨z,ez⟩ := List.prefix_of_prefix_length_le hp rp (by simp; omega)
    have zl := congrArg List.length ez
    simp only [List.length_append,List.length_reverse] at zl
    obtain ⟨a,za⟩ := List.length_eq_one_iff.mp (show z.length = 1 by omega)
    subst z
    have ar : a ∈ r.reverse := by rw [←ez]; simp
    have aw : a ∈ Nat.digits 10 n := by change a ∈ w; rw [←er]; exact List.mem_append_right _ (List.mem_reverse.mp ar)
    have ew : w = t ++ [a] ++ h.reverse := by
      have back := congrArg List.reverse ez
      simp only [List.reverse_append,List.reverse_singleton,List.reverse_reverse] at back
      simpa only [List.append_assoc] using er.symm.trans (congrArg (t++·) back.symm)
    cases check : oneJoined h t a with
    | false => exact Or.inr (one_descent n h t a ew check tw hc tc)
    | true => simpa only [←ew,value] using middle h hh t th a (Nat.digits_lt_base (by decide) aw) check
end SinglePass

namespace SinglePass.Packed
open OMA.S_oeis_a306384

def lanePart (x i : ℕ) := (x >>> (17*i)) % 2^17

theorem lanePart_bit (x i j : ℕ) (hj : j < 17) :
    (lanePart x i).testBit j = x.testBit (index i j) := by
  unfold lanePart
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [hj,index]

structure LaneGroup where
  size : ℕ
  keys : ℕ
  bits : State

def spreadLane (lanes i : ℕ) (s : State) : State :=
  let part := fun x => tile lanes (lanePart x i)
  ⟨part s.b0,part s.b1,part s.b2,part s.b3,part s.occupied⟩

theorem spreadLane_dense {lanes i l : ℕ} {s : State} {w : List ℕ}
    (hl : l < lanes) (r : Dense s i w) : Dense (spreadLane lanes i s) l w := by
  have plane (x j : ℕ) (hj : j < 17) :
      (tile lanes (lanePart x i)).testBit (index l j) = x.testBit (index i j) := by
    have small : lanePart x i < 2^17 := Nat.mod_lt _ (by decide)
    rw [tile_bit small _ _ _ hj, lanePart_bit _ _ _ hj]
    simp [hl]
  refine ⟨r.1,fun j hj => ?_⟩
  simpa only [spreadLane,State.digit,plane _ j hj] using r.2 j hj

def gridRange (hs ts : LaneGroup) (width : ℕ) : ℕ → ℕ → ℕ → State
  | 0,start,_ => joinPacked ts.size width ts.bits (spreadLane ts.size start hs.bits)
  | fuel+1,start,count =>
    if count ≤ 1 then joinPacked ts.size width ts.bits (spreadLane ts.size start hs.bits) else
    forceNat (count/2) fun mid =>
    forceState (gridRange hs ts width fuel start mid) fun left =>
    forceState (gridRange hs ts width fuel (start+mid) (count-mid)) fun right =>
    mergeBands (mid*ts.size) left right

theorem gridRange_dense {hs ts : LaneGroup} {i j width : ℕ} {h t : List ℕ}
    (rh : Dense hs.bits i h) (rt : Dense ts.bits j t) (jt : j < ts.size)
    (len : t.length = width) (fit : width+h.length ≤ 17) (fuel start count : ℕ)
    (cap : count ≤ 2^fuel) (lo : start ≤ i) (hi : i < start+count) :
    Dense (gridRange hs ts width fuel start count) ((i-start)*ts.size+j) (t++h) := by
  induction fuel generalizing start count with
  | zero =>
    have eq : i=start := by simp at cap; omega
    subst i
    simpa [gridRange] using joinPacked_dense jt rt (spreadLane_dense jt rh) len fit
  | succ k ih =>
    rw [gridRange]
    split
    · have eq : i=start := by omega
      subst i
      simpa using joinPacked_dense jt rt (spreadLane_dense jt rh) len fit
    · simp only [forceNat_eq,forceState_eq]
      rw [pow_succ] at cap
      by_cases small : i < start+count/2
      · apply mergeBands_low _ (ih _ _ (by omega) lo small)
        have b := Nat.mul_le_mul_right ts.size (show i-start+1 ≤ count/2 by omega)
        rw [Nat.add_mul,Nat.one_mul] at b
        omega
      · have idx : i-start = count/2 + (i-(start+count/2)) := by omega
        have le := Nat.mul_le_mul_right ts.size (show count/2 ≤ i-start by omega)
        apply mergeBands_high (by omega)
        rw [idx,Nat.add_mul]
        simpa only [Nat.add_assoc,Nat.add_sub_cancel_left] using ih (start+count/2) (count-count/2) (by omega) (by omega) (by omega)
def grid (hs ts : LaneGroup) (width count : ℕ) :=
  gridRange hs ts width (Nat.log 2 count+1) 0 count

theorem grid_dense {hs ts : LaneGroup} {i j width : ℕ} {h t : List ℕ} (rh : Dense hs.bits i h)
    (rt : Dense ts.bits j t) (jt : j < ts.size) (len : t.length = width)
    (fit : width+h.length ≤ 17) (n : ℕ) (hi : i < n) :
    Dense (grid hs ts width n) (i*ts.size+j) (t++h) := by
  simpa only [grid,Nat.sub_zero] using gridRange_dense rh rt jt len fit (Nat.log 2 n+1) 0 n
    (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le (Nat.zero_le i) (by simpa using hi)
def transposeGridRange (hs ts : LaneGroup) (width : ℕ) : ℕ → ℕ → ℕ → State
  | 0,start,_ => joinPacked ts.size width (spreadLane ts.size start hs.bits) ts.bits
  | fuel+1,start,count =>
    if count ≤ 1 then joinPacked ts.size width (spreadLane ts.size start hs.bits) ts.bits else
    forceNat (count/2) fun mid =>
    forceState (transposeGridRange hs ts width fuel start mid) fun left =>
    forceState (transposeGridRange hs ts width fuel (start+mid) (count-mid)) fun right =>
    mergeBands (mid*ts.size) left right

theorem transposeGridRange_dense {hs ts : LaneGroup} {i j width : ℕ} {h t : List ℕ}
    (rh : Dense hs.bits i h) (rt : Dense ts.bits j t) (jt : j < ts.size)
    (len : h.length = width) (fit : width+t.length ≤ 17) (fuel start count : ℕ)
    (cap : count ≤ 2^fuel) (lo : start ≤ i) (hi : i < start+count) :
    Dense (transposeGridRange hs ts width fuel start count) ((i-start)*ts.size+j) (h++t) := by
  induction fuel generalizing start count with
  | zero =>
    have eq : i=start := by simp at cap; omega
    subst i
    simpa [transposeGridRange] using joinPacked_dense jt (spreadLane_dense jt rh) rt len fit
  | succ k ih =>
    rw [transposeGridRange]
    split
    · have eq : i=start := by omega
      subst i
      simpa using joinPacked_dense jt (spreadLane_dense jt rh) rt len fit
    · simp only [forceNat_eq,forceState_eq]
      rw [pow_succ] at cap
      by_cases small : i < start+count/2
      · apply mergeBands_low _ (ih _ _ (by omega) lo small)
        have b := Nat.mul_le_mul_right ts.size (show i-start+1 ≤ count/2 by omega)
        rw [Nat.add_mul,Nat.one_mul] at b
        omega
      · have idx : i-start = count/2 + (i-(start+count/2)) := by omega
        have le := Nat.mul_le_mul_right ts.size (show count/2 ≤ i-start by omega)
        apply mergeBands_high (by omega)
        rw [idx,Nat.add_mul]
        simpa only [Nat.add_assoc,Nat.add_sub_cancel_left] using ih (start+count/2) (count-count/2) (by omega) (by omega) (by omega)
def transposeGrid (hs ts : LaneGroup) (width count : ℕ) :=
  transposeGridRange hs ts width (Nat.log 2 count+1) 0 count

theorem transposeGrid_dense {hs ts : LaneGroup} {i j width : ℕ} {h t : List ℕ} (rh : Dense hs.bits i h)
    (rt : Dense ts.bits j t) (jt : j < ts.size) (len : h.length = width)
    (fit : width+t.length ≤ 17) (n : ℕ) (hi : i < n) :
    Dense (transposeGrid hs ts width n) (i*ts.size+j) (h++t) := by
  simpa only [transposeGrid,Nat.sub_zero] using transposeGridRange_dense rh rt jt len fit (Nat.log 2 n+1) 0 n
    (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le (Nat.zero_le i) (by simpa using hi)
end SinglePass.Packed

namespace SinglePass.Packed
open OMA.S_oeis_a306384
structure Batch where
  size : ℕ
  bits : State
def Batch.has (b : Batch) (n : ℕ) := ∃ i < b.size, RepresentsNat b.bits i n

def Batch.join (a b : Batch) : Batch :=
  ⟨a.size+b.size,mergeBands a.size a.bits b.bits⟩

theorem batchLeft {a b : Batch} {n : ℕ} (mem : a.has n) : (a.join b).has n := by
  obtain ⟨i,hi,w,r,vd,eq⟩ := mem
  exact ⟨i,by change i < a.size+b.size; omega,w,mergeBands_low hi r,vd,eq⟩
theorem batchRight {a b : Batch} {n : ℕ} (mem : b.has n) : (a.join b).has n := by
  obtain ⟨i,hi,w,r,vd,eq⟩ := mem
  refine ⟨a.size+i,by change a.size+i < a.size+b.size; omega,w,mergeBands_high (by omega) ?_,vd,eq⟩
  simpa only [Nat.add_sub_cancel_left] using r

def withBatch (a : Batch) (k : Batch → α) : α :=
  forceNat a.size fun size => forceState a.bits fun bits => k ⟨size,bits⟩
@[simp] theorem withBatch_eq (a : Batch) (k : Batch → α) : withBatch a k = k a := by
  cases a; simp [withBatch]

def makeRect (h t : LaneGroup) (width : ℕ) : Batch :=
  if h.size == 0 || t.size == 0 then ⟨0,⟨0,0,0,0,0⟩⟩ else
    ⟨h.size*t.size,if t.size < h.size then transposeGrid t h width t.size else grid h t width h.size⟩

def batchDone (b : Batch) : Bool := withBatch b fun v => batchVisit v.size 6 160 (column v.size 0) v.bits
theorem batchDone_hits {b : Batch} {n : ℕ} (mem : b.has n) (ok : batchDone b = true) : hits n := by
  obtain ⟨i,hi,rep⟩ := mem
  simp only [batchDone,withBatch_eq] at ok
  have live := column_bit (lanes:=b.size) (l:=i) (j:=0) (k:=0) (by decide) (by decide)
  simp only [decide_eq_true hi,decide_true,Bool.true_and] at live
  obtain ⟨j,small⟩ := batchVisit_sound hi (by decide : 6<17) 160 live rep ok
  obtain ⟨k,hit⟩ := small_million _ small
  exact ⟨k+j,by simpa only [Function.iterate_add_apply] using hit⟩

end SinglePass.Packed

namespace SinglePass.Packed

def GroupTracks (g : LaneGroup) (w : List ℕ) := ∃ i < g.size, Dense g.bits i w

def voidGroup : LaneGroup := ⟨0,0,⟨0,0,0,0,0⟩⟩
def consGroup (w : List ℕ) (g : LaneGroup) :=
  forceState (mergeBands 1 (pack [w]) g.bits) (fun bits => (⟨g.size+1,0,bits⟩ : LaneGroup))

theorem cons_tracks {w : List ℕ} (size : w.length ≤ 17) (valid : ∀ a ∈ w, a < 10) (g : LaneGroup) :
    GroupTracks (consGroup w g) w := by
  simp only [consGroup,forceState_eq]
  exact ⟨0,Nat.zero_lt_succ _, mergeBands_low (by decide : 0 < 1)
    (pack_dense (by simpa) (by simpa) (by simp : 0 < [w].length))⟩

theorem cons_keeps {w : List ℕ} {g : LaneGroup} (held : GroupTracks g w) (v : List ℕ) :
    GroupTracks (consGroup v g) w := by
  obtain ⟨i,hi,rep⟩ := held
  simp only [consGroup,forceState_eq]
  exact ⟨i+1,by dsimp only; omega, mergeBands_high (by omega : 1 ≤ i+1) (by simpa)⟩

inductive Buckets where
  | empty
  | leaf (group : LaneGroup)
  | fork (left right : Buckets)
def branchB (b : Buckets) : Buckets × Buckets :=
  match b with
  | .fork l r => (l,r)
  | _ => (.empty,.empty)
def leafB (b : Buckets) : LaneGroup :=
  match b with
  | .leaf g => g
  | _ => voidGroup

def readB : ℕ → ℕ → Buckets → LaneGroup
  | 0,_,b => leafB b
  | depth+1,key,b =>
    let p := branchB b
    readB depth (key/2) (if key%2=0 then p.1 else p.2)
def insertB (word : List ℕ) : ℕ → ℕ → Buckets → Buckets
  | 0,_,b => .leaf (consGroup word (leafB b))
  | depth+1,key,b =>
    let p := branchB b
    if key%2=0 then .fork (insertB word depth (key/2) p.1) p.2
    else .fork p.1 (insertB word depth (key/2) p.2)

theorem insert_tracks {w : List ℕ} (size : w.length ≤ 17) (valid : ∀ a ∈ w, a < 10)
    (depth key : ℕ) (b : Buckets) : GroupTracks (readB depth key (insertB w depth key b)) w := by
  induction depth generalizing key b with
  | zero => exact cons_tracks size valid _
  | succ depth ih =>
    by_cases h : key%2=0 <;> simp only [insertB,h,if_true,if_false,readB,branchB] <;> apply ih

theorem insert_keeps {w : List ℕ} (v : List ℕ) (depth old new : ℕ) (b : Buckets)
    (held : GroupTracks (readB depth old b) w) :
    GroupTracks (readB depth old (insertB v depth new b)) w := by
  induction depth generalizing old new b with
  | zero => exact cons_keeps held _
  | succ depth ih =>
    by_cases s : old%2=0 <;> by_cases q : new%2=0 <;>
      simp only [readB,insertB,s,q,if_true,if_false,branchB] at held ⊢ <;>
      first | exact held | exact ih _ _ _ held

def updateB (word : List ℕ) : ℕ → ℕ → Buckets → (Buckets → α) → α
  | 0,_,b,f =>
    let g := leafB b
    forceNat (g.size+1) fun count => forceState (mergeBands 1 (pack [word]) g.bits) fun bits =>
      f (.leaf ⟨count,0,bits⟩)
  | k+1,key,b,f =>
    let p := branchB b
    if key%2=0 then updateB word k (key/2) p.1 (fun s => f (.fork s p.2))
    else updateB word k (key/2) p.2 (fun s => f (.fork p.1 s))

theorem updateB_eq (word : List ℕ) (depth key : ℕ) (b : Buckets) (f : Buckets → α) :
    updateB word depth key b f = f (insertB word depth key b) := by
  induction depth generalizing key b f with
  | zero => simp [updateB,insertB,consGroup]
  | succ k ih => by_cases q : key%2=0 <;> simp only [updateB,insertB,q,if_true,if_false,ih]

abbrev Record := ℕ × List ℕ
def storeWith (depth : ℕ) : List Record → Buckets → (Buckets → α) → α
  | [],b,f => f b
  | r::rs,b,f => forceNat r.1 fun key => updateB r.2 depth key b (fun s => storeWith depth rs s f)

theorem storeWith_eq (depth : ℕ) (rows : List Record) (b : Buckets) (f : Buckets → α) :
    storeWith depth rows b f = f (rows.foldl (fun b r => insertB r.2 depth r.1 b) b) := by
  induction rows generalizing b with
  | nil => rfl
  | cons r rs ih => simp only [storeWith,forceNat_eq,updateB_eq,List.foldl_cons,ih]

def store (depth : ℕ) (rows : List Record) : Buckets :=
  rows.foldl (fun b r => insertB r.2 depth r.1 b) .empty

@[simp] theorem runStore (depth : ℕ) (rows : List Record) (f : Buckets → α) :
    storeWith depth rows .empty f = f (store depth rows) := storeWith_eq ..

theorem store_tracks {depth key : ℕ} {w : List ℕ} (rows : List Record)
    (mem : (key,w) ∈ rows) (size : w.length ≤ 17) (valid : ∀ a ∈ w, a < 10) :
    GroupTracks (readB depth key (store depth rows)) w := by
  suffices ∀ b : Buckets, GroupTracks (readB depth key b) w ∨ (key,w) ∈ rows →
      GroupTracks (readB depth key (rows.foldl (fun b r => insertB r.2 depth r.1 b) b)) w from this _ (.inr mem)
  clear mem
  induction rows with
  | nil => intro b h; simpa using h
  | cons r rs ih =>
    intro b h
    apply ih
    rcases h with held | member
    · exact .inl (insert_keeps _ _ _ _ _ held)
    rcases List.mem_cons.mp member with eq | hr
    · subst r; exact .inl (insert_tracks size valid ..)
    · exact .inr hr

theorem rect_tracks {h t : List ℕ} {a b : LaneGroup} {width : ℕ}
    (hm : GroupTracks a h) (tm : GroupTracks b t) (len : t.length = width)
    (fit : width+h.length ≤ 17) (dv : ∀ x ∈ h, x < 10) (tv : ∀ x ∈ t, x < 10) :
    (makeRect a b width).has (Nat.ofDigits 10 (t++h)) := by
  obtain ⟨i,hi,rh⟩ := hm
  obtain ⟨j,hj,rt⟩ := tm
  simp only [makeRect,beq_eq_false_iff_ne.mpr (show a.size ≠ 0 by omega),
    beq_eq_false_iff_ne.mpr (show b.size ≠ 0 by omega),Bool.false_or,Bool.false_eq_true,if_false]
  by_cases lt : b.size < a.size
  · rw [if_pos lt]
    refine ⟨j*a.size+i,?_,_,transposeGrid_dense rt rh hi len fit _ hj,fun x mx => (List.mem_append.mp mx).elim (tv x) (dv x),rfl⟩
    have up : (j+1)*a.size ≤ b.size*a.size := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm b.size] at up
    dsimp only; omega
  rw [if_neg lt]
  refine ⟨i*b.size+j,?_,_,grid_dense rh rt hj len fit _ hi,fun x mx => (List.mem_append.mp mx).elim (tv x) (dv x),rfl⟩
  have up : (i+1)*b.size ≤ a.size*b.size := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul,Nat.one_mul] at up
  dsimp only; omega
end SinglePass.Packed

namespace SinglePass.Packed

def halfKey (r : Record) : Record := (r.1/2,r.2)
def sideRows (rows : List Record) (side : Bool) :=
  ((rows.filter (fun r => (r.1%2 == 0) == side)).map halfKey).reverse

def splitRows : List Record → List Record → List Record → (List Record → List Record → α) → α
  | [],lo,hi,f => f lo hi
  | (key,w)::rs,lo,hi,f =>
    forceNat key fun k => forceNat (k/2) fun q =>
      if k%2=0 then splitRows rs ((q,w)::lo) hi f else splitRows rs lo ((q,w)::hi) f

theorem splitRows_eq (rows lo hi : List Record) (f : List Record → List Record → α) :
    splitRows rows lo hi f = f (sideRows rows true ++ lo) (sideRows rows false ++ hi) := by
  induction rows generalizing lo hi with
  | nil => simp [splitRows,sideRows]
  | cons r rs ih =>
    obtain ⟨key,w⟩ := r
    by_cases h : key%2=0 <;> simp [splitRows,h,ih,sideRows,halfKey,List.append_assoc]

def radixTree : ℕ → List Record → Buckets
  | 0,rs => store 0 rs
  | k+1,rs => if rs.isEmpty then .empty else
      .fork (radixTree k (sideRows rs true)) (radixTree k (sideRows rs false))

def radixWith : ℕ → List Record → (Buckets → α) → α
  | 0,rs,f => storeWith 0 rs .empty f
  | k+1,rs,f => if rs.isEmpty then f .empty else
      splitRows rs [] [] fun lo hi =>
      radixWith k lo fun l => radixWith k hi fun r => f (.fork l r)

theorem radixWith_eq (depth : ℕ) (rows : List Record) (f : Buckets → α) :
    radixWith depth rows f = f (radixTree depth rows) := by
  induction depth generalizing rows f with
  | zero => simp [radixWith,radixTree]
  | succ k ih => by_cases h : rows.isEmpty = true <;>
      simp only [radixWith,radixTree,h,if_true,Bool.false_eq_true,if_false,splitRows_eq,List.append_nil,ih]

theorem radix_tracks {depth key : ℕ} {w : List ℕ} (rows : List Record)
    (mem : (key,w) ∈ rows) (size : w.length ≤ 17) (valid : ∀ a ∈ w, a < 10) :
    GroupTracks (readB depth key (radixTree depth rows)) w := by
  induction depth generalizing rows key with
  | zero => exact store_tracks _ mem size valid
  | succ k ih =>
    have ne : rows.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem mem)
    simp only [radixTree,ne,Bool.false_eq_true,if_false,readB,branchB]
    by_cases h : key%2=0 <;> simp only [h,if_true,if_false] <;> apply ih <;>
      apply List.mem_reverse.mpr <;> apply List.mem_map.mpr <;>
      exact ⟨(key,w),List.mem_filter.mpr ⟨mem,by simp [h]⟩,rfl⟩
end SinglePass.Packed

namespace SinglePass.Packed

def groupsB : ℕ → Buckets → List (ℕ × LaneGroup)
  | 0,b => if (leafB b).size=0 then [] else [(0,leafB b)]
  | _+1,.empty => []
  | _+1,.leaf _ => []
  | k+1,.fork l r =>
    (groupsB k l).map (fun (i,g) => (2*i,g)) ++
    (groupsB k r).map (fun (i,g) => (2*i+1,g))

theorem empty_read (k i : ℕ) : readB k i .empty = voidGroup := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simpa [readB,branchB] using ih (i/2)

theorem groupsB_mem (depth key : ℕ) (b : Buckets) (bound : key < 2^depth)
    (live : (readB depth key b).size ≠ 0) : (key,readB depth key b) ∈ groupsB depth b := by
  induction depth generalizing key b with
  | zero =>
    have e : key=0 := by simp at bound; omega
    subst key
    simpa [groupsB,readB] using live
  | succ k ih =>
    cases b with
    | empty => simp [empty_read,voidGroup] at live
    | leaf g => simp [readB,branchB,empty_read,voidGroup] at live
    | fork l r =>
      have half : key/2 < 2^k := by rw [pow_succ] at bound; omega
      simp only [groupsB,List.mem_append,readB,branchB] at live ⊢
      by_cases even : key%2=0
      · simp only [if_pos even] at live ⊢
        left; exact List.mem_map.mpr ⟨_,ih _ _ half live,by simp; omega⟩
      · simp only [if_neg even] at live ⊢
        right; exact List.mem_map.mpr ⟨_,ih _ _ half live,by simp; omega⟩

def nilBatch : Batch := ⟨0,⟨0,0,0,0,0⟩⟩
def auditStream (limit : ℕ) : List Batch → Batch → Bool
  | [],buf => batchDone buf
  | b::bs,buf =>
    if b.size+buf.size>limit then batchDone buf && withBatch b (auditStream limit bs)
    else withBatch (buf.join b) (auditStream limit bs)

theorem auditStream_hits {limit n : ℕ} (ls : List Batch) (buf : Batch)
    (has : buf.has n ∨ ∃ b ∈ ls, b.has n) (ok : auditStream limit ls buf = true) : hits n := by
  induction ls generalizing buf with
  | nil =>
    have mem : buf.has n := by simpa using has
    exact batchDone_hits mem ok
  | cons b bs ih =>
    simp only [auditStream,withBatch_eq] at ok
    split at ok
    · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      rcases has with hold | ⟨v,hv,hold⟩
      · exact batchDone_hits hold left
      rcases List.mem_cons.mp hv with rfl | rest
      · exact ih _ (.inl hold) right
      · exact ih _ (.inr ⟨v,rest,hold⟩) right
    · apply ih _ _ ok
      rcases has with hold | ⟨v,hv,hold⟩
      · exact .inl (batchLeft hold)
      rcases List.mem_cons.mp hv with rfl | rest
      · exact .inl (batchRight hold)
      · exact .inr ⟨v,rest,hold⟩

end SinglePass.Packed

namespace SinglePass
open OMA.S_oeis_a306384
theorem path_size {table : Table} {node k : ℕ} {r : List ℕ} (mem : r ∈ paths table k node) :
    r.length ≤ k := by
  induction k generalizing node r with
  | zero =>
    by_cases h : node < table.offset <;> simp [paths,h] at mem
    simp [mem]
  | succ k ih =>
    by_cases h : node < table.offset
    · simp [paths,h] at mem; simp [mem]
    · rw [paths,if_neg h] at mem
      obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      simpa using ih hr

theorem full_info {table : Table} {k : ℕ} {front : Bool} {w : List ℕ}
    (mem : w ∈ fullPaths table k front) :
    w ≠ [] ∧ w.length ≤ k+1 ∧ (∀ a ∈ w, a < 10) ∧ (front = true → w.head? ≠ some 0) := by
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  obtain ⟨dh,dz⟩ := List.mem_filter.mp hd
  refine ⟨by simp,by simpa using path_size hr,?_,?_⟩
  · intro a ha
    obtain rfl | ha := List.mem_cons.mp ha
    · exact List.mem_range.mp dh
    · exact paths_digits hr _ ha
  · rintro rfl; simpa using dz

theorem last_split (w : List ℕ) (nz : w ≠ []) : ∃ r a, w = r++[a] := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton r a _ => exact ⟨r,a,rfl⟩

theorem matchedDigits : ∀ x u : Fin 10, ∀ c : Fin 2,
    (2*x.val+(2*u.val+c.val)/10)%10 = (2*u.val+c.val)%10 →
    u.val = x.val%5+5*c.val ∧ (2*x.val+c.val)%10 = (2*u.val+c.val)%10 := by decide

theorem doubled_edge (h : List ℕ) (nz : h ≠ []) (carry : ℕ) :
    (doubledPiece true carry h).getLast? = some ((2*(h.getLast?.getD 0)+carry)%10) := by
  obtain ⟨r,a,eq⟩ := last_split h nz
  subst h
  simp [doubledPiece,List.reverse_append,doubleHeadLE,doubleColumns]

theorem canonical_halves (p t : List ℕ) (ne : p ≠ []) (nz : p.head? ≠ some 0)
    (vp : ∀ a ∈ p, a < 10) (vt : ∀ a ∈ t, a < 10) :
    Nat.digits 10 (Nat.ofDigits 10 (t++p.reverse)) = t++p.reverse := by
  apply Nat.digits_ofDigits 10 (by decide)
  · intro a ha
    exact (List.mem_append.mp ha).elim (vt a) (fun h => vp a (List.mem_reverse.mp h))
  · obtain ⟨a,r,rfl⟩ := List.exists_cons_of_ne_nil ne
    simpa [List.reverse_cons,List.append_assoc] using nz

end SinglePass

namespace SinglePass
theorem full_in_paths {t : Table} {k : ℕ} {front : Bool} {w : List ℕ}
    (root : t.offset ≤ t.root) (mem : w ∈ fullPaths t k front) : w ∈ paths t (k+1) t.root := by
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
  rw [paths,if_neg (by omega)]
  exact List.mem_flatMap.mpr ⟨d,(List.mem_filter.mp hd).1,hm⟩
end SinglePass

namespace SinglePass
theorem internal_before {t : Table} {node k : ℕ} {u v : List ℕ}
    (mem : u++v ∈ paths t k node) (nz : v ≠ []) : t.offset ≤ readNode t node u := by
  induction k generalizing node u with
  | zero =>
    by_cases h : node < t.offset <;> simp [paths,h,nz] at mem
  | succ k ih =>
    have h : ¬node < t.offset := by intro hl; simp [paths,hl,nz] at mem
    cases u with
    | nil => simpa [readNode] using Nat.le_of_not_gt h
    | cons d u =>
      rw [paths,if_neg h] at mem
      obtain ⟨a,ma,m⟩ := List.mem_flatMap.mp mem
      obtain ⟨r,mr,eq⟩ := List.mem_map.mp m
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      simpa only [readNode,if_neg h] using ih mr

def openEnds (t : Table) (s : List ℕ) : ℕ → ℕ → List (List ℕ)
  | k,node =>
    if node < t.offset then [] else
    let here := if t.offset ≤ readNode t node s then [[]] else []
    match k with
    | 0 => here
    | j+1 => here ++ (List.range 10).flatMap (fun d => (openEnds t s j (child t node d)).map (d::·))

theorem openEnds_mem {t : Table} {node k : ℕ} {p s : List ℕ}
    (deep : t.offset ≤ readNode t node (p++s)) (bound : p.length ≤ k)
    (digits : ∀ a ∈ p, a < 10) : p ∈ openEnds t s k node := by
  have n : ¬node < t.offset := by intro hl; rw [read_leaf _ hl] at deep; omega
  induction k generalizing node p with
  | zero =>
    have z : p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    have here : t.offset ≤ readNode t node s := by simpa using deep
    rw [openEnds]
    simp [n,here]
  | succ k ih =>
    cases p with
    | nil =>
      have here : t.offset ≤ readNode t node s := by simpa using deep
      rw [openEnds]
      simp [n,here]
    | cons d p =>
      have step : t.offset ≤ readNode t (child t node d) (p++s) := by simpa [readNode,n] using deep
      have childOk : ¬child t node d < t.offset := by intro hl; rw [read_leaf _ hl] at step; omega
      rw [openEnds,if_neg n]
      apply List.mem_append.mpr
      right
      exact List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (digits _ (by simp)),List.mem_map.mpr
        ⟨p,ih step (by simpa using bound) (fun a ha => digits a (by simp [ha])) childOk,rfl⟩⟩
end SinglePass

namespace SinglePass.Parents
structure Directory where
  start : ℕ → ℕ
  stop : ℕ → ℕ
  value : ℕ → ℕ
  flags : ℕ → ℕ
def phStartPart0 (p : ℕ) := 0x10688343ba1b60c305602400e305a01ec08e000
def phStart (i : ℕ) :=
  let p := i/16
  ((phStartPart0 p) >>> (13*(i%16))) % 8192
def phValuePart0 (p : ℕ) := (if p < 8 then (if p < 4 then (if p < 2 then (if p < 1 then 0x18d8062c018880618017c0058c01608056e01518053c014a0050a0140004ec0136004ba01298049201220047e011d0046a01180044c002d000aa002800096002300082001e0006e else 0x11da040560f4103b9c0eb2838360dcf036e20db6033cc0cee0320a0c5582f260b6802d960b5b82d640b0182bfc0af782b2a0ac802b0201cc0072601c70071201bf806f4019c8065e) else (if p < 3 then 0x1c7406ff01a9406690197c0619017c405c90159405470142c0501013b404e30124c0489011ac044d002d400a10025c008d0020c00790002e28a875e91c76471d41af2211eb84772 else 0x260008e00210007000031c7516bee5af0f11da446b511a8440bb101843b430dd6c33cd0cd7c30f30c3a430ad0bd142f310bbd42da10b5bc2d290b0942bdf0acac2b2101cc40727)) else (if p < 6 then (if p < 5 then 0xb5e82d3e0b2f02c300b0702bfe0acb02b220ac10072801b8806a6019d00660018b8061a017a005d4014f80520013e004ee0139004bc012c804a80122804800113800b6002b000a2 else 0x122c04810118c044f002dc00ad0028c00990023c007b001c4000d75df9c77071709b94211e983ac20dde834c80cf3833c40cec031f80c4e831300c2b82f460bcc82f000bb102da2) else (if p < 7 then 0x717adaf071022c3b950eb5c3a4b0dd4c36db0cd0c320d0c4ec2f150b68c2c8b0b0c42c1d0b0242bff0ac8c07a101c5406a7017a405df017540585015c4052b013e404ef0139404b3 else 0x17d005e0017580586015f00572014b00522014380504013e804e6012f804b4012a804a001258048c0120804640114000c2002e000a4002680086001f000720003a283d7634dc753))) else (if p < 12 then (if p < 10 then (if p < 9 then 0x8a17204e4756f847e411d8847261023040500ed903af60eb383a4c0dd7833c60cec8336c0c9a030ec0bd202f2a0bb182d860b2302c320b0a02c1e0ad582b1a01f00072a01a500658 else 0xb0042b1b0ac4407c101d4c072b01c5c06630193c05f5017840591015f40573014b405230143c04b5012ac04970123404790119404510030c00b9002bc00a50021c007d001cc000f) else (if p < 11 then 0x31000b000270009200220007e001d000108a0fdebe511d8c3bab0ed443b470ddf4375f0dd5437410dbec36f10d9e433e50cecc31510c4a430ed0be8c2f350bbe42d370b2342c33 else 0xcd9031520b7b02d880b5a82d600b2382c200af902b120ac2007c201af80678019b80664017d805ec0178805c401620057e014b80524013a004de012d804ac012100470011980452)) else (if p < 14 then (if p < 13 then 0x182c05f7017b4059d01624057f014bc05250146c04df012dc04ad0123c0485011ec04710119c04530031400bb00274009300224007f001d40011b2769d76e11de03f760f4283684 else 0x11a000c6002c800a8002780094002280080001d8001275dbdae2f11fc447970dd5c37390dc6c315d0c4ac31030c3bc2f370bc142d6b0b5842b590ac7407c301c8c06fb019e4066f) else (if p < 15 then 0x20400770004c47ac0de0037440c55031400c3482f240bb282dee0b6282d3a0b0d82b0a01d58072401c40067001948060c017b805e4014c00526013a804d60130804b8012400486 else 0xc5042ec10b62c2d3b0afc42b2901f14075701c94071101bf4067b019c4065d0188405e50167c0581015b404ff013ac04e10130c0487011cc04690115400b3002a4009f00254008b))))
def phValuePart1 (p : ℕ) := 0x2ca19a0ca650a77ae8dc7456e48440550ff243dc10f40c3b730d9cc3209
def phValue (i : ℕ) :=
  let p := i/32
  (((if p < 16 then phValuePart0 p else phValuePart1 p)) >>> (18*(i%32))) % 262144
def phMaskPart0 (p : ℕ) := (if p < 8 then (if p < 4 then (if p < 2 then (if p < 1 then 0xffdffffffffbedbdffffffffffffef7fcf3fffe9ffffffffffe1fedfffff3fff1ffc8743f7f80d00 else 0x7fffffffffffffffbfffffffffffffffffbfffffffff7ffffffffffffffffbfffffffdffffffffff) else (if p < 3 then 0xfbffffffffffdff7ffffffffbffff6ffffffff3fb0ebaf5adf8cf2682cea00bfffffffffffffffff else 0xc33de81806013fffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffdffff)) else (if p < 6 then (if p < 5 then 0xffffffffff7ffffff7ffdff7fffffff9dfffffbefffe7ffff7ffe9fd37fff77ffcfbffe7c7cefdef else 0xff3ffef34ff23ffe63ff5feff4f008ffffffffffffffffffffffffffbffffffdffffffffffffffff) else (if p < 7 then 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f7ffcbfff7eff77b else 0xffffbffedefdbdfffbffffffffff7fffffffffffffffbffdff7c3ffff03d9fffa4fb5e0c3fffffff))) else (if p < 12 then (if p < 10 then (if p < 9 then 0xffffffffffeffffffdffffffffffffffffffffffffffffdffeffdffffffffffffffff7ffefbfffbf else 0xffffdfffffffffefffffffff7fbbffffbbffafbdffff7ffebf2bffbffff8fdfffffd3aff0a108820) else (if p < 11 then 0xffffb7e3ffffff0900c0ffffffffffffffffffffffffffffffffffffffff7ffffffffffbffffffff else 0xfffffffff4ffffbffffbfffffffffffffff7bfffffbfffdfffd5fdffe3efffff9bfdffff7fff4bff)) else (if p < 14 then (if p < 13 then 0xfffdff77fff37dffffffffffffbaebff8dfffffffdbffffcdfffbbfffde3f3092fffffffffffffff else 0xffd0f5fbeffebfd7f7ecfbf40fffffffffffffd7fffffffffffffffffffffffffffbfff3fffff7fe) else (if p < 15 then 0xf330a83fffffffeffffffff3ffffffffbfffffffffffcff7fdffffff7ffff7fffd7ffffff59fc3fb else 0xffffffefffffffffffffefbfffffffffffffffefffbffffffbfeefff7ffffffa3dbffcffffef8fc6))))
def phMaskPart1 (p : ℕ) := 0x3ffffffffffffffffffffffffffffffff
def phMask (i : ℕ) :=
  let p := i/32
  (((if p < 16 then phMaskPart0 p else phMaskPart1 p)) >>> (10*(i%32))) % 1024
def ph : Directory := ⟨phStart,fun i => phStart (i+1),phValue,phMask⟩
def ptStartPart0 (p : ℕ) := 0x2f1978cac84cd2148e445e425e0e384a8110000
def ptStart (i : ℕ) :=
  let p := i/16
  ((ptStartPart0 p) >>> (13*(i%16))) % 8192
def ptValuePart0 (p : ℕ) := (if p < 8 then (if p < 4 then (if p < 2 then (if p < 1 then 0x530c000a37000145a0002832000503c0009fd800039800007120000d340001a18000339000065e0000b68000163000028500004f6000099c000110800021c0000424000083400010400001fe00003f2000017c00002d00000500000096000011800001e0000037000000a else 0x32d20006597800c8a0001906e0031e5c0012ca000252100048ee000918c001225000240900046c80008d400011a300021160003ff20007fa8000fc30001cf700039800006e00000db60001b6700031ec0006360000c37800182e0002a580005474000a7080014d7000299a) else (if p < 3 then 0x4eb9c0090dd001215b00242a20045c54008b80801162f001fa22003f3e0007c76800f122001e0d2003b8800076bd800d55c001a97800350fc006a15800d412001a7a20034e040069b1800d30e001a608003438c00686f000d0200019f820033d8800665f800cc8800198c0 else 0x38de5c05a70080b4db60129ba20212a7804251f80849cc0108dbc020fa800414a880821860104082020635403ffc5007ff2b00ffe4201fd39403f9ff807dae100fb59001f683c03eb5e807cb4b002d99c005b1bc00b5fe001690e002c1a0005830400a5c080143b6002760a)) else (if p < 6 then (if p < 5 then 0xeda0001d14000398800071d0000d86000197c0002e4800058d0000a16000138c00026c8000439000084a000104400020380003fd000016a00002ac000050800008d000010600001e4000032800000b238906c3e72bf86136720a5c36e13fe08427fbeb04f8f8009befe2 else 0x8d1a001086400210280040c5000813a000ff7c001f958003f210007df2000e47400194b8003229000638a000c0d40018108002f8b0005e12000aaf400154a8002a6d00054b2000a9140014f5800298700051e2000a37400145a80028330005052000a0540014058000795) else (if p < 7 then 0x36102006a6d400d3f4801a7ad0034cda00698c400d30e801a1a9003432a00683d400d02a801a02d0033ede0067aec00cf4480198b7003315a0065d6400cb4d80192270032372006455400c7ec8018fc50031f620063c6c00c77e8018ef3000944a001216400240e80046dd else 0x5c67200b5f94016bde802d173005a29600b272c0163c8802969f0052a9600a31dc013fc48027ef3004faee009dc140122828024375004856e0090ab4011ecc8023d850047542008b85c01164d8022b0b003f45a007e18400f8e3801f131003e096007896400ee3e801dc55))) else (if p < 12 then (if p < 10 then (if p < 9 then 0x31fba2063eac40ae6fa810b1f302128d60424e140849ae8108d1302119d604215ac084256810523f020a1d6041205c081d948103a93020722e03ffbb407ff2b80ffe4d01ff27203fd90407f4db80fe6ab01f6b9a03ed00407d6b380fabeb01f3d1e03e77e407cc0e802f077 else 0xe140001ac000034e00006740000c9800017280002e000005b60000af400013e000026800004b2000088800010e80002130000412000018000002d8000051000008e00000cc00000332b96c790234791f3c61e297077c52c0388a25211144a2a62893bc44f911a81c6d9f) else (if p < 11 then 0x72c8000e568001c9900037b60006e04000db4000194c000327000063dc000c0d80017d00002f780005680000ab480015460002a6400054b4000a8f000151900029c40005338000a5d000147400028de0005144000a0800013fc00007aa0000ec80001cf00003990000714 else 0x34db8006872000d0cb0019f8e0033f080067aa000ccc000198f400331d4006630800cbad00197460032cc000648a000c90000191c400322fc006430000c7e30018f300031e100062b4000244b00047b00008ee80011d3000211c00042060007ffc000ffd0001f8c00039f0)) else (if p < 14 then (if p < 13 then 0x1f5af803eb55007d24500f9724005f31000b6678016c70002d80e005aff400b4ee0016504002c9e00052cdc00a20100143300027fc6004feec009d7400121bb00242b80045c58007e86800fcae001f876003e3b8007c6d000f475001e0d4003ad080069d0000d382001a6f0 else 0x14493802731fa04e62c301c6d8c038dac806f88b00de5e0019d20c031f58c063d60009b9d401371460216a500427bb8084a7701093ae021273404233600842d40107e0002084000410210081db30103b1602062e003ffc5807ff2c00ff93a01fee0003ed6e807da7e00fb416) else (if p < 15 then 0x506a0009f940013bb80007470000e6600019d4000326800061b0000b9600015ec0002a4800050d000097a000113c00021d8000431000084e0000ffc00005b80000ad0000146000023c00003d8000067000001a3168e1052e0d20a5366c14a400028ca2185193260a24f06 else 0x31e3a00130940025ea8004b3f00091060011d840021268004243000843600104fc001ff08003f9b0007e5a000fbec001cee80037a30006ef6000dc340018e3800319f000606e000c08c0017c68002f3300054de000a91c0014ba80028f300051be000a2dc0014518002871))))
def ptValuePart1 (p : ℕ) := (if p < 24 then (if p < 20 then (if p < 18 then (if p < 17 then 0x44c06008910400fd17801f895003e266007c1d400f826801ab65003559e006a04c00d3d7801a6f10034c66006877400d0e9801a1ab003419e006801c00cfb88019ebd0033d660067a2c00ccb680198af0032e660065c2c00cb4e8019157003225e0063f6c00c7e38018fb3 else 0x2115660420ccc082876810509d020842a040e3c40818d680ffe6d01ff29e03fa6e407f35680fe1a301f6b9e03ed0d407d66980fac1501f57da03e5f3c016bdf802d14d005a24a00b3c4c0163c9802c01d0052a9a00a53f401433a802760d004859a008f6bc01170c8022b0d) else (if p < 19 then 0xd0000003b118224e1fbc9918b7392309c86452e0f08a582fd14aad8a294bb1451277989ff6cb13e425227463144e8be589d17a313a106a27318240e36d081c2ebd038050a063f74c0c7d59816a28b02b99d204f0e2c09e1b1813b3f5026e3920424d7c0846768108cc5 else 0x4fcc0009f700003c200007160000e180001a7800034500006760000cc4000196000032700005e00000b7000016680002c8000057c0000a44000141000027d00004d2000097c00012d0000223000043c000085000010000001fb00000c20000170000029000003e0000072)) else (if p < 22 then (if p < 21 then 0x8eec0011d380023930004690000817c000fc68001d0d00039f200073bc000e570001c8600037040006534000c9c80018260002fa20005558000a8f800151a00029c60005364000a6780014c5000298000052ec000a42000147000028b80005148000a0b000141100027fa else 0x3c738007892000f110001dc4400353ac006a5f000d441001a85a0034f880069dd000d383001a6de0034c40006813800cf5500199aa003330400665b800cc76001989c0032e540065a5000c91500192020031fb80063cc800252300049ec00091e4001232800241a00047e4) else (if p < 23 then 0x212a8004234300842d50108582020fa380414368082859010420202076d0040ec60081d2d010332a01ffe8003fa0a807daca00fad5601f3bd003e770007cbf2002d9a0005aff800b27880161ea00295120050cc4009ff20013fbc00275be0048740008f62000fcfa001f1b6 else 0x9e200012fc00021e80004330000852000102c00020080000b9000015e0000294000043800007d00000d2000003f3cd12811c57d014ba8b82893b8050f85409f02b213a333027463184e62c409cb746138dad007200700c7d500189c680278ab004dc52009b1830131928))) else (if p < 28 then (if p < 26 then (if p < 25 then 0x6da6000c9cc0018ee80031c90006342000c0440017868002a9900054e2000a9740015298002a49000538e000a6540014c5800297700051ea000a0dc00141680028190004fce0001dc40003a480007350000e560001c8400034f800066d0000cc6000193c0002e6800050f else 0x332de006629c00cbae801970d0032d3e006480c00c8b6801915900322620063ed400c7d08018f330031d3a001309c0025a080048210008ff20011ddc0023b180046910008cd2001093c0020a080040c900080f2000ffdc001fdd8003f2f0007e4a000e77c001be6800377d) else (if p < 27 then 0x4ff1a009fbdc013ebd80277090048a120090b3c0121538023db1004754a008b86c0113028022425003f3d6007e25c00fc32801f1f3003b902007716400ede1801abb700355a20069ec400d3c4801a7070034de6006877c00d068801a0590034062006802400cfa58019eb5 else 0x2109620414754082877810509f020a012041085c081daa8103b2d020752e040034408005480ffe6f01ffc8e03fe54407fb8180fe9bb01fbf8a03ed62c07da0280fad9301f304203e5fe40172bb802d7c1005a2ee00b3434014aa780294ff00528d200a19dc0143138027fb5)) else (if p < 30 then (if p < 29 then 0x96c000112000021f0000420000082c00010080001fc00000c400001740000270000049000007e00000e800001a8000008679b24b238cf9638848f452e2818a2941913a340e2745f344e62a689bee1b0327fb204f171c09e1c6813710d021422e0424d8408468b81088ad else 0x63e4000c4d0001872000303a0005ef8000aab80015340002a5e000546c000a7200014d0000297800051ec000a2e8001453000282e00050480009ff00013ef00007860000e800001cd8000391000070e0000d4000019400002e700005920000afc00013f000027400004d4) else (if p < 31 then 0x3403c0067e2000cfb50019eca003399800663b800cc63001922c0032408006460800c86200190740031f9400132a80025ab00049ee00091e8001233000244d00048360008fcc0011ed0002394000420a000811c000ffe0001fed0003d3c00072bc000e4d800194e0003274 else 0x1fd35003fa60007dacb00f9dc201f2d3800b2a88016506002c1d8005831000a59c8014a8a0027f7a004fe18008f6780117040022584003f3ec007ccf800f576001dafc0035874006ab9800d4bf001a88400350b8006a0a800d3e3001a7760034e880069b8000d35c001a19a))))
def ptValuePart2 (p : ℕ) := (if p < 40 then (if p < 36 then (if p < 34 then (if p < 33 then 0x1464ca028c81d051429709fefb213fdec427ef4704e63e209cc58a1396e90077cdf00e400f01c6f34038daf8070b4200ce908019cc3402d36e405a6c880b346e01373ac026e70804dc52809b18401085ac020faf0041f4a008290901050b402086b004107c0081d8d0103aac else 0xcf2000199400032880006470000c3e000173c0002bf80005250000982000128c00023d8000453000087e00010ac00020b800040d0000806000029c000049800008900000fe00001ac000008e5f9da8c3f9e2c4094ca061424b0a747bc14ba8bc29706f052c0a40a328bc) else (if p < 35 then 0x64ea000c9ac0018e580031a3000622e000c0ec0018098002f0f0005536000a9cc00152f8002a550005496000a7240014d0800298d00052f2000a5bc0014a380028f7000514e000a1340013f480027cb0004f460009dec0003b9800074b0000e6e0001cb400039180006a1 else 0x331660065d7c00cb9b801970f003245a006486400c90280191fb00322b600644cc00c7e58018fb70031f460063a7c0025ec8004a2b00091c2001217c002353800421f000814600101ec001ff28003f0900073c2000e48c001be780037a70006efe000dbcc00194e8003289)) else (if p < 38 then (if p < 37 then 0x5a2a200b44a401678b802c9d100582fe00a5c74014adf802950100528d600a19e4014314802767f00486f60090af40121548023d8b003f466007c6e400f12f801e219003b906006a6ec00d438801a7ef0034c6e00686bc00d019801a00b0033eea0067adc00cf4c8019971 else 0x33aa3a065f2b40c7d5b816a28f026e516042e97c0849d9810938b02126c604234640846788108cc9021156e04215c408295e81050a1020a01604108640820e480fff1b01ffcba03fe4ac07dae980fb51501f590e03e77fc07cc11802febf005b02600b5fac016be1802d179) else (if p < 39 then 0xcb800019480002de00005940000b14000160000027f00004ea00009ac00012e000020c000040400007f4000027800004a000008000000ec00001b000000963f629b1c43036293921c519d2d8a3295d145a1da28a4d9c51277b89ff6cf13fe2862731b2c0dc823819e61b else 0x653c000c6e0001828000303c0005f4c000bdf80015a30002ad80005560000aa480015350002a600005470000a6880014c7000297a00051c8000a2f0001454000282600050240009ff80013f000007b00000f100001da80003a600007420000e700001c4000033d0000666))) else (if p < 44 then (if p < 42 then (if p < 41 then 0x34dc40069ae800d330001a1ce00343380067e2800cf5700199ae003330c006628000c91700191480031fc00063f3000c79b0018f0e00315ac00132b000247b00048ce0008fd00011d4800239500046d0000847c00108300020480003ffa0007e3c000e878001cfb0003910 else 0x1f5ab403eb01807d5ef00f9dec01f2fd000b65f00167e1002c9e6004ff5c009f940013bef00242e6004857c008f6d0011ed00023bfc0045c64008b828011575001fa20003e554007c78800f8dd001f066003c498007889000ee24001ac3c003510c006a17800d3da001a778) else (if p < 43 then 0x14ad60c28948105127e50a249c613fdedc27af6e84e62b209c2bc2039ed5c070b4280c7ee2018fb8a031eb0c05a70280b4d97015697a026e24804b5e08084a8e010861c0210b0c04215a0082941010316201ffd0c03ff97807fcaa00ff94001fd3a403fa6a807f34500fae4a else 0x634a000c0540017c98002f7f000558a000a9340014d180028e50005152000a04c0013f5800277d0000f3a0001c940002de80005810000a4e00013ac0002618000455000088200010b400020280000bd000015200002040000368000013cae69643e7a8c85325770a5814a)) else (if p < 46 then (if p < 45 then 0x33e9e0067a4400ccb980198b50032ec20065ce400cb88801921b003226a0063e9400c7918018f0f000968a001238c00243080048250008ece0011a540021248004221000819a001029400203e8003fe70007f7e000fc04001cf180039250006fa2000dea4001bc0800328b else 0x1f2ffa03e5964016cc8802862b0050b2a009fee4013fc88027efb004fda6009ddec0121b48023d8d003f41a007e24400f8fb801f1cf003e0a6007854c00ee2e801dab900355aa006a1cc00d3f8801a7b50034dee006989400d0ec801a1b100340ba00680d400d0068019f77) else (if p < 47 then 0x13fe28a27fc17c4f909789cc60f137e2a6071c31c0e377d819d51f031fa3605a74140b4e0f815ccef0278b9604dc73c094e8981095310211b62041437c0820e5810413502076b2040ea6c081d3980fff0901ff25a03fde2407dad680fb43101f5b2e03eb5bc07d5f980f9d1b else 0x297141c52e19d8a2515b))))
def ptValue (i : ℕ) :=
  let p := i/32
  (((if p < 16 then ptValuePart0 p else (if p < 32 then ptValuePart1 p else ptValuePart2 p))) >>> (27*(i%32))) % 134217728
def ptMaskPart0 (p : ℕ) := (if p < 8 then (if p < 4 then (if p < 2 then (if p < 1 then 0xffeef55f7f55d5fabfffae7d757fffbbd57dfd5757f5daaf7ffbc23abd77d76abdffef08eab5dc01 else 0xfdfffdfffffdffffffffd57fffffeffff7fdffabbff7fffffff5ffffffbfffffffbeafffeb9f5d57) else (if p < 3 then 0xfff77effffffffffffeffdf7fffffffffffffffffef55fffffbfffffbfffffffffffabffffdffdff else 0xfbf7ff7fffebffffffffdff7fffffffbf77effffffffffbff7fff7ffffafffffffff7ffff7ffffef)) else (if p < 6 then (if p < 5 then 0xfbbffffeafffddf51fffc2fbefffea80fffdfd47fabfb80eff5bd47abaaeffffffffefdfffffffff else 0xefb57fffff57fffffffffbffff7fff9af7f7ffffffff7fbfffffebfffddf51fdffff0bfffffefb77) else (if p < 7 then 0xfffdffff77fffffeff57fffffefd7ffbfffbfffffffbffffdfffeebffffffffffffffff7fffddfff else 0xffdfffeffffffffffffffff7fffefbffffffffffbfffffffffffdf7fffff77fff7dfffffefffffff))) else (if p < 12 then (if p < 10 then (if p < 9 then 0xbfffffffffffdfffefffffffffdffffff7fffefbfffffbfffffffff7dfeff7fff7dfffffefffffff else 0xf7fff5d6bf7d7ffff97dffefefd7ffabd55fbea4abd1dbbeac01004ffffffffffffefffffffffffe) else (if p < 11 then 0xffd6dbfffffffdfebbddffeefbb9ffff6bfeb97df7effffd75efdf5ff975ffefed56bfebd7df7efe else 0xfffdfffffff77ff7ffff5ffffffffff7faef77fffffffebeef7fffffffffffffffffffffdddffdff)) else (if p < 14 then (if p < 13 then 0xfffdffbffffffffffffffffffffffffffffffefffbfffffffffffffffffffffdffbffffffffffeff else 0xfffbfffffffffffffffdfffffeffffffffffffffffffdffffffffbfbffefffffffffffffffffffff) else (if p < 15 then 0x5fffdffeaefffffdffffbabdaffd7ffffffd7ffd932aad7ffd933efaab5dd77fffffffffffffffff else 0xfefffffffdfff7dffbfdebffd7ffffffffad7bfefffff7f7ffffffffffffabbfedfeeaff7effebff))))
def ptMaskPart1 (p : ℕ) := (if p < 24 then (if p < 20 then (if p < 18 then (if p < 17 then 0xfffffffffffffffebffdffffffef7dfeffeff7afff7ff7ffffffffbf7bffffbffffdfdbfffdfffff else 0xbfffbffffffffffffffeefffffffffffffffffffebfdfefebfffffffefffffffffffffbfbbffffff) else (if p < 19 then 0x8e230ffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffbfaffff else 0xff75fffbfdffffeffd7defbffffbffeefff5dffeffffdd5631fff5d7f618f7fffdfdfd843dfff77f)) else (if p < 22 then (if p < 21 then 0xeffffffffeffbddf7778ff6bdfffff7fffbffdddffbfdffbfeff55defffffffffee977ffffdd5631 else 0xfffffffffffffffbff7d7fffffffddffbfefffdfdebfdbe7fffffff7fffbffddfffffdbff7dfffff) else (if p < 23 then 0xffffffffffffffbfffdfff775fffffffffff5efffffffffffffffffffffff7ff5dd7ffffffff5eff else 0xffcbbaefff0abf73f6bbffe62fdcbdefabefffffffffffffffffffffffffffffffffffffffffffff))) else (if p < 28 then (if p < 26 then (if p < 25 then 0xfdfffbfefa7d7fffefff5fffeeeeabbebff5d6ebffe29fefff3efff5fffeeeeebbefff5d6ebffe29 else 0x9e3ffafeffffffebfffa7d5fffffffffffbfff75bffffbaffffdf7ffffffffeffffeff7fe78afaff) else (if p < 27 then 0xbfffffffffffdffffffffffffffeffffffffdfbf7ffffffffbfff75fffffbbf7ffffffefffffdfff else 0xfffffdfffffffff7f6fffffffffdffffffffffffbfffffdfbf7ffffbfffbffff75fffffffffffdff)) else (if p < 30 then (if p < 29 then 0xffefbd577f383ddffefb957773abdfffd40503fffffffffffffdffffffffffff7fefffbffffffff7 else 0xffffffeeeeffdd7fdcd57b1f7ffb57ffffbffffff7ee5ffdd7fddddffdcc7dfddffffbdffdfdfeef) else (if p < 31 then 0x7fddffffffffed7ffffb7ffffffffbbbffffffff7ffeaffffefffdffd75f7fddffffffb5fffbedff else 0xffffeffffffffffffffffffffffffbffffffffffffffffffffffffffedfffebffffbfff7ffffdf5f))))
def ptMaskPart2 (p : ℕ) := (if p < 40 then (if p < 36 then (if p < 34 then (if p < 33 then 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffff7ffefff else 0xfbe9af57ffefeeffffff7d7ffffefbfffeefefffaabeefefffaabd7f57ffffffffffffffffffffff) else (if p < 35 then 0xf5fff77effefffffffffffeaefffff74fd7fbebafd7ffefeeffffff7d7ffffefbffeaefffff75fd7 else 0xf6fd5fbfffffbfbfdfff77efffffffffffffffffffffbffffffafff777fff5ffff57fffffbfffbfb)) else (if p < 38 then (if p < 37 then 0xfffffffffbffffffffbbeffffffffffffffffffffffffffffffffffff7ffffdeffafff777effffd7 else 0xeffffffffffffbf77ffefd7f7fffffffffbfffbbefffffffffffffffffffffffffffbf7ffbefd7f7) else (if p < 39 then 0xfdfffead5ffffeaeebffffbf7c578ddffffc47efdfd00603ffffffffffbfffffffffffffffffffff else 0xdd7f5fff7dd77fffffffeff7defbafdd5ddfefbeead59fbbbbffffffffffeff7dfffbaebf7e777fb))) else (if p < 44 then (if p < 42 then (if p < 41 then 0xffffffffbffffebfffdffbffddd7f7fff7dd77fffff7ffab7bddffffffffeeffffffebffffffbfdd else 0xeafffffffffffffffffffffffffdffefbfffffffff7ffffffffffffeafffffffffff7ffbb7bfbf77) else (if p < 43 then 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5ffbefffffff7fffffff else 0xfdffaf7fbef7fcaffffbf57bbb2bfff5fcbfeff7fffbfbafffbef0af52fbc2bd4eabaaffffffffff)) else (if p < 46 then (if p < 45 then 0xff7f6bffffbfbfffd77ffdffffffbeffffafff5deefbffffd5fef57fffbff77f6bffffbebfdfd7ff else 0xffbffffffffffffffffffffffffffffffffeeffffffffffbffffffefff5deafbfbffd5fff57febbf) else (if p < 47 then 0xfffffffff7fffdffffffff7fffffffffff7ffffffffbffffffffffffffffffffff9ffffeffffffff else 0x3dfffffd))))
def ptMask (i : ℕ) :=
  let p := i/32
  (((if p < 16 then ptMaskPart0 p else (if p < 32 then ptMaskPart1 p else ptMaskPart2 p))) >>> (10*(i%32))) % 1024
def pt : Directory := ⟨ptStart,fun i => ptStart (i+1),ptValue,ptMask⟩
end SinglePass.Parents


namespace SinglePass.Parents
def encode (u : List ℕ) := 10^u.length+Nat.ofDigits 10 u.reverse
open Packed
def decode : ℕ → ℕ → List ℕ → List ℕ
  | 0,_,out => out
  | k+1,n,out => if n<10 then out else
    forceNat (n%10) fun d => forceNat (n/10) fun q => decode k q (d::out)
def readWord (dir : Directory) (i : ℕ) := forceNat (dir.value i) fun n => decode 9 n []
def bucket (u : List ℕ) := u.getLast?.getD 10
def lookup (dir : Directory) (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,lo,_ => lo
  | k+1,lo,hi =>
    if lo ≥ hi then lo else
    forceNat ((lo+hi)/2) fun m =>
    if dir.value m < v then lookup dir v k (m+1) hi else lookup dir v k lo m
def hasParent (dir : Directory) (w : List ℕ) :=
  let u := w.dropLast
  let d := w.getLast?.getD 10
  let b := bucket u
  let i := lookup dir (encode u) 15 (dir.start b) (dir.stop b)
  decide (dir.start b ≤ i ∧ i < dir.stop b ∧ readWord dir i = u) && (dir.flags i).testBit d

def enumer (dir : Directory) (b d : ℕ) : List (List ℕ) :=
  (List.range' (dir.start b) (dir.stop b-dir.start b)).filterMap fun i =>
    if (dir.flags i).testBit d then some (readWord dir i) else none

theorem included {dir : Directory} (u : List ℕ) (d : ℕ) (reg : hasParent dir (u++[d]) = true) :
    u ∈ enumer dir (bucket u) d := by
  simp only [hasParent,List.dropLast_append_of_ne_nil (by simp : [d] ≠ []),List.dropLast_singleton,
    List.append_nil,List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.getD_some] at reg
  obtain ⟨hb,hd⟩ := Bool.and_eq_true_iff.mp reg
  obtain ⟨lo,hi,w⟩ := of_decide_eq_true hb
  apply List.mem_filterMap.mpr
  refine ⟨_,List.mem_range'_1.mpr ⟨lo,by omega⟩,?_⟩
  simp only [hd,if_true,w]

def choices (dir : Directory) : List ℕ → List (List ℕ)
  | [d] => (List.range 11).flatMap (fun b => enumer dir b d)
  | [a,d] => (enumer dir a d).map List.dropLast
  | _ => []

theorem choices_mem {dir : Directory} {p s : List ℕ} (size : s.length = 1 ∨ s.length = 2)
    (digits : ∀ a ∈ p, a < 10) (reg : hasParent dir (p++s) = true) : p ∈ choices dir s := by
  rcases size with h | h
  · obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp h
    change p ∈ (List.range 11).flatMap _
    apply List.mem_flatMap.mpr
    refine ⟨bucket p,List.mem_range.mpr ?_,included p d reg⟩
    cases e : p.getLast? with
    | none => simp [bucket,e]
    | some a =>
      have bound := digits a (List.mem_of_getLast? e)
      simp [bucket,e]; omega
  · obtain ⟨a,d,rfl⟩ := List.length_eq_two.mp h
    have chk : hasParent dir ((p++[a])++[d]) = true := by simpa [List.append_assoc] using reg
    have got := included (p++[a]) d chk
    have eq : bucket (p++[a]) = a := by simp [bucket]
    rw [eq] at got
    exact List.mem_map.mpr ⟨p++[a],got,by simp⟩

end SinglePass.Parents

namespace SinglePass.CompactDeep
open SinglePass.Packed OMA.S_oeis_a306384
def hrows (s : List ℕ) := (openEnds head s 3 head.root).map (fun p => ((0,p.reverse) : Record))
def trows (s : List ℕ) := (Parents.choices Parents.pt s.reverse).map (fun p =>
  let t := p++s.reverse
  ((t.length,t) : Record))
def check (s : List ℕ) :=
  radixWith 1 (hrows s) fun hh =>
  radixWith 4 (trows s) fun tt =>
  let rect := fun w => makeRect (readB 1 0 hh) (readB 4 w tt) w
  auditStream 3072 ((List.range 10).map rect) nilBatch

def Claim := ∀ h ∈ fullPaths head 5 true, ∀ t ∈ fullPaths tail 8 false, ∀ g < h.length,
    3 ≤ h.length-g →
    let p := h.take g
    let raw := t ++ p.reverse
    7 ≤ raw.length → raw.length ≤ 16 → h <+: padded raw.reverse →
    alternative (Nat.ofDigits 10 raw)

theorem complete (treg : ∀ {w}, w ∈ fullPaths tail 8 false → Parents.hasParent Parents.pt w = true) (cert : ∀ s : List ℕ, s.length=2 → (∀ d ∈ s, d < 10) → check s = true) : Claim := by

  intro h hm t tm g hg deep
  dsimp only
  intro len ub pref
  by_cases zero : g = 0
  · subst g
    simpa using tails_done t tm t.length le_rfl
  obtain ⟨_,hs,hv,_⟩ := full_info hm
  obtain ⟨_,ts,tv,_⟩ := full_info tm
  let p := h.take g
  let s := h.drop g
  have plen : p.length = g := by simp [p,Nat.min_eq_left hg.le]
  have slen : s.length = h.length-g := List.length_drop ..
  have hps : h = p++s := (List.take_append_drop g h).symm
  have en : (t++p.reverse).reverse = p ++ t.reverse := by simp
  change h <+: padded (t++p.reverse).reverse at pref
  have pre : h <+: (t++p.reverse).reverse :=
    List.prefix_of_prefix_length_le pref (List.prefix_append _ _) (by simp; simp [p] at len; omega)
  rw [en,hps] at pre
  obtain ⟨suffix,eq⟩ := pre
  have tailEq : s++suffix = t.reverse := List.append_cancel_left (by simpa only [List.append_assoc] using eq)
  have st : s = t.reverse.take s.length := List.prefix_iff_eq_take.mp ⟨suffix,tailEq⟩
  let u := s.take 2
  have ul : u.length = 2 := by dsimp [u]; simp; omega
  have up : u <+: t.reverse := (List.take_prefix 2 s).trans ⟨suffix,tailEq⟩
  obtain ⟨rr,eqt⟩ := up
  have tr : t = rr.reverse++u.reverse := by rw [←List.reverse_append,eqt,List.reverse_reverse]
  have hvp (a : ℕ) (ma : a ∈ p) := hv a ((List.take_sublist g h).subset ma)
  have dn : s.drop 2 ≠ [] := by intro n; have L := congrArg List.length n; simp at L; omega
  have splitHead : h = (p++u)++s.drop 2 := by simpa only [u,List.append_assoc,List.take_append_drop] using hps
  have path := full_in_paths (by decide : head.offset ≤ head.root) hm
  have hi := internal_before (splitHead ▸ path) dn
  have hh : (0,p.reverse) ∈ hrows u := by
    exact List.mem_map.mpr ⟨p,openEnds_mem hi (by omega) hvp,rfl⟩
  have rv (a : ℕ) (ha : a ∈ rr.reverse) := tv a (tr ▸ List.mem_append_left u.reverse ha)
  have tailPath := Parents.choices_mem (Or.inr (by simpa using ul) : u.reverse.length = 1 ∨ u.reverse.length = 2)
    rv (tr ▸ treg tm)
  have ht : (t.length,t) ∈ trows u := by
    exact List.mem_map.mpr ⟨_,tailPath,by simp [←tr]⟩
  have dv (a : ℕ) (ma : a ∈ p.reverse) := hv a ((List.take_sublist g h).subset (List.mem_reverse.mp ma))
  have htrack := radix_tracks (depth:=1) _ hh (by simp; omega) dv
  have ttrack := radix_tracks (depth:=4) _ ht (by omega) tv
  have cover := rect_tracks htrack ttrack rfl (by simp; omega) dv tv
  have chk := cert u ul (fun d hd => hv d ((List.drop_sublist g h).subset ((List.take_sublist 2 s).subset hd)))
  simp only [check,radixWith_eq] at chk
  left
  apply auditStream_hits _ _ _ chk
  right
  exact ⟨_,List.mem_map.mpr ⟨t.length,List.mem_range.mpr (by omega),rfl⟩,cover⟩
end SinglePass.CompactDeep

namespace SinglePass.Parents
def endings (dir : Directory) (z : ℕ) := (choices dir [z]).map (·++[z])

theorem endings_mem {dir : Directory} {w : List ℕ} {z : ℕ}
    (digits : ∀ a ∈ w, a < 10) (reg : hasParent dir w = true)
    (last : w.getLast? = some z) : w ∈ endings dir z := by
  obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp last
  subst w
  exact List.mem_map.mpr ⟨p,choices_mem (Or.inl rfl) (fun a ha => digits a (List.mem_append_left _ ha)) reg,rfl⟩

def headEnds (d : ℕ) := endings ph (d/2) ++ endings ph (d/2+5)
def tailEnds (d : ℕ) := endings pt (d/2+5*(d%2))
end SinglePass.Parents

namespace SinglePass.CompactTouch
open SinglePass.Packed OMA.S_oeis_a306384
def grade (cap : ℕ) (offset v : ℤ) := if v < -offset then cap+1 else min cap ((offset+v).toNat/96)
def needed (cap a b : ℕ) := decide (cap < a ∨ cap < b ∨ a+b < cap)
theorem graded {cap : ℕ} {u v x y : ℤ} (off : x+y+1 = 96*(cap:ℤ))
    (ok : needed cap (grade cap x u) (grade cap y v) = false) : 0 < u+v := by
  have limits := of_decide_eq_false ok
  simp only [grade] at limits
  split at limits <;> split at limits <;> omega
def edge (h : List ℕ) (c : ℕ) := (2*h.getLast?.getD 0+c)%10
def tailEdge (t : List ℕ) := (doubledPiece false 0 t).getLast?.getD 0
def high (h : List ℕ) (d : ℕ) :=
  cutHeadGain h (scan none (doubledPiece true (d%2) h) (some d)) [] []
def low (t : List ℕ) (d : ℕ) :=
  cutTailGain t (scan none (doubledPiece false 0 t) (some d)) []
def headRec (d : ℕ) (h : List ℕ) : List Record :=
  if edge h (d%2) = d then [(grade 10 575 (high h d),h.reverse)] else []
def tailRec (d : ℕ) (t : List ℕ) : List Record :=
  if tailEdge t = d ∧ (doubleColumns 0 t).2 = d%2 then [(10*grade 10 384 (low t d)+t.length,t)] else []
def hStore (d : ℕ) := radixTree 4 ((Parents.headEnds d).flatMap (headRec d))
def tStore (d : ℕ) := radixTree 7 ((Parents.tailEnds d).flatMap (tailRec d))
def cellsToCheck (hh tt : Buckets) :=
  (List.range 12).flatMap fun a => (List.range 12).flatMap fun b =>
    if needed 10 a b then (List.range 10).map fun w => makeRect (readB 4 a hh) (readB 7 (10*b+w) tt) w else []
def tileCheck (d : ℕ) :=
  radixWith 4 ((Parents.headEnds d).flatMap (headRec d)) fun hh =>
  radixWith 7 ((Parents.tailEnds d).flatMap (tailRec d)) fun tt =>
  auditStream 6144 ((cellsToCheck hh tt).filter (fun b => b.size != 0)) nilBatch

theorem done (hreg : ∀ {w}, w ∈ fullPaths head 5 true → Parents.hasParent Parents.ph w = true)
    (treg : ∀ {w}, w ∈ fullPaths tail 8 false → Parents.hasParent Parents.pt w = true) (cert : ∀ d, d < 10 → tileCheck d = true) : TouchClaim := by
  intro h hm t tm joined
  let c := (doubleColumns 0 t).2
  obtain ⟨hne,hw,hv,hnz⟩ := full_info hm
  obtain ⟨tne,tw,tv,_⟩ := full_info tm
  have hc : c ≤ 1 := doubleColumns_carry (by decide) tv
  let d := edge h c
  have dig : d < 10 := Nat.mod_lt _ (by decide)
  have both := of_decide_eq_true joined
  change (doubledPiece true c h).getLast? = (doubledPiece false 0 t).getLast? at both
  have hp : (doubledPiece true c h).getLast? = some d := doubled_edge h hne c
  have et : (doubledPiece false 0 t).getLast? = some d := both.symm.trans hp
  have dc : d%2 = c := by dsimp [d,edge]; omega
  let a := grade 10 575 (high h d)
  let b := grade 10 384 (low t d)
  have abound (v o : ℤ) : grade 10 o v < 12 := by unfold grade; split <;> omega
  let n := Nat.ofDigits 10 (t++h.reverse)
  change alternative n
  cases keep : needed 10 a b with
  | false =>
    right
    have raw := canonical_halves h t hne (hnz rfl) hv tv
    apply cut_descent n h t [] [] [] raw List.nil_prefix List.nil_prefix List.nil_prefix
    have gh := graded (by decide : (575:ℤ)+384+1 = 96*((10:ℕ):ℤ)) keep
    have hp2 : (doubledPiece true (doubleColumns 0 t).2 h).getLast? = some d := hp
    simpa only [high,low,headKept,tailKept,dc,hp2,et] using gh
  | true =>
    left
    have hm' : h ∈ Parents.headEnds d := by
      obtain ⟨r,z,eq⟩ := last_split h hne
      have last : h.getLast? = some z := by simp [eq]
      have zbound := hv z (List.mem_of_getLast? last)
      have hd : d = (2*z+c)%10 := by simp [d,edge,last]
      have ends := Parents.endings_mem hv (hreg hm) last
      apply List.mem_append.mpr
      rcases (show z = d/2 ∨ z = d/2+5 by omega) with hz | hz
      · exact Or.inl (hz ▸ ends)
      · exact Or.inr (hz ▸ ends)
    have tm' : t ∈ Parents.tailEnds d := by
      obtain ⟨r,z,eq⟩ := last_split t tne
      have last : t.getLast? = some z := by simp [eq]
      have zbound := tv z (List.mem_of_getLast? last)
      have carry := doubleColumns_carry (by decide : 0 ≤ 1) (fun x hx => tv x (eq ▸ List.mem_append_left [z] hx))
      have ctop : c = (2*z + (doubleColumns 0 r).2)/10 := by simp [c,eq,doubleColumns_append,doubleColumns]
      have dtop : (2*z + (doubleColumns 0 r).2)%10 = d := by simpa [eq,doubledPiece,doubleColumns_append,doubleColumns] using et
      have hz : z = d/2+5*(d%2) := by omega
      simpa only [Parents.tailEnds,←hz] using Parents.endings_mem tv (treg tm) last
    have hh : (a,h.reverse) ∈ (Parents.headEnds d).flatMap (headRec d) := by
      exact List.mem_flatMap.mpr ⟨h,hm',by simp [headRec,dc,a,d]⟩
    have tt : (10*b+t.length,t) ∈ (Parents.tailEnds d).flatMap (tailRec d) := by
      exact List.mem_flatMap.mpr ⟨t,tm',by simp [tailRec,tailEdge,et,dc,b,c]⟩
    have vr (x : ℕ) (mx : x ∈ h.reverse) := hv x (List.mem_reverse.mp mx)
    have htrack := radix_tracks (depth:=4) _ hh (by simp; omega) vr
    have ttrack := radix_tracks (depth:=7) _ tt (by omega) tv
    have cover := rect_tracks htrack ttrack rfl (by simp; omega) vr tv
    have valid := cert d dig
    simp only [tileCheck,radixWith_eq] at valid
    apply auditStream_hits _ _ _ valid
    right
    refine ⟨_,List.mem_filter.mpr ⟨?_,?_⟩,cover⟩
    · apply List.mem_flatMap.mpr
      refine ⟨a,List.mem_range.mpr (abound ..),?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨b,List.mem_range.mpr (abound ..),?_⟩
      simp only [keep,if_true]
      exact List.mem_map.mpr ⟨t.length,List.mem_range.mpr (by omega),rfl⟩
    · obtain ⟨i,hi,_⟩ := cover
      exact bne_iff_ne.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hi))
end SinglePass.CompactTouch

namespace SinglePass.FastGain
def hint (y : ℕ) : List ℕ := if y=0 then [] else [y-1]
def lastCredit (n : ℕ) (empty : Bool) (y : ℕ) :=
  if y=0 ∨ (empty ∧ y=1) then ceiling head n else
    ceiling head (if n < head.offset then n else child head n (y-1))

theorem credit_eq (hx : List ℕ) (y : ℕ) :
    worst head (trimLeading (hx++hint y)) =
    lastCredit (readNode head head.root (trimLeading hx)) (trimLeading hx).isEmpty y := by
  cases y with
  | zero => simp [hint,lastCredit,worst]
  | succ z =>
    change worst head (trimLeading (hx++[z])) = _
    by_cases empty : trimLeading hx = []
    · change hx.dropWhile (· == 0) = [] at empty
      cases z with
      | zero => simp [trimLeading,empty,List.dropWhile_append,lastCredit,worst,readNode]
      | succ z => simp [trimLeading,empty,List.dropWhile_append,lastCredit,worst,readNode]
    · have hne : ¬hx.dropWhile (· == 0) = [] := empty
      simp only [trimLeading,List.dropWhile_append,hne,if_false,worst,read_join,readNode,lastCredit,
        List.isEmpty_eq_false_iff.mpr hne,Bool.false_eq_true,false_and,Nat.succ_ne_zero,false_or,
        if_false,Nat.add_sub_cancel]
end SinglePass.FastGain

namespace SinglePass.CompactShallow
open SinglePass.Packed
def slots (b : ℕ) := if b>30 then 2^32-1 else (2^(30-b)-1) ||| 2^31
theorem slots_live (a b : Fin 32) : CompactTouch.needed 30 a b → (slots b).testBit a := by
  revert a b
  decide +kernel
def gates : List (ℕ × LaneGroup) → ℕ
  | [] => 0
  | (key,_)::ls => ((slots (key/10%32)) <<< (32*(key/10/32))) ||| gates ls

theorem gates_live (key a : ℕ) {g : LaneGroup} {ls : List (ℕ × LaneGroup)}
    (mem : (key,g) ∈ ls) (bnd : a<32) (ok : CompactTouch.needed 30 a (key/10%32)) :
    (gates ls).testBit (32*(key/10/32)+a) := by
  induction ls with
  | nil => simp at mem
  | cons r rs ih =>
    obtain ⟨k,v⟩ := r
    simp only [gates,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp mem with e|rest
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      left
      rw [Nat.testBit_shiftLeft]
      have h := slots_live ⟨a,bnd⟩ ⟨key/10%32,Nat.mod_lt _ (by decide)⟩ ok
      simpa using h
    · exact Or.inr (ih rest)
end SinglePass.CompactShallow

namespace SinglePass.CompactShallow
open SinglePass.Packed OMA.S_oeis_a306384
open CompactTouch (grade needed graded)
def top (s : List ℕ) := s.head?.getD 0
def hint (y : ℕ) : List ℕ := if y=0 then [] else [y-1]
def firstCode (r : List ℕ) := (r.head?.map (·+1)).getD 0
theorem tailTop {s t : List ℕ} (sn : s ≠ []) (pr : s <+: t.reverse) (tn : t ≠ [])
    (vt : ∀ a ∈ t, a < 10) : ∃ k < 2, (doubleColumns 0 t).2 = top s / 5 ∧
    (doubledPiece false 0 t).getLast? = some ((2*top s+k)%10) := by
  obtain ⟨r,d,rfl⟩ := last_split t tn
  obtain ⟨v,a,rfl⟩ := List.exists_cons_of_ne_nil sn
  obtain ⟨u,eq⟩ := pr
  have eqd : v = d := by simpa using congrArg List.head? eq
  subst v
  have rk := doubleColumns_carry (by decide : 0 ≤ 1) (fun x hx => vt x (List.mem_append_left _ hx))
  refine ⟨(doubleColumns 0 r).2,by omega,?_,?_⟩
  · simp only [top,List.head?_cons,Option.getD_some,doubleColumns_append,doubleColumns]
    omega
  · simp [doubledPiece,top,doubleColumns_append,doubleColumns]

theorem getHint (w : List ℕ) (valid : ∀ d ∈ w, d < 10) :
    firstCode w < 11 ∧ hint (firstCode w) <+: w := by
  cases w with
  | nil => simp [firstCode,hint]
  | cons d w =>
    have hd := valid d (by simp)
    simp [firstCode,hint,Nat.succ_ne_zero]
    omega


def digit (s : List ℕ) (k : ℕ) := (2*top s+k)%10
def signature (m : Bool) (y : ℕ) := m.toNat*11+y
def hKey (m : Bool) (y a : ℕ) := 32*signature m y + a
def tKey (m : Bool) (y b width : ℕ) := 10*(32*signature m y + b) + width

def headRows (s : List ℕ) (k : ℕ) (p : List ℕ) : List Record :=
  if p.isEmpty then [] else
    let e := digit s k
    let dh := doubledPiece true (top s/5) p
    let m := dh.getLast? == some e
    let hx := scan none dh (some e)
    (List.range 11).map (fun y => (hKey m y (grade 30 2495 (cutHeadGain p hx s (hint y))),p.reverse))

def tailRecord (s : List ℕ) (t dt : List ℕ) (m : Bool) : Record :=
  let tx := scan none dt (if m then dt.getLast? else none)
  (tKey m (firstCode tx.reverse) (grade 30 384 (cutTailGain t tx [])) t.length,t)
def tailRows (s : List ℕ) (k : ℕ) (r : List ℕ) : List Record :=
  let t := r++s.reverse
  let dt := doubledPiece false 0 t
  if dt.getLast? = some (digit s k) then [tailRecord s t dt false,tailRecord s t dt true] else []
def heads (s : List ℕ) (k : ℕ) := (Parents.choices Parents.ph s).flatMap (headRows s k)
def fastRows (mask : ℕ) (s : List ℕ) (k : ℕ) (p : List ℕ) : List Record :=
  if p.isEmpty then [] else
    let e := digit s k
    let dh := doubledPiece true (top s/5) p
    let m := dh.getLast? == some e
    let hx := trimLeading (scan none dh (some e))
    forceNat (480*p.length + 5*lowBound head (p++s)) fun base =>
    forceNat (480*hx.length) fun cost =>
    forceNat (readNode head head.root hx) fun node =>
    (List.range 11).filterMap fun y =>
      let a := grade 30 2495 ((base : ℤ) - ((cost + 5*FastGain.lastCredit node hx.isEmpty y : ℕ) : ℤ))
      let key := hKey m y a
      if mask.testBit key then some (key,p.reverse) else none

def gatedHeads (mask : ℕ) (s : List ℕ) (k : ℕ) :=
  (Parents.choices Parents.ph s).flatMap (fastRows mask s k)

theorem gated_mem {mask key : ℕ} {word s : List ℕ} {k : ℕ}
    (hm : (key,word) ∈ heads s k) (allow : mask.testBit key = true) :
    (key,word) ∈ gatedHeads mask s k := by
  obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hm
  refine List.mem_flatMap.mpr ⟨p,hp,?_⟩
  by_cases empty : p.isEmpty = true
  · simp [headRows,empty] at hr
  simp only [headRows,empty,if_false] at hr
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp hr
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  simp only [fastRows,empty,if_false,forceNat_eq]
  apply List.mem_filterMap.mpr
  use y,hy
  simp only [cutHeadGain,show hint y = FastGain.hint y from rfl,FastGain.credit_eq] at allow ⊢
  simp only [allow,if_true]

def tails (s : List ℕ) (k : ℕ) := (Parents.choices Parents.pt s.reverse).flatMap (tailRows s k)
def pairBatch (h t : ℕ × LaneGroup) : List Batch :=
  if h.1/32 = t.1/10/32 ∧ needed 30 (h.1%32) (t.1/10%32) then [makeRect h.2 t.2 (t.1%10)] else []
def allPairs (hh tt : List (ℕ × LaneGroup)) := hh.flatMap fun h => tt.flatMap (pairBatch h)
def selectRows (matchKey : ℕ → Bool) : List (ℕ × LaneGroup) → List (ℕ × LaneGroup) →
    (List (ℕ × LaneGroup) → α) → α
  | [],acc,f => f acc
  | r::rs,acc,f =>
    if matchKey r.1 then selectRows matchKey rs (r::acc) f else selectRows matchKey rs acc f

theorem selectRows_eq (p : ℕ → Bool) (rs acc : List (ℕ × LaneGroup)) (f : List (ℕ × LaneGroup) → α) :
    selectRows p rs acc f = f ((rs.filter (fun r => p r.1)).reverse ++ acc) := by
  induction rs generalizing acc with
  | nil => simp [selectRows]
  | cons r rs ih => cases h : p r.1 <;> simp [selectRows,h,ih,List.append_assoc]

def matchingPairs (hh tt : List (ℕ × LaneGroup)) := (List.range 22).flatMap fun sig =>
  selectRows (fun i => i/32 == sig) hh [] fun heads =>
  selectRows (fun i => i/10/32 == sig) tt [] fun tails => allPairs heads tails

theorem matchingPairs_mem {hh tt : List (ℕ × LaneGroup)} {h t : ℕ × LaneGroup} {batch : Batch}
    (hi : h ∈ hh) (ti : t ∈ tt) (same : h.1/32 = t.1/10/32) (bounded : h.1/32 < 22)
    (b : batch ∈ pairBatch h t) : batch ∈ matchingPairs hh tt := by
  apply List.mem_flatMap.mpr
  use h.1/32,List.mem_range.mpr bounded
  simp only [selectRows_eq,List.append_nil]
  apply List.mem_flatMap.mpr
  exact ⟨h,List.mem_reverse.mpr (List.mem_filter.mpr ⟨hi,by simp⟩),
    List.mem_flatMap.mpr ⟨t,List.mem_reverse.mpr (List.mem_filter.mpr ⟨ti,by simp [same]⟩),b⟩⟩
def check (s : List ℕ) (k : ℕ) :=
  radixWith 13 (tails s k) fun tt =>
  let gs := groupsB 13 tt
  forceNat (gates gs) fun mask =>
  if mask=0 then true else
    radixWith 10 (gatedHeads mask s k) fun hh =>
    auditStream 3072 (matchingPairs (groupsB 10 hh) gs) nilBatch

theorem pair_hits {s p t : List ℕ} {k y a b : ℕ} {m : Bool}
    (hm : (hKey m y a,p.reverse) ∈ heads s k) (tm : (tKey m y b t.length,t) ∈ tails s k)
    (yb : y < 11) (ab : a < 32) (bb : b < 32) (tw : t.length < 10)
    (active : needed 30 a b = true) (dv : ∀ x ∈ p.reverse, x < 10) (tv : ∀ x ∈ t, x < 10)
    (fit : t.length+p.reverse.length ≤ 17) (ok : check s k = true) : hits (Nat.ofDigits 10 (t++p.reverse)) := by
  let hi := hKey m y a
  let ti := tKey m y b t.length
  let tt := readB 13 ti (radixTree 13 (tails s k))
  have ttrack : GroupTracks tt t := radix_tracks _ tm (by omega) tv
  have hb : m.toNat ≤ 1 := by cases m <;> decide
  have hfit : hi < 2^10 := by dsimp [hi,hKey,signature]; omega
  have tfit : ti < 2^13 := by dsimp [ti,tKey,signature]; omega
  have tl : tt.size ≠ 0 := by obtain ⟨i,hi,_⟩ := ttrack; omega
  have tp := groupsB_mem _ _ _ tfit tl
  have hsig : hi/32 = ti/10/32 := by dsimp [hi,ti,hKey,tKey]; omega
  have hg : hi%32 = a := by dsimp [hi,hKey]; omega
  have tg : ti/10%32 = b := by dsimp [ti,tKey]; omega
  have width : ti%10 = t.length := by dsimp [ti,tKey]; omega
  let mask := gates (groupsB 13 (radixTree 13 (tails s k)))
  have bit := gates_live ti a tp ab (tg ▸ active)
  have heq : 32*(ti/10/32)+a = hi := by omega
  have kept : (hi,p.reverse) ∈ gatedHeads mask s k := gated_mem hm (heq ▸ bit)
  let hh := readB 10 hi (radixTree 10 (gatedHeads mask s k))
  have htrack : GroupTracks hh p.reverse := radix_tracks _ kept (by omega) dv
  have hl : hh.size ≠ 0 := by obtain ⟨i,hi,_⟩ := htrack; omega
  have hp := groupsB_mem _ _ _ hfit hl
  have nonzero : mask ≠ 0 := by intro z; rw [←heq] at kept; change (gates _).testBit _ = true at bit; change mask.testBit _ = true at bit; rw [z] at bit; simp at bit
  simp only [check,radixWith_eq,forceNat_eq,show gates (groupsB 13 (radixTree 13 (tails s k))) ≠ 0 from nonzero,if_false] at ok
  apply auditStream_hits _ _ _ ok
  right
  refine ⟨makeRect hh tt t.length,matchingPairs_mem hp tp hsig (by dsimp [hi,hKey,signature]; omega) ?_,
    rect_tracks htrack ttrack rfl fit dv tv⟩
  change _ ∈ pairBatch (hi,hh) (ti,tt)
  simp [pairBatch,hsig,hg,tg,width,active]
def Claim := ∀ h ∈ fullPaths head 5 true, ∀ t ∈ fullPaths tail 8 false, ∀ g < h.length,
    h.length-g ≤ 2 →
    let p := h.take g
    let raw := t ++ p.reverse
    7 ≤ raw.length → raw.length ≤ 16 → h <+: padded raw.reverse →
    alternative (Nat.ofDigits 10 raw)

theorem complete (hreg : ∀ {w}, w ∈ fullPaths head 5 true → Parents.hasParent Parents.ph w = true)
    (treg : ∀ {w}, w ∈ fullPaths tail 8 false → Parents.hasParent Parents.pt w = true) (cert : ∀ s : List ℕ, (s.length = 1 ∨ s.length = 2) → (∀ d ∈ s, d < 10) → ∀ k < 2, check s k = true) : Claim := by
  intro h hm t tm g hg shallow
  dsimp only
  intro len ub pref
  by_cases zero : g = 0
  · subst g
    simpa using tails_done t tm t.length le_rfl
  obtain ⟨hne,hs,hv,hnz⟩ := full_info hm
  obtain ⟨tne,ts,tv,_⟩ := full_info tm
  let p := h.take g
  let s := h.drop g
  have plen : p.length = g := by simp [p,Nat.min_eq_left hg.le]
  have slen : s.length = h.length-g := List.length_drop ..
  have hps : h = p++s := (List.take_append_drop g h).symm
  have en : (t++p.reverse).reverse = p ++ t.reverse := by simp
  change h <+: padded (t++p.reverse).reverse at pref
  have pre : h <+: (t++p.reverse).reverse :=
    List.prefix_of_prefix_length_le pref (List.prefix_append _ _) (by simp; simp [p] at len; omega)
  rw [en,hps] at pre
  obtain ⟨suffix,eq⟩ := pre
  have tailEq : s++suffix = t.reverse := List.append_cancel_left (by simpa only [List.append_assoc] using eq)
  have ss : s <+: t.reverse := ⟨suffix,tailEq⟩
  have st : s = t.reverse.take s.length := List.prefix_iff_eq_take.mp ss
  have sn : s ≠ [] := by intro e; rw [e] at slen; simp at slen; omega
  have pn : p ≠ [] := by intro e; rw [e] at plen; simp at plen; omega
  have vp (a : ℕ) (ma : a ∈ p) := hv a ((List.take_sublist g h).subset ma)
  have nz : p.head? ≠ some 0 := by
    have hz := hnz rfl
    rw [hps] at hz
    obtain ⟨d,r,e⟩ := List.exists_cons_of_ne_nil pn
    simpa only [e,List.cons_append,List.head?_cons] using hz
  have raw := canonical_halves p t pn nz vp tv
  obtain ⟨k,hk,carry,last⟩ := tailTop sn ss tne tv
  let e := (2*top s+k)%10
  let dh := doubledPiece true (top s/5) p
  let dt := doubledPiece false 0 t
  change dt.getLast? = some e at last
  let m := dh.getLast? == some e
  let hx := scan none dh (some e)
  let tx := scan none dt (if m then dt.getLast? else none)
  have sameH : headKept p t = hx := by
    unfold headKept
    rw [carry]
    change scan none dh dt.getLast? = hx
    rw [last]
  have sameT : tailKept p t = tx := by
    unfold tailKept
    rw [carry]
    change scan none dt dh.getLast? = tx
    by_cases mm : m = true
    · have eq' : dh.getLast? = some e := beq_iff_eq.mp mm
      simp only [tx,mm,if_true,last,eq']
    · have dif : dh.getLast? ≠ dt.getLast? := by
        intro q
        exact mm (beq_iff_eq.mpr (q.trans last))
      simpa only [tx,if_neg mm] using (boundary_modes dt dh.getLast?).resolve_right dif
  let y := firstCode tx.reverse
  have ⟨yb,ypr⟩ := getHint tx.reverse (fun d hd => doubleColumns_digits 0 t d
    ((scan_sublist _ _ _).subset (List.mem_reverse.mp hd)))
  change y < 11 at yb
  change hint y <+: tx.reverse at ypr

  let vh := cutHeadGain p hx s (hint y)
  let vt := cutTailGain t tx []
  let a := grade 30 2495 vh
  let b := grade 30 384 vt
  cases live : needed 30 a b with
  | false =>
    right
    apply cut_descent _ p t s (hint y) [] raw ss (sameT ▸ ypr) List.nil_prefix
    rw [sameH,sameT]
    exact graded (by decide : (2495:ℤ)+384+1 = 96*((30:ℕ):ℤ)) live
  | true =>
    left
    have tsplit : t = suffix.reverse++s.reverse := by rw [←List.reverse_append,tailEq,List.reverse_reverse]
    have headPath := Parents.choices_mem (show s.length=1 ∨ s.length=2 by omega) vp (hps ▸ hreg hm)
    have tailPath := Parents.choices_mem (show s.reverse.length=1 ∨ s.reverse.length=2 by simp; omega)
      (fun x hx => tv x (tsplit ▸ List.mem_append_left s.reverse hx)) (tsplit ▸ treg tm)
    have mh : (hKey m y a,p.reverse) ∈ heads s k := by
      apply List.mem_flatMap.mpr
      refine ⟨p,headPath,?_⟩
      simp only [headRows,List.isEmpty_eq_false_iff.mpr pn,Bool.false_eq_true,if_false]
      exact List.mem_map.mpr ⟨y,List.mem_range.mpr yb,rfl⟩
    have mt : (tKey m y b t.length,t) ∈ tails s k := by
      apply List.mem_flatMap.mpr
      refine ⟨suffix.reverse,tailPath,?_⟩
      have eq' : (doubledPiece false 0 t).getLast? = some (digit s k) := last
      simp only [tailRows,←tsplit,eq',if_true]
      change tailRecord s t dt m ∈ [tailRecord s t dt false,tailRecord s t dt true]
      cases m <;> simp
    have bounded (offset v : ℤ) : grade 30 offset v < 32 := by unfold CompactTouch.grade; split <;> omega
    apply pair_hits mh mt yb (bounded ..) (bounded ..) (by omega) live
        (fun x mx => vp x (List.mem_reverse.mp mx)) tv (by simp; omega)
    exact cert s (by omega) (fun d hd => hv d ((List.drop_sublist g h).subset hd)) k hk
end SinglePass.CompactShallow

namespace SinglePass
open OMA.S_oeis_a306384
theorem hits_forward {n : ℕ} (hit : hits n) : hits (f n) := by
  obtain ⟨j,hj⟩ := hit
  cases j with
  | zero =>
    simp only [Function.iterate_zero_apply] at hj
    rcases hj with rfl | rfl | rfl <;> apply Packed.small_million <;> decide
  | succ k => exact ⟨k,by simpa only [Function.iterate_succ_apply] using hj⟩

theorem hits_prev {n : ℕ} (hit : hits (f n)) : hits n := by
  obtain ⟨j,hj⟩ := hit
  exact ⟨j+1,by simpa only [Function.iterate_succ_apply] using hj⟩

theorem leaf_rank (n : ℕ) {h t : List ℕ} (hm : h ∈ fullPaths head 5 true)
    (tm : t ∈ fullPaths tail 8 false) (hp : h <+: (Nat.digits 10 n).reverse)
    (tp : t <+: Nat.digits 10 n) :
    rank n = 480*(Nat.digits 10 n).length+5*lowBound head h+96*lowBound tail t := by
  dsimp only [rank,padded]
  rw [←leaf_complete (head_path_check hm).1 (hp.trans (List.prefix_append _ (List.replicate 9 0))),
    ←leaf_complete (tail_path_check tm).1 (tp.trans (List.prefix_append _ (List.replicate 9 0)))]

theorem middle_of_touch (touch : TouchClaim) : MiddleClaim := by
  intro h hm t tm u hu joined
  let c := (doubleColumns 0 t).2
  obtain ⟨hne,hw,hv,hnz⟩ := full_info hm
  obtain ⟨_,_,tv,_⟩ := full_info tm
  have hc : c ≤ 1 := doubleColumns_carry (by decide) tv
  have hdigit : h.getLast?.getD 0 < 10 := by
    obtain ⟨r,a,eq⟩ := last_split h hne
    subst h; simpa using hv a (by simp)
  have both := of_decide_eq_true joined
  let d := (2*u+c)%10
  change (doubledPiece true ((2*u+c)/10) h).getLast? = some d ∧
    (doubledPiece false 0 t).getLast? = some d at both
  have facts := both.1
  rw [doubled_edge h hne,Option.some_inj] at facts
  have uf := (matchedDigits ⟨_,hdigit⟩ ⟨u,hu⟩ ⟨c,by omega⟩ facts).1
  change u = (h.getLast?.getD 0)%5+5*c at uf
  have carry : (2*u+c)/10 = c := by omega
  rw [carry] at both
  have matched : zeroJoined h t = true := decide_eq_true (both.1.trans both.2.symm)
  let p := h++[u]
  have dp : doubledPiece true c p = doubledPiece true c h ++ [d] := by
    unfold doubledPiece
    simp only [if_true,p,List.reverse_append,List.reverse_singleton,doubleHeadLE_append,
      List.reverse_append,doubleColumns,List.reverse_cons,List.reverse_nil,List.nil_append,carry,d]
  have plen : p ≠ [] := by simp [p]
  have pn : p.head? ≠ some 0 := by
    obtain ⟨a,r,eq⟩ := List.exists_cons_of_ne_nil hne
    simpa [p,eq] using hnz rfl
  have pv : ∀ a ∈ p, a < 10 := by
    intro a ha
    obtain inH | single := List.mem_append.mp ha
    · exact hv _ inH
    · simpa [List.mem_singleton.mp single] using hu
  let n₀ := Nat.ofDigits 10 (t++h.reverse)
  let n₁ := Nat.ofDigits 10 (t++p.reverse)
  have r₀ : Nat.digits 10 n₀ = t++h.reverse := canonical_halves h t hne (hnz rfl) hv tv
  have r₁ : Nat.digits 10 n₁ = t++p.reverse := canonical_halves p t plen pn pv tv
  have hmatch : headKept p t = headKept h t := by
    change scan none (doubledPiece true c p) _ = scan none (doubledPiece true c h) _
    rw [dp,scan_append]
    simp only [List.head?_cons,Option.some_or,both.1,both.2,scan,List.head?_nil,
      Option.none_or,or_true,if_true,List.append_nil]
  have tmatch : tailKept p t = tailKept h t := by
    change scan none _ (doubledPiece true c p).getLast? = scan none _ (doubledPiece true c h).getLast?
    rw [dp,List.getLast?_append,List.getLast?_singleton,Option.some_or,both.1]
  have same : f n₁ = f n₀ := by
    apply (Nat.digits.injective 10)
    apply List.reverse_inj.mp
    rw [next_halves n₁ p t r₁,next_halves n₀ h t r₀,hmatch,tmatch]
  have one : h <+: (Nat.digits 10 n₁).reverse := by
    rw [r₁,List.reverse_append,List.reverse_reverse]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have zero : h <+: (Nat.digits 10 n₀).reverse := by
    rw [r₀,List.reverse_append,List.reverse_reverse]; exact List.prefix_append _ _
  have rank0 := leaf_rank n₀ hm tm zero (r₀ ▸ List.prefix_append _ _)
  have rank1 := leaf_rank n₁ hm tm one (r₁ ▸ List.prefix_append _ _)
  have more : rank n₀ ≤ rank n₁ := by
    rw [rank0,rank1,r₀,r₁]
    simp [p,List.length_append]
  have orig : Nat.ofDigits 10 (t++[u]++h.reverse) = n₁ := by simp [n₁,p,List.reverse_append,List.append_assoc]
  rw [orig]
  rcases touch h hm t tm matched with hit | drop
  · left; apply hits_prev; rw [same]; exact hits_forward hit
  · right; rw [same]; exact drop.trans_le more
end SinglePass

namespace SinglePass.Parents
open Packed

def wordFlags (dir : Directory) (p : List ℕ) :=
  let b := bucket p
  let i := lookup dir (encode p) 15 (dir.start b) (dir.stop b)
  if dir.start b ≤ i ∧ i < dir.stop b ∧ readWord dir i = p then dir.flags i else 0

theorem wordFlags_iff {dir : Directory} (p : List ℕ) (d : ℕ) :
    (wordFlags dir p).testBit d = hasParent dir (p++[d]) := by
  simp only [wordFlags,hasParent,List.dropLast_append_of_ne_nil (by simp : [d]≠[]),List.dropLast_singleton,
    List.append_nil,List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.getD_some]
  split <;> simp_all

def checkedSub (dir : Directory) (t : Table) : ℕ → ℕ → List ℕ → Bool
  | 0,_,_ => true
  | k+1,node,p =>
    forceNat (wordFlags dir p) fun flags =>
    (List.range 10).all fun d =>
      let next := child t node d
      if next < t.offset then flags.testBit d else checkedSub dir t k next (p++[d])

theorem checkedSub_ok {dir : Directory} {t : Table} {node k : ℕ} {p v : List ℕ}
    (internal : t.offset ≤ node) (ok : checkedSub dir t k node p = true) (mem : v ∈ paths t k node) :
    hasParent dir (p++v) = true := by
  induction k generalizing node p v with
  | zero => simp [paths,show ¬node < t.offset by omega] at mem
  | succ k ih =>
    rw [paths,if_neg (by omega)] at mem
    obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    simp only [checkedSub,forceNat_eq] at ok
    have chk := List.all_eq_true.mp ok d hd
    by_cases leaf : child t node d < t.offset
    · have eq : r=[] := by cases k <;> simpa [paths,leaf] using hr
      subst r
      simpa only [leaf,if_true,wordFlags_iff] using chk
    · have sub := ih (p:=p++[d]) (Nat.le_of_not_gt leaf) (by simpa only [if_neg leaf] using chk) hr
      simpa [List.append_assoc] using sub

def fastDigit (t : Table) (k d : ℕ) (dir : Directory) :=
  let next := child t t.root d
  if next < t.offset then hasParent dir [d] else checkedSub dir t k next [d]

theorem fastRegistered {t : Table} {k : ℕ} {front : Bool} {dir : Directory}
    (chk : ∀ d ∈ (List.range 10).filter (fun d => !front || d != 0), fastDigit t k d dir = true)
    {w : List ℕ} (hm : w ∈ fullPaths t k front) : hasParent dir w = true := by
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  have ok := chk d hd
  by_cases leaf : child t t.root d < t.offset
  · have eq : r=[] := by cases k <;> simpa [paths,leaf] using hr
    subst r
    simpa [fastDigit,leaf] using ok
  · exact checkedSub_ok (Nat.le_of_not_gt leaf) (by simpa [fastDigit,leaf] using ok) hr
end SinglePass.Parents

namespace SinglePass.Parents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ph1 : (fastDigit head 5 1 ph = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ph2 : PLift (fastDigit head 5 2 ph = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ph3 : PLift (fastDigit head 5 3 ph = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ph4 : (fastDigit head 5 4 ph = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ph5 : PLift (fastDigit head 5 5 ph = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ph6 : PLift (fastDigit head 5 6 ph = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ph7 : (fastDigit head 5 7 ph = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ph8 : PLift (fastDigit head 5 8 ph = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ph9 : PLift (fastDigit head 5 9 ph = true) := ⟨by decide +kernel⟩
theorem head_registered {w : List ℕ} (h : w ∈ fullPaths head 5 true) : hasParent ph w = true := by
  apply fastRegistered _ h
  intro d hd
  obtain ⟨bound,nz⟩ := List.mem_filter.mp hd
  have le := List.mem_range.mp bound
  match d with
  | 0 => simp at nz
  | 1 => exact ph1
  | 2 => exact ph2.down
  | 3 => exact ph3.down
  | 4 => exact ph4
  | 5 => exact ph5.down
  | 6 => exact ph6.down
  | 7 => exact ph7
  | 8 => exact ph8.down
  | 9 => exact ph9.down
  | n+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pt0 : (fastDigit tail 8 0 pt = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pt1 : PLift (fastDigit tail 8 1 pt = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pt2 : PLift (fastDigit tail 8 2 pt = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pt3 : (fastDigit tail 8 3 pt = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pt4 : PLift (fastDigit tail 8 4 pt = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pt5 : PLift (fastDigit tail 8 5 pt = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pt6 : (fastDigit tail 8 6 pt = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pt7 : PLift (fastDigit tail 8 7 pt = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pt8 : PLift (fastDigit tail 8 8 pt = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pt9 : (fastDigit tail 8 9 pt = true) := by decide +kernel
theorem tail_registered {w : List ℕ} (h : w ∈ fullPaths tail 8 false) : hasParent pt w = true := by
  apply fastRegistered _ h
  intro d hd
  obtain ⟨bound,nz⟩ := List.mem_filter.mp hd
  have le := List.mem_range.mp bound
  match d with
  | 0 => exact pt0
  | 1 => exact pt1.down
  | 2 => exact pt2.down
  | 3 => exact pt3
  | 4 => exact pt4.down
  | 5 => exact pt5.down
  | 6 => exact pt6
  | 7 => exact pt7.down
  | 8 => exact pt8.down
  | 9 => exact pt9
  | n+10 => omega
end SinglePass.Parents

namespace SinglePass.CompactAll
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t0 : (CompactTouch.tileCheck 0 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def t1 : PLift (CompactTouch.tileCheck 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def t2 : PLift (CompactTouch.tileCheck 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t3 : (CompactTouch.tileCheck 3 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def t4 : PLift (CompactTouch.tileCheck 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def t5 : PLift (CompactTouch.tileCheck 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t6 : (CompactTouch.tileCheck 6 = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def t7 : PLift (CompactTouch.tileCheck 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def t8 : PLift (CompactTouch.tileCheck 8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t9 : (CompactTouch.tileCheck 9 = true) := by decide +kernel
theorem tvalid (d : ℕ) (hd : d < 10) : CompactTouch.tileCheck d = true := by
  match d with
  | 0 => exact t0
  | 1 => exact t1.down
  | 2 => exact t2.down
  | 3 => exact t3
  | 4 => exact t4.down
  | 5 => exact t5.down
  | 6 => exact t6
  | 7 => exact t7.down
  | 8 => exact t8.down
  | 9 => exact t9
  | n+10 => omega
theorem touch : TouchClaim := CompactTouch.done Parents.head_registered Parents.tail_registered tvalid
def both (s : List ℕ) := CompactShallow.check s 0 && CompactShallow.check s 1
theorem pair_member {f : ℕ → Bool} {start e : ℕ} (a : (List.range' start 2).all f = true)
    (lo : start ≤ e) (hi : e < start+2) : f e = true :=
  List.all_eq_true.mp a e (List.mem_range'_1.mpr ⟨lo,hi⟩)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep0_0 : ((List.range' 0 2).all (fun e => CompactDeep.check [0,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep0_2 : PLift ((List.range' 2 2).all (fun e => CompactDeep.check [0,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep0_4 : ((List.range' 4 2).all (fun e => CompactDeep.check [0,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep0_6 : PLift ((List.range' 6 2).all (fun e => CompactDeep.check [0,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep0_8 : ((List.range' 8 2).all (fun e => CompactDeep.check [0,e]) = true) := by decide +kernel
theorem deep0 (e : ℕ) (he : e < 10) : CompactDeep.check [0,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep0_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep0_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep0_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep0_6.down (by omega) (by omega)
  exact pair_member deep0_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep1_0 : PLift ((List.range' 0 2).all (fun e => CompactDeep.check [1,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep1_2 : ((List.range' 2 2).all (fun e => CompactDeep.check [1,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep1_4 : PLift ((List.range' 4 2).all (fun e => CompactDeep.check [1,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep1_6 : ((List.range' 6 2).all (fun e => CompactDeep.check [1,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep1_8 : PLift ((List.range' 8 2).all (fun e => CompactDeep.check [1,e]) = true) := ⟨by decide +kernel⟩
theorem deep1 (e : ℕ) (he : e < 10) : CompactDeep.check [1,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep1_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep1_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep1_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep1_6 (by omega) (by omega)
  exact pair_member deep1_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep2_0 : ((List.range' 0 2).all (fun e => CompactDeep.check [2,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep2_2 : PLift ((List.range' 2 2).all (fun e => CompactDeep.check [2,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep2_4 : ((List.range' 4 2).all (fun e => CompactDeep.check [2,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep2_6 : PLift ((List.range' 6 2).all (fun e => CompactDeep.check [2,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep2_8 : ((List.range' 8 2).all (fun e => CompactDeep.check [2,e]) = true) := by decide +kernel
theorem deep2 (e : ℕ) (he : e < 10) : CompactDeep.check [2,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep2_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep2_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep2_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep2_6.down (by omega) (by omega)
  exact pair_member deep2_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep3_0 : PLift ((List.range' 0 2).all (fun e => CompactDeep.check [3,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep3_2 : ((List.range' 2 2).all (fun e => CompactDeep.check [3,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep3_4 : PLift ((List.range' 4 2).all (fun e => CompactDeep.check [3,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep3_6 : ((List.range' 6 2).all (fun e => CompactDeep.check [3,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep3_8 : PLift ((List.range' 8 2).all (fun e => CompactDeep.check [3,e]) = true) := ⟨by decide +kernel⟩
theorem deep3 (e : ℕ) (he : e < 10) : CompactDeep.check [3,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep3_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep3_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep3_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep3_6 (by omega) (by omega)
  exact pair_member deep3_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep4_0 : ((List.range' 0 2).all (fun e => CompactDeep.check [4,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep4_2 : PLift ((List.range' 2 2).all (fun e => CompactDeep.check [4,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep4_4 : ((List.range' 4 2).all (fun e => CompactDeep.check [4,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep4_6 : PLift ((List.range' 6 2).all (fun e => CompactDeep.check [4,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep4_8 : ((List.range' 8 2).all (fun e => CompactDeep.check [4,e]) = true) := by decide +kernel
theorem deep4 (e : ℕ) (he : e < 10) : CompactDeep.check [4,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep4_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep4_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep4_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep4_6.down (by omega) (by omega)
  exact pair_member deep4_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep5_0 : PLift ((List.range' 0 2).all (fun e => CompactDeep.check [5,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep5_2 : ((List.range' 2 2).all (fun e => CompactDeep.check [5,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep5_4 : PLift ((List.range' 4 2).all (fun e => CompactDeep.check [5,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep5_6 : ((List.range' 6 2).all (fun e => CompactDeep.check [5,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep5_8 : PLift ((List.range' 8 2).all (fun e => CompactDeep.check [5,e]) = true) := ⟨by decide +kernel⟩
theorem deep5 (e : ℕ) (he : e < 10) : CompactDeep.check [5,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep5_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep5_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep5_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep5_6 (by omega) (by omega)
  exact pair_member deep5_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep6_0 : ((List.range' 0 2).all (fun e => CompactDeep.check [6,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep6_2 : PLift ((List.range' 2 2).all (fun e => CompactDeep.check [6,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep6_4 : ((List.range' 4 2).all (fun e => CompactDeep.check [6,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep6_6 : PLift ((List.range' 6 2).all (fun e => CompactDeep.check [6,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep6_8 : ((List.range' 8 2).all (fun e => CompactDeep.check [6,e]) = true) := by decide +kernel
theorem deep6 (e : ℕ) (he : e < 10) : CompactDeep.check [6,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep6_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep6_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep6_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep6_6.down (by omega) (by omega)
  exact pair_member deep6_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep7_0 : PLift ((List.range' 0 2).all (fun e => CompactDeep.check [7,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep7_2 : ((List.range' 2 2).all (fun e => CompactDeep.check [7,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep7_4 : PLift ((List.range' 4 2).all (fun e => CompactDeep.check [7,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep7_6 : ((List.range' 6 2).all (fun e => CompactDeep.check [7,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep7_8 : PLift ((List.range' 8 2).all (fun e => CompactDeep.check [7,e]) = true) := ⟨by decide +kernel⟩
theorem deep7 (e : ℕ) (he : e < 10) : CompactDeep.check [7,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep7_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep7_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep7_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep7_6 (by omega) (by omega)
  exact pair_member deep7_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep8_0 : ((List.range' 0 2).all (fun e => CompactDeep.check [8,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep8_2 : PLift ((List.range' 2 2).all (fun e => CompactDeep.check [8,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep8_4 : ((List.range' 4 2).all (fun e => CompactDeep.check [8,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep8_6 : PLift ((List.range' 6 2).all (fun e => CompactDeep.check [8,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep8_8 : ((List.range' 8 2).all (fun e => CompactDeep.check [8,e]) = true) := by decide +kernel
theorem deep8 (e : ℕ) (he : e < 10) : CompactDeep.check [8,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep8_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep8_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep8_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep8_6.down (by omega) (by omega)
  exact pair_member deep8_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep9_0 : PLift ((List.range' 0 2).all (fun e => CompactDeep.check [9,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep9_2 : ((List.range' 2 2).all (fun e => CompactDeep.check [9,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep9_4 : PLift ((List.range' 4 2).all (fun e => CompactDeep.check [9,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem deep9_6 : ((List.range' 6 2).all (fun e => CompactDeep.check [9,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def deep9_8 : PLift ((List.range' 8 2).all (fun e => CompactDeep.check [9,e]) = true) := ⟨by decide +kernel⟩
theorem deep9 (e : ℕ) (he : e < 10) : CompactDeep.check [9,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member deep9_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member deep9_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member deep9_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member deep9_6 (by omega) (by omega)
  exact pair_member deep9_8.down (by omega) (by omega)
theorem deepTwo (d e : ℕ) (hd : d < 10) (he : e < 10) : CompactDeep.check [d,e] = true := by
  match d with
  | 0 => exact deep0 e he
  | 1 => exact deep1 e he
  | 2 => exact deep2 e he
  | 3 => exact deep3 e he
  | 4 => exact deep4 e he
  | 5 => exact deep5 e he
  | 6 => exact deep6 e he
  | 7 => exact deep7 e he
  | 8 => exact deep8 e he
  | 9 => exact deep9 e he
  | n+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small0_0 : ((List.range' 0 2).all (fun e => both [0,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small0_2 : PLift ((List.range' 2 2).all (fun e => both [0,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small0_4 : ((List.range' 4 2).all (fun e => both [0,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small0_6 : PLift ((List.range' 6 2).all (fun e => both [0,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small0_8 : ((List.range' 8 2).all (fun e => both [0,e]) = true) := by decide +kernel
theorem small0 (e : ℕ) (he : e < 10) : both [0,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small0_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small0_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small0_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small0_6.down (by omega) (by omega)
  exact pair_member small0_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small1_0 : PLift ((List.range' 0 2).all (fun e => both [1,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small1_2 : ((List.range' 2 2).all (fun e => both [1,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small1_4 : PLift ((List.range' 4 2).all (fun e => both [1,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small1_6 : ((List.range' 6 2).all (fun e => both [1,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small1_8 : PLift ((List.range' 8 2).all (fun e => both [1,e]) = true) := ⟨by decide +kernel⟩
theorem small1 (e : ℕ) (he : e < 10) : both [1,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small1_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small1_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small1_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small1_6 (by omega) (by omega)
  exact pair_member small1_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small2_0 : ((List.range' 0 2).all (fun e => both [2,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small2_2 : PLift ((List.range' 2 2).all (fun e => both [2,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small2_4 : ((List.range' 4 2).all (fun e => both [2,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small2_6 : PLift ((List.range' 6 2).all (fun e => both [2,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small2_8 : ((List.range' 8 2).all (fun e => both [2,e]) = true) := by decide +kernel
theorem small2 (e : ℕ) (he : e < 10) : both [2,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small2_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small2_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small2_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small2_6.down (by omega) (by omega)
  exact pair_member small2_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small3_0 : PLift ((List.range' 0 2).all (fun e => both [3,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small3_2 : ((List.range' 2 2).all (fun e => both [3,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small3_4 : PLift ((List.range' 4 2).all (fun e => both [3,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small3_6 : ((List.range' 6 2).all (fun e => both [3,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small3_8 : PLift ((List.range' 8 2).all (fun e => both [3,e]) = true) := ⟨by decide +kernel⟩
theorem small3 (e : ℕ) (he : e < 10) : both [3,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small3_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small3_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small3_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small3_6 (by omega) (by omega)
  exact pair_member small3_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small4_0 : ((List.range' 0 2).all (fun e => both [4,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small4_2 : PLift ((List.range' 2 2).all (fun e => both [4,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small4_4 : ((List.range' 4 2).all (fun e => both [4,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small4_6 : PLift ((List.range' 6 2).all (fun e => both [4,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small4_8 : ((List.range' 8 2).all (fun e => both [4,e]) = true) := by decide +kernel
theorem small4 (e : ℕ) (he : e < 10) : both [4,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small4_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small4_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small4_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small4_6.down (by omega) (by omega)
  exact pair_member small4_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small5_0 : PLift ((List.range' 0 2).all (fun e => both [5,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small5_2 : ((List.range' 2 2).all (fun e => both [5,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small5_4 : PLift ((List.range' 4 2).all (fun e => both [5,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small5_6 : ((List.range' 6 2).all (fun e => both [5,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small5_8 : PLift ((List.range' 8 2).all (fun e => both [5,e]) = true) := ⟨by decide +kernel⟩
theorem small5 (e : ℕ) (he : e < 10) : both [5,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small5_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small5_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small5_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small5_6 (by omega) (by omega)
  exact pair_member small5_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small6_0 : ((List.range' 0 2).all (fun e => both [6,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small6_2 : PLift ((List.range' 2 2).all (fun e => both [6,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small6_4 : ((List.range' 4 2).all (fun e => both [6,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small6_6 : PLift ((List.range' 6 2).all (fun e => both [6,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small6_8 : ((List.range' 8 2).all (fun e => both [6,e]) = true) := by decide +kernel
theorem small6 (e : ℕ) (he : e < 10) : both [6,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small6_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small6_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small6_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small6_6.down (by omega) (by omega)
  exact pair_member small6_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small7_0 : PLift ((List.range' 0 2).all (fun e => both [7,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small7_2 : ((List.range' 2 2).all (fun e => both [7,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small7_4 : PLift ((List.range' 4 2).all (fun e => both [7,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small7_6 : ((List.range' 6 2).all (fun e => both [7,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small7_8 : PLift ((List.range' 8 2).all (fun e => both [7,e]) = true) := ⟨by decide +kernel⟩
theorem small7 (e : ℕ) (he : e < 10) : both [7,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small7_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small7_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small7_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small7_6 (by omega) (by omega)
  exact pair_member small7_8.down (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small8_0 : ((List.range' 0 2).all (fun e => both [8,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small8_2 : PLift ((List.range' 2 2).all (fun e => both [8,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small8_4 : ((List.range' 4 2).all (fun e => both [8,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small8_6 : PLift ((List.range' 6 2).all (fun e => both [8,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small8_8 : ((List.range' 8 2).all (fun e => both [8,e]) = true) := by decide +kernel
theorem small8 (e : ℕ) (he : e < 10) : both [8,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small8_0 (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small8_2.down (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small8_4 (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small8_6.down (by omega) (by omega)
  exact pair_member small8_8 (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small9_0 : PLift ((List.range' 0 2).all (fun e => both [9,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small9_2 : ((List.range' 2 2).all (fun e => both [9,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small9_4 : PLift ((List.range' 4 2).all (fun e => both [9,e]) = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small9_6 : ((List.range' 6 2).all (fun e => both [9,e]) = true) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def small9_8 : PLift ((List.range' 8 2).all (fun e => both [9,e]) = true) := ⟨by decide +kernel⟩
theorem small9 (e : ℕ) (he : e < 10) : both [9,e] = true := by
  by_cases h0 : e < 2
  · exact pair_member small9_0.down (by omega) (by omega)
  by_cases h2 : e < 4
  · exact pair_member small9_2 (by omega) (by omega)
  by_cases h4 : e < 6
  · exact pair_member small9_4.down (by omega) (by omega)
  by_cases h6 : e < 8
  · exact pair_member small9_6 (by omega) (by omega)
  exact pair_member small9_8.down (by omega) (by omega)
theorem smallTwo (d e : ℕ) (hd : d < 10) (he : e < 10) : both [d,e] = true := by
  match d with
  | 0 => exact small0 e he
  | 1 => exact small1 e he
  | 2 => exact small2 e he
  | 3 => exact small3 e he
  | 4 => exact small4 e he
  | 5 => exact small5 e he
  | 6 => exact small6 e he
  | 7 => exact small7 e he
  | 8 => exact small8 e he
  | 9 => exact small9 e he
  | n+10 => omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry0_0 : PLift (CompactShallow.check [0] 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry0_1 : PLift (CompactShallow.check [0] 1 = true) := ⟨by decide +kernel⟩
private theorem single0 : both [0] = true :=
  Bool.and_eq_true_iff.mpr ⟨byCarry0_0.down,byCarry0_1.down⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry1_0 : PLift (CompactShallow.check [1] 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry1_1 : PLift (CompactShallow.check [1] 1 = true) := ⟨by decide +kernel⟩
private theorem single1 : both [1] = true :=
  Bool.and_eq_true_iff.mpr ⟨byCarry1_0.down,byCarry1_1.down⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry2_0 : PLift (CompactShallow.check [2] 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry2_1 : PLift (CompactShallow.check [2] 1 = true) := ⟨by decide +kernel⟩
private theorem single2 : both [2] = true :=
  Bool.and_eq_true_iff.mpr ⟨byCarry2_0.down,byCarry2_1.down⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry3_0 : PLift (CompactShallow.check [3] 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry3_1 : PLift (CompactShallow.check [3] 1 = true) := ⟨by decide +kernel⟩
private theorem single3 : both [3] = true :=
  Bool.and_eq_true_iff.mpr ⟨byCarry3_0.down,byCarry3_1.down⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry4_0 : PLift (CompactShallow.check [4] 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry4_1 : PLift (CompactShallow.check [4] 1 = true) := ⟨by decide +kernel⟩
private theorem single4 : both [4] = true :=
  Bool.and_eq_true_iff.mpr ⟨byCarry4_0.down,byCarry4_1.down⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry5_0 : PLift (CompactShallow.check [5] 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry5_1 : PLift (CompactShallow.check [5] 1 = true) := ⟨by decide +kernel⟩
private theorem single5 : both [5] = true :=
  Bool.and_eq_true_iff.mpr ⟨byCarry5_0.down,byCarry5_1.down⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry6_0 : PLift (CompactShallow.check [6] 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry6_1 : PLift (CompactShallow.check [6] 1 = true) := ⟨by decide +kernel⟩
private theorem single6 : both [6] = true :=
  Bool.and_eq_true_iff.mpr ⟨byCarry6_0.down,byCarry6_1.down⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry7_0 : PLift (CompactShallow.check [7] 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry7_1 : PLift (CompactShallow.check [7] 1 = true) := ⟨by decide +kernel⟩
private theorem single7 : both [7] = true :=
  Bool.and_eq_true_iff.mpr ⟨byCarry7_0.down,byCarry7_1.down⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry8_0 : PLift (CompactShallow.check [8] 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry8_1 : PLift (CompactShallow.check [8] 1 = true) := ⟨by decide +kernel⟩
private theorem single8 : both [8] = true :=
  Bool.and_eq_true_iff.mpr ⟨byCarry8_0.down,byCarry8_1.down⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry9_0 : PLift (CompactShallow.check [9] 0 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def byCarry9_1 : PLift (CompactShallow.check [9] 1 = true) := ⟨by decide +kernel⟩
private theorem single9 : both [9] = true :=
  Bool.and_eq_true_iff.mpr ⟨byCarry9_0.down,byCarry9_1.down⟩
theorem one (d : ℕ) (hd : d < 10) : both [d] = true := by
  match d with
  | 0 => exact single0
  | 1 => exact single1
  | 2 => exact single2
  | 3 => exact single3
  | 4 => exact single4
  | 5 => exact single5
  | 6 => exact single6
  | 7 => exact single7
  | 8 => exact single8
  | 9 => exact single9
  | n+10 => omega
theorem listTwo {p : List ℕ → Prop} (rows : ∀ a b, a < 10 → b < 10 → p [a,b])
    (s : List ℕ) (l : s.length = 2) (v : ∀ d ∈ s, d < 10) : p s := by
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp l
  exact rows a b (v _ (by simp)) (v _ (by simp))
theorem deep : CompactDeep.Claim := CompactDeep.complete Parents.tail_registered (listTwo deepTwo)
theorem small : CompactShallow.Claim := by
  apply CompactShallow.complete Parents.head_registered Parents.tail_registered
  intro s len v k hk
  have yes : both s = true := by
    rcases len with len | len
    · obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp len
      exact one d (v _ (by simp))
    · exact listTwo (p:=fun w => both w = true) smallTwo s len v
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp yes
  interval_cases k <;> assumption
theorem overlap : OverlapClaim := by
  intro h hm t tm g hg
  by_cases large : 3 ≤ h.length-g
  · exact deep h hm t tm g hg large
  · exact small h hm t tm g hg (by omega)
end SinglePass.CompactAll
theorem OMA.solution : type_of% @OMA.S_oeis_a306384.main :=
  SinglePass.root_of_boundaries SinglePass.CompactAll.overlap SinglePass.CompactAll.touch
    (SinglePass.middle_of_touch SinglePass.CompactAll.touch)
