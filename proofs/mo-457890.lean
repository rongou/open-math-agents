import OMAStatements.S_mo_457890
/- References:
Sam King, A variation of necklace splitting, 2023. https://mathoverflow.net/questions/457890
-/

namespace Necklace457890

/- A cut is determined by the first three piece lengths. The fourth
piece is the remaining suffix. -/

def pieces (top : List (Fin 3)) (a b c : ℕ) : Fin 4 → List (Fin 3) :=
  ![top.take a, (top.drop a).take b, ((top.drop a).drop b).take c,
    (((top.drop a).drop b).drop c)]

def balanced (top : List (Fin 3)) (bottom : List Bool) : Prop :=
  ∀ c : Fin 3, (top.zip bottom).count (c, true) = (top.zip bottom).count (c, false)

theorem pieces_eq {top : List (Fin 3)} (p : Fin 4 → List (Fin 3))
    (h : (List.ofFn p).flatten = top) :
    p = pieces top (p 0).length (p 1).length (p 2).length := by
  have ht : p 0 ++ (p 1 ++ (p 2 ++ p 3)) = top := by
    rw [← h]
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    rfl
  funext i
  fin_cases i <;> rw [← ht] <;> simp [pieces]

def balancedBool (top : List (Fin 3)) (bottom : List Bool) : Bool :=
  let pairs := top.zip bottom
  (pairs.count (0, true) == pairs.count (0, false)) &&
  (pairs.count (1, true) == pairs.count (1, false))

theorem balanced_bool {top : List (Fin 3)} {bottom : List Bool}
    (h : balanced top bottom) : balancedBool top bottom = true := by
  simp [balancedBool, h 0, h 1]

def checked (top : List (Fin 3)) (bottom : List Bool) (order : List (Fin 4))
    (a : ℕ) : Bool :=
  (List.range (top.length + 1 - a)).all fun b =>
    (List.range (top.length + 1 - a - b)).all fun c =>
      !balancedBool ((order.map (pieces top a b c)).flatten) bottom

theorem checked_sound (top : List (Fin 3)) (bottom : List Bool)
    (order : List (Fin 4)) (perm : Equiv.Perm (Fin 4))
    (horder : List.ofFn perm = order)
    (cert : ∀ a : Fin (top.length + 1), checked top bottom order a = true)
    (p : Fin 4 → List (Fin 3)) (h : (List.ofFn p).flatten = top) :
    ¬ balanced (List.ofFn (p ∘ perm)).flatten bottom := by
  let a := (p 0).length
  let b := (p 1).length
  let c := (p 2).length
  have hlen : a + b + c ≤ top.length := by
    rw [← h]
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_append]
    change a + b + c ≤ a + (b + (c + (p 3).length))
    omega
  have ha : a < top.length + 1 := by omega
  have hb : b ∈ List.range (top.length + 1 - a) := List.mem_range.mpr (by omega)
  have hc : c ∈ List.range (top.length + 1 - a - b) := List.mem_range.mpr (by omega)
  have hcert := List.all_eq_true.mp (List.all_eq_true.mp (cert ⟨a, ha⟩) b hb) c hc
  have realOrder : order.map (pieces top a b c) = List.ofFn (p ∘ perm) := by
    rw [← horder, List.map_ofFn]
    rw [← pieces_eq p h]
  intro hbal
  rw [realOrder, balanced_bool hbal] at hcert
  exact Bool.false_ne_true hcert


structure NecklacePair where
  top : List (Fin 3)
  bottom : List Bool

def Valid (test : NecklacePair) : Prop :=
  test.top.length = 32 ∧ test.bottom.length = 32 ∧
    (∀ c : Fin 3, 0 < test.top.count c ∧ Even (test.top.count c)) ∧
    test.bottom.count true = test.bottom.count false

def checkRange (test : NecklacePair) (order : List (Fin 4)) (start size : ℕ) : Bool :=
  (List.range' start size).all (checked test.top test.bottom order)

theorem checkRange_sound {test : NecklacePair} {order : List (Fin 4)}
    {start size a : ℕ} (h : checkRange test order start size = true)
    (hl : start ≤ a) (hu : a < start + size) :
    checked test.top test.bottom order a = true := by
  apply List.all_eq_true.mp h
  exact List.mem_range'.mpr ⟨a - start, by omega, by simp; omega⟩

theorem mergeRanges {test : NecklacePair} {order : List (Fin 4)}
    (h0 : checkRange test order 0 2 = true)
    (h1 : checkRange test order 2 2 = true)
    (h2 : checkRange test order 4 4 = true)
    (h3 : checkRange test order 8 5 = true)
    (h4 : checkRange test order 13 7 = true)
    (h5 : checkRange test order 20 13 = true)
    (a : Fin 33) : checked test.top test.bottom order a = true := by
  by_cases c0 : a.val < 2
  · exact checkRange_sound h0 (by omega) (by omega)
  by_cases c1 : a.val < 4
  · exact checkRange_sound h1 (by omega) (by omega)
  by_cases c2 : a.val < 8
  · exact checkRange_sound h2 (by omega) (by omega)
  by_cases c3 : a.val < 13
  · exact checkRange_sound h3 (by omega) (by omega)
  by_cases c4 : a.val < 20
  · exact checkRange_sound h4 (by omega) (by omega)
  exact checkRange_sound h5 (by omega) (by omega)

def necklaces1 : NecklacePair :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
    1, 2, 1, 1, 1, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2],
   [false, false, false, false, false, false, false, true, false, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, false, true, true, false, false, false, false, false, false]⟩

theorem valid1 : Valid necklaces1 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro c
  fin_cases c
  · exact ⟨Nat.zero_lt_succ 13, ⟨7, rfl⟩⟩
  · exact ⟨Nat.zero_lt_succ 7, ⟨4, rfl⟩⟩
  · exact ⟨Nat.zero_lt_succ 9, ⟨5, rfl⟩⟩

theorem order0123Range0 : checkRange necklaces1 [0, 1, 2, 3] 0 2 = true := by rfl
theorem order0123Range1 : checkRange necklaces1 [0, 1, 2, 3] 2 2 = true := by rfl
theorem order0123Range2 : checkRange necklaces1 [0, 1, 2, 3] 4 4 = true := by rfl
theorem order0123Range3 : checkRange necklaces1 [0, 1, 2, 3] 8 5 = true := by rfl
theorem order0123Range4 : checkRange necklaces1 [0, 1, 2, 3] 13 7 = true := by rfl
theorem order0123Range5 : checkRange necklaces1 [0, 1, 2, 3] 20 13 = true := by rfl
theorem order0123 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [0, 1, 2, 3] a = true :=
  mergeRanges order0123Range0 order0123Range1 order0123Range2
    order0123Range3 order0123Range4 order0123Range5 a

theorem order0132Range0 : checkRange necklaces1 [0, 1, 3, 2] 0 2 = true := by rfl
theorem order0132Range1 : checkRange necklaces1 [0, 1, 3, 2] 2 2 = true := by rfl
theorem order0132Range2 : checkRange necklaces1 [0, 1, 3, 2] 4 4 = true := by rfl
theorem order0132Range3 : checkRange necklaces1 [0, 1, 3, 2] 8 5 = true := by rfl
theorem order0132Range4 : checkRange necklaces1 [0, 1, 3, 2] 13 7 = true := by rfl
theorem order0132Range5 : checkRange necklaces1 [0, 1, 3, 2] 20 13 = true := by rfl
theorem order0132 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [0, 1, 3, 2] a = true :=
  mergeRanges order0132Range0 order0132Range1 order0132Range2
    order0132Range3 order0132Range4 order0132Range5 a

theorem order0231Range0 : checkRange necklaces1 [0, 2, 3, 1] 0 2 = true := by rfl
theorem order0231Range1 : checkRange necklaces1 [0, 2, 3, 1] 2 2 = true := by rfl
theorem order0231Range2 : checkRange necklaces1 [0, 2, 3, 1] 4 4 = true := by rfl
theorem order0231Range3 : checkRange necklaces1 [0, 2, 3, 1] 8 5 = true := by rfl
theorem order0231Range4 : checkRange necklaces1 [0, 2, 3, 1] 13 7 = true := by rfl
theorem order0231Range5 : checkRange necklaces1 [0, 2, 3, 1] 20 13 = true := by rfl
theorem order0231 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [0, 2, 3, 1] a = true :=
  mergeRanges order0231Range0 order0231Range1 order0231Range2
    order0231Range3 order0231Range4 order0231Range5 a

theorem order0312Range0 : checkRange necklaces1 [0, 3, 1, 2] 0 2 = true := by rfl
theorem order0312Range1 : checkRange necklaces1 [0, 3, 1, 2] 2 2 = true := by rfl
theorem order0312Range2 : checkRange necklaces1 [0, 3, 1, 2] 4 4 = true := by rfl
theorem order0312Range3 : checkRange necklaces1 [0, 3, 1, 2] 8 5 = true := by rfl
theorem order0312Range4 : checkRange necklaces1 [0, 3, 1, 2] 13 7 = true := by rfl
theorem order0312Range5 : checkRange necklaces1 [0, 3, 1, 2] 20 13 = true := by rfl
theorem order0312 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [0, 3, 1, 2] a = true :=
  mergeRanges order0312Range0 order0312Range1 order0312Range2
    order0312Range3 order0312Range4 order0312Range5 a

theorem order1023Range0 : checkRange necklaces1 [1, 0, 2, 3] 0 2 = true := by rfl
theorem order1023Range1 : checkRange necklaces1 [1, 0, 2, 3] 2 2 = true := by rfl
theorem order1023Range2 : checkRange necklaces1 [1, 0, 2, 3] 4 4 = true := by rfl
theorem order1023Range3 : checkRange necklaces1 [1, 0, 2, 3] 8 5 = true := by rfl
theorem order1023Range4 : checkRange necklaces1 [1, 0, 2, 3] 13 7 = true := by rfl
theorem order1023Range5 : checkRange necklaces1 [1, 0, 2, 3] 20 13 = true := by rfl
theorem order1023 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [1, 0, 2, 3] a = true :=
  mergeRanges order1023Range0 order1023Range1 order1023Range2
    order1023Range3 order1023Range4 order1023Range5 a

theorem order1203Range0 : checkRange necklaces1 [1, 2, 0, 3] 0 2 = true := by rfl
theorem order1203Range1 : checkRange necklaces1 [1, 2, 0, 3] 2 2 = true := by rfl
theorem order1203Range2 : checkRange necklaces1 [1, 2, 0, 3] 4 4 = true := by rfl
theorem order1203Range3 : checkRange necklaces1 [1, 2, 0, 3] 8 5 = true := by rfl
theorem order1203Range4 : checkRange necklaces1 [1, 2, 0, 3] 13 7 = true := by rfl
theorem order1203Range5 : checkRange necklaces1 [1, 2, 0, 3] 20 13 = true := by rfl
theorem order1203 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [1, 2, 0, 3] a = true :=
  mergeRanges order1203Range0 order1203Range1 order1203Range2
    order1203Range3 order1203Range4 order1203Range5 a

theorem order1230Range0 : checkRange necklaces1 [1, 2, 3, 0] 0 2 = true := by rfl
theorem order1230Range1 : checkRange necklaces1 [1, 2, 3, 0] 2 2 = true := by rfl
theorem order1230Range2 : checkRange necklaces1 [1, 2, 3, 0] 4 4 = true := by rfl
theorem order1230Range3 : checkRange necklaces1 [1, 2, 3, 0] 8 5 = true := by rfl
theorem order1230Range4 : checkRange necklaces1 [1, 2, 3, 0] 13 7 = true := by rfl
theorem order1230Range5 : checkRange necklaces1 [1, 2, 3, 0] 20 13 = true := by rfl
theorem order1230 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [1, 2, 3, 0] a = true :=
  mergeRanges order1230Range0 order1230Range1 order1230Range2
    order1230Range3 order1230Range4 order1230Range5 a

theorem order2013Range0 : checkRange necklaces1 [2, 0, 1, 3] 0 2 = true := by rfl
theorem order2013Range1 : checkRange necklaces1 [2, 0, 1, 3] 2 2 = true := by rfl
theorem order2013Range2 : checkRange necklaces1 [2, 0, 1, 3] 4 4 = true := by rfl
theorem order2013Range3 : checkRange necklaces1 [2, 0, 1, 3] 8 5 = true := by rfl
theorem order2013Range4 : checkRange necklaces1 [2, 0, 1, 3] 13 7 = true := by rfl
theorem order2013Range5 : checkRange necklaces1 [2, 0, 1, 3] 20 13 = true := by rfl
theorem order2013 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [2, 0, 1, 3] a = true :=
  mergeRanges order2013Range0 order2013Range1 order2013Range2
    order2013Range3 order2013Range4 order2013Range5 a

theorem order2103Range0 : checkRange necklaces1 [2, 1, 0, 3] 0 2 = true := by rfl
theorem order2103Range1 : checkRange necklaces1 [2, 1, 0, 3] 2 2 = true := by rfl
theorem order2103Range2 : checkRange necklaces1 [2, 1, 0, 3] 4 4 = true := by rfl
theorem order2103Range3 : checkRange necklaces1 [2, 1, 0, 3] 8 5 = true := by rfl
theorem order2103Range4 : checkRange necklaces1 [2, 1, 0, 3] 13 7 = true := by rfl
theorem order2103Range5 : checkRange necklaces1 [2, 1, 0, 3] 20 13 = true := by rfl
theorem order2103 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [2, 1, 0, 3] a = true :=
  mergeRanges order2103Range0 order2103Range1 order2103Range2
    order2103Range3 order2103Range4 order2103Range5 a

theorem order2301Range0 : checkRange necklaces1 [2, 3, 0, 1] 0 2 = true := by rfl
theorem order2301Range1 : checkRange necklaces1 [2, 3, 0, 1] 2 2 = true := by rfl
theorem order2301Range2 : checkRange necklaces1 [2, 3, 0, 1] 4 4 = true := by rfl
theorem order2301Range3 : checkRange necklaces1 [2, 3, 0, 1] 8 5 = true := by rfl
theorem order2301Range4 : checkRange necklaces1 [2, 3, 0, 1] 13 7 = true := by rfl
theorem order2301Range5 : checkRange necklaces1 [2, 3, 0, 1] 20 13 = true := by rfl
theorem order2301 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [2, 3, 0, 1] a = true :=
  mergeRanges order2301Range0 order2301Range1 order2301Range2
    order2301Range3 order2301Range4 order2301Range5 a

theorem order2310Range0 : checkRange necklaces1 [2, 3, 1, 0] 0 2 = true := by rfl
theorem order2310Range1 : checkRange necklaces1 [2, 3, 1, 0] 2 2 = true := by rfl
theorem order2310Range2 : checkRange necklaces1 [2, 3, 1, 0] 4 4 = true := by rfl
theorem order2310Range3 : checkRange necklaces1 [2, 3, 1, 0] 8 5 = true := by rfl
theorem order2310Range4 : checkRange necklaces1 [2, 3, 1, 0] 13 7 = true := by rfl
theorem order2310Range5 : checkRange necklaces1 [2, 3, 1, 0] 20 13 = true := by rfl
theorem order2310 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [2, 3, 1, 0] a = true :=
  mergeRanges order2310Range0 order2310Range1 order2310Range2
    order2310Range3 order2310Range4 order2310Range5 a

theorem order3012Range0 : checkRange necklaces1 [3, 0, 1, 2] 0 2 = true := by rfl
theorem order3012Range1 : checkRange necklaces1 [3, 0, 1, 2] 2 2 = true := by rfl
theorem order3012Range2 : checkRange necklaces1 [3, 0, 1, 2] 4 4 = true := by rfl
theorem order3012Range3 : checkRange necklaces1 [3, 0, 1, 2] 8 5 = true := by rfl
theorem order3012Range4 : checkRange necklaces1 [3, 0, 1, 2] 13 7 = true := by rfl
theorem order3012Range5 : checkRange necklaces1 [3, 0, 1, 2] 20 13 = true := by rfl
theorem order3012 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [3, 0, 1, 2] a = true :=
  mergeRanges order3012Range0 order3012Range1 order3012Range2
    order3012Range3 order3012Range4 order3012Range5 a

theorem order3102Range0 : checkRange necklaces1 [3, 1, 0, 2] 0 2 = true := by rfl
theorem order3102Range1 : checkRange necklaces1 [3, 1, 0, 2] 2 2 = true := by rfl
theorem order3102Range2 : checkRange necklaces1 [3, 1, 0, 2] 4 4 = true := by rfl
theorem order3102Range3 : checkRange necklaces1 [3, 1, 0, 2] 8 5 = true := by rfl
theorem order3102Range4 : checkRange necklaces1 [3, 1, 0, 2] 13 7 = true := by rfl
theorem order3102Range5 : checkRange necklaces1 [3, 1, 0, 2] 20 13 = true := by rfl
theorem order3102 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [3, 1, 0, 2] a = true :=
  mergeRanges order3102Range0 order3102Range1 order3102Range2
    order3102Range3 order3102Range4 order3102Range5 a

theorem order3120Range0 : checkRange necklaces1 [3, 1, 2, 0] 0 2 = true := by rfl
theorem order3120Range1 : checkRange necklaces1 [3, 1, 2, 0] 2 2 = true := by rfl
theorem order3120Range2 : checkRange necklaces1 [3, 1, 2, 0] 4 4 = true := by rfl
theorem order3120Range3 : checkRange necklaces1 [3, 1, 2, 0] 8 5 = true := by rfl
theorem order3120Range4 : checkRange necklaces1 [3, 1, 2, 0] 13 7 = true := by rfl
theorem order3120Range5 : checkRange necklaces1 [3, 1, 2, 0] 20 13 = true := by rfl
theorem order3120 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [3, 1, 2, 0] a = true :=
  mergeRanges order3120Range0 order3120Range1 order3120Range2
    order3120Range3 order3120Range4 order3120Range5 a

theorem order3201Range0 : checkRange necklaces1 [3, 2, 0, 1] 0 2 = true := by rfl
theorem order3201Range1 : checkRange necklaces1 [3, 2, 0, 1] 2 2 = true := by rfl
theorem order3201Range2 : checkRange necklaces1 [3, 2, 0, 1] 4 4 = true := by rfl
theorem order3201Range3 : checkRange necklaces1 [3, 2, 0, 1] 8 5 = true := by rfl
theorem order3201Range4 : checkRange necklaces1 [3, 2, 0, 1] 13 7 = true := by rfl
theorem order3201Range5 : checkRange necklaces1 [3, 2, 0, 1] 20 13 = true := by rfl
theorem order3201 (a : Fin 33) : checked necklaces1.top necklaces1.bottom [3, 2, 0, 1] a = true :=
  mergeRanges order3201Range0 order3201Range1 order3201Range2
    order3201Range3 order3201Range4 order3201Range5 a

def necklaces2 : NecklacePair :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2],
   [false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, false,
    false, false, false, false, false, false, false, false, true, true, true, false, true, true, true, true]⟩

theorem valid2 : Valid necklaces2 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro c
  fin_cases c
  · exact ⟨Nat.zero_lt_succ 9, ⟨5, rfl⟩⟩
  · exact ⟨Nat.zero_lt_succ 15, ⟨8, rfl⟩⟩
  · exact ⟨Nat.zero_lt_succ 5, ⟨3, rfl⟩⟩

theorem order0213Range0 : checkRange necklaces2 [0, 2, 1, 3] 0 2 = true := by rfl
theorem order0213Range1 : checkRange necklaces2 [0, 2, 1, 3] 2 2 = true := by rfl
theorem order0213Range2 : checkRange necklaces2 [0, 2, 1, 3] 4 4 = true := by rfl
theorem order0213Range3 : checkRange necklaces2 [0, 2, 1, 3] 8 5 = true := by rfl
theorem order0213Range4 : checkRange necklaces2 [0, 2, 1, 3] 13 7 = true := by rfl
theorem order0213Range5 : checkRange necklaces2 [0, 2, 1, 3] 20 13 = true := by rfl
theorem order0213 (a : Fin 33) : checked necklaces2.top necklaces2.bottom [0, 2, 1, 3] a = true :=
  mergeRanges order0213Range0 order0213Range1 order0213Range2
    order0213Range3 order0213Range4 order0213Range5 a

theorem order1302Range0 : checkRange necklaces2 [1, 3, 0, 2] 0 2 = true := by rfl
theorem order1302Range1 : checkRange necklaces2 [1, 3, 0, 2] 2 2 = true := by rfl
theorem order1302Range2 : checkRange necklaces2 [1, 3, 0, 2] 4 4 = true := by rfl
theorem order1302Range3 : checkRange necklaces2 [1, 3, 0, 2] 8 5 = true := by rfl
theorem order1302Range4 : checkRange necklaces2 [1, 3, 0, 2] 13 7 = true := by rfl
theorem order1302Range5 : checkRange necklaces2 [1, 3, 0, 2] 20 13 = true := by rfl
theorem order1302 (a : Fin 33) : checked necklaces2.top necklaces2.bottom [1, 3, 0, 2] a = true :=
  mergeRanges order1302Range0 order1302Range1 order1302Range2
    order1302Range3 order1302Range4 order1302Range5 a

def necklaces3 : NecklacePair :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
   [false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, false, false, false, false, true, false, false, false, true, false, false, true, false]⟩

theorem valid3 : Valid necklaces3 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro c
  fin_cases c
  · exact ⟨Nat.zero_lt_succ 7, ⟨4, rfl⟩⟩
  · exact ⟨Nat.zero_lt_succ 11, ⟨6, rfl⟩⟩
  · exact ⟨Nat.zero_lt_succ 11, ⟨6, rfl⟩⟩

theorem order0321Range0 : checkRange necklaces3 [0, 3, 2, 1] 0 2 = true := by rfl
theorem order0321Range1 : checkRange necklaces3 [0, 3, 2, 1] 2 2 = true := by rfl
theorem order0321Range2 : checkRange necklaces3 [0, 3, 2, 1] 4 4 = true := by rfl
theorem order0321Range3 : checkRange necklaces3 [0, 3, 2, 1] 8 5 = true := by rfl
theorem order0321Range4 : checkRange necklaces3 [0, 3, 2, 1] 13 7 = true := by rfl
theorem order0321Range5 : checkRange necklaces3 [0, 3, 2, 1] 20 13 = true := by rfl
theorem order0321 (a : Fin 33) : checked necklaces3.top necklaces3.bottom [0, 3, 2, 1] a = true :=
  mergeRanges order0321Range0 order0321Range1 order0321Range2
    order0321Range3 order0321Range4 order0321Range5 a

theorem order1320Range0 : checkRange necklaces3 [1, 3, 2, 0] 0 2 = true := by rfl
theorem order1320Range1 : checkRange necklaces3 [1, 3, 2, 0] 2 2 = true := by rfl
theorem order1320Range2 : checkRange necklaces3 [1, 3, 2, 0] 4 4 = true := by rfl
theorem order1320Range3 : checkRange necklaces3 [1, 3, 2, 0] 8 5 = true := by rfl
theorem order1320Range4 : checkRange necklaces3 [1, 3, 2, 0] 13 7 = true := by rfl
theorem order1320Range5 : checkRange necklaces3 [1, 3, 2, 0] 20 13 = true := by rfl
theorem order1320 (a : Fin 33) : checked necklaces3.top necklaces3.bottom [1, 3, 2, 0] a = true :=
  mergeRanges order1320Range0 order1320Range1 order1320Range2
    order1320Range3 order1320Range4 order1320Range5 a

def necklaces4 : NecklacePair :=
  ⟨[0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 2],
   [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false,
    true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false]⟩

theorem valid4 : Valid necklaces4 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro c
  fin_cases c
  · exact ⟨Nat.zero_lt_succ 9, ⟨5, rfl⟩⟩
  · exact ⟨Nat.zero_lt_succ 11, ⟨6, rfl⟩⟩
  · exact ⟨Nat.zero_lt_succ 9, ⟨5, rfl⟩⟩

theorem order1032Range0 : checkRange necklaces4 [1, 0, 3, 2] 0 2 = true := by rfl
theorem order1032Range1 : checkRange necklaces4 [1, 0, 3, 2] 2 2 = true := by rfl
theorem order1032Range2 : checkRange necklaces4 [1, 0, 3, 2] 4 4 = true := by rfl
theorem order1032Range3 : checkRange necklaces4 [1, 0, 3, 2] 8 5 = true := by rfl
theorem order1032Range4 : checkRange necklaces4 [1, 0, 3, 2] 13 7 = true := by rfl
theorem order1032Range5 : checkRange necklaces4 [1, 0, 3, 2] 20 13 = true := by rfl
theorem order1032 (a : Fin 33) : checked necklaces4.top necklaces4.bottom [1, 0, 3, 2] a = true :=
  mergeRanges order1032Range0 order1032Range1 order1032Range2
    order1032Range3 order1032Range4 order1032Range5 a

theorem order2031Range0 : checkRange necklaces4 [2, 0, 3, 1] 0 2 = true := by rfl
theorem order2031Range1 : checkRange necklaces4 [2, 0, 3, 1] 2 2 = true := by rfl
theorem order2031Range2 : checkRange necklaces4 [2, 0, 3, 1] 4 4 = true := by rfl
theorem order2031Range3 : checkRange necklaces4 [2, 0, 3, 1] 8 5 = true := by rfl
theorem order2031Range4 : checkRange necklaces4 [2, 0, 3, 1] 13 7 = true := by rfl
theorem order2031Range5 : checkRange necklaces4 [2, 0, 3, 1] 20 13 = true := by rfl
theorem order2031 (a : Fin 33) : checked necklaces4.top necklaces4.bottom [2, 0, 3, 1] a = true :=
  mergeRanges order2031Range0 order2031Range1 order2031Range2
    order2031Range3 order2031Range4 order2031Range5 a

def necklaces5 : NecklacePair :=
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1,
    1, 0, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 2, 0, 2, 2],
   [false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false]⟩

theorem valid5 : Valid necklaces5 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro c
  fin_cases c
  · exact ⟨Nat.zero_lt_succ 15, ⟨8, rfl⟩⟩
  · exact ⟨Nat.zero_lt_succ 7, ⟨4, rfl⟩⟩
  · exact ⟨Nat.zero_lt_succ 7, ⟨4, rfl⟩⟩

theorem order3021Range0 : checkRange necklaces5 [3, 0, 2, 1] 0 2 = true := by rfl
theorem order3021Range1 : checkRange necklaces5 [3, 0, 2, 1] 2 2 = true := by rfl
theorem order3021Range2 : checkRange necklaces5 [3, 0, 2, 1] 4 4 = true := by rfl
theorem order3021Range3 : checkRange necklaces5 [3, 0, 2, 1] 8 5 = true := by rfl
theorem order3021Range4 : checkRange necklaces5 [3, 0, 2, 1] 13 7 = true := by rfl
theorem order3021Range5 : checkRange necklaces5 [3, 0, 2, 1] 20 13 = true := by rfl
theorem order3021 (a : Fin 33) : checked necklaces5.top necklaces5.bottom [3, 0, 2, 1] a = true :=
  mergeRanges order3021Range0 order3021Range1 order3021Range2
    order3021Range3 order3021Range4 order3021Range5 a

def necklaces6 : NecklacePair :=
  ⟨[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
   [false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false,
    false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true]⟩

theorem valid6 : Valid necklaces6 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro c
  fin_cases c
  · exact ⟨Nat.zero_lt_succ 5, ⟨3, rfl⟩⟩
  · exact ⟨Nat.zero_lt_succ 15, ⟨8, rfl⟩⟩
  · exact ⟨Nat.zero_lt_succ 9, ⟨5, rfl⟩⟩

theorem order3210Range0 : checkRange necklaces6 [3, 2, 1, 0] 0 2 = true := by rfl
theorem order3210Range1 : checkRange necklaces6 [3, 2, 1, 0] 2 2 = true := by rfl
theorem order3210Range2 : checkRange necklaces6 [3, 2, 1, 0] 4 4 = true := by rfl
theorem order3210Range3 : checkRange necklaces6 [3, 2, 1, 0] 8 5 = true := by rfl
theorem order3210Range4 : checkRange necklaces6 [3, 2, 1, 0] 13 7 = true := by rfl
theorem order3210Range5 : checkRange necklaces6 [3, 2, 1, 0] 20 13 = true := by rfl
theorem order3210 (a : Fin 33) : checked necklaces6.top necklaces6.bottom [3, 2, 1, 0] a = true :=
  mergeRanges order3210Range0 order3210Range1 order3210Range2
    order3210Range3 order3210Range4 order3210Range5 a

def necklaces7 : NecklacePair :=
  ⟨[2, 2, 0, 2, 2, 2, 2, 2, 2, 0, 1, 1, 1, 1, 0, 1,
    1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false,
    true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false]⟩

theorem valid7 : Valid necklaces7 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro c
  fin_cases c
  · exact ⟨Nat.zero_lt_succ 15, ⟨8, rfl⟩⟩
  · exact ⟨Nat.zero_lt_succ 7, ⟨4, rfl⟩⟩
  · exact ⟨Nat.zero_lt_succ 7, ⟨4, rfl⟩⟩

theorem order2130Range0 : checkRange necklaces7 [2, 1, 3, 0] 0 2 = true := by rfl
theorem order2130Range1 : checkRange necklaces7 [2, 1, 3, 0] 2 2 = true := by rfl
theorem order2130Range2 : checkRange necklaces7 [2, 1, 3, 0] 4 4 = true := by rfl
theorem order2130Range3 : checkRange necklaces7 [2, 1, 3, 0] 8 5 = true := by rfl
theorem order2130Range4 : checkRange necklaces7 [2, 1, 3, 0] 13 7 = true := by rfl
theorem order2130Range5 : checkRange necklaces7 [2, 1, 3, 0] 20 13 = true := by rfl
theorem order2130 (a : Fin 33) : checked necklaces7.top necklaces7.bottom [2, 1, 3, 0] a = true :=
  mergeRanges order2130Range0 order2130Range1 order2130Range2
    order2130Range3 order2130Range4 order2130Range5 a

/- The table covers every permutation of four pieces. -/
theorem coverage (order : List (Fin 4))
    (horder : order ∈ ([0, 1, 2, 3] : List (Fin 4)).permutations') :
    ∃ test : NecklacePair, Valid test ∧
      ∀ a : Fin (test.top.length + 1), checked test.top test.bottom order a = true := by
  change order ∈
    [[0, 1, 2, 3], [1, 0, 2, 3], [1, 2, 0, 3], [1, 2, 3, 0], [0, 2, 1, 3], [2, 0, 1, 3],
     [2, 1, 0, 3], [2, 1, 3, 0], [0, 2, 3, 1], [2, 0, 3, 1], [2, 3, 0, 1], [2, 3, 1, 0],
     [0, 1, 3, 2], [1, 0, 3, 2], [1, 3, 0, 2], [1, 3, 2, 0], [0, 3, 1, 2], [3, 0, 1, 2],
     [3, 1, 0, 2], [3, 1, 2, 0], [0, 3, 2, 1], [3, 0, 2, 1], [3, 2, 0, 1], [3, 2, 1, 0]] at horder
  simp only [List.mem_cons, List.not_mem_nil, or_false] at horder
  rcases horder with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨necklaces1, valid1, order0123⟩
  · exact ⟨necklaces1, valid1, order1023⟩
  · exact ⟨necklaces1, valid1, order1203⟩
  · exact ⟨necklaces1, valid1, order1230⟩
  · exact ⟨necklaces2, valid2, order0213⟩
  · exact ⟨necklaces1, valid1, order2013⟩
  · exact ⟨necklaces1, valid1, order2103⟩
  · exact ⟨necklaces7, valid7, order2130⟩
  · exact ⟨necklaces1, valid1, order0231⟩
  · exact ⟨necklaces4, valid4, order2031⟩
  · exact ⟨necklaces1, valid1, order2301⟩
  · exact ⟨necklaces1, valid1, order2310⟩
  · exact ⟨necklaces1, valid1, order0132⟩
  · exact ⟨necklaces4, valid4, order1032⟩
  · exact ⟨necklaces2, valid2, order1302⟩
  · exact ⟨necklaces3, valid3, order1320⟩
  · exact ⟨necklaces1, valid1, order0312⟩
  · exact ⟨necklaces1, valid1, order3012⟩
  · exact ⟨necklaces1, valid1, order3102⟩
  · exact ⟨necklaces1, valid1, order3120⟩
  · exact ⟨necklaces3, valid3, order0321⟩
  · exact ⟨necklaces5, valid5, order3021⟩
  · exact ⟨necklaces1, valid1, order3201⟩
  · exact ⟨necklaces6, valid6, order3210⟩

end Necklace457890

open Necklace457890

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457890.main) := by
  intro h
  have hpossible :
      ∃ perm : Equiv.Perm (Fin 4),
        ∀ (top : List (Fin 3)) (bottom : List Bool),
          top.length = 32 → bottom.length = 32 →
          (∀ c : Fin 3, 0 < top.count c ∧ Even (top.count c)) →
          bottom.count true = bottom.count false →
          ∃ p : Fin 4 → List (Fin 3),
            (List.ofFn p).flatten = top ∧
            balanced (List.ofFn (p ∘ perm)).flatten bottom :=
    h 32 3 (by omega) (by omega)
  obtain ⟨perm, hperm⟩ := hpossible
  have horder : List.ofFn perm ∈ ([0, 1, 2, 3] : List (Fin 4)).permutations' := by
    apply List.mem_permutations'.mpr
    change (List.ofFn (id ∘ perm)).Perm (List.ofFn (id : Fin 4 → Fin 4))
    exact perm.ofFn_comp_perm id
  obtain ⟨test, ⟨htop, hbottom, hcolors, hblackWhite⟩, cert⟩ :=
    coverage (List.ofFn perm) horder
  obtain ⟨p, hp, hb⟩ := hperm test.top test.bottom htop hbottom hcolors hblackWhite
  exact checked_sound test.top test.bottom (List.ofFn perm) perm rfl cert p hp hb
