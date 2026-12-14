import OMAStatements.S_mo_182052

-- Problem: What is the minimal girth of a two-generator cayley graph for Alt(n) in which the girth relator is not a proper power?
-- Upstream: formal-conjectures statements/mo-182052.lean:0 (declaration OMA.S_mo_182052.main)
-- Credit: @elisemory

namespace OMA.P_mo_182052

open OMA.S_mo_182052

/-! ### Part 1: Lower bound `6 ≤ girth g` for admissible pairs on `Alt(n)` (`n ≥ 5`) -/

section LowerBound

private lemma len_mk_le (L : List (Fin 2 × Bool)) : len (FreeGroup.mk L) ≤ L.length := by
  unfold len
  rw [FreeGroup.toWord_mk]
  exact FreeGroup.Red.length_le FreeGroup.reduce.red

private lemma len_inv (w : FreeGroup (Fin 2)) : len w⁻¹ = len w := by
  unfold len
  rw [FreeGroup.toWord_inv]
  simp [FreeGroup.invRev]

private lemma len_pos_of_ne_one {w : FreeGroup (Fin 2)} (hw : w ≠ 1) : 1 ≤ len w := by
  unfold len
  cases h : w.toWord with
  | nil => exact absurd (FreeGroup.toWord_eq_nil_iff.mp h) hw
  | cons _ _ => simp

private lemma len_of_pow_le (a : Fin 2) (k : ℕ) : len ((FreeGroup.of a) ^ k) ≤ k := by
  have h : (FreeGroup.of a) ^ k = FreeGroup.mk (List.replicate k (a, true)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', ih, List.replicate_succ]
      rfl
  rw [h]
  calc len (FreeGroup.mk (List.replicate k (a, true)))
      ≤ (List.replicate k (a, true)).length := len_mk_le _
    _ = k := List.length_replicate

private lemma pow_of_ne_one (a : Fin 2) {k : ℕ} (hk : 1 ≤ k) : (FreeGroup.of a) ^ k ≠ 1 := by
  intro h
  have hsum : FreeGroup.lift (fun _ : Fin 2 => Multiplicative.ofAdd (1 : ℤ))
      ((FreeGroup.of a) ^ k) = 1 := by
    rw [h, map_one]
  rw [map_pow, FreeGroup.lift_apply_of] at hsum
  have h0 : (k : ℤ) = 0 := by
    have := congrArg Multiplicative.toAdd hsum
    simpa [toAdd_pow] using this
  omega

private lemma girth_exists_relator {n : ℕ} (g : Fin 2 → alternatingGroup (Fin n)) :
    ∃ w : FreeGroup (Fin 2), IsGirthRelator g w := by
  have hne : {k | ∃ w, IsRelator g w ∧ len w = k}.Nonempty := by
    let d := orderOf (g 0)
    have hd : 1 ≤ d := Nat.succ_le_of_lt (orderOf_pos (g 0))
    refine ⟨len ((FreeGroup.of 0) ^ d), (FreeGroup.of 0) ^ d, ⟨pow_of_ne_one 0 hd, ?_⟩, rfl⟩
    rw [ev, map_pow, FreeGroup.lift_apply_of]
    exact pow_orderOf_eq_one (g 0)
  exact Nat.sInf_mem hne

private lemma girth_le_of_relator {n : ℕ} {g : Fin 2 → alternatingGroup (Fin n)}
    {w : FreeGroup (Fin 2)} (hw : IsRelator g w) : girth g ≤ len w :=
  Nat.sInf_le ⟨w, hw, rfl⟩

/-- A word list is cyclically reduced if it is reduced and its first and last letters do not cancel. -/
private def IsCycRed (L : List (Fin 2 × Bool)) : Prop :=
  FreeGroup.IsReduced L ∧
    match L, L.reverse with
    | (a, b) :: _, (c, d) :: _ => ¬ (a = c ∧ b = !d)
    | _, _ => True

private lemma isCycRed_of_girthRelator {n : ℕ} {g : Fin 2 → alternatingGroup (Fin n)}
    {w : FreeGroup (Fin 2)} (hw : IsGirthRelator g w) : IsCycRed w.toWord := by
  refine ⟨FreeGroup.isReduced_toWord, ?_⟩
  cases h : w.toWord with
  | nil => trivial
  | cons hd tl =>
    cases hr : (hd :: tl).reverse with
    | nil => simp at hr
    | cons lst rtl =>
      rcases hd with ⟨a, b⟩
      rcases lst with ⟨c, d⟩
      rintro ⟨rfl, rfl⟩
      have hlen2 : 2 ≤ (FreeGroup.toWord w).length := by
        rw [h]
        cases tl with
        | nil =>
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons.injEq,
            Prod.mk.injEq] at hr
          have : d = !d := hr.1.2.symm
          cases d <;> simp at this
        | cons _ _ => simp
      have hmid_eq : (a, !d) :: tl = (a, !d) :: (tl.dropLast ++ [(a, d)]) := by
        congr 1
        have htl_ne : tl ≠ [] := by
          intro hnil; rw [h, hnil] at hlen2; simp at hlen2
        have hlast : tl.getLast htl_ne = (a, d) := by
          have hrev : tl.reverse ++ [(a, !d)] = (a, d) :: rtl := by simpa using hr
          have h1 : tl.reverse.head? = some (a, d) := by
            cases ht : tl.reverse with
            | nil => exact absurd (List.reverse_eq_nil_iff.mp ht) htl_ne
            | cons x xs => rw [ht] at hrev; simpa using congrArg List.head? hrev
          rw [← List.getLast?_eq_head?_reverse, List.getLast?_eq_some_getLast htl_ne] at h1
          exact Option.some.inj h1
        exact (List.dropLast_append_getLast htl_ne).symm.trans (by rw [hlast])
      let mid := tl.dropLast
      let x := FreeGroup.mk [(a, !d)]
      let u := FreeGroup.mk mid
      have hx_inv : x⁻¹ = FreeGroup.mk [(a, d)] := by
        show (FreeGroup.mk [(a, !d)])⁻¹ = FreeGroup.mk [(a, d)]
        change FreeGroup.mk (FreeGroup.invRev [(a, !d)]) = FreeGroup.mk [(a, d)]
        simp [FreeGroup.invRev]
      have hw_eq : w = x * u * x⁻¹ := by
        rw [← FreeGroup.mk_toWord (x := w), h, hmid_eq, hx_inv]
        change FreeGroup.mk ([(a, !d)] ++ mid ++ [(a, d)]) =
          FreeGroup.mk [(a, !d)] * FreeGroup.mk mid * FreeGroup.mk [(a, d)]
        rfl
      have hu_eq : u = x⁻¹ * w * x := by
        rw [hw_eq]; group
      have hu_ne : u ≠ 1 := by
        intro hu1
        apply hw.1.1
        rw [hw_eq, hu1, mul_one, mul_inv_cancel]
      have hu_ev : ev g u = 1 := by
        rw [hu_eq, map_mul, map_mul, map_inv, hw.1.2, mul_one, inv_mul_cancel]
      have hle : girth g ≤ len u := girth_le_of_relator ⟨hu_ne, hu_ev⟩
      have hlt : len u < girth g := by
        calc len u ≤ mid.length := len_mk_le mid
          _ = tl.length - 1 := List.length_dropLast
          _ < (FreeGroup.toWord w).length := by rw [h]; simp
          _ = girth g := hw.2
      omega

private lemma not_isPowList_of_not_properPower {w : FreeGroup (Fin 2)} (hn : ¬ IsProperPower w)
    (k : ℕ) (hk : 2 ≤ k) (M : List (Fin 2 × Bool)) : w.toWord ≠ (List.replicate k M).flatten := by
  intro heq
  apply hn
  refine ⟨FreeGroup.mk M, k, hk, ?_⟩
  rw [← FreeGroup.mk_toWord (x := w), heq]
  clear heq hn hk w
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, pow_succ', ← ih]
    rfl

/-- Encode letters of `Fin 2 × Bool` as `Fin 4` (`0=a, 1=A, 2=b, 3=B`). -/
private def encLetter : Fin 2 × Bool → Fin 4
  | (⟨0, _⟩, true)  => 0
  | (⟨0, _⟩, false) => 1
  | (⟨1, _⟩, true)  => 2
  | (⟨1, _⟩, false) => 3

private def decLetter : Fin 4 → Fin 2 × Bool
  | 0 => (0, true)
  | 1 => (0, false)
  | 2 => (1, true)
  | 3 => (1, false)

private lemma decLetter_encLetter (x : Fin 2 × Bool) : decLetter (encLetter x) = x := by
  rcases x with ⟨⟨i, hi⟩, b⟩
  interval_cases i <;> cases b <;> rfl

/-- Generator-pair symmetries: optional swap of `a, b`, inversion of `a`, inversion of `b`. -/
private def symLetter (sw fa fb : Bool) (x : Fin 2 × Bool) : Fin 2 × Bool :=
  let a' : Fin 2 := if sw then ⟨1 - x.1.val, by omega⟩ else x.1
  let fl : Bool := if x.1 = 0 then fa else fb
  (a', xor x.2 fl)

private def evalList {G : Type*} [Group G] (x y : G) (L : List (Fin 2 × Bool)) : G :=
  (L.map fun p =>
    let base := if p.1 = 0 then x else y
    if p.2 then base else base⁻¹).prod

private lemma ev_mk_eq_evalList {n : ℕ} (g : Fin 2 → alternatingGroup (Fin n))
    (L : List (Fin 2 × Bool)) :
    ev g (FreeGroup.mk L) = evalList (g 0) (g 1) L := by
  unfold ev evalList
  rw [FreeGroup.lift_mk]
  congr 1
  apply List.map_congr_left
  intro ⟨⟨i, hi⟩, b⟩ _
  interval_cases i <;> cases b <;> rfl

private lemma evalList_append {G : Type*} [Group G] (x y : G) (L₁ L₂ : List (Fin 2 × Bool)) :
    evalList x y (L₁ ++ L₂) = evalList x y L₁ * evalList x y L₂ := by
  simp [evalList]

private lemma evalList_invRev {G : Type*} [Group G] (x y : G) (L : List (Fin 2 × Bool)) :
    evalList x y (FreeGroup.invRev L) = (evalList x y L)⁻¹ := by
  induction L with
  | nil => simp [evalList, FreeGroup.invRev]
  | cons hd tl ih =>
    have hinv : FreeGroup.invRev (hd :: tl) = FreeGroup.invRev tl ++ [(hd.1, !hd.2)] := by
      simp [FreeGroup.invRev]
    rw [hinv, evalList_append, ih]
    rcases hd with ⟨⟨i, hi⟩, b⟩
    interval_cases i <;> cases b <;> simp [evalList]

private lemma evalList_sym {G : Type*} [Group G] (sw fa fb : Bool) (x y : G)
    (L : List (Fin 2 × Bool)) :
    let x0 := if fa then x⁻¹ else x
    let y0 := if fb then y⁻¹ else y
    let x' := if sw then y0 else x0
    let y' := if sw then x0 else y0
    evalList x' y' (L.map (symLetter sw fa fb)) = evalList x y L := by
  intro x0 y0 x' y'
  simp only [evalList, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ⟨⟨i, hi⟩, b⟩ _
  interval_cases i <;> cases sw <;> cases fa <;> cases fb <;> cases b <;>
    simp [symLetter, x', y', x0, y0]

private lemma evalList_rotate_eq_one {G : Type*} [Group G] (x y : G)
    (L : List (Fin 2 × Bool)) (r : ℕ) (h : evalList x y L = 1) :
    evalList x y (L.rotate r) = 1 := by
  have h1 : ∀ M : List (Fin 2 × Bool), evalList x y M = 1 → evalList x y (M.rotate 1) = 1 := by
    intro M hM
    cases M with
    | nil => simp [evalList]
    | cons hd tl =>
      have hrot : (hd :: tl).rotate 1 = tl ++ [hd] := by simp [List.rotate_cons_succ]
      rw [hrot, evalList_append]
      have hM' : evalList x y [hd] * evalList x y tl = 1 := by
        simpa [evalList] using hM
      exact mul_eq_one_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right hM')
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [← List.rotate_rotate]
    exact h1 _ ih

/-- Decidable check on `Fin 4` word lists matching `IsCycRed` and `¬ isPowList`. -/
private def inv4 (c : Fin 4) : Fin 4 :=
  match c with
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2

private def isRed4 : List (Fin 4) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (b != inv4 a) && isRed4 (b :: rest)

private def isCycRed4 (L : List (Fin 4)) : Bool :=
  isRed4 L &&
    match L, L.reverse with
    | a :: _, b :: _ => b != inv4 a
    | _, _ => true

private def isPow4 (L : List (Fin 4)) : Bool :=
  let n := L.length
  (List.range n).any fun d =>
    d ≥ 1 && n % d == 0 && n / d ≥ 2 &&
      L == (List.replicate (n / d) (L.take d)).flatten

private def swap4 : Fin 4 → Fin 4
  | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1

private def sym4 (sw fa fb : Bool) (c : Fin 4) : Fin 4 :=
  let c1 : Fin 4 := match c with
    | 0 => if fa then 1 else 0
    | 1 => if fa then 0 else 1
    | 2 => if fb then 3 else 2
    | 3 => if fb then 2 else 3
  if sw then swap4 c1 else c1

private lemma sym4_encLetter (sw fa fb : Bool) (p : Fin 2 × Bool) :
    sym4 sw fa fb (encLetter p) = encLetter (symLetter sw fa fb p) := by
  rcases p with ⟨⟨i, hi⟩, b⟩
  interval_cases i <;> cases sw <;> cases fa <;> cases fb <;> cases b <;> rfl

private def invRev4 (L : List (Fin 4)) : List (Fin 4) :=
  L.reverse.map inv4

/-- The 13 canonical non-proper-power cyclically reduced words of lengths 1..5 in `Fin 4`. -/
private def canon13 : List (List (Fin 4)) :=
  [ [0],
    [0, 2],
    [0, 0, 2],
    [0, 0, 0, 2],
    [0, 0, 2, 2],
    [0, 2, 0, 3],
    [0, 2, 1, 3],
    [0, 0, 0, 0, 2],
    [0, 0, 0, 2, 2],
    [0, 0, 2, 0, 2],
    [0, 0, 2, 0, 3],
    [0, 0, 2, 1, 2],
    [0, 0, 2, 1, 3] ]

private def hitsCanon (L : List (Fin 4)) : Bool :=
  [false, true].any fun sw =>
  [false, true].any fun fa =>
  [false, true].any fun fb =>
  [false, true].any fun rev =>
  (List.range L.length).any fun r =>
    let L1 := L.map (sym4 sw fa fb)
    let L2 := if rev then invRev4 L1 else L1
    let L3 := L2.rotate r
    canon13.contains L3

private lemma hitsCanon_len1 : ∀ a : Fin 4,
    isCycRed4 [a] = true → isPow4 [a] = false → hitsCanon [a] = true := by decide

private lemma hitsCanon_len2 : ∀ a b : Fin 4,
    isCycRed4 [a, b] = true → isPow4 [a, b] = false → hitsCanon [a, b] = true := by decide

private lemma hitsCanon_len3 : ∀ a b c : Fin 4,
    isCycRed4 [a, b, c] = true → isPow4 [a, b, c] = false → hitsCanon [a, b, c] = true := by decide

private lemma hitsCanon_len4 : ∀ a b c d : Fin 4,
    isCycRed4 [a, b, c, d] = true → isPow4 [a, b, c, d] = false →
    hitsCanon [a, b, c, d] = true := by decide

private def allFin4 (f : Fin 4 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3

private lemma of_allFin4 {f : Fin 4 → Bool} (h : allFin4 f = true) (x : Fin 4) : f x = true := by
  fin_cases x <;> simp_all [allFin4]

private def checkCanon5 (a b : Fin 4) : Bool :=
  allFin4 fun c => allFin4 fun d => allFin4 fun e =>
    !(isCycRed4 [a, b, c, d, e] && !isPow4 [a, b, c, d, e]) || hitsCanon [a, b, c, d, e]

private lemma checkCanon5_0 : allFin4 (checkCanon5 0) = true := by decide
private lemma checkCanon5_1 : allFin4 (checkCanon5 1) = true := by decide
private lemma checkCanon5_2 : allFin4 (checkCanon5 2) = true := by decide
private lemma checkCanon5_3 : allFin4 (checkCanon5 3) = true := by decide

private lemma hitsCanon_len5 : ∀ a b c d e : Fin 4,
    isCycRed4 [a, b, c, d, e] = true → isPow4 [a, b, c, d, e] = false →
    hitsCanon [a, b, c, d, e] = true := by
  intro a b c d e hcr hnp
  have hab : checkCanon5 a b = true := by
    fin_cases a
    · exact of_allFin4 checkCanon5_0 b
    · exact of_allFin4 checkCanon5_1 b
    · exact of_allFin4 checkCanon5_2 b
    · exact of_allFin4 checkCanon5_3 b
  have h1 := of_allFin4 (of_allFin4 (of_allFin4 hab c) d) e
  simp_all

private lemma isRed4_of_isReduced (L : List (Fin 2 × Bool)) (h : FreeGroup.IsReduced L) :
    isRed4 (L.map encLetter) = true := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons, isRed4, Bool.and_eq_true]
      rw [FreeGroup.IsReduced, List.isChain_cons_cons] at h
      refine ⟨?_, ih h.2⟩
      rcases x with ⟨⟨ix, hix⟩, bx⟩
      rcases y with ⟨⟨iy, hiy⟩, by_⟩
      have hne := h.1
      interval_cases ix <;> interval_cases iy <;> cases bx <;> cases by_ <;>
        simp_all [encLetter, inv4]

private lemma isCycRed4_of_isCycRed (L : List (Fin 2 × Bool)) (h : IsCycRed L) :
    isCycRed4 (L.map encLetter) = true := by
  unfold isCycRed4
  rw [isRed4_of_isReduced L h.1, Bool.true_and]
  have h2 := h.2
  cases L with
  | nil => rfl
  | cons x xs =>
    rw [← List.map_reverse, List.map_cons]
    cases hr : (x :: xs).reverse with
    | nil => simp at hr
    | cons y ys =>
      rw [hr] at h2
      rcases x with ⟨⟨ix, hix⟩, bx⟩
      rcases y with ⟨⟨iy, hiy⟩, by_⟩
      interval_cases ix <;> interval_cases iy <;> cases bx <;> cases by_ <;>
        simp_all [encLetter, inv4]

private lemma isPow4_false_of_not_properPower {w : FreeGroup (Fin 2)} (hn : ¬ IsProperPower w) :
    isPow4 (w.toWord.map encLetter) = false := by
  by_contra h
  simp only [Bool.not_eq_false, isPow4, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨d, _, ⟨⟨⟨_, _⟩, hk⟩, heq⟩⟩
  have hlen : (w.toWord.map encLetter).length = w.toWord.length := List.length_map _
  rw [hlen] at heq hk
  have hinj : Function.Injective encLetter := by
    intro x y hxy
    have := congrArg decLetter hxy
    rwa [decLetter_encLetter, decLetter_encLetter] at this
  have hmap : w.toWord.map encLetter =
      ((List.replicate (w.toWord.length / d) (w.toWord.take d)).flatten).map encLetter := by
    rw [heq, List.map_flatten, List.map_replicate, List.map_take]
  have heq' : w.toWord = (List.replicate (w.toWord.length / d) (w.toWord.take d)).flatten :=
    List.map_injective_iff.mpr hinj hmap
  exact not_isPowList_of_not_properPower hn (w.toWord.length / d) hk (w.toWord.take d) heq'

private lemma alt_not_commutative {n : ℕ} (hn : 5 ≤ n) :
    ∃ x y : alternatingGroup (Fin n), x * y ≠ y * x := by
  let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩
  let a2 : Fin n := ⟨2, by omega⟩
  let a3 : Fin n := ⟨3, by omega⟩
  have h01 : a0 ≠ a1 := by simp [a0, a1]
  have h02 : a0 ≠ a2 := by simp [a0, a2]
  have h12 : a1 ≠ a2 := by simp [a1, a2]
  have h03 : a0 ≠ a3 := by simp [a0, a3]
  have h13 : a1 ≠ a3 := by simp [a1, a3]
  have h23 : a2 ≠ a3 := by simp [a2, a3]
  let σ : Equiv.Perm (Fin n) := Equiv.swap a0 a2 * Equiv.swap a0 a1
  let τ : Equiv.Perm (Fin n) := Equiv.swap a0 a3 * Equiv.swap a0 a1
  have hσ : σ ∈ alternatingGroup (Fin n) :=
    (Equiv.Perm.isThreeCycle_swap_mul_swap_same h02 h01 h12.symm).mem_alternatingGroup
  have hτ : τ ∈ alternatingGroup (Fin n) :=
    (Equiv.Perm.isThreeCycle_swap_mul_swap_same h03 h01 h13.symm).mem_alternatingGroup
  refine ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩, ?_⟩
  intro heq
  have hval := congrArg (fun p : alternatingGroup (Fin n) => (p : Equiv.Perm (Fin n)) a0) heq
  change (σ * τ) a0 = (τ * σ) a0 at hval
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ, τ,
    Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne h01.symm h12,
    Equiv.swap_apply_of_ne_of_ne h01.symm h13] at hval
  exact h23 hval

private lemma simple_nonabelian_not_cyclic {G : Type*} [Group G]
    (hnc : ∃ u v : G, u * v ≠ v * u) (x : G) (h : Subgroup.closure {x} = ⊤) : False := by
  rcases hnc with ⟨u, v, huv⟩
  have hu : u ∈ Subgroup.closure {x} := by rw [h]; trivial
  have hv : v ∈ Subgroup.closure {x} := by rw [h]; trivial
  rw [Subgroup.mem_closure_singleton] at hu hv
  rcases hu with ⟨k, rfl⟩
  rcases hv with ⟨l, rfl⟩
  exact huv (by rw [← zpow_add, add_comm, zpow_add])

private lemma simple_nonabelian_center_eq_bot {G : Type*} [Group G] [IsSimpleGroup G]
    (hnc : ∃ u v : G, u * v ≠ v * u) : Subgroup.center G = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with h | h
  · exact h
  · exfalso
    rcases hnc with ⟨u, v, huv⟩
    have hu : u ∈ Subgroup.center G := by rw [h]; trivial
    exact huv (Subgroup.mem_center_iff.mp hu v).symm

private lemma simple_nonabelian_no_normal_cyclic {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ∃ u v : G, u * v ≠ v * u) (x y : G)
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hconj : y * x * y⁻¹ ∈ Subgroup.closure {x}) : False := by
  let S : Subgroup G := Subgroup.closure {x}
  have hconj_S : ∀ s ∈ S, y * s * y⁻¹ ∈ S := by
    intro s hs
    rw [Subgroup.mem_closure_singleton] at hs
    rcases hs with ⟨k, rfl⟩
    have : y * x ^ k * y⁻¹ = (y * x * y⁻¹) ^ k := by rw [conj_zpow]
    rw [this]
    exact S.zpow_mem hconj k
  let f : S → S := fun s => ⟨y * s.1 * y⁻¹, hconj_S s.1 s.2⟩
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ heq
    apply Subtype.ext
    have h1 : y * s₁.1 * y⁻¹ = y * s₂.1 * y⁻¹ := congrArg Subtype.val heq
    exact mul_left_cancel (mul_right_cancel h1)
  have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
  have hconj_inv : ∀ s ∈ S, y⁻¹ * s * y ∈ S := by
    intro s hs
    rcases hf_surj ⟨s, hs⟩ with ⟨t, ht⟩
    have ht1 : y * t.1 * y⁻¹ = s := congrArg Subtype.val ht
    have ht2 : y⁻¹ * s * y = t.1 := by rw [← ht1]; group
    rw [ht2]; exact t.2
  have hnorm : S.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff]
    rw [← top_le_iff, ← hgen, Subgroup.closure_le]
    intro g hg
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    rcases hg with hgx | hgy
    · rw [hgx]
      intro s
      have hxS : x ∈ S := Subgroup.subset_closure rfl
      constructor <;> intro hs
      · exact S.mul_mem (S.mul_mem hxS hs) (S.inv_mem hxS)
      · have : x⁻¹ * (x * s * x⁻¹) * x = s := by group
        rw [← this]
        exact S.mul_mem (S.mul_mem (S.inv_mem hxS) hs) hxS
    · rw [hgy]
      intro s
      constructor <;> intro hs
      · exact hconj_S _ hs
      · have : y⁻¹ * (y * s * y⁻¹) * y = s := by group
        rw [← this]
        exact hconj_inv _ hs
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal S hnorm with hbot | htop
  · have hx1 : x = 1 := by
      have : x ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.subset_closure rfl
      exact Subgroup.mem_bot.mp this
    have hy : Subgroup.closure ({y} : Set G) = ⊤ := by
      rw [← hgen, hx1]
      apply le_antisymm
      · exact Subgroup.closure_mono (by intro z hz; simp_all)
      · rw [Subgroup.closure_le]
        intro z hz
        rcases hz with rfl | rfl
        · exact Subgroup.one_mem _
        · exact Subgroup.subset_closure rfl
    exact simple_nonabelian_not_cyclic hnc y hy
  · exact simple_nonabelian_not_cyclic hnc x htop

private lemma closure_pair_sym {G : Type*} [Group G] (sw fa fb : Bool) (x y : G)
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤) :
    let x0 := if fa then x⁻¹ else x
    let y0 := if fb then y⁻¹ else y
    let x' := if sw then y0 else x0
    let y' := if sw then x0 else y0
    Subgroup.closure ({x', y'} : Set G) = ⊤ := by
  intro x0 y0 x' y'
  rw [← top_le_iff, ← hgen, Subgroup.closure_le]
  have hx' : x' ∈ Subgroup.closure ({x', y'} : Set G) := Subgroup.subset_closure (by simp)
  have hy' : y' ∈ Subgroup.closure ({x', y'} : Set G) := Subgroup.subset_closure (by simp)
  have hx0 : x0 ∈ Subgroup.closure ({x', y'} : Set G) := by
    cases sw <;> simpa [x', y']
  have hy0 : y0 ∈ Subgroup.closure ({x', y'} : Set G) := by
    cases sw <;> simpa [x', y']
  have hx : x ∈ Subgroup.closure ({x', y'} : Set G) := by
    cases fa
    · simpa [x0] using hx0
    · simpa [x0] using (Subgroup.closure ({x', y'} : Set G)).inv_mem hx0
  have hy : y ∈ Subgroup.closure ({x', y'} : Set G) := by
    cases fb
    · simpa [y0] using hy0
    · simpa [y0] using (Subgroup.closure ({x', y'} : Set G)).inv_mem hy0
  intro z hz
  rcases hz with rfl | rfl <;> assumption

private lemma girth_ge_six_of_admissible {n : ℕ} (hn : 5 ≤ n)
    (g : Fin 2 → alternatingGroup (Fin n)) (hadm : Admissible g) : 6 ≤ girth g := by
  have : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; exact hn)
  have hnc := alt_not_commutative hn
  rcases girth_exists_relator g with ⟨w, hw⟩
  have hcyc := isCycRed_of_girthRelator hw
  have hnpow := hadm.2 w hw
  have hlen_pos : 1 ≤ len w := len_pos_of_ne_one hw.1.1
  by_contra hlt
  push Not at hlt
  have hle5 : w.toWord.length ≤ 5 := by
    have hwg : len w = girth g := hw.2
    have : len w ≤ 5 := by omega
    exact this
  let L4 := w.toWord.map encLetter
  have hL4_len : L4.length = w.toWord.length := List.length_map _
  have hL4_cr : isCycRed4 L4 = true := isCycRed4_of_isCycRed w.toWord hcyc
  have hL4_np : isPow4 L4 = false := isPow4_false_of_not_properPower hnpow
  have hhit : hitsCanon L4 = true := by
    rcases hL4 : L4 with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, rest⟩⟩⟩⟩⟩
    · rw [hL4] at hL4_len; simp at hL4_len; change 1 ≤ w.toWord.length at hlen_pos; omega
    · rw [hL4] at hL4_cr hL4_np; exact hitsCanon_len1 c1 hL4_cr hL4_np
    · rw [hL4] at hL4_cr hL4_np; exact hitsCanon_len2 c1 c2 hL4_cr hL4_np
    · rw [hL4] at hL4_cr hL4_np; exact hitsCanon_len3 c1 c2 c3 hL4_cr hL4_np
    · rw [hL4] at hL4_cr hL4_np; exact hitsCanon_len4 c1 c2 c3 c4 hL4_cr hL4_np
    · cases rest with
      | nil => rw [hL4] at hL4_cr hL4_np; exact hitsCanon_len5 c1 c2 c3 c4 c5 hL4_cr hL4_np
      | cons _ _ => rw [hL4] at hL4_len; simp at hL4_len; omega
  simp only [hitsCanon, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_range, List.contains_eq_mem, decide_eq_true_eq] at hhit
  rcases hhit with ⟨sw, _, fb_ex⟩
  rcases fb_ex with ⟨fa, _, rest1⟩
  rcases rest1 with ⟨fb, _, rest2⟩
  rcases rest2 with ⟨rev, _, r, _, hmem⟩
  -- Build transformed generators x', y' generating alternatingGroup (Fin n)
  let x0 := if fa then (g 0)⁻¹ else g 0
  let y0 := if fb then (g 1)⁻¹ else g 1
  let x' := if sw then y0 else x0
  let y' := if sw then x0 else y0
  have hgen0 : Subgroup.closure ({g 0, g 1} : Set (alternatingGroup (Fin n))) = ⊤ := by
    have hrg : Set.range g = {g 0, g 1} := by
      ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨i, hi⟩, rfl⟩; interval_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [← hrg]; exact hadm.1
  have hgen' : Subgroup.closure ({x', y'} : Set (alternatingGroup (Fin n))) = ⊤ :=
    closure_pair_sym sw fa fb (g 0) (g 1) hgen0
  have hev0 : evalList (g 0) (g 1) w.toWord = 1 := by
    rw [← ev_mk_eq_evalList, FreeGroup.mk_toWord]
    exact hw.1.2
  have hev1 : evalList x' y' (w.toWord.map (symLetter sw fa fb)) = 1 := by
    rw [evalList_sym sw fa fb (g 0) (g 1) w.toWord, hev0]
  let L1 := w.toWord.map (symLetter sw fa fb)
  let L2 := if rev then FreeGroup.invRev L1 else L1
  have hev2 : evalList x' y' L2 = 1 := by
    cases rev
    · exact hev1
    · simp only [L2, ↓reduceIte, evalList_invRev]
      rw [hev1, inv_one]
  have hev3 : evalList x' y' (L2.rotate r) = 1 :=
    evalList_rotate_eq_one x' y' L2 r hev2
  -- Show (L2.rotate r).map encLetter equals the canonical Fin 4 word in canon13
  have hmap1 : L4.map (sym4 sw fa fb) = L1.map encLetter := by
    simp only [L4, L1, List.map_map]
    congr 1; funext p; exact sym4_encLetter sw fa fb p
  have hinv_enc : ∀ p : Fin 2 × Bool, inv4 (encLetter p) = encLetter (p.1, !p.2) := by
    intro ⟨⟨i, hi⟩, b⟩; interval_cases i <;> cases b <;> rfl
  have hmap2 : (if rev then invRev4 (L4.map (sym4 sw fa fb)) else L4.map (sym4 sw fa fb)) =
      L2.map encLetter := by
    rw [hmap1]
    cases rev
    · rfl
    · simp only [L2, ↓reduceIte, invRev4, FreeGroup.invRev, List.map_reverse, List.map_map]
      congr 1; apply List.map_congr_left; intro p _; exact hinv_enc p
  have hmap3 : (if rev then invRev4 (L4.map (sym4 sw fa fb)) else L4.map (sym4 sw fa fb)).rotate r =
      (L2.rotate r).map encLetter := by
    rw [hmap2, List.map_rotate]
  rw [hmap3] at hmem
  have hlen3 : (L2.rotate r).length = girth g := by
    rw [List.length_rotate]
    have hL2 : L2.length = w.toWord.length := by
      cases rev
      · simp [L2, L1]
      · simp [L2, L1, FreeGroup.invRev]
    rw [hL2]; exact hw.2
  have hdec : ∀ C : List (Fin 4), (L2.rotate r).map encLetter = C →
      L2.rotate r = C.map decLetter := by
    intro C hC
    rw [← hC, List.map_map]
    have : (decLetter ∘ encLetter) = id := funext decLetter_encLetter
    rw [this, List.map_id]
  -- Helper: if x'^k = 1 with 1 ≤ k < girth g, contradiction with minimality of girth g
  have hpow_contra : ∀ k : ℕ, 1 ≤ k → k < girth g → x' ^ k = 1 → False := by
    intro k hk1 hklt hxk
    have hgk : (g (if sw then 1 else 0)) ^ k = 1 := by
      cases sw
      · cases fa
        · simpa [x', x0] using hxk
        · have : ((g 0) ^ k)⁻¹ = 1 := by simpa [x', x0, inv_pow] using hxk
          exact inv_eq_one.mp this
      · cases fb
        · simpa [x', y0] using hxk
        · have : ((g 1) ^ k)⁻¹ = 1 := by simpa [x', y0, inv_pow] using hxk
          exact inv_eq_one.mp this
    let aIdx : Fin 2 := if sw then 1 else 0
    have hrel : IsRelator g ((FreeGroup.of aIdx) ^ k) := by
      refine ⟨pow_of_ne_one aIdx hk1, ?_⟩
      rw [ev, map_pow, FreeGroup.lift_apply_of]; exact hgk
    have hle := girth_le_of_relator hrel
    have hlen := len_of_pow_le aIdx k
    omega
  -- Helper: if x'^k commutes with y' and 1 ≤ k < girth g, contradiction
  have hcent_contra : ∀ k : ℕ, 1 ≤ k → k < girth g → x' ^ k * y' = y' * x' ^ k → False := by
    intro k hk1 hklt hcomm
    have hmemC : x' ^ k ∈ Subgroup.center (alternatingGroup (Fin n)) := by
      rw [Subgroup.mem_center_iff]
      intro z
      have hz : z ∈ Subgroup.closure ({x', y'} : Set (alternatingGroup (Fin n))) := by
        rw [hgen']; trivial
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hz
      · intro s hs
        rcases hs with rfl | rfl
        · rw [← pow_succ, ← pow_succ']
        · exact hcomm.symm
      · simp
      · intro u v _ _ ihu ihv; rw [mul_assoc, ihv, ← mul_assoc, ihu, mul_assoc]
      · intro u _ ihu
        calc u⁻¹ * x' ^ k = u⁻¹ * (x' ^ k * u) * u⁻¹ := by group
          _ = u⁻¹ * (u * x' ^ k) * u⁻¹ := by rw [← ihu]
          _ = x' ^ k * u⁻¹ := by group
    rw [simple_nonabelian_center_eq_bot hnc, Subgroup.mem_bot] at hmemC
    exact hpow_contra k hk1 hklt hmemC
  -- Case split on the 13 canonical words
  simp only [canon13, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hC | hC | hC | hC | hC | hC | hC | hC | hC | hC | hC | hC | hC
  · -- [0]: x' = 1
    have hL := hdec _ hC; rw [hL] at hev3
    simp only [List.map, decLetter, evalList, List.prod_cons, List.prod_nil, mul_one,
      ↓reduceIte] at hev3
    have hy : Subgroup.closure ({y'} : Set (alternatingGroup (Fin n))) = ⊤ := by
      rw [← top_le_iff, ← hgen', Subgroup.closure_le]
      rintro z (rfl | rfl)
      · rw [hev3]; exact Subgroup.one_mem _
      · exact Subgroup.subset_closure rfl
    exact simple_nonabelian_not_cyclic hnc y' hy
  · -- [0, 2]: x' * y' = 1 -> y' = x'⁻¹
    have hL := hdec _ hC; rw [hL] at hev3
    simp only [List.map, decLetter, evalList, List.prod_cons, List.prod_nil, mul_one,
      ↓reduceIte, Fin.one_eq_zero_iff] at hev3
    have hy : y' = x'⁻¹ := eq_inv_of_mul_eq_one_right hev3
    have hx : Subgroup.closure ({x'} : Set (alternatingGroup (Fin n))) = ⊤ := by
      rw [← top_le_iff, ← hgen', Subgroup.closure_le]
      rintro z (rfl | rfl)
      · exact Subgroup.subset_closure rfl
      · rw [hy]; exact Subgroup.inv_mem _ (Subgroup.subset_closure rfl)
    exact simple_nonabelian_not_cyclic hnc x' hx
  · -- [0, 0, 2]: x'^2 * y' = 1
    have hL := hdec _ hC; rw [hL] at hev3
    simp only [List.map, decLetter, evalList, List.prod_cons, List.prod_nil, mul_one,
      ↓reduceIte, Fin.one_eq_zero_iff] at hev3
    have hy : y' = (x' * x')⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hev3)
    have hx : Subgroup.closure ({x'} : Set (alternatingGroup (Fin n))) = ⊤ := by
      rw [← top_le_iff, ← hgen', Subgroup.closure_le]
      rintro z (rfl | rfl)
      · exact Subgroup.subset_closure rfl
      · rw [hy]; exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure rfl)
          (Subgroup.subset_closure rfl))
    exact simple_nonabelian_not_cyclic hnc x' hx
  · -- [0, 0, 0, 2]: x'^3 * y' = 1
    have hL := hdec _ hC; rw [hL] at hev3
    simp only [List.map, decLetter, evalList, List.prod_cons, List.prod_nil, mul_one,
      ↓reduceIte, Fin.one_eq_zero_iff] at hev3
    have hy : y' = (x' * x' * x')⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hev3)
    have hx : Subgroup.closure ({x'} : Set (alternatingGroup (Fin n))) = ⊤ := by
      rw [← top_le_iff, ← hgen', Subgroup.closure_le]
      rintro z (rfl | rfl)
      · exact Subgroup.subset_closure rfl
      · rw [hy]; exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.mul_mem _ (Subgroup.subset_closure rfl) (Subgroup.subset_closure rfl))
          (Subgroup.subset_closure rfl))
    exact simple_nonabelian_not_cyclic hnc x' hx
  · -- [0, 0, 2, 2]: x'^2 * y'^2 = 1 -> x'^2 = y'^-2 central, len = 4
    have hL := hdec _ hC; rw [hL] at hev3 hlen3
    simp only [List.map, List.length_cons, List.length_nil] at hlen3
    simp only [List.map, decLetter, evalList, List.prod_cons, List.prod_nil, mul_one,
      ↓reduceIte, Fin.one_eq_zero_iff] at hev3
    have heq2 : x' ^ 2 = (y' * y')⁻¹ := by
      rw [sq]; exact eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hev3)
    refine hcent_contra 2 (by omega) (by omega) ?_
    rw [heq2]; group
  · -- [0, 2, 0, 3]: x' * y' * x' * y'⁻¹ = 1 -> y' * x' * y'⁻¹ = x'⁻¹
    have hL := hdec _ hC; rw [hL] at hev3
    simp only [List.map, decLetter, evalList, List.prod_cons, List.prod_nil, mul_one,
      ↓reduceIte, Fin.one_eq_zero_iff] at hev3
    refine simple_nonabelian_no_normal_cyclic hnc x' y' hgen' ?_
    have hconj : y' * x' * y'⁻¹ = x'⁻¹ := by
      have : x' * (y' * x' * y'⁻¹) = 1 := by simpa [mul_assoc] using hev3
      exact eq_inv_of_mul_eq_one_right this
    rw [hconj]; exact Subgroup.inv_mem _ (Subgroup.subset_closure rfl)
  · -- [0, 2, 1, 3]: x' * y' * x'⁻¹ * y'⁻¹ = 1 -> y' * x' * y'⁻¹ = x'
    have hL := hdec _ hC; rw [hL] at hev3
    simp only [List.map, decLetter, evalList, List.prod_cons, List.prod_nil, mul_one,
      ↓reduceIte, Fin.one_eq_zero_iff] at hev3
    refine simple_nonabelian_no_normal_cyclic hnc x' y' hgen' ?_
    have hconj : y' * x' * y'⁻¹ = x' := by
      have h1 : x' * y' * x'⁻¹ * y'⁻¹ = 1 := by simpa [mul_assoc] using hev3
      have h2 : x' * y' = y' * x' := by
        calc x' * y' = (x' * y' * x'⁻¹ * y'⁻¹) * (y' * x') := by group
          _ = y' * x' := by rw [h1, one_mul]
      calc y' * x' * y'⁻¹ = (x' * y') * y'⁻¹ := by rw [h2]
        _ = x' := by group
    rw [hconj]; exact Subgroup.subset_closure rfl
  · -- [0, 0, 0, 0, 2]: x'^4 * y' = 1
    have hL := hdec _ hC; rw [hL] at hev3
    simp only [List.map, decLetter, evalList, List.prod_cons, List.prod_nil, mul_one,
      ↓reduceIte, Fin.one_eq_zero_iff] at hev3
    have hy : y' = (x' * x' * x' * x')⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hev3)
    have hx : Subgroup.closure ({x'} : Set (alternatingGroup (Fin n))) = ⊤ := by
      rw [← top_le_iff, ← hgen', Subgroup.closure_le]
      rintro z (rfl | rfl)
      · exact Subgroup.subset_closure rfl
      · rw [hy]
        have hxS : x' ∈ Subgroup.closure ({x'} : Set (alternatingGroup (Fin n))) :=
          Subgroup.subset_closure rfl
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hxS hxS) hxS) hxS)
    exact simple_nonabelian_not_cyclic hnc x' hx
  · -- [0, 0, 0, 2, 2]: x'^3 * y'^2 = 1 -> x'^3 central, len = 5
    have hL := hdec _ hC; rw [hL] at hev3 hlen3
    simp only [List.map, List.length_cons, List.length_nil] at hlen3
    simp only [List.map, decLetter, evalList, List.prod_cons, List.prod_nil, mul_one,
      ↓reduceIte, Fin.one_eq_zero_iff] at hev3
    have heq3 : x' ^ 3 = (y' * y')⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      calc x' ^ 3 * (y' * y') = x' * (x' * (x' * (y' * y'))) := by
            rw [pow_succ, pow_succ, pow_one]; group
        _ = 1 := hev3
    refine hcent_contra 3 (by omega) (by omega) ?_
    rw [heq3]; group
  · -- [0, 0, 2, 0, 2]: x' * (x' * y')^2 = 1 -> cyclic generated by u = x' * y'
    have hL := hdec _ hC; rw [hL] at hev3
    simp only [List.map, decLetter, evalList, List.prod_cons, List.prod_nil, mul_one,
      ↓reduceIte, Fin.one_eq_zero_iff] at hev3
    let u := x' * y'
    have hx : x' = (u * u)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [u, mul_assoc] using hev3)
    have hy : y' = u * u * u := by
      calc y' = x'⁻¹ * u := by simp [u]
        _ = u * u * u := by rw [hx, inv_inv]
    have hu : Subgroup.closure ({u} : Set (alternatingGroup (Fin n))) = ⊤ := by
      rw [← top_le_iff, ← hgen', Subgroup.closure_le]
      rintro z (rfl | rfl)
      · rw [hx]; exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure rfl)
          (Subgroup.subset_closure rfl))
      · rw [hy]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure rfl)
          (Subgroup.subset_closure rfl)) (Subgroup.subset_closure rfl)
    exact simple_nonabelian_not_cyclic hnc u hu
  · -- [0, 0, 2, 0, 3]: x'^2 * y' * x' * y'⁻¹ = 1 -> y' * x' * y'⁻¹ = x'^-2
    have hL := hdec _ hC; rw [hL] at hev3
    simp only [List.map, decLetter, evalList, List.prod_cons, List.prod_nil, mul_one,
      ↓reduceIte, Fin.one_eq_zero_iff] at hev3
    refine simple_nonabelian_no_normal_cyclic hnc x' y' hgen' ?_
    have hconj : y' * x' * y'⁻¹ = (x' * x')⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hev3)
    rw [hconj]
    exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure rfl)
      (Subgroup.subset_closure rfl))
  · -- [0, 0, 2, 1, 2]: x'^2 * y' * x'⁻¹ * y' = 1 -> x'^3 = (x'⁻¹ * y')^-2 central, len = 5
    have hL := hdec _ hC; rw [hL] at hev3 hlen3
    simp only [List.map, List.length_cons, List.length_nil] at hlen3
    simp only [List.map, decLetter, evalList, List.prod_cons, List.prod_nil, mul_one,
      ↓reduceIte, Fin.one_eq_zero_iff] at hev3
    let u := x'⁻¹ * y'
    have heq3 : x' ^ 3 = (u * u)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      calc x' ^ 3 * (u * u) = x' * (x' * (y' * (x'⁻¹ * y'))) := by
            simp only [u, pow_succ, pow_zero, one_mul]; group
        _ = 1 := hev3
    have hcomm_u : x' ^ 3 * u = u * x' ^ 3 := by rw [heq3]; group
    have hcomm_y : x' ^ 3 * y' = y' * x' ^ 3 := by
      calc x' ^ 3 * y' = x' ^ 3 * (x' * u) := by simp [u]
        _ = x' * (x' ^ 3 * u) := by simp [pow_succ, mul_assoc]
        _ = x' * (u * x' ^ 3) := by rw [hcomm_u]
        _ = y' * x' ^ 3 := by simp [u, mul_assoc]
    exact hcent_contra 3 (by omega) (by omega) hcomm_y
  · -- [0, 0, 2, 1, 3]: x'^2 * y' * x'⁻¹ * y'⁻¹ = 1 -> y' * x' * y'⁻¹ = x'^2
    have hL := hdec _ hC; rw [hL] at hev3
    simp only [List.map, decLetter, evalList, List.prod_cons, List.prod_nil, mul_one,
      ↓reduceIte, Fin.one_eq_zero_iff] at hev3
    refine simple_nonabelian_no_normal_cyclic hnc x' y' hgen' ?_
    have hconj : y' * x' * y'⁻¹ = x' * x' := by
      have h1 : x' * x' * y' * x'⁻¹ * y'⁻¹ = 1 := by simpa [mul_assoc] using hev3
      have h2 : x' * x' * y' = y' * x' := by
        calc x' * x' * y' = (x' * x' * y' * x'⁻¹ * y'⁻¹) * (y' * x') := by group
          _ = y' * x' := by rw [h1, one_mul]
      calc y' * x' * y'⁻¹ = (x' * x' * y') * y'⁻¹ := by rw [h2]
        _ = x' * x' := by group
    rw [hconj]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure rfl) (Subgroup.subset_closure rfl)

end LowerBound

/-! ### Part 2: 3-cycle generation and disjoint-commutator engine -/

section AltGrowth

private lemma perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

private lemma perm_conj_apply {α : Type*} (g σ : Equiv.Perm α) (x : α) :
    (g * σ * g⁻¹) x = g (σ (g⁻¹ x)) := rfl

variable {α : Type*} [DecidableEq α]

/-- Explicit 3-cycle sending `a ↦ b ↦ c ↦ a` when `a, b, c` are pairwise distinct. -/
private def cycle3 (a b c : α) : Equiv.Perm α :=
  Equiv.swap a c * Equiv.swap a b

private lemma cycle3_apply_a {a b c : α} (hab : a ≠ b) (_hac : a ≠ c) (hbc : b ≠ c) :
    cycle3 a b c a = b := by
  simp [cycle3, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]

private lemma cycle3_apply_b {a b c : α} (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c) :
    cycle3 a b c b = c := by
  simp [cycle3]

private lemma cycle3_apply_c {a b c : α} (_hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cycle3 a b c c = a := by
  simp [cycle3, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private lemma cycle3_apply_other {a b c x : α} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    cycle3 a b c x = x := by
  simp [cycle3, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne ha hc]

private lemma cycle3_inv {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (cycle3 a b c)⁻¹ = cycle3 b a c := by
  ext x
  by_cases h1 : x = a
  · subst h1
    rw [Equiv.Perm.inv_eq_iff_eq, cycle3_apply_b hab.symm hbc hac,
      cycle3_apply_c hab hac hbc]
  · by_cases h2 : x = b
    · subst h2
      rw [Equiv.Perm.inv_eq_iff_eq, cycle3_apply_a hab.symm hbc hac,
        cycle3_apply_a hab hac hbc]
    · by_cases h3 : x = c
      · subst h3
        rw [Equiv.Perm.inv_eq_iff_eq, cycle3_apply_c hab.symm hbc hac,
          cycle3_apply_b hab hac hbc]
      · rw [Equiv.Perm.inv_eq_iff_eq, cycle3_apply_other h2 h1 h3,
          cycle3_apply_other h1 h2 h3]

private lemma conj_swap (g : Equiv.Perm α) (u v : α) :
    g * Equiv.swap u v * g⁻¹ = Equiv.swap (g u) (g v) := by
  ext x
  change g (Equiv.swap u v (g⁻¹ x)) = Equiv.swap (g u) (g v) x
  by_cases h1 : x = g u
  · subst h1; simp [perm_inv_apply]
  · by_cases h2 : x = g v
    · subst h2; simp [perm_inv_apply]
    · have h1' : g⁻¹ x ≠ u := fun h => h1 (by rw [← h, perm_apply_inv])
      have h2' : g⁻¹ x ≠ v := fun h => h2 (by rw [← h, perm_apply_inv])
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2', perm_apply_inv,
        Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma conj_cycle3 (g : Equiv.Perm α) (a b c : α) :
    g * cycle3 a b c * g⁻¹ = cycle3 (g a) (g b) (g c) := by
  simp only [cycle3, mul_assoc]
  calc g * (Equiv.swap a c * (Equiv.swap a b * g⁻¹))
      = (g * Equiv.swap a c * g⁻¹) * (g * Equiv.swap a b * g⁻¹) := by group
    _ = Equiv.swap (g a) (g c) * Equiv.swap (g a) (g b) := by
        rw [conj_swap, conj_swap]

private lemma cycle3_rot {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cycle3 a b c = cycle3 b c a := by
  ext x
  by_cases h1 : x = a
  · subst h1; rw [cycle3_apply_a hab hac hbc, cycle3_apply_c hbc hab.symm hac.symm]
  · by_cases h2 : x = b
    · subst h2; rw [cycle3_apply_b hab hac hbc, cycle3_apply_a hbc hab.symm hac.symm]
    · by_cases h3 : x = c
      · subst h3; rw [cycle3_apply_c hab hac hbc, cycle3_apply_b hbc hab.symm hac.symm]
      · rw [cycle3_apply_other h1 h2 h3, cycle3_apply_other h2 h3 h1]

private lemma isThreeCycle_eq_cycle3 [Fintype α] {σ : Equiv.Perm α} (hσ : σ.IsThreeCycle) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ σ = cycle3 a b c := by
  have hcard : σ.support.card = 3 := hσ.card_support
  have hne : σ.support.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨a, ha⟩
  rw [Equiv.Perm.mem_support] at ha
  set b := σ a
  set c := σ b
  have hab : a ≠ b := ha.symm
  have hbc : b ≠ c := fun h => hab (σ.injective h)
  have hord : orderOf σ = 3 := hσ.orderOf
  have hpow3 : (σ ^ 3) a = a := by rw [← hord, pow_orderOf_eq_one]; rfl
  have hca : σ c = a := by simpa [b, c, pow_succ, Equiv.Perm.coe_mul] using hpow3
  have hac : a ≠ c := by
    intro h; rw [← h] at hca; exact hab hca.symm
  refine ⟨a, b, c, hab, hac, hbc, ?_⟩
  have hsub : ({a, b, c} : Finset α) ⊆ σ.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Equiv.Perm.mem_support]
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hbc.symm
    · rw [hca]; exact hac
  have hcard3 : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have hsupp : ({a, b, c} : Finset α) = σ.support :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  ext x
  by_cases h1 : x = a
  · subst h1; rw [cycle3_apply_a hab hac hbc]
  · by_cases h2 : x = b
    · subst h2; rw [cycle3_apply_b hab hac hbc]
    · by_cases h3 : x = c
      · subst h3; rw [hca, cycle3_apply_c hab hac hbc]
      · rw [cycle3_apply_other h1 h2 h3]
        have hxnot : x ∉ σ.support := by rw [← hsupp]; simp [h1, h2, h3]
        exact Equiv.Perm.notMem_support.mp hxnot

/-- `H` contains all 3-cycles supported on `S`. -/
private def AltOn (H : Subgroup (Equiv.Perm α)) (S : Set α) : Prop :=
  ∀ a b c : α, a ∈ S → b ∈ S → c ∈ S → a ≠ b → a ≠ c → b ≠ c → cycle3 a b c ∈ H

private lemma altOn_insert {H : Subgroup (Equiv.Perm α)} {S : Set α}
    (hS : AltOn H S) {x y z : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hz : z ∉ S)
    (h3 : cycle3 x y z ∈ H) : AltOn H (insert z S) := by
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hyz : y ≠ z := fun h => hz (h ▸ hy)
  have hstep1 : ∀ v ∈ S, v ≠ x → cycle3 x v z ∈ H := by
    intro v hv hvx
    by_cases hvy : v = y
    · subst hvy; exact h3
    · have hvz : v ≠ z := fun h => hz (h ▸ hv)
      have hconj : cycle3 x v y * cycle3 x y z * (cycle3 x v y)⁻¹ ∈ H :=
        H.mul_mem (H.mul_mem (hS x v y hx hv hy hvx.symm hxy hvy) h3)
          (H.inv_mem (hS x v y hx hv hy hvx.symm hxy hvy))
      rw [conj_cycle3, cycle3_apply_a hvx.symm hxy hvy, cycle3_apply_c hvx.symm hxy hvy,
        cycle3_apply_other hxz.symm hvz.symm hyz.symm] at hconj
      have hinv := H.inv_mem hconj
      rw [cycle3_inv hvx hvz hxz] at hinv
      exact hinv
  have hpair : ∀ u v : α, u ∈ S → v ∈ S → u ≠ v → cycle3 u v z ∈ H := by
    intro u v hu hv huv
    have huz : u ≠ z := fun h => hz (h ▸ hu)
    have hvz : v ≠ z := fun h => hz (h ▸ hv)
    by_cases hux : u = x
    · subst hux; exact hstep1 v hv huv.symm
    · by_cases hvx : v = x
      · subst hvx
        have h1 := hstep1 u hu hux
        have h2 := H.inv_mem h1
        rw [cycle3_inv (Ne.symm hux) hxz huz] at h2
        exact h2
      · have hxu : cycle3 x u z ∈ H := hstep1 u hu hux
        have hux_mem : cycle3 u x z ∈ H := by
          have := H.inv_mem hxu
          rwa [cycle3_inv (Ne.symm hux) hxz huz] at this
        have hconj : cycle3 u v x * cycle3 u x z * (cycle3 u v x)⁻¹ ∈ H :=
          H.mul_mem (H.mul_mem (hS u v x hu hv hx huv hux hvx) hux_mem)
            (H.inv_mem (hS u v x hu hv hx huv hux hvx))
        rw [conj_cycle3, cycle3_apply_a huv hux hvx, cycle3_apply_c huv hux hvx,
          cycle3_apply_other huz.symm hvz.symm hxz.symm] at hconj
        have hinv := H.inv_mem hconj
        rw [cycle3_inv huv.symm hvz huz] at hinv
        exact hinv
  intro a b c ha hb hc hab hac hbc
  rcases ha with rfl | haS
  · rcases hb with rfl | hbS
    · exact absurd rfl hab
    · rcases hc with rfl | hcS
      · exact absurd rfl hac
      · rw [cycle3_rot hab hac hbc]
        exact hpair b c hbS hcS hbc
  · rcases hb with rfl | hbS
    · rcases hc with rfl | hcS
      · exact absurd rfl hbc
      · rw [cycle3_rot hab hac hbc, cycle3_rot hbc hab.symm hac.symm]
        exact hpair c a hcS haS hac.symm
    · rcases hc with rfl | hcS
      · exact hpair a b haS hbS hab
      · exact hS a b c haS hbS hcS hab hac hbc

private lemma altOn_union_image {H : Subgroup (Equiv.Perm α)} {S : Set α}
    (hS : AltOn H S) {g : Equiv.Perm α} (hg : g ∈ H)
    {x₁ x₂ : α} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hne : x₁ ≠ x₂)
    (hgx₁ : g x₁ ∈ S) (hgx₂ : g x₂ ∈ S) :
    AltOn H (S ∪ g '' S) := by
  have h1 : ∀ y : α, y ∈ S ∪ g '' S → y ∉ S → cycle3 (g x₁) (g x₂) y ∈ H := by
    intro y hy hyn
    rcases hy with hyS | ⟨w, hwS, rfl⟩
    · exact absurd hyS hyn
    · have hw1 : w ≠ x₁ := fun h => hyn (h ▸ hgx₁)
      have hw2 : w ≠ x₂ := fun h => hyn (h ▸ hgx₂)
      have hc := H.mul_mem (H.mul_mem hg (hS x₁ x₂ w hx₁ hx₂ hwS hne hw1.symm hw2.symm))
        (H.inv_mem hg)
      rwa [conj_cycle3] at hc
  have hgrow : ∀ T : Set α, S ⊆ T → AltOn H T → ∀ y ∈ S ∪ g '' S, AltOn H (insert y T) := by
    intro T hST hT y hy
    by_cases hyT : y ∈ T
    · rwa [Set.insert_eq_of_mem hyT]
    · have hyS : y ∉ S := fun h => hyT (hST h)
      exact altOn_insert hT (hST hgx₁) (hST hgx₂) (g.injective.ne hne) hyT (h1 y hy hyS)
  intro a b c ha hb hc hab hac hbc
  have hT1 : AltOn H (insert a S) := hgrow S Set.Subset.rfl hS a ha
  have hT2 : AltOn H (insert b (insert a S)) :=
    hgrow _ (Set.subset_insert a S) hT1 b hb
  have hT3 : AltOn H (insert c (insert b (insert a S))) :=
    hgrow _ (Set.Subset.trans (Set.subset_insert a S) (Set.subset_insert b _)) hT2 c hc
  exact hT3 a b c (by simp) (by simp) (by simp) hab hac hbc

private lemma altOn_mono {H : Subgroup (Equiv.Perm α)} {S T : Set α}
    (hT : AltOn H T) (hST : S ⊆ T) : AltOn H S :=
  fun a b c ha hb hc hab hac hbc => hT a b c (hST ha) (hST hb) (hST hc) hab hac hbc

private lemma altOn_univ_eq_alternating [Fintype α] {H : Subgroup (Equiv.Perm α)}
    (hH : H ≤ alternatingGroup α) (hU : AltOn H Set.univ) : H = alternatingGroup α := by
  apply le_antisymm hH
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro σ hσ
  rcases isThreeCycle_eq_cycle3 hσ with ⟨a, b, c, hab, hac, hbc, rfl⟩
  exact hU a b c trivial trivial trivial hab hac hbc

/-- General disjoint-3-cycles commutator lemma. -/
private lemma comm_disjoint_three_cycles (σ τ : Equiv.Perm α)
    (I : Set α)
    (hI : ∀ x, x ∈ I ↔ σ x ≠ x ∧ τ x ≠ x)
    (hdisj : ∀ c ∈ I, τ (σ c) = σ c ∧ τ (σ⁻¹ c) = σ⁻¹ c ∧ σ (τ c) = τ c ∧ σ (τ⁻¹ c) = τ⁻¹ c) :
    let w := σ * τ * σ⁻¹ * τ⁻¹
    (∀ c ∈ I, w c = σ c ∧ w (σ c) = τ c ∧ w (τ c) = c) ∧
    (∀ x, (∀ c ∈ I, x ≠ c ∧ x ≠ σ c ∧ x ≠ τ c) → w x = x) := by
  intro w
  have hw_eq : ∀ x, w x = σ (τ (σ⁻¹ (τ⁻¹ x))) := fun x => rfl
  constructor
  · intro c hc
    rcases hdisj c hc with ⟨h1, h2, h3, h4⟩
    have h4' : σ⁻¹ (τ⁻¹ c) = τ⁻¹ c := (Equiv.Perm.inv_eq_iff_eq.mpr h4.symm)
    have h1' : τ⁻¹ (σ c) = σ c := (Equiv.Perm.inv_eq_iff_eq.mpr h1.symm)
    refine ⟨?_, ?_, ?_⟩
    · rw [hw_eq, h4', perm_apply_inv]
    · rw [hw_eq, h1', perm_inv_apply, h3]
    · rw [hw_eq, perm_inv_apply, h2, perm_apply_inv]
  · intro x hx
    rw [hw_eq]
    by_cases hτx : τ x = x
    · have hτx' : τ⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr hτx.symm
      rw [hτx']
      by_cases hτs : τ (σ⁻¹ x) = σ⁻¹ x
      · rw [hτs, perm_apply_inv]
      · exfalso
        have hσs : σ (σ⁻¹ x) ≠ σ⁻¹ x := by
          rw [perm_apply_inv]
          intro heq
          have : σ⁻¹ x = x := heq.symm
          rw [this] at hτs
          exact hτs hτx
        have hcI : σ⁻¹ x ∈ I := (hI _).mpr ⟨hσs, hτs⟩
        exact (hx (σ⁻¹ x) hcI).2.1 (perm_apply_inv σ x).symm
    · have hσt : σ (τ⁻¹ x) = τ⁻¹ x := by
        by_contra hne
        have hτt : τ (τ⁻¹ x) ≠ τ⁻¹ x := by
          rw [perm_apply_inv]
          intro heq
          have : τ⁻¹ x = x := heq.symm
          exact hτx (by conv_lhs => rw [← this]; exact perm_apply_inv τ x)
        have hcI : τ⁻¹ x ∈ I := (hI _).mpr ⟨hne, hτt⟩
        exact (hx (τ⁻¹ x) hcI).2.2 (perm_apply_inv τ x).symm
      have hσt' : σ⁻¹ (τ⁻¹ x) = τ⁻¹ x := Equiv.Perm.inv_eq_iff_eq.mpr hσt.symm
      rw [hσt', perm_apply_inv]
      by_contra hσx
      have hxI : x ∈ I := (hI x).mpr ⟨hσx, hτx⟩
      exact (hx x hxI).1 rfl

/-- Singleton-intersection specialization: if `supp σ ∩ supp τ = {c}`, then `[σ, τ] = cycle3 c (σ c) (τ c)`. -/
private lemma comm_singleton_eq_cycle3 (σ τ : Equiv.Perm α) (c : α)
    (hI : ∀ x, x = c ↔ σ x ≠ x ∧ τ x ≠ x) :
    σ * τ * σ⁻¹ * τ⁻¹ = cycle3 c (σ c) (τ c) := by
  have hc : σ c ≠ c ∧ τ c ≠ c := (hI c).mp rfl
  have hdisj : ∀ x ∈ ({c} : Set α),
      τ (σ x) = σ x ∧ τ (σ⁻¹ x) = σ⁻¹ x ∧ σ (τ x) = τ x ∧ σ (τ⁻¹ x) = τ⁻¹ x := by
    intro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hne
      have h1 : σ (σ c) ≠ σ c := fun h => hc.1 (σ.injective h)
      exact hc.1 ((hI (σ c)).mpr ⟨h1, hne⟩)
    · by_contra hne
      have h1 : σ (σ⁻¹ c) ≠ σ⁻¹ c := by
        rw [perm_apply_inv]; intro h
        exact hc.1 (by conv_lhs => rw [h]; exact perm_apply_inv σ c)
      have h2 := (hI (σ⁻¹ c)).mpr ⟨h1, hne⟩
      exact hc.1 (by conv_lhs => rw [← h2]; exact perm_apply_inv σ c)
    · by_contra hne
      have h1 : τ (τ c) ≠ τ c := fun h => hc.2 (τ.injective h)
      exact hc.2 ((hI (τ c)).mpr ⟨hne, h1⟩)
    · by_contra hne
      have h1 : τ (τ⁻¹ c) ≠ τ⁻¹ c := by
        rw [perm_apply_inv]; intro h
        exact hc.2 (by conv_lhs => rw [h]; exact perm_apply_inv τ c)
      have h2 := (hI (τ⁻¹ c)).mpr ⟨hne, h1⟩
      exact hc.2 (by conv_lhs => rw [← h2]; exact perm_apply_inv τ c)
  have hres := comm_disjoint_three_cycles σ τ {c} (fun x => by simpa using hI x) hdisj
  have h1 : c ≠ σ c := hc.1.symm
  have h2 : c ≠ τ c := hc.2.symm
  have h3 : σ c ≠ τ c := by
    intro heq
    have hτsc := (hdisj c rfl).1
    rw [heq] at hτsc
    exact hc.2 (τ.injective hτsc)
  ext x
  by_cases hxc : x = c
  · rw [hxc, (hres.1 c rfl).1, cycle3_apply_a h1 h2 h3]
  · by_cases hxs : x = σ c
    · rw [hxs, (hres.1 c rfl).2.1, cycle3_apply_b h1 h2 h3]
    · by_cases hxt : x = τ c
      · rw [hxt, (hres.1 c rfl).2.2, cycle3_apply_c h1 h2 h3]
      · rw [hres.2 x (fun y hy => by rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨hxc, hxs, hxt⟩),
          cycle3_apply_other hxc hxs hxt]

end AltGrowth

/-! ### Part 3: The cyclic `B12 + B5` ring construction on `V p q` -/

section Construction

/-- Vertex set: `p` copies of `B12` and `q` copies of `B5`. -/
private abbrev V (p q : ℕ) := (Fin p × Fin 12) ⊕ (Fin q × Fin 5)

private def aFun (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) : V p q → V p q
  | Sum.inl (r, 0)  => Sum.inl (r, 1)
  | Sum.inl (r, 1)  => Sum.inl (r, 2)
  | Sum.inl (r, 2)  =>
    if hr : r.val + 1 < p then Sum.inl (⟨r.val + 1, hr⟩, 3) else Sum.inr (⟨0, hq⟩, 0)
  | Sum.inl (r, 3)  => Sum.inl (r, 4)
  | Sum.inl (r, 4)  => Sum.inl (r, 5)
  | Sum.inl (r, 5)  => Sum.inl (r, 6)
  | Sum.inl (r, 6)  => Sum.inl (r, 7)
  | Sum.inl (r, 7)  => Sum.inl (r, 8)
  | Sum.inl (r, 8)  => Sum.inl (r, 9)
  | Sum.inl (r, 9)  => Sum.inl (r, 0)
  | Sum.inl (r, 10) => Sum.inl (r, 11)
  | Sum.inl (r, 11) => Sum.inl (r, 10)
  | Sum.inr (s, 0)  => Sum.inr (s, 1)
  | Sum.inr (s, 1)  => Sum.inr (s, 2)
  | Sum.inr (s, 2)  => Sum.inr (s, 3)
  | Sum.inr (s, 3)  =>
    if hs : s.val + 1 < q then Sum.inr (⟨s.val + 1, hs⟩, 0) else Sum.inl (⟨0, hp⟩, 3)
  | Sum.inr (s, 4)  => Sum.inr (s, 4)

private def aInvFun (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) : V p q → V p q
  | Sum.inl (r, 0)  => Sum.inl (r, 9)
  | Sum.inl (r, 1)  => Sum.inl (r, 0)
  | Sum.inl (r, 2)  => Sum.inl (r, 1)
  | Sum.inl (r, 3)  =>
    if hr : 0 < r.val then Sum.inl (⟨r.val - 1, by omega⟩, 2) else Sum.inr (⟨q - 1, by omega⟩, 3)
  | Sum.inl (r, 4)  => Sum.inl (r, 3)
  | Sum.inl (r, 5)  => Sum.inl (r, 4)
  | Sum.inl (r, 6)  => Sum.inl (r, 5)
  | Sum.inl (r, 7)  => Sum.inl (r, 6)
  | Sum.inl (r, 8)  => Sum.inl (r, 7)
  | Sum.inl (r, 9)  => Sum.inl (r, 8)
  | Sum.inl (r, 10) => Sum.inl (r, 11)
  | Sum.inl (r, 11) => Sum.inl (r, 10)
  | Sum.inr (s, 0)  =>
    if hs : 0 < s.val then Sum.inr (⟨s.val - 1, by omega⟩, 3) else Sum.inl (⟨p - 1, by omega⟩, 2)
  | Sum.inr (s, 1)  => Sum.inr (s, 0)
  | Sum.inr (s, 2)  => Sum.inr (s, 1)
  | Sum.inr (s, 3)  => Sum.inr (s, 2)
  | Sum.inr (s, 4)  => Sum.inr (s, 4)

private def bFun (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) : V p q → V p q
  | Sum.inl (r, 0)  => Sum.inl (r, 3)
  | Sum.inl (r, 1)  => Sum.inl (r, 11)
  | Sum.inl (r, 2)  => Sum.inl (r, 1)
  | Sum.inl (r, 3)  => Sum.inl (r, 0)
  | Sum.inl (r, 4)  => Sum.inl (r, 7)
  | Sum.inl (r, 5)  => Sum.inl (r, 6)
  | Sum.inl (r, 6)  => Sum.inl (r, 9)
  | Sum.inl (r, 7)  => Sum.inl (r, 2)
  | Sum.inl (r, 8)  =>
    if hr : r.val + 1 < p then Sum.inl (⟨r.val + 1, hr⟩, 10) else Sum.inr (⟨0, hq⟩, 4)
  | Sum.inl (r, 9)  => Sum.inl (r, 8)
  | Sum.inl (r, 10) => Sum.inl (r, 4)
  | Sum.inl (r, 11) => Sum.inl (r, 5)
  | Sum.inr (s, 0)  => Sum.inr (s, 0)
  | Sum.inr (s, 1)  => Sum.inr (s, 3)
  | Sum.inr (s, 2)  =>
    if hs : s.val + 1 < q then Sum.inr (⟨s.val + 1, hs⟩, 4) else Sum.inl (⟨0, hp⟩, 10)
  | Sum.inr (s, 3)  => Sum.inr (s, 2)
  | Sum.inr (s, 4)  => Sum.inr (s, 1)

private def bInvFun (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) : V p q → V p q
  | Sum.inl (r, 0)  => Sum.inl (r, 3)
  | Sum.inl (r, 1)  => Sum.inl (r, 2)
  | Sum.inl (r, 2)  => Sum.inl (r, 7)
  | Sum.inl (r, 3)  => Sum.inl (r, 0)
  | Sum.inl (r, 4)  => Sum.inl (r, 10)
  | Sum.inl (r, 5)  => Sum.inl (r, 11)
  | Sum.inl (r, 6)  => Sum.inl (r, 5)
  | Sum.inl (r, 7)  => Sum.inl (r, 4)
  | Sum.inl (r, 8)  => Sum.inl (r, 9)
  | Sum.inl (r, 9)  => Sum.inl (r, 6)
  | Sum.inl (r, 10) =>
    if hr : 0 < r.val then Sum.inl (⟨r.val - 1, by omega⟩, 8) else Sum.inr (⟨q - 1, by omega⟩, 2)
  | Sum.inl (r, 11) => Sum.inl (r, 1)
  | Sum.inr (s, 0)  => Sum.inr (s, 0)
  | Sum.inr (s, 1)  => Sum.inr (s, 4)
  | Sum.inr (s, 2)  => Sum.inr (s, 3)
  | Sum.inr (s, 3)  => Sum.inr (s, 1)
  | Sum.inr (s, 4)  =>
    if hs : 0 < s.val then Sum.inr (⟨s.val - 1, by omega⟩, 2) else Sum.inl (⟨p - 1, by omega⟩, 8)

private def aPerm (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) : Equiv.Perm (V p q) where
  toFun := aFun p q hp hq
  invFun := aInvFun p q hp hq
  left_inv x := by
    rcases x with ⟨⟨r, hr⟩, i⟩ | ⟨⟨s, hs⟩, j⟩
    · fin_cases i <;> dsimp only <;> simp only [aFun] <;> (try split_ifs) <;>
        simp only [aInvFun] <;> (try split_ifs) <;> (try simp [Fin.ext_iff]) <;> try omega
    · fin_cases j <;> dsimp only <;> simp only [aFun] <;> (try split_ifs) <;>
        simp only [aInvFun] <;> (try split_ifs) <;> (try simp [Fin.ext_iff]) <;> try omega
  right_inv x := by
    rcases x with ⟨⟨r, hr⟩, i⟩ | ⟨⟨s, hs⟩, j⟩
    · fin_cases i <;> dsimp only <;> simp only [aInvFun] <;> (try split_ifs) <;>
        simp only [aFun] <;> (try split_ifs) <;> (try simp [Fin.ext_iff]) <;> try omega
    · fin_cases j <;> dsimp only <;> simp only [aInvFun] <;> (try split_ifs) <;>
        simp only [aFun] <;> (try split_ifs) <;> (try simp [Fin.ext_iff]) <;> try omega

private def bPerm (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) : Equiv.Perm (V p q) where
  toFun := bFun p q hp hq
  invFun := bInvFun p q hp hq
  left_inv x := by
    rcases x with ⟨⟨r, hr⟩, i⟩ | ⟨⟨s, hs⟩, j⟩
    · fin_cases i <;> dsimp only <;> simp only [bFun] <;> (try split_ifs) <;>
        simp only [bInvFun] <;> (try split_ifs) <;> (try simp [Fin.ext_iff]) <;> try omega
    · fin_cases j <;> dsimp only <;> simp only [bFun] <;> (try split_ifs) <;>
        simp only [bInvFun] <;> (try split_ifs) <;> (try simp [Fin.ext_iff]) <;> try omega
  right_inv x := by
    rcases x with ⟨⟨r, hr⟩, i⟩ | ⟨⟨s, hs⟩, j⟩
    · fin_cases i <;> dsimp only <;> simp only [bInvFun] <;> (try split_ifs) <;>
        simp only [bFun] <;> (try split_ifs) <;> (try simp [Fin.ext_iff]) <;> try omega
    · fin_cases j <;> dsimp only <;> simp only [bInvFun] <;> (try split_ifs) <;>
        simp only [bFun] <;> (try split_ifs) <;> (try simp [Fin.ext_iff]) <;> try omega

/-- Exact relator `a² b = b² a` on `V p q` for all `p ≥ 1, q ≥ 1`. -/
private lemma aPerm_sq_mul_bPerm (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    aPerm p q hp hq * aPerm p q hp hq * bPerm p q hp hq =
      bPerm p q hp hq * bPerm p q hp hq * aPerm p q hp hq := by
  ext x
  change aFun p q hp hq (aFun p q hp hq (bFun p q hp hq x)) =
    bFun p q hp hq (bFun p q hp hq (aFun p q hp hq x))
  rcases x with ⟨⟨r, hr⟩, i⟩ | ⟨⟨s, hs⟩, j⟩
  · fin_cases i <;>
      repeat (simp only [aFun, bFun]; try split_ifs) <;>
      simp
  · fin_cases j <;>
      repeat (simp only [aFun, bFun]; try split_ifs) <;>
      simp

/-! #### Evenness (`sign aPerm = 1` and `sign bPerm = 1` for odd `p`) -/

private lemma sign_formPerm_nodup {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (L : List α), L.Nodup → 1 ≤ L.length →
      Equiv.Perm.sign L.formPerm = (-1 : ℤˣ) ^ (L.length - 1)
  | [], _, h => by simp at h
  | [_], _, _ => by simp
  | a :: b :: rest, hnd, _ => by
    rw [List.formPerm_cons_cons, Equiv.Perm.sign_mul]
    have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    have hnd' : (b :: rest).Nodup := (List.nodup_cons.mp hnd).2
    rw [Equiv.Perm.sign_swap hab, sign_formPerm_nodup (b :: rest) hnd' (by simp)]
    simp [pow_succ']

private def B12a : Equiv.Perm (Fin 12) where
  toFun
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 5
    | ⟨5, _⟩ => 6 | ⟨6, _⟩ => 7 | ⟨7, _⟩ => 8 | ⟨8, _⟩ => 9 | ⟨9, _⟩ => 0
    | ⟨10, _⟩ => 11 | ⟨11, _⟩ => 10
  invFun
    | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 3
    | ⟨5, _⟩ => 4 | ⟨6, _⟩ => 5 | ⟨7, _⟩ => 6 | ⟨8, _⟩ => 7 | ⟨9, _⟩ => 8
    | ⟨10, _⟩ => 11 | ⟨11, _⟩ => 10
  left_inv := by decide
  right_inv := by decide

private def B12b : Equiv.Perm (Fin 12) where
  toFun
    | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 7
    | ⟨5, _⟩ => 6 | ⟨6, _⟩ => 9 | ⟨7, _⟩ => 2 | ⟨8, _⟩ => 10 | ⟨9, _⟩ => 8
    | ⟨10, _⟩ => 4 | ⟨11, _⟩ => 5
  invFun
    | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 10
    | ⟨5, _⟩ => 11 | ⟨6, _⟩ => 5 | ⟨7, _⟩ => 4 | ⟨8, _⟩ => 9 | ⟨9, _⟩ => 6
    | ⟨10, _⟩ => 8 | ⟨11, _⟩ => 1
  left_inv := by decide
  right_inv := by decide

private def B5a : Equiv.Perm (Fin 5) where
  toFun
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 4
  invFun
    | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 4
  left_inv := by decide
  right_inv := by decide

private def B5b : Equiv.Perm (Fin 5) where
  toFun
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 1
  invFun
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2
  left_inv := by decide
  right_inv := by decide

private lemma sign_B12a : Equiv.Perm.sign B12a = 1 := by decide
private lemma sign_B12b : Equiv.Perm.sign B12b = 1 := by decide
private lemma sign_B5a : Equiv.Perm.sign B5a = -1 := by decide
private lemma sign_B5b : Equiv.Perm.sign B5b = -1 := by decide

private def prodPerm {ι γ : Type*} (π : Equiv.Perm γ) : Equiv.Perm (ι × γ) where
  toFun p := (p.1, π p.2)
  invFun p := (p.1, π⁻¹ p.2)
  left_inv p := by simp
  right_inv p := by simp

private def finSuccProdEquiv (n : ℕ) (γ : Type*) : (Fin (n + 1) × γ) ≃ (γ ⊕ (Fin n × γ)) where
  toFun p := Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i, p.2)) p.1
  invFun
    | Sum.inl y => (0, y)
    | Sum.inr (i, y) => (i.succ, y)
  left_inv p := by rcases p with ⟨i, y⟩; refine Fin.cases ?_ ?_ i <;> simp
  right_inv x := by rcases x with y | ⟨i, y⟩ <;> simp

private lemma sign_prodPerm {γ : Type*} [Fintype γ] [DecidableEq γ] (π : Equiv.Perm γ) :
    ∀ n : ℕ, Equiv.Perm.sign (prodPerm (ι := Fin n) π) = (Equiv.Perm.sign π) ^ n
  | 0 => by
    have : prodPerm (ι := Fin 0) π = 1 := by ext ⟨i, _⟩ <;> exact Fin.elim0 i
    rw [this, map_one, pow_zero]
  | n + 1 => by
    let e := finSuccProdEquiv n γ
    have hconj : e.permCongr (prodPerm (ι := Fin (n + 1)) π) =
        Equiv.Perm.sumCongr π (prodPerm (ι := Fin n) π) := by
      ext x
      rcases x with y | ⟨i, y⟩ <;> simp [e, finSuccProdEquiv, prodPerm, Equiv.permCongr_apply]
    rw [← Equiv.Perm.sign_permCongr e, hconj, Equiv.Perm.sign_sumCongr, sign_prodPerm π n,
      pow_succ']

private lemma sign_aPerm (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hodd : Odd p) :
    Equiv.Perm.sign (aPerm p q hp hq) = 1 := by
  let L : List (V p q) :=
    (List.finRange p).map (fun r => Sum.inl (r, (3 : Fin 12))) ++
    (List.finRange q).map (fun s => Sum.inr (s, (0 : Fin 5)))
  have hL_nodup : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange p).map (by intro a b h; simpa using h),
      (List.nodup_finRange q).map (by intro a b h; simpa using h), ?_⟩
    intro x hx y hy; simp only [List.mem_map] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; simp
  have hL_len : L.length = p + q := by simp [L]
  let block : Equiv.Perm (V p q) :=
    Equiv.Perm.sumCongr (prodPerm B12a) (prodPerm B5a)
  have hfac : aPerm p q hp hq = L.formPerm * block := by
    ext x
    have hget : ∀ (k : ℕ) (hk : k < L.length),
        L.formPerm L[k] = L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega)) :=
      fun k hk => List.formPerm_apply_getElem L hL_nodup k hk
    have hnot : ∀ z : V p q, z ∉ L → L.formPerm z = z :=
      fun z hz => List.formPerm_apply_of_notMem hz
    have hnot_inl : ∀ (r : Fin p) (k : Fin 12), k ≠ 3 → L.formPerm (Sum.inl (r, k)) = Sum.inl (r, k) :=
      fun r k hk => hnot _ (by simp [L, hk.symm])
    have hnot_inr : ∀ (s : Fin q) (k : Fin 5), k ≠ 0 → L.formPerm (Sum.inr (s, k)) = Sum.inr (s, k) :=
      fun s k hk => hnot _ (by simp [L, hk.symm])
    rcases x with ⟨⟨r, hr⟩, i⟩ | ⟨⟨s, hs⟩, j⟩
    · fin_cases i
      all_goals
        dsimp only
        rw [Equiv.Perm.coe_mul, Function.comp_apply]
        simp only [aPerm, aFun, block, Equiv.Perm.sumCongr_apply, Sum.map_inl, prodPerm,
          Equiv.coe_fn_mk, B12a]
      all_goals
        try (rw [hnot_inl _ _ (by decide)])
      -- Remaining case: i = 2, block maps (r, 2) -> inl (r, 3) = L[r]
      have hidx : L[r]'(by omega) = Sum.inl (⟨r, hr⟩, 3) := by
        simp only [L]; rw [List.getElem_append_left (by simp; omega)]; simp
      rw [← hidx, hget r (by omega)]
      split_ifs with hr1
      · have hmod : (r + 1) % L.length = r + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [L, hmod]; rw [List.getElem_append_left (by simp; omega)]; simp
      · have hr_eq : r + 1 = p := by omega
        have hmod : (r + 1) % L.length = p := by rw [hr_eq]; exact Nat.mod_eq_of_lt (by omega)
        simp only [L, hmod]; rw [List.getElem_append_right (by simp)]; simp
    · fin_cases j
      all_goals
        dsimp only
        rw [Equiv.Perm.coe_mul, Function.comp_apply]
        simp only [aPerm, aFun, block, Equiv.Perm.sumCongr_apply, Sum.map_inr, prodPerm,
          Equiv.coe_fn_mk, B5a]
      all_goals
        try (rw [hnot_inr _ _ (by decide)])
      -- Remaining case: j = 3, block maps (s, 3) -> inr (s, 0) = L[p + s]
      have hidx : L[p + s]'(by omega) = Sum.inr (⟨s, hs⟩, 0) := by
        simp only [L]; rw [List.getElem_append_right (by simp)]; simp
      rw [← hidx, hget (p + s) (by omega)]
      split_ifs with hs1
      · have hmod : (p + s + 1) % L.length = p + (s + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [L, hmod]; rw [List.getElem_append_right (by simp)]; simp
      · have hs_eq : p + s + 1 = L.length := by omega
        have hmod : (p + s + 1) % L.length = 0 := by rw [hs_eq, Nat.mod_self]
        simp only [L, hmod]; rw [List.getElem_append_left (by simp; omega)]; simp
  rw [hfac, Equiv.Perm.sign_mul, sign_formPerm_nodup L hL_nodup (by omega), hL_len,
    Equiv.Perm.sign_sumCongr, sign_prodPerm B12a p, sign_prodPerm B5a q, sign_B12a, sign_B5a,
    one_pow, one_mul, ← pow_add]
  rcases hodd with ⟨m, rfl⟩
  have hev : (2 * m + 1 + q - 1) + q = 2 * (m + q) := by omega
  rw [hev, pow_mul]
  norm_num

private lemma sign_bPerm (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hodd : Odd p) :
    Equiv.Perm.sign (bPerm p q hp hq) = 1 := by
  let L : List (V p q) :=
    (List.finRange p).map (fun r => Sum.inl (r, (10 : Fin 12))) ++
    (List.finRange q).map (fun s => Sum.inr (s, (4 : Fin 5)))
  have hL_nodup : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange p).map (by intro a b h; simpa using h),
      (List.nodup_finRange q).map (by intro a b h; simpa using h), ?_⟩
    intro x hx y hy; simp only [List.mem_map] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; simp
  have hL_len : L.length = p + q := by simp [L]
  let block : Equiv.Perm (V p q) :=
    Equiv.Perm.sumCongr (prodPerm B12b) (prodPerm B5b)
  have hfac : bPerm p q hp hq = L.formPerm * block := by
    ext x
    have hget : ∀ (k : ℕ) (hk : k < L.length),
        L.formPerm L[k] = L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega)) :=
      fun k hk => List.formPerm_apply_getElem L hL_nodup k hk
    have hnot : ∀ z : V p q, z ∉ L → L.formPerm z = z :=
      fun z hz => List.formPerm_apply_of_notMem hz
    have hnot_inl : ∀ (r : Fin p) (k : Fin 12), k ≠ 10 → L.formPerm (Sum.inl (r, k)) = Sum.inl (r, k) :=
      fun r k hk => hnot _ (by simp [L, hk.symm])
    have hnot_inr : ∀ (s : Fin q) (k : Fin 5), k ≠ 4 → L.formPerm (Sum.inr (s, k)) = Sum.inr (s, k) :=
      fun s k hk => hnot _ (by simp [L, hk.symm])
    rcases x with ⟨⟨r, hr⟩, i⟩ | ⟨⟨s, hs⟩, j⟩
    · fin_cases i
      all_goals
        dsimp only
        rw [Equiv.Perm.coe_mul, Function.comp_apply]
        simp only [bPerm, bFun, block, Equiv.Perm.sumCongr_apply, Sum.map_inl, prodPerm,
          Equiv.coe_fn_mk, B12b]
      all_goals
        try (rw [hnot_inl _ _ (by decide)])
      -- Remaining case: i = 8, block maps (r, 8) -> inl (r, 10) = L[r]
      have hidx : L[r]'(by omega) = Sum.inl (⟨r, hr⟩, 10) := by
        simp only [L]; rw [List.getElem_append_left (by simp; omega)]; simp
      rw [← hidx, hget r (by omega)]
      split_ifs with hr1
      · have hmod : (r + 1) % L.length = r + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [L, hmod]; rw [List.getElem_append_left (by simp; omega)]; simp
      · have hr_eq : r + 1 = p := by omega
        have hmod : (r + 1) % L.length = p := by rw [hr_eq]; exact Nat.mod_eq_of_lt (by omega)
        simp only [L, hmod]; rw [List.getElem_append_right (by simp)]; simp
    · fin_cases j
      all_goals
        dsimp only
        rw [Equiv.Perm.coe_mul, Function.comp_apply]
        simp only [bPerm, bFun, block, Equiv.Perm.sumCongr_apply, Sum.map_inr, prodPerm,
          Equiv.coe_fn_mk, B5b]
      all_goals
        try (rw [hnot_inr _ _ (by decide)])
      -- Remaining case: j = 2, block maps (s, 2) -> inr (s, 4) = L[p + s]
      have hidx : L[p + s]'(by omega) = Sum.inr (⟨s, hs⟩, 4) := by
        simp only [L]; rw [List.getElem_append_right (by simp)]; simp
      rw [← hidx, hget (p + s) (by omega)]
      split_ifs with hs1
      · have hmod : (p + s + 1) % L.length = p + (s + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [L, hmod]; rw [List.getElem_append_right (by simp)]; simp
      · have hs_eq : p + s + 1 = L.length := by omega
        have hmod : (p + s + 1) % L.length = 0 := by rw [hs_eq, Nat.mod_self]
        simp only [L, hmod]; rw [List.getElem_append_left (by simp; omega)]; simp
  rw [hfac, Equiv.Perm.sign_mul, sign_formPerm_nodup L hL_nodup (by omega), hL_len,
    Equiv.Perm.sign_sumCongr, sign_prodPerm B12b p, sign_prodPerm B5b q, sign_B12b, sign_B5b,
    one_pow, one_mul, ← pow_add]
  rcases hodd with ⟨m, rfl⟩
  have hev : (2 * m + 1 + q - 1) + q = 2 * (m + q) := by omega
  rw [hev, pow_mul]
  norm_num

/-! #### Explicit `GiantA` and `GiantB` coordinates and powers -/

private def toGiantA (p q : ℕ) (t : ℕ) (ht : t < 10 * p + 4 * q) : V p q :=
  if h : t < 10 * p then
    Sum.inl (⟨t / 10, by omega⟩, ⟨(t % 10 + 3) % 10, by omega⟩)
  else
    Sum.inr (⟨(t - 10 * p) / 4, by omega⟩, ⟨(t - 10 * p) % 4, by omega⟩)

private lemma toGiantA_injective (p q : ℕ) {t₁ t₂ : ℕ}
    (h₁ : t₁ < 10 * p + 4 * q) (h₂ : t₂ < 10 * p + 4 * q)
    (heq : toGiantA p q t₁ h₁ = toGiantA p q t₂ h₂) : t₁ = t₂ := by
  unfold toGiantA at heq
  by_cases c1 : t₁ < 10 * p <;> by_cases c2 : t₂ < 10 * p <;> simp only [c1, c2, ↓reduceDIte] at heq
  · simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at heq; omega
  · simp at heq
  · simp at heq
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at heq; omega

private lemma toGiantA_ne_L10 (p q : ℕ) (r : Fin p) (t : ℕ) (ht : t < 10 * p + 4 * q) :
    toGiantA p q t ht ≠ Sum.inl (r, 10) := by
  intro heq; unfold toGiantA at heq
  by_cases h : t < 10 * p
  · rw [dif_pos h] at heq; simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
    have := heq.2; omega
  · rw [dif_neg h] at heq; cases heq

private lemma toGiantA_ne_L11 (p q : ℕ) (r : Fin p) (t : ℕ) (ht : t < 10 * p + 4 * q) :
    toGiantA p q t ht ≠ Sum.inl (r, 11) := by
  intro heq; unfold toGiantA at heq
  by_cases h : t < 10 * p
  · rw [dif_pos h] at heq; simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
    have := heq.2; omega
  · rw [dif_neg h] at heq; cases heq

private lemma toGiantA_ne_R4 (p q : ℕ) (s : Fin q) (t : ℕ) (ht : t < 10 * p + 4 * q) :
    toGiantA p q t ht ≠ Sum.inr (s, 4) := by
  intro heq; unfold toGiantA at heq
  by_cases h : t < 10 * p
  · rw [dif_pos h] at heq; cases heq
  · rw [dif_neg h] at heq; simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
    have := heq.2; omega

private lemma aPerm_toGiantA (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (t : ℕ) (ht : t < 10 * p + 4 * q) :
    aPerm p q hp hq (toGiantA p q t ht) =
      toGiantA p q ((t + 1) % (10 * p + 4 * q)) (Nat.mod_lt _ (by omega)) := by
  change aFun p q hp hq (toGiantA p q t ht) = _
  unfold toGiantA
  by_cases h : t < 10 * p
  · have hmod : (t + 1) % (10 * p + 4 * q) = t + 1 := Nat.mod_eq_of_lt (by omega)
    rw [dif_pos h]
    simp only [hmod]
    have hrem : t % 10 = 0 ∨ t % 10 = 1 ∨ t % 10 = 2 ∨ t % 10 = 3 ∨ t % 10 = 4 ∨
        t % 10 = 5 ∨ t % 10 = 6 ∨ t % 10 = 7 ∨ t % 10 = 8 ∨ t % 10 = 9 := by omega
    rcases hrem with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    all_goals
      simp only [hr, aFun]
      try split_ifs
      all_goals
        try simp [Fin.ext_iff]
        try omega
  · rw [dif_neg h]
    by_cases hlast : t + 1 = 10 * p + 4 * q
    · have hmod : (t + 1) % (10 * p + 4 * q) = 0 := by rw [hlast, Nat.mod_self]
      have hrem : (t - 10 * p) % 4 = 3 := by omega
      have hdiv : (t - 10 * p) / 4 = q - 1 := by omega
      simp only [hmod, hrem, hdiv, aFun, dif_pos (show 0 < 10 * p by omega),
        dif_neg (show ¬ (q - 1 + 1 < q) by omega)]
      simp
    · have hmod : (t + 1) % (10 * p + 4 * q) = t + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, dif_neg (show ¬ (t + 1 < 10 * p) by omega)]
      have hrem : (t - 10 * p) % 4 = 0 ∨ (t - 10 * p) % 4 = 1 ∨
          (t - 10 * p) % 4 = 2 ∨ (t - 10 * p) % 4 = 3 := by omega
      rcases hrem with hr | hr | hr | hr
      all_goals
        simp only [hr, aFun]
        try split_ifs
        all_goals
          try simp [Fin.ext_iff]
          try omega

private lemma aPerm_pow_toGiantA (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (k t : ℕ) (ht : t < 10 * p + 4 * q) :
    (aPerm p q hp hq ^ k) (toGiantA p q t ht) =
      toGiantA p q ((t + k) % (10 * p + 4 * q)) (Nat.mod_lt _ (by omega)) := by
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt ht]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, aPerm_toGiantA]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma aPerm_pow_L10 (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (r : Fin p) (k : ℕ) :
    (aPerm p q hp hq ^ k) (Sum.inl (r, 10)) =
      if k % 2 = 0 then Sum.inl (r, 10) else Sum.inl (r, 11) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih]
    change aFun p q hp hq _ = _
    split_ifs <;> simp [aFun] <;> omega

private lemma aPerm_pow_L11 (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (r : Fin p) (k : ℕ) :
    (aPerm p q hp hq ^ k) (Sum.inl (r, 11)) =
      if k % 2 = 0 then Sum.inl (r, 11) else Sum.inl (r, 10) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih]
    change aFun p q hp hq _ = _
    split_ifs <;> simp [aFun] <;> omega

private lemma aPerm_pow_R4 (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (s : Fin q) (k : ℕ) :
    (aPerm p q hp hq ^ k) (Sum.inr (s, 4)) = Sum.inr (s, 4) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih]
    rfl

private def b12GiantIdx : Fin 10 → Fin 12
  | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 11 | ⟨6, _⟩ => 5 | ⟨7, _⟩ => 6 | ⟨8, _⟩ => 9 | ⟨9, _⟩ => 8

private def b5GiantIdx : Fin 4 → Fin 5
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 2

private def toGiantB (p q : ℕ) (t : ℕ) (ht : t < 10 * p + 4 * q) : V p q :=
  if h : t < 10 * p then
    Sum.inl (⟨t / 10, by omega⟩, b12GiantIdx ⟨t % 10, Nat.mod_lt _ (by omega)⟩)
  else
    Sum.inr (⟨(t - 10 * p) / 4, by omega⟩, b5GiantIdx ⟨(t - 10 * p) % 4, Nat.mod_lt _ (by omega)⟩)

private lemma toGiantB_injective (p q : ℕ) {t₁ t₂ : ℕ}
    (h₁ : t₁ < 10 * p + 4 * q) (h₂ : t₂ < 10 * p + 4 * q)
    (heq : toGiantB p q t₁ h₁ = toGiantB p q t₂ h₂) : t₁ = t₂ := by
  have hb12 : Function.Injective b12GiantIdx := by decide
  have hb5 : Function.Injective b5GiantIdx := by decide
  unfold toGiantB at heq
  by_cases c1 : t₁ < 10 * p <;> by_cases c2 : t₂ < 10 * p <;> simp only [c1, c2, ↓reduceDIte] at heq
  · simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at heq
    have hmod : t₁ % 10 = t₂ % 10 := congrArg Fin.val (hb12 heq.2)
    omega
  · simp at heq
  · simp at heq
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at heq
    have hmod : (t₁ - 10 * p) % 4 = (t₂ - 10 * p) % 4 := congrArg Fin.val (hb5 heq.2)
    omega

private lemma toGiantB_ne_L0 (p q : ℕ) (r : Fin p) (t : ℕ) (ht : t < 10 * p + 4 * q) :
    toGiantB p q t ht ≠ Sum.inl (r, 0) := by
  have h0 : ∀ i : Fin 10, b12GiantIdx i ≠ 0 := by decide
  intro heq; unfold toGiantB at heq
  by_cases h : t < 10 * p
  · rw [dif_pos h] at heq; simp only [Sum.inl.injEq, Prod.mk.injEq] at heq; exact h0 _ heq.2
  · rw [dif_neg h] at heq; cases heq

private lemma toGiantB_ne_L3 (p q : ℕ) (r : Fin p) (t : ℕ) (ht : t < 10 * p + 4 * q) :
    toGiantB p q t ht ≠ Sum.inl (r, 3) := by
  have h3 : ∀ i : Fin 10, b12GiantIdx i ≠ 3 := by decide
  intro heq; unfold toGiantB at heq
  by_cases h : t < 10 * p
  · rw [dif_pos h] at heq; simp only [Sum.inl.injEq, Prod.mk.injEq] at heq; exact h3 _ heq.2
  · rw [dif_neg h] at heq; cases heq

private lemma toGiantB_ne_R0 (p q : ℕ) (s : Fin q) (t : ℕ) (ht : t < 10 * p + 4 * q) :
    toGiantB p q t ht ≠ Sum.inr (s, 0) := by
  have h0 : ∀ j : Fin 4, b5GiantIdx j ≠ 0 := by decide
  intro heq; unfold toGiantB at heq
  by_cases h : t < 10 * p
  · rw [dif_pos h] at heq; cases heq
  · rw [dif_neg h] at heq; simp only [Sum.inr.injEq, Prod.mk.injEq] at heq; exact h0 _ heq.2

private lemma bPerm_toGiantB (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (t : ℕ) (ht : t < 10 * p + 4 * q) :
    bPerm p q hp hq (toGiantB p q t ht) =
      toGiantB p q ((t + 1) % (10 * p + 4 * q)) (Nat.mod_lt _ (by omega)) := by
  change bFun p q hp hq (toGiantB p q t ht) = _
  unfold toGiantB
  by_cases h : t < 10 * p
  · have hmod : (t + 1) % (10 * p + 4 * q) = t + 1 := Nat.mod_eq_of_lt (by omega)
    rw [dif_pos h]
    simp only [hmod]
    have hrem : t % 10 = 0 ∨ t % 10 = 1 ∨ t % 10 = 2 ∨ t % 10 = 3 ∨ t % 10 = 4 ∨
        t % 10 = 5 ∨ t % 10 = 6 ∨ t % 10 = 7 ∨ t % 10 = 8 ∨ t % 10 = 9 := by omega
    rcases hrem with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    all_goals
      have hrem1 : (t + 1) % 10 = (t % 10 + 1) % 10 := by omega
      simp only [hr, hrem1, b12GiantIdx, bFun]
      try split_ifs
      all_goals
        try (have h0 : t + 1 - 10 * p = 0 := (by omega); simp [h0, b5GiantIdx, Fin.ext_iff])
        try simp [b5GiantIdx, Fin.ext_iff]
        try omega
  · rw [dif_neg h]
    by_cases hlast : t + 1 = 10 * p + 4 * q
    · have hmod : (t + 1) % (10 * p + 4 * q) = 0 := by rw [hlast, Nat.mod_self]
      have hrem : (t - 10 * p) % 4 = 3 := by omega
      have hdiv : (t - 10 * p) / 4 = q - 1 := by omega
      simp only [hmod, hrem, hdiv, b5GiantIdx, bFun, dif_pos (show 0 < 10 * p by omega),
        dif_neg (show ¬ (q - 1 + 1 < q) by omega), b12GiantIdx]
    · have hmod : (t + 1) % (10 * p + 4 * q) = t + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, dif_neg (show ¬ (t + 1 < 10 * p) by omega)]
      have hrem : (t - 10 * p) % 4 = 0 ∨ (t - 10 * p) % 4 = 1 ∨
          (t - 10 * p) % 4 = 2 ∨ (t - 10 * p) % 4 = 3 := by omega
      rcases hrem with hr | hr | hr | hr
      all_goals
        have hrem1 : (t + 1 - 10 * p) % 4 = ((t - 10 * p) % 4 + 1) % 4 := by omega
        simp only [hr, hrem1, b5GiantIdx, bFun]
        try split_ifs
        all_goals
          try simp [Fin.ext_iff]
          try omega

private lemma bPerm_pow_toGiantB (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (k t : ℕ) (ht : t < 10 * p + 4 * q) :
    (bPerm p q hp hq ^ k) (toGiantB p q t ht) =
      toGiantB p q ((t + k) % (10 * p + 4 * q)) (Nat.mod_lt _ (by omega)) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt ht]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, bPerm_toGiantB]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma bPerm_pow_L0 (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (r : Fin p) (k : ℕ) :
    (bPerm p q hp hq ^ k) (Sum.inl (r, 0)) =
      if k % 2 = 0 then Sum.inl (r, 0) else Sum.inl (r, 3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih]
    change bFun p q hp hq _ = _
    split_ifs <;> simp [bFun] <;> omega

private lemma bPerm_pow_L3 (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (r : Fin p) (k : ℕ) :
    (bPerm p q hp hq ^ k) (Sum.inl (r, 3)) =
      if k % 2 = 0 then Sum.inl (r, 3) else Sum.inl (r, 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih]
    change bFun p q hp hq _ = _
    split_ifs <;> simp [bFun] <;> omega

private lemma bPerm_pow_R0 (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (s : Fin q) (k : ℕ) :
    (bPerm p q hp hq ^ k) (Sum.inr (s, 0)) = Sum.inr (s, 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih]
    rfl

/-! #### Exact action of `u = [a^4, b^4]` -/

private def uPerm (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) : Equiv.Perm (V p q) :=
  let a4 := aPerm p q hp hq ^ 4
  let b4 := bPerm p q hp hq ^ 4
  a4 * b4 * a4⁻¹ * b4⁻¹

private lemma uPerm_apply_eq (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (x : V p q) :
    uPerm p q hp hq x =
      aFun p q hp hq (aFun p q hp hq (aFun p q hp hq (aFun p q hp hq
      (bFun p q hp hq (bFun p q hp hq (bFun p q hp hq (bFun p q hp hq
      (aInvFun p q hp hq (aInvFun p q hp hq (aInvFun p q hp hq (aInvFun p q hp hq
      (bInvFun p q hp hq (bInvFun p q hp hq (bInvFun p q hp hq (bInvFun p q hp hq x))))))))))))))) := by
  simp only [uPerm, pow_succ, pow_zero, one_mul, mul_inv_rev, Equiv.Perm.coe_mul,
    Function.comp_apply]
  rfl

private lemma uPerm_fix_R_ge2 (p q : ℕ) (hp : 1 ≤ p) (hq : 4 ≤ q)
    (s : Fin q) (hs : 2 ≤ s.val) (j : Fin 5) :
    uPerm p q hp (by omega) (Sum.inr (s, j)) = Sum.inr (s, j) := by
  rcases s with ⟨s, hsq⟩; dsimp only at hs
  rw [uPerm_apply_eq]
  fin_cases j <;> dsimp only <;>
    simp only [aFun, bFun, aInvFun, bInvFun] <;>
    repeat (split_ifs <;> (try omega) <;> try simp only)
  all_goals (simp; try omega)

private lemma uPerm_fix_L0_10 (p q : ℕ) (hp : 1 ≤ p) (hq : 4 ≤ q) :
    uPerm p q hp (by omega) (Sum.inl (⟨0, hp⟩, 10)) = Sum.inl (⟨0, hp⟩, 10) := by
  rw [uPerm_apply_eq]
  repeat (simp only [aFun, bFun, aInvFun, bInvFun]; try (split_ifs <;> try omega))

private lemma uPerm_R0_4_p1 (q : ℕ) (hq : 4 ≤ q) :
    uPerm 1 q (le_refl 1) (by omega) (Sum.inr (⟨0, by omega⟩, 4)) =
      Sum.inr (⟨0, by omega⟩, 3) := by
  rw [uPerm_apply_eq]
  repeat (simp only [aFun, bFun, aInvFun, bInvFun]; try (split_ifs <;> try omega))

private lemma uPerm_R0_3_p1 (q : ℕ) (hq : 4 ≤ q) :
    uPerm 1 q (le_refl 1) (by omega) (Sum.inr (⟨0, by omega⟩, 3)) =
      Sum.inr (⟨0, by omega⟩, 4) := by
  rw [uPerm_apply_eq]
  repeat (simp only [aFun, bFun, aInvFun, bInvFun]; try (split_ifs <;> try omega))

private lemma uPerm_R0_4_ge3 (p q : ℕ) (hp : 3 ≤ p) (hq : 4 ≤ q) :
    uPerm p q (by omega) (by omega) (Sum.inr (⟨0, by omega⟩, 4)) =
      Sum.inl (⟨p - 1, by omega⟩, 3) := by
  rw [uPerm_apply_eq]
  repeat (simp only [aFun, bFun, aInvFun, bInvFun]; try (split_ifs <;> try omega))
  all_goals (simp [Fin.ext_iff]; try omega)

private lemma uPerm_R0_3_ge3 (p q : ℕ) (hp : 3 ≤ p) (hq : 4 ≤ q) :
    uPerm p q (by omega) (by omega) (Sum.inr (⟨0, by omega⟩, 3)) =
      Sum.inr (⟨0, by omega⟩, 4) := by
  rw [uPerm_apply_eq]
  repeat (simp only [aFun, bFun, aInvFun, bInvFun]; try (split_ifs <;> try omega))

private lemma uPerm_L_10 (p q : ℕ) (hp : 3 ≤ p) (hq : 4 ≤ q) (r : Fin p) (hr1 : 1 ≤ r.val) :
    uPerm p q (by omega) (by omega) (Sum.inl (r, 10)) =
      if r.val = 1 then Sum.inl (⟨1, by omega⟩, 6)
      else Sum.inl (⟨r.val - 1, by omega⟩, 3) := by
  rcases r with ⟨r, hrp⟩; dsimp only at hr1 ⊢
  rw [uPerm_apply_eq]
  repeat (simp only [aFun, bFun, aInvFun, bInvFun]; try (split_ifs <;> try omega))
  all_goals (simp [Fin.ext_iff]; try omega)

private lemma uPerm_L_7 (p q : ℕ) (hp : 3 ≤ p) (hq : 4 ≤ q) (r : Fin p) (hr1 : 1 ≤ r.val) :
    uPerm p q (by omega) (by omega) (Sum.inl (r, 7)) = Sum.inl (r, 10) := by
  rcases r with ⟨r, hrp⟩; dsimp only at hr1
  rw [uPerm_apply_eq]
  repeat (simp only [aFun, bFun, aInvFun, bInvFun]; try (split_ifs <;> try omega))
  all_goals (simp [Fin.ext_iff]; try omega)

private lemma uPerm_L_11 (p q : ℕ) (hp : 3 ≤ p) (hq : 4 ≤ q) (r : Fin p) (hr1 : 1 ≤ r.val) :
    uPerm p q (by omega) (by omega) (Sum.inl (r, 11)) = Sum.inl (r, 4) := by
  rcases r with ⟨r, hrp⟩; dsimp only at hr1
  rw [uPerm_apply_eq]
  repeat (simp only [aFun, bFun, aInvFun, bInvFun]; try (split_ifs <;> try omega))
  all_goals (simp [Fin.ext_iff]; try omega)

private lemma uPerm_L_2_next (p q : ℕ) (hp : 3 ≤ p) (hq : 4 ≤ q) (r : Fin p) (hr1 : 1 ≤ r.val) :
    uPerm p q (by omega) (by omega)
      (if h : r.val + 1 < p then Sum.inl (⟨r.val + 1, h⟩, 2) else Sum.inr (⟨0, by omega⟩, 2)) =
      Sum.inl (r, 11) := by
  rcases r with ⟨r, hrp⟩
  by_cases h : r + 1 < p
  · rw [dif_pos h, uPerm_apply_eq]
    repeat (simp only [aFun, bFun, aInvFun, bInvFun]; try (split_ifs <;> try omega))
    all_goals (simp; try omega)
  · rw [dif_neg h, uPerm_apply_eq]
    repeat (simp only [aFun, bFun, aInvFun, bInvFun]; try (split_ifs <;> try omega))
    all_goals (simp [Fin.ext_iff]; try omega)

private lemma uPerm_fix_R1_4 (p q : ℕ) (hp : 1 ≤ p) (hq : 4 ≤ q) :
    uPerm p q hp (by omega) (Sum.inr (⟨1, by omega⟩, 4)) = Sum.inr (⟨1, by omega⟩, 4) := by
  rw [uPerm_apply_eq]
  repeat (simp only [aFun, bFun, aInvFun, bInvFun]; try (split_ifs <;> try omega))

private lemma uPerm_supp_bound (p q : ℕ) (hp : 1 ≤ p) (hq : 4 ≤ q) (x : V p q)
    (hx : uPerm p q hp (by omega) x ≠ x) :
    (∃ t, ∃ ht : t < 10 * p + 8, x = toGiantA p q t (by omega)) ∨
    (∃ r : Fin p, x = Sum.inl (r, 10) ∧ 1 ≤ r.val) ∨
    (∃ r : Fin p, x = Sum.inl (r, 11)) ∨
    x = Sum.inr (⟨0, by omega⟩, 4) := by
  rcases x with ⟨⟨r, hr⟩, ⟨i, hi⟩⟩ | ⟨⟨s, hs⟩, ⟨j, hj⟩⟩
  · by_cases hi10 : i < 10
    · left
      refine ⟨10 * r + (i + 7) % 10, by omega, ?_⟩
      unfold toGiantA
      rw [dif_pos (by omega)]
      simp [Fin.ext_iff]; omega
    · right
      have hi_cases : i = 10 ∨ i = 11 := by omega
      rcases hi_cases with rfl | rfl
      · left
        refine ⟨⟨r, hr⟩, rfl, ?_⟩
        by_contra h0
        dsimp only at h0
        have hr0 : r = 0 := by omega
        subst hr0
        exact hx (uPerm_fix_L0_10 p q hp hq)
      · right; left; exact ⟨⟨r, hr⟩, rfl⟩
  · by_cases hs2 : 2 ≤ s
    · exact absurd (uPerm_fix_R_ge2 p q hp hq ⟨s, hs⟩ hs2 ⟨j, hj⟩) hx
    · by_cases hj4 : j < 4
      · left
        refine ⟨10 * p + 4 * s + j, by omega, ?_⟩
        unfold toGiantA
        rw [dif_neg (by omega)]
        simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq]
        omega
      · have hj_eq : j = 4 := by omega
        subst hj_eq
        have hs_cases : s = 0 ∨ s = 1 := by omega
        rcases hs_cases with rfl | rfl
        · right; right; right; rfl
        · exact absurd (uPerm_fix_R1_4 p q hp hq) hx

/-! #### Generating `Alt(V p q)` from a single 3-cycle -/

private lemma altOn_giantA_of_even_or_odd (p q : ℕ) (hp : 1 ≤ p) (hq : 10 ≤ q)
    {H : Subgroup (Equiv.Perm (V p q))}
    (haH : aPerm p q hp (by omega) ∈ H) (hbH : bPerm p q hp (by omega) ∈ H)
    (t0 : ℕ) (ht0 : t0 < 10 * p + 4 * q)
    (c : V p q) (hc_fix : (aPerm p q hp (by omega) ^ 2) c = c)
    (hc_notG : ∀ t (ht : t < 10 * p + 4 * q), c ≠ toGiantA p q t ht)
    (h3 : cycle3 c (toGiantA p q t0 ht0)
      (toGiantA p q ((t0 + 2) % (10 * p + 4 * q)) (Nat.mod_lt _ (by omega))) ∈ H) :
    AltOn H Set.univ := by
  let a := aPerm p q hp (by omega)
  let b := bPerm p q hp (by omega)
  let L := 10 * p + 4 * q
  have hL_pos : 0 < L := by omega
  have hmod2 : ∀ k, (k % L) % 2 = k % 2 := fun k => by
    have hL2 : L = 2 * (5 * p + 2 * q) := by dsimp only [L]; omega
    rw [hL2, Nat.mod_mul_right_mod]
  have ha2H : a ^ 2 ∈ H := H.pow_mem haH 2
  -- First grow along the parity class of t0 mod 2 in GiantA
  let P (m : ℕ) : Set (V p q) :=
    {c} ∪ {x | ∃ j ≤ m + 1, x = toGiantA p q ((t0 + 2 * j) % L) (Nat.mod_lt _ hL_pos)}
  have hP : ∀ m : ℕ, AltOn H (P m) := by
    intro m
    induction m with
    | zero =>
      intro u v w hu hv hw huv huw hvw
      have hsub : P 0 = {c, toGiantA p q t0 ht0,
          toGiantA p q ((t0 + 2) % L) (Nat.mod_lt _ hL_pos)} := by
        have ht0L : t0 % L = t0 := Nat.mod_eq_of_lt ht0
        ext x; simp only [P, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          Set.mem_insert_iff]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact Or.inl rfl
          · interval_cases j
            · right; left; simp [ht0L]
            · right; right; rfl
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨0, by omega, by simp [ht0L]⟩
          · exact Or.inr ⟨1, by omega, rfl⟩
      rw [hsub] at hu hv hw
      set x0 := toGiantA p q t0 ht0
      set x2 := toGiantA p q ((t0 + 2) % L) (Nat.mod_lt _ hL_pos)
      have h02 : x0 ≠ x2 := by
        intro heq
        have h1 := toGiantA_injective p q ht0 (Nat.mod_lt _ hL_pos) heq
        by_cases h2 : t0 + 2 < L
        · rw [Nat.mod_eq_of_lt h2] at h1; omega
        · have h3' : (t0 + 2) % L = t0 + 2 - L := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by dsimp only [L] at *; omega)]
          dsimp only [L] at *; omega
      have hc0 : c ≠ x0 := hc_notG t0 ht0
      have hc2 : c ≠ x2 := hc_notG _ _
      have h3i : cycle3 x0 c x2 ∈ H := by
        rw [← cycle3_inv hc0 hc2 h02]; exact H.inv_mem h3
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv hw
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
        rcases hw with hw | hw | hw <;>
        (rw [hu] at huv huw ⊢; rw [hv] at huv hvw ⊢; rw [hw] at huw hvw ⊢) <;>
        (try exact absurd rfl huv) <;> (try exact absurd rfl huw) <;> (try exact absurd rfl hvw)
      · exact h3
      · rw [cycle3_rot hc2 hc0 h02.symm, cycle3_rot h02.symm hc2.symm hc0.symm]; exact h3i
      · exact h3i
      · rw [← cycle3_rot hc0 hc2 h02]; exact h3
      · rw [cycle3_rot hc2.symm h02.symm hc0]; exact h3
      · rw [cycle3_rot h02.symm hc2.symm hc0.symm]; exact h3i
    | succ m ih =>
      have hstep := altOn_union_image ih ha2H
        (x₁ := c) (x₂ := toGiantA p q ((t0 + 2 * m) % L) (Nat.mod_lt _ hL_pos))
        (Or.inl rfl) (Or.inr ⟨m, by omega, rfl⟩) (hc_notG _ _)
        (by rw [hc_fix]; exact Or.inl rfl)
        (by
          rw [aPerm_pow_toGiantA]
          refine Or.inr ⟨m + 1, by omega, ?_⟩
          congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; ring_nf)
      refine altOn_mono hstep ?_
      rintro x (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · by_cases hjm : j ≤ m + 1
        · exact Or.inl (Or.inr ⟨j, hjm, rfl⟩)
        · have hj_eq : j = m + 2 := by omega
          subst hj_eq
          refine Or.inr ⟨toGiantA p q ((t0 + 2 * (m + 1)) % L) (Nat.mod_lt _ hL_pos),
            Or.inr ⟨m + 1, le_refl _, rfl⟩, ?_⟩
          rw [aPerm_pow_toGiantA]
          congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; ring_nf
  -- S_par: all vertices in GiantA with same parity as t0
  let S_par : Set (V p q) :=
    {x | ∃ t, ∃ ht : t < L, t % 2 = t0 % 2 ∧ x = toGiantA p q t ht}
  have hS_par : AltOn H S_par := by
    refine altOn_mono (hP (L / 2)) ?_
    rintro x ⟨t, ht, hpar, rfl⟩
    right
    by_cases hle : t0 ≤ t
    · refine ⟨(t - t0) / 2, by dsimp only [L] at *; omega, ?_⟩
      congr 1
      have : t0 + 2 * ((t - t0) / 2) = t := by omega
      rw [this, Nat.mod_eq_of_lt ht]
    · refine ⟨(L + t - t0) / 2, by dsimp only [L] at *; omega, ?_⟩
      congr 1
      have : t0 + 2 * ((L + t - t0) / 2) = L + t := by dsimp only [L] at *; omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt ht]
  -- Now cross to the opposite parity in GiantA using b or b⁻¹ on B5 blocks 2, 3!
  have hR_pos : ∀ (s j : ℕ) (hs : s < q) (hj : j < 4),
      toGiantA p q (10 * p + 4 * s + j) (by omega) = Sum.inr (⟨s, hs⟩, ⟨j, by omega⟩) := by
    intro s j hs hj
    unfold toGiantA
    rw [dif_neg (by omega)]
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq]; omega
  have hex_opp : ∃ t1 : ℕ, ∃ ht1 : t1 < L, t1 % 2 ≠ t0 % 2 ∧
      AltOn H (insert (toGiantA p q t1 ht1) S_par) := by
    by_cases hpar0 : t0 % 2 = 0
    · -- S_par contains all R(s, 0) and R(s, 2). Use b⁻¹: fixes R(2,0), R(3,0), sends R(2,2) -> R(2,3) (odd)!
      have h20 : Sum.inr (⟨2, by omega⟩, (0 : Fin 5)) ∈ S_par :=
        ⟨10 * p + 8, by omega, by omega, (hR_pos 2 0 (by omega) (by omega)).symm⟩
      have h30 : Sum.inr (⟨3, by omega⟩, (0 : Fin 5)) ∈ S_par :=
        ⟨10 * p + 12, by omega, by omega, (hR_pos 3 0 (by omega) (by omega)).symm⟩
      have h22 : Sum.inr (⟨2, by omega⟩, (2 : Fin 5)) ∈ S_par :=
        ⟨10 * p + 10, by omega, by omega, (hR_pos 2 2 (by omega) (by omega)).symm⟩
      have hbi20 : b⁻¹ (Sum.inr (⟨2, by omega⟩, (0 : Fin 5))) = Sum.inr (⟨2, by omega⟩, 0) := rfl
      have hbi30 : b⁻¹ (Sum.inr (⟨3, by omega⟩, (0 : Fin 5))) = Sum.inr (⟨3, by omega⟩, 0) := rfl
      have hbi22 : b⁻¹ (Sum.inr (⟨2, by omega⟩, (2 : Fin 5))) = Sum.inr (⟨2, by omega⟩, 3) := rfl
      have hun := altOn_union_image hS_par (H.inv_mem hbH) h20 h30 (by simp)
        (by rw [hbi20]; exact h20) (by rw [hbi30]; exact h30)
      refine ⟨10 * p + 11, by omega, by omega, altOn_mono hun ?_⟩
      rintro x (rfl | hx)
      · exact Or.inr ⟨_, h22, hbi22.trans (hR_pos 2 3 (by omega) (by omega)).symm⟩
      · exact Or.inl hx
    · -- S_par contains all R(s, 1) and R(s, 3). Use b: sends R(2,1)->R(2,3), R(3,1)->R(3,3), R(2,3)->R(2,2) (even)!
      have h21 : Sum.inr (⟨2, by omega⟩, (1 : Fin 5)) ∈ S_par :=
        ⟨10 * p + 9, by omega, by omega, (hR_pos 2 1 (by omega) (by omega)).symm⟩
      have h31 : Sum.inr (⟨3, by omega⟩, (1 : Fin 5)) ∈ S_par :=
        ⟨10 * p + 13, by omega, by omega, (hR_pos 3 1 (by omega) (by omega)).symm⟩
      have h23 : Sum.inr (⟨2, by omega⟩, (3 : Fin 5)) ∈ S_par :=
        ⟨10 * p + 11, by omega, by omega, (hR_pos 2 3 (by omega) (by omega)).symm⟩
      have h33 : Sum.inr (⟨3, by omega⟩, (3 : Fin 5)) ∈ S_par :=
        ⟨10 * p + 15, by omega, by omega, (hR_pos 3 3 (by omega) (by omega)).symm⟩
      have hb21 : b (Sum.inr (⟨2, by omega⟩, (1 : Fin 5))) = Sum.inr (⟨2, by omega⟩, 3) := rfl
      have hb31 : b (Sum.inr (⟨3, by omega⟩, (1 : Fin 5))) = Sum.inr (⟨3, by omega⟩, 3) := rfl
      have hb23 : b (Sum.inr (⟨2, by omega⟩, (3 : Fin 5))) = Sum.inr (⟨2, by omega⟩, 2) := rfl
      have hun := altOn_union_image hS_par hbH h21 h31 (by simp)
        (by rw [hb21]; exact h23) (by rw [hb31]; exact h33)
      refine ⟨10 * p + 10, by omega, by omega, altOn_mono hun ?_⟩
      rintro x (rfl | hx)
      · exact Or.inr ⟨_, h23, hb23.trans (hR_pos 2 2 (by omega) (by omega)).symm⟩
      · exact Or.inl hx
  rcases hex_opp with ⟨t1, ht1, hpar1, hS1⟩
  -- Now grow the opposite parity class along a^2!
  let Q (m : ℕ) : Set (V p q) :=
    S_par ∪ {x | ∃ j ≤ m, x = toGiantA p q ((t1 + 2 * j) % L) (Nat.mod_lt _ hL_pos)}
  have hQ : ∀ m : ℕ, AltOn H (Q m) := by
    intro m
    induction m with
    | zero =>
      refine altOn_mono hS1 ?_
      rintro x (hx | ⟨j, hj, rfl⟩)
      · exact Or.inr hx
      · have hj0 : j = 0 := by omega
        have ht1L : t1 % L = t1 := Nat.mod_eq_of_lt ht1
        subst hj0; simp [ht1L]
    | succ m ih =>
      have hx1 : toGiantA p q t0 ht0 ∈ Q m :=
        Or.inl ⟨t0, ht0, rfl, rfl⟩
      have hx2 : toGiantA p q ((t0 + 2) % L) (Nat.mod_lt _ hL_pos) ∈ Q m :=
        Or.inl ⟨(t0 + 2) % L, Nat.mod_lt _ hL_pos, by rw [hmod2]; omega, rfl⟩
      have h02' : toGiantA p q t0 ht0 ≠ toGiantA p q ((t0 + 2) % L) (Nat.mod_lt _ hL_pos) := by
        intro heq
        have h1 := toGiantA_injective p q ht0 (Nat.mod_lt _ hL_pos) heq
        by_cases h2 : t0 + 2 < L
        · rw [Nat.mod_eq_of_lt h2] at h1; omega
        · have h3' : (t0 + 2) % L = t0 + 2 - L := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by dsimp only [L] at *; omega)]
          dsimp only [L] at *; omega
      have hstep := altOn_union_image ih ha2H hx1 hx2 h02'
        (by rw [aPerm_pow_toGiantA]; exact Or.inl ⟨_, Nat.mod_lt _ hL_pos, by rw [hmod2]; omega, rfl⟩)
        (by rw [aPerm_pow_toGiantA]; exact Or.inl ⟨_, Nat.mod_lt _ hL_pos, by rw [hmod2, Nat.add_mod, hmod2]; omega, rfl⟩)
      refine altOn_mono hstep ?_
      rintro x (hx | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl hx)
      · by_cases hjm : j ≤ m
        · exact Or.inl (Or.inr ⟨j, hjm, rfl⟩)
        · have hj_eq : j = m + 1 := by omega
          subst hj_eq
          refine Or.inr ⟨toGiantA p q ((t1 + 2 * m) % L) (Nat.mod_lt _ hL_pos),
            Or.inr ⟨m, le_refl _, rfl⟩, ?_⟩
          rw [aPerm_pow_toGiantA]
          congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; ring_nf
  -- GiantA is covered by Q (L / 2)
  let GiantA : Set (V p q) := {x | ∃ t, ∃ ht : t < L, x = toGiantA p q t ht}
  have hGiantA : AltOn H GiantA := by
    refine altOn_mono (hQ (L / 2)) ?_
    rintro x ⟨t, ht, rfl⟩
    by_cases hpar : t % 2 = t0 % 2
    · exact Or.inl ⟨t, ht, hpar, rfl⟩
    · right
      have hpar' : t % 2 = t1 % 2 := by omega
      by_cases hle : t1 ≤ t
      · refine ⟨(t - t1) / 2, by dsimp only [L] at *; omega, ?_⟩
        congr 1
        have : t1 + 2 * ((t - t1) / 2) = t := by omega
        rw [this, Nat.mod_eq_of_lt ht]
      · refine ⟨(L + t - t1) / 2, by dsimp only [L] at *; omega, ?_⟩
        congr 1
        have : t1 + 2 * ((L + t - t1) / 2) = L + t := by dsimp only [L] at *; omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt ht]
  -- Finally, one application of b⁻¹ swallows ALL remaining vertices (L(r,10), L(r,11), R(s,4))!
  have h20 : Sum.inr (⟨2, by omega⟩, (0 : Fin 5)) ∈ GiantA :=
    ⟨10 * p + 8, by omega, (hR_pos 2 0 (by omega) (by omega)).symm⟩
  have h30 : Sum.inr (⟨3, by omega⟩, (0 : Fin 5)) ∈ GiantA :=
    ⟨10 * p + 12, by omega, (hR_pos 3 0 (by omega) (by omega)).symm⟩
  have hbi20 : b⁻¹ (Sum.inr (⟨2, by omega⟩, (0 : Fin 5))) = Sum.inr (⟨2, by omega⟩, 0) := rfl
  have hbi30 : b⁻¹ (Sum.inr (⟨3, by omega⟩, (0 : Fin 5))) = Sum.inr (⟨3, by omega⟩, 0) := rfl
  have hfinal := altOn_union_image hGiantA (H.inv_mem hbH) h20 h30 (by simp)
    (by rw [hbi20]; exact h20) (by rw [hbi30]; exact h30)
  refine altOn_mono hfinal ?_
  intro x _
  rcases x with ⟨⟨r, hr⟩, ⟨i, hi⟩⟩ | ⟨⟨s, hs⟩, ⟨j, hj⟩⟩
  · by_cases hi10 : i < 10
    · left
      refine ⟨10 * r + (i + 7) % 10, by omega, ?_⟩
      unfold toGiantA; rw [dif_pos (by omega)]
      simp [Fin.ext_iff]; omega
    · right
      have hic : i = 10 ∨ i = 11 := by omega
      rcases hic with rfl | rfl
      · refine ⟨Sum.inl (⟨r, hr⟩, 4), ⟨10 * r + 1, by omega, ?_⟩, rfl⟩
        unfold toGiantA; rw [dif_pos (by omega)]
        simp [Fin.ext_iff]; omega
      · refine ⟨Sum.inl (⟨r, hr⟩, 5), ⟨10 * r + 2, by omega, ?_⟩, rfl⟩
        unfold toGiantA; rw [dif_pos (by omega)]
        simp [Fin.ext_iff]; omega
  · by_cases hj4 : j < 4
    · left; exact ⟨10 * p + 4 * s + j, by omega, (hR_pos s j hs hj4).symm⟩
    · have hj_eq : j = 4 := by omega
      subst hj_eq
      right
      exact ⟨Sum.inr (⟨s, hs⟩, 1), ⟨10 * p + 4 * s + 1, by omega, (hR_pos s 1 hs (by omega)).symm⟩, rfl⟩

/-! #### Extracting the single 3-cycle and proving `Subgroup.closure {a, b} = alternatingGroup (V p q)` -/

private lemma closure_eq_alt_p1 (q : ℕ) (hq : 20 ≤ q) :
    Subgroup.closure ({aPerm 1 q (le_refl 1) (by omega),
                       bPerm 1 q (le_refl 1) (by omega)} : Set (Equiv.Perm (V 1 q))) =
      alternatingGroup (V 1 q) := by
  let a := aPerm 1 q (le_refl 1) (by omega)
  let b := bPerm 1 q (le_refl 1) (by omega)
  let H := Subgroup.closure ({a, b} : Set (Equiv.Perm (V 1 q)))
  have haH : a ∈ H := Subgroup.subset_closure (by simp)
  have hbH : b ∈ H := Subgroup.subset_closure (by simp)
  have hH_le : H ≤ alternatingGroup (V 1 q) := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact Equiv.Perm.mem_alternatingGroup.mpr (sign_aPerm 1 q (le_refl 1) (by omega) ⟨0, rfl⟩)
    · exact Equiv.Perm.mem_alternatingGroup.mpr (sign_bPerm 1 q (le_refl 1) (by omega) ⟨0, rfl⟩)
  apply altOn_univ_eq_alternating hH_le
  let u := uPerm 1 q (le_refl 1) (by omega)
  have huH : u ∈ H := by
    have ha4 : a ^ 4 ∈ H := H.pow_mem haH 4
    have hb4 : b ^ 4 ∈ H := H.pow_mem hbH 4
    exact H.mul_mem (H.mul_mem (H.mul_mem ha4 hb4) (H.inv_mem ha4)) (H.inv_mem hb4)
  -- t3 = [u, a^19 * u * a^(-19)] = cycle3 R(0,4) R(0,3) (toGiantA 32)
  let ak := a ^ 19
  let ua := ak * u * ak⁻¹
  have huaH : ua ∈ H := H.mul_mem (H.mul_mem (H.pow_mem haH 19) huH) (H.inv_mem (H.pow_mem haH 19))
  let L := 10 * 1 + 4 * q
  have hL : 90 ≤ L := by omega
  have hu_R4 : u (Sum.inr (⟨0, by omega⟩, 4)) = Sum.inr (⟨0, by omega⟩, 3) := uPerm_R0_4_p1 q (by omega)
  have hu_R3 : u (Sum.inr (⟨0, by omega⟩, 3)) = Sum.inr (⟨0, by omega⟩, 4) := uPerm_R0_3_p1 q (by omega)
  have hR3_G : Sum.inr (⟨0, by omega⟩, (3 : Fin 5)) = toGiantA 1 q 13 (by omega) := by
    unfold toGiantA; rw [dif_neg (by omega)]; rfl
  have hua_R4 : ua (Sum.inr (⟨0, by omega⟩, 4)) = toGiantA 1 q 32 (by omega) := by
    have hfix : ak⁻¹ (Sum.inr (⟨0, by omega⟩, 4)) = Sum.inr (⟨0, by omega⟩, 4) :=
      Equiv.Perm.inv_eq_iff_eq.mpr (aPerm_pow_R4 1 q (le_refl 1) (by omega) ⟨0, by omega⟩ 19).symm
    dsimp only [ua]
    rw [perm_conj_apply, hfix, hu_R4, hR3_G, aPerm_pow_toGiantA]
    congr 1; exact Nat.mod_eq_of_lt (by omega)
  have hI : ∀ x : V 1 q, x = Sum.inr (⟨0, by omega⟩, 4) ↔ u x ≠ x ∧ ua x ≠ x := by
    intro x
    constructor
    · rintro rfl
      refine ⟨by rw [hu_R4]; simp,
              by rw [hua_R4]; exact toGiantA_ne_R4 1 q ⟨0, by omega⟩ 32 (by omega)⟩
    · rintro ⟨hux, huax⟩
      have h1 := uPerm_supp_bound 1 q (le_refl 1) (by omega) x hux
      have huax' : u (ak⁻¹ x) ≠ ak⁻¹ x := fun h => huax (by
        dsimp only [ua]; rw [perm_conj_apply, h, perm_apply_inv])
      have h2 := uPerm_supp_bound 1 q (le_refl 1) (by omega) (ak⁻¹ x) huax'
      have hnot : ∀ t (ht : t < 18), ¬ (ak (toGiantA 1 q t (by omega)) = x ∧
          (∃ t', ∃ ht' : t' < 18, x = toGiantA 1 q t' (by omega))) := by
        rintro t ht ⟨hx1, t', ht', hx2⟩
        rw [aPerm_pow_toGiantA, hx2] at hx1
        have := toGiantA_injective 1 q (Nat.mod_lt _ (by omega)) (by omega) hx1
        rw [Nat.mod_eq_of_lt (by omega)] at this
        omega
      rcases h1 with ⟨t', ht', hxG⟩ | ⟨⟨r, hr⟩, rfl, hr1⟩ | ⟨⟨r, hr⟩, rfl⟩ | rfl
      · exfalso
        rcases h2 with ⟨t, ht, hax⟩ | ⟨⟨r, hr⟩, _, hr1⟩ | ⟨⟨r, hr⟩, hax⟩ | hax
        · have hx1 : ak (toGiantA 1 q t (by omega)) = x := by
            rw [← hax, perm_apply_inv]
          exact hnot t ht ⟨hx1, t', ht', hxG⟩
        · omega
        · have hx1 : ak (Sum.inl (⟨r, hr⟩, 11)) = x := by rw [← hax, perm_apply_inv]
          rw [aPerm_pow_L11, if_neg (by decide), hxG] at hx1
          exact toGiantA_ne_L10 1 q ⟨r, hr⟩ t' (by omega) hx1.symm
        · have hx1 : ak (Sum.inr (⟨0, by omega⟩, 4)) = x := by
            rw [← hax, perm_apply_inv]
          rw [aPerm_pow_R4, hxG] at hx1
          exact toGiantA_ne_R4 1 q ⟨0, by omega⟩ t' (by omega) hx1.symm
      · omega
      · exfalso
        have hr0 : r = 0 := by omega
        subst hr0
        have hak_inv : ak⁻¹ (Sum.inl (⟨0, hr⟩, 11)) = Sum.inl (⟨0, hr⟩, 10) := by
          rw [Equiv.Perm.inv_eq_iff_eq, aPerm_pow_L10, if_neg (by decide)]
        rw [hak_inv] at huax'
        exact huax' (uPerm_fix_L0_10 1 q (le_refl 1) (by omega))
      · rfl
  let t3 := u * ua * u⁻¹ * ua⁻¹
  have ht3H : t3 ∈ H := H.mul_mem (H.mul_mem (H.mul_mem huH huaH) (H.inv_mem huH)) (H.inv_mem huaH)
  have ht3_eq : t3 = cycle3 (Sum.inr (⟨0, by omega⟩, 4)) (toGiantA 1 q 13 (by omega))
      (toGiantA 1 q 32 (by omega)) := by
    have := comm_singleton_eq_cycle3 u ua (Sum.inr (⟨0, by omega⟩, 4)) hI
    rwa [hu_R4, hR3_G, hua_R4] at this
  -- Now s = [t3, a^2 * t3 * a^(-2)] = cycle3 R(0,4) (toGiantA 13) (toGiantA 15)
  let t3a2 := a ^ 2 * t3 * (a ^ 2)⁻¹
  have ht3a2H : t3a2 ∈ H :=
    H.mul_mem (H.mul_mem (H.pow_mem haH 2) ht3H) (H.inv_mem (H.pow_mem haH 2))
  have ht3a2_eq : t3a2 = cycle3 (Sum.inr (⟨0, by omega⟩, 4)) (toGiantA 1 q 15 (by omega))
      (toGiantA 1 q 34 (by omega)) := by
    dsimp only [t3a2]
    rw [ht3_eq, conj_cycle3, aPerm_pow_R4, aPerm_pow_toGiantA, aPerm_pow_toGiantA]
    simp only [Nat.mod_eq_of_lt (show 13 + 2 < 10 * 1 + 4 * q by omega),
      Nat.mod_eq_of_lt (show 32 + 2 < 10 * 1 + 4 * q by omega)]
  have hdisj_G : ∀ t₁ t₂ (h₁ : t₁ < L) (h₂ : t₂ < L), t₁ ≠ t₂ →
      toGiantA 1 q t₁ h₁ ≠ toGiantA 1 q t₂ h₂ :=
    fun t₁ t₂ h₁ h₂ hne heq => hne (toGiantA_injective 1 q h₁ h₂ heq)
  have hR4_notG : ∀ t (ht : t < L), Sum.inr (⟨0, by omega⟩, (4 : Fin 5)) ≠ toGiantA 1 q t ht :=
    fun t ht => (toGiantA_ne_R4 1 q ⟨0, by omega⟩ t ht).symm
  have hI2 : ∀ x : V 1 q, x = Sum.inr (⟨0, by omega⟩, 4) ↔ t3 x ≠ x ∧ t3a2 x ≠ x := by
    intro x
    have h13_32 : toGiantA 1 q 13 (by omega) ≠ toGiantA 1 q 32 (by omega) :=
      hdisj_G 13 32 _ _ (by omega)
    have h15_34 : toGiantA 1 q 15 (by omega) ≠ toGiantA 1 q 34 (by omega) :=
      hdisj_G 15 34 _ _ (by omega)
    constructor
    · rintro rfl
      rw [ht3_eq, ht3a2_eq, cycle3_apply_a (hR4_notG 13 _) (hR4_notG 32 _) h13_32,
        cycle3_apply_a (hR4_notG 15 _) (hR4_notG 34 _) h15_34]
      exact ⟨(hR4_notG 13 _).symm, (hR4_notG 15 _).symm⟩
    · rintro ⟨h1, h2⟩
      by_contra hx4
      rw [ht3_eq] at h1; rw [ht3a2_eq] at h2
      by_cases hx13 : x = toGiantA 1 q 13 (by omega)
      · subst hx13
        exact h2 (cycle3_apply_other hx4 (hdisj_G 13 15 _ _ (by omega))
          (hdisj_G 13 34 _ _ (by omega)))
      · by_cases hx32 : x = toGiantA 1 q 32 (by omega)
        · subst hx32
          exact h2 (cycle3_apply_other hx4 (hdisj_G 32 15 _ _ (by omega))
            (hdisj_G 32 34 _ _ (by omega)))
        · exact h1 (cycle3_apply_other hx4 hx13 hx32)
  have hsH : t3 * t3a2 * t3⁻¹ * t3a2⁻¹ ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem ht3H ht3a2H) (H.inv_mem ht3H)) (H.inv_mem ht3a2H)
  rw [comm_singleton_eq_cycle3 t3 t3a2 (Sum.inr (⟨0, by omega⟩, 4)) hI2] at hsH
  rw [ht3_eq, ht3a2_eq,
    cycle3_apply_a (hR4_notG 13 _) (hR4_notG 32 _) (hdisj_G 13 32 _ _ (by omega)),
    cycle3_apply_a (hR4_notG 15 _) (hR4_notG 34 _) (hdisj_G 15 34 _ _ (by omega))] at hsH
  refine altOn_giantA_of_even_or_odd 1 q (le_refl 1) (by omega) haH hbH 13 (by omega)
    (Sum.inr (⟨0, by omega⟩, 4)) (aPerm_pow_R4 1 q (le_refl 1) (by omega) ⟨0, by omega⟩ 2)
    hR4_notG ?_
  simpa [Nat.mod_eq_of_lt (show 13 + 2 < 10 * 1 + 4 * q by omega)] using hsH

private def wPerm (p q : ℕ) (hp : 3 ≤ p) (hq : 30 * p + 60 ≤ q) : Equiv.Perm (V p q) :=
  let a := aPerm p q (by omega) (by omega)
  let u := uPerm p q (by omega) (by omega)
  let ak := a ^ (10 * p + 13)
  let ua := ak * u * ak⁻¹
  u * ua * u⁻¹ * ua⁻¹

private lemma wPerm_ge3_spec (p q : ℕ) (hp : 3 ≤ p) (hodd : Odd p) (hq : 30 * p + 60 ≤ q) :
    let u := uPerm p q (by omega) (by omega)
    let w := wPerm p q hp hq
    let cPt (r : ℕ) (hr : r < p) : V p q := Sum.inr (⟨(5 * r + 7) / 2, by omega⟩, 0)
    (∀ (r : ℕ) (_ : 1 ≤ r) (hrp : r < p), r % 2 = 1 →
      w (cPt r hrp) = Sum.inl (⟨r, hrp⟩, 10) ∧
      w⁻¹ (cPt r hrp) = u (Sum.inl (⟨r, hrp⟩, 10))) ∧
    (∀ x, w x ≠ x →
      (∃ t, ∃ ht : t < 20 * p + 41, x = toGiantB p q t (by omega)) ∨
      (∃ r : Fin p, x = Sum.inl (r, 3)) ∨
      (∃ r : ℕ, ∃ _ : 1 ≤ r, ∃ hrp : r < p, r % 2 = 1 ∧ x = cPt r hrp)) := by
  intro u w cPt
  let a := aPerm p q (by omega) (by omega)
  let L := 10 * p + 4 * q
  have hL : 130 * p + 240 ≤ L := by omega
  have hR_toGA : ∀ (s : ℕ) (j : Fin 5) (hs : s < q) (hj : j.val < 4),
      Sum.inr (⟨s, hs⟩, j) = toGiantA p q (10 * p + 4 * s + j.val) (by omega) := by
    intro s ⟨j, hjl⟩ hs hj; dsimp only at hj
    unfold toGiantA; rw [dif_neg (by omega)]
    simp [Fin.ext_iff]; omega
  have hL_toGA : ∀ (r : ℕ) (i : Fin 12) (hr : r < p) (hi : i.val < 10),
      Sum.inl (⟨r, hr⟩, i) = toGiantA p q (10 * r + (i.val + 7) % 10) (by omega) := by
    intro r ⟨i, hil⟩ hr hi; dsimp only at hi
    unfold toGiantA; rw [dif_pos (by omega)]
    simp [Fin.ext_iff]; omega
  -- Step 1: w = [u, a^k * u * a^(-k)] with k = 10 * p + 13 (odd!)
  let k := 10 * p + 13
  let ak := a ^ k
  let ua := ak * u * ak⁻¹
  -- Intersection I = {R(0,4)} ∪ {L(r,10), L(r,11) | 1 ≤ r < p}
  let I : Set (V p q) :=
    {x | x = Sum.inr (⟨0, by omega⟩, 4) ∨
      (∃ r : Fin p, 1 ≤ r.val ∧ (x = Sum.inl (r, 10) ∨ x = Sum.inl (r, 11)))}
  have hk_odd : k % 2 = 1 := by omega
  have hI_u_in_GA : ∀ c ∈ I,
      (∃ t, ∃ ht : t < 10 * p + 8, u c = toGiantA p q t (by omega)) ∧
      (∃ t, ∃ ht : t < 10 * p + 8, u⁻¹ c = toGiantA p q t (by omega)) := by
    intro c hc
    rcases hc with rfl | ⟨⟨r, hrp⟩, hr1, rfl | rfl⟩
    · refine ⟨⟨10 * (p - 1), by omega, ?_⟩, ⟨10 * p + 3, by omega, ?_⟩⟩
      · rw [uPerm_R0_4_ge3 p q hp (by omega), hL_toGA (p - 1) 3 (by omega) (by decide)]
        congr 1
      · rw [Equiv.Perm.inv_eq_iff_eq]
        have h := uPerm_R0_3_ge3 p q hp (by omega)
        rw [hR_toGA 0 3 (by omega) (by decide)] at h
        convert h.symm using 2; congr 1
    · refine ⟨?_, ⟨10 * r + 4, by omega, ?_⟩⟩
      · rw [uPerm_L_10 p q hp (by omega) ⟨r, hrp⟩ hr1]
        split_ifs with hr1'
        · refine ⟨13, by omega, ?_⟩
          rw [hL_toGA 1 6 (by omega) (by decide)]; congr 1
        · refine ⟨10 * (r - 1), by omega, ?_⟩
          rw [hL_toGA (r - 1) 3 (by omega) (by decide)]; congr 1
      · rw [Equiv.Perm.inv_eq_iff_eq]
        have h := uPerm_L_7 p q hp (by omega) ⟨r, hrp⟩ hr1
        rw [hL_toGA r 7 hrp (by decide)] at h
        convert h.symm using 2; congr 1
    · refine ⟨⟨10 * r + 1, by omega, ?_⟩, ?_⟩
      · rw [uPerm_L_11 p q hp (by omega) ⟨r, hrp⟩ hr1, hL_toGA r 4 hrp (by decide)]
        congr 1
      · by_cases hrnext : r + 1 < p
        · refine ⟨10 * (r + 1) + 9, by omega, ?_⟩
          rw [Equiv.Perm.inv_eq_iff_eq]
          have h := uPerm_L_2_next p q hp (by omega) ⟨r, hrp⟩ hr1
          rw [dif_pos hrnext, hL_toGA (r + 1) 2 hrnext (by decide)] at h
          convert h.symm using 2; congr 1
        · refine ⟨10 * p + 2, by omega, ?_⟩
          rw [Equiv.Perm.inv_eq_iff_eq]
          have h := uPerm_L_2_next p q hp (by omega) ⟨r, hrp⟩ hr1
          rw [dif_neg hrnext, hR_toGA 0 2 (by omega) (by decide)] at h
          convert h.symm using 2; congr 1
  have hak_I : ∀ c ∈ I, ak⁻¹ c ∈ I := by
    intro c hc
    rcases hc with rfl | ⟨⟨r, hrp⟩, hr1, rfl | rfl⟩
    · left; exact Equiv.Perm.inv_eq_iff_eq.mpr
        (aPerm_pow_R4 p q (by omega) (by omega) ⟨0, by omega⟩ k).symm
    · right; refine ⟨⟨r, hrp⟩, hr1, Or.inr ?_⟩
      exact Equiv.Perm.inv_eq_iff_eq.mpr
        (by rw [aPerm_pow_L11, if_neg (by omega)])
    · right; refine ⟨⟨r, hrp⟩, hr1, Or.inl ?_⟩
      exact Equiv.Perm.inv_eq_iff_eq.mpr
        (by rw [aPerm_pow_L10, if_neg (by omega)])
  have hGA_not_I : ∀ (t : ℕ) (ht : t < L), toGiantA p q t ht ∉ I := by
    intro t ht hmem
    rcases hmem with heq | ⟨r, _, heq | heq⟩
    · exact toGiantA_ne_R4 p q ⟨0, by omega⟩ t ht heq
    · exact toGiantA_ne_L10 p q r t ht heq
    · exact toGiantA_ne_L11 p q r t ht heq
  have hI_iff : ∀ x, x ∈ I ↔ u x ≠ x ∧ ua x ≠ x := by
    intro x
    constructor
    · intro hx
      have hux : u x ≠ x := by
        rcases (hI_u_in_GA x hx).1 with ⟨t, ht, heq⟩
        intro h; rw [h] at heq; exact hGA_not_I t (by omega) (heq ▸ hx)
      have huax : ua x ≠ x := by
        intro h
        have h1 : u (ak⁻¹ x) = ak⁻¹ x := by
          have : ak (u (ak⁻¹ x)) = ak (ak⁻¹ x) := by
            rw [← perm_conj_apply ak u x]; dsimp only [ua] at h; rw [h, perm_apply_inv]
          exact ak.injective this
        rcases (hI_u_in_GA (ak⁻¹ x) (hak_I x hx)).1 with ⟨t, ht, heq⟩
        rw [h1] at heq; exact hGA_not_I t (by omega) (heq ▸ hak_I x hx)
      exact ⟨hux, huax⟩
    · rintro ⟨hux, huax⟩
      have h1 := uPerm_supp_bound p q (by omega) (by omega) x hux
      have huax' : u (ak⁻¹ x) ≠ ak⁻¹ x := fun h => huax (by
        dsimp only [ua]; rw [perm_conj_apply, h, perm_apply_inv])
      have h2 := uPerm_supp_bound p q (by omega) (by omega) (ak⁻¹ x) huax'
      rcases h1 with ⟨t', ht', hxG⟩ | ⟨r, rfl, hr1⟩ | ⟨⟨r, hr⟩, rfl⟩ | rfl
      · exfalso
        rcases h2 with ⟨t, ht, hax⟩ | ⟨r, hax, _⟩ | ⟨r, hax⟩ | hax
        · have hx1 : ak (toGiantA p q t (by omega)) = x := by
            rw [← hax, perm_apply_inv]
          rw [aPerm_pow_toGiantA, hxG] at hx1
          have := toGiantA_injective p q (Nat.mod_lt _ (by omega)) (by omega) hx1
          rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        · have hx1 : ak (Sum.inl (r, 10)) = x := by rw [← hax, perm_apply_inv]
          rw [aPerm_pow_L10, if_neg (by omega), hxG] at hx1
          exact toGiantA_ne_L11 p q r t' (by omega) hx1.symm
        · have hx1 : ak (Sum.inl (r, 11)) = x := by rw [← hax, perm_apply_inv]
          rw [aPerm_pow_L11, if_neg (by omega), hxG] at hx1
          exact toGiantA_ne_L10 p q r t' (by omega) hx1.symm
        · have hx1 : ak (Sum.inr (⟨0, by omega⟩, 4)) = x := by
            rw [← hax, perm_apply_inv]
          rw [aPerm_pow_R4, hxG] at hx1
          exact toGiantA_ne_R4 p q ⟨0, by omega⟩ t' (by omega) hx1.symm
      · exact Or.inr ⟨r, hr1, Or.inl rfl⟩
      · by_cases hr1 : 1 ≤ r
        · exact Or.inr ⟨⟨r, hr⟩, hr1, Or.inr rfl⟩
        · exfalso
          have hr0 : r = 0 := by omega
          subst hr0
          have hak_inv : ak⁻¹ (Sum.inl (⟨0, hr⟩, 11)) = Sum.inl (⟨0, hr⟩, 10) := by
            rw [Equiv.Perm.inv_eq_iff_eq, aPerm_pow_L10, if_neg (by omega)]
          rw [hak_inv] at huax'
          exact huax' (uPerm_fix_L0_10 p q (by omega) (by omega))
      · exact Or.inl rfl
  have hI_disj : ∀ c ∈ I,
      ua (u c) = u c ∧ ua (u⁻¹ c) = u⁻¹ c ∧ u (ua c) = ua c ∧ u (ua⁻¹ c) = ua⁻¹ c := by
    have hfix_ua : ∀ t (ht : t < 10 * p + 8), ua (toGiantA p q t (by omega)) = toGiantA p q t (by omega) := by
      intro t ht
      by_contra hne
      have hne' : u (ak⁻¹ (toGiantA p q t (by omega))) ≠ ak⁻¹ (toGiantA p q t (by omega)) :=
        fun h => hne (by dsimp only [ua]; rw [perm_conj_apply, h, perm_apply_inv])
      have hsub := uPerm_supp_bound p q (by omega) (by omega) _ hne'
      rcases hsub with ⟨t', ht', heq⟩ | ⟨r, heq, _⟩ | ⟨r, heq⟩ | heq
      · have h1 : ak (toGiantA p q t' (by omega)) = toGiantA p q t (by omega) := by
          rw [← heq, perm_apply_inv]
        rw [aPerm_pow_toGiantA] at h1
        have := toGiantA_injective p q (Nat.mod_lt _ (by omega)) (by omega) h1
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      · have h1 : ak (Sum.inl (r, 10)) = toGiantA p q t (by omega) := by
          rw [← heq, perm_apply_inv]
        rw [aPerm_pow_L10, if_neg (by omega)] at h1
        exact toGiantA_ne_L11 p q r t (by omega) h1.symm
      · have h1 : ak (Sum.inl (r, 11)) = toGiantA p q t (by omega) := by
          rw [← heq, perm_apply_inv]
        rw [aPerm_pow_L11, if_neg (by omega)] at h1
        exact toGiantA_ne_L10 p q r t (by omega) h1.symm
      · have h1 : ak (Sum.inr (⟨0, by omega⟩, 4)) = toGiantA p q t (by omega) := by
          rw [← heq, perm_apply_inv]
        rw [aPerm_pow_R4] at h1
        exact toGiantA_ne_R4 p q ⟨0, by omega⟩ t (by omega) h1.symm
    have hfix_u : ∀ t (ht1 : 10 * p + 8 ≤ t) (ht2 : t < L),
        u (toGiantA p q t ht2) = toGiantA p q t ht2 := by
      intro t ht1 ht2
      unfold toGiantA; rw [dif_neg (by omega)]
      exact uPerm_fix_R_ge2 p q (by omega) (by omega) ⟨(t - 10 * p) / 4, by omega⟩
        (by dsimp only; omega) _
    intro c hc
    rcases hI_u_in_GA c hc with ⟨⟨t1, ht1, heq1⟩, ⟨t2, ht2, heq2⟩⟩
    rcases hI_u_in_GA (ak⁻¹ c) (hak_I c hc) with ⟨⟨t3, ht3, heq3⟩, ⟨t4, ht4, heq4⟩⟩
    have hua_c : ua c = toGiantA p q (t3 + k) (by omega) := by
      dsimp only [ua]; rw [perm_conj_apply, heq3, aPerm_pow_toGiantA]
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    have hua_inv_c : ua⁻¹ c = toGiantA p q (t4 + k) (by omega) := by
      have : ua⁻¹ = ak * u⁻¹ * ak⁻¹ := by simp [ua, mul_assoc]
      rw [this, perm_conj_apply, heq4, aPerm_pow_toGiantA]
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by rw [heq1]; exact hfix_ua t1 ht1,
            by rw [heq2]; exact hfix_ua t2 ht2,
            by rw [hua_c]; exact hfix_u (t3 + k) (by omega) (by omega),
            by rw [hua_inv_c]; exact hfix_u (t4 + k) (by omega) (by omega)⟩
  have hw_spec := comm_disjoint_three_cycles u ua I hI_iff hI_disj
  -- Exact evaluation of ua on I
  have hua_L10 : ∀ r : Fin p, 1 ≤ r.val →
      ua (Sum.inl (r, 10)) = toGiantA p q (10 * p + 10 * r.val + 14) (by omega) := by
    intro ⟨r, hrp⟩ hr1
    have h1 : ak⁻¹ (Sum.inl (⟨r, hrp⟩, 10)) = Sum.inl (⟨r, hrp⟩, 11) :=
      Equiv.Perm.inv_eq_iff_eq.mpr (by rw [aPerm_pow_L11, if_neg (by omega)])
    dsimp only [ua]
    rw [perm_conj_apply, h1, uPerm_L_11 p q hp (by omega) ⟨r, hrp⟩ hr1, hL_toGA r 4 hrp (by decide),
      aPerm_pow_toGiantA]
    congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
  -- Helper: every element of supp(w) is either in GiantB with posB < M, or L(r, 3), or cPt r (r odd)
  let M := 20 * p + 41
  have hcPt_eq : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrp : r < p) (hrodd : r % 2 = 1),
      ua (Sum.inl (⟨r, hrp⟩, 10)) = cPt r hrp := by
    intro r hr1 hrp hrodd
    rw [hua_L10 ⟨r, hrp⟩ hr1]
    unfold toGiantA cPt
    rw [dif_neg (by omega)]
    simp [Fin.ext_iff]; omega
  have hw_supp_class : ∀ x, w x ≠ x →
      (∃ t, ∃ ht : t < M, x = toGiantB p q t (by omega)) ∨
      (∃ r : Fin p, x = Sum.inl (r, 3)) ∨
      (∃ r : ℕ, ∃ hr1 : 1 ≤ r, ∃ hrp : r < p, r % 2 = 1 ∧ x = cPt r hrp) := by
    intro x hx
    have hmem : ∃ c ∈ I, x = c ∨ x = u c ∨ x = ua c := by
      by_contra hno
      push Not at hno
      exact hx (hw_spec.2 x hno)
    rcases hmem with ⟨c, hcI, rfl | rfl | rfl⟩
    · -- x = c ∈ I: R(0,4) or L(r,10) or L(r,11), all in GiantB with posB ≤ 10*p < M!
      left
      rcases hcI with rfl | ⟨⟨r, hrp⟩, hr1, rfl | rfl⟩
      · refine ⟨10 * p, by omega, ?_⟩
        unfold toGiantB; rw [dif_neg (by omega)]
        have h1 : (10 * p - 10 * p) / 4 = 0 := by omega
        have h2 : (10 * p - 10 * p) % 4 = 0 := by omega
        simp only [h1, h2, b5GiantIdx]
      · refine ⟨10 * r, by omega, ?_⟩
        unfold toGiantB; rw [dif_pos (by omega)]
        have h1 : (10 * r) / 10 = r := by omega
        have h2 : (10 * r) % 10 = 0 := by omega
        simp only [h1, h2, b12GiantIdx]
      · refine ⟨10 * r + 5, by omega, ?_⟩
        unfold toGiantB; rw [dif_pos (by omega)]
        have h1 : (10 * r + 5) / 10 = r := by omega
        have h2 : (10 * r + 5) % 10 = 5 := by omega
        simp only [h1, h2, b12GiantIdx]
    · -- x = u c
      rcases hcI with rfl | ⟨⟨r, hrp⟩, hr1, rfl | rfl⟩
      · rw [uPerm_R0_4_ge3 p q hp (by omega)]
        right; left; exact ⟨⟨p - 1, by omega⟩, rfl⟩
      · rw [uPerm_L_10 p q hp (by omega) ⟨r, hrp⟩ hr1]
        split_ifs with hr1'
        · left; refine ⟨17, by omega, ?_⟩
          unfold toGiantB; rw [dif_pos (by omega)]; rfl
        · right; left; exact ⟨⟨r - 1, by omega⟩, rfl⟩
      · rw [uPerm_L_11 p q hp (by omega) ⟨r, hrp⟩ hr1]
        left; refine ⟨10 * r + 1, by omega, ?_⟩
        unfold toGiantB; rw [dif_pos (by omega)]
        have h1 : (10 * r + 1) / 10 = r := by omega
        have h2 : (10 * r + 1) % 10 = 1 := by omega
        simp only [h1, h2, b12GiantIdx]
    · -- x = ua c = ak (u (ak⁻¹ c))
      rcases hcI with rfl | ⟨⟨r, hrp⟩, hr1, rfl | rfl⟩
      · -- c = R(0,4): ua c = toGiantA (20*p + 3) = R((10*p + 3)/4, 1) (since p odd -> 10*p+3 ≡ 1 mod 4!)
        have hfix : ak⁻¹ (Sum.inr (⟨0, by omega⟩, 4)) = Sum.inr (⟨0, by omega⟩, 4) :=
          Equiv.Perm.inv_eq_iff_eq.mpr (aPerm_pow_R4 p q (by omega) (by omega) ⟨0, by omega⟩ k).symm
        have hua_eq : ua (Sum.inr (⟨0, by omega⟩, 4)) = toGiantA p q (20 * p + 3) (by omega) := by
          dsimp only [ua]
          rw [perm_conj_apply, hfix, uPerm_R0_4_ge3 p q hp (by omega),
            hL_toGA (p - 1) 3 (by omega) (by decide), aPerm_pow_toGiantA]
          congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hua_eq]
        rcases hodd with ⟨m, rfl⟩
        left
        refine ⟨10 * (2 * m + 1) + 4 * (5 * m + 3) + 1, by omega, ?_⟩
        unfold toGiantA toGiantB
        rw [dif_neg (by omega), dif_neg (by omega)]
        have h1 : (20 * (2 * m + 1) + 3 - 10 * (2 * m + 1)) % 4 = 1 := by omega
        have h2 : (10 * (2 * m + 1) + 4 * (5 * m + 3) + 1 - 10 * (2 * m + 1)) % 4 = 1 := by omega
        have h3 : (20 * (2 * m + 1) + 3 - 10 * (2 * m + 1)) / 4 = 5 * m + 3 := by omega
        have h4 : (10 * (2 * m + 1) + 4 * (5 * m + 3) + 1 - 10 * (2 * m + 1)) / 4 = 5 * m + 3 := by omega
        simp only [h1, h2, h3, h4, b5GiantIdx]; rfl
      · -- c = L(r,10): ua c = toGiantA (10*p + 10*r + 14) = R(_, 0) if r odd else R(_, 2)
        by_cases hrodd : r % 2 = 1
        · right; right; exact ⟨r, hr1, hrp, hrodd, hcPt_eq r hr1 hrp hrodd⟩
        · rw [hua_L10 ⟨r, hrp⟩ hr1]
          left
          refine ⟨10 * p + 4 * ((10 * r + 14) / 4) + 3, by omega, ?_⟩
          unfold toGiantA toGiantB
          rw [dif_neg (by omega), dif_neg (by omega)]
          have h1 : (10 * p + 10 * r + 14 - 10 * p) % 4 = 2 := by omega
          have h2 : (10 * p + 4 * ((10 * r + 14) / 4) + 3 - 10 * p) % 4 = 3 := by omega
          have h3 : (10 * p + 10 * r + 14 - 10 * p) / 4 = (10 * r + 14) / 4 := by omega
          have h4 : (10 * p + 4 * ((10 * r + 14) / 4) + 3 - 10 * p) / 4 = (10 * r + 14) / 4 := by omega
          simp only [h1, h2, h3, h4, b5GiantIdx]; rfl
      · -- c = L(r,11): ak⁻¹ c = L(r,10) -> u(L(r,10)) = L(1,6) (r=1) or L(r-1,3) (r≥2)
        have h1 : ak⁻¹ (Sum.inl (⟨r, hrp⟩, 11)) = Sum.inl (⟨r, hrp⟩, 10) :=
          Equiv.Perm.inv_eq_iff_eq.mpr (by rw [aPerm_pow_L10, if_neg (by omega)])
        have hua_c : ua (Sum.inl (⟨r, hrp⟩, 11)) = ak (u (Sum.inl (⟨r, hrp⟩, 10))) := by
          dsimp only [ua]; rw [perm_conj_apply, h1]
        rw [hua_c, uPerm_L_10 p q hp (by omega) ⟨r, hrp⟩ hr1]
        split_ifs with hr1'
        · -- r = 1: ak(L(1,6)) = toGiantA (10*p + 26) = R(6, 2) -> GiantB pos 10*p + 27!
          rw [hL_toGA 1 6 (by omega) (by decide), aPerm_pow_toGiantA]
          left; refine ⟨10 * p + 27, by omega, ?_⟩
          have hEq : toGiantA p q ((10 * 1 + ((6 : Fin 12).val + 7) % 10 + k) % (10 * p + 4 * q))
              (Nat.mod_lt _ (by omega)) = toGiantA p q (10 * p + 26) (by omega) := by
            congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hEq]; unfold toGiantA toGiantB
          rw [dif_neg (by omega), dif_neg (by omega)]
          have h1' : (10 * p + 26 - 10 * p) % 4 = 2 := by omega
          have h2' : (10 * p + 27 - 10 * p) % 4 = 3 := by omega
          have h3' : (10 * p + 26 - 10 * p) / 4 = 6 := by omega
          have h4' : (10 * p + 27 - 10 * p) / 4 = 6 := by omega
          simp only [h1', h2', h3', h4', b5GiantIdx]; rfl
        · -- r ≥ 2: ak(L(r-1, 3)) = toGiantA (10*p + 10*(r-1) + 13) -> j = 1 or 3 (both in GiantB!)
          rw [hL_toGA (r - 1) 3 (by omega) (by decide), aPerm_pow_toGiantA]
          have hEq : toGiantA p q ((10 * (r - 1) + ((3 : Fin 12).val + 7) % 10 + k) % (10 * p + 4 * q))
              (Nat.mod_lt _ (by omega)) = toGiantA p q (10 * p + 10 * (r - 1) + 13) (by omega) := by
            congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hEq]
          by_cases hre : (r - 1) % 2 = 0
          · -- j = 1 -> b5GiantIdx 1 = 1
            left; refine ⟨10 * p + 4 * ((10 * (r - 1) + 13) / 4) + 1, by omega, ?_⟩
            unfold toGiantA toGiantB
            rw [dif_neg (by omega), dif_neg (by omega)]
            have h1' : (10 * p + 10 * (r - 1) + 13 - 10 * p) % 4 = 1 := by omega
            have h2' : (10 * p + 4 * ((10 * (r - 1) + 13) / 4) + 1 - 10 * p) % 4 = 1 := by omega
            have h3' : (10 * p + 10 * (r - 1) + 13 - 10 * p) / 4 = (10 * (r - 1) + 13) / 4 := by omega
            have h4' : (10 * p + 4 * ((10 * (r - 1) + 13) / 4) + 1 - 10 * p) / 4 = (10 * (r - 1) + 13) / 4 := by omega
            simp only [h1', h2', h3', h4', b5GiantIdx]; rfl
          · -- j = 3 -> b5GiantIdx 2 = 3
            left; refine ⟨10 * p + 4 * ((10 * (r - 1) + 13) / 4) + 2, by omega, ?_⟩
            unfold toGiantA toGiantB
            rw [dif_neg (by omega), dif_neg (by omega)]
            have h1' : (10 * p + 10 * (r - 1) + 13 - 10 * p) % 4 = 3 := by omega
            have h2' : (10 * p + 4 * ((10 * (r - 1) + 13) / 4) + 2 - 10 * p) % 4 = 2 := by omega
            have h3' : (10 * p + 10 * (r - 1) + 13 - 10 * p) / 4 = (10 * (r - 1) + 13) / 4 := by omega
            have h4' : (10 * p + 4 * ((10 * (r - 1) + 13) / 4) + 2 - 10 * p) / 4 = (10 * (r - 1) + 13) / 4 := by omega
            simp only [h1', h2', h3', h4', b5GiantIdx]; rfl
  refine ⟨?_, hw_supp_class⟩
  intro r hr1 hrp hrodd
  have hcI : Sum.inl (⟨r, hrp⟩, 10) ∈ I := Or.inr ⟨⟨r, hrp⟩, hr1, Or.inl rfl⟩
  have hsp := hw_spec.1 (Sum.inl (⟨r, hrp⟩, 10)) hcI
  rw [hcPt_eq r hr1 hrp hrodd] at hsp
  exact ⟨hsp.2.2, Equiv.Perm.inv_eq_iff_eq.mpr hsp.2.1.symm⟩

private lemma closure_eq_alt_ge3 (p q : ℕ) (hp : 3 ≤ p) (hodd : Odd p) (hq : 30 * p + 60 ≤ q) :
    Subgroup.closure ({aPerm p q (by omega) (by omega),
                       bPerm p q (by omega) (by omega)} : Set (Equiv.Perm (V p q))) =
      alternatingGroup (V p q) := by
  let a := aPerm p q (by omega) (by omega)
  let b := bPerm p q (by omega) (by omega)
  let H := Subgroup.closure ({a, b} : Set (Equiv.Perm (V p q)))
  have haH : a ∈ H := Subgroup.subset_closure (by simp)
  have hbH : b ∈ H := Subgroup.subset_closure (by simp)
  have hH_le : H ≤ alternatingGroup (V p q) := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact Equiv.Perm.mem_alternatingGroup.mpr (sign_aPerm p q (by omega) (by omega) hodd)
    · exact Equiv.Perm.mem_alternatingGroup.mpr (sign_bPerm p q (by omega) (by omega) hodd)
  apply altOn_univ_eq_alternating hH_le
  let u := uPerm p q (by omega) (by omega)
  have huH : u ∈ H := by
    have ha4 : a ^ 4 ∈ H := H.pow_mem haH 4
    have hb4 : b ^ 4 ∈ H := H.pow_mem hbH 4
    exact H.mul_mem (H.mul_mem (H.mul_mem ha4 hb4) (H.inv_mem ha4)) (H.inv_mem hb4)
  let w := wPerm p q hp hq
  have hwH : w ∈ H := by
    have huaH : a ^ (10 * p + 13) * u * (a ^ (10 * p + 13))⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem (H.pow_mem haH (10 * p + 13)) huH) (H.inv_mem (H.pow_mem haH (10 * p + 13)))
    exact H.mul_mem (H.mul_mem (H.mul_mem huH huaH) (H.inv_mem huH)) (H.inv_mem huaH)
  let L := 10 * p + 4 * q
  have hL : 130 * p + 240 ≤ L := by omega
  let M := 20 * p + 41
  let bM := b ^ M
  let wb := bM * w * bM⁻¹
  have hwbH : wb ∈ H := H.mul_mem (H.mul_mem (H.pow_mem hbH M) hwH) (H.inv_mem (H.pow_mem hbH M))
  let z := w * wb * w⁻¹ * wb⁻¹
  have hzH : z ∈ H := H.mul_mem (H.mul_mem (H.mul_mem hwH hwbH) (H.inv_mem hwH)) (H.inv_mem hwbH)
  let cPt (r : ℕ) (hr : r < p) : V p q := Sum.inr (⟨(5 * r + 7) / 2, by omega⟩, 0)
  have hw_full := wPerm_ge3_spec p q hp hodd hq
  have hw_cPt : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrp : r < p) (hrodd : r % 2 = 1),
      w (cPt r hrp) = Sum.inl (⟨r, hrp⟩, 10) ∧
      w⁻¹ (cPt r hrp) = u (Sum.inl (⟨r, hrp⟩, 10)) := hw_full.1
  have hw_supp_class : ∀ x, w x ≠ x →
      (∃ t, ∃ ht : t < M, x = toGiantB p q t (by omega)) ∨
      (∃ r : Fin p, x = Sum.inl (r, 3)) ∨
      (∃ r : ℕ, ∃ hr1 : 1 ≤ r, ∃ hrp : r < p, r % 2 = 1 ∧ x = cPt r hrp) := hw_full.2
  -- Define J = { cPt r | 1 ≤ r < p, r odd }
  let J : Set (V p q) :=
    {x | ∃ r : ℕ, ∃ hr1 : 1 ≤ r, ∃ hrp : r < p, r % 2 = 1 ∧ x = cPt r hrp}
  have hGB_not_J : ∀ (t : ℕ) (ht : t < L), toGiantB p q t ht ∉ J := by
    rintro t ht ⟨r, _, _, _, heq⟩
    exact toGiantB_ne_R0 p q ⟨(5 * r + 7) / 2, by omega⟩ t ht heq
  have hL0_not_supp_w : ∀ r : Fin p, w (Sum.inl (r, 0)) = Sum.inl (r, 0) := by
    intro r; by_contra hne
    rcases hw_supp_class _ hne with ⟨t, ht, heq⟩ | ⟨r', heq⟩ | ⟨r', _, _, _, heq⟩
    · exact toGiantB_ne_L0 p q r t (by omega) heq.symm
    · simp at heq
    · cases heq
  have hM_odd : M % 2 = 1 := by omega
  have hJ_iff : ∀ x, x ∈ J ↔ w x ≠ x ∧ wb x ≠ x := by
    intro x
    constructor
    · rintro ⟨r, hr1, hrp, hrodd, rfl⟩
      have hwc := (hw_cPt r hr1 hrp hrodd).1
      have hne1 : w (cPt r hrp) ≠ cPt r hrp := by rw [hwc]; simp [cPt]
      have hfix : bM (cPt r hrp) = cPt r hrp := bPerm_pow_R0 p q (by omega) (by omega) _ M
      have hfix' : bM⁻¹ (cPt r hrp) = cPt r hrp := Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm
      have hne2 : wb (cPt r hrp) ≠ cPt r hrp := by
        intro heq; apply hne1
        have : bM (w (cPt r hrp)) = bM (cPt r hrp) := by
          dsimp only [wb] at heq; rw [perm_conj_apply, hfix'] at heq; rw [heq, hfix]
        exact bM.injective this
      exact ⟨hne1, hne2⟩
    · rintro ⟨hwx, hwbx⟩
      have h1 := hw_supp_class x hwx
      have hwbx' : w (bM⁻¹ x) ≠ bM⁻¹ x := fun h => hwbx (by
        dsimp only [wb]; rw [perm_conj_apply, h, perm_apply_inv])
      have h2 := hw_supp_class (bM⁻¹ x) hwbx'
      rcases h1 with ⟨t', ht', hxB⟩ | ⟨r, rfl⟩ | ⟨r, hr1, hrp, hrodd, rfl⟩
      · exfalso
        rcases h2 with ⟨t, ht, hbx⟩ | ⟨r, hbx⟩ | ⟨r, hr1', hrp', hrodd', hbx⟩
        · have hx1 : bM (toGiantB p q t (by omega)) = x := by
            rw [← hbx, perm_apply_inv]
          rw [bPerm_pow_toGiantB, hxB] at hx1
          have := toGiantB_injective p q (Nat.mod_lt _ (by omega)) (by omega) hx1
          rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        · have hx1 : bM (Sum.inl (r, 3)) = x := by rw [← hbx, perm_apply_inv]
          rw [bPerm_pow_L3, if_neg (by omega), hxB] at hx1
          exact toGiantB_ne_L0 p q r t' (by omega) hx1.symm
        · have hx1 : bM (cPt r hrp') = x := by rw [← hbx, perm_apply_inv]
          rw [bPerm_pow_R0, hxB] at hx1
          exact hGB_not_J t' (by omega) ⟨r, hr1', hrp', hrodd', hx1.symm⟩
      · exfalso
        have hbi : bM⁻¹ (Sum.inl (r, 3)) = Sum.inl (r, 0) :=
          Equiv.Perm.inv_eq_iff_eq.mpr (by rw [bPerm_pow_L0, if_neg (by omega)])
        rw [hbi] at hwbx'
        exact hwbx' (hL0_not_supp_w r)
      · exact ⟨r, hr1, hrp, hrodd, rfl⟩
  have hfix_w_GB_geM : ∀ (t : ℕ) (ht1 : M ≤ t) (ht2 : t < L),
      w (toGiantB p q t ht2) = toGiantB p q t ht2 := by
    intro t ht1 ht2; by_contra hne
    rcases hw_supp_class _ hne with ⟨t', ht', heq⟩ | ⟨r, heq⟩ | ⟨r, _, _, _, heq⟩
    · have := toGiantB_injective p q ht2 (by omega) heq; omega
    · exact toGiantB_ne_L3 p q r t ht2 heq
    · exact hGB_not_J t ht2 ⟨r, by assumption, by assumption, by assumption, heq⟩
  have hfix_wb_GB_ltM : ∀ (t : ℕ) (ht : t < M),
      wb (toGiantB p q t (by omega)) = toGiantB p q t (by omega) := by
    intro t ht; by_contra hne
    have hne' : w (bM⁻¹ (toGiantB p q t (by omega))) ≠ bM⁻¹ (toGiantB p q t (by omega)) :=
      fun h => hne (by dsimp only [wb]; rw [perm_conj_apply, h, perm_apply_inv])
    rcases hw_supp_class _ hne' with ⟨t', ht', heq⟩ | ⟨r, heq⟩ | ⟨r, hr1', hrp', hrodd', heq⟩
    · have h1 : bM (toGiantB p q t' (by omega)) = toGiantB p q t (by omega) := by
        rw [← heq, perm_apply_inv]
      rw [bPerm_pow_toGiantB] at h1
      have := toGiantB_injective p q (Nat.mod_lt _ (by omega)) (by omega) h1
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    · have h1 : bM (Sum.inl (r, 3)) = toGiantB p q t (by omega) := by
        rw [← heq, perm_apply_inv]
      rw [bPerm_pow_L3, if_neg (by omega)] at h1
      exact toGiantB_ne_L0 p q r t (by omega) h1.symm
    · have h1 : bM (cPt r hrp') = toGiantB p q t (by omega) := by
        rw [← heq, perm_apply_inv]
      rw [bPerm_pow_R0] at h1
      exact hGB_not_J t (by omega) ⟨r, hr1', hrp', hrodd', h1.symm⟩
  have hfix_wb_L3 : ∀ r : Fin p, wb (Sum.inl (r, 3)) = Sum.inl (r, 3) := by
    intro r
    have hbi : bM⁻¹ (Sum.inl (r, 3)) = Sum.inl (r, 0) :=
      Equiv.Perm.inv_eq_iff_eq.mpr (by rw [bPerm_pow_L0, if_neg (by omega)])
    dsimp only [wb]
    rw [perm_conj_apply, hbi, hL0_not_supp_w r, bPerm_pow_L0, if_neg (by omega)]
  have hJ_disj : ∀ c ∈ J,
      wb (w c) = w c ∧ wb (w⁻¹ c) = w⁻¹ c ∧ w (wb c) = wb c ∧ w (wb⁻¹ c) = wb⁻¹ c := by
    rintro _ ⟨r, hr1, hrp, hrodd, rfl⟩
    rcases hw_cPt r hr1 hrp hrodd with ⟨hwc, hwic⟩
    have hL10_GB : Sum.inl (⟨r, hrp⟩, (10 : Fin 12)) = toGiantB p q (10 * r) (by omega) := by
      unfold toGiantB; rw [dif_pos (by omega)]
      have h1 : (10 * r) / 10 = r := by omega
      have h2 : (10 * r) % 10 = 0 := by omega
      simp only [h1, h2, b12GiantIdx]
    have hfix_c : bM⁻¹ (cPt r hrp) = cPt r hrp :=
      Equiv.Perm.inv_eq_iff_eq.mpr (bPerm_pow_R0 p q (by omega) (by omega) _ M).symm
    have hwbc : wb (cPt r hrp) = toGiantB p q (10 * r + M) (by omega) := by
      dsimp only [wb]
      rw [perm_conj_apply, hfix_c, hwc, hL10_GB, bPerm_pow_toGiantB]
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    have hwbic : wb⁻¹ (cPt r hrp) = bM (u (Sum.inl (⟨r, hrp⟩, 10))) := by
      have : wb⁻¹ = bM * w⁻¹ * bM⁻¹ := by simp [wb, mul_assoc]
      rw [this, perm_conj_apply, hfix_c, hwic]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hwc, hL10_GB]; exact hfix_wb_GB_ltM (10 * r) (by omega)
    · rw [hwic, uPerm_L_10 p q hp (by omega) ⟨r, hrp⟩ hr1]
      split_ifs with hr1'
      · have h16_GB : Sum.inl (⟨1, by omega⟩, (6 : Fin 12)) = toGiantB p q 17 (by omega) := by
          unfold toGiantB; rw [dif_pos (by omega)]; rfl
        rw [h16_GB]; exact hfix_wb_GB_ltM 17 (by omega)
      · exact hfix_wb_L3 ⟨r - 1, by omega⟩
    · rw [hwbc]; exact hfix_w_GB_geM (10 * r + M) (by omega) (by omega)
    · rw [hwbic, uPerm_L_10 p q hp (by omega) ⟨r, hrp⟩ hr1]
      split_ifs with hr1'
      · have h16_GB : Sum.inl (⟨1, by omega⟩, (6 : Fin 12)) = toGiantB p q 17 (by omega) := by
          unfold toGiantB; rw [dif_pos (by omega)]; rfl
        rw [h16_GB, bPerm_pow_toGiantB]
        exact hfix_w_GB_geM ((17 + M) % L) (by rw [Nat.mod_eq_of_lt (by omega)]; omega) _
      · rw [bPerm_pow_L3, if_neg (by omega)]
        exact hL0_not_supp_w ⟨r - 1, by omega⟩
  have hz_spec := comm_disjoint_three_cycles w wb J hJ_iff hJ_disj
  -- Exact position of wb (cPt r) on GiantA: 20*p + 10*r + 41!
  have hwb_cPt_GA : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrp : r < p) (hrodd : r % 2 = 1),
      wb (cPt r hrp) = toGiantA p q (20 * p + 10 * r + 41) (by omega) := by
    intro r hr1 hrp hrodd
    have hL10_GB : Sum.inl (⟨r, hrp⟩, (10 : Fin 12)) = toGiantB p q (10 * r) (by omega) := by
      unfold toGiantB; rw [dif_pos (by omega)]
      have h1 : (10 * r) / 10 = r := by omega
      have h2 : (10 * r) % 10 = 0 := by omega
      simp only [h1, h2, b12GiantIdx]
    have hfix_c : bM⁻¹ (cPt r hrp) = cPt r hrp :=
      Equiv.Perm.inv_eq_iff_eq.mpr (bPerm_pow_R0 p q (by omega) (by omega) _ M).symm
    dsimp only [wb]
    rw [perm_conj_apply, hfix_c, (hw_cPt r hr1 hrp hrodd).1, hL10_GB, bPerm_pow_toGiantB]
    have hEq : toGiantB p q ((10 * r + M) % (10 * p + 4 * q)) (Nat.mod_lt _ (by omega)) =
        toGiantB p q (20 * p + 10 * r + 41) (by omega) := by
      congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hEq]
    rcases hodd with ⟨mp, hmp⟩
    unfold toGiantB toGiantA
    rw [dif_neg (by omega), dif_neg (by omega)]
    have hmod1 : (20 * p + 10 * r + 41 - 10 * p) % 4 = 1 := by omega
    simp only [hmod1, b5GiantIdx]; rfl
  have hcPt_GA : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrp : r < p) (hrodd : r % 2 = 1),
      cPt r hrp = toGiantA p q (10 * p + 10 * r + 14) (by omega) := by
    intro r hr1 hrp hrodd
    unfold cPt toGiantA
    rw [dif_neg (by omega)]
    simp [Fin.ext_iff]; omega
  -- Helper to finish once we have a single 3-cycle cycle3 c (toGiantA t0) (toGiantA t1) in H
  -- where c ∈ {L(1,10), L(1,11)} (fixed by a^2) and t0 + 4 ≤ t1 < L - 4!
  have hfinish : ∀ (c : V p q) (t0 t1 : ℕ) (ht0 : t0 < L) (ht1 : t1 < L),
      (a ^ 2) c = c → (∀ t (ht : t < L), c ≠ toGiantA p q t ht) →
      t0 + 4 ≤ t1 → t1 + 4 < L →
      cycle3 c (toGiantA p q t0 ht0) (toGiantA p q t1 ht1) ∈ H →
      AltOn H Set.univ := by
    intro c t0 t1 ht0 ht1 hc_fix hc_notG hgap hbd ht3H
    let t3 := cycle3 c (toGiantA p q t0 ht0) (toGiantA p q t1 ht1)
    let t3' := a ^ 2 * t3 * (a ^ 2)⁻¹
    have ht3'H : t3' ∈ H :=
      H.mul_mem (H.mul_mem (H.pow_mem haH 2) ht3H) (H.inv_mem (H.pow_mem haH 2))
    have ht3'_eq : t3' = cycle3 c (toGiantA p q (t0 + 2) (by omega))
        (toGiantA p q (t1 + 2) (by omega)) := by
      dsimp only [t3', t3]
      rw [conj_cycle3, hc_fix, aPerm_pow_toGiantA, aPerm_pow_toGiantA]
      simp only [Nat.mod_eq_of_lt (show t0 + 2 < 10 * p + 4 * q by omega),
        Nat.mod_eq_of_lt (show t1 + 2 < 10 * p + 4 * q by omega)]
    have hdisjG : ∀ s₁ s₂ (hs₁ : s₁ < L) (hs₂ : s₂ < L), s₁ ≠ s₂ →
        toGiantA p q s₁ hs₁ ≠ toGiantA p q s₂ hs₂ :=
      fun s₁ s₂ hs₁ hs₂ hne heq => hne (toGiantA_injective p q hs₁ hs₂ heq)
    have hI_fin : ∀ x, x = c ↔ t3 x ≠ x ∧ t3' x ≠ x := by
      intro x
      constructor
      · rintro rfl
        rw [ht3'_eq, cycle3_apply_a (hc_notG t0 ht0) (hc_notG t1 ht1) (hdisjG t0 t1 _ _ (by omega)),
          cycle3_apply_a (hc_notG _ _) (hc_notG _ _) (hdisjG (t0 + 2) (t1 + 2) _ _ (by omega))]
        exact ⟨(hc_notG t0 ht0).symm, (hc_notG _ _).symm⟩
      · rintro ⟨h1, h2⟩
        by_contra hxc
        rw [ht3'_eq] at h2
        by_cases hx0 : x = toGiantA p q t0 ht0
        · subst hx0
          exact h2 (cycle3_apply_other hxc (hdisjG t0 (t0 + 2) _ _ (by omega))
            (hdisjG t0 (t1 + 2) _ _ (by omega)))
        · by_cases hx1 : x = toGiantA p q t1 ht1
          · subst hx1
            exact h2 (cycle3_apply_other hxc (hdisjG t1 (t0 + 2) _ _ (by omega))
              (hdisjG t1 (t1 + 2) _ _ (by omega)))
          · exact h1 (cycle3_apply_other hxc hx0 hx1)
    have hsH : t3 * t3' * t3⁻¹ * t3'⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem (H.mul_mem ht3H ht3'H) (H.inv_mem ht3H)) (H.inv_mem ht3'H)
    rw [comm_singleton_eq_cycle3 t3 t3' c hI_fin] at hsH
    rw [ht3'_eq,
      cycle3_apply_a (hc_notG t0 ht0) (hc_notG t1 ht1) (hdisjG t0 t1 _ _ (by omega)),
      cycle3_apply_a (hc_notG _ _) (hc_notG _ _) (hdisjG (t0 + 2) (t1 + 2) _ _ (by omega))] at hsH
    refine altOn_giantA_of_even_or_odd p q (by omega) (by omega) haH hbH t0 ht0 c hc_fix hc_notG ?_
    simpa [Nat.mod_eq_of_lt (show t0 + 2 < 10 * p + 4 * q by omega)] using hsH
  have hL10_notG : ∀ (r : Fin p) (t : ℕ) (ht : t < L), Sum.inl (r, (10 : Fin 12)) ≠ toGiantA p q t ht :=
    fun r t ht => (toGiantA_ne_L10 p q r t ht).symm
  have hL11_notG : ∀ (r : Fin p) (t : ℕ) (ht : t < L), Sum.inl (r, (11 : Fin 12)) ≠ toGiantA p q t ht :=
    fun r t ht => (toGiantA_ne_L11 p q r t ht).symm
  -- Split p = 3 vs p ≥ 5!
  by_cases hp3 : p = 3
  · -- For p = 3, J = {cPt 1} is ALREADY a singleton, so z = cycle3 (cPt 1) L(1,10) (wb (cPt 1))!
    have hJ1 : ∀ x, x = cPt 1 (by omega) ↔ w x ≠ x ∧ wb x ≠ x := by
      intro x; rw [← hJ_iff]
      constructor
      · rintro rfl; exact ⟨1, le_refl 1, by omega, rfl, rfl⟩
      · rintro ⟨r, hr1, hrp, hrodd, rfl⟩
        have hr_eq : r = 1 := by omega
        subst hr_eq; rfl
    have hz_eq := comm_singleton_eq_cycle3 w wb (cPt 1 (by omega)) hJ1
    rw [(hw_cPt 1 (le_refl 1) (by omega) rfl).1, hwb_cPt_GA 1 (le_refl 1) (by omega) rfl,
      hcPt_GA 1 (le_refl 1) (by omega) rfl] at hz_eq
    have hz_rot : cycle3 (Sum.inl (⟨1, by omega⟩, 10))
        (toGiantA p q (20 * p + 10 * 1 + 41) (by omega))
        (toGiantA p q (10 * p + 10 * 1 + 14) (by omega)) ∈ H := by
      have h1 : toGiantA p q (10 * p + 10 * 1 + 14) (by omega) ≠ Sum.inl (⟨1, by omega⟩, 10) :=
        (hL10_notG ⟨1, by omega⟩ _ _).symm
      have h2 : toGiantA p q (10 * p + 10 * 1 + 14) (by omega) ≠
          toGiantA p q (20 * p + 10 * 1 + 41) (by omega) :=
        fun h => by have := toGiantA_injective p q _ _ h; omega
      have h3 : Sum.inl (⟨1, by omega⟩, (10 : Fin 12)) ≠
          toGiantA p q (20 * p + 10 * 1 + 41) (by omega) :=
        hL10_notG ⟨1, by omega⟩ _ _
      rw [← cycle3_rot h1 h2 h3, ← hz_eq]
      exact hzH
    have hz_inv := H.inv_mem hz_rot
    rw [cycle3_inv (hL10_notG ⟨1, by omega⟩ _ _) (hL10_notG ⟨1, by omega⟩ _ _)
      (fun h => by have := toGiantA_injective p q _ _ h; omega)] at hz_inv
    -- hz_inv = cycle3 (toGiantA (20p+51)) (L(1,10)) (toGiantA (10p+24))
    -- Rotate to cycle3 (L(1,10)) (toGiantA (10p+24)) (toGiantA (20p+51))!
    have hz_fin : cycle3 (Sum.inl (⟨1, by omega⟩, 10))
        (toGiantA p q (10 * p + 10 * 1 + 14) (by omega))
        (toGiantA p q (20 * p + 10 * 1 + 41) (by omega)) ∈ H := by
      rw [← cycle3_rot (hL10_notG ⟨1, by omega⟩ _ _).symm
        (fun h => by have := toGiantA_injective p q _ _ h; omega) (hL10_notG ⟨1, by omega⟩ _ _)]
      exact hz_inv
    exact hfinish (Sum.inl (⟨1, by omega⟩, 10)) (10 * p + 24) (20 * p + 51) (by omega) (by omega)
      (by rw [aPerm_pow_L10]; rfl) (hL10_notG ⟨1, by omega⟩) (by omega) (by omega) hz_fin
  · -- For p ≥ 5 odd: take D = 20 * p - 3 (odd!), so supp(z) ∩ a^D(supp(z)) = {wb(cPt (p-2))}!
    have hp5 : 5 ≤ p := by rcases hodd with ⟨m, rfl⟩; omega
    let D := 20 * p - 3
    let aD := a ^ D
    let za := aD * z * aD⁻¹
    have hzaH : za ∈ H := H.mul_mem (H.mul_mem (H.pow_mem haH D) hzH) (H.inv_mem (H.pow_mem haH D))
    have hD_odd : D % 2 = 1 := by omega
    have hpm2_odd : (p - 2) % 2 = 1 := by rcases hodd with ⟨m, rfl⟩; omega
    -- Support characterization of z
    have hz_supp : ∀ x, z x ≠ x →
        ∃ r : ℕ, ∃ hr1 : 1 ≤ r, ∃ hrp : r < p, r % 2 = 1 ∧
          (x = toGiantA p q (10 * p + 10 * r + 14) (by omega) ∨
           x = Sum.inl (⟨r, hrp⟩, 10) ∨
           x = toGiantA p q (20 * p + 10 * r + 41) (by omega)) := by
      intro x hx
      have hmem : ∃ c ∈ J, x = c ∨ x = w c ∨ x = wb c := by
        by_contra hno; push Not at hno; exact hx (hz_spec.2 x hno)
      rcases hmem with ⟨_, ⟨r, hr1, hrp, hrodd, rfl⟩, rfl | rfl | rfl⟩
      · exact ⟨r, hr1, hrp, hrodd, Or.inl (hcPt_GA r hr1 hrp hrodd)⟩
      · exact ⟨r, hr1, hrp, hrodd, Or.inr (Or.inl (hw_cPt r hr1 hrp hrodd).1)⟩
      · exact ⟨r, hr1, hrp, hrodd, Or.inr (Or.inr (hwb_cPt_GA r hr1 hrp hrodd))⟩
    -- Target singleton: x* = toGiantA (30*p + 21) = wb (cPt (p - 2)) = a^D (cPt 1)!
    let xStar := toGiantA p q (30 * p + 21) (by omega)
    have hxStar_wb : wb (cPt (p - 2) (by omega)) = xStar := by
      rw [hwb_cPt_GA (p - 2) (by omega) (by omega) hpm2_odd]
      congr 1; omega
    have hxStar_aD : aD (cPt 1 (by omega)) = xStar := by
      rw [hcPt_GA 1 (le_refl 1) (by omega) rfl, aPerm_pow_toGiantA]
      congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hz_xStar : z xStar = toGiantA p q (20 * p - 6) (by omega) := by
      have h1 := (hz_spec.1 (cPt (p - 2) (by omega)) ⟨p - 2, by omega, by omega, hpm2_odd, rfl⟩).2.2
      rw [hxStar_wb, hcPt_GA (p - 2) (by omega) (by omega) hpm2_odd] at h1
      convert h1 using 2; omega
    have hza_xStar : za xStar = Sum.inl (⟨1, by omega⟩, 11) := by
      have hinv : aD⁻¹ xStar = cPt 1 (by omega) := Equiv.Perm.inv_eq_iff_eq.mpr hxStar_aD.symm
      have hz1 := (hz_spec.1 (cPt 1 (by omega)) ⟨1, le_refl 1, by omega, rfl, rfl⟩).1
      rw [(hw_cPt 1 (le_refl 1) (by omega) rfl).1] at hz1
      dsimp only [za]
      rw [perm_conj_apply, hinv, hz1, aPerm_pow_L10, if_neg (by omega)]
    have hI_z : ∀ x, x = xStar ↔ z x ≠ x ∧ za x ≠ x := by
      intro x
      constructor
      · rintro rfl
        refine ⟨by rw [hz_xStar]; intro h; have := toGiantA_injective p q _ _ h; omega,
                by rw [hza_xStar]; exact hL11_notG ⟨1, by omega⟩ _ _⟩
      · rintro ⟨hzx, hzax⟩
        have h1 := hz_supp x hzx
        have hzax' : z (aD⁻¹ x) ≠ aD⁻¹ x := fun h => hzax (by
          dsimp only [za]; rw [perm_conj_apply, h, perm_apply_inv])
        have h2 := hz_supp (aD⁻¹ x) hzax'
        rcases h1 with ⟨r1, hr1_1, hr1_p, hr1_o, h1c⟩
        rcases h2 with ⟨r2, hr2_1, hr2_p, hr2_o, h2c⟩
        rcases h2c with h2a | h2b | h2d
        · have hx_eq : x = toGiantA p q (30 * p + 10 * r2 + 11) (by omega) := by
            have := congrArg aD h2a
            rw [perm_apply_inv, aPerm_pow_toGiantA] at this
            rw [this]; congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rcases h1c with h1a | h1b | h1d
          · rw [hx_eq] at h1a
            have := toGiantA_injective p q _ _ h1a; omega
          · rw [hx_eq] at h1b; exact absurd h1b.symm (hL10_notG ⟨r1, hr1_p⟩ _ _)
          · rw [hx_eq] at h1d
            have heq := toGiantA_injective p q _ _ h1d
            have hr2_eq : r2 = 1 := by omega
            subst hr2_eq
            rw [hx_eq]
        · exfalso
          have hx_eq : x = Sum.inl (⟨r2, hr2_p⟩, 11) := by
            have := congrArg aD h2b
            rw [perm_apply_inv, aPerm_pow_L10, if_neg (by omega)] at this
            exact this
          rcases h1c with h1a | h1b | h1d
          · rw [hx_eq] at h1a; exact hL11_notG ⟨r2, hr2_p⟩ _ _ h1a
          · rw [hx_eq] at h1b; simp at h1b
          · rw [hx_eq] at h1d; exact hL11_notG ⟨r2, hr2_p⟩ _ _ h1d
        · exfalso
          have hx_eq : x = toGiantA p q (40 * p + 10 * r2 + 38) (by omega) := by
            have := congrArg aD h2d
            rw [perm_apply_inv, aPerm_pow_toGiantA] at this
            rw [this]; congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
          rcases h1c with h1a | h1b | h1d
          · rw [hx_eq] at h1a; have := toGiantA_injective p q _ _ h1a; omega
          · rw [hx_eq] at h1b; exact absurd h1b.symm (hL10_notG ⟨r1, hr1_p⟩ _ _)
          · rw [hx_eq] at h1d; have := toGiantA_injective p q _ _ h1d; omega
    have ht3H : z * za * z⁻¹ * za⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem (H.mul_mem hzH hzaH) (H.inv_mem hzH)) (H.inv_mem hzaH)
    rw [comm_singleton_eq_cycle3 z za xStar hI_z, hz_xStar, hza_xStar] at ht3H
    -- ht3H : cycle3 (toGiantA (30*p+21)) (toGiantA (20*p-6)) (L(1,11)) ∈ H
    -- Invert and rotate to cycle3 L(1,11) (toGiantA (20*p-6)) (toGiantA (30*p+21))!
    have ht3_inv := H.inv_mem ht3H
    have hne12 : toGiantA p q (30 * p + 21) (by omega) ≠ toGiantA p q (20 * p - 6) (by omega) :=
      fun h => by have := toGiantA_injective p q _ _ h; omega
    rw [cycle3_inv hne12 (hL11_notG ⟨1, by omega⟩ _ _).symm (hL11_notG ⟨1, by omega⟩ _ _).symm] at ht3_inv
    have ht3_fin : cycle3 (Sum.inl (⟨1, by omega⟩, 11))
        (toGiantA p q (20 * p - 6) (by omega))
        (toGiantA p q (30 * p + 21) (by omega)) ∈ H := by
      rw [cycle3_rot (hL11_notG ⟨1, by omega⟩ _ _) (hL11_notG ⟨1, by omega⟩ _ _) hne12.symm]
      exact ht3_inv
    exact hfinish (Sum.inl (⟨1, by omega⟩, 11)) (20 * p - 6) (30 * p + 21) (by omega) (by omega)
      (by rw [aPerm_pow_L11]; rfl) (hL11_notG ⟨1, by omega⟩) (by omega) (by omega) ht3_fin

/-! #### Non-triviality of all proper powers of length ≤ 6 -/

private lemma proper_powers_ne_one (p q : ℕ) (hp : 1 ≤ p) (hq : 6 ≤ q) :
    let a := aPerm p q hp (by omega)
    let b := bPerm p q hp (by omega)
    (∀ k, 1 ≤ k → k ≤ 6 → a ^ k ≠ 1) ∧
    (∀ k, 1 ≤ k → k ≤ 6 → b ^ k ≠ 1) ∧
    (a * b) ^ 2 ≠ 1 ∧ (a * b) ^ 3 ≠ 1 ∧
    (a * b⁻¹) ^ 2 ≠ 1 ∧ (a * b⁻¹) ^ 3 ≠ 1 ∧
    (a ^ 2 * b) ^ 2 ≠ 1 ∧ (a ^ 2 * b⁻¹) ^ 2 ≠ 1 ∧
    (a * b ^ 2) ^ 2 ≠ 1 ∧ (a * b⁻¹ ^ 2) ^ 2 ≠ 1 := by
  intro a b
  let x0 : V p q := Sum.inr (⟨2, by omega⟩, 0)
  let x1 : V p q := Sum.inr (⟨2, by omega⟩, 1)
  have hne : ∀ (σ : Equiv.Perm (V p q)) (x : V p q), σ x ≠ x → σ ≠ 1 :=
    fun σ x hx h1 => hx (by rw [h1]; rfl)
  -- Local B5 transitions for s ∈ {1, 2, 3, 4} (all < q since q ≥ 6)
  have ha_step : ∀ (s : ℕ) (hs : s + 1 < q) (j : Fin 5),
      a (Sum.inr (⟨s, by omega⟩, j)) =
        match j with
        | ⟨0, _⟩ => Sum.inr (⟨s, by omega⟩, 1)
        | ⟨1, _⟩ => Sum.inr (⟨s, by omega⟩, 2)
        | ⟨2, _⟩ => Sum.inr (⟨s, by omega⟩, 3)
        | ⟨3, _⟩ => Sum.inr (⟨s + 1, hs⟩, 0)
        | ⟨4, _⟩ => Sum.inr (⟨s, by omega⟩, 4) := by
    intro s hs ⟨j, hj⟩; interval_cases j <;> simp [a, aPerm, aFun, hs]
  have hb_step : ∀ (s : ℕ) (hs : s + 1 < q) (j : Fin 5),
      b (Sum.inr (⟨s, by omega⟩, j)) =
        match j with
        | ⟨0, _⟩ => Sum.inr (⟨s, by omega⟩, 0)
        | ⟨1, _⟩ => Sum.inr (⟨s, by omega⟩, 3)
        | ⟨2, _⟩ => Sum.inr (⟨s + 1, hs⟩, 4)
        | ⟨3, _⟩ => Sum.inr (⟨s, by omega⟩, 2)
        | ⟨4, _⟩ => Sum.inr (⟨s, by omega⟩, 1) := by
    intro s hs ⟨j, hj⟩; interval_cases j <;> simp [b, bPerm, bFun, hs]
  have hbi_step : ∀ (s : ℕ) (hs0 : 0 < s) (hsq : s < q) (j : Fin 5),
      b⁻¹ (Sum.inr (⟨s, hsq⟩, j)) =
        match j with
        | ⟨0, _⟩ => Sum.inr (⟨s, hsq⟩, 0)
        | ⟨1, _⟩ => Sum.inr (⟨s, hsq⟩, 4)
        | ⟨2, _⟩ => Sum.inr (⟨s, hsq⟩, 3)
        | ⟨3, _⟩ => Sum.inr (⟨s, hsq⟩, 1)
        | ⟨4, _⟩ => Sum.inr (⟨s - 1, by omega⟩, 2) := by
    intro s hs0 hsq ⟨j, hj⟩; interval_cases j <;> simp [b, bPerm, bInvFun, hs0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hk6
    apply hne _ x0
    interval_cases k <;>
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Function.comp_apply, x0,
        ha_step 2 (by omega), ha_step 3 (by omega)] <;> simp [Fin.ext_iff]
  · intro k hk1 hk6
    apply hne _ x1
    interval_cases k <;>
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Function.comp_apply, x1,
        hb_step 2 (by omega), hb_step 3 (by omega)] <;> simp [Fin.ext_iff]
  · apply hne _ x1
    simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, x1,
      ha_step 2 (by omega), ha_step 3 (by omega), hb_step 2 (by omega), hb_step 3 (by omega)]
    simp [Fin.ext_iff]
  · apply hne _ x1
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Function.comp_apply, x1,
      ha_step 2 (by omega), ha_step 3 (by omega),
      hb_step 2 (by omega), hb_step 3 (by omega)]
    simp [Fin.ext_iff]
  · apply hne _ x0
    simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, x0,
      ha_step 2 (by omega), hbi_step 2 (by omega) (by omega)]
    simp [Fin.ext_iff]
  · apply hne _ x0
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Function.comp_apply, x0,
      ha_step 1 (by omega), ha_step 2 (by omega), hbi_step 2 (by omega) (by omega)]
    simp [Fin.ext_iff]
  · apply hne _ x0
    simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, x0,
      ha_step 2 (by omega), ha_step 3 (by omega), hb_step 2 (by omega)]
    simp [Fin.ext_iff]
  · apply hne _ x0
    simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, x0,
      ha_step 2 (by omega), ha_step 3 (by omega), hbi_step 2 (by omega) (by omega)]
    simp [Fin.ext_iff]
  · apply hne _ x0
    simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, x0,
      ha_step 2 (by omega), hb_step 2 (by omega)]
    simp [Fin.ext_iff]
  · apply hne _ x0
    simp only [sq, Equiv.Perm.coe_mul, Function.comp_apply, x0,
      ha_step 1 (by omega), ha_step 2 (by omega), hbi_step 2 (by omega) (by omega)]
    simp [Fin.ext_iff]

/-! #### Excluding all proper-power relators of length ≤ 6 from our 8 checks -/

private lemma conj_pow_eq_one_iff {G : Type*} [Group G] (g x : G) (k : ℕ) :
    (g * x * g⁻¹) ^ k = 1 ↔ x ^ k = 1 := by
  rw [conj_pow]
  constructor
  · intro h
    have : g * x ^ k = g := by simpa [mul_assoc] using congrArg (· * g) h
    exact mul_left_cancel (a := g) (by simpa using this)
  · intro h; rw [h, mul_one, mul_inv_cancel]

private lemma inv_pow_eq_one_iff {G : Type*} [Group G] (x : G) (k : ℕ) :
    x⁻¹ ^ k = 1 ↔ x ^ k = 1 := by
  rw [inv_pow, inv_eq_one]

private def canonPow3 : List (List (Fin 4)) :=
  [ [0], [0, 2], [0, 0, 2] ]

private def hitsCanonPow (L : List (Fin 4)) : Bool :=
  [false, true].any fun sw =>
  [false, true].any fun fa =>
  [false, true].any fun fb =>
  [false, true].any fun rev =>
  (List.range L.length).any fun r =>
    let L1 := L.map (sym4 sw fa fb)
    let L2 := if rev then invRev4 L1 else L1
    let L3 := L2.rotate r
    canonPow3.contains L3

private lemma hitsCanonPow_len1 : ∀ a : Fin 4,
    isCycRed4 [a] = true → hitsCanonPow [a] = true := by decide
private lemma hitsCanonPow_len2_all : ∀ a b : Fin 4,
    isCycRed4 [a, b] = true → a = b ∨ hitsCanonPow [a, b] = true := by decide
private lemma hitsCanonPow_len3_all : ∀ a b c : Fin 4,
    isCycRed4 [a, b, c] = true → (a = b ∧ b = c) ∨ hitsCanonPow [a, b, c] = true := by decide

private lemma evalList_rotate_pow_eq_one_iff {G : Type*} [Group G] (x y : G)
    (L : List (Fin 2 × Bool)) (r k : ℕ) :
    (evalList x y (L.rotate r)) ^ k = 1 ↔ (evalList x y L) ^ k = 1 := by
  have h1 : ∀ M : List (Fin 2 × Bool),
      (evalList x y (M.rotate 1)) ^ k = 1 ↔ (evalList x y M) ^ k = 1 := by
    intro M
    cases M with
    | nil => simp [evalList]
    | cons hd tl =>
      have hrot : (hd :: tl).rotate 1 = tl ++ [hd] := by simp [List.rotate_cons_succ]
      rw [hrot, evalList_append]
      have hhd : evalList x y (hd :: tl) = evalList x y [hd] * evalList x y tl := by
        simp [evalList]
      rw [hhd]
      have hconj : evalList x y tl * evalList x y [hd] =
          (evalList x y [hd])⁻¹ * (evalList x y [hd] * evalList x y tl) * evalList x y [hd] := by
        group
      rw [hconj]
      simpa using conj_pow_eq_one_iff (evalList x y [hd])⁻¹ (evalList x y [hd] * evalList x y tl) k
  induction r with
  | zero => simp
  | succ r ih => rw [← List.rotate_rotate, h1]; exact ih

private lemma lift_mk_eq_evalList {G : Type*} [Group G] (g : Fin 2 → G)
    (L : List (Fin 2 × Bool)) :
    FreeGroup.lift g (FreeGroup.mk L) = evalList (g 0) (g 1) L := by
  unfold evalList
  rw [FreeGroup.lift_mk]
  congr 1
  apply List.map_congr_left
  intro ⟨⟨i, hi⟩, b⟩ _
  interval_cases i <;> cases b <;> rfl

private lemma isReduced_append {L₁ L₂ : List (Fin 2 × Bool)}
    (h1 : FreeGroup.IsReduced L₁) (h2 : FreeGroup.IsReduced L₂)
    (hbd : ∀ x y, L₁.getLast? = some x → L₂.head? = some y → ¬ (x.1 = y.1 ∧ x.2 = !y.2)) :
    FreeGroup.IsReduced (L₁ ++ L₂) := by
  induction L₁ with
  | nil => simpa using h2
  | cons a as ih =>
    cases as with
    | nil =>
      cases L₂ with
      | nil => exact h1
      | cons b bs =>
        rw [List.singleton_append, FreeGroup.IsReduced, List.isChain_cons_cons]
        refine ⟨?_, h2⟩
        intro h1'
        by_contra h2'
        exact hbd a b rfl rfl ⟨h1', by cases a.2 <;> cases b.2 <;> simp_all⟩
    | cons a' as' =>
      rw [List.cons_append, List.cons_append, FreeGroup.IsReduced, List.isChain_cons_cons]
      rw [FreeGroup.IsReduced, List.isChain_cons_cons] at h1
      exact ⟨h1.1, ih h1.2 (by simpa using hbd)⟩

private lemma isCycRed_no_cancel {R : List (Fin 2 × Bool)} (hR : IsCycRed R)
    {x y : Fin 2 × Bool} (hx : R.getLast? = some x) (hy : R.head? = some y) :
    ¬ (x.1 = y.1 ∧ x.2 = !y.2) := by
  have h2 := hR.2
  cases R with
  | nil => simp at hy
  | cons hd tl =>
    simp at hy; subst hy
    cases hr : (hd :: tl).reverse with
    | nil => simp at hr
    | cons lst rtl =>
      rw [hr] at h2
      have hx_eq : lst = x := by
        have := List.getLast?_eq_head?_reverse (xs := hd :: tl)
        rw [hr] at this; rw [this] at hx; simpa using hx
      rw [← hx_eq]
      rintro ⟨h1', h2'⟩
      exact h2 ⟨h1'.symm, by cases lst.2 <;> cases hd.2 <;> simp_all⟩

private lemma isCycRed_rotate_one {R : List (Fin 2 × Bool)} (hR : IsCycRed R) :
    IsCycRed (R.rotate 1) := by
  cases R with
  | nil => simpa using hR
  | cons hd tl =>
    cases tl with
    | nil => simpa using hR
    | cons b bs =>
      have hrot : (hd :: b :: bs).rotate 1 = (b :: bs) ++ [hd] := by simp [List.rotate_cons_succ]
      rw [hrot]
      have hred_hd : FreeGroup.IsReduced (hd :: b :: bs) := hR.1
      rw [FreeGroup.IsReduced, List.isChain_cons_cons] at hred_hd
      have hred_rot : FreeGroup.IsReduced ((b :: bs) ++ [hd]) := by
        refine isReduced_append hred_hd.2 (by simp [FreeGroup.IsReduced]) ?_
        intro x y hx hy
        simp at hy; subst hy
        have hx' : (hd :: b :: bs).getLast? = some x := by simpa using hx
        exact isCycRed_no_cancel hR hx' rfl
      refine ⟨hred_rot, ?_⟩
      have hrev : ((b :: bs) ++ [hd]).reverse = hd :: (b :: bs).reverse := by simp
      rw [hrev]
      intro ⟨h1, h2⟩
      have h3 := hred_hd.1 h1.symm
      rcases b with ⟨bi, bb⟩; rcases hd with ⟨hi, hb⟩
      dsimp only at h2 h3
      cases bb <;> cases hb <;> simp at h2 h3

private lemma isCycRed_rotate {R : List (Fin 2 × Bool)} (hR : IsCycRed R) (r : ℕ) :
    IsCycRed (R.rotate r) := by
  induction r with
  | zero => simpa using hR
  | succ r ih => rw [← List.rotate_rotate]; exact isCycRed_rotate_one ih

private lemma isReduced_of_append_left {A B : List (Fin 2 × Bool)}
    (h : FreeGroup.IsReduced (A ++ B)) : FreeGroup.IsReduced A := by
  induction A with
  | nil => simp [FreeGroup.IsReduced]
  | cons x xs ih =>
    cases xs with
    | nil => simp [FreeGroup.IsReduced]
    | cons y ys =>
      rw [List.cons_append, List.cons_append, FreeGroup.IsReduced, List.isChain_cons_cons] at h
      rw [FreeGroup.IsReduced, List.isChain_cons_cons]
      exact ⟨h.1, ih h.2⟩

private lemma isReduced_of_append_right {A B : List (Fin 2 × Bool)}
    (h : FreeGroup.IsReduced (A ++ B)) : FreeGroup.IsReduced B := by
  induction A with
  | nil => simpa using h
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases B with
      | nil => simp [FreeGroup.IsReduced]
      | cons b bs =>
        rw [List.singleton_append, FreeGroup.IsReduced, List.isChain_cons_cons] at h
        exact h.2
    | cons y ys =>
      rw [List.cons_append, List.cons_append, FreeGroup.IsReduced, List.isChain_cons_cons] at h
      exact ih h.2

private lemma conj_cycRed_length_le (z : FreeGroup (Fin 2)) (hz1 : z ≠ 1)
    (hz : IsCycRed z.toWord) (c : FreeGroup (Fin 2)) :
    len z ≤ len (c * z * c⁻¹) := by
  have hz_ne : z.toWord ≠ [] := fun h => hz1 (FreeGroup.toWord_eq_nil_iff.mp h)
  have hmain : ∀ (L : List (Fin 2 × Bool)),
      ∃ (P : List (Fin 2 × Bool)) (r : ℕ),
        (FreeGroup.mk L * z * (FreeGroup.mk L)⁻¹).toWord =
          P ++ z.toWord.rotate r ++ FreeGroup.invRev P := by
    intro L
    induction L with
    | nil =>
      refine ⟨[], 0, ?_⟩
      have h1 : (FreeGroup.mk ([] : List (Fin 2 × Bool))) = 1 := rfl
      simp [h1, FreeGroup.invRev]
    | cons l ls ih =>
      rcases ih with ⟨P, r, hih⟩
      let w := FreeGroup.mk ls * z * (FreeGroup.mk ls)⁻¹
      let R := z.toWord.rotate r
      have hRcr : IsCycRed R := isCycRed_rotate hz r
      have hRne : R ≠ [] := by intro h; exact hz_ne (by simpa [R] using congrArg List.length h)
      have hw_word : w.toWord = P ++ R ++ FreeGroup.invRev P := hih
      have hw_red : FreeGroup.IsReduced (P ++ R ++ FreeGroup.invRev P) :=
        hw_word ▸ FreeGroup.isReduced_toWord
      have hstep_eq : FreeGroup.mk (l :: ls) * z * (FreeGroup.mk (l :: ls))⁻¹ =
          FreeGroup.mk [l] * w * (FreeGroup.mk [l])⁻¹ := by
        dsimp only [w]
        have hmk : FreeGroup.mk (l :: ls) = FreeGroup.mk [l] * FreeGroup.mk ls := rfl
        rw [hmk, mul_inv_rev]; group
      rw [hstep_eq]
      have hlinv : (FreeGroup.mk [l])⁻¹ = FreeGroup.mk [(l.1, !l.2)] := by
        change FreeGroup.mk (FreeGroup.invRev [l]) = _; simp [FreeGroup.invRev]
      cases P with
      | cons p P' =>
        by_cases hcancel : l.1 = p.1 ∧ l.2 = !p.2
        · -- Cancels with head of P and last of invRev P
          refine ⟨P', r, ?_⟩
          have hp_inv : (l.1, !l.2) = p := by
            rcases l with ⟨li, lb⟩; rcases p with ⟨pi, pb⟩
            simp at hcancel; rcases hcancel with ⟨rfl, rfl⟩; simp
          have hlinv_p : l = (p.1, !p.2) := by
            rcases l with ⟨li, lb⟩; rcases p with ⟨pi, pb⟩
            simp at hcancel; rcases hcancel with ⟨rfl, rfl⟩; simp
          have hred' : FreeGroup.IsReduced (P' ++ R ++ FreeGroup.invRev P') := by
            have h1 : (p :: P') ++ R ++ FreeGroup.invRev (p :: P') =
                [p] ++ ((P' ++ R ++ FreeGroup.invRev P') ++ [(p.1, !p.2)]) := by
              simp [FreeGroup.invRev, List.append_assoc]
            rw [h1] at hw_red
            exact isReduced_of_append_left (isReduced_of_append_right hw_red)
          have hfg : FreeGroup.mk [l] * w * (FreeGroup.mk [l])⁻¹ =
              FreeGroup.mk (P' ++ R ++ FreeGroup.invRev P') := by
            rw [← FreeGroup.mk_toWord (x := w), hw_word, hlinv]
            have h1 : FreeGroup.mk ((p :: P') ++ R ++ FreeGroup.invRev (p :: P')) =
                FreeGroup.mk [p] * FreeGroup.mk (P' ++ R ++ FreeGroup.invRev P') *
                  FreeGroup.mk [(p.1, !p.2)] := by
              have hlist : (p :: P') ++ R ++ FreeGroup.invRev (p :: P') =
                  [p] ++ (P' ++ R ++ FreeGroup.invRev P') ++ [(p.1, !p.2)] := by
                simp [FreeGroup.invRev, List.append_assoc]
              rw [hlist]; rfl
            rw [h1, hp_inv, hlinv_p]
            have hc1 : FreeGroup.mk [(p.1, !p.2)] * FreeGroup.mk [p] = 1 := by
              have : FreeGroup.mk [(p.1, !p.2)] = (FreeGroup.mk [p])⁻¹ := by
                change _ = FreeGroup.mk (FreeGroup.invRev [p]); simp [FreeGroup.invRev]
              rw [this, inv_mul_cancel]
            have hc2 : FreeGroup.mk [(p.1, !p.2)] * FreeGroup.mk [p] = 1 := hc1
            calc FreeGroup.mk [(p.1, !p.2)] *
                  (FreeGroup.mk [p] * FreeGroup.mk (P' ++ R ++ FreeGroup.invRev P') *
                    FreeGroup.mk [(p.1, !p.2)]) * FreeGroup.mk [p]
                = (FreeGroup.mk [(p.1, !p.2)] * FreeGroup.mk [p]) *
                    FreeGroup.mk (P' ++ R ++ FreeGroup.invRev P') *
                    (FreeGroup.mk [(p.1, !p.2)] * FreeGroup.mk [p]) := by group
              _ = FreeGroup.mk (P' ++ R ++ FreeGroup.invRev P') := by rw [hc1, one_mul, mul_one]
          rw [hfg, FreeGroup.toWord_mk, hred'.reduce_eq]
        · -- Does not cancel: prepend l to (p :: P')
          refine ⟨l :: p :: P', r, ?_⟩
          have hlist : (l :: p :: P') ++ R ++ FreeGroup.invRev (l :: p :: P') =
              [l] ++ ((p :: P') ++ R ++ FreeGroup.invRev (p :: P')) ++ [(l.1, !l.2)] := by
            simp [FreeGroup.invRev, List.append_assoc]
          have hred1 : FreeGroup.IsReduced ([l] ++ ((p :: P') ++ R ++ FreeGroup.invRev (p :: P'))) := by
            refine isReduced_append (by simp [FreeGroup.IsReduced]) hw_red ?_
            intro x y hx hy
            simp at hx hy; subst hx; subst hy
            exact hcancel
          have hred2 : FreeGroup.IsReduced
              ([l] ++ ((p :: P') ++ R ++ FreeGroup.invRev (p :: P')) ++ [(l.1, !l.2)]) := by
            refine isReduced_append hred1 (by simp [FreeGroup.IsReduced]) ?_
            intro x y hx hy
            simp at hy; subst hy
            have hlast : ([l] ++ ((p :: P') ++ R ++ FreeGroup.invRev (p :: P'))).getLast? =
                some (p.1, !p.2) := by
              have hinvp : FreeGroup.invRev (p :: P') = FreeGroup.invRev P' ++ [(p.1, !p.2)] := by
                simp [FreeGroup.invRev]
              rw [hinvp]
              simp only [← List.append_assoc]
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
              rfl
            rw [hlast] at hx
            simp at hx; subst hx
            rintro ⟨h1, h2⟩
            exact hcancel ⟨h1.symm, by cases l.2 <;> cases p.2 <;> simp_all⟩
          have hfg : FreeGroup.mk [l] * w * (FreeGroup.mk [l])⁻¹ =
              FreeGroup.mk ((l :: p :: P') ++ R ++ FreeGroup.invRev (l :: p :: P')) := by
            rw [← FreeGroup.mk_toWord (x := w), hw_word, hlinv, hlist]; rfl
          rw [hfg, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq (hlist ▸ hred2)]
      | nil =>
        cases hR : R with
        | nil => exact absurd hR hRne
        | cons hd tl =>
          by_cases hcancel : l.1 = hd.1 ∧ l.2 = !hd.2
          · -- Cancels with head of R -> rotates R by 1
            refine ⟨[], r + 1, ?_⟩
            have hrot : z.toWord.rotate (r + 1) = tl ++ [hd] := by
              rw [← List.rotate_rotate]; change R.rotate 1 = tl ++ [hd]
              rw [hR]; simp [List.rotate_cons_succ]
            have hred' : FreeGroup.IsReduced (tl ++ [hd]) := by
              rw [← hrot]; exact (isCycRed_rotate hz (r + 1)).1
            have hlinv_hd : l = (hd.1, !hd.2) := by
              rcases l with ⟨li, lb⟩; rcases hd with ⟨hi, hb⟩
              simp at hcancel; rcases hcancel with ⟨rfl, rfl⟩; simp
            have hhd_inv : (l.1, !l.2) = hd := by
              rcases l with ⟨li, lb⟩; rcases hd with ⟨hi, hb⟩
              simp at hcancel; rcases hcancel with ⟨rfl, rfl⟩; simp
            have hfg : FreeGroup.mk [l] * w * (FreeGroup.mk [l])⁻¹ =
                FreeGroup.mk (tl ++ [hd]) := by
              rw [← FreeGroup.mk_toWord (x := w), hw_word, hlinv]
              simp only [List.nil_append, FreeGroup.invRev, List.reverse_nil, List.map_nil,
                List.append_nil]
              rw [hR, hhd_inv, hlinv_hd]
              have hsplit : FreeGroup.mk (hd :: tl) = FreeGroup.mk [hd] * FreeGroup.mk tl := rfl
              have hc : FreeGroup.mk [(hd.1, !hd.2)] * FreeGroup.mk [hd] = 1 := by
                have : FreeGroup.mk [(hd.1, !hd.2)] = (FreeGroup.mk [hd])⁻¹ := by
                  change _ = FreeGroup.mk (FreeGroup.invRev [hd]); simp [FreeGroup.invRev]
                rw [this, inv_mul_cancel]
              rw [hsplit]
              calc FreeGroup.mk [(hd.1, !hd.2)] * (FreeGroup.mk [hd] * FreeGroup.mk tl) *
                    FreeGroup.mk [hd]
                  = (FreeGroup.mk [(hd.1, !hd.2)] * FreeGroup.mk [hd]) *
                      (FreeGroup.mk tl * FreeGroup.mk [hd]) := by group
                _ = FreeGroup.mk tl * FreeGroup.mk [hd] := by rw [hc, one_mul]
                _ = FreeGroup.mk (tl ++ [hd]) := rfl
            rw [hfg, FreeGroup.toWord_mk, hred'.reduce_eq]
            simp [FreeGroup.invRev, hrot]
          · let lst := (hd :: tl).getLast (List.cons_ne_nil hd tl)
            by_cases hlst : l = lst
            · -- Cancels with last of R -> rotates R by (R.length - 1)
              refine ⟨[], r + (R.length - 1), ?_⟩
              let init := (hd :: tl).dropLast
              have hR_split : hd :: tl = init ++ [lst] :=
                (List.dropLast_append_getLast (List.cons_ne_nil hd tl)).symm
              have hinit_len : init.length = R.length - 1 := by
                rw [hR]; exact List.length_dropLast
              have hrot : z.toWord.rotate (r + (R.length - 1)) = lst :: init := by
                rw [← List.rotate_rotate]; change R.rotate (R.length - 1) = lst :: init
                rw [← hinit_len, hR, hR_split]
                have hrot_app : ∀ (A B : List (Fin 2 × Bool)), (A ++ B).rotate A.length = B ++ A := by
                  intro A B
                  induction A generalizing B with
                  | nil => simp
                  | cons a as ih =>
                    rw [List.length_cons, List.cons_append]
                    have h1 : (a :: (as ++ B)).rotate 1 = (as ++ B) ++ [a] := by
                      simp [List.rotate_cons_succ]
                    rw [show (a :: (as ++ B)).rotate (as.length + 1) =
                        ((a :: (as ++ B)).rotate 1).rotate as.length by
                      rw [List.rotate_rotate, add_comm]]
                    rw [h1, List.append_assoc]
                    simp [List.append_assoc, ih (B ++ [a])]
                simp [hrot_app init [lst]]
              have hred' : FreeGroup.IsReduced (lst :: init) := by
                rw [← hrot]; exact (isCycRed_rotate hz (r + (R.length - 1))).1
              have hfg : FreeGroup.mk [l] * w * (FreeGroup.mk [l])⁻¹ =
                  FreeGroup.mk (lst :: init) := by
                rw [← FreeGroup.mk_toWord (x := w), hw_word, hlinv, hlst]
                simp only [List.nil_append, FreeGroup.invRev, List.reverse_nil, List.map_nil,
                  List.append_nil]
                rw [hR, hR_split]
                have hsplit : FreeGroup.mk (init ++ [lst]) =
                    FreeGroup.mk init * FreeGroup.mk [lst] := rfl
                have hc : FreeGroup.mk [lst] * FreeGroup.mk [(lst.1, !lst.2)] = 1 := by
                  have : FreeGroup.mk [(lst.1, !lst.2)] = (FreeGroup.mk [lst])⁻¹ := by
                    change _ = FreeGroup.mk (FreeGroup.invRev [lst]); simp [FreeGroup.invRev]
                  rw [this, mul_inv_cancel]
                rw [hsplit]
                calc FreeGroup.mk [lst] * (FreeGroup.mk init * FreeGroup.mk [lst]) *
                      FreeGroup.mk [(lst.1, !lst.2)]
                    = (FreeGroup.mk [lst] * FreeGroup.mk init) *
                        (FreeGroup.mk [lst] * FreeGroup.mk [(lst.1, !lst.2)]) := by group
                  _ = FreeGroup.mk [lst] * FreeGroup.mk init := by rw [hc, mul_one]
                  _ = FreeGroup.mk (lst :: init) := rfl
              rw [hfg, FreeGroup.toWord_mk, hred'.reduce_eq]
              simp [FreeGroup.invRev, hrot]
            · -- Neither head nor last cancels: P' = [l]
              refine ⟨[l], r, ?_⟩
              have hlist : [l] ++ R ++ FreeGroup.invRev [l] = [l] ++ R ++ [(l.1, !l.2)] := by
                simp [FreeGroup.invRev]
              have hred1 : FreeGroup.IsReduced ([l] ++ R) := by
                refine isReduced_append (by simp [FreeGroup.IsReduced]) hRcr.1 ?_
                intro x y hx hy
                rw [hR] at hy
                simp at hx hy; subst hx; subst hy
                exact hcancel
              have hred2 : FreeGroup.IsReduced ([l] ++ R ++ [(l.1, !l.2)]) := by
                refine isReduced_append hred1 (by simp [FreeGroup.IsReduced]) ?_
                intro x y hx hy
                simp at hy; subst hy
                have hx' : x = lst := by
                  rw [List.getLast?_append_of_ne_nil _ hRne, hR,
                    List.getLast?_eq_some_getLast (List.cons_ne_nil hd tl)] at hx
                  simpa [lst] using hx.symm
                subst hx'
                rintro ⟨h1, h2⟩
                apply hlst
                rcases l with ⟨li, lb⟩; rcases lst with ⟨si, sb⟩
                simp at h1 h2
                exact Prod.ext h1.symm (by cases lb <;> cases sb <;> simp_all)
              have hfg : FreeGroup.mk [l] * w * (FreeGroup.mk [l])⁻¹ =
                  FreeGroup.mk ([l] ++ R ++ FreeGroup.invRev [l]) := by
                rw [← FreeGroup.mk_toWord (x := w), hw_word, hlinv, hlist]
                simp [FreeGroup.invRev]
              rw [hfg, FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq (hlist ▸ hred2)]
  rcases hmain c.toWord with ⟨P, r, h⟩
  rw [FreeGroup.mk_toWord] at h
  unfold len
  rw [h]
  simp only [List.length_append, List.length_rotate, FreeGroup.invRev, List.length_map,
    List.length_reverse]
  omega

/-- If `w = v ^ k` (`k ≥ 2`) has `len w ≤ 6`, then `ev g w ≠ 1` follows from our 8 checks. -/
private lemma no_short_proper_power {G : Type*} [Group G] (g : Fin 2 → G)
    (ha : ∀ k, 1 ≤ k → k ≤ 6 → g 0 ^ k ≠ 1)
    (hb : ∀ k, 1 ≤ k → k ≤ 6 → g 1 ^ k ≠ 1)
    (hab2 : (g 0 * g 1) ^ 2 ≠ 1) (hab3 : (g 0 * g 1) ^ 3 ≠ 1)
    (haB2 : (g 0 * (g 1)⁻¹) ^ 2 ≠ 1) (haB3 : (g 0 * (g 1)⁻¹) ^ 3 ≠ 1)
    (ha2b2 : (g 0 ^ 2 * g 1) ^ 2 ≠ 1) (ha2B2 : (g 0 ^ 2 * (g 1)⁻¹) ^ 2 ≠ 1)
    (hab2_2 : (g 0 * g 1 ^ 2) ^ 2 ≠ 1) (haB2_2 : (g 0 * (g 1)⁻¹ ^ 2) ^ 2 ≠ 1)
    (w : FreeGroup (Fin 2)) (hw1 : w ≠ 1) (hlen : len w ≤ 6) (hpow : IsProperPower w) :
    FreeGroup.lift g w ≠ 1 := by
  intro hev
  -- Replace w by a conjugate with minimal toWord length (hence cyclically reduced)
  have hcr_ex : ∃ u : FreeGroup (Fin 2), u ≠ 1 ∧ len u ≤ 6 ∧
      FreeGroup.lift g u = 1 ∧ IsCycRed u.toWord ∧ IsProperPower u := by
    suffices ∀ m (u : FreeGroup (Fin 2)), len u = m → u ≠ 1 → m ≤ 6 →
        FreeGroup.lift g u = 1 → IsProperPower u →
        ∃ u' : FreeGroup (Fin 2), u' ≠ 1 ∧ len u' ≤ 6 ∧
          FreeGroup.lift g u' = 1 ∧ IsCycRed u'.toWord ∧ IsProperPower u' by
      exact this (len w) w rfl hw1 hlen hev hpow
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro u hm hu1 hm6 huev hupow
      by_cases hcr : IsCycRed u.toWord
      · exact ⟨u, hu1, hm ▸ hm6, huev, hcr, hupow⟩
      · have hred : FreeGroup.IsReduced u.toWord := FreeGroup.isReduced_toWord
        cases huw : u.toWord with
        | nil => exact absurd (FreeGroup.toWord_eq_nil_iff.mp huw) hu1
        | cons hd tl =>
          cases hrev : (hd :: tl).reverse with
          | nil => simp at hrev
          | cons lst rtl =>
            rcases hd with ⟨a, b⟩; rcases lst with ⟨c, d⟩
            have hcancel : a = c ∧ b = !d := by
              by_contra hnc; apply hcr
              exact ⟨hred, by rw [huw, hrev]; exact hnc⟩
            rcases hcancel with ⟨rfl, rfl⟩
            have htl_ne : tl ≠ [] := by
              intro hnil
              rw [hnil] at hrev
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                List.cons.injEq, Prod.mk.injEq] at hrev
              have : d = !d := hrev.1.2.symm; cases d <;> simp at this
            have hlast : tl.getLast htl_ne = (a, d) := by
              have hrev' : tl.reverse ++ [(a, !d)] = (a, d) :: rtl := by simpa using hrev
              have h1 : tl.reverse.head? = some (a, d) := by
                cases ht : tl.reverse with
                | nil => exact absurd (List.reverse_eq_nil_iff.mp ht) htl_ne
                | cons y ys => rw [ht] at hrev'; simpa using congrArg List.head? hrev'
              rw [← List.getLast?_eq_head?_reverse, List.getLast?_eq_some_getLast htl_ne] at h1
              exact Option.some.inj h1
            let mid := tl.dropLast
            let x := FreeGroup.mk [(a, !d)]
            let u' := FreeGroup.mk mid
            have hmid_eq : (a, !d) :: tl = (a, !d) :: (mid ++ [(a, d)]) := by
              congr 1; exact (List.dropLast_append_getLast htl_ne).symm.trans (by rw [hlast])
            have hx_inv : x⁻¹ = FreeGroup.mk [(a, d)] := by
              change FreeGroup.mk (FreeGroup.invRev [(a, !d)]) = _; simp [FreeGroup.invRev]
            have hu_eq : u = x * u' * x⁻¹ := by
              rw [← FreeGroup.mk_toWord (x := u), huw, hmid_eq, hx_inv]; rfl
            have hu'_eq : u' = x⁻¹ * u * x := by rw [hu_eq]; group
            have hlt : len u' < m := by
              calc len u' ≤ mid.length := len_mk_le mid
                _ = tl.length - 1 := List.length_dropLast
                _ < u.toWord.length := by rw [huw]; simp
                _ = m := hm
            have hu'_pow : IsProperPower u' := by
              rcases hupow with ⟨v, k, hk, rfl⟩
              refine ⟨x⁻¹ * v * x, k, hk, ?_⟩
              have hcp : ∀ n : ℕ, (x⁻¹ * v * x) ^ n = x⁻¹ * v ^ n * x := fun n => by
                induction n with
                | zero => simp
                | succ n ih => rw [pow_succ, pow_succ, ih]; group
              rw [hu'_eq, hcp]
            exact ih (len u') hlt u' rfl
              (fun h => hu1 (by rw [hu_eq, h, mul_one, mul_inv_cancel]))
              (by omega)
              (by rw [hu'_eq, map_mul, map_mul, map_inv, huev, mul_one, inv_mul_cancel])
              hu'_pow
  rcases hcr_ex with ⟨u, hu1, hu6, huev, hucr, ⟨v, k, hk2, huv⟩⟩
  have hv0_ex : ∃ (c v0 : FreeGroup (Fin 2)), v = c * v0 * c⁻¹ ∧ IsCycRed v0.toWord := by
    suffices ∀ m (v : FreeGroup (Fin 2)), len v = m →
        ∃ (c v0 : FreeGroup (Fin 2)), v = c * v0 * c⁻¹ ∧ IsCycRed v0.toWord by
      exact this (len v) v rfl
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro v hm
      by_cases hcr : IsCycRed v.toWord
      · exact ⟨1, v, by simp, hcr⟩
      · have hred : FreeGroup.IsReduced v.toWord := FreeGroup.isReduced_toWord
        cases hvw : v.toWord with
        | nil => exfalso; apply hcr; exact ⟨hred, by rw [hvw]; trivial⟩
        | cons hd tl =>
          cases hrev : (hd :: tl).reverse with
          | nil => simp at hrev
          | cons lst rtl =>
            rcases hd with ⟨a, b⟩; rcases lst with ⟨c, d⟩
            have hcancel : a = c ∧ b = !d := by
              by_contra hnc; apply hcr; exact ⟨hred, by rw [hvw, hrev]; exact hnc⟩
            rcases hcancel with ⟨rfl, rfl⟩
            have htl_ne : tl ≠ [] := by
              intro hnil; rw [hnil] at hrev
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                List.cons.injEq, Prod.mk.injEq] at hrev
              have : d = !d := hrev.1.2.symm; cases d <;> simp at this
            have hlast : tl.getLast htl_ne = (a, d) := by
              have hrev' : tl.reverse ++ [(a, !d)] = (a, d) :: rtl := by simpa using hrev
              have h1 : tl.reverse.head? = some (a, d) := by
                cases ht : tl.reverse with
                | nil => exact absurd (List.reverse_eq_nil_iff.mp ht) htl_ne
                | cons y ys => rw [ht] at hrev'; simpa using congrArg List.head? hrev'
              rw [← List.getLast?_eq_head?_reverse, List.getLast?_eq_some_getLast htl_ne] at h1
              exact Option.some.inj h1
            let mid := tl.dropLast
            let x := FreeGroup.mk [(a, !d)]
            let v' := FreeGroup.mk mid
            have hmid_eq : (a, !d) :: tl = (a, !d) :: (mid ++ [(a, d)]) := by
              congr 1; exact (List.dropLast_append_getLast htl_ne).symm.trans (by rw [hlast])
            have hx_inv : x⁻¹ = FreeGroup.mk [(a, d)] := by
              change FreeGroup.mk (FreeGroup.invRev [(a, !d)]) = _; simp [FreeGroup.invRev]
            have hv_eq : v = x * v' * x⁻¹ := by
              rw [← FreeGroup.mk_toWord (x := v), hvw, hmid_eq, hx_inv]; rfl
            have hlt : len v' < m := by
              calc len v' ≤ mid.length := len_mk_le mid
                _ = tl.length - 1 := List.length_dropLast
                _ < v.toWord.length := by rw [hvw]; simp
                _ = m := hm
            rcases ih (len v') hlt v' rfl with ⟨c', v0, hv', hv0cr⟩
            exact ⟨x * c', v0, by rw [hv_eq, hv']; group, hv0cr⟩
  rcases hv0_ex with ⟨c, v0, rfl, hv0cr⟩
  have hv0_ne1 : v0 ≠ 1 := by
    intro h; apply hu1; rw [huv, h]; simp
  have hv0_ne : v0.toWord ≠ [] := fun h => hv0_ne1 (FreeGroup.toWord_eq_nil_iff.mp h)
  have hrep_red : ∀ m : ℕ, FreeGroup.IsReduced (List.replicate m v0.toWord).flatten ∧
      (v0 ^ m).toWord = (List.replicate m v0.toWord).flatten := by
    intro m
    induction m with
    | zero => simp [FreeGroup.IsReduced]
    | succ m ih =>
      have h1 : FreeGroup.IsReduced (v0.toWord ++ (List.replicate m v0.toWord).flatten) := by
        refine isReduced_append hv0cr.1 ih.1 ?_
        intro x y hx hy
        cases hm : m with
        | zero => rw [hm] at hy; simp at hy
        | succ m' =>
          rw [hm, List.replicate_succ, List.flatten_cons] at hy
          cases hvw : v0.toWord with
          | nil => exact absurd hvw hv0_ne
          | cons hd tl =>
            rw [hvw] at hy
            exact isCycRed_no_cancel hv0cr hx (by rw [hvw]; simpa using hy)
      have h2 : (v0 ^ (m + 1)).toWord = v0.toWord ++ (List.replicate m v0.toWord).flatten := by
        rw [pow_succ', FreeGroup.toWord_mul, ih.2]
        exact h1.reduce_eq
      simpa [List.replicate_succ, List.flatten_cons] using And.intro h1 h2
  have hv0k_ne1 : v0 ^ k ≠ 1 := by
    intro h; apply hu1; rw [huv, conj_pow, h]; simp
  have hv0k_cr : IsCycRed (v0 ^ k).toWord := by
    refine ⟨FreeGroup.isReduced_toWord, ?_⟩
    rw [(hrep_red k).2]
    cases hk_eq : k with
    | zero => omega
    | succ k' =>
      cases hvw : v0.toWord with
      | nil => exact absurd hvw hv0_ne
      | cons hd tl =>
        have hhead : ((List.replicate (k' + 1) (hd :: tl)).flatten) =
            hd :: (tl ++ (List.replicate k' (hd :: tl)).flatten) := by
          simp [List.replicate_succ, List.flatten_cons]
        have hlast_eq : ((List.replicate (k' + 1) (hd :: tl)).flatten).reverse.head? =
            (hd :: tl).reverse.head? := by
          rw [← List.getLast?_eq_head?_reverse, ← List.getLast?_eq_head?_reverse]
          have hrev_app : (List.replicate (k' + 1) (hd :: tl)).flatten =
              (List.replicate k' (hd :: tl)).flatten ++ (hd :: tl) := by
            rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
          rw [hrev_app, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil hd tl)]
        rw [hhead]
        cases hrev : (hd :: (tl ++ (List.replicate k' (hd :: tl)).flatten)).reverse with
        | nil => simp at hrev
        | cons lst rtl =>
          rw [← hhead] at hrev
          rw [hrev] at hlast_eq
          cases hrev0 : (hd :: tl).reverse with
          | nil => simp at hrev0
          | cons lst0 rtl0 =>
            rw [hrev0] at hlast_eq
            have : lst = lst0 := by simpa using hlast_eq
            subst this
            have h2 := hv0cr.2
            rw [hvw, hrev0] at h2
            exact h2
  have hlen_min : len (v0 ^ k) ≤ len u := by
    have hu_conj : u = c * (v0 ^ k) * c⁻¹ := by rw [huv, conj_pow]
    rw [hu_conj]
    exact conj_cycRed_length_le (v0 ^ k) hv0k_ne1 hv0k_cr c
  have hlen_prod : k * len v0 ≤ 6 := by
    have hmul : len (v0 ^ k) = k * len v0 := by
      unfold len
      rw [(hrep_red k).2, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    omega
  have hv0_pos : 1 ≤ len v0 := len_pos_of_ne_one hv0_ne1
  have hv0_le3 : v0.toWord.length ≤ 3 := by
    change 1 ≤ v0.toWord.length at hv0_pos
    change k * v0.toWord.length ≤ 6 at hlen_prod
    nlinarith
  have hv0_ev : (evalList (g 0) (g 1) v0.toWord) ^ k = 1 := by
    have h1 : FreeGroup.lift g (c * (v0 ^ k) * c⁻¹) = 1 := by
      rwa [← conj_pow, ← huv]
    rw [map_mul, map_mul, map_inv, map_pow] at h1
    have h2 : (FreeGroup.lift g v0) ^ k = 1 := by
      have := (conj_pow_eq_one_iff (FreeGroup.lift g c) (FreeGroup.lift g v0) k).mp
        (by rw [conj_pow]; exact h1)
      exact this
    rwa [← FreeGroup.mk_toWord (x := v0), lift_mk_eq_evalList] at h2
  -- Helper: single-letter power contradiction
  have hsingle_contra : ∀ (c0 : Fin 4) (m : ℕ), 1 ≤ m → m ≤ 6 →
      (evalList (g 0) (g 1) [decLetter c0]) ^ m = 1 → False := by
    intro c0 m hm1 hm6 hm_eq
    fin_cases c0
    · exact ha m hm1 hm6 (by simpa [decLetter, evalList] using hm_eq)
    · exact ha m hm1 hm6 ((inv_pow_eq_one_iff (g 0) m).mp (by simpa [decLetter, evalList] using hm_eq))
    · exact hb m hm1 hm6 (by simpa [decLetter, evalList] using hm_eq)
    · exact hb m hm1 hm6 ((inv_pow_eq_one_iff (g 1) m).mp (by simpa [decLetter, evalList] using hm_eq))
  let L4 := v0.toWord.map encLetter
  have hL4_len : L4.length = v0.toWord.length := List.length_map _
  have hL4_cr : isCycRed4 L4 = true := isCycRed4_of_isCycRed v0.toWord hv0cr
  have hdec_v0 : v0.toWord = L4.map decLetter := by
    simp only [L4, List.map_map]
    have : (decLetter ∘ encLetter) = id := funext decLetter_encLetter
    rw [this, List.map_id]
  have hhit_or_eq : hitsCanonPow L4 = true := by
    rcases hL4 : L4 with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, rest⟩⟩⟩
    · rw [hL4] at hL4_len; simp at hL4_len; change 1 ≤ v0.toWord.length at hv0_pos; omega
    · rw [hL4] at hL4_cr; exact hitsCanonPow_len1 c1 hL4_cr
    · rw [hL4] at hL4_cr
      rcases hitsCanonPow_len2_all c1 c2 hL4_cr with rfl | hhit
      · exfalso
        have hv0w : v0.toWord = [decLetter c1, decLetter c1] := by rw [hdec_v0, hL4]; rfl
        rw [hv0w] at hv0_ev
        have hev_sq : evalList (g 0) (g 1) [decLetter c1, decLetter c1] =
            (evalList (g 0) (g 1) [decLetter c1]) ^ 2 := by
          rw [show [decLetter c1, decLetter c1] = [decLetter c1] ++ [decLetter c1] from rfl,
            evalList_append, sq]
        rw [hev_sq, ← pow_mul] at hv0_ev
        have hk3 : 2 * k ≤ 6 := by
          have hv2 : v0.toWord.length = 2 := by rw [hv0w]; rfl
          change k * v0.toWord.length ≤ 6 at hlen_prod
          rw [hv2] at hlen_prod; omega
        exact hsingle_contra c1 (2 * k) (by omega) hk3 hv0_ev
      · exact hhit
    · cases rest with
      | nil =>
        rw [hL4] at hL4_cr
        rcases hitsCanonPow_len3_all c1 c2 c3 hL4_cr with ⟨rfl, rfl⟩ | hhit
        · exfalso
          have hv0w : v0.toWord = [decLetter c1, decLetter c1, decLetter c1] := by
            rw [hdec_v0, hL4]; rfl
          rw [hv0w] at hv0_ev
          have hev_cube : evalList (g 0) (g 1) [decLetter c1, decLetter c1, decLetter c1] =
              (evalList (g 0) (g 1) [decLetter c1]) ^ 3 := by
            rw [show [decLetter c1, decLetter c1, decLetter c1] =
                [decLetter c1] ++ ([decLetter c1] ++ [decLetter c1]) from rfl,
              evalList_append, evalList_append, pow_succ, pow_succ, pow_one, mul_assoc]
          rw [hev_cube, ← pow_mul] at hv0_ev
          have hk6 : 3 * k ≤ 6 := by
            have hv3 : v0.toWord.length = 3 := by rw [hv0w]; rfl
            change k * v0.toWord.length ≤ 6 at hlen_prod
            rw [hv3] at hlen_prod; omega
          exact hsingle_contra c1 (3 * k) (by omega) hk6 hv0_ev
        · exact hhit
      | cons _ _ => rw [hL4] at hL4_len; simp at hL4_len; omega
  simp only [hitsCanonPow, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_range, List.contains_eq_mem, decide_eq_true_eq] at hhit_or_eq
  rcases hhit_or_eq with ⟨sw, _, fa, _, fb, _, rev, _, r, _, hmem⟩
  let x0 := if fa then (g 0)⁻¹ else g 0
  let y0 := if fb then (g 1)⁻¹ else g 1
  let x' := if sw then y0 else x0
  let y' := if sw then x0 else y0
  let L1 := v0.toWord.map (symLetter sw fa fb)
  let L2 := if rev then FreeGroup.invRev L1 else L1
  have hev1 : (evalList x' y' L1) ^ k = 1 := by
    rw [evalList_sym sw fa fb (g 0) (g 1) v0.toWord]; exact hv0_ev
  have hev2 : (evalList x' y' L2) ^ k = 1 := by
    cases rev
    · exact hev1
    · simp only [L2, ↓reduceIte, evalList_invRev]
      exact (inv_pow_eq_one_iff _ k).mpr hev1
  have hev3 : (evalList x' y' (L2.rotate r)) ^ k = 1 :=
    (evalList_rotate_pow_eq_one_iff x' y' L2 r k).mpr hev2
  have hmap1 : L4.map (sym4 sw fa fb) = L1.map encLetter := by
    simp only [L4, L1, List.map_map]
    congr 1; funext p; exact sym4_encLetter sw fa fb p
  have hinv_enc : ∀ p : Fin 2 × Bool, inv4 (encLetter p) = encLetter (p.1, !p.2) := by
    intro ⟨⟨i, hi⟩, b⟩; interval_cases i <;> cases b <;> rfl
  have hmap2 : (if rev then invRev4 (L4.map (sym4 sw fa fb)) else L4.map (sym4 sw fa fb)) =
      L2.map encLetter := by
    rw [hmap1]
    cases rev
    · rfl
    · simp only [L2, ↓reduceIte, invRev4, FreeGroup.invRev, List.map_reverse, List.map_map]
      congr 1; apply List.map_congr_left; intro p _; exact hinv_enc p
  have hmap3 : (if rev then invRev4 (L4.map (sym4 sw fa fb)) else L4.map (sym4 sw fa fb)).rotate r =
      (L2.rotate r).map encLetter := by
    rw [hmap2, List.map_rotate]
  rw [hmap3] at hmem
  have hlen3 : (L2.rotate r).length = len v0 := by
    rw [List.length_rotate]
    have hL2 : L2.length = v0.toWord.length := by
      cases rev
      · simp [L2, L1]
      · simp [L2, L1, FreeGroup.invRev]
    exact hL2
  have hdec : ∀ C : List (Fin 4), (L2.rotate r).map encLetter = C →
      L2.rotate r = C.map decLetter := by
    intro C hC
    rw [← hC, List.map_map]
    have : (decLetter ∘ encLetter) = id := funext decLetter_encLetter
    rw [this, List.map_id]
  simp only [canonPow3, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hC | hC | hC
  · -- [0]: x'^k = 1 with 2 ≤ k ≤ 6
    have hL := hdec _ hC
    rw [hL] at hev3 hlen3
    have hk6 : k ≤ 6 := by
      have hlen1 : len v0 = 1 := by simpa using hlen3.symm
      rw [hlen1] at hlen_prod; omega
    have hxk : x' ^ k = 1 := by simpa [decLetter, evalList] using hev3
    cases sw <;> cases fa <;> cases fb
    · exact ha k (by omega) hk6 (by simpa [x', x0] using hxk)
    · exact ha k (by omega) hk6 (by simpa [x', x0] using hxk)
    · exact ha k (by omega) hk6 ((inv_pow_eq_one_iff (g 0) k).mp (by simpa [x', x0] using hxk))
    · exact ha k (by omega) hk6 ((inv_pow_eq_one_iff (g 0) k).mp (by simpa [x', x0] using hxk))
    · exact hb k (by omega) hk6 (by simpa [x', y0] using hxk)
    · exact hb k (by omega) hk6 ((inv_pow_eq_one_iff (g 1) k).mp (by simpa [x', y0] using hxk))
    · exact hb k (by omega) hk6 (by simpa [x', y0] using hxk)
    · exact hb k (by omega) hk6 ((inv_pow_eq_one_iff (g 1) k).mp (by simpa [x', y0] using hxk))
  · -- [0, 2]: (x' * y')^k = 1 with k ∈ {2, 3}
    have hL := hdec _ hC
    rw [hL] at hev3 hlen3
    have hlen2 : len v0 = 2 := by simpa using hlen3.symm
    have hk23 : k = 2 ∨ k = 3 := by rw [hlen2] at hlen_prod; omega
    have hxyk : (x' * y') ^ k = 1 := by simpa [decLetter, evalList] using hev3
    have habk : (g 0 * g 1) ^ k ≠ 1 := by rcases hk23 with rfl | rfl <;> assumption
    have haBk : (g 0 * (g 1)⁻¹) ^ k ≠ 1 := by rcases hk23 with rfl | rfl <;> assumption
    cases sw <;> cases fa <;> cases fb
    · exact habk (by simpa [x', y', x0, y0] using hxyk)
    · exact haBk (by simpa [x', y', x0, y0] using hxyk)
    · apply haBk
      have h1 : ((g 0)⁻¹ * g 1) ^ k = 1 := by simpa [x', y', x0, y0] using hxyk
      have h2 : ((g 1)⁻¹ * g 0) ^ k = 1 := by
        simpa [mul_inv_rev] using (inv_pow_eq_one_iff _ k).mpr h1
      have h3 : (g 0 * ((g 1)⁻¹ * g 0) * (g 0)⁻¹) ^ k = 1 :=
        (conj_pow_eq_one_iff (g 0) _ k).mpr h2
      simpa [mul_assoc] using h3
    · apply habk
      have h1 : ((g 0)⁻¹ * (g 1)⁻¹) ^ k = 1 := by simpa [x', y', x0, y0] using hxyk
      have h2 : (g 1 * g 0) ^ k = 1 := by
        simpa [mul_inv_rev] using (inv_pow_eq_one_iff _ k).mpr h1
      have h3 : (g 0 * (g 1 * g 0) * (g 0)⁻¹) ^ k = 1 :=
        (conj_pow_eq_one_iff (g 0) _ k).mpr h2
      simpa [mul_assoc] using h3
    · apply habk
      have h1 : (g 1 * g 0) ^ k = 1 := by simpa [x', y', x0, y0] using hxyk
      have h3 : (g 0 * (g 1 * g 0) * (g 0)⁻¹) ^ k = 1 :=
        (conj_pow_eq_one_iff (g 0) _ k).mpr h1
      simpa [mul_assoc] using h3
    · apply haBk
      have h1 : ((g 1)⁻¹ * g 0) ^ k = 1 := by simpa [x', y', x0, y0] using hxyk
      have h3 : (g 0 * ((g 1)⁻¹ * g 0) * (g 0)⁻¹) ^ k = 1 :=
        (conj_pow_eq_one_iff (g 0) _ k).mpr h1
      simpa [mul_assoc] using h3
    · apply haBk
      have h1 : (g 1 * (g 0)⁻¹) ^ k = 1 := by simpa [x', y', x0, y0] using hxyk
      simpa [mul_inv_rev] using (inv_pow_eq_one_iff _ k).mpr h1
    · apply habk
      have h1 : ((g 1)⁻¹ * (g 0)⁻¹) ^ k = 1 := by simpa [x', y', x0, y0] using hxyk
      simpa [mul_inv_rev] using (inv_pow_eq_one_iff _ k).mpr h1
  · -- [0, 0, 2]: (x' ^ 2 * y')^2 = 1 with k = 2
    have hL := hdec _ hC
    rw [hL] at hev3 hlen3
    have hlen3' : len v0 = 3 := by simpa using hlen3.symm
    have hk2' : k = 2 := by rw [hlen3'] at hlen_prod; omega
    subst hk2'
    have hx2y : (x' ^ 2 * y') ^ 2 = 1 := by simpa [decLetter, evalList, sq, mul_assoc] using hev3
    cases sw <;> cases fa <;> cases fb
    · exact ha2b2 (by simpa [x', y', x0, y0] using hx2y)
    · exact ha2B2 (by simpa [x', y', x0, y0] using hx2y)
    · apply ha2B2
      have h1 : ((g 0)⁻¹ ^ 2 * g 1) ^ 2 = 1 := by simpa [x', y', x0, y0] using hx2y
      have h2 : ((g 1)⁻¹ * g 0 ^ 2) ^ 2 = 1 := by
        simpa [mul_inv_rev, inv_pow] using (inv_pow_eq_one_iff _ 2).mpr h1
      have h3 : (g 0 ^ 2 * ((g 1)⁻¹ * g 0 ^ 2) * (g 0 ^ 2)⁻¹) ^ 2 = 1 :=
        (conj_pow_eq_one_iff (g 0 ^ 2) _ 2).mpr h2
      simpa [mul_assoc] using h3
    · apply ha2b2
      have h1 : ((g 0)⁻¹ ^ 2 * (g 1)⁻¹) ^ 2 = 1 := by simpa [x', y', x0, y0] using hx2y
      have h2 : (g 1 * g 0 ^ 2) ^ 2 = 1 := by
        simpa [mul_inv_rev, inv_pow] using (inv_pow_eq_one_iff _ 2).mpr h1
      have h3 : (g 0 ^ 2 * (g 1 * g 0 ^ 2) * (g 0 ^ 2)⁻¹) ^ 2 = 1 :=
        (conj_pow_eq_one_iff (g 0 ^ 2) _ 2).mpr h2
      simpa [mul_assoc] using h3
    · apply hab2_2
      have h1 : (g 1 ^ 2 * g 0) ^ 2 = 1 := by simpa [x', y', x0, y0] using hx2y
      have h3 : (g 0 * (g 1 ^ 2 * g 0) * (g 0)⁻¹) ^ 2 = 1 :=
        (conj_pow_eq_one_iff (g 0) _ 2).mpr h1
      simpa [mul_assoc] using h3
    · apply haB2_2
      have h1 : ((g 1)⁻¹ ^ 2 * g 0) ^ 2 = 1 := by simpa [x', y', x0, y0] using hx2y
      have h3 : (g 0 * ((g 1)⁻¹ ^ 2 * g 0) * (g 0)⁻¹) ^ 2 = 1 :=
        (conj_pow_eq_one_iff (g 0) _ 2).mpr h1
      simpa [mul_assoc] using h3
    · apply haB2_2
      have h1 : (g 1 ^ 2 * (g 0)⁻¹) ^ 2 = 1 := by simpa [x', y', x0, y0] using hx2y
      simpa [mul_inv_rev, inv_pow] using (inv_pow_eq_one_iff _ 2).mpr h1
    · apply hab2_2
      have h1 : ((g 1)⁻¹ ^ 2 * (g 0)⁻¹) ^ 2 = 1 := by simpa [x', y', x0, y0] using hx2y
      simpa [mul_inv_rev, inv_pow] using (inv_pow_eq_one_iff _ 2).mpr h1

/-! #### Assembling the admissible girth-6 generating pair on `Alt(n)` for all `n ≥ 2000` -/

private lemma exists_admissible_girth_six (n : ℕ) (hn : 2000 ≤ n) :
    ∃ g : Fin 2 → alternatingGroup (Fin n), Admissible g ∧ girth g = 6 := by
  have hpq_ex : ∃ p q : ℕ, 1 ≤ p ∧ Odd p ∧ 12 * p + 5 * q = n ∧ 30 * p + 60 ≤ q ∧ 1 ≤ q := by
    let p : ℕ := match n % 5 with
      | 2 => 1
      | 1 => 3
      | 0 => 5
      | 4 => 7
      | _ => 9
    let q : ℕ := (n - 12 * p) / 5
    have hrem : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    refine ⟨p, q, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hrem with h | h | h | h | h <;> simp only [p, h] <;> omega
    · rcases hrem with h | h | h | h | h <;> simp only [p, h]
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨3, rfl⟩
    · rcases hrem with h | h | h | h | h <;> simp only [p, q, h] <;> omega
    · rcases hrem with h | h | h | h | h <;> simp only [p, q, h] <;> omega
    · rcases hrem with h | h | h | h | h <;> simp only [p, q, h] <;> omega
  rcases hpq_ex with ⟨p, q, hp1, hp_odd, hcard, hq_big, hq1⟩
  let a0 := aPerm p q hp1 hq1
  let b0 := bPerm p q hp1 hq1
  have hcard_eq : Fintype.card ((Fin p × Fin 12) ⊕ (Fin q × Fin 5)) = Fintype.card (Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  let e : V p q ≃ Fin n := Fintype.equivOfCardEq hcard_eq
  let φ : Equiv.Perm (V p q) ≃* Equiv.Perm (Fin n) :=
    { toEquiv := e.permCongr
      map_mul' := fun σ τ => e.permCongr_mul σ τ }
  have ha_mem : φ a0 ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    change Equiv.Perm.sign (e.permCongr a0) = 1
    rw [Equiv.Perm.sign_permCongr]
    exact sign_aPerm p q hp1 hq1 hp_odd
  have hb_mem : φ b0 ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    change Equiv.Perm.sign (e.permCongr b0) = 1
    rw [Equiv.Perm.sign_permCongr]
    exact sign_bPerm p q hp1 hq1 hp_odd
  let aAlt : alternatingGroup (Fin n) := ⟨φ a0, ha_mem⟩
  let bAlt : alternatingGroup (Fin n) := ⟨φ b0, hb_mem⟩
  let g : Fin 2 → alternatingGroup (Fin n) := ![aAlt, bAlt]
  have hg0 : g 0 = aAlt := rfl
  have hg1 : g 1 = bAlt := rfl
  have hclos0 : Subgroup.closure ({a0, b0} : Set (Equiv.Perm (V p q))) = alternatingGroup (V p q) := by
    by_cases hp_eq1 : p = 1
    · subst hp_eq1; exact closure_eq_alt_p1 q (by omega)
    · have hp3 : 3 ≤ p := by rcases hp_odd with ⟨m, rfl⟩; omega
      exact closure_eq_alt_ge3 p q hp3 hp_odd hq_big
  have hgen : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_pre : φ.symm x.1 ∈ alternatingGroup (V p q) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      have hsign := Equiv.Perm.sign_permCongr e.symm x.1
      change Equiv.Perm.sign (e.permCongr.symm x.1) = 1
      rw [Equiv.permCongr_symm, hsign]
      exact Equiv.Perm.mem_alternatingGroup.mp x.2
    rw [← hclos0] at hx_pre
    have hind : ∀ σ ∈ Subgroup.closure ({a0, b0} : Set (Equiv.Perm (V p q))),
        ∀ hσ : φ σ ∈ alternatingGroup (Fin n),
          (⟨φ σ, hσ⟩ : alternatingGroup (Fin n)) ∈ Subgroup.closure (Set.range g) := by
      intro σ hσ_mem
      refine Subgroup.closure_induction
        (p := fun σ _ => ∀ hσ : φ σ ∈ alternatingGroup (Fin n),
          (⟨φ σ, hσ⟩ : alternatingGroup (Fin n)) ∈ Subgroup.closure (Set.range g))
        ?_ ?_ ?_ ?_ hσ_mem
      · intro s hs hφs
        rcases hs with rfl | rfl
        · exact Subgroup.subset_closure ⟨0, Subtype.ext rfl⟩
        · exact Subgroup.subset_closure ⟨1, Subtype.ext rfl⟩
      · intro h1
        have : (⟨φ 1, h1⟩ : alternatingGroup (Fin n)) = 1 := Subtype.ext (map_one φ)
        rw [this]; exact Subgroup.one_mem _
      · intro s t hs ht ihs iht hst
        have hs_alt : φ s ∈ alternatingGroup (Fin n) := by
          rw [Equiv.Perm.mem_alternatingGroup]
          change Equiv.Perm.sign (e.permCongr s) = 1
          rw [Equiv.Perm.sign_permCongr]
          exact Equiv.Perm.mem_alternatingGroup.mp (hclos0 ▸ hs)
        have ht_alt : φ t ∈ alternatingGroup (Fin n) := by
          rw [Equiv.Perm.mem_alternatingGroup]
          change Equiv.Perm.sign (e.permCongr t) = 1
          rw [Equiv.Perm.sign_permCongr]
          exact Equiv.Perm.mem_alternatingGroup.mp (hclos0 ▸ ht)
        have hmul : (⟨φ (s * t), hst⟩ : alternatingGroup (Fin n)) =
            ⟨φ s, hs_alt⟩ * ⟨φ t, ht_alt⟩ := Subtype.ext (map_mul φ s t)
        rw [hmul]
        exact Subgroup.mul_mem _ (ihs hs_alt) (iht ht_alt)
      · intro s hs ihs hsinv
        have hs_alt : φ s ∈ alternatingGroup (Fin n) := by
          rw [Equiv.Perm.mem_alternatingGroup]
          change Equiv.Perm.sign (e.permCongr s) = 1
          rw [Equiv.Perm.sign_permCongr]
          exact Equiv.Perm.mem_alternatingGroup.mp (hclos0 ▸ hs)
        have hinv : (⟨φ s⁻¹, hsinv⟩ : alternatingGroup (Fin n)) =
            (⟨φ s, hs_alt⟩ : alternatingGroup (Fin n))⁻¹ := Subtype.ext (map_inv φ s)
        rw [hinv]
        exact Subgroup.inv_mem _ (ihs hs_alt)
    have hres := hind (φ.symm x.1) hx_pre (by simp [x.2])
    have hx_eq : (⟨φ (φ.symm x.1), by simp [x.2]⟩ : alternatingGroup (Fin n)) = x :=
      Subtype.ext (φ.apply_symm_apply x.1)
    rwa [hx_eq] at hres
  -- Length-6 relator aabABB
  let w6L : List (Fin 2 × Bool) :=
    [(0, true), (0, true), (1, true), (0, false), (1, false), (1, false)]
  let w6 : FreeGroup (Fin 2) := FreeGroup.mk w6L
  have hw6_red : FreeGroup.IsReduced w6L := by simp [w6L, FreeGroup.IsReduced]
  have hw6_word : w6.toWord = w6L := by
    rw [FreeGroup.toWord_mk, hw6_red.reduce_eq]
  have hw6_len : len w6 = 6 := by unfold len; rw [hw6_word]; rfl
  have hw6_ne1 : w6 ≠ 1 := by
    intro h; have := congrArg FreeGroup.toWord h; rw [hw6_word] at this; simp [w6L] at this
  have hw6_ev : ev g w6 = 1 := by
    rw [ev_mk_eq_evalList]
    apply Subtype.ext
    have hrel0 : a0 * a0 * b0 = b0 * b0 * a0 := aPerm_sq_mul_bPerm p q hp1 hq1
    have hrel1 : φ a0 * φ a0 * φ b0 = φ b0 * φ b0 * φ a0 := by
      rw [← map_mul, ← map_mul, hrel0, map_mul, map_mul]
    change φ a0 * (φ a0 * (φ b0 * ((φ a0)⁻¹ * ((φ b0)⁻¹ * ((φ b0)⁻¹ * 1))))) = 1
    calc φ a0 * (φ a0 * (φ b0 * ((φ a0)⁻¹ * ((φ b0)⁻¹ * ((φ b0)⁻¹ * 1)))))
        = (φ a0 * φ a0 * φ b0) * (φ a0)⁻¹ * (φ b0)⁻¹ * (φ b0)⁻¹ := by group
      _ = (φ b0 * φ b0 * φ a0) * (φ a0)⁻¹ * (φ b0)⁻¹ * (φ b0)⁻¹ := by rw [hrel1]
      _ = 1 := by group
  have hgirth_le6 : girth g ≤ 6 := by
    have := girth_le_of_relator (g := g) (w := w6) ⟨hw6_ne1, hw6_ev⟩
    omega
  -- Transport proper-power non-triviality from V p q to alternatingGroup (Fin n)
  have hpp0 := proper_powers_ne_one p q hp1 (by omega)
  have hinj_ne : ∀ (σ : Equiv.Perm (V p q)), σ ≠ 1 → φ σ ≠ 1 := by
    intro σ hσ h1; exact hσ (φ.injective (by simpa [map_one] using h1))
  have hsub_ne : ∀ (x : alternatingGroup (Fin n)), x.1 ≠ 1 → x ≠ 1 :=
    fun x hx h1 => hx (congrArg Subtype.val h1)
  have hno_pp : ∀ w, IsGirthRelator g w → ¬ IsProperPower w := by
    intro w hw hpow
    have hlen6 : len w ≤ 6 := by rw [hw.2]; exact hgirth_le6
    have hne1 : FreeGroup.lift g w ≠ 1 := by
      refine no_short_proper_power g ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ w hw.1.1 hlen6 hpow
      · intro k hk1 hk6
        exact hsub_ne _ (by simpa [hg0, aAlt, map_pow] using hinj_ne _ (hpp0.1 k hk1 hk6))
      · intro k hk1 hk6
        exact hsub_ne _ (by simpa [hg1, bAlt, map_pow] using hinj_ne _ (hpp0.2.1 k hk1 hk6))
      · exact hsub_ne _ (by simpa [hg0, hg1, aAlt, bAlt, map_pow, map_mul] using hinj_ne _ hpp0.2.2.1)
      · exact hsub_ne _ (by simpa [hg0, hg1, aAlt, bAlt, map_pow, map_mul] using hinj_ne _ hpp0.2.2.2.1)
      · exact hsub_ne _ (by simpa [hg0, hg1, aAlt, bAlt, map_pow, map_mul, map_inv] using hinj_ne _ hpp0.2.2.2.2.1)
      · exact hsub_ne _ (by simpa [hg0, hg1, aAlt, bAlt, map_pow, map_mul, map_inv] using hinj_ne _ hpp0.2.2.2.2.2.1)
      · exact hsub_ne _ (by simpa [hg0, hg1, aAlt, bAlt, map_pow, map_mul] using hinj_ne _ hpp0.2.2.2.2.2.2.1)
      · exact hsub_ne _ (by simpa [hg0, hg1, aAlt, bAlt, map_pow, map_mul, map_inv] using hinj_ne _ hpp0.2.2.2.2.2.2.2.1)
      · exact hsub_ne _ (by simpa [hg0, hg1, aAlt, bAlt, map_pow, map_mul] using hinj_ne _ hpp0.2.2.2.2.2.2.2.2.1)
      · exact hsub_ne _ (by simpa [hg0, hg1, aAlt, bAlt, map_pow, map_mul, map_inv] using hinj_ne _ hpp0.2.2.2.2.2.2.2.2.2)
    exact hne1 hw.1.2
  have hadm : Admissible g := ⟨hgen, hno_pp⟩
  have hgirth_ge6 : 6 ≤ girth g := girth_ge_six_of_admissible (by omega) g hadm
  exact ⟨g, hadm, by omega⟩

end Construction

end OMA.P_mo_182052

theorem OMA.solution : type_of% @OMA.S_mo_182052.main := by
  refine ⟨2000, fun n hn => ⟨?_, ?_⟩⟩
  · exact OMA.P_mo_182052.exists_admissible_girth_six n hn
  · rintro k ⟨g, hadm, rfl⟩
    exact OMA.P_mo_182052.girth_ge_six_of_admissible (by omega) g hadm
