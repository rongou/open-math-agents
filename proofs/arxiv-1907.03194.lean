import OMAStatements.S_arxiv_1907_03194

open OMA.S_arxiv_1907_03194

namespace OMA.P_arxiv_1907_03194

def adjC3C4 (u w : Fin 7) : Bool :=
  match u.val, w.val with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 0 | 0, 2 => true
  | 3, 4 | 4, 3 | 4, 5 | 5, 4 | 5, 6 | 6, 5 | 6, 3 | 3, 6 => true
  | _, _ => false

lemma adjC3C4_irrefl : ∀ u : Fin 7, adjC3C4 u u = false := by decide

lemma adjC3C4_symm : ∀ u w : Fin 7, adjC3C4 u w = adjC3C4 w u := by decide

lemma adjC3C4_reg :
    ∀ u : Fin 7, (Finset.univ.filter fun w => adjC3C4 u w = true).card = 2 * 1 := by
  decide

def D0List : List ℕ := [0, 1, 2, 4, 5, 8, 10]

def D0Finset : Finset (ZMod 15) := {0, 1, 2, 4, 5, 8, 10}

def countDiffList (L : List ℕ) (d : ℕ) : ℕ :=
  (L.filter fun x => L.contains ((x + 15 - d) % 15)).length

def isDiffSetList (L : List ℕ) : Bool :=
  countDiffList L 1 == 3 &&
  countDiffList L 2 == 3 &&
  countDiffList L 3 == 3 &&
  countDiffList L 4 == 3 &&
  countDiffList L 5 == 3 &&
  countDiffList L 6 == 3 &&
  countDiffList L 7 == 3

def isAffineImageOfD0 (L : List ℕ) : Bool :=
  (List.range 15).any fun b =>
    L.all (fun x => D0List.contains ((x + b) % 15)) ||
    L.all (fun x => D0List.contains ((15 - x % 15 + b) % 15))

def checkCombs : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, acc => !isDiffSetList acc || isAffineImageOfD0 acc
  | _ + 1, 0, _, _ => true
  | k + 1, fuel + 1, lo, acc =>
    checkCombs k fuel (lo + 1) (lo :: acc) && checkCombs (k + 1) fuel (lo + 1) acc

lemma checkCombs_ok : checkCombs 6 14 1 [0] = true := by decide

lemma checkCombs_sound :
    ∀ (fuel k lo : ℕ) (acc xs : List ℕ),
      lo + fuel = 15 →
      checkCombs k fuel lo acc = true →
      xs.length = k →
      xs.Pairwise (· < ·) →
      (∀ x ∈ xs, lo ≤ x ∧ x < 15) →
      isDiffSetList (xs.reverse ++ acc) = true →
      isAffineImageOfD0 (xs.reverse ++ acc) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro k lo acc xs hsum hchk hlen _ hmem hdiff
    cases k with
    | zero =>
      cases xs with
      | nil =>
        simp only [List.reverse_nil, List.nil_append] at hdiff ⊢
        simp only [checkCombs, Bool.or_eq_true, Bool.not_eq_true'] at hchk
        rcases hchk with h | h
        · rw [h] at hdiff; cases hdiff
        · exact h
      | cons _ _ => simp at hlen
    | succ k =>
      cases xs with
      | nil => simp at hlen
      | cons x xs' =>
        have hx := hmem x (by simp)
        omega
  | succ fuel ih =>
    intro k lo acc xs hsum hchk hlen hp hmem hdiff
    cases k with
    | zero =>
      cases xs with
      | nil =>
        simp only [List.reverse_nil, List.nil_append] at hdiff ⊢
        simp only [checkCombs, Bool.or_eq_true, Bool.not_eq_true'] at hchk
        rcases hchk with h | h
        · rw [h] at hdiff; cases hdiff
        · exact h
      | cons _ _ => simp at hlen
    | succ k =>
      simp only [checkCombs, Bool.and_eq_true] at hchk
      cases xs with
      | nil => simp at hlen
      | cons x xs' =>
        have hx := hmem x (by simp)
        have hp' := List.pairwise_cons.mp hp
        by_cases hxeq : x = lo
        · subst hxeq
          have hmem' : ∀ y ∈ xs', x + 1 ≤ y ∧ y < 15 := fun y hy =>
            ⟨Nat.succ_le_of_lt (hp'.1 y hy), (hmem y (by simp [hy])).2⟩
          have hrev : (x :: xs').reverse ++ acc = xs'.reverse ++ (x :: acc) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [hrev] at hdiff ⊢
          exact ih k (x + 1) (x :: acc) xs' (by omega) hchk.1 (by simpa using hlen) hp'.2 hmem' hdiff
        · have hxgt : lo + 1 ≤ x := by omega
          have hmem' : ∀ y ∈ x :: xs', lo + 1 ≤ y ∧ y < 15 := fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact ⟨hxgt, hx.2⟩
            · exact ⟨by have := hp'.1 y hy'; omega, (hmem y hy).2⟩
          exact ih (k + 1) (lo + 1) acc (x :: xs') (by omega) hchk.2 hlen hp hmem' hdiff

lemma setDifferenceCount_eq_filter_card {m : ℕ} (D : Finset (ZMod m)) (δ : ZMod m) :
    setDifferenceCount D δ = (D.filter fun x => x - δ ∈ D).card := by
  unfold setDifferenceCount
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hp ⊢
    refine ⟨hp.1.1, ?_⟩
    have : p.1 - δ = p.2 := by rw [← hp.2]; ring
    rw [this]
    exact hp.1.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter] at hp₁ hp₂
    ext
    · exact heq
    · have h1 : p₁.2 = p₁.1 - δ := by rw [← hp₁.2]; ring
      have h2 : p₂.2 = p₂.1 - δ := by rw [← hp₂.2]; ring
      rw [h1, h2, heq]
  · intro x hx
    simp only [Finset.mem_filter] at hx
    refine ⟨(x, x - δ), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
    exact ⟨⟨hx.1, hx.2⟩, by ring⟩

lemma zmod15_sub_val (x : ZMod 15) (d : ℕ) (hd : d < 15) :
    (x - (d : ZMod 15)).val = (x.val + 15 - d) % 15 := by
  have hx : x.val < 15 := x.val_lt
  have h1 : (x - (d : ZMod 15)).val = (x.val + (-(d : ZMod 15)).val) % 15 := by
    rw [sub_eq_add_neg, ZMod.val_add]
  rw [h1]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hneg : (-(d : ZMod 15)).val = 15 - d := by
      have hne : (d : ZMod 15) ≠ 0 := by
        intro h
        have := congrArg ZMod.val h
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt hd] at this
        exact hd0 this
      rw [ZMod.neg_val, if_neg hne, ZMod.val_natCast, Nat.mod_eq_of_lt hd]
    rw [hneg]
    congr 1
    omega

lemma countDiffList_eq_setDifferenceCount (D : Finset (ZMod 15)) (L : List ℕ)
    (hL_nodup : L.Nodup)
    (hL_mem : ∀ n, n ∈ L ↔ ∃ x ∈ D, x.val = n)
    (d : ℕ) (hd : d < 15) :
    countDiffList L d = setDifferenceCount D (d : ZMod 15) := by
  rw [setDifferenceCount_eq_filter_card]
  unfold countDiffList
  have hcard : (L.filter fun x => L.contains ((x + 15 - d) % 15)).length =
      (L.filter fun x => L.contains ((x + 15 - d) % 15)).toFinset.card := by
    rw [List.toFinset_card_of_nodup (hL_nodup.filter _)]
  rw [hcard]
  refine Finset.card_bij (fun n _ => (n : ZMod 15)) ?_ ?_ ?_
  · intro n hn
    simp only [List.mem_toFinset, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq] at hn
    rcases (hL_mem n).mp hn.1 with ⟨x, hxD, rfl⟩
    simp only [Finset.mem_filter, ZMod.natCast_zmod_val]
    refine ⟨hxD, ?_⟩
    rcases (hL_mem ((x.val + 15 - d) % 15)).mp hn.2 with ⟨y, hyD, hyval⟩
    have hval : (x - (d : ZMod 15)).val = y.val := by
      rw [zmod15_sub_val x d hd, hyval]
    have hxy : x - (d : ZMod 15) = y := ZMod.val_injective 15 hval
    rw [hxy]
    exact hyD
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [List.mem_toFinset, List.mem_filter] at hn₁ hn₂
    rcases (hL_mem n₁).mp hn₁.1 with ⟨x₁, _, rfl⟩
    rcases (hL_mem n₂).mp hn₂.1 with ⟨x₂, _, rfl⟩
    simp only [ZMod.natCast_zmod_val] at heq
    rw [heq]
  · intro x hx
    simp only [Finset.mem_filter] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [List.mem_toFinset, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
    refine ⟨(hL_mem x.val).mpr ⟨x, hx.1, rfl⟩, ?_⟩
    rw [← zmod15_sub_val x d hd]
    exact (hL_mem _).mpr ⟨x - (d : ZMod 15), hx.2, rfl⟩

lemma exists_affine_into_D0 (D : Finset (ZMod 15))
    (h0 : (0 : ZMod 15) ∈ D)
    (hcard : D.card = 7)
    (hdiff : ∀ δ : ZMod 15, δ ≠ 0 → setDifferenceCount D δ = 3) :
    ∃ (a b : ZMod 15), (a = 1 ∨ a = -1) ∧ ∀ x ∈ D, a * x + b ∈ D0Finset := by
  let S : Finset ℕ := D.image ZMod.val
  let L : List ℕ := S.sort (· ≤ ·)
  have hScard : S.card = 7 := by
    rw [Finset.card_image_of_injective D (ZMod.val_injective 15), hcard]
  have hLlen : L.length = 7 := by
    rw [Finset.length_sort, hScard]
  have hLnodup : L.Nodup := S.sort_nodup (· ≤ ·)
  have hLlt : L.Pairwise (· < ·) := by
    have hle := S.pairwise_sort (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (List.pairwise_iff_getElem.mp hLnodup i j hi hj hij)
  have hLmem : ∀ n, n ∈ L ↔ ∃ x ∈ D, x.val = n := fun n => by
    simp [L, S, Finset.mem_sort]
  have h0L : 0 ∈ L := (hLmem 0).mpr ⟨0, h0, rfl⟩
  cases hLcons : L with
  | nil => rw [hLcons] at hLlen; simp at hLlen
  | cons a xs =>
    have ha0 : a = 0 := by
      rw [hLcons] at h0L hLlt
      rcases List.mem_cons.mp h0L with rfl | h0xs
      · rfl
      · have := (List.pairwise_cons.mp hLlt).1 0 h0xs
        omega
    subst ha0
    have hxslen : xs.length = 6 := by
      rw [hLcons] at hLlen; simpa using hLlen
    have hxslt : xs.Pairwise (· < ·) := by
      rw [hLcons] at hLlt; exact (List.pairwise_cons.mp hLlt).2
    have hxsmem : ∀ x ∈ xs, 1 ≤ x ∧ x < 15 := fun x hx => by
      have h0x : 0 < x := by
        rw [hLcons] at hLlt
        exact (List.pairwise_cons.mp hLlt).1 x hx
      have hxL : x ∈ L := by rw [hLcons]; exact List.mem_cons_of_mem 0 hx
      rcases (hLmem x).mp hxL with ⟨z, _, rfl⟩
      exact ⟨h0x, z.val_lt⟩
    let Lrev : List ℕ := xs.reverse ++ [0]
    have hLrev_nodup : Lrev.Nodup := by
      have h1 : (0 :: xs).Nodup := hLcons ▸ hLnodup
      rw [List.nodup_cons] at h1
      simp only [Lrev, List.nodup_append, List.nodup_reverse, List.nodup_singleton,
        List.mem_reverse, List.mem_singleton, true_and]
      refine ⟨h1.2, ?_⟩
      intro y hy z hz
      subst hz
      intro h
      subst h
      exact h1.1 hy
    have hLrev_mem : ∀ n, n ∈ Lrev ↔ ∃ x ∈ D, x.val = n := fun n => by
      rw [← hLmem n, hLcons]
      simp [Lrev, or_comm]
    have hdiffL : isDiffSetList Lrev = true := by
      unfold isDiffSetList
      have hcd : ∀ d : ℕ, 1 ≤ d → d ≤ 7 → countDiffList Lrev d = 3 := fun d hd1 hd7 => by
        rw [countDiffList_eq_setDifferenceCount D Lrev hLrev_nodup hLrev_mem d (by omega)]
        apply hdiff
        intro h
        have hv := congrArg ZMod.val h
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d < 15)] at hv
        omega
      simp [hcd 1 (by omega) (by omega), hcd 2 (by omega) (by omega),
        hcd 3 (by omega) (by omega), hcd 4 (by omega) (by omega),
        hcd 5 (by omega) (by omega), hcd 6 (by omega) (by omega),
        hcd 7 (by omega) (by omega)]
    have haff : isAffineImageOfD0 Lrev = true :=
      checkCombs_sound 14 6 1 [0] xs rfl checkCombs_ok hxslen hxslt hxsmem hdiffL
    unfold isAffineImageOfD0 at haff
    simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, List.all_eq_true,
      List.contains_eq_mem, decide_eq_true_eq] at haff
    rcases haff with ⟨b, hb15, hpos | hneg⟩
    · refine ⟨1, (b : ZMod 15), Or.inl rfl, fun x hxD => ?_⟩
      have hxL : x.val ∈ Lrev := (hLrev_mem x.val).mpr ⟨x, hxD, rfl⟩
      have hmem := hpos x.val hxL
      have hval : (1 * x + (b : ZMod 15)).val = (x.val + b) % 15 := by
        rw [one_mul, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
      have hmemD0 : ∀ n, n ∈ D0List → (n : ZMod 15) ∈ D0Finset := by decide
      have := hmemD0 _ hmem
      rw [← hval, ZMod.natCast_zmod_val] at this
      exact this
    · refine ⟨-1, (b : ZMod 15), Or.inr rfl, fun x hxD => ?_⟩
      have hxL : x.val ∈ Lrev := (hLrev_mem x.val).mpr ⟨x, hxD, rfl⟩
      have hmem := hneg x.val hxL
      have hval : (-1 * x + (b : ZMod 15)).val = (15 - x.val % 15 + b) % 15 := by
        rw [neg_one_mul, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
        rw [Nat.mod_eq_of_lt x.val_lt]
        by_cases hx0 : x = 0
        · subst hx0; simp
        · rw [ZMod.neg_val, if_neg hx0]
      have hmemD0 : ∀ n, n ∈ D0List → (n : ZMod 15) ∈ D0Finset := by decide
      have := hmemD0 _ hmem
      rw [← hval, ZMod.natCast_zmod_val] at this
      exact this

def udiff (a b : ℕ) : ℕ :=
  let d := (a + 15 - b) % 15
  if d ≤ 7 then d else 15 - d

def allDiffsHit (t : List ℕ) (q : List ℕ) : Bool :=
  match t, q with
  | [a, b, c], [d, e, g, h] =>
    let tri := [udiff a b, udiff b c, udiff c a]
    let c1 := tri ++ [udiff d g, udiff g e, udiff e h, udiff h d]
    let c2 := tri ++ [udiff d e, udiff e g, udiff g h, udiff h d]
    let c3 := tri ++ [udiff d e, udiff e h, udiff h g, udiff g d]
    let ok (ds : List ℕ) : Bool := [1, 2, 3, 4, 5, 6, 7].all fun k => ds.contains k
    ok c1 || ok c2 || ok c3
  | _, _ => false

def sublists3 : List ℕ → List (List ℕ)
  | [] => []
  | x :: xs =>
    let withX := xs.flatMap fun y =>
      (xs.dropWhile (· ≤ y)).map fun z => [x, y, z]
    withX ++ sublists3 xs

lemma no_C3C4_in_D0_check :
    (sublists3 D0List).all (fun t => !allDiffsHit t (D0List.filter fun x => !t.contains x)) = true := by
  decide

lemma sublists3_complete :
    ∀ a ∈ D0List, ∀ b ∈ D0List, ∀ c ∈ D0List, a < b → b < c →
      [a, b, c] ∈ sublists3 D0List := by
  decide

lemma D0List_lt : ∀ x ∈ D0List, x < 15 := by decide

lemma udiff_symm (a b : ℕ) (ha : a < 15) (hb : b < 15) : udiff a b = udiff b a := by
  have h : ∀ x y : Fin 15, udiff x.val y.val = udiff y.val x.val := by decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩

lemma quad_cycle_from_d {α β : Type*} (u : α → α → β) (hsym : ∀ x y, u x y = u y x)
    (d : α) {e g h x4 x5 x6 : α}
    (h4 : x4 = e ∨ x4 = g ∨ x4 = h)
    (h5 : x5 = e ∨ x5 = g ∨ x5 = h)
    (h6 : x6 = e ∨ x6 = g ∨ x6 = h)
    (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h56 : x5 ≠ x6) :
    (∀ p ∈ [u d x4, u x4 x5, u x5 x6, u x6 d], p ∈ [u d g, u g e, u e h, u h d]) ∨
    (∀ p ∈ [u d x4, u x4 x5, u x5 x6, u x6 d], p ∈ [u d e, u e g, u g h, u h d]) ∨
    (∀ p ∈ [u d x4, u x4 x5, u x5 x6, u x6 d], p ∈ [u d e, u e h, u h g, u g d]) := by
  rcases h4 with rfl | rfl | rfl <;> rcases h5 with rfl | rfl | rfl <;> rcases h6 with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl h45
    | exact absurd rfl h46
    | exact absurd rfl h56
    | (left; intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢;
        rcases hp with rfl | rfl | rfl | rfl <;> (first | simp; done | simp [hsym]; done))
    | (right; left; intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢;
        rcases hp with rfl | rfl | rfl | rfl <;> (first | simp; done | simp [hsym]; done))
    | (right; right; intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢;
        rcases hp with rfl | rfl | rfl | rfl <;> (first | simp; done | simp [hsym]; done))

lemma pigeonhole4 {α : Type*} {e g h a b c d : α}
    (ha : a = e ∨ a = g ∨ a = h) (hb : b = e ∨ b = g ∨ b = h)
    (hc : c = e ∨ c = g ∨ c = h) (hd : d = e ∨ d = g ∨ d = h)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  rcases ha with rfl | rfl | rfl
  · rcases hb with rfl | rfl | rfl
    · exact hab rfl
    · rcases hc with rfl | rfl | rfl
      · exact hac rfl
      · exact hbc rfl
      · rcases hd with rfl | rfl | rfl
        · exact had rfl
        · exact hbd rfl
        · exact hcd rfl
    · rcases hc with rfl | rfl | rfl
      · exact hac rfl
      · rcases hd with rfl | rfl | rfl
        · exact had rfl
        · exact hcd rfl
        · exact hbd rfl
      · exact hbc rfl
  · rcases hb with rfl | rfl | rfl
    · rcases hc with rfl | rfl | rfl
      · exact hbc rfl
      · exact hac rfl
      · rcases hd with rfl | rfl | rfl
        · exact hbd rfl
        · exact had rfl
        · exact hcd rfl
    · exact hab rfl
    · rcases hc with rfl | rfl | rfl
      · rcases hd with rfl | rfl | rfl
        · exact hcd rfl
        · exact had rfl
        · exact hbd rfl
      · exact hac rfl
      · exact hbc rfl
  · rcases hb with rfl | rfl | rfl
    · rcases hc with rfl | rfl | rfl
      · exact hbc rfl
      · rcases hd with rfl | rfl | rfl
        · exact hbd rfl
        · exact hcd rfl
        · exact had rfl
      · exact hac rfl
    · rcases hc with rfl | rfl | rfl
      · rcases hd with rfl | rfl | rfl
        · exact hcd rfl
        · exact hbd rfl
        · exact had rfl
      · exact hbc rfl
      · exact hac rfl
    · exact hab rfl

lemma quad_cycle_edges {α β : Type*} (u : α → α → β) (hsym : ∀ x y, u x y = u y x)
    {d e g h x3 x4 x5 x6 : α}
    (h3 : x3 = d ∨ x3 = e ∨ x3 = g ∨ x3 = h)
    (h4 : x4 = d ∨ x4 = e ∨ x4 = g ∨ x4 = h)
    (h5 : x5 = d ∨ x5 = e ∨ x5 = g ∨ x5 = h)
    (h6 : x6 = d ∨ x6 = e ∨ x6 = g ∨ x6 = h)
    (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h36 : x3 ≠ x6)
    (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h56 : x5 ≠ x6) :
    (∀ p ∈ [u x3 x4, u x4 x5, u x5 x6, u x6 x3], p ∈ [u d g, u g e, u e h, u h d]) ∨
    (∀ p ∈ [u x3 x4, u x4 x5, u x5 x6, u x6 x3], p ∈ [u d e, u e g, u g h, u h d]) ∨
    (∀ p ∈ [u x3 x4, u x4 x5, u x5 x6, u x6 x3], p ∈ [u d e, u e h, u h g, u g d]) := by
  by_cases h3d : x3 = d
  · subst h3d
    exact quad_cycle_from_d u hsym x3 (h4.resolve_left h34.symm) (h5.resolve_left h35.symm)
      (h6.resolve_left h36.symm) h45 h46 h56
  · by_cases h4d : x4 = d
    · subst h4d
      have hres := quad_cycle_from_d u hsym x4 (h5.resolve_left h45.symm) (h6.resolve_left h46.symm)
        (h3.resolve_left h34) h56 h35.symm h36.symm
      rcases hres with h1 | h2 | h3
      · left; intro p hp; apply h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        rcases hp with rfl | rfl | rfl | rfl <;> simp
      · right; left; intro p hp; apply h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        rcases hp with rfl | rfl | rfl | rfl <;> simp
      · right; right; intro p hp; apply h3; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        rcases hp with rfl | rfl | rfl | rfl <;> simp
    · by_cases h5d : x5 = d
      · subst h5d
        have hres := quad_cycle_from_d u hsym x5 (h6.resolve_left h56.symm) (h3.resolve_left h35)
          (h4.resolve_left h45) h36.symm h46.symm h34
        rcases hres with h1 | h2 | h3
        · left; intro p hp; apply h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
          rcases hp with rfl | rfl | rfl | rfl <;> simp
        · right; left; intro p hp; apply h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
          rcases hp with rfl | rfl | rfl | rfl <;> simp
        · right; right; intro p hp; apply h3; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
          rcases hp with rfl | rfl | rfl | rfl <;> simp
      · have h6d : x6 = d := by
          by_contra h6d
          exact pigeonhole4 (h3.resolve_left h3d) (h4.resolve_left h4d)
            (h5.resolve_left h5d) (h6.resolve_left h6d) h34 h35 h36 h45 h46 h56
        subst h6d
        have hres := quad_cycle_from_d u hsym x6 (h3.resolve_left h36) (h4.resolve_left h46)
          (h5.resolve_left h56) h34 h35 h45
        rcases hres with h1 | h2 | h3
        · left; intro p hp; apply h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
          rcases hp with rfl | rfl | rfl | rfl <;> simp
        · right; left; intro p hp; apply h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
          rcases hp with rfl | rfl | rfl | rfl <;> simp
        · right; right; intro p hp; apply h3; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
          rcases hp with rfl | rfl | rfl | rfl <;> simp

lemma udiff_eq_iff (x y : ZMod 15) (d : ℕ) (hd1 : 1 ≤ d) (hd7 : d ≤ 7) :
    udiff x.val y.val = d ↔ x - y = (d : ZMod 15) ∨ y - x = (d : ZMod 15) := by
  have hx : x.val < 15 := x.val_lt
  have hy : y.val < 15 := y.val_lt
  have hxy : (x - y).val = (x.val + 15 - y.val) % 15 := by
    rw [← zmod15_sub_val x y.val hy, ZMod.natCast_zmod_val]
  have hyx : (y - x).val = (y.val + 15 - x.val) % 15 := by
    rw [← zmod15_sub_val y x.val hx, ZMod.natCast_zmod_val]
  have hdval : ((d : ZMod 15)).val = d := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro h
    unfold udiff at h
    dsimp only at h
    split_ifs at h with hle
    · left
      apply ZMod.val_injective 15
      rw [hxy, hdval, h]
    · right
      apply ZMod.val_injective 15
      rw [hyx, hdval]
      omega
  · intro h
    rcases h with h | h
    · have hv := congrArg ZMod.val h
      rw [hxy, hdval] at hv
      unfold udiff
      simp [hv, hd7]
    · have hv := congrArg ZMod.val h
      rw [hyx, hdval] at hv
      rw [udiff_symm x.val y.val hx hy]
      unfold udiff
      simp [hv, hd7]

lemma no_C3C4_in_D0 (f : Fin 7 → ZMod 15)
    (hinj : Function.Injective f)
    (hmem : ∀ u, f u ∈ D0Finset)
    (hedge : ∀ δ : ZMod 15, δ ≠ 0 → edgeDifferenceCount adjC3C4 f δ = 1) : False := by
  have hval_D0 : ∀ u : Fin 7, (f u).val ∈ D0List := fun u => by
    have hmemD0 : ∀ z : ZMod 15, z ∈ D0Finset → z.val ∈ D0List := by decide
    exact hmemD0 (f u) (hmem u)
  let T : Finset ℕ := {(f 0).val, (f 1).val, (f 2).val}
  have hf_val_inj : Function.Injective (fun u : Fin 7 => (f u).val) :=
    (ZMod.val_injective 15).comp hinj
  have hTcard : T.card = 3 := by
    have h01 : (f 0).val ≠ (f 1).val := fun h => by have := hf_val_inj h; simp at this
    have h02 : (f 0).val ≠ (f 2).val := fun h => by have := hf_val_inj h; simp at this
    have h12 : (f 1).val ≠ (f 2).val := fun h => by have := hf_val_inj h; simp at this
    simp [T, h01, h02, h12]
  let Lt := T.sort (· ≤ ·)
  have hLtlen : Lt.length = 3 := by rw [Finset.length_sort, hTcard]
  have hLt_lt : Lt.Pairwise (· < ·) := by
    have hle := T.pairwise_sort (· ≤ ·)
    have hnd := T.sort_nodup (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (List.pairwise_iff_getElem.mp hnd i j hi hj hij)
  cases hLt_eq : Lt with
  | nil => rw [hLt_eq] at hLtlen; simp at hLtlen
  | cons a r1 =>
    cases r1 with
    | nil => rw [hLt_eq] at hLtlen; simp at hLtlen
    | cons b r2 =>
      cases r2 with
      | nil => rw [hLt_eq] at hLtlen; simp at hLtlen
      | cons c r3 =>
        cases r3 with
        | cons _ _ => rw [hLt_eq] at hLtlen; simp at hLtlen
        | nil =>
          have hab : a < b := by rw [hLt_eq] at hLt_lt; simp at hLt_lt; exact hLt_lt.1.1
          have hbc : b < c := by rw [hLt_eq] at hLt_lt; simp at hLt_lt; exact hLt_lt.2
          have hTmem : ∀ n, n ∈ [a, b, c] ↔ n ∈ T := fun n => by
            rw [← hLt_eq]; exact Finset.mem_sort (· ≤ ·)
          have haD : a ∈ D0List := by
            have := (hTmem a).mp (by simp)
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl <;> exact hval_D0 _
          have hbD : b ∈ D0List := by
            have := (hTmem b).mp (by simp)
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl <;> exact hval_D0 _
          have hcD : c ∈ D0List := by
            have := (hTmem c).mp (by simp)
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl <;> exact hval_D0 _
          have hsub : [a, b, c] ∈ sublists3 D0List := sublists3_complete a haD b hbD c hcD hab hbc
          have hchk := (List.all_eq_true.mp no_C3C4_in_D0_check) [a, b, c] hsub
          simp only [Bool.not_eq_true'] at hchk
          let Lq := D0List.filter fun x => !([a, b, c].contains x)
          have hLq_len : Lq.length = 4 := by
            have h1 : ∀ t ∈ sublists3 D0List, (D0List.filter fun x => !(t.contains x)).length = 4 := by
              decide
            exact h1 [a, b, c] hsub
          have hQmem : ∀ u : Fin 7, u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 → (f u).val ∈ Lq := by
            intro u hu
            simp only [Lq, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
              decide_eq_false_iff_not]
            refine ⟨hval_D0 u, fun hmemT => ?_⟩
            have := (hTmem _).mp hmemT
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h | h <;> have h' := hf_val_inj h <;>
              rcases hu with rfl | rfl | rfl | rfl <;> simp at h'
          cases hLq_eq : Lq with
          | nil => rw [hLq_eq] at hLq_len; simp at hLq_len
          | cons d q1 =>
            cases q1 with
            | nil => rw [hLq_eq] at hLq_len; simp at hLq_len
            | cons e q2 =>
              cases q2 with
              | nil => rw [hLq_eq] at hLq_len; simp at hLq_len
              | cons g q3 =>
                cases q3 with
                | nil => rw [hLq_eq] at hLq_len; simp at hLq_len
                | cons h q4 =>
                  cases q4 with
                  | cons _ _ => rw [hLq_eq] at hLq_len; simp at hLq_len
                  | nil =>
                    have hhit : ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
                        k ∈ [udiff (f 0).val (f 1).val, udiff (f 1).val (f 2).val,
                             udiff (f 2).val (f 0).val, udiff (f 3).val (f 4).val,
                             udiff (f 4).val (f 5).val, udiff (f 5).val (f 6).val,
                             udiff (f 6).val (f 3).val] := by
                      intro k hk1 hk7
                      have hk_ne : (k : ZMod 15) ≠ 0 := by
                        intro h0
                        have hv := congrArg ZMod.val h0
                        simp [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < 15)] at hv
                        omega
                      have hcnt := hedge (k : ZMod 15) hk_ne
                      unfold edgeDifferenceCount at hcnt
                      have hne : ((Finset.univ.product Finset.univ).filter
                          fun p : Fin 7 × Fin 7 => adjC3C4 p.1 p.2 = true ∧
                            f p.1 - f p.2 = (k : ZMod 15)).Nonempty :=
                        Finset.card_pos.mp (by omega)
                      rcases hne with ⟨⟨u, w⟩, hpw⟩
                      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
                        Finset.mem_univ, true_and] at hpw
                      have hud : udiff (f u).val (f w).val = k :=
                        (udiff_eq_iff (f u) (f w) k hk1 hk7).mpr (Or.inl hpw.2)
                      have hsym := fun x y : Fin 7 => udiff_symm (f x).val (f y).val (f x).val_lt (f y).val_lt
                      fin_cases u <;> fin_cases w <;> simp [adjC3C4] at hpw
                      all_goals (
                        dsimp only at hud
                        first
                        | (rw [← hud]; simp; done)
                        | (rw [hsym] at hud; rw [← hud]; simp))
                    have htri : ∀ x y : Fin 7, (x = 0 ∨ x = 1 ∨ x = 2) → (y = 0 ∨ y = 1 ∨ y = 2) →
                        x ≠ y → udiff (f x).val (f y).val ∈ [udiff a b, udiff b c, udiff c a] := by
                      intro x y hx hy hne
                      have hx' : (f x).val ∈ [a, b, c] := (hTmem _).mpr (by
                        rcases hx with rfl | rfl | rfl <;> simp [T])
                      have hy' : (f y).val ∈ [a, b, c] := (hTmem _).mpr (by
                        rcases hy with rfl | rfl | rfl <;> simp [T])
                      have hne' : (f x).val ≠ (f y).val := fun h => hne (hf_val_inj h)
                      have hsym := udiff_symm (f x).val (f y).val (f x).val_lt (f y).val_lt
                      have ha15 : a < 15 := D0List_lt a haD
                      have hb15 : b < 15 := D0List_lt b hbD
                      have hc15 : c < 15 := D0List_lt c hcD
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx' hy' ⊢
                      rcases hx' with h1 | h1 | h1 <;> rcases hy' with h2 | h2 | h2
                      · exact absurd (h1.trans h2.symm) hne'
                      · rw [h1, h2]; left; rfl
                      · rw [h1, h2, udiff_symm a c ha15 hc15]; right; right; rfl
                      · rw [h1, h2, udiff_symm b a hb15 ha15]; left; rfl
                      · exact absurd (h1.trans h2.symm) hne'
                      · rw [h1, h2]; right; left; rfl
                      · rw [h1, h2]; right; right; rfl
                      · rw [h1, h2, udiff_symm c b hc15 hb15]; right; left; rfl
                      · exact absurd (h1.trans h2.symm) hne'
                    have h3 := hQmem 3 (Or.inl rfl)
                    have h4 := hQmem 4 (Or.inr (Or.inl rfl))
                    have h5 := hQmem 5 (Or.inr (Or.inr (Or.inl rfl)))
                    have h6 := hQmem 6 (Or.inr (Or.inr (Or.inr rfl)))
                    rw [hLq_eq] at h3 h4 h5 h6
                    have hLq_sub : ∀ x ∈ Lq, x ∈ D0List := fun x hx => (List.mem_filter.mp hx).1
                    have hd15 : d < 15 := D0List_lt d (hLq_sub d (by rw [hLq_eq]; simp))
                    have he15 : e < 15 := D0List_lt e (hLq_sub e (by rw [hLq_eq]; simp))
                    have hg15 : g < 15 := D0List_lt g (hLq_sub g (by rw [hLq_eq]; simp))
                    have hh15 : h < 15 := D0List_lt h (hLq_sub h (by rw [hLq_eq]; simp))
                    have h34 : (f 3).val ≠ (f 4).val := fun eq => by have := hf_val_inj eq; simp at this
                    have h35 : (f 3).val ≠ (f 5).val := fun eq => by have := hf_val_inj eq; simp at this
                    have h36 : (f 3).val ≠ (f 6).val := fun eq => by have := hf_val_inj eq; simp at this
                    have h45 : (f 4).val ≠ (f 5).val := fun eq => by have := hf_val_inj eq; simp at this
                    have h46 : (f 4).val ≠ (f 6).val := fun eq => by have := hf_val_inj eq; simp at this
                    have h56 : (f 5).val ≠ (f 6).val := fun eq => by have := hf_val_inj eq; simp at this
                    have hquad :
                        (∀ p ∈ [udiff (f 3).val (f 4).val, udiff (f 4).val (f 5).val,
                                udiff (f 5).val (f 6).val, udiff (f 6).val (f 3).val],
                          p ∈ [udiff d g, udiff g e, udiff e h, udiff h d]) ∨
                        (∀ p ∈ [udiff (f 3).val (f 4).val, udiff (f 4).val (f 5).val,
                                udiff (f 5).val (f 6).val, udiff (f 6).val (f 3).val],
                          p ∈ [udiff d e, udiff e g, udiff g h, udiff h d]) ∨
                        (∀ p ∈ [udiff (f 3).val (f 4).val, udiff (f 4).val (f 5).val,
                                udiff (f 5).val (f 6).val, udiff (f 6).val (f 3).val],
                          p ∈ [udiff d e, udiff e h, udiff h g, udiff g d]) := by
                      let u : Fin 15 → Fin 15 → ℕ := fun x y => udiff x.val y.val
                      have husym : ∀ x y : Fin 15, u x y = u y x := fun x y =>
                        udiff_symm x.val y.val x.isLt y.isLt
                      let df : Fin 15 := ⟨d, hd15⟩
                      let ef : Fin 15 := ⟨e, he15⟩
                      let gf : Fin 15 := ⟨g, hg15⟩
                      let hf : Fin 15 := ⟨h, hh15⟩
                      let x3 : Fin 15 := ⟨(f 3).val, (f 3).val_lt⟩
                      let x4 : Fin 15 := ⟨(f 4).val, (f 4).val_lt⟩
                      let x5 : Fin 15 := ⟨(f 5).val, (f 5).val_lt⟩
                      let x6 : Fin 15 := ⟨(f 6).val, (f 6).val_lt⟩
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 h4 h5 h6
                      have h3f : x3 = df ∨ x3 = ef ∨ x3 = gf ∨ x3 = hf := by
                        rcases h3 with h' | h' | h' | h' <;> simp [x3, df, ef, gf, hf, Fin.ext_iff, h']
                      have h4f : x4 = df ∨ x4 = ef ∨ x4 = gf ∨ x4 = hf := by
                        rcases h4 with h' | h' | h' | h' <;> simp [x4, df, ef, gf, hf, Fin.ext_iff, h']
                      have h5f : x5 = df ∨ x5 = ef ∨ x5 = gf ∨ x5 = hf := by
                        rcases h5 with h' | h' | h' | h' <;> simp [x5, df, ef, gf, hf, Fin.ext_iff, h']
                      have h6f : x6 = df ∨ x6 = ef ∨ x6 = gf ∨ x6 = hf := by
                        rcases h6 with h' | h' | h' | h' <;> simp [x6, df, ef, gf, hf, Fin.ext_iff, h']
                      exact quad_cycle_edges u husym h3f h4f h5f h6f
                        (fun eq => h34 (congrArg Fin.val eq))
                        (fun eq => h35 (congrArg Fin.val eq))
                        (fun eq => h36 (congrArg Fin.val eq))
                        (fun eq => h45 (congrArg Fin.val eq))
                        (fun eq => h46 (congrArg Fin.val eq))
                        (fun eq => h56 (congrArg Fin.val eq))
                    have hcheck_hit : ∀ qs : List ℕ,
                        (∀ p ∈ [udiff (f 3).val (f 4).val, udiff (f 4).val (f 5).val,
                                udiff (f 5).val (f 6).val, udiff (f 6).val (f 3).val], p ∈ qs) →
                        ([1, 2, 3, 4, 5, 6, 7].all fun k =>
                          ([udiff a b, udiff b c, udiff c a] ++ qs).contains k) = true := by
                      intro qs hqs
                      rw [List.all_eq_true]
                      intro k hk
                      simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_append]
                      have hk17 : 1 ≤ k ∧ k ≤ 7 := by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                        omega
                      have hmemk := hhit k hk17.1 hk17.2
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmemk
                      rcases hmemk with rfl | rfl | rfl | h4 | h5 | h6 | h7
                      · exact Or.inl (htri 0 1 (by simp) (by simp) (by decide))
                      · exact Or.inl (htri 1 2 (by simp) (by simp) (by decide))
                      · exact Or.inl (htri 2 0 (by simp) (by simp) (by decide))
                      · exact Or.inr (hqs _ (by simp [h4]))
                      · exact Or.inr (hqs _ (by simp [h5]))
                      · exact Or.inr (hqs _ (by simp [h6]))
                      · exact Or.inr (hqs _ (by simp [h7]))
                    have hall_true : allDiffsHit [a, b, c] [d, e, g, h] = true := by
                      simp only [allDiffsHit, Bool.or_eq_true]
                      rcases hquad with hq1 | hq2 | hq3
                      · exact Or.inl (Or.inl (hcheck_hit _ hq1))
                      · exact Or.inl (Or.inr (hcheck_hit _ hq2))
                      · exact Or.inr (hcheck_hit _ hq3)
                    change allDiffsHit [a, b, c] Lq = false at hchk
                    rw [hLq_eq, hall_true] at hchk
                    cases hchk

lemma edgeDifferenceCount_affine (adj : Fin 7 → Fin 7 → Bool)
    (f : Fin 7 → ZMod 15) (a b : ZMod 15) (ha : a = 1 ∨ a = -1) (δ : ZMod 15) :
    edgeDifferenceCount adj (fun u => a * f u + b) δ =
    edgeDifferenceCount adj f (a * δ) := by
  unfold edgeDifferenceCount
  congr 1
  ext ⟨u, w⟩
  simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_univ, true_and, and_congr_right_iff]
  intro _
  rcases ha with rfl | rfl
  · constructor <;> intro h <;> linear_combination h
  · constructor <;> intro h <;> linear_combination -h

lemma setDifferenceCount_translate (D : Finset (ZMod 15)) (c δ : ZMod 15) :
    setDifferenceCount (D.image (· + c)) δ = setDifferenceCount D δ := by
  unfold setDifferenceCount
  refine Finset.card_bij (fun p _ => (p.1 - c, p.2 - c)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_image] at hp ⊢
    rcases hp.1.1 with ⟨x, hx, hx'⟩
    rcases hp.1.2 with ⟨y, hy, hy'⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hx']; simpa using hx
    · rw [← hy']; simpa using hy
    · linear_combination hp.2
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq] at heq
    ext
    · linear_combination heq.1
    · linear_combination heq.2
  · intro p hp
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hp
    refine ⟨(p.1 + c, p.2 + c), ?_, by ext <;> ring⟩
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_image]
    exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, by linear_combination hp.2⟩

end OMA.P_arxiv_1907_03194

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1907_03194.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hres := hmain (ZMod 2) 2 4 1 (ZMod.card 2) le_rfl (by decide)
    OMA.P_arxiv_1907_03194.adjC3C4
    OMA.P_arxiv_1907_03194.adjC3C4_irrefl
    OMA.P_arxiv_1907_03194.adjC3C4_symm
    OMA.P_arxiv_1907_03194.adjC3C4_reg
  rcases hres with ⟨D, f, hSinger, hinj, hmem, hedge⟩
  rcases hSinger with ⟨hcard, hdiff, _⟩
  change Finset (ZMod 15) at D
  change Fin 7 → ZMod 15 at f
  change D.card = 7 at hcard
  change ∀ δ : ZMod 15, δ ≠ 0 → setDifferenceCount D δ = 3 at hdiff
  change ∀ u : Fin 7, f u ∈ D at hmem
  change ∀ δ : ZMod 15, δ ≠ 0 →
    edgeDifferenceCount OMA.P_arxiv_1907_03194.adjC3C4 f δ = 1 at hedge
  let c : ZMod 15 := -(f 0)
  let D' : Finset (ZMod 15) := D.image (· + c)
  let f' : Fin 7 → ZMod 15 := fun u => f u + c
  have h0D' : (0 : ZMod 15) ∈ D' := Finset.mem_image.mpr ⟨f 0, hmem 0, by simp [c]⟩
  have hcard' : D'.card = 7 := by
    dsimp only [D']
    rw [Finset.card_image_of_injective D (add_left_injective c)]
    exact hcard
  have hdiff' : ∀ δ : ZMod 15, δ ≠ 0 → setDifferenceCount D' δ = 3 := fun δ hδ => by
    dsimp only [D']
    rw [OMA.P_arxiv_1907_03194.setDifferenceCount_translate]
    exact hdiff δ hδ
  rcases OMA.P_arxiv_1907_03194.exists_affine_into_D0 D' h0D' hcard' hdiff' with
    ⟨a, b, ha, hsub⟩
  let g : Fin 7 → ZMod 15 := fun u => a * f' u + b
  have hginj : Function.Injective g := by
    intro u w h
    have h1 : a * f' u = a * f' w := add_right_cancel h
    have h2 : f u + c = f w + c := by
      rcases ha with rfl | rfl
      · simpa [f'] using h1
      · simpa [f'] using h1
    have h3 : f u = f w := add_right_cancel h2
    exact hinj h3
  have hgmem : ∀ u, g u ∈ OMA.P_arxiv_1907_03194.D0Finset := fun u =>
    hsub (f' u) (Finset.mem_image.mpr ⟨f u, hmem u, rfl⟩)
  have hgedge : ∀ δ : ZMod 15, δ ≠ 0 →
      edgeDifferenceCount OMA.P_arxiv_1907_03194.adjC3C4 g δ = 1 := fun δ hδ => by
    have h1 : edgeDifferenceCount OMA.P_arxiv_1907_03194.adjC3C4 g δ =
        edgeDifferenceCount OMA.P_arxiv_1907_03194.adjC3C4 f' (a * δ) :=
      OMA.P_arxiv_1907_03194.edgeDifferenceCount_affine _ f' a b ha δ
    have h2 : edgeDifferenceCount OMA.P_arxiv_1907_03194.adjC3C4 f' (a * δ) =
        edgeDifferenceCount OMA.P_arxiv_1907_03194.adjC3C4 f (a * δ) := by
      have := OMA.P_arxiv_1907_03194.edgeDifferenceCount_affine
        OMA.P_arxiv_1907_03194.adjC3C4 f 1 c (Or.inl rfl) (a * δ)
      simpa [f'] using this
    rw [h1, h2]
    apply hedge
    rcases ha with rfl | rfl <;> simpa using hδ
  exact OMA.P_arxiv_1907_03194.no_C3C4_in_D0 g hginj hgmem hgedge
