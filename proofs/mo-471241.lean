import OMAStatements.S_mo_471241

namespace OMA.S_mo_471241

/-! ### Elementary Ring & Quotient Helpers (zero extra imports) -/

private theorem neg_eq_of_add_eq_zero' {R : Type} [CommRing R] {a b : R}
    (h : a + b = 0) : -a = b := by
  calc -a = -a + 0 := (add_zero _).symm
    _ = -a + (a + b) := by rw [h]
    _ = (-a + a) + b := (add_assoc _ _ _).symm
    _ = 0 + b := by rw [neg_add_cancel]
    _ = b := zero_add _

private theorem neg_neg' {R : Type} [CommRing R] (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero' (neg_add_cancel a)

private theorem neg_zero' {R : Type} [CommRing R] : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero' (add_zero 0)

private theorem mul_neg' {R : Type} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero'
  rw [← left_distrib, add_neg_cancel, mul_zero]

private theorem neg_mul' {R : Type} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg', mul_comm]

private theorem neg_mul_neg' {R : Type} [CommRing R] (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul', mul_neg', neg_neg']

private theorem sub_self' {R : Type} [CommRing R] (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

private theorem sub_eq_zero_imp_eq {R : Type} [CommRing R] {a b : R}
    (h : a - b = 0) : a = b := by
  calc a = a + 0 := (add_zero a).symm
    _ = a + (-b + b) := by rw [neg_add_cancel]
    _ = (a + -b) + b := (add_assoc a (-b) b).symm
    _ = (a - b) + b := by rw [← sub_eq_add_neg]
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

private theorem add_sub_add_cancel' {R : Type} [CommRing R] (x y z : R) :
    (x - y) + (y - z) = x - z := by
  simp only [sub_eq_add_neg]
  calc (x + -y) + (y + -z)
      = ((x + -y) + y) + -z := (add_assoc _ _ _).symm
    _ = (x + (-y + y)) + -z := by rw [add_assoc x (-y) y]
    _ = (x + 0) + -z := by rw [neg_add_cancel]
    _ = x + -z := by rw [add_zero]

private theorem neg_sub' {R : Type} [CommRing R] (x y : R) : -(x - y) = y - x := by
  apply neg_eq_of_add_eq_zero'
  rw [add_sub_add_cancel', sub_self']

private theorem two_eq_one_add_one {R : Type} [CommRing R] : (2 : R) = 1 + 1 := by
  have h0 : ((0 : Nat) : R) = 0 := AddMonoidWithOne.natCast_zero
  have h1 : ((0 + 1 : Nat) : R) = ((0 : Nat) : R) + 1 := AddMonoidWithOne.natCast_succ 0
  have h2 : ((1 + 1 : Nat) : R) = ((1 : Nat) : R) + 1 := AddMonoidWithOne.natCast_succ 1
  rw [h0, zero_add] at h1
  exact h2.trans (by rw [h1])

private theorem idealRel_of_quot_eq {A : Type} [CommRing A] {I : RingIdeal A} {x y : A}
    (h : toQuot I x = toQuot I y) : I.mem (x - y) := by
  let P : RingQuot I → Prop :=
    Quot.lift (fun z => I.mem (x - z)) (fun z₁ z₂ hz => by
      apply propext
      constructor
      · intro h1
        have heq : x - z₂ = (x - z₁) + (z₁ - z₂) := (add_sub_add_cancel' x z₁ z₂).symm
        rw [heq]
        exact I.add_mem h1 hz
      · intro h2
        have heq : x - z₁ = (x - z₂) + (-(z₁ - z₂)) := by
          rw [neg_sub', add_sub_add_cancel']
        rw [heq]
        exact I.add_mem h2 (I.neg_mem hz))
  have hpx : P (toQuot I x) := by
    dsimp only [P, toQuot]
    rw [sub_self']
    exact I.zero_mem
  have hpy : P (toQuot I y) := h ▸ hpx
  exact hpy

/-! ### Part 1: Brion–Milne Infinitesimal-Neighborhood Faithfulness -/

private theorem act_sub {G A : Type} [Group G] [CommRing A] (α : RingAction G A)
    (g : G) (x y : A) : α.act g (x - y) = α.act g x - α.act g y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, α.act_add, α.act_neg]

private theorem infKer_antitone_le {G A : Type} [Group G] [CommRing A]
    {α : RingAction G A} (F : InvIdealFiltration α) {m n : Nat} (h : m ≤ n)
    {g : G} (hg : infKer F n g) : infKer F m g := by
  induction h with
  | refl => exact hg
  | @step k _ ih =>
      exact ih (fun a => F.antitone k _ (hg a))

private theorem part1 :
    ∀ (G A : Type) [Group G] [CommRing A] (α : RingAction G A) (F : InvIdealFiltration α),
      (∀ n q, infAction F n 1 q = q) ∧
      (∀ n g h q, infAction F n (g * h) q = infAction F n g (infAction F n h q)) ∧
      (∀ n g, infKer F (n + 1) g → infKer F n g) ∧
      (∀ n, infKer F n 1) ∧
      (∀ n g h, infKer F n g → infKer F n h → infKer F n (g * h)) ∧
      (∀ n g, infKer F n g → infKer F n g⁻¹) ∧
      (∀ n g h, infKer F n h → infKer F n (g * h * g⁻¹)) ∧
      ((∀ a : A, (∀ n, (F.ideal n).mem a) → a = 0) →
        ∀ g : G, (∀ n, infKer F n g) ↔ (∀ a : A, α.act g a = a)) ∧
      ((∀ a : A, (∀ n, (F.ideal n).mem a) → a = 0) →
        (∀ g : G, (∀ a : A, α.act g a = a) → g = 1) →
        ∀ N : Nat, (∀ m, N ≤ m → ∀ g, infKer F N g → infKer F m g) →
        ∀ g₁ g₂ : G, (∀ q : RingQuot (F.ideal N), infAction F N g₁ q = infAction F N g₂ q) →
          g₁ = g₂) := by
  intro G A _ _ α F
  have hact1 : ∀ n q, infAction F n 1 q = q := fun n q =>
    Quot.ind (β := fun q => infAction F n 1 q = q)
      (fun a => congrArg (toQuot (F.ideal n)) (α.act_one a)) q
  have hactMul : ∀ n g h q, infAction F n (g * h) q = infAction F n g (infAction F n h q) :=
    fun n g h q =>
      Quot.ind (β := fun q => infAction F n (g * h) q = infAction F n g (infAction F n h q))
        (fun a => congrArg (toQuot (F.ideal n)) (α.act_mul g h a)) q
  have hanti : ∀ n g, infKer F (n + 1) g → infKer F n g :=
    fun n _ hg a => F.antitone n _ (hg a)
  have hone : ∀ n, infKer F n 1 := fun n a => by
    rw [α.act_one, sub_self']
    exact (F.ideal n).zero_mem
  have hmul : ∀ n g h, infKer F n g → infKer F n h → infKer F n (g * h) := by
    intro n g h hg hh a
    have heq : α.act (g * h) a - a = (α.act g (α.act h a) - α.act h a) + (α.act h a - a) := by
      rw [α.act_mul, add_sub_add_cancel']
    rw [heq]
    exact (F.ideal n).add_mem (hg (α.act h a)) (hh a)
  have hinv : ∀ n g, infKer F n g → infKer F n g⁻¹ := by
    intro n g hg a
    have h1 := hg (α.act g⁻¹ a)
    rw [← α.act_mul, mul_inv_cancel, α.act_one] at h1
    have h2 := (F.ideal n).neg_mem h1
    rwa [neg_sub'] at h2
  have hnorm : ∀ n g h, infKer F n h → infKer F n (g * h * g⁻¹) := by
    intro n g h hh a
    have h1 := F.invariant n g _ (hh (α.act g⁻¹ a))
    rw [act_sub] at h1
    have hl : α.act g (α.act h (α.act g⁻¹ a)) = α.act (g * h * g⁻¹) a := by
      rw [α.act_mul, α.act_mul]
    have hr : α.act g (α.act g⁻¹ a) = a := by
      rw [← α.act_mul, mul_inv_cancel, α.act_one]
    rwa [hl, hr] at h1
  have hkrull : (∀ a : A, (∀ n, (F.ideal n).mem a) → a = 0) →
      ∀ g : G, (∀ n, infKer F n g) ↔ (∀ a : A, α.act g a = a) := by
    intro hK g
    constructor
    · intro hker a
      exact sub_eq_zero_imp_eq (hK (α.act g a - a) (fun n => hker n a))
    · intro hfix n a
      rw [hfix a, sub_self']
      exact (F.ideal n).zero_mem
  refine ⟨hact1, hactMul, hanti, hone, hmul, hinv, hnorm, hkrull, ?_⟩
  intro hK hfaith N hstab g₁ g₂ hactEq
  have hkerN : infKer F N (g₂⁻¹ * g₁) := by
    intro a
    have hq := hactEq (toQuot (F.ideal N) a)
    have hmem : (F.ideal N).mem (α.act g₁ a - α.act g₂ a) := idealRel_of_quot_eq hq
    have hinv_mem := F.invariant N g₂⁻¹ _ hmem
    rwa [act_sub, ← α.act_mul, ← α.act_mul, inv_mul_cancel, α.act_one] at hinv_mem
  have hkerAll : ∀ m, infKer F m (g₂⁻¹ * g₁) := by
    intro m
    by_cases hm : N ≤ m
    · exact hstab m hm _ hkerN
    · exact infKer_antitone_le F (by omega) hkerN
  have hfix : ∀ a : A, α.act (g₂⁻¹ * g₁) a = a := (hkrull hK _).mp hkerAll
  have h1 : g₂⁻¹ * g₁ = 1 := hfaith _ hfix
  calc g₁ = 1 * g₁ := (one_mul g₁).symm
    _ = (g₂ * g₂⁻¹) * g₁ := by rw [mul_inv_cancel]
    _ = g₂ * (g₂⁻¹ * g₁) := mul_assoc _ _ _
    _ = g₂ * 1 := by rw [h1]
    _ = g₂ := mul_one g₂

/-! ### Part 2: Non-Rational Closed `L`-Point Subtlety on `k[i]` -/

private theorem part2 :
    ∀ (k : Type) [CommRing k],
      (∀ z : QuadExt k, quadConj (quadConj z) = z) ∧
      (∀ z w : QuadExt k, quadConj (quadAdd z w) = quadAdd (quadConj z) (quadConj w)) ∧
      (∀ z w : QuadExt k, quadConj (quadMul z w) = quadMul (quadConj z) (quadConj w)) ∧
      (quadConj ((0 : k), (0 : k)) = (0, 0)) ∧
      ((2 : k) ≠ 0 → quadConj ((0 : k), (1 : k)) ≠ (0, 1)) := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rcases z with ⟨a, b⟩
    dsimp only [quadConj]
    rw [neg_neg']
  · intro z w
    rcases z with ⟨a, b⟩
    rcases w with ⟨c, d⟩
    dsimp only [quadConj, quadAdd]
    congr 1
    apply neg_eq_of_add_eq_zero'
    calc (b + d) + (-b + -d)
        = ((b + d) + -b) + -d := (add_assoc _ _ _).symm
      _ = ((d + b) + -b) + -d := by rw [add_comm b d]
      _ = (d + (b + -b)) + -d := by rw [add_assoc d b (-b)]
      _ = (d + 0) + -d := by rw [add_neg_cancel]
      _ = d + -d := by rw [add_zero]
      _ = 0 := add_neg_cancel d
  · intro z w
    rcases z with ⟨a, b⟩
    rcases w with ⟨c, d⟩
    dsimp only [quadConj, quadMul]
    apply Prod.ext
    · rw [neg_mul_neg']
    · dsimp only
      rw [mul_neg', neg_mul']
      apply neg_eq_of_add_eq_zero'
      calc (a * d + b * c) + (-(a * d) + -(b * c))
          = ((a * d + b * c) + -(a * d)) + -(b * c) := (add_assoc _ _ _).symm
        _ = ((b * c + a * d) + -(a * d)) + -(b * c) := by rw [add_comm (a * d) (b * c)]
        _ = (b * c + (a * d + -(a * d))) + -(b * c) := by rw [add_assoc (b * c)]
        _ = (b * c + 0) + -(b * c) := by rw [add_neg_cancel]
        _ = b * c + -(b * c) := by rw [add_zero]
        _ = 0 := add_neg_cancel _
  · dsimp only [quadConj]
    rw [neg_zero']
  · intro h2 heq
    have h1 : -(1 : k) = 1 := congrArg Prod.snd heq
    apply h2
    calc (2 : k) = 1 + 1 := two_eq_one_add_one
      _ = 1 + -(1 : k) := by rw [h1]
      _ = 0 := add_neg_cancel 1

/-! ### Part 3: Finite-Spanning Extension Lemma for Filtered `k`-Modules -/

private theorem linComb_append {k A : Type} [CommRing A] (smul : k → A → A)
    (cs₁ cs₂ : List (k × A)) :
    linComb smul (cs₁ ++ cs₂) = linComb smul cs₁ + linComb smul cs₂ := by
  induction cs₁ with
  | nil =>
      dsimp only [List.nil_append, linComb]
      exact (zero_add _).symm
  | cons p rest ih =>
      rcases p with ⟨c, v⟩
      dsimp only [List.cons_append, linComb]
      rw [ih, add_assoc]

private theorem inSpan_add {k A : Type} [CommRing A] (smul : k → A → A)
    {B₁ B₂ : List A} {x y : A}
    (hx : inSpan smul B₁ x) (hy : inSpan smul B₂ y) :
    inSpan smul (B₁ ++ B₂) (x + y) := by
  rcases hx with ⟨cs₁, hmem₁, hsum₁⟩
  rcases hy with ⟨cs₂, hmem₂, hsum₂⟩
  refine ⟨cs₁ ++ cs₂, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact List.mem_append_left B₂ (hmem₁ p h1)
    · exact List.mem_append_right B₁ (hmem₂ p h2)
  · rw [linComb_append, hsum₁, hsum₂]

private def concatBlocks {A : Type} (B : Nat → List A) : Nat → List A
  | 0 => []
  | n + 1 => concatBlocks B n ++ B n

private theorem concatBlocks_length {A : Type} (B : Nat → List A) (n : Nat) :
    (concatBlocks B n).length = (List.range n).foldl (fun acc j => acc + (B j).length) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp only [concatBlocks]
      rw [List.length_append, ih, List.range_succ, List.foldl_append]
      rfl

private theorem part3 :
    ∀ (k A : Type) [CommRing A] (smul : k → A → A)
       (n : Nat) (V : Nat → A → Prop) (B : Nat → List A),
      (∀ j a, V (j + 1) a → V j a) →
      (∀ a, V n a → a = 0) →
      (∀ j a, V j a → ∃ b, inSpan smul (B j) b ∧ V (j + 1) (a - b)) →
      ∃ Btot : List A,
        (∀ a, V 0 a → inSpan smul Btot a) ∧
        Btot.length = (List.range n).foldl (fun acc j => acc + (B j).length) 0 := by
  intro k A _ smul n V B _ hVn hstep
  have hpref : ∀ r : Nat, ∀ a, V 0 a →
      ∃ b, inSpan smul (concatBlocks B r) b ∧ V r (a - b) := by
    intro r
    induction r with
    | zero =>
        intro a ha0
        refine ⟨0, ⟨[], (fun _ h => nomatch h), rfl⟩, ?_⟩
        have hsub0 : a - 0 = a := by rw [sub_eq_add_neg, neg_zero', add_zero]
        rwa [hsub0]
    | succ r ihr =>
        intro a ha0
        rcases ihr a ha0 with ⟨b1, hb1, hVr⟩
        rcases hstep r (a - b1) hVr with ⟨b2, hb2, hVr1⟩
        refine ⟨b1 + b2, inSpan_add smul hb1 hb2, ?_⟩
        have heq : a - (b1 + b2) = (a - b1) - b2 := by
          simp only [sub_eq_add_neg]
          have hneg : -(b1 + b2) = -b1 + -b2 := by
            apply neg_eq_of_add_eq_zero'
            calc (b1 + b2) + (-b1 + -b2)
                = ((b1 + b2) + -b1) + -b2 := (add_assoc _ _ _).symm
              _ = ((b2 + b1) + -b1) + -b2 := by rw [add_comm b1 b2]
              _ = (b2 + (b1 + -b1)) + -b2 := by rw [add_assoc b2 b1 (-b1)]
              _ = (b2 + 0) + -b2 := by rw [add_neg_cancel]
              _ = b2 + -b2 := by rw [add_zero]
              _ = 0 := add_neg_cancel b2
          rw [hneg, add_assoc]
        rwa [heq]
  refine ⟨concatBlocks B n, ?_, concatBlocks_length B n⟩
  intro a ha
  rcases hpref n a ha with ⟨b, hb, hVna⟩
  have hab : a = b := sub_eq_zero_imp_eq (hVn (a - b) hVna)
  rwa [hab]

/-! ### Part 4: Generic-Point Pathology (`𝔪_η = (0)` & Infinite Dimension of `k[t]`) -/

private def maxDeg {k : Type} [CommRing k] : List (BoundedPoly k) → Nat
  | [] => 0
  | q :: rest => max q.deg (maxDeg rest)

private theorem deg_le_maxDeg {k : Type} [CommRing k] :
    ∀ (B : List (BoundedPoly k)) (q : BoundedPoly k), q ∈ B → q.deg ≤ maxDeg B
  | [], _, h => nomatch h
  | q₀ :: rest, q, h => by
      dsimp only [maxDeg]
      rcases List.mem_cons.mp h with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (deg_le_maxDeg rest q hrest) (Nat.le_max_right _ _)

private theorem polyLinComb_vanish {k : Type} [CommRing k]
    (D : Nat) (cs : List (k × (Nat → k)))
    (hvan : ∀ p ∈ cs, p.2 D = 0) :
    polyLinComb cs D = 0 := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨c, f⟩
      dsimp only [polyLinComb]
      have hf : f D = 0 := hvan (c, f) (List.mem_cons_self ..)
      have hrest : polyLinComb rest D = 0 :=
        ih (fun q hq => hvan q (List.mem_cons_of_mem _ hq))
      rw [hf, mul_zero, hrest, add_zero]

private theorem part4 :
    ((∀ (G A : Type) [Group G] [CommRing A] (α : RingAction G A) (g : G) (a : A),
        (zeroIdeal A).mem a → (zeroIdeal A).mem (α.act g a)) ∧
      (∀ (k : Type) [CommRing k], (1 : k) ≠ 0 →
        ∀ (B : List (BoundedPoly k)),
          ∃ D : Nat, ∀ cs : List (k × (Nat → k)),
            (∀ p ∈ cs, ∃ q ∈ B, p.2 = q.coeff) →
            polyLinComb cs D ≠ monomial D D)) := by
  refine ⟨?_, ?_⟩
  · intro G A _ _ α g a ha
    dsimp only [zeroIdeal] at ha ⊢
    rw [ha, α.act_zero]
  · intro k _ h10 B
    refine ⟨maxDeg B + 1, ?_⟩
    intro cs hcs heq
    have hvan : ∀ p ∈ cs, p.2 (maxDeg B + 1) = 0 := by
      intro p hp
      rcases hcs p hp with ⟨q, hqB, hpq⟩
      rw [hpq]
      have hle : q.deg ≤ maxDeg B := deg_le_maxDeg B q hqB
      exact q.vanish (maxDeg B + 1) (by omega)
    have h0 : polyLinComb cs (maxDeg B + 1) = 0 := polyLinComb_vanish _ cs hvan
    have hm : monomial (k := k) (maxDeg B + 1) (maxDeg B + 1) = 1 := by
      dsimp only [monomial]
      rw [if_pos rfl]
    rw [h0, hm] at heq
    exact h10 heq.symm

end OMA.S_mo_471241

theorem OMA.solution : type_of% @OMA.S_mo_471241.main :=
  ⟨OMA.S_mo_471241.part1, OMA.S_mo_471241.part2,
   OMA.S_mo_471241.part3, OMA.S_mo_471241.part4⟩
