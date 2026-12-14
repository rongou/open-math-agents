import OMAStatements.S_mo_398173

-- Problem: Classification of connected finite affine type A crystals
-- Upstream: formal-conjectures statements/mo-398173.lean:0 (declaration OMA.S_mo_398173.main)
-- Credit: @alan-phobos-claude (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_398173.FourCycle

noncomputable section


set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def f4 (i : Fin 2) (b : Fin 4) : Option (Fin 4) :=
  if b.val % 2 = i.val then none else some (b + 1)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def e4 (i : Fin 2) (b : Fin 4) : Option (Fin 4) :=
  if b.val % 2 = i.val then some (b + 3) else none

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def wt4 : Weights 2 4 :=
  fun b i => if b.val % 2 = i.val then -1 else 1

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def loopB : CrystalGraph 2 := ⟨Fin 4, e4, f4⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma inverse4 : ∀ (i : Fin 2) (a b : Fin 4),
    e4 i b = some a ↔ f4 i a = some b := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma e_weight : ∀ (i : Fin 2) (a b : Fin 4),
    e4 i b = some a → ∀ j, wt4 a j = wt4 b j + cartan j i := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma f_weight : ∀ (i : Fin 2) (a b : Fin 4),
    f4 i b = some a → ∀ j, wt4 a j = wt4 b j - cartan j i := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma e_twice : ∀ (i : Fin 2) (b : Fin 4),
    (e4 i b).bind (e4 i) = none := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma f_twice : ∀ (i : Fin 2) (b : Fin 4),
    (f4 i b).bind (f4 i) = none := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma strings4 : ∀ (i : Fin 2) (b : Fin 4),
    (wt4 b i = 1 ∧ e4 i b = none ∧ ∃ c, f4 i b = some c) ∨
    (f4 i b = none ∧ ∃ c, e4 i b = some c ∧ f4 i c = some b ∧
      e4 i c = none ∧ wt4 c i = 1) := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma comm_table : ∀ (i j : Fin 2) (b : Fin 4),
    (i ≠ j ∧ (f4 j b).bind (e4 i) = none ∧ (e4 i b).bind (f4 j) = none) ∨
    (i = j ∧
      ((wt4 b i = 1 ∧ (f4 j b).bind (e4 i) = some b ∧
          (e4 i b).bind (f4 j) = none) ∨
       (wt4 b i = -1 ∧ (f4 j b).bind (e4 i) = none ∧
          (e4 i b).bind (f4 j) = some b))) := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma q_den : q - q⁻¹ ≠ 0 := by
  intro h
  have he : RatFunc.intDegree q = RatFunc.intDegree (q⁻¹) :=
    congrArg RatFunc.intDegree (sub_eq_zero.mp h)
  rw [RatFunc.intDegree_inv, q, RatFunc.intDegree_X] at he
  norm_num at he

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma qi_pos : qInt 1 = 1 := by
  rw [qInt, zpow_neg, zpow_one, div_self q_den]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma qi_neg : qInt (-1) = -1 := by
  rw [qInt, neg_neg, zpow_neg, zpow_one, div_eq_iff q_den]
  ring

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
abbrev Mat4 := Matrix (Fin 4) (Fin 4) Qq

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def op4 (p : Fin 4 → Option (Fin 4)) : Mat4 :=
  Matrix.of fun a b => if p b = some a then 1 else 0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def E4 : Operators 2 4 := fun i => op4 (e4 i)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def F4 : Operators 2 4 := fun i => op4 (f4 i)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma op_source {p : Fin 4 → Option (Fin 4)} {a b : Fin 4}
    (h : op4 p a b ≠ 0) : p b = some a := by
  by_contra hn
  simp [op4, hn] at h

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma mul_entry4 (p r : Fin 4 → Option (Fin 4)) (a b : Fin 4) :
    (op4 p * op4 r) a b = if (r b).bind p = some a then 1 else 0 := by
  rw [Matrix.mul_apply]
  cases h : r b with
  | none => simp [op4, h]
  | some c => simp [op4, h, mul_ite]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma mv_entry4 (p : Fin 4 → Option (Fin 4)) (a b : Fin 4) :
    (op4 p).mulVec (basisVector b) a = if p b = some a then 1 else 0 := by
  simp [Matrix.mulVec, dotProduct, basisVector, op4, mul_ite]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma mv_hit {p : Fin 4 → Option (Fin 4)} {b c : Fin 4}
    (h : p b = some c) : (op4 p).mulVec (basisVector b) = basisVector c := by
  funext a
  rw [mv_entry4, h]
  simp [basisVector, eq_comm]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma mv_miss {p : Fin 4 → Option (Fin 4)} {b : Fin 4}
    (h : p b = none) : (op4 p).mulVec (basisVector b) = 0 := by
  funext a
  rw [mv_entry4, h]
  simp

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma square4 (p : Fin 4 → Option (Fin 4))
    (h : ∀ b, (p b).bind p = none) : (op4 p) ^ 2 = 0 := by
  rw [pow_two]
  apply Matrix.ext
  intro a b
  rw [mul_entry4, h b]
  simp

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma E_square (i : Fin 2) : (E4 i) ^ 2 = 0 :=
  square4 (e4 i) (e_twice i)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma F_square (i : Fin 2) : (F4 i) ^ 2 = 0 :=
  square4 (f4 i) (f_twice i)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma comm4 (i j : Fin 2) :
    E4 i * F4 j - F4 j * E4 i =
      if i = j then Matrix.diagonal (fun a => qInt (wt4 a i)) else 0 := by
  change op4 (e4 i) * op4 (f4 j) - op4 (f4 j) * op4 (e4 i) = _
  apply Matrix.ext
  intro a b
  rw [Matrix.sub_apply, mul_entry4, mul_entry4]
  rcases comm_table i j b with ⟨hne, hx, hy⟩ | ⟨heq, hh⟩
  · simp [hx, hy, hne]
  · subst j
    rcases hh with ⟨hw, hx, hy⟩ | ⟨hw, hx, hy⟩
    · by_cases hab : a = b
      · subst a
        simp [hx, hy, hw, qi_pos]
      · simp [hx, hy, Matrix.diagonal_apply, hab, Ne.symm hab]
    · by_cases hab : a = b
      · subst a
        simp [hx, hy, hw, qi_neg]
      · simp [hx, hy, Matrix.diagonal_apply, hab, Ne.symm hab]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma dp_zero (T : Mat4) : dividedPower T 0 = 1 := by
  simp [dividedPower]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma dp_one (T : Mat4) : dividedPower T 1 = T := by
  simp [dividedPower, Finset.prod_range_one, qi_pos]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma dp_vanish {T : Mat4} (h : T ^ 2 = 0) {k : ℕ} (hk : 2 ≤ k) :
    dividedPower T k = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [dividedPower, pow_add, h, zero_mul, smul_zero]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma dp_two (i : Fin 2) : dividedPower (F4 i) 2 = 0 :=
  dp_vanish (F_square i) le_rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma module4 : IntegrableModule wt4 E4 F4 := by
  refine ⟨?_, ?_, comm4, ?_, ?_⟩
  · intro i a b h
    exact e_weight i a b (op_source (p := e4 i) h)
  · intro i a b h
    exact f_weight i a b (op_source (p := f4 i) h)
  · intro T hT i j hij
    have hs : (T i) ^ 2 = 0 := by
      rcases hT with rfl | rfl
      · exact E_square i
      · exact F_square i
    have hm : ∀ i j : Fin 2, i ≠ j → (1 - cartan i j).toNat = 3 := by
      decide
    simp only [hm i j hij]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases h : 2 ≤ k
    · simp only [dp_vanish hs h, zero_mul, smul_zero]
    · have h' : 2 ≤ 3 - k := by omega
      simp only [dp_vanish hs h', mul_zero, smul_zero]
  · intro i
    exact ⟨⟨2, E_square i⟩, ⟨2, F_square i⟩⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma spec_zero : Specializes 0 0 := by
  refine ⟨0, 1, ?_, ?_, ?_⟩ <;> simp [RatFunc.mk_one]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma spec_one : Specializes 1 1 := by
  refine ⟨1, 1, ?_, ?_, ?_⟩ <;> simp [RatFunc.mk_one]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma spec_vec (a b : Fin 4) :
    Specializes (basisVector b a) (optionBasisVector (some b) a) := by
  by_cases h : a = b
  · subst a
    simpa [basisVector, optionBasisVector] using spec_one
  · simpa [basisVector, optionBasisVector, h, Ne.symm h] using spec_zero

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma bv_index {a b : Fin 4} (h : basisVector b a ≠ 0) : a = b := by
  by_contra hn
  simp [basisVector, hn] at h

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma sum_two4 {A : Type} [AddCommMonoid A] (g : ℕ → A) :
    (∑ k ∈ Finset.range 2, g k) = g 0 + g 1 :=
  (Finset.sum_range_succ g 1).trans
    (congrArg (fun x => x + g 1) (Finset.sum_range_one g))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma basis4 : HasCrystalBasis loopB := by
  refine ⟨4, Equiv.refl (Fin 4), wt4, E4, F4, module4, inverse4, ?_⟩
  simp only [loopB, Equiv.refl_apply]
  intro i b
  rcases strings4 i b with ⟨hw, hu, c, hd⟩ | ⟨hd, c, hu, hc, huc, hw⟩
  · have hF : (F4 i).mulVec (basisVector b) = basisVector c :=
      mv_hit (p := f4 i) hd
    refine ⟨1, fun _ => basisVector b, ?_, ?_, ?_⟩
    · intro k hk
      have hk' : k = 0 := by omega
      subst k
      refine ⟨mv_miss (p := e4 i) hu, ?_⟩
      intro a ha
      have hab := bv_index ha
      subst a
      simp [hw] <;> exact ⟨rfl, rfl⟩
    · simp [Finset.sum_range_one, dp_zero] <;> rfl
    · intro a
      have key := And.intro spec_zero (spec_vec a c)
      simp [Finset.sum_range_one, dp_one, hu, hd, hF, optionBasisVector] at key ⊢
      exact key
  · have hF : (F4 i).mulVec (basisVector c) = basisVector b :=
      mv_hit (p := f4 i) hc
    refine ⟨2, fun k => if k = 0 then 0 else basisVector c, ?_, ?_, ?_⟩
    · intro k hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · simp
      · simp only [one_ne_zero, if_false]
        refine ⟨mv_miss (p := e4 i) huc, ?_⟩
        intro a ha
        have hac := bv_index ha
        subst a
        refine ⟨by simp [hw], ?_⟩
        have hw2 := e_weight i c b hu
        simp at hw2 ⊢
        exact hw2
    · simp [sum_two4, dp_zero, dp_one, hF] <;> rfl
    · intro a
      have key := And.intro (spec_vec a c) spec_zero
      simp [sum_two4, dp_zero, dp_one, dp_two, hu, hd, optionBasisVector] at key ⊢
      exact key

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def edge4 (u v : Fin 4) : Prop :=
  ∃ i ∈ (Set.univ : Set (Fin 2)), f4 i u = some v ∨ f4 i v = some u

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma connected4 : Connected loopB Set.univ := by
  have h01 : Relation.ReflTransGen edge4 0 1 :=
    .single ⟨1, Set.mem_univ _, Or.inl rfl⟩
  have h12 : Relation.ReflTransGen edge4 1 2 :=
    .single ⟨0, Set.mem_univ _, Or.inl rfl⟩
  have h23 : Relation.ReflTransGen edge4 2 3 :=
    .single ⟨1, Set.mem_univ _, Or.inl rfl⟩
  have h30 : Relation.ReflTransGen edge4 3 0 :=
    .single ⟨0, Set.mem_univ _, Or.inl rfl⟩
  have hub : ∀ x : Fin 4,
      Relation.ReflTransGen edge4 0 x ∧ Relation.ReflTransGen edge4 x 0 := by
    intro x
    fin_cases x
    · exact ⟨.refl, .refl⟩
    · exact ⟨h01, h12.trans (h23.trans h30)⟩
    · exact ⟨h01.trans h12, h23.trans h30⟩
    · exact ⟨h01.trans (h12.trans h23), h30⟩
  refine ⟨⟨(0 : Fin 4)⟩, ?_⟩
  intro x y
  exact (hub x).2.trans (hub y).1

-- A weakly increasing binary row is determined by its number of zeros.

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
abbrev Row (s : ℕ) := {T : Filling 2 1 s // Semistandard T}

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def cutRow (s : ℕ) (k : Fin (s + 1)) : Row s := by
  refine ⟨fun p => if p.2.val < k.val then 0 else 1, ?_⟩
  unfold Semistandard
  constructor
  · intro i j l hj
    change (if j.val < k.val then (0 : Fin 2) else 1) ≤
      (if l.val < k.val then (0 : Fin 2) else 1)
    by_cases hl : l.val < k.val
    · have hj' : j.val < k.val := lt_trans (show j.val < l.val from hj) hl
      simp [hj', hl]
    · rw [if_neg hl]
      split <;> decide
  · intro i j l hij
    have he : i = j := Subsingleton.elim _ _
    subst i
    exact (lt_irrefl j hij).elim

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma cut_inj (s : ℕ) : Function.Injective (cutRow s) := by
  have hn : ∀ a b : Fin (s + 1), a < b → cutRow s a ≠ cutRow s b := by
    intro a b hab he
    have hab' : a.val < b.val := hab
    let j : Fin s := ⟨a.val, lt_of_lt_of_le hab' (Nat.le_of_lt_succ b.isLt)⟩
    have ht := congrArg (fun T : Row s => T.val (0, j)) he
    change (if a.val < a.val then (0 : Fin 2) else 1) =
      (if a.val < b.val then (0 : Fin 2) else 1) at ht
    rw [if_neg (lt_irrefl a.val), if_pos hab'] at ht
    exact (by decide : (1 : Fin 2) ≠ 0) ht
  intro a b h
  rcases lt_trichotomy a b with hl | he | hg
  · exact (hn a b hl h).elim
  · exact he
  · exact (hn b a hg h.symm).elim

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma cut_surj (s : ℕ) : Function.Surjective (cutRow s) := by
  classical
  intro T
  let P (n : ℕ) := ∀ j : Fin s, n ≤ j.val → T.val (0, j) = 1
  have ps : P s := by
    intro j h
    exact (not_le_of_gt j.isLt h).elim
  have hp : ∃ n, P n := ⟨s, ps⟩
  let k := Nat.find hp
  have ks : k ≤ s := Nat.find_min' hp ps
  have pk : P k := Nat.find_spec hp
  refine ⟨⟨k, Nat.lt_succ_of_le ks⟩, ?_⟩
  apply Subtype.ext
  funext p
  rcases p with ⟨i, j⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change (if j.val < k then (0 : Fin 2) else 1) = T.val (0, j)
  split_ifs with hj
  · have nz : T.val (0, j) ≠ 1 := by
      intro he
      apply Nat.find_min hp hj
      intro l hl
      rcases lt_or_eq_of_le (show j ≤ l from hl) with hjl | hjl
      · have hle := T.property.1 0 j l hjl
        rw [he] at hle
        exact (show ∀ x : Fin 2, 1 ≤ x → x = 1 by decide) _ hle
      · subst l
        exact he
    exact (show ∀ x : Fin 2, x ≠ 1 → 0 = x by decide) _ nz
  · exact (pk j (le_of_not_gt hj)).symm

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma row_card (s : ℕ) : Nat.card (rectangle 2 1 s).Vertex = s + 1 := by
  let g : Fin (s + 1) ≃ Row s :=
    Equiv.ofBijective (cutRow s) ⟨cut_inj s, cut_surj s⟩
  exact (Nat.card_congr g.symm).trans (Nat.card_fin (s + 1))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def rectProd (L : List (ℕ × ℕ)) : CrystalGraph 2 :=
  tensorProduct (L.map fun p => rectangle 2 p.1 p.2)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def legal (L : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ L, 0 < p.1 ∧ p.1 < 2 ∧ 0 < p.2

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma legal_cons {r s : ℕ} {L : List (ℕ × ℕ)}
    (h : legal ((r, s) :: L)) : r = 1 ∧ 0 < s ∧ legal L := by
  have h0 := h (r, s) (by simp)
  change 0 < r ∧ r < 2 ∧ 0 < s at h0
  refine ⟨by omega, h0.2.2, ?_⟩
  intro p hp
  exact h p (by simp [hp])

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma card_nil : Nat.card (rectProd []).Vertex = 1 := by
  change Nat.card Unit = 1
  simp [Nat.card_eq_fintype_card]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma card_cons (s : ℕ) (L : List (ℕ × ℕ)) :
    Nat.card (rectProd ((1, s) :: L)).Vertex =
      (s + 1) * Nat.card (rectProd L).Vertex := by
  change Nat.card ((rectangle 2 1 s).Vertex × (rectProd L).Vertex) = _
  rw [Nat.card_prod, row_card]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma card_one_nil (L : List (ℕ × ℕ)) (hl : legal L)
    (hc : Nat.card (rectProd L).Vertex = 1) : L = [] := by
  rcases L with _ | ⟨⟨r, s⟩, L⟩
  · rfl
  · obtain ⟨rfl, hs, _⟩ := legal_cons hl
    rw [card_cons] at hc
    have hle := Nat.mul_le_mul_right (Nat.card (rectProd L).Vertex)
      (show 2 ≤ s + 1 by omega)
    have hz : Nat.card (rectProd L).Vertex = 0 := by omega
    simp [hz] at hc

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma factors_four {s t k : ℕ} (hs : 0 < s) (ht : 0 < t)
    (h : (s + 1) * ((t + 1) * k) = 4) :
    s = 1 ∧ t = 1 ∧ k = 1 := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by
    intro h0
    simp [h0] at h)
  have hs2 : 2 ≤ s + 1 := by omega
  have ht2 : 2 ≤ t + 1 := by omega
  have ha := Nat.mul_le_mul_right ((t + 1) * k) hs2
  have hb := Nat.mul_le_mul_right k ht2
  have hc := Nat.mul_le_mul_left (t + 1) hk
  have hd := Nat.mul_le_mul_left (s + 1) (show 2 ≤ (t + 1) * k by omega)
  omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma shapes_four (L : List (ℕ × ℕ)) (hl : legal L)
    (hc : Nat.card (rectProd L).Vertex = 4) :
    L = [(1, 3)] ∨ L = [(1, 1), (1, 1)] := by
  rcases L with _ | ⟨⟨r, s⟩, L⟩
  · rw [card_nil] at hc
    omega
  · obtain ⟨rfl, hs, hl'⟩ := legal_cons hl
    rw [card_cons] at hc
    rcases L with _ | ⟨⟨u, t⟩, L⟩
    · rw [card_nil, mul_one] at hc
      have h3 : s = 3 := by omega
      subst s
      exact Or.inl rfl
    · obtain ⟨rfl, ht, hl''⟩ := legal_cons hl'
      rw [card_cons] at hc
      obtain ⟨rfl, rfl, hk⟩ := factors_four hs ht hc
      rw [card_one_nil L hl'' hk]
      exact Or.inr rfl

-- Use raising arrows, since the tensor convention acts on the left at a tie.

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma string_exact {V : Type} (g : V → Option V) (x : V) (n : ℕ)
    (hx : ((fun t : Option V => t.bind g)^[n]) (some x) ≠ none)
    (hs : ((fun t : Option V => t.bind g)^[n + 1]) (some x) = none) :
    stringLength g x = n := by
  let t (a : Option V) := a.bind g
  have stop (k : ℕ) : (t^[n + 1 + k]) (some x) = none := by
    induction k with
    | zero => exact hs
    | succ k ih =>
      exact (Function.iterate_succ_apply' t (n + 1 + k) (some x)).trans
        (congrArg t ih)
  have bd : ∀ k : ℕ, (t^[k]) (some x) ≠ none → k ≤ n := by
    intro k hk
    by_contra hn
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ k by omega)
    exact hk (stop l)
  unfold stringLength
  apply le_antisymm
  · exact csSup_le ⟨n, hx⟩ bd
  · exact le_csSup ⟨n, bd⟩ hx

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma string_zero {V : Type} (g : V → Option V) (x : V)
    (h : g x = none) : stringLength g x = 0 := by
  refine string_exact g x 0 ?_ ?_
  · change some x ≠ none
    simp
  · exact h

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma string_one {V : Type} (g : V → Option V) (x y : V)
    (h : g x = some y) (h' : g y = none) : stringLength g x = 1 := by
  refine string_exact g x 1 ?_ ?_
  · change g x ≠ none
    simp [h]
  · change (g x).bind g = none
    rw [h]
    exact h'

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma left_e (B C : CrystalGraph 2) (x : B.Vertex) (y : C.Vertex)
    (hy : C.e 1 y = none) :
    (tensor B C).e 1 (x, y) = (B.e 1 x).map (fun a => (a, y)) := by
  simp [tensor, string_zero (C.e 1) y hy]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma hit_left (B C : CrystalGraph 2) (x x' : B.Vertex) (y : C.Vertex)
    (hx : B.e 1 x = some x') (hy : C.e 1 y = none) :
    (tensor B C).e 1 (x, y) = some (x', y) := by
  rw [left_e B C x y hy, hx] <;> rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma hit_right (B C : CrystalGraph 2) (x : B.Vertex) (y y' : C.Vertex)
    (hx : B.f 1 x = none) (hy : C.e 1 y = some y') (hy' : C.e 1 y' = none) :
    (tensor B C).e 1 (x, y) = some (x, y') := by
  simp [tensor, string_zero (B.f 1) x hx, string_one (C.e 1) y y' hy hy', hy]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def HasTwo (B : CrystalGraph 2) : Prop :=
  ∃ x y z : B.Vertex, B.e 1 x = some y ∧ B.e 1 y = some z

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma chain_three : HasTwo (rectProd [(1, 3)]) := by
  let R := rectangle 2 1 3
  let x : R.Vertex := cutRow 3 0
  let y := (R.e 1 x).getD x
  let z := (R.e 1 y).getD x
  have hx : R.e 1 x = some y := by rfl
  have hy : R.e 1 y = some z := by rfl
  change HasTwo (tensor R (unitCrystal 2))
  exact ⟨(x, ()), (y, ()), (z, ()),
    hit_left R (unitCrystal 2) x y () hx rfl,
    hit_left R (unitCrystal 2) y z () hy rfl⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma chain_pair : HasTwo (rectProd [(1, 1), (1, 1)]) := by
  let R := rectangle 2 1 1
  let C := tensor R (unitCrystal 2)
  let x : R.Vertex := cutRow 1 0
  let y := (R.e 1 x).getD x
  have hx : R.e 1 x = some y := by rfl
  have hy : R.e 1 y = none := by rfl
  have hf : R.f 1 x = none := by rfl
  let a : C.Vertex := (x, ())
  let b : C.Vertex := (y, ())
  have ha : C.e 1 a = some b :=
    hit_left R (unitCrystal 2) x y () hx rfl
  have hb : C.e 1 b = none := by
    change (tensor R (unitCrystal 2)).e 1 (y, ()) = none
    rw [left_e R (unitCrystal 2) y () rfl, hy] <;> rfl
  change HasTwo (tensor R C)
  exact ⟨(x, a), (x, b), (y, b),
    hit_right R C x a b hf ha hb, hit_left R C x y b hx hb⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma no_two (C : CrystalGraph 2) (h : Isomorphic loopB C) : ¬ HasTwo C := by
  obtain ⟨g, hg⟩ := h
  rintro ⟨x, y, z, hx, hy⟩
  obtain ⟨b, hb⟩ := g.surjective x
  subst x
  have hu := (hg 1 b).1
  rw [hx] at hu
  cases he : loopB.e 1 b with
  | none => simp [he] at hu
  | some c =>
    rw [he] at hu
    have gy : g c = y := Option.some.inj hu
    subst y
    have hn : loopB.e 1 c = none := by
      have h0 : (loopB.e 1 b).bind (loopB.e 1) = none := e_twice 1 b
      rw [he] at h0
      exact h0
    have hv := (hg 1 c).1
    rw [hy, hn] at hv
    simp at hv

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma no_rect4 (L : List (ℕ × ℕ)) (hl : legal L) :
    ¬ Isomorphic loopB (rectProd L) := by
  intro hi
  have hc : Nat.card (rectProd L).Vertex = 4 := by
    obtain ⟨g, _⟩ := hi
    exact (Nat.card_congr g.symm).trans (Nat.card_fin 4)
  apply no_two (rectProd L) hi
  rcases shapes_four L hl hc with rfl | rfl
  · exact chain_three
  · exact chain_pair

end

end OMA.S_mo_398173.FourCycle

open OMA.S_mo_398173.FourCycle

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398173.main) := by
  intro h
  obtain ⟨L, hl, hi⟩ := h 2 (by decide) loopB basis4 connected4
  exact no_rect4 L hl hi
