import OMAStatements.S_mo_368857

namespace OMA.S_mo_368857

private lemma evalPair_of_true {G : Type*} [Group G] (a b : G) :
    evalPair a b (FreeGroup.of true) = a := by
  simp [evalPair]

private lemma evalPair_of_false {G : Type*} [Group G] (a b : G) :
    evalPair a b (FreeGroup.of false) = b := by
  simp [evalPair]

private lemma evalPair_mk_nil {G : Type*} [Group G] (a b : G) :
    evalPair a b (FreeGroup.mk []) = 1 :=
  map_one (evalPair a b)

private lemma evalPair_mk_cons {G : Type*} [Group G] (a b : G)
    (i s : Bool) (rest : List (Bool × Bool)) :
    evalPair a b (FreeGroup.mk ((i, s) :: rest)) =
      (if s then (if i then a else b) else (if i then a else b)⁻¹) *
        evalPair a b (FreeGroup.mk rest) := by
  have hcons : FreeGroup.mk ((i, s) :: rest) = FreeGroup.mk [(i, s)] * FreeGroup.mk rest := rfl
  rw [hcons, map_mul]
  congr 1
  cases s
  · change evalPair a b (FreeGroup.of i)⁻¹ = (if i then a else b)⁻¹
    rw [map_inv]
    cases i <;> simp [evalPair]
  · change evalPair a b (FreeGroup.of i) = (if i then a else b)
    cases i <;> simp [evalPair]

private lemma isRelationFree_iff_injective {G : Type*} [Group G] (a b : G) :
    IsRelationFree a b ↔ Function.Injective (evalPair a b) := by
  constructor
  · intro hfree
    rw [injective_iff_map_eq_one]
    intro x hx
    by_cases hw : x.toWord = []
    · rw [← FreeGroup.mk_toWord (x := x), hw]
      rfl
    · exfalso
      apply hfree x.toWord hw FreeGroup.isReduced_toWord
      rw [FreeGroup.mk_toWord]
      exact hx
  · intro hinj w hw hred heval
    have hmk : FreeGroup.mk w = 1 := hinj (heval.trans (map_one _).symm)
    have htw : FreeGroup.toWord (FreeGroup.mk w) = [] := by
      rw [hmk]
      exact FreeGroup.toWord_one
    rw [FreeGroup.toWord_mk, hred.reduce_eq] at htw
    exact hw htw

private lemma evalPair_range {G : Type*} [Group G] (a b : G) :
    (evalPair a b).range = Subgroup.closure ({a, b} : Set G) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using FreeGroup.induction_on with
    | C1 => exact one_mem _
    | of i =>
      cases i
      · rw [evalPair_of_false]
        exact Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)
      · rw [evalPair_of_true]
        exact Subgroup.subset_closure (Set.mem_insert a _)
    | inv_of i =>
      cases i
      · rw [map_inv, evalPair_of_false]
        exact inv_mem (Subgroup.subset_closure (Set.mem_insert_of_mem a rfl))
      · rw [map_inv, evalPair_of_true]
        exact inv_mem (Subgroup.subset_closure (Set.mem_insert a _))
    | mul x y hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
  · rw [Subgroup.closure_le]
    rintro g (hg | hg)
    · rw [hg]
      exact ⟨FreeGroup.of true, evalPair_of_true a b⟩
    · rw [Set.mem_singleton_iff] at hg
      rw [hg]
      exact ⟨FreeGroup.of false, evalPair_of_false a b⟩

private lemma isRelationFree_iff_basis {G : Type*} [Group G] (a b : G) :
    IsRelationFree a b ↔
      ∃ e : FreeGroup Bool ≃* Subgroup.closure ({a, b} : Set G),
        e (FreeGroup.of true) = ⟨a, Subgroup.subset_closure (Set.mem_insert a _)⟩ ∧
        e (FreeGroup.of false) =
          ⟨b, Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)⟩ := by
  rw [isRelationFree_iff_injective]
  constructor
  · intro hinj
    let f : FreeGroup Bool →* Subgroup.closure ({a, b} : Set G) :=
      (evalPair a b).codRestrict (Subgroup.closure {a, b}) fun x => by
        rw [← evalPair_range]
        exact ⟨x, rfl⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun x y h => hinj (congrArg Subtype.val h), ?_⟩
      rintro ⟨g, hg⟩
      rw [← evalPair_range] at hg
      rcases hg with ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    refine ⟨MulEquiv.ofBijective f hbij, ?_, ?_⟩
    · ext
      exact evalPair_of_true a b
    · ext
      exact evalPair_of_false a b
  · rintro ⟨e, ht, hf⟩
    have heq : evalPair a b = (Subgroup.closure ({a, b} : Set G)).subtype.comp e.toMonoidHom := by
      apply FreeGroup.ext_hom
      intro i
      cases i
      · simp [evalPair_of_false, hf]
      · simp [evalPair_of_true, ht]
    rw [heq]
    exact Subtype.val_injective.comp e.injective

private lemma pingPong_run_split {w : List (Bool × Bool)} {i s : Bool} {rest : List (Bool × Bool)}
    (hw : w = (i, s) :: rest) (hred : FreeGroup.IsReduced w) :
    ∃ (k : ℕ) (tail : List (Bool × Bool)),
      0 < k ∧
      w = List.replicate k (i, s) ++ tail ∧
      FreeGroup.IsReduced tail ∧
      tail.length < w.length ∧
      (∀ j t u, tail = (j, t) :: u → j = !i) := by
  subst hw
  induction rest with
  | nil =>
    exact ⟨1, [], Nat.zero_lt_one, rfl, FreeGroup.isReduced_iff_reduce_eq.mpr rfl,
      Nat.zero_lt_one, fun _ _ _ h => nomatch h⟩
  | cons hd tl ih =>
    rcases hd with ⟨j, t⟩
    have hred_tl : FreeGroup.IsReduced ((j, t) :: tl) := by
      rw [FreeGroup.IsReduced] at hred ⊢
      exact hred.tail
    by_cases hji : j = i
    · subst hji
      have hts : t = s := by
        rw [FreeGroup.IsReduced] at hred
        have hrel := List.IsChain.rel hred
        cases s <;> cases t <;> simp_all
      subst hts
      obtain ⟨k, tail, hkpos, heq, hred_tail, hlen, hhead⟩ := ih hred_tl
      refine ⟨k + 1, tail, Nat.succ_pos k, ?_, hred_tail, ?_, hhead⟩
      · simp [List.replicate_succ, heq]
      · simp only [List.length_cons] at hlen ⊢
        omega
    · have hj_neg : j = !i := by
        cases i <;> cases j <;> simp_all
      refine ⟨1, (j, t) :: tl, Nat.zero_lt_one, rfl, hred_tl, ?_, ?_⟩
      · simp
      · intro j' t' u' h
        injection h with h1 _
        injection h1 with hj' _
        exact hj' ▸ hj_neg

private lemma evalPair_replicate {G : Type*} [Group G] (a b : G) (i s : Bool) (k : ℕ) :
    evalPair a b (FreeGroup.mk (List.replicate k (i, s))) =
      (if i then a else b) ^ (if s then (k : ℤ) else -(k : ℤ)) := by
  induction k with
  | zero =>
    rw [List.replicate_zero, evalPair_mk_nil]
    cases s <;> simp
  | succ k ih =>
    rw [List.replicate_succ, evalPair_mk_cons, ih]
    have h1 : (if s then (if i then a else b) else (if i then a else b)⁻¹) =
        (if i then a else b) ^ (if s then (1 : ℤ) else (-1 : ℤ)) := by
      cases s <;> cases i <;> simp
    rw [h1, ← zpow_add]
    congr 1
    cases s <;> simp [add_comm]

private lemma pingPong_step {G X : Type*} [Group G] [MulAction G X]
    (a b : G) (A B : Set X) (x₀ : X)
    (hA : ∀ n : ℤ, n ≠ 0 → (a ^ n) • x₀ ∈ A ∧ ∀ x ∈ B, (a ^ n) • x ∈ A)
    (hB : ∀ n : ℤ, n ≠ 0 → (b ^ n) • x₀ ∈ B ∧ ∀ x ∈ A, (b ^ n) • x ∈ B) :
    ∀ n : ℕ, ∀ w : List (Bool × Bool), w.length ≤ n → FreeGroup.IsReduced w →
      ∀ i s rest, w = (i, s) :: rest →
        evalPair a b (FreeGroup.mk w) • x₀ ∈ (if i then A else B) := by
  intro n
  induction n with
  | zero =>
    intro w hlen _ i s rest hw
    subst hw
    simp at hlen
  | succ n ih =>
    intro w hlen hred i s rest hw
    obtain ⟨k, tail, hkpos, hsplit, hred_tail, htail_lt, htail_hd⟩ :=
      pingPong_run_split hw hred
    have hmul : FreeGroup.mk w =
        FreeGroup.mk (List.replicate k (i, s)) * FreeGroup.mk tail := by
      rw [hsplit]
      rfl
    rw [hmul, map_mul, mul_smul, evalPair_replicate]
    set exp : ℤ := if s then (k : ℤ) else -(k : ℤ)
    have hexp : exp ≠ 0 := by
      dsimp only [exp]
      cases s <;> omega
    cases htail_eq : tail with
    | nil =>
      rw [evalPair_mk_nil, one_smul]
      cases i
      · exact (hB exp hexp).1
      · exact (hA exp hexp).1
    | cons hd tl =>
      rcases hd with ⟨j, t⟩
      have hj : j = !i := htail_hd j t tl htail_eq
      have htail_len : tail.length ≤ n := by omega
      have hmem_tail := ih tail htail_len hred_tail j t tl htail_eq
      rw [hj, htail_eq] at hmem_tail
      cases i
      · exact (hB exp hexp).2 _ hmem_tail
      · exact (hA exp hexp).2 _ hmem_tail

private lemma pingPong {G X : Type*} [Group G] [MulAction G X]
    (a b : G) (A B : Set X) (x₀ : X)
    (hxA : x₀ ∉ A) (hxB : x₀ ∉ B)
    (hA : ∀ n : ℤ, n ≠ 0 → (a ^ n) • x₀ ∈ A ∧ ∀ x ∈ B, (a ^ n) • x ∈ A)
    (hB : ∀ n : ℤ, n ≠ 0 → (b ^ n) • x₀ ∈ B ∧ ∀ x ∈ A, (b ^ n) • x ∈ B) :
    IsRelationFree a b := by
  intro w hw hred heval
  cases hw_eq : w with
  | nil => exact hw hw_eq
  | cons hd tl =>
    rcases hd with ⟨i, s⟩
    have hmem := pingPong_step a b A B x₀ hA hB w.length w le_rfl hred i s tl hw_eq
    rw [heval, one_smul] at hmem
    cases i
    · exact hxB hmem
    · exact hxA hmem

-- Part 4 helpers: C₂ ∗ C₂ ≅ D_∞
private abbrev C2 := Multiplicative (ZMod 2)
private abbrev C3 := Multiplicative (ZMod 3)

private lemma c2_cases (u : C2) : u = 1 ∨ u = Multiplicative.ofAdd (1 : ZMod 2) := by
  change (Multiplicative.toAdd u : Fin 2) = 0 ∨ (Multiplicative.toAdd u : Fin 2) = 1
  match h : (Multiplicative.toAdd u : Fin 2) with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl

private lemma c2_mul_self (u : C2) : u * u = 1 := by
  rcases c2_cases u with rfl | rfl
  · exact mul_one 1
  · change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd (0 : ZMod 2)
    rfl

private lemma conj_zpow_eq {G : Type*} [Group G] (g x : G) (k : ℤ) :
    x * g ^ k * x⁻¹ = (x * g * x⁻¹) ^ k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, zpow_add, zpow_one, ← ih]
    calc
      x * (g ^ (n : ℤ) * g) * x⁻¹ = x * g ^ (n : ℤ) * (x⁻¹ * x) * g * x⁻¹ := by
        simp only [inv_mul_cancel, mul_one, mul_assoc]
      _ = x * g ^ (n : ℤ) * x⁻¹ * (x * g * x⁻¹) := by
        simp only [mul_assoc]
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one, ← ih]
    have hinv : (x * g * x⁻¹)⁻¹ = x * g⁻¹ * x⁻¹ := by
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [hinv]
    calc
      x * (g ^ (-(n : ℤ)) * g⁻¹) * x⁻¹ = x * g ^ (-(n : ℤ)) * (x⁻¹ * x) * g⁻¹ * x⁻¹ := by
        simp only [inv_mul_cancel, mul_one, mul_assoc]
      _ = x * g ^ (-(n : ℤ)) * x⁻¹ * (x * g⁻¹ * x⁻¹) := by
        simp only [mul_assoc]

private lemma c2c2_conj_zpow (k : ℤ) :
    let x : Monoid.Coprod C2 C2 := Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2))
    let y : Monoid.Coprod C2 C2 := Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 2))
    x * (x * y) ^ k = (x * y) ^ (-k) * x := by
  intro x y
  have hx2 : x * x = 1 := by rw [← map_mul, c2_mul_self, map_one]
  have hy2 : y * y = 1 := by rw [← map_mul, c2_mul_self, map_one]
  have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx2
  have hyinv : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy2
  have hxy_inv : (x * y)⁻¹ = y * x := by
    rw [mul_inv_rev, hxinv, hyinv]
  have hstep : x * (x * y) * x = (x * y)⁻¹ := by
    rw [hxy_inv, ← mul_assoc, hx2, one_mul]
  have hconj : x * (x * y) ^ k * x = (x * y) ^ (-k) := by
    calc
      x * (x * y) ^ k * x = x * (x * y) ^ k * x⁻¹ := by rw [hxinv]
      _ = (x * (x * y) * x⁻¹) ^ k := conj_zpow_eq (x * y) x k
      _ = (x * (x * y) * x) ^ k := by rw [hxinv]
      _ = ((x * y)⁻¹) ^ k := by rw [hstep]
      _ = (x * y) ^ (-k) := by rw [inv_zpow, zpow_neg]
  calc
    x * (x * y) ^ k = (x * (x * y) ^ k * x) * x := by rw [mul_assoc, hx2, mul_one]
    _ = (x * y) ^ (-k) * x := by rw [hconj]

private lemma c2c2_normal_form (g : Monoid.Coprod C2 C2) :
    let x : Monoid.Coprod C2 C2 := Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2))
    let y : Monoid.Coprod C2 C2 := Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 2))
    ∃ k : ℤ, g = (x * y) ^ k ∨ g = (x * y) ^ k * x := by
  intro x y
  have hx2 : x * x = 1 := by rw [← map_mul, c2_mul_self, map_one]
  have hy2 : y * y = 1 := by rw [← map_mul, c2_mul_self, map_one]
  have hxy_inv : (x * y)⁻¹ = y * x := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hx2, inv_eq_of_mul_eq_one_right hy2]
  induction g using Monoid.Coprod.induction_on with
  | inl u =>
    rcases c2_cases u with rfl | rfl
    · exact ⟨0, Or.inl (by rw [map_one, zpow_zero])⟩
    · exact ⟨0, Or.inr (by rw [zpow_zero, one_mul])⟩
  | inr v =>
    rcases c2_cases v with rfl | rfl
    · exact ⟨0, Or.inl (by rw [map_one, zpow_zero])⟩
    · refine ⟨-1, Or.inr ?_⟩
      rw [zpow_neg_one, hxy_inv, mul_assoc, hx2, mul_one]
  | mul g₁ g₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, rfl | rfl⟩ <;> rcases ih₂ with ⟨k₂, rfl | rfl⟩
    · exact ⟨k₁ + k₂, Or.inl (by rw [zpow_add])⟩
    · exact ⟨k₁ + k₂, Or.inr (by rw [zpow_add, mul_assoc])⟩
    · refine ⟨k₁ - k₂, Or.inr ?_⟩
      rw [mul_assoc, c2c2_conj_zpow k₂, ← mul_assoc, ← zpow_add, sub_eq_add_neg]
    · refine ⟨k₁ - k₂, Or.inl ?_⟩
      rw [mul_assoc, ← mul_assoc x, c2c2_conj_zpow k₂, mul_assoc, hx2, mul_one,
        ← zpow_add, sub_eq_add_neg]

private lemma c2c2_sq_in_zpowers (g : Monoid.Coprod C2 C2) :
    let x : Monoid.Coprod C2 C2 := Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2))
    let y : Monoid.Coprod C2 C2 := Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 2))
    ∃ k : ℤ, g ^ 2 = (x * y) ^ k := by
  intro x y
  have hx2 : x * x = 1 := by rw [← map_mul, c2_mul_self, map_one]
  rcases c2c2_normal_form g with ⟨k, rfl | rfl⟩
  · refine ⟨k + k, ?_⟩
    rw [sq, zpow_add]
  · refine ⟨0, ?_⟩
    rw [sq, mul_assoc, ← mul_assoc x, c2c2_conj_zpow k, mul_assoc, hx2, mul_one,
      ← zpow_add, add_neg_cancel]

-- Part 5 helpers: projective action of C₂ ∗ C₃ on P2Z = (ℤ × ℤ) / {±1}
private abbrev P2Z := { p : ℤ × ℤ // 0 < p.1 ∨ (p.1 = 0 ∧ 0 ≤ p.2) }

private def canon (u v : ℤ) : P2Z :=
  if h : 0 < u ∨ (u = 0 ∧ 0 ≤ v) then ⟨(u, v), h⟩ else ⟨(-u, -v), by omega⟩

private lemma canon_val_cases (u v : ℤ) :
    (canon u v).1 = (u, v) ∨ (canon u v).1 = (-u, -v) := by
  unfold canon
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma canon_neg (u v : ℤ) : canon (-u) (-v) = canon u v := by
  unfold canon
  split_ifs <;> (apply Subtype.ext; apply Prod.ext <;> dsimp only <;> omega)

private lemma canon_self (p : P2Z) : canon p.1.1 p.1.2 = p := by
  unfold canon
  rw [dif_pos p.2]

private def iabs (z : ℤ) : ℤ := if 0 ≤ z then z else -z

private lemma iabs_nonneg (z : ℤ) : 0 ≤ iabs z := by
  unfold iabs; split_ifs <;> omega

private lemma iabs_neg (z : ℤ) : iabs (-z) = iabs z := by
  unfold iabs; split_ifs <;> omega

private lemma iabs_tri (u w : ℤ) : iabs w - iabs u ≤ iabs (u + w) := by
  unfold iabs; split_ifs <;> omega

private lemma iabs_mul_ge (n v : ℤ) (hn : n ≠ 0) : iabs v ≤ iabs (n * v) := by
  rcases le_or_gt 1 n with hpos | hneg
  · have h1 : 0 ≤ n - 1 := by omega
    by_cases hv : 0 ≤ v
    · have hprod : 0 ≤ (n - 1) * v := Int.mul_nonneg h1 hv
      have hmul : (n - 1) * v = n * v - v := by rw [Int.sub_mul, Int.one_mul]
      unfold iabs; split_ifs <;> omega
    · have hprod : 0 ≤ (n - 1) * (-v) := Int.mul_nonneg h1 (by omega)
      have hmul : (n - 1) * (-v) = -(n * v) + v := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_neg]; omega
      unfold iabs; split_ifs <;> omega
  · have h1 : 0 ≤ -n - 1 := by omega
    by_cases hv : 0 ≤ v
    · have hprod : 0 ≤ (-n - 1) * v := Int.mul_nonneg h1 hv
      have hmul : (-n - 1) * v = -(n * v) - v := by
        rw [Int.sub_mul, Int.one_mul, Int.neg_mul]
      unfold iabs; split_ifs <;> omega
    · have hprod : 0 ≤ (-n - 1) * (-v) := Int.mul_nonneg h1 (by omega)
      have hmul : (-n - 1) * (-v) = n * v + v := by
        rw [Int.sub_mul, Int.one_mul, Int.neg_mul_neg]; omega
      unfold iabs; split_ifs <;> omega

private lemma iabs_six_mul_ge (n u : ℤ) (hn : n ≠ 0) : 6 * iabs u ≤ iabs ((6 * n) * u) := by
  have h1 : iabs u ≤ iabs (n * u) := iabs_mul_ge n u hn
  have h6 : iabs ((6 * n) * u) = 6 * iabs (n * u) := by
    rw [Int.mul_assoc]
    unfold iabs
    split_ifs <;> omega
  omega

private lemma canon_iabs (u v : ℤ) :
    iabs (canon u v).1.1 = iabs u ∧ iabs (canon u v).1.2 = iabs v := by
  unfold canon
  split_ifs
  · exact ⟨rfl, rfl⟩
  · exact ⟨iabs_neg u, iabs_neg v⟩

private def actS (p : P2Z) : P2Z := canon (-p.1.2) p.1.1
private def actU (p : P2Z) : P2Z := canon (-p.1.2) (p.1.1 + p.1.2)
private def actUinv (p : P2Z) : P2Z := canon (-p.1.1 - p.1.2) p.1.1

private lemma actS_canon (u v : ℤ) : actS (canon u v) = canon (-v) u := by
  unfold actS
  rcases canon_val_cases u v with hv | hv <;> rw [hv]
  exact canon_neg (-v) u

private lemma actU_canon (u v : ℤ) : actU (canon u v) = canon (-v) (u + v) := by
  unfold actU
  rcases canon_val_cases u v with hv | hv <;> rw [hv]
  have h2 : (-u + -v : ℤ) = -(u + v) := by omega
  rw [h2]
  exact canon_neg (-v) (u + v)

private lemma actUinv_canon (u v : ℤ) : actUinv (canon u v) = canon (-u - v) u := by
  unfold actUinv
  rcases canon_val_cases u v with hv | hv <;> rw [hv]
  have h1 : (-(-u) - -v : ℤ) = -(-u - v) := by omega
  rw [h1]
  exact canon_neg (-u - v) u

private lemma actS_invol (p : P2Z) : actS (actS p) = p := by
  change actS (canon (-p.1.2) p.1.1) = p
  rw [actS_canon, canon_neg, canon_self]

private lemma actU_actUinv (p : P2Z) : actU (actUinv p) = p := by
  change actU (canon (-p.1.1 - p.1.2) p.1.1) = p
  rw [actU_canon]
  have h1 : (-p.1.1 - p.1.2 + p.1.1 : ℤ) = -p.1.2 := by omega
  rw [h1, canon_neg, canon_self]

private lemma actUinv_actU (p : P2Z) : actUinv (actU p) = p := by
  change actUinv (canon (-p.1.2) (p.1.1 + p.1.2)) = p
  rw [actUinv_canon]
  have h1 : (-(-p.1.2) - (p.1.1 + p.1.2) : ℤ) = -p.1.1 := by omega
  rw [h1, canon_neg, canon_self]

private lemma actU_cube (p : P2Z) : actU (actU p) = actUinv p := by
  change actU (canon (-p.1.2) (p.1.1 + p.1.2)) = canon (-p.1.1 - p.1.2) p.1.1
  rw [actU_canon]
  have h1 : (-(p.1.1 + p.1.2) : ℤ) = -p.1.1 - p.1.2 := by omega
  have h2 : (-p.1.2 + (p.1.1 + p.1.2) : ℤ) = p.1.1 := by omega
  rw [h1, h2]

private structure P2ZPerm where
  toFun : P2Z → P2Z
  invFun : P2Z → P2Z
  left_inv : ∀ p, invFun (toFun p) = p
  right_inv : ∀ p, toFun (invFun p) = p

private lemma P2ZPerm.ext {f g : P2ZPerm} (h : ∀ p, f.toFun p = g.toFun p) : f = g := by
  cases f with | mk tf inf li ri =>
  cases g with | mk tg ing lj rj =>
  have hfun : tf = tg := funext h
  subst hfun
  have hinv : inf = ing := funext fun p => by
    calc
      inf p = inf (tf (ing p)) := by rw [rj p]
      _ = ing p := li (ing p)
  subst hinv
  rfl

private instance : Group P2ZPerm where
  one := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  mul f g := ⟨fun p => f.toFun (g.toFun p), fun p => g.invFun (f.invFun p),
    fun p => by simp [f.left_inv, g.left_inv],
    fun p => by simp [f.right_inv, g.right_inv]⟩
  inv f := ⟨f.invFun, f.toFun, f.right_inv, f.left_inv⟩
  mul_assoc _ _ _ := P2ZPerm.ext fun _ => rfl
  one_mul _ := P2ZPerm.ext fun _ => rfl
  mul_one _ := P2ZPerm.ext fun _ => rfl
  inv_mul_cancel f := P2ZPerm.ext fun p => f.left_inv p

private def permS : P2ZPerm := ⟨actS, actS, actS_invol, actS_invol⟩
private def permU : P2ZPerm := ⟨actU, actUinv, actUinv_actU, actU_actUinv⟩

private def homC2 : C2 →* P2ZPerm where
  toFun u := if Multiplicative.toAdd u = 0 then 1 else permS
  map_one' := rfl
  map_mul' u v := by
    rcases c2_cases u with rfl | rfl <;> rcases c2_cases v with rfl | rfl
    · rfl
    · change permS = 1 * permS; simp
    · change permS = permS * 1; simp
    · have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
        c2_mul_self _
      rw [h11]
      exact P2ZPerm.ext fun p => (actS_invol p).symm

private lemma c3_cases (u : C3) :
    u = 1 ∨ u = Multiplicative.ofAdd (1 : ZMod 3) ∨ u = Multiplicative.ofAdd (2 : ZMod 3) := by
  change (Multiplicative.toAdd u : Fin 3) = 0 ∨
    (Multiplicative.toAdd u : Fin 3) = 1 ∨ (Multiplicative.toAdd u : Fin 3) = 2
  match h : (Multiplicative.toAdd u : Fin 3) with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; left; rfl
  | ⟨2, _⟩ => right; right; rfl

private def homC3 : C3 →* P2ZPerm where
  toFun u :=
    if Multiplicative.toAdd u = 0 then 1
    else if Multiplicative.toAdd u = 1 then permU
    else permU⁻¹
  map_one' := rfl
  map_mul' u v := by
    have hUU : permU * permU = permU⁻¹ := P2ZPerm.ext fun p => actU_cube p
    have hUinvUinv : permU⁻¹ * permU⁻¹ = permU := P2ZPerm.ext fun p => by
      change actUinv (actUinv p) = actU p
      rw [← actU_cube p, actUinv_actU]
    rcases c3_cases u with rfl | rfl | rfl <;> rcases c3_cases v with rfl | rfl | rfl
    · rfl
    · change permU = 1 * permU; simp
    · change permU⁻¹ = 1 * permU⁻¹; simp
    · change permU = permU * 1; simp
    · exact hUU.symm
    · change (1 : P2ZPerm) = permU * permU⁻¹; simp
    · change permU⁻¹ = permU⁻¹ * 1; simp
    · change (1 : P2ZPerm) = permU⁻¹ * permU; simp
    · exact hUinvUinv.symm

private def rhoC2C3 : Monoid.Coprod C2 C3 →* P2ZPerm :=
  Monoid.Coprod.lift homC2 homC3

private lemma rho_a_zpow (n : ℤ) (p : P2Z) :
    let x : Monoid.Coprod C2 C3 := Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2))
    let y : Monoid.Coprod C2 C3 := Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3))
    (rhoC2C3 ((x * y) ^ n)).toFun p = canon (p.1.1 + n * p.1.2) p.1.2 := by
  intro x y
  have h1 : ∀ q : P2Z, (rhoC2C3 (x * y)).toFun q = canon (q.1.1 + q.1.2) q.1.2 := by
    intro q
    change actS (actU q) = canon (q.1.1 + q.1.2) q.1.2
    change actS (canon (-q.1.2) (q.1.1 + q.1.2)) = _
    rw [actS_canon]
    exact canon_neg (q.1.1 + q.1.2) q.1.2
  have hneg1 : ∀ q : P2Z, (rhoC2C3 (x * y)⁻¹).toFun q = canon (q.1.1 - q.1.2) q.1.2 := by
    intro q
    have hinv : (rhoC2C3 (x * y)).toFun ((rhoC2C3 (x * y)⁻¹).toFun q) = q := by
      rw [map_inv]
      exact (rhoC2C3 (x * y)).right_inv q
    have htarget : (rhoC2C3 (x * y)).toFun (canon (q.1.1 - q.1.2) q.1.2) = q := by
      rw [h1]
      rcases canon_val_cases (q.1.1 - q.1.2) q.1.2 with hv | hv <;> rw [hv]
      · have ha : q.1.1 - q.1.2 + q.1.2 = q.1.1 := by omega
        rw [ha, canon_self]
      · have ha : -(q.1.1 - q.1.2) + -q.1.2 = -q.1.1 := by omega
        rw [ha, canon_neg, canon_self]
    have hEq := hinv.trans htarget.symm
    calc
      (rhoC2C3 (x * y)⁻¹).toFun q =
          (rhoC2C3 (x * y)).invFun ((rhoC2C3 (x * y)).toFun ((rhoC2C3 (x * y)⁻¹).toFun q)) :=
        ((rhoC2C3 (x * y)).left_inv _).symm
      _ = (rhoC2C3 (x * y)).invFun ((rhoC2C3 (x * y)).toFun (canon (q.1.1 - q.1.2) q.1.2)) :=
        congrArg _ hEq
      _ = canon (q.1.1 - q.1.2) q.1.2 := (rhoC2C3 (x * y)).left_inv _
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, map_one, zero_mul, add_zero]
    exact (canon_self p).symm
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, map_mul]
    change (rhoC2C3 (x * y)).toFun ((rhoC2C3 ((x * y) ^ (k : ℤ))).toFun p) = _
    rw [ih, h1]
    rcases canon_val_cases (p.1.1 + k * p.1.2) p.1.2 with hval | hval <;> rw [hval]
    · have ha : p.1.1 + k * p.1.2 + p.1.2 = p.1.1 + (1 + k) * p.1.2 := by
        rw [add_mul, one_mul]; omega
      rw [ha]
    · have ha : -(p.1.1 + k * p.1.2) + -p.1.2 = -(p.1.1 + (1 + k) * p.1.2) := by
        rw [add_mul, one_mul]; omega
      rw [ha, canon_neg]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, map_mul]
    change (rhoC2C3 (x * y)⁻¹).toFun ((rhoC2C3 ((x * y) ^ (-(k : ℤ)))).toFun p) = _
    rw [ih, hneg1]
    rcases canon_val_cases (p.1.1 + -(k : ℤ) * p.1.2) p.1.2 with hval | hval <;> rw [hval]
    · have ha : p.1.1 + -(k : ℤ) * p.1.2 - p.1.2 = p.1.1 + (-1 + -(k : ℤ)) * p.1.2 := by
        rw [add_mul, neg_one_mul]; omega
      rw [ha]
    · have ha : -(p.1.1 + -(k : ℤ) * p.1.2) - -p.1.2 = -(p.1.1 + (-1 + -(k : ℤ)) * p.1.2) := by
        rw [add_mul, neg_one_mul]; omega
      rw [ha, canon_neg]

private lemma rho_b_zpow (n : ℤ) (p : P2Z) :
    let x : Monoid.Coprod C2 C3 := Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2))
    let y : Monoid.Coprod C2 C3 := Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3))
    (rhoC2C3 ((x * y⁻¹) ^ n)).toFun p = canon p.1.1 (p.1.2 + n * p.1.1) := by
  intro x y
  have h1 : ∀ q : P2Z, (rhoC2C3 (x * y⁻¹)).toFun q = canon q.1.1 (q.1.2 + q.1.1) := by
    intro q
    change actS (actUinv q) = canon q.1.1 (q.1.2 + q.1.1)
    change actS (canon (-q.1.1 - q.1.2) q.1.1) = _
    rw [actS_canon]
    have ha : (-q.1.1 - q.1.2 : ℤ) = -(q.1.2 + q.1.1) := by omega
    rw [ha, canon_neg]
  have hneg1 : ∀ q : P2Z, (rhoC2C3 (x * y⁻¹)⁻¹).toFun q = canon q.1.1 (q.1.2 - q.1.1) := by
    intro q
    have hinv : (rhoC2C3 (x * y⁻¹)).toFun ((rhoC2C3 (x * y⁻¹)⁻¹).toFun q) = q := by
      rw [map_inv]
      exact (rhoC2C3 (x * y⁻¹)).right_inv q
    have htarget : (rhoC2C3 (x * y⁻¹)).toFun (canon q.1.1 (q.1.2 - q.1.1)) = q := by
      rw [h1]
      rcases canon_val_cases q.1.1 (q.1.2 - q.1.1) with hv | hv <;> rw [hv]
      · have ha : q.1.2 - q.1.1 + q.1.1 = q.1.2 := by omega
        rw [ha, canon_self]
      · have ha : -(q.1.2 - q.1.1) + -q.1.1 = -q.1.2 := by omega
        rw [ha, canon_neg, canon_self]
    have hEq := hinv.trans htarget.symm
    calc
      (rhoC2C3 (x * y⁻¹)⁻¹).toFun q =
          (rhoC2C3 (x * y⁻¹)).invFun ((rhoC2C3 (x * y⁻¹)).toFun ((rhoC2C3 (x * y⁻¹)⁻¹).toFun q)) :=
        ((rhoC2C3 (x * y⁻¹)).left_inv _).symm
      _ = (rhoC2C3 (x * y⁻¹)).invFun ((rhoC2C3 (x * y⁻¹)).toFun (canon q.1.1 (q.1.2 - q.1.1))) :=
        congrArg _ hEq
      _ = canon q.1.1 (q.1.2 - q.1.1) := (rhoC2C3 (x * y⁻¹)).left_inv _
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, map_one, zero_mul, add_zero]
    exact (canon_self p).symm
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, map_mul]
    change (rhoC2C3 (x * y⁻¹)).toFun ((rhoC2C3 ((x * y⁻¹) ^ (k : ℤ))).toFun p) = _
    rw [ih, h1]
    rcases canon_val_cases p.1.1 (p.1.2 + k * p.1.1) with hval | hval <;> rw [hval]
    · have ha : p.1.2 + k * p.1.1 + p.1.1 = p.1.2 + (1 + k) * p.1.1 := by
        rw [add_mul, one_mul]; omega
      rw [ha]
    · have ha : -(p.1.2 + k * p.1.1) + -p.1.1 = -(p.1.2 + (1 + k) * p.1.1) := by
        rw [add_mul, one_mul]; omega
      rw [ha, canon_neg]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, map_mul]
    change (rhoC2C3 (x * y⁻¹)⁻¹).toFun ((rhoC2C3 ((x * y⁻¹) ^ (-(k : ℤ)))).toFun p) = _
    rw [ih, hneg1]
    rcases canon_val_cases p.1.1 (p.1.2 + -(k : ℤ) * p.1.1) with hval | hval <;> rw [hval]
    · have ha : p.1.2 + -(k : ℤ) * p.1.1 - p.1.1 = p.1.2 + (-1 + -(k : ℤ)) * p.1.1 := by
        rw [add_mul, neg_one_mul]; omega
      rw [ha]
    · have ha : -(p.1.2 + -(k : ℤ) * p.1.1) - -p.1.1 = -(p.1.2 + (-1 + -(k : ℤ)) * p.1.1) := by
        rw [add_mul, neg_one_mul]; omega
      rw [ha, canon_neg]

private instance : MulAction (Monoid.Coprod C2 C3) P2Z where
  smul g p := (rhoC2C3 g).toFun p
  one_smul _ := rfl
  mul_smul g h p := by
    change (rhoC2C3 (g * h)).toFun p = (rhoC2C3 g).toFun ((rhoC2C3 h).toFun p)
    rw [map_mul]
    rfl

end OMA.S_mo_368857

open OMA.S_mo_368857 in
theorem OMA.solution : type_of% @OMA.S_mo_368857.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Characterizations of relation-free pairs.
    intro G _ a b
    exact ⟨isRelationFree_iff_injective a b, isRelationFree_iff_basis a b⟩
  · -- (2) Infinite order, non-commutativity, and ⟨a ^ n, b⟩ ⊊ ⟨a, b⟩.
    intro G _ a b hfree
    have hinj : Function.Injective (evalPair a b) :=
      (isRelationFree_iff_injective a b).mp hfree
    refine ⟨?_, ?_, ?_⟩
    · intro n hn
      constructor
      · intro han
        have h1 : (FreeGroup.of true) ^ n = 1 := by
          apply hinj
          rw [map_pow, evalPair_of_true, han, map_one]
        let degA : FreeGroup Bool →* Multiplicative ℤ :=
          FreeGroup.lift (fun i : Bool => if i then Multiplicative.ofAdd (1 : ℤ) else 1)
        have hdeg := congrArg degA h1
        rw [map_pow, map_one] at hdeg
        have hval : Multiplicative.toAdd (degA (FreeGroup.of true) ^ n) = (n : ℤ) := by
          simp [degA]
        rw [hdeg] at hval
        exact hn (Int.ofNat.inj hval.symm)
      · intro hbn
        have h1 : (FreeGroup.of false) ^ n = 1 := by
          apply hinj
          rw [map_pow, evalPair_of_false, hbn, map_one]
        let degB : FreeGroup Bool →* Multiplicative ℤ :=
          FreeGroup.lift (fun i : Bool => if i then 1 else Multiplicative.ofAdd (1 : ℤ))
        have hdeg := congrArg degB h1
        rw [map_pow, map_one] at hdeg
        have hval : Multiplicative.toAdd (degB (FreeGroup.of false) ^ n) = (n : ℤ) := by
          simp [degB]
        rw [hdeg] at hval
        exact hn (Int.ofNat.inj hval.symm)
    · intro hcomm
      let w : List (Bool × Bool) :=
        [(true, true), (false, true), (true, false), (false, false)]
      have hne : w ≠ [] := by decide
      have hred : FreeGroup.IsReduced w := FreeGroup.isReduced_iff_reduce_eq.mpr rfl
      apply hfree w hne hred
      have hev : evalPair a b (FreeGroup.mk w) = a * b * a⁻¹ * b⁻¹ := by
        simp only [w, evalPair_mk_cons, evalPair_mk_nil, Bool.false_eq_true, ↓reduceIte,
          mul_one, mul_assoc]
      rw [hev, hcomm, mul_assoc b, mul_inv_cancel, mul_one, mul_inv_cancel]
    · intro n hn ha
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨e, ht, hf⟩ := (isRelationFree_iff_basis a b).mp hfree
      let φ : FreeGroup Bool →* Multiplicative (ZMod (m + 1)) :=
        FreeGroup.lift (fun i : Bool => if i then Multiplicative.ofAdd (1 : ZMod (m + 1)) else 1)
      let ψ : Subgroup.closure ({a, b} : Set G) →* Multiplicative (ZMod (m + 1)) :=
        φ.comp e.symm.toMonoidHom
      have hsub :
          Subgroup.closure ({a ^ (m + 1), b} : Set G) ≤ Subgroup.closure ({a, b} : Set G) := by
        rw [Subgroup.closure_le]
        rintro g (hg | hg)
        · rw [hg]
          exact pow_mem (Subgroup.subset_closure (Set.mem_insert a _)) (m + 1)
        · rw [Set.mem_singleton_iff] at hg
          rw [hg]
          exact Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)
      have hpsi_a : ψ ⟨a, Subgroup.subset_closure (Set.mem_insert a _)⟩ =
          Multiplicative.ofAdd (1 : ZMod (m + 1)) := by
        simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← ht,
          MulEquiv.symm_apply_apply]
        simp [φ]
      have hpsi_b : ψ ⟨b, Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)⟩ = 1 := by
        simp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hf,
          MulEquiv.symm_apply_apply]
        simp [φ]
      have htriv : ∀ g (hg : g ∈ Subgroup.closure ({a ^ (m + 1), b} : Set G)),
          ψ ⟨g, hsub hg⟩ = 1 := by
        intro g hg
        induction hg using Subgroup.closure_induction with
        | mem g hg =>
          rcases hg with rfl | rfl
          · have hpow : (⟨a ^ (m + 1), hsub (Subgroup.subset_closure (Set.mem_insert _ _))⟩ :
                Subgroup.closure ({a, b} : Set G)) =
                ⟨a, Subgroup.subset_closure (Set.mem_insert a _)⟩ ^ (m + 1) := by
              ext; rfl
            rw [hpow, map_pow, hpsi_a]
            change Multiplicative.ofAdd ((m + 1) • (1 : ZMod (m + 1))) =
              Multiplicative.ofAdd (0 : ZMod (m + 1))
            congr 1
            rw [nsmul_one]
            exact Fin.ext (Nat.mod_self (m + 1))
          · exact hpsi_b
        | one => exact map_one ψ
        | mul g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
          have : (⟨g₁ * g₂, hsub (mul_mem hg₁ hg₂)⟩ : Subgroup.closure ({a, b} : Set G)) =
              ⟨g₁, hsub hg₁⟩ * ⟨g₂, hsub hg₂⟩ := rfl
          rw [this, map_mul, ih₁, ih₂, mul_one]
        | inv g hg ih =>
          have : (⟨g⁻¹, hsub (inv_mem hg)⟩ : Subgroup.closure ({a, b} : Set G)) =
              ⟨g, hsub hg⟩⁻¹ := rfl
          rw [this, map_inv, ih, inv_one]
      have h10 : Multiplicative.ofAdd (1 : ZMod (m + 1)) = (1 : Multiplicative (ZMod (m + 1))) := by
        rw [← hpsi_a]
        exact htriv a ha
      have h10' : (1 : Fin (m + 1)) = (0 : Fin (m + 1)) := congrArg Multiplicative.toAdd h10
      have hval : (1 : Fin (m + 1)).val = (0 : Fin (m + 1)).val := congrArg Fin.val h10'
      have h1val : (1 : Fin (m + 1)).val = 1 := by change 1 % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
      have h0val : (0 : Fin (m + 1)).val = 0 := rfl
      rw [h1val, h0val] at hval
      exact Nat.one_ne_zero hval
  · -- (3) Klein's Ping-Pong Lemma.
    intro G X _ _ a b A B x₀ hxA hxB hA hB
    exact pingPong a b A B x₀ hxA hxB hA hB
  · -- (4) Obstruction in C₂ ∗ C₂.
    intro a b hfree
    obtain ⟨k, hk⟩ := c2c2_sq_in_zpowers a
    obtain ⟨l, hl⟩ := c2c2_sq_in_zpowers b
    let w : List (Bool × Bool) :=
      [(true, true), (true, true), (false, true), (false, true),
       (true, false), (true, false), (false, false), (false, false)]
    have hne : w ≠ [] := by decide
    have hred : FreeGroup.IsReduced w := FreeGroup.isReduced_iff_reduce_eq.mpr rfl
    apply hfree w hne hred
    have hev : evalPair a b (FreeGroup.mk w) =
        a ^ 2 * b ^ 2 * (a ^ 2)⁻¹ * (b ^ 2)⁻¹ := by
      simp only [w, evalPair_mk_cons, evalPair_mk_nil, Bool.false_eq_true, ↓reduceIte,
        mul_one, sq, mul_inv_rev, mul_assoc]
    rw [hev, hk, hl, ← zpow_add, ← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_add]
    have hzero : k + l + -k + -l = 0 := by omega
    rw [hzero, zpow_zero]
  · -- (5) Explicit relation-free pair in C₂ ∗ C₃.
    let x : Monoid.Coprod C2 C3 := Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2))
    let y : Monoid.Coprod C2 C3 := Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3))
    let A : Set P2Z := { p | 2 * iabs p.1.2 < 5 * iabs p.1.1 }
    let B : Set P2Z := { p | 5 * iabs p.1.1 < 2 * iabs p.1.2 }
    let x₀ : P2Z := ⟨(2, 5), by omega⟩
    have hxA : x₀ ∉ A := by
      show ¬ (2 * iabs 5 < 5 * iabs 2)
      unfold iabs; omega
    have hxB : x₀ ∉ B := by
      show ¬ (5 * iabs 2 < 2 * iabs 5)
      unfold iabs; omega
    have hA : ∀ n : ℤ, n ≠ 0 →
        ((x * y) ^ n) • x₀ ∈ A ∧ ∀ p ∈ B, ((x * y) ^ n) • p ∈ A := by
      intro n hn
      constructor
      · change 2 * iabs ((rhoC2C3 ((x * y) ^ n)).toFun x₀).1.2 <
          5 * iabs ((rhoC2C3 ((x * y) ^ n)).toFun x₀).1.1
        rw [rho_a_zpow, (canon_iabs _ _).1, (canon_iabs _ _).2]
        change 2 * iabs 5 < 5 * iabs (2 + n * 5)
        unfold iabs; split_ifs <;> omega
      · intro p hp
        change 2 * iabs ((rhoC2C3 ((x * y) ^ n)).toFun p).1.2 <
          5 * iabs ((rhoC2C3 ((x * y) ^ n)).toFun p).1.1
        rw [rho_a_zpow, (canon_iabs _ _).1, (canon_iabs _ _).2]
        have hp' : 5 * iabs p.1.1 < 2 * iabs p.1.2 := hp
        have hnv : iabs p.1.2 ≤ iabs (n * p.1.2) := iabs_mul_ge n p.1.2 hn
        have htri : iabs (n * p.1.2) - iabs p.1.1 ≤ iabs (p.1.1 + n * p.1.2) :=
          iabs_tri p.1.1 (n * p.1.2)
        have hnn : 0 ≤ iabs p.1.2 := iabs_nonneg p.1.2
        omega
    have hB : ∀ n : ℤ, n ≠ 0 →
        (((x * y⁻¹) ^ 6) ^ n) • x₀ ∈ B ∧ ∀ p ∈ A, (((x * y⁻¹) ^ 6) ^ n) • p ∈ B := by
      intro n hn
      have hpow : ((x * y⁻¹) ^ 6) ^ n = (x * y⁻¹) ^ (6 * n) := by
        rw [← zpow_natCast, ← zpow_mul]
        rfl
      constructor
      · change 5 * iabs ((rhoC2C3 (((x * y⁻¹) ^ 6) ^ n)).toFun x₀).1.1 <
          2 * iabs ((rhoC2C3 (((x * y⁻¹) ^ 6) ^ n)).toFun x₀).1.2
        rw [hpow, rho_b_zpow, (canon_iabs _ _).1, (canon_iabs _ _).2]
        change 5 * iabs 2 < 2 * iabs (5 + (6 * n) * 2)
        unfold iabs; split_ifs <;> omega
      · intro p hp
        change 5 * iabs ((rhoC2C3 (((x * y⁻¹) ^ 6) ^ n)).toFun p).1.1 <
          2 * iabs ((rhoC2C3 (((x * y⁻¹) ^ 6) ^ n)).toFun p).1.2
        rw [hpow, rho_b_zpow, (canon_iabs _ _).1, (canon_iabs _ _).2]
        have hp' : 2 * iabs p.1.2 < 5 * iabs p.1.1 := hp
        have hnu : 6 * iabs p.1.1 ≤ iabs ((6 * n) * p.1.1) := iabs_six_mul_ge n p.1.1 hn
        have htri : iabs ((6 * n) * p.1.1) - iabs p.1.2 ≤ iabs (p.1.2 + (6 * n) * p.1.1) :=
          iabs_tri p.1.2 ((6 * n) * p.1.1)
        have hnn : 0 ≤ iabs p.1.1 := iabs_nonneg p.1.1
        omega
    exact pingPong (x * y) ((x * y⁻¹) ^ 6) A B x₀ hxA hxB hA hB
