import OMAStatements.S_mo_247309

namespace MO247309Proof

open OMA.S_mo_247309

/-! ### Helper for constructing OrderIso from a strictly monotone surjection -/

private noncomputable def q0 {α β : Type} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : StrictMono f) (hsurj : Function.Surjective f) : α ≃o β where
  toEquiv := Equiv.ofBijective f ⟨hf.injective, hsurj⟩
  map_rel_iff' := by
    intro a b
    exact hf.le_iff_le

private lemma q1 {ι : Type} {α : ι → Type} [LinearOrder ι]
    [∀ i, LinearOrder (α i)] {i j : ι} {a : α i} {b : α j}
    (h : toLex (⟨i, a⟩ : Σ k, α k) < toLex ⟨j, b⟩) :
    i < j ∨ ∃ hij : i = j, hij ▸ a < b := by
  cases h with
  | left _ _ hij => exact Or.inl hij
  | right _ _ hab => exact Or.inr ⟨rfl, hab⟩

private lemma q2 {ι : Type} {α : ι → Type} [LinearOrder ι]
    [∀ i, LinearOrder (α i)] {i j : ι} (a : α i) (b : α j) (h : i < j) :
    toLex (⟨i, a⟩ : Σ k, α k) < toLex ⟨j, b⟩ :=
  Sigma.Lex.left a b h

private lemma q3 {ι : Type} {α : ι → Type} [LinearOrder ι]
    [∀ i, LinearOrder (α i)] {i : ι} {a b : α i} (h : a < b) :
    toLex (⟨i, a⟩ : Σ k, α k) < toLex ⟨i, b⟩ :=
  Sigma.Lex.right a b h

/-! ### Closure properties of InS -/

private lemma q4 {α β : Type} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (h : InS β) : InS α := by
  rcases h with ⟨γ, inst, hgen, ⟨e'⟩⟩
  exact ⟨γ, inst, hgen, ⟨e.trans e'⟩⟩

private lemma q5 : InS Unit :=
  ⟨Unit, inferInstance, Generated.unit, ⟨OrderIso.refl Unit⟩⟩

private lemma q6 {α : Type} [LinearOrder α] (h : InS α) : InS αᵒᵈ := by
  rcases h with ⟨β, inst, hgen, ⟨e⟩⟩
  let _ : LinearOrder β := inst
  refine ⟨βᵒᵈ, inferInstance, Generated.dual hgen, ⟨?_⟩⟩
  exact
    { toFun := fun x => OrderDual.toDual (e (OrderDual.ofDual x))
      invFun := fun y => OrderDual.toDual (e.symm (OrderDual.ofDual y))
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      map_rel_iff' := fun {a b} => by
        change e (OrderDual.ofDual b) ≤ e (OrderDual.ofDual a) ↔
          OrderDual.ofDual b ≤ OrderDual.ofDual a
        exact e.map_rel_iff }

private lemma q7 {α β : Type} [LinearOrder α] [LinearOrder β]
    (hα : InS α) (hβ : InS β) : InS (α ⊕ₗ β) := by
  rcases hα with ⟨α', instα, hgenα, ⟨eα⟩⟩
  rcases hβ with ⟨β', instβ, hgenβ, ⟨eβ⟩⟩
  let _ : LinearOrder α' := instα
  let _ : LinearOrder β' := instβ
  refine ⟨α' ⊕ₗ β', inferInstance, Generated.sum hgenα hgenβ, ⟨?_⟩⟩
  refine q0
    (fun x => toLex (Sum.map eα eβ (ofLex x))) ?_ ?_
  · intro x y hxy
    obtain ⟨x, rfl⟩ := toLex.surjective x
    obtain ⟨y, rfl⟩ := toLex.surjective y
    cases x with
    | inl a =>
      cases y with
      | inl a' =>
        exact Sum.Lex.inl_lt_inl_iff.mpr (eα.strictMono (Sum.Lex.inl_lt_inl_iff.mp hxy))
      | inr b' =>
        exact Sum.Lex.inl_lt_inr (eα a) (eβ b')
    | inr b =>
      cases y with
      | inl a' =>
        exact absurd hxy (not_lt_of_gt (Sum.Lex.inl_lt_inr a' b))
      | inr b' =>
        exact Sum.Lex.inr_lt_inr_iff.mpr (eβ.strictMono (Sum.Lex.inr_lt_inr_iff.mp hxy))
  · intro y
    obtain ⟨y, rfl⟩ := toLex.surjective y
    cases y with
    | inl a' => exact ⟨toLex (Sum.inl (eα.symm a')), by simp⟩
    | inr b' => exact ⟨toLex (Sum.inr (eβ.symm b')), by simp⟩

private lemma q8 {α : ℕ → Type} [∀ n, LinearOrder (α n)]
    (h : ∀ n, InS (α n)) : InS (Σₗ (n : ℕ), α n) := by
  let β : ℕ → Type := fun n => (h n).choose
  let inst : ∀ n, LinearOrder (β n) := fun n => (h n).choose_spec.choose
  let _ : ∀ n, LinearOrder (β n) := inst
  have hgen : ∀ n, Generated (β n) (inst n) := fun n => (h n).choose_spec.choose_spec.1
  let e : ∀ n, α n ≃o β n := fun n => Classical.choice (h n).choose_spec.choose_spec.2
  refine ⟨Σₗ (n : ℕ), β n, inferInstance, Generated.omegaSum hgen, ⟨?_⟩⟩
  refine q0
    (fun x => toLex ⟨(ofLex x).1, e (ofLex x).1 (ofLex x).2⟩) ?_ ?_
  · intro x y hxy
    obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective y
    rcases q1 hxy with hij | ⟨rfl, hab⟩
    · exact q2 _ _ hij
    · exact q3 ((e i).strictMono hab)
  · intro y
    obtain ⟨⟨n, b⟩, rfl⟩ := toLex.surjective y
    exact ⟨toLex ⟨n, (e n).symm b⟩,
      congrArg (fun z => toLex (⟨n, z⟩ : Σ k, β k)) ((e n).apply_symm_apply b)⟩

private lemma q9 :
    ∀ (k : ℕ) (α : Fin (k + 1) → Type) [∀ i, LinearOrder (α i)],
      (∀ i, InS (α i)) → InS (Σₗ (i : Fin (k + 1)), α i)
  | 0, α, _, h => by
    have e : α 0 ≃o Σₗ (i : Fin 1), α i := by
      refine q0 (fun a => toLex ⟨0, a⟩) ?_ ?_
      · intro a b hab
        exact q3 hab
      · intro x
        obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective x
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        exact ⟨a, rfl⟩
    exact q4 e.symm (h 0)
  | k + 1, α, _, h => by
    have hrest : InS (Σₗ (i : Fin (k + 1)), α i.succ) :=
      q9 k (fun i => α i.succ) (fun i => h i.succ)
    have hsum : InS (α 0 ⊕ₗ Σₗ (i : Fin (k + 1)), α i.succ) :=
      q7 (h 0) hrest
    let f : (α 0 ⊕ₗ Σₗ (i : Fin (k + 1)), α i.succ) → Σₗ (i : Fin (k + 2)), α i :=
      fun x => match ofLex x with
        | Sum.inl a => toLex ⟨0, a⟩
        | Sum.inr y => toLex ⟨(ofLex y).1.succ, (ofLex y).2⟩
    have e : (α 0 ⊕ₗ Σₗ (i : Fin (k + 1)), α i.succ) ≃o Σₗ (i : Fin (k + 2)), α i := by
      refine q0 f ?_ ?_
      · intro x y hxy
        obtain ⟨x, rfl⟩ := toLex.surjective x
        obtain ⟨y, rfl⟩ := toLex.surjective y
        cases x with
        | inl a =>
          cases y with
          | inl a' =>
            exact q3 (Sum.Lex.inl_lt_inl_iff.mp hxy)
          | inr z =>
            obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective z
            exact q2 _ _ (Fin.succ_pos j)
        | inr z =>
          cases y with
          | inl a' =>
            exact absurd hxy (not_lt_of_gt (Sum.Lex.inl_lt_inr a' z))
          | inr z' =>
            have hlt : z < z' := Sum.Lex.inr_lt_inr_iff.mp hxy
            obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective z
            obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective z'
            rcases q1 hlt with hij | ⟨rfl, hab⟩
            · exact q2 _ _ (Fin.succ_lt_succ_iff.mpr hij)
            · exact q3 hab
      · intro y
        obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective y
        refine Fin.cases ?_ ?_ i a
        · intro a
          exact ⟨toLex (Sum.inl a), rfl⟩
        · intro j a
          exact ⟨toLex (Sum.inr (toLex ⟨j, a⟩)), rfl⟩
    exact q4 e.symm hsum

/-! ### Closure of InS under all nonempty subtypes and order embeddings -/

private lemma q10 {α : Type} {inst : LinearOrder α} (h : Generated α inst) :
    ∀ (P : α → Prop), (∃ x, P x) →
      let _ : LinearOrder α := inst
      InS { x : α // P x } := by
  induction h with
  | unit =>
    intro P ⟨x₀, hx₀⟩
    have e : { x : Unit // P x } ≃o Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨x₀, hx₀⟩
        left_inv := fun x => by ext
        right_inv := fun _ => rfl
        map_rel_iff' := fun {a b} => by simp }
    exact q4 e q5
  | @dual α instα _ ih =>
    intro P ⟨x₀, hx₀⟩
    have hsub : InS { x : α // P (OrderDual.toDual x) } :=
      ih (fun x => P (OrderDual.toDual x)) ⟨OrderDual.ofDual x₀, by simpa using hx₀⟩
    have e : { x : αᵒᵈ // P x } ≃o ({ x : α // P (OrderDual.toDual x) })ᵒᵈ :=
      { toFun := fun x => OrderDual.toDual ⟨OrderDual.ofDual x.1, by simpa using x.2⟩
        invFun := fun y => ⟨OrderDual.toDual (OrderDual.ofDual y).1, (OrderDual.ofDual y).2⟩
        left_inv := fun x => by ext; simp
        right_inv := fun _ => rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }
    exact q4 e (q6 hsub)
  | @sum α β instα instβ _ _ ihα ihβ =>
    intro P ⟨x₀, hx₀⟩
    let PL : α → Prop := fun a => P (toLex (Sum.inl a))
    let PR : β → Prop := fun b => P (toLex (Sum.inr b))
    by_cases hL : ∃ a, PL a
    · by_cases hR : ∃ b, PR b
      · have h1 := ihα PL hL
        have h2 := ihβ PR hR
        let f : ({ a : α // PL a } ⊕ₗ { b : β // PR b }) → { x : α ⊕ₗ β // P x } :=
          fun y => match ofLex y with
            | Sum.inl a => ⟨toLex (Sum.inl a.1), a.2⟩
            | Sum.inr b => ⟨toLex (Sum.inr b.1), b.2⟩
        have e : ({ a : α // PL a } ⊕ₗ { b : β // PR b }) ≃o { x : α ⊕ₗ β // P x } := by
          refine q0 f ?_ ?_
          · intro u v huv
            obtain ⟨u, rfl⟩ := toLex.surjective u
            obtain ⟨v, rfl⟩ := toLex.surjective v
            cases u with
            | inl a =>
              cases v with
              | inl a' =>
                have hlt : a < a' := Sum.Lex.inl_lt_inl_iff.mp huv
                dsimp [f]
                exact Sum.Lex.inl_lt_inl_iff.mpr hlt
              | inr b' =>
                dsimp [f]
                exact Sum.Lex.inl_lt_inr a.1 b'.1
            | inr b =>
              cases v with
              | inl a' =>
                exact absurd huv (not_lt_of_gt (Sum.Lex.inl_lt_inr a' b))
              | inr b' =>
                have hlt : b < b' := Sum.Lex.inr_lt_inr_iff.mp huv
                dsimp [f]
                exact Sum.Lex.inr_lt_inr_iff.mpr hlt
          · intro ⟨x, hx⟩
            obtain ⟨x, rfl⟩ := toLex.surjective x
            cases x with
            | inl a => exact ⟨toLex (Sum.inl ⟨a, hx⟩), rfl⟩
            | inr b => exact ⟨toLex (Sum.inr ⟨b, hx⟩), rfl⟩
        exact q4 e.symm (q7 h1 h2)
      · have h1 := ihα PL hL
        have e : { a : α // PL a } ≃o { x : α ⊕ₗ β // P x } := by
          refine q0 (fun a => ⟨toLex (Sum.inl a.1), a.2⟩) ?_ ?_
          · intro a b hab
            exact Sum.Lex.inl_lt_inl_iff.mpr hab
          · intro ⟨x, hx⟩
            obtain ⟨x, rfl⟩ := toLex.surjective x
            cases x with
            | inl a => exact ⟨⟨a, hx⟩, rfl⟩
            | inr b => exact absurd ⟨b, hx⟩ hR
        exact q4 e.symm h1
    · by_cases hR : ∃ b, PR b
      · have h2 := ihβ PR hR
        have e : { b : β // PR b } ≃o { x : α ⊕ₗ β // P x } := by
          refine q0 (fun b => ⟨toLex (Sum.inr b.1), b.2⟩) ?_ ?_
          · intro a b hab
            exact Sum.Lex.inr_lt_inr_iff.mpr hab
          · intro ⟨x, hx⟩
            obtain ⟨x, rfl⟩ := toLex.surjective x
            cases x with
            | inl a => exact absurd ⟨a, hx⟩ hL
            | inr b => exact ⟨⟨b, hx⟩, rfl⟩
        exact q4 e.symm h2
      · exfalso
        obtain ⟨x₀, rfl⟩ := toLex.surjective x₀
        cases x₀ with
        | inl a => exact hL ⟨a, hx₀⟩
        | inr b => exact hR ⟨b, hx₀⟩
  | @omegaSum α instα _ ih =>
    intro P ⟨x₀, hx₀⟩
    let K : Set ℕ := { n | ∃ a : α n, P (toLex ⟨n, a⟩) }
    have hKne : K.Nonempty := by
      obtain ⟨⟨n₀, a₀⟩, rfl⟩ := toLex.surjective x₀
      exact ⟨n₀, a₀, hx₀⟩
    by_cases hKfin : K.Finite
    · let F : Finset ℕ := hKfin.toFinset
      have hFne : F.Nonempty := by
        obtain ⟨n₀, hn₀⟩ := hKne
        exact ⟨n₀, hKfin.mem_toFinset.mpr hn₀⟩
      have hFpos : F.card ≠ 0 := (Finset.card_pos.mpr hFne).ne'
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hFpos
      let eF : Fin (m + 1) ≃o F := F.orderIsoOfFin hm
      let γ : Fin (m + 1) → Type := fun i =>
        { a : α (eF i).1 // P (toLex ⟨(eF i).1, a⟩) }
      have hγ : ∀ i, InS (γ i) := fun i => by
        have hiK : (eF i).1 ∈ K := hKfin.mem_toFinset.mp (eF i).2
        exact ih (eF i).1 (fun a => P (toLex ⟨(eF i).1, a⟩)) hiK
      have hfin : InS (Σₗ (i : Fin (m + 1)), γ i) := q9 m γ hγ
      let f : (Σₗ (i : Fin (m + 1)), γ i) → { x : Σₗ (n : ℕ), α n // P x } :=
        fun y => ⟨toLex ⟨(eF (ofLex y).1).1, (ofLex y).2.1⟩, (ofLex y).2.2⟩
      have e : (Σₗ (i : Fin (m + 1)), γ i) ≃o { x : Σₗ (n : ℕ), α n // P x } := by
        refine q0 f ?_ ?_
        · intro u v huv
          obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective u
          obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective v
          rcases q1 huv with hij | ⟨rfl, hab⟩
          · exact q2 a.1 b.1 (eF.strictMono hij)
          · exact q3 hab
        · intro ⟨x, hx⟩
          obtain ⟨⟨n, a⟩, rfl⟩ := toLex.surjective x
          have hnF : n ∈ F := hKfin.mem_toFinset.mpr ⟨a, hx⟩
          have hex : ∃ i : Fin (m + 1), (eF i).1 = n :=
            ⟨eF.symm ⟨n, hnF⟩, by simp⟩
          rcases hex with ⟨i, hi⟩
          subst hi
          exact ⟨toLex ⟨i, ⟨a, hx⟩⟩, rfl⟩
      exact q4 e.symm hfin
    · have hKinf : K.Infinite := hKfin
      let g : ℕ → ℕ := Nat.nth (· ∈ K)
      have hg_mono : StrictMono g := Nat.nth_strictMono hKinf
      have hg_mem : ∀ k, g k ∈ K := fun k => Nat.nth_mem_of_infinite hKinf k
      have hg_range : Set.range g = K := Nat.range_nth_of_infinite hKinf
      let γ : ℕ → Type := fun k => { a : α (g k) // P (toLex ⟨g k, a⟩) }
      have hγ : ∀ k, InS (γ k) := fun k =>
        ih (g k) (fun a => P (toLex ⟨g k, a⟩)) (hg_mem k)
      have hom : InS (Σₗ (k : ℕ), γ k) := q8 hγ
      let f : (Σₗ (k : ℕ), γ k) → { x : Σₗ (n : ℕ), α n // P x } :=
        fun y => ⟨toLex ⟨g (ofLex y).1, (ofLex y).2.1⟩, (ofLex y).2.2⟩
      have e : (Σₗ (k : ℕ), γ k) ≃o { x : Σₗ (n : ℕ), α n // P x } := by
        refine q0 f ?_ ?_
        · intro u v huv
          obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective u
          obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective v
          rcases q1 huv with hij | ⟨rfl, hab⟩
          · exact q2 a.1 b.1 (hg_mono hij)
          · exact q3 hab
        · intro ⟨x, hx⟩
          obtain ⟨⟨n, a⟩, rfl⟩ := toLex.surjective x
          have hnK : n ∈ K := ⟨a, hx⟩
          rw [← hg_range] at hnK
          rcases hnK with ⟨k, rfl⟩
          exact ⟨toLex ⟨k, ⟨a, hx⟩⟩, rfl⟩
      exact q4 e.symm hom

private lemma q11 {α : Type} [LinearOrder α] (h : InS α)
    (P : α → Prop) (hP : ∃ x, P x) : InS { x : α // P x } := by
  rcases h with ⟨β, inst, hgen, ⟨e⟩⟩
  let _ : LinearOrder β := inst
  obtain ⟨x₀, hx₀⟩ := hP
  have hsub : InS { y : β // P (e.symm y) } :=
    q10 hgen (fun y => P (e.symm y)) ⟨e x₀, by simpa using hx₀⟩
  have e' : { x : α // P x } ≃o { y : β // P (e.symm y) } :=
    { toFun := fun x => ⟨e x.1, by simpa using x.2⟩
      invFun := fun y => ⟨e.symm y.1, y.2⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_rel_iff' := fun {_ _} => e.map_rel_iff }
  exact q4 e' hsub

private lemma q12 {α β : Type} [LinearOrder α] [LinearOrder β]
    [Nonempty α] (f : α ↪o β) (hβ : InS β) : InS α := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hsub : InS { y : β // y ∈ Set.range f } :=
    q11 hβ (fun y => y ∈ Set.range f) ⟨f a₀, a₀, rfl⟩
  have e : α ≃o { y : β // y ∈ Set.range f } := by
    refine q0 (fun a => ⟨f a, a, rfl⟩) ?_ ?_
    · intro a b hab
      exact f.strictMono hab
    · rintro ⟨y, a, rfl⟩
      exact ⟨a, rfl⟩
  exact q4 e hsub

private lemma q13 {α : Type} [LinearOrder α] {P Q : α → Prop}
    (hPQ : ∀ x, P x ↔ Q x) (h : InS { x : α // P x }) : InS { x : α // Q x } :=
  q4
    { toFun := fun x => ⟨x.1, (hPQ x.1).mpr x.2⟩
      invFun := fun x => ⟨x.1, (hPQ x.1).mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {_ _} => Iff.rfl } h

private lemma q14 {α : Type} [LinearOrder α] {P Q : α → Prop}
    (hPQ : ∀ x, P x → Q x) (hP : ∃ x, P x) (h : InS { x : α // Q x }) :
    InS { x : α // P x } := by
  obtain ⟨x₀, hx₀⟩ := hP
  have : Nonempty { x : α // P x } := ⟨⟨x₀, hx₀⟩⟩
  let f : { x : α // P x } → { x : α // Q x } := fun x => ⟨x.1, hPQ x.1 x.2⟩
  exact q12 (OrderEmbedding.ofStrictMono f fun _ _ hlt => hlt) h

/-! ### Direction 1: InS L -> Countable L /\ Nonempty L /\ IsScattered L -/

private def q15 (q : ℚ) : ℚ := q / (1 + |q|)

private lemma q16 (q : ℚ) : -1 < q15 q ∧ q15 q < 1 := by
  have hpos : (0 : ℚ) < 1 + |q| := by
    have : (0 : ℚ) ≤ |q| := abs_nonneg q
    linarith
  unfold q15
  constructor
  · rw [lt_div_iff₀ hpos]
    have : -|q| ≤ q := neg_abs_le q
    linarith
  · rw [div_lt_iff₀ hpos]
    have : q ≤ |q| := le_abs_self q
    linarith

private lemma q17 : StrictMono q15 := by
  intro p q hpq
  unfold q15
  have hp : (0 : ℚ) < 1 + |p| := by have := abs_nonneg p; linarith
  have hq : (0 : ℚ) < 1 + |q| := by have := abs_nonneg q; linarith
  rw [div_lt_div_iff₀ hp hq]
  by_cases hp0 : 0 ≤ p
  · have hq0 : 0 ≤ q := le_trans hp0 hpq.le
    rw [abs_of_nonneg hp0, abs_of_nonneg hq0]
    linarith
  · push Not at hp0
    by_cases hq0 : 0 ≤ q
    · rw [abs_of_neg hp0, abs_of_nonneg hq0]
      nlinarith
    · push Not at hq0
      rw [abs_of_neg hp0, abs_of_neg hq0]
      linarith

private def q18 (a b : ℚ) (q : ℚ) : ℚ :=
  (a + b) / 2 + (b - a) / 2 * q15 q

private lemma q19 {a b : ℚ} (hab : a < b) :
    StrictMono (q18 a b) := by
  intro p q hpq
  unfold q18
  have hba : (0 : ℚ) < (b - a) / 2 := by linarith
  have hmul := mul_lt_mul_of_pos_left (q17 hpq) hba
  linarith

private lemma q20 {a b : ℚ} (hab : a < b) (q : ℚ) :
    a < q18 a b q ∧ q18 a b q < b := by
  unfold q18
  obtain ⟨h1, h2⟩ := q16 q
  have hba : (0 : ℚ) < (b - a) / 2 := by linarith
  constructor <;> nlinarith

private lemma q21 {α : ℕ → Type} [∀ n, LinearOrder (α n)]
    {x y : Σₗ (n : ℕ), α n} (h : x < y) : (ofLex x).1 ≤ (ofLex y).1 := by
  obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective y
  cases h with
  | left _ _ hij => exact hij.le
  | right _ _ => exact le_rfl

private lemma q22 {α : Type} {inst : LinearOrder α} (h : Generated α inst) :
    Countable α ∧ Nonempty α ∧ @IsScattered α inst := by
  induction h with
  | unit =>
    refine ⟨inferInstance, ⟨()⟩, ⟨fun f => ?_⟩⟩
    have hlt : f 0 < f 1 := f.strictMono (by norm_num)
    exact lt_irrefl _ (by rwa [Subsingleton.elim (f 0) (f 1)] at hlt)
  | @dual α instα _ ih =>
    rcases ih with ⟨hC, ⟨a₀⟩, hS⟩
    refine ⟨Countable.of_equiv α OrderDual.toDual, ⟨OrderDual.toDual a₀⟩, ⟨fun f => ?_⟩⟩
    have hmono : StrictMono (fun q : ℚ => OrderDual.ofDual (f (-q))) := by
      intro p q hpq
      have hneg : -q < -p := neg_lt_neg hpq
      exact f.strictMono hneg
    exact hS.false (OrderEmbedding.ofStrictMono _ hmono)
  | @sum α β instα instβ _ _ ihα ihβ =>
    rcases ihα with ⟨hCα, ⟨a₀⟩, hSα⟩
    rcases ihβ with ⟨hCβ, _, hSβ⟩
    refine ⟨Countable.of_equiv (α ⊕ β) toLex, ⟨toLex (Sum.inl a₀)⟩, ⟨fun f => ?_⟩⟩
    by_cases hR : ∃ q₀ : ℚ, ∃ b : β, f q₀ = toLex (Sum.inr b)
    · rcases hR with ⟨q₀, b₀, hq₀⟩
      have hgt : ∀ q : ℚ, q₀ < q → ∃ b : β, f q = toLex (Sum.inr b) := by
        intro q hq
        obtain ⟨y, hy⟩ := toLex.surjective (f q)
        cases y with
        | inl a =>
          exfalso
          have hlt : f q₀ < f q := f.strictMono hq
          rw [hq₀, ← hy] at hlt
          exact not_lt_of_gt (Sum.Lex.inl_lt_inr a b₀) hlt
        | inr b =>
          exact ⟨b, hy.symm⟩
      have hab : q₀ < q₀ + 1 := by linarith
      let g : ℚ → β := fun q => (hgt (q18 q₀ (q₀ + 1) q) (q20 hab q).1).choose
      have hg_eq : ∀ q, f (q18 q₀ (q₀ + 1) q) = toLex (Sum.inr (g q)) := fun q =>
        (hgt (q18 q₀ (q₀ + 1) q) (q20 hab q).1).choose_spec
      have hg_mono : StrictMono g := by
        intro p q hpq
        have hlt : f (q18 q₀ (q₀ + 1) p) < f (q18 q₀ (q₀ + 1) q) :=
          f.strictMono (q19 hab hpq)
        rw [hg_eq p, hg_eq q] at hlt
        exact Sum.Lex.inr_lt_inr_iff.mp hlt
      exact hSβ.false (OrderEmbedding.ofStrictMono g hg_mono)
    · have hL : ∀ q : ℚ, ∃ a : α, f q = toLex (Sum.inl a) := by
        intro q
        obtain ⟨y, hy⟩ := toLex.surjective (f q)
        cases y with
        | inl a => exact ⟨a, hy.symm⟩
        | inr b => exact absurd ⟨q, b, hy.symm⟩ hR
      let g : ℚ → α := fun q => (hL q).choose
      have hg_eq : ∀ q, f q = toLex (Sum.inl (g q)) := fun q => (hL q).choose_spec
      have hg_mono : StrictMono g := by
        intro p q hpq
        have hlt := f.strictMono hpq
        rw [hg_eq p, hg_eq q] at hlt
        exact Sum.Lex.inl_lt_inl_iff.mp hlt
      exact hSα.false (OrderEmbedding.ofStrictMono g hg_mono)
  | @omegaSum α instα _ ih =>
    have hC : ∀ n, Countable (α n) := fun n => (ih n).1
    have hS : ∀ n, IsScattered (α n) := fun n => (ih n).2.2
    obtain ⟨a₀⟩ := (ih 0).2.1
    refine ⟨Countable.of_equiv (Σ n : ℕ, α n) toLex, ⟨toLex ⟨0, a₀⟩⟩, ⟨fun f => ?_⟩⟩
    have hno_const : ∀ (k : ℕ) (a b : ℚ), a < b →
        ¬ (∀ q : ℚ, a < q → q < b → (ofLex (f q)).1 = k) := by
      intro k a b hab hconst
      let g : ℚ → α k := fun q =>
        cast (congrArg α (hconst (q18 a b q) (q20 hab q).1
          (q20 hab q).2)) (ofLex (f (q18 a b q))).2
      have hg_eq : ∀ q : ℚ, f (q18 a b q) = toLex ⟨k, g q⟩ := by
        intro q
        apply ofLex.injective
        simp only [ofLex_toLex]
        refine Sigma.ext (hconst _ (q20 hab q).1 (q20 hab q).2) ?_
        dsimp [g]
        exact (cast_heq _ _).symm
      have hg_mono : StrictMono g := by
        intro p q hpq
        have hlt : f (q18 a b p) < f (q18 a b q) :=
          f.strictMono (q19 hab hpq)
        rw [hg_eq p, hg_eq q] at hlt
        rcases q1 hlt with hkk | ⟨_, hgp⟩
        · exact absurd hkk (lt_irrefl k)
        · exact hgp
      exact (hS k).false (OrderEmbedding.ofStrictMono g hg_mono)
    have hno_le : ∀ (k : ℕ) (a b : ℚ), a < b →
        ¬ (∀ q : ℚ, a < q → q < b → (ofLex (f q)).1 ≤ k) := by
      intro k
      induction k with
      | zero =>
        intro a b hab hle
        exact hno_const 0 a b hab fun q h1 h2 => Nat.le_zero.mp (hle q h1 h2)
      | succ k ihk =>
        intro a b hab hle
        by_cases hex : ∃ q₀ : ℚ, a < q₀ ∧ q₀ < b ∧ (ofLex (f q₀)).1 = k + 1
        · rcases hex with ⟨q₀, haq, hqb, hq₀⟩
          refine hno_const (k + 1) q₀ b hqb fun q h1 h2 => ?_
          have hle1 : (ofLex (f q)).1 ≤ k + 1 := hle q (lt_trans haq h1) h2
          have hge1 : k + 1 ≤ (ofLex (f q)).1 := by
            rw [← hq₀]
            exact q21 (f.strictMono h1)
          omega
        · refine ihk a b hab fun q h1 h2 => ?_
          have hle1 := hle q h1 h2
          have hne : (ofLex (f q)).1 ≠ k + 1 := fun heq => hex ⟨q, h1, h2, heq⟩
          omega
    refine hno_le (ofLex (f 1)).1 0 1 (by norm_num) fun q _ hq1 => ?_
    exact q21 (f.strictMono hq1)

private lemma q23 (L : Type) [LinearOrder L] (h : InS L) :
    Countable L ∧ Nonempty L ∧ IsScattered L := by
  rcases h with ⟨β, inst, hgen, ⟨e⟩⟩
  let _ : LinearOrder β := inst
  obtain ⟨hC, ⟨b₀⟩, hS⟩ := q22 hgen
  refine ⟨Countable.of_equiv β e.symm.toEquiv, ⟨e.symm b₀⟩,
    ⟨fun f => hS.false (f.trans e.toOrderEmbedding)⟩⟩

/-! ### Direction 2: Hausdorff condensation (Countable /\ Nonempty /\ IsScattered -> InS) -/

private def q24 (L : Type) [LinearOrder L] (x y : L) : Prop :=
  InS { z : L // min x y ≤ z ∧ z ≤ max x y }

private lemma q25 (L : Type) [LinearOrder L] (x : L) : q24 L x x := by
  unfold q24
  have e : { z : L // min x x ≤ z ∧ z ≤ max x x } ≃o Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨x, by simp⟩
      left_inv := fun z => by
        rcases z with ⟨z, hz1, hz2⟩
        simp only [min_self, max_self] at hz1 hz2
        ext
        exact le_antisymm hz1 hz2
      right_inv := fun _ => rfl
      map_rel_iff' := fun {a b} => by
        rcases a with ⟨za, hza1, hza2⟩
        rcases b with ⟨zb, hzb1, hzb2⟩
        simp only [min_self, max_self] at hza1 hza2 hzb1 hzb2
        have ha : za = x := le_antisymm hza2 hza1
        have hb : zb = x := le_antisymm hzb2 hzb1
        simp [ha, hb] }
  exact q4 e q5

private lemma q26 {L : Type} [LinearOrder L] {x y : L} (h : q24 L x y) :
    q24 L y x :=
  q13 (fun _ => by rw [min_comm, max_comm]) h

private lemma q27 {L : Type} [LinearOrder L] {x y z : L}
    (hxz : q24 L x z) (hxy : x ≤ y) (hyz : y ≤ z) : q24 L x y := by
  have hxz' : InS { w : L // x ≤ w ∧ w ≤ z } :=
    q13
      (fun _ => by rw [min_eq_left (le_trans hxy hyz), max_eq_right (le_trans hxy hyz)]) hxz
  have hxy_sub : InS { w : L // x ≤ w ∧ w ≤ y } :=
    q14 (fun _ hw => ⟨hw.1, le_trans hw.2 hyz⟩) ⟨x, le_rfl, hxy⟩ hxz'
  exact q13 (fun _ => by rw [min_eq_left hxy, max_eq_right hxy]) hxy_sub

private lemma q28 {L : Type} [LinearOrder L] {x y z : L}
    (hxy : q24 L x y) (hyz : q24 L y z) : q24 L x z := by
  set a := min (min x y) (min y z)
  set b := max (max x y) (max y z)
  have hay : a ≤ y := le_trans (min_le_left _ _) (min_le_right x y)
  have hyb : y ≤ b := le_trans (le_max_right x y) (le_max_left _ _)
  have hleft : InS { w : L // a ≤ w ∧ w ≤ y } := by
    rcases min_cases (min x y) (min y z) with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact q14 (fun _ hw => ⟨ha ▸ hw.1, le_trans hw.2 (le_max_right x y)⟩)
        ⟨y, hay, le_rfl⟩ hxy
    · exact q14 (fun _ hw => ⟨ha ▸ hw.1, le_trans hw.2 (le_max_left y z)⟩)
        ⟨y, hay, le_rfl⟩ hyz
  have hab_inS : InS { w : L // a ≤ w ∧ w ≤ b } := by
    by_cases hgt : ∃ w : L, y < w ∧ w ≤ b
    · have hright : InS { w : L // y < w ∧ w ≤ b } := by
        rcases max_cases (max x y) (max y z) with ⟨hb, _⟩ | ⟨hb, _⟩
        · exact q14 (fun _ hw => ⟨le_trans (min_le_right x y) hw.1.le, hb ▸ hw.2⟩)
            hgt hxy
        · exact q14 (fun _ hw => ⟨le_trans (min_le_left y z) hw.1.le, hb ▸ hw.2⟩)
            hgt hyz
      let f : ({ w : L // a ≤ w ∧ w ≤ y } ⊕ₗ { w : L // y < w ∧ w ≤ b }) →
          { w : L // a ≤ w ∧ w ≤ b } :=
        fun u => match ofLex u with
          | Sum.inl w => ⟨w.1, w.2.1, le_trans w.2.2 hyb⟩
          | Sum.inr w => ⟨w.1, le_trans hay w.2.1.le, w.2.2⟩
      have e : ({ w : L // a ≤ w ∧ w ≤ y } ⊕ₗ { w : L // y < w ∧ w ≤ b }) ≃o
          { w : L // a ≤ w ∧ w ≤ b } := by
        refine q0 f ?_ ?_
        · intro u v huv
          obtain ⟨u, rfl⟩ := toLex.surjective u
          obtain ⟨v, rfl⟩ := toLex.surjective v
          cases u with
          | inl w1 =>
            cases v with
            | inl w2 =>
              have hlt : w1 < w2 := Sum.Lex.inl_lt_inl_iff.mp huv
              exact hlt
            | inr w2 =>
              show w1.1 < w2.1
              exact lt_of_le_of_lt w1.2.2 w2.2.1
          | inr w1 =>
            cases v with
            | inl w2 => exact absurd huv (not_lt_of_gt (Sum.Lex.inl_lt_inr w2 w1))
            | inr w2 =>
              have hlt : w1 < w2 := Sum.Lex.inr_lt_inr_iff.mp huv
              exact hlt
        · intro ⟨w, h1, h2⟩
          by_cases hwy : w ≤ y
          · exact ⟨toLex (Sum.inl ⟨w, h1, hwy⟩), rfl⟩
          · push Not at hwy
            exact ⟨toLex (Sum.inr ⟨w, hwy, h2⟩), rfl⟩
      exact q4 e.symm (q7 hleft hright)
    · push Not at hgt
      have e : { w : L // a ≤ w ∧ w ≤ b } ≃o { w : L // a ≤ w ∧ w ≤ y } :=
        { toFun := fun w => ⟨w.1, w.2.1, le_of_not_gt fun hlt => not_le_of_gt (hgt w.1 hlt) w.2.2⟩
          invFun := fun w => ⟨w.1, w.2.1, le_trans w.2.2 hyb⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {_ _} => Iff.rfl }
      exact q4 e hleft
  have ha_xz : a ≤ min x z := le_min
    (le_trans (min_le_left _ _) (min_le_left x y))
    (le_trans (min_le_right _ _) (min_le_right y z))
  have hxz_b : max x z ≤ b := max_le
    (le_trans (le_max_left x y) (le_max_left _ _))
    (le_trans (le_max_right y z) (le_max_right _ _))
  exact q14 (fun _ hw => ⟨le_trans ha_xz hw.1, le_trans hw.2 hxz_b⟩)
    ⟨x, min_le_left x z, le_max_left x z⟩ hab_inS

private lemma q29 {L : Type} [LinearOrder L] (x y : L) :
    q24 Lᵒᵈ (OrderDual.toDual x) (OrderDual.toDual y) ↔ q24 L x y := by
  unfold q24
  have e : { z : Lᵒᵈ // min (OrderDual.toDual x) (OrderDual.toDual y) ≤ z ∧
        z ≤ max (OrderDual.toDual x) (OrderDual.toDual y) } ≃o
      ({ z : L // min x y ≤ z ∧ z ≤ max x y })ᵒᵈ :=
    { toFun := fun z => OrderDual.toDual ⟨OrderDual.ofDual z.1,
        by
          have h1' : OrderDual.ofDual z.1 ≤ max x y := z.2.1
          have h2' : min x y ≤ OrderDual.ofDual z.1 := z.2.2
          exact ⟨h2', h1'⟩⟩
      invFun := fun z => ⟨OrderDual.toDual (OrderDual.ofDual z).1,
        (OrderDual.ofDual z).2.2, (OrderDual.ofDual z).2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {_ _} => Iff.rfl }
  constructor
  · intro h
    have hd : InS ({ z : L // min x y ≤ z ∧ z ≤ max x y })ᵒᵈᵒᵈ := q6 (q4 e.symm h)
    exact q4 (OrderIso.refl _) hd
  · intro h
    exact q4 e (q6 h)

private lemma q30 (L : Type) [LinearOrder L] [Countable L] (x₀ : L) :
    InS { y : L // q24 L x₀ y ∧ x₀ ≤ y } := by
  classical
  let R := { y : L // q24 L x₀ y ∧ x₀ ≤ y }
  have : Nonempty R := ⟨⟨x₀, q25 L x₀, le_rfl⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat R
  let u : ℕ → R := Nat.rec ⟨x₀, q25 L x₀, le_rfl⟩ (fun n prev => max prev (enum n))
  have hu_cofinal : ∀ y : R, ∃ n : ℕ, y ≤ u n := by
    intro y
    obtain ⟨n, rfl⟩ := henum y
    exact ⟨n + 1, le_max_right _ _⟩
  let I : ℕ → Type := fun n => { z : L // x₀ ≤ z ∧ z ≤ (u n).1 }
  have hI : ∀ n, InS (I n) := fun n =>
    q13 (fun _ => by rw [min_eq_left (u n).2.2, max_eq_right (u n).2.2]) (u n).2.1
  have hW : InS (Σₗ (n : ℕ), I n) := q8 hI
  let idx : R → ℕ := fun y => @Nat.find _ (Classical.decPred _) (hu_cofinal y)
  have hidx_le : ∀ y : R, y ≤ u (idx y) := fun y => @Nat.find_spec _ (Classical.decPred _) (hu_cofinal y)
  have hidx_min : ∀ y : R, ∀ n : ℕ, y ≤ u n → idx y ≤ n := fun y _ hn =>
    @Nat.find_min' _ (Classical.decPred _) (hu_cofinal y) _ hn
  let φ : R → Σₗ (n : ℕ), I n := fun y => toLex ⟨idx y, ⟨y.1, y.2.2, hidx_le y⟩⟩
  have hφ : StrictMono φ := by
    intro y₁ y₂ hy
    have hle : idx y₁ ≤ idx y₂ := hidx_min y₁ (idx y₂) (le_trans hy.le (hidx_le y₂))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact q2 _ _ hlt
    · have aux : ∀ {k₁ k₂ : ℕ} (_ : k₁ = k₂) (h1 : y₁ ≤ u k₁) (h2 : y₂ ≤ u k₂),
          toLex (⟨k₁, ⟨y₁.1, y₁.2.2, h1⟩⟩ : Σ n, I n) < toLex ⟨k₂, ⟨y₂.1, y₂.2.2, h2⟩⟩ := by
        rintro k _ rfl h1 h2
        exact q3 hy
      exact aux heq (hidx_le y₁) (hidx_le y₂)
  exact q12 (OrderEmbedding.ofStrictMono φ hφ) hW

private lemma q31 (L : Type) [LinearOrder L] [Countable L] (x₀ : L) :
    InS { y : L // q24 L x₀ y } := by
  have : Countable Lᵒᵈ := Countable.of_equiv L OrderDual.toDual
  have hge : InS { y : L // q24 L x₀ y ∧ x₀ ≤ y } := q30 L x₀
  have hle_dual : InS { y : Lᵒᵈ // q24 Lᵒᵈ (OrderDual.toDual x₀) y ∧ OrderDual.toDual x₀ ≤ y } :=
    q30 Lᵒᵈ (OrderDual.toDual x₀)
  have hle : InS { y : L // q24 L x₀ y ∧ y ≤ x₀ } := by
    have e : { y : L // q24 L x₀ y ∧ y ≤ x₀ } ≃o
        ({ y : Lᵒᵈ // q24 Lᵒᵈ (OrderDual.toDual x₀) y ∧ OrderDual.toDual x₀ ≤ y })ᵒᵈ :=
      { toFun := fun y =>
          OrderDual.toDual ⟨OrderDual.toDual y.1, (q29 x₀ y.1).mpr y.2.1, y.2.2⟩
        invFun := fun z =>
          ⟨OrderDual.ofDual (OrderDual.ofDual z).1,
           (q29 x₀ _).mp (OrderDual.ofDual z).2.1,
           (OrderDual.ofDual z).2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }
    exact q4 e (q6 hle_dual)
  by_cases hlt_ne : ∃ y : L, q24 L x₀ y ∧ y < x₀
  · have hlt : InS { y : L // q24 L x₀ y ∧ y < x₀ } :=
      q14 (fun _ hy => ⟨hy.1, hy.2.le⟩) hlt_ne hle
    let f : ({ y : L // q24 L x₀ y ∧ y < x₀ } ⊕ₗ { y : L // q24 L x₀ y ∧ x₀ ≤ y }) →
        { y : L // q24 L x₀ y } :=
      fun u => match ofLex u with
        | Sum.inl y => ⟨y.1, y.2.1⟩
        | Sum.inr y => ⟨y.1, y.2.1⟩
    have e : ({ y : L // q24 L x₀ y ∧ y < x₀ } ⊕ₗ { y : L // q24 L x₀ y ∧ x₀ ≤ y }) ≃o
        { y : L // q24 L x₀ y } := by
      refine q0 f ?_ ?_
      · intro u v huv
        obtain ⟨u, rfl⟩ := toLex.surjective u
        obtain ⟨v, rfl⟩ := toLex.surjective v
        cases u with
        | inl y1 =>
          cases v with
          | inl y2 =>
            have hlt : y1 < y2 := Sum.Lex.inl_lt_inl_iff.mp huv
            exact hlt
          | inr y2 =>
            show y1.1 < y2.1
            exact lt_of_lt_of_le y1.2.2 y2.2.2
        | inr y1 =>
          cases v with
          | inl y2 => exact absurd huv (not_lt_of_gt (Sum.Lex.inl_lt_inr y2 y1))
          | inr y2 =>
            have hlt : y1 < y2 := Sum.Lex.inr_lt_inr_iff.mp huv
            exact hlt
      · intro ⟨y, hy⟩
        by_cases h : y < x₀
        · exact ⟨toLex (Sum.inl ⟨y, hy, h⟩), rfl⟩
        · push Not at h
          exact ⟨toLex (Sum.inr ⟨y, hy, h⟩), rfl⟩
    exact q4 e.symm (q7 hlt hge)
  · push Not at hlt_ne
    have e : { y : L // q24 L x₀ y } ≃o { y : L // q24 L x₀ y ∧ x₀ ≤ y } :=
      { toFun := fun y => ⟨y.1, y.2, hlt_ne y.1 y.2⟩
        invFun := fun y => ⟨y.1, y.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }
    exact q4 e hge

private def q32 (L : Type) [LinearOrder L] : Setoid L where
  r := q24 L
  iseqv := ⟨q25 L, fun h => q26 h, fun h1 h2 => q28 h1 h2⟩

private lemma q33 {L : Type} [LinearOrder L]
    {x₁ x₂ y₁ y₂ : L} (hx : q24 L x₁ x₂) (hy : q24 L y₁ y₂)
    (hnot : ¬ q24 L x₁ y₁) (hlt : x₁ < y₁) :
    ¬ q24 L x₂ y₂ ∧ x₂ < y₂ := by
  have hnot2 : ¬ q24 L x₂ y₂ := fun h => hnot (q28 hx (q28 h (q26 hy)))
  refine ⟨hnot2, ?_⟩
  by_contra hge
  push Not at hge
  by_cases h1 : x₂ ≤ y₁
  · have hconv := q27 (q26 hy) hge h1
    exact hnot (q28 hx (q28 (q26 hconv) (q26 hy)))
  · push Not at h1
    have hconv := q27 hx hlt.le h1.le
    exact hnot hconv

private structure q34 (L : Type) [LinearOrder L] where
  val : Quotient (q32 L)

private lemma q35 (L : Type) [LinearOrder L] [Countable L] [Nonempty L]
    (hnot : ¬ InS L) : ¬ IsScattered L := by
  classical
  let mkQ : L → q34 L := fun x => ⟨Quotient.mk (q32 L) x⟩
  let ltQ : q34 L → q34 L → Prop := fun a b =>
    Quotient.lift₂ (fun x y : L => ¬ q24 L x y ∧ x < y)
      (fun x₁ y₁ x₂ y₂ hx hy => propext
        ⟨fun ⟨h1, h2⟩ => q33 hx hy h1 h2,
         fun ⟨h1, h2⟩ => q33 (q26 hx) (q26 hy) h1 h2⟩)
      a.val b.val
  let leQ : q34 L → q34 L → Prop := fun a b => ltQ a b ∨ a = b
  have hlt_irrefl : ∀ a : q34 L, ¬ ltQ a a := by
    rintro ⟨a⟩
    refine Quotient.inductionOn a fun x ⟨hnot', _⟩ => hnot' (q25 L x)
  have hlt_trans : ∀ a b c : q34 L, ltQ a b → ltQ b c → ltQ a c := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    refine Quotient.inductionOn₃ a b c fun x y z ⟨hxy, hlt1⟩ ⟨hyz, hlt2⟩ => ?_
    refine ⟨?_, lt_trans hlt1 hlt2⟩
    intro hxz
    exact hxy (q27 hxz hlt1.le hlt2.le)
  have hlt_asymm : ∀ a b : q34 L, ltQ a b → ¬ ltQ b a := fun a b h1 h2 =>
    hlt_irrefl a (hlt_trans a b a h1 h2)
  have htotal : ∀ a b : q34 L, leQ a b ∨ leQ b a := by
    rintro ⟨a⟩ ⟨b⟩
    refine Quotient.inductionOn₂ a b fun x y => ?_
    by_cases h : q24 L x y
    · exact Or.inl (Or.inr (congrArg q34.mk (Quotient.sound h)))
    · rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨fun h' => h (q26 h'), hgt⟩)
  let instQ : LinearOrder (q34 L) :=
    { le := leQ
      lt := ltQ
      le_refl := fun _ => Or.inr rfl
      le_trans := fun a b c hab hbc => by
        rcases hab with h1 | rfl
        · rcases hbc with h2 | rfl
          · exact Or.inl (hlt_trans a b c h1 h2)
          · exact Or.inl h1
        · exact hbc
      lt_iff_le_not_ge := fun a b => by
        constructor
        · intro h
          refine ⟨Or.inl h, ?_⟩
          rintro (hba | rfl)
          · exact hlt_asymm a b h hba
          · exact hlt_irrefl _ h
        · rintro ⟨h1 | rfl, h2⟩
          · exact h1
          · exact absurd (Or.inr rfl) h2
      le_antisymm := fun a b hab hba => by
        rcases hab with h1 | rfl
        · rcases hba with h2 | h2
          · exact absurd h2 (hlt_asymm a b h1)
          · exact h2.symm
        · rfl
      le_total := htotal
      toDecidableLE := Classical.decRel _ }
  let _ : LinearOrder (q34 L) := instQ
  have hQ_lt : ∀ x y : L, (mkQ x < mkQ y) ↔ (¬ q24 L x y ∧ x < y) := fun _ _ => Iff.rfl
  -- q34 L is dense
  have hQ_dense : DenselyOrdered (q34 L) := by
    constructor
    rintro ⟨a⟩ ⟨b⟩ hab
    refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) hab
    by_contra hno
    push Not at hno
    have hnot_xy : ¬ q24 L x y := ((hQ_lt x y).mp hxy).1
    have hlt_xy : x < y := ((hQ_lt x y).mp hxy).2
    have hsplit : ∀ z : L, x ≤ z → z ≤ y → q24 L x z ∨ q24 L y z := by
      intro z hxz hzy
      by_cases h1 : q24 L x z
      · exact Or.inl h1
      · by_cases h2 : q24 L y z
        · exact Or.inr h2
        · exfalso
          have hxz_lt : x < z := lt_of_le_of_ne hxz (fun h => h1 (h ▸ q25 L x))
          have hzy_lt : z < y := lt_of_le_of_ne hzy (fun h => h2 (h ▸ q25 L y))
          have hlt1 : mkQ x < mkQ z := (hQ_lt x z).mpr ⟨h1, hxz_lt⟩
          have hlt2 : mkQ z < mkQ y := (hQ_lt z y).mpr ⟨fun h => h2 (q26 h), hzy_lt⟩
          exact not_lt_of_ge (hno (mkQ z) hlt1) hlt2
    let Ax := { z : L // x ≤ z ∧ z ≤ y ∧ q24 L x z }
    let Ay := { z : L // x ≤ z ∧ z ≤ y ∧ q24 L y z }
    have hAx : InS Ax :=
      q14 (fun _ hz => hz.2.2) ⟨x, le_rfl, hlt_xy.le, q25 L x⟩
        (q31 L x)
    have hAy : InS Ay :=
      q14 (fun _ hz => hz.2.2) ⟨y, hlt_xy.le, le_rfl, q25 L y⟩
        (q31 L y)
    let g : (Ax ⊕ₗ Ay) → { z : L // x ≤ z ∧ z ≤ y } :=
      fun u => match ofLex u with
        | Sum.inl z => ⟨z.1, z.2.1, z.2.2.1⟩
        | Sum.inr z => ⟨z.1, z.2.1, z.2.2.1⟩
    have e : (Ax ⊕ₗ Ay) ≃o { z : L // x ≤ z ∧ z ≤ y } := by
      refine q0 g ?_ ?_
      · intro u v huv
        obtain ⟨u, rfl⟩ := toLex.surjective u
        obtain ⟨v, rfl⟩ := toLex.surjective v
        cases u with
        | inl z1 =>
          cases v with
          | inl z2 =>
            have h12 : z1 < z2 := Sum.Lex.inl_lt_inl_iff.mp huv
            exact h12
          | inr z2 =>
            exact (q33 z1.2.2.2 z2.2.2.2 hnot_xy hlt_xy).2
        | inr z1 =>
          cases v with
          | inl z2 => exact absurd huv (not_lt_of_gt (Sum.Lex.inl_lt_inr z2 z1))
          | inr z2 =>
            have h12 : z1 < z2 := Sum.Lex.inr_lt_inr_iff.mp huv
            exact h12
      · intro ⟨z, h1, h2⟩
        rcases hsplit z h1 h2 with hx' | hy'
        · exact ⟨toLex (Sum.inl ⟨z, h1, h2, hx'⟩), rfl⟩
        · exact ⟨toLex (Sum.inr ⟨z, h1, h2, hy'⟩), rfl⟩
    have hxy_inS : q24 L x y :=
      q13 (fun _ => by rw [min_eq_left hlt_xy.le, max_eq_right hlt_xy.le])
        (q4 e.symm (q7 hAx hAy))
    exact hnot_xy hxy_inS
  -- q34 L has at least two elements
  have hQ_pair : ∃ c₀ c₁ : q34 L, c₀ < c₁ := by
    obtain ⟨x₀⟩ := ‹Nonempty L›
    have hex : ∃ y : L, ¬ q24 L x₀ y := by
      by_contra hall
      push Not at hall
      have e : L ≃o { y : L // q24 L x₀ y } :=
        { toFun := fun y => ⟨y, hall y⟩
          invFun := fun y => y.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {_ _} => Iff.rfl }
      exact hnot (q4 e (q31 L x₀))
    obtain ⟨y, hy⟩ := hex
    rcases lt_trichotomy x₀ y with hlt | rfl | hgt
    · exact ⟨mkQ x₀, mkQ y, (hQ_lt x₀ y).mpr ⟨hy, hlt⟩⟩
    · exact absurd (q25 L x₀) hy
    · exact ⟨mkQ y, mkQ x₀, (hQ_lt y x₀).mpr ⟨fun h => hy (q26 h), hgt⟩⟩
  obtain ⟨c₀, c₁, hc₀₁⟩ := hQ_pair
  let I := { c : q34 L // c₀ < c ∧ c < c₁ }
  have hQ_count : Countable (q34 L) := by
    have : Countable (Quotient (q32 L)) := Quotient.countable
    exact Countable.of_equiv (Quotient (q32 L))
      { toFun := q34.mk, invFun := q34.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hI_count : Countable I := inferInstance
  have hI_ne : Nonempty I := by
    obtain ⟨m, hm1, hm2⟩ := hQ_dense.dense c₀ c₁ hc₀₁
    exact ⟨⟨m, hm1, hm2⟩⟩
  have hI_dense : DenselyOrdered I := by
    constructor
    rintro ⟨a, ha1, _⟩ ⟨b, _, hb2⟩ hab
    obtain ⟨m, hm1, hm2⟩ := hQ_dense.dense a b hab
    exact ⟨⟨m, lt_trans ha1 hm1, lt_trans hm2 hb2⟩, hm1, hm2⟩
  have hI_noMin : NoMinOrder I := ⟨fun ⟨a, ha1, ha2⟩ => by
    obtain ⟨m, hm1, hm2⟩ := hQ_dense.dense c₀ a ha1
    exact ⟨⟨m, hm1, lt_trans hm2 ha2⟩, hm2⟩⟩
  have hI_noMax : NoMaxOrder I := ⟨fun ⟨a, ha1, ha2⟩ => by
    obtain ⟨m, hm1, hm2⟩ := hQ_dense.dense a c₁ ha2
    exact ⟨⟨m, lt_trans ha1 hm1, hm2⟩, hm1⟩⟩
  obtain ⟨eQI⟩ := Order.iso_of_countable_dense ℚ I
  have hout_mono : StrictMono (fun q : ℚ => (eQI q).1.val.out) := by
    intro p q hpq
    have hltI : eQI p < eQI q := eQI.strictMono hpq
    have hltQ : (eQI p).1 < (eQI q).1 := hltI
    have hmk : mkQ (eQI p).1.val.out < mkQ (eQI q).1.val.out := by
      have hp : mkQ (eQI p).1.val.out = (eQI p).1 := by
        cases (eQI p).1 with | mk v => exact congrArg q34.mk (Quotient.out_eq v)
      have hq : mkQ (eQI q).1.val.out = (eQI q).1 := by
        cases (eQI q).1 with | mk v => exact congrArg q34.mk (Quotient.out_eq v)
      rw [hp, hq]
      exact hltQ
    exact ((hQ_lt _ _).mp hmk).2
  intro hScat
  exact hScat.false (OrderEmbedding.ofStrictMono _ hout_mono)

theorem main_proof :
    ∀ (L : Type) [LinearOrder L],
      InS L ↔ (Countable L ∧ Nonempty L ∧ IsScattered L) := by
  intro L _
  constructor
  · exact q23 L
  · rintro ⟨hC, hN, hS⟩
    by_contra hnot
    exact q35 L hnot hS

end MO247309Proof

theorem OMA.solution : type_of% @OMA.S_mo_247309.main := MO247309Proof.main_proof
