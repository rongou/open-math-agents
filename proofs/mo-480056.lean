import OMAStatements.S_mo_480056

namespace OMA.S_mo_480056.Proof

open OMA.S_mo_480056

/-! ## Section 1: Monotonicity, Renaming, Dualization, and Substitution -/

private lemma eval_mono {L : RelSignature} (M : RelStructure L)
    {k : ℕ} {ar : Fin k → ℕ}
    {P Q : ∀ p : Fin k, (Fin (ar p) → M.carrier) → Prop}
    (hPQ : ∀ p v, P p v → Q p v) :
    ∀ {m : ℕ} (env : Fin m → M.carrier) (φ : PosFormula L ar m),
      PosFormula.eval M P env φ → PosFormula.eval M Q env φ
  | _, _, .eq _ _, h => h
  | _, _, .neq _ _, h => h
  | _, _, .rel _ _, h => h
  | _, _, .notRel _ _, h => h
  | _, _, .posRel p _, h => hPQ p _ h
  | _, env, .and φ₁ φ₂, h =>
      ⟨eval_mono M hPQ env φ₁ h.1, eval_mono M hPQ env φ₂ h.2⟩
  | _, env, .or φ₁ φ₂, h =>
      h.elim (fun h₁ => Or.inl (eval_mono M hPQ env φ₁ h₁))
        (fun h₂ => Or.inr (eval_mono M hPQ env φ₂ h₂))
  | _, env, .all φ, h => fun a => eval_mono M hPQ (Fin.cons a env) φ (h a)
  | _, env, .ex φ, h => h.elim fun a ha => ⟨a, eval_mono M hPQ (Fin.cons a env) φ ha⟩

private lemma eval_congr {L : RelSignature} (M : RelStructure L)
    {k : ℕ} {ar : Fin k → ℕ}
    {P Q : ∀ p : Fin k, (Fin (ar p) → M.carrier) → Prop}
    (hPQ : ∀ p v, P p v ↔ Q p v) {m : ℕ} (env : Fin m → M.carrier) (φ : PosFormula L ar m) :
    PosFormula.eval M P env φ ↔ PosFormula.eval M Q env φ :=
  ⟨eval_mono M (fun p v h => (hPQ p v).mp h) env φ,
   eval_mono M (fun p v h => (hPQ p v).mpr h) env φ⟩

private def liftRen {m n : ℕ} (ρ : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.cons 0 (fun i => (ρ i).succ)

private lemma cons_comp_liftRen {A : Type} {m n : ℕ} (a : A)
    (env : Fin n → A) (ρ : Fin m → Fin n) :
    (fun i : Fin (m + 1) => (Fin.cons a env : Fin (n + 1) → A) (liftRen ρ i)) =
      Fin.cons a (fun i => env (ρ i)) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

private def renamePos {L : RelSignature} {k : ℕ} {ar : Fin k → ℕ} :
    ∀ {m n : ℕ}, (Fin m → Fin n) → PosFormula L ar m → PosFormula L ar n
  | _, _, ρ, .eq i j => .eq (ρ i) (ρ j)
  | _, _, ρ, .neq i j => .neq (ρ i) (ρ j)
  | _, _, ρ, .rel r args => .rel r (fun t => ρ (args t))
  | _, _, ρ, .notRel r args => .notRel r (fun t => ρ (args t))
  | _, _, ρ, .posRel p args => .posRel p (fun t => ρ (args t))
  | _, _, ρ, .and φ₁ φ₂ => .and (renamePos ρ φ₁) (renamePos ρ φ₂)
  | _, _, ρ, .or φ₁ φ₂ => .or (renamePos ρ φ₁) (renamePos ρ φ₂)
  | _, _, ρ, .all φ => .all (renamePos (liftRen ρ) φ)
  | _, _, ρ, .ex φ => .ex (renamePos (liftRen ρ) φ)

private lemma eval_renamePos {L : RelSignature} (M : RelStructure L)
    {k : ℕ} {ar : Fin k → ℕ}
    (P : ∀ p : Fin k, (Fin (ar p) → M.carrier) → Prop) :
    ∀ {m n : ℕ} (ρ : Fin m → Fin n) (env : Fin n → M.carrier) (φ : PosFormula L ar m),
      PosFormula.eval M P env (renamePos ρ φ) ↔ PosFormula.eval M P (fun i => env (ρ i)) φ
  | _, _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, _, .neq _ _ => Iff.rfl
  | _, _, _, _, .rel _ _ => Iff.rfl
  | _, _, _, _, .notRel _ _ => Iff.rfl
  | _, _, _, _, .posRel _ _ => Iff.rfl
  | _, _, ρ, env, .and φ₁ φ₂ =>
      and_congr (eval_renamePos M P ρ env φ₁) (eval_renamePos M P ρ env φ₂)
  | _, _, ρ, env, .or φ₁ φ₂ =>
      or_congr (eval_renamePos M P ρ env φ₁) (eval_renamePos M P ρ env φ₂)
  | _, _, ρ, env, .all φ => by
      simp only [renamePos, PosFormula.eval]
      refine forall_congr' fun a => ?_
      rw [eval_renamePos M P (liftRen ρ) (Fin.cons a env) φ, cons_comp_liftRen]
  | _, _, ρ, env, .ex φ => by
      simp only [renamePos, PosFormula.eval]
      refine exists_congr fun a => ?_
      rw [eval_renamePos M P (liftRen ρ) (Fin.cons a env) φ, cons_comp_liftRen]

/-- The WLOG-normalized formula `φ̃(x, R, S) := φ(x, R, S) ∨ ∀ z, S(z)`. -/
private def tildeFormula {L : RelSignature} (φ : PosFormula L stageArity 1) :
    PosFormula L stageArity 1 :=
  .or φ (.all (.posRel ⟨0, Nat.zero_lt_two⟩ (fun _ => 0)))

private lemma eval_tildeFormula {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) (S : Set M.carrier) (R : M.carrier → M.carrier → Prop)
    (x : M.carrier) :
    PosFormula.eval M (stageInterp S R) (fun _ => x) (tildeFormula φ) ↔
      PosFormula.eval M (stageInterp S R) (fun _ => x) φ ∨ ∀ z : M.carrier, z ∈ S := by
  simp only [tildeFormula, PosFormula.eval, stageInterp, Fin.cons_zero]

private lemma eval_tildeFormula_univ {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) (R : M.carrier → M.carrier → Prop) (x : M.carrier) :
    PosFormula.eval M (stageInterp Set.univ R) (fun _ => x) (tildeFormula φ) := by
  rw [eval_tildeFormula]
  exact Or.inr (fun _ => Set.mem_univ _)

/-- Syntactic dualization + substitution implementing
`¬ φ(ρ, {(x', y') | ¬ Q(x, y') ∧ ¬ Q(y', x')}, {y' | ¬ Q(x, y')})` as a `Q`-positive formula. -/
private def dualSubstToBin {L : RelSignature} :
    ∀ {m n : ℕ}, Fin n → (Fin m → Fin n) → PosFormula L stageArity m → PosFormula L binArity n
  | _, _, _, ρ, .eq i j => .neq (ρ i) (ρ j)
  | _, _, _, ρ, .neq i j => .eq (ρ i) (ρ j)
  | _, _, _, ρ, .rel r args => .notRel r (fun t => ρ (args t))
  | _, _, _, ρ, .notRel r args => .rel r (fun t => ρ (args t))
  | _, _, xVar, ρ, .posRel ⟨0, _⟩ args =>
      .posRel ⟨0, Nat.zero_lt_one⟩ (pairEnv xVar (ρ (args ⟨0, Nat.zero_lt_one⟩)))
  | _, _, xVar, ρ, .posRel ⟨1, _⟩ args =>
      .or
        (.posRel ⟨0, Nat.zero_lt_one⟩ (pairEnv xVar (ρ (args ⟨1, Nat.one_lt_two⟩))))
        (.posRel ⟨0, Nat.zero_lt_one⟩
          (pairEnv (ρ (args ⟨1, Nat.one_lt_two⟩)) (ρ (args ⟨0, Nat.zero_lt_two⟩))))
  | _, _, xVar, ρ, .and φ₁ φ₂ => .or (dualSubstToBin xVar ρ φ₁) (dualSubstToBin xVar ρ φ₂)
  | _, _, xVar, ρ, .or φ₁ φ₂ => .and (dualSubstToBin xVar ρ φ₁) (dualSubstToBin xVar ρ φ₂)
  | _, _, xVar, ρ, .all φ => .ex (dualSubstToBin xVar.succ (liftRen ρ) φ)
  | _, _, xVar, ρ, .ex φ => .all (dualSubstToBin xVar.succ (liftRen ρ) φ)

private lemma eval_dualSubstToBin {L : RelSignature} (M : RelStructure L)
    (Q : M.carrier → M.carrier → Prop) :
    ∀ {m n : ℕ} (xVar : Fin n) (ρ : Fin m → Fin n) (env : Fin n → M.carrier)
      (φ : PosFormula L stageArity m),
      PosFormula.eval M (binInterp Q) env (dualSubstToBin xVar ρ φ) ↔
        ¬ PosFormula.eval M
            (stageInterp {y' | ¬ Q (env xVar) y'}
              (fun x' y' => ¬ Q (env xVar) y' ∧ ¬ Q y' x'))
            (fun i => env (ρ i)) φ
  | _, _, _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, _, _, .neq _ _ => by
      simp only [dualSubstToBin, PosFormula.eval, not_not]
  | _, _, _, _, _, .rel _ _ => Iff.rfl
  | _, _, _, _, _, .notRel _ _ => by
      simp only [dualSubstToBin, PosFormula.eval, not_not]
  | _, _, _, _, _, .posRel ⟨0, _⟩ _ => by
      simp only [dualSubstToBin, PosFormula.eval, binInterp, stageInterp, pairEnv,
        Set.mem_ofPred_eq, not_not]
  | _, _, _, _, _, .posRel ⟨1, _⟩ _ => by
      simp only [dualSubstToBin, PosFormula.eval, binInterp, stageInterp, pairEnv,
        not_and_or, not_not]
  | _, _, xVar, ρ, env, .and φ₁ φ₂ => by
      simp only [dualSubstToBin, PosFormula.eval, not_and_or]
      exact or_congr (eval_dualSubstToBin M Q xVar ρ env φ₁)
        (eval_dualSubstToBin M Q xVar ρ env φ₂)
  | _, _, xVar, ρ, env, .or φ₁ φ₂ => by
      simp only [dualSubstToBin, PosFormula.eval, not_or]
      exact and_congr (eval_dualSubstToBin M Q xVar ρ env φ₁)
        (eval_dualSubstToBin M Q xVar ρ env φ₂)
  | _, _, xVar, ρ, env, .all φ => by
      simp only [dualSubstToBin, PosFormula.eval, not_forall]
      refine exists_congr fun a => ?_
      rw [eval_dualSubstToBin M Q xVar.succ (liftRen ρ) (Fin.cons a env) φ,
        cons_comp_liftRen, Fin.cons_succ]
  | _, _, xVar, ρ, env, .ex φ => by
      simp only [dualSubstToBin, PosFormula.eval, not_exists]
      refine forall_congr' fun a => ?_
      rw [eval_dualSubstToBin M Q xVar.succ (liftRen ρ) (Fin.cons a env) φ,
        cons_comp_liftRen, Fin.cons_succ]

/-- The uniform `Q`-positive formula `χ(x, y, Q)` defining strict stage comparison `x ≺ y`. -/
private def chiFormula {L : RelSignature} (φ : PosFormula L stageArity 1) :
    PosFormula L binArity 2 :=
  dualSubstToBin ⟨0, Nat.zero_lt_two⟩ (fun _ => ⟨1, Nat.one_lt_two⟩) (tildeFormula φ)

private lemma eval_chiFormula {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) (Q : M.carrier → M.carrier → Prop) (x y : M.carrier) :
    PosFormula.eval M (binInterp Q) (pairEnv x y) (chiFormula φ) ↔
      ¬ PosFormula.eval M
          (stageInterp {y' | ¬ Q x y'} (fun x' y' => ¬ Q x y' ∧ ¬ Q y' x'))
          (fun _ => y) (tildeFormula φ) := by
  exact eval_dualSubstToBin M Q ⟨0, Nat.zero_lt_two⟩ (fun _ => ⟨1, Nat.one_lt_two⟩)
    (pairEnv x y) (tildeFormula φ)

/-- Positive substitution of `χ` into a stage-referential formula. -/
private def posSubstChi {L : RelSignature} (χ : PosFormula L binArity 2) :
    ∀ {m n : ℕ}, Fin n → (Fin m → Fin n) → PosFormula L stageArity m → PosFormula L binArity n
  | _, _, _, ρ, .eq i j => .eq (ρ i) (ρ j)
  | _, _, _, ρ, .neq i j => .neq (ρ i) (ρ j)
  | _, _, _, ρ, .rel r args => .rel r (fun t => ρ (args t))
  | _, _, _, ρ, .notRel r args => .notRel r (fun t => ρ (args t))
  | _, _, yVar, ρ, .posRel ⟨0, _⟩ args =>
      renamePos (pairEnv (ρ (args ⟨0, Nat.zero_lt_one⟩)) yVar) χ
  | _, _, yVar, ρ, .posRel ⟨1, _⟩ args =>
      .and
        (renamePos (pairEnv (ρ (args ⟨1, Nat.one_lt_two⟩)) yVar) χ)
        (renamePos (pairEnv (ρ (args ⟨0, Nat.zero_lt_two⟩)) (ρ (args ⟨1, Nat.one_lt_two⟩))) χ)
  | _, _, yVar, ρ, .and φ₁ φ₂ => .and (posSubstChi χ yVar ρ φ₁) (posSubstChi χ yVar ρ φ₂)
  | _, _, yVar, ρ, .or φ₁ φ₂ => .or (posSubstChi χ yVar ρ φ₁) (posSubstChi χ yVar ρ φ₂)
  | _, _, yVar, ρ, .all φ => .all (posSubstChi χ yVar.succ (liftRen ρ) φ)
  | _, _, yVar, ρ, .ex φ => .ex (posSubstChi χ yVar.succ (liftRen ρ) φ)

private lemma comp_pairEnv {A B : Type} (f : A → B) (a b : A) :
    (fun i => f (pairEnv a b i)) = pairEnv (f a) (f b) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    rfl

private lemma eval_posSubstChi {L : RelSignature} (M : RelStructure L)
    (χ : PosFormula L binArity 2) (Q : M.carrier → M.carrier → Prop) :
    ∀ {m n : ℕ} (yVar : Fin n) (ρ : Fin m → Fin n) (env : Fin n → M.carrier)
      (φ : PosFormula L stageArity m),
      PosFormula.eval M (binInterp Q) env (posSubstChi χ yVar ρ φ) ↔
        PosFormula.eval M
          (stageInterp
            {x' | PosFormula.eval M (binInterp Q) (pairEnv x' (env yVar)) χ}
            (fun x' y' =>
              PosFormula.eval M (binInterp Q) (pairEnv y' (env yVar)) χ ∧
              PosFormula.eval M (binInterp Q) (pairEnv x' y') χ))
          (fun i => env (ρ i)) φ
  | _, _, _, _, _, .eq _ _ => Iff.rfl
  | _, _, _, _, _, .neq _ _ => Iff.rfl
  | _, _, _, _, _, .rel _ _ => Iff.rfl
  | _, _, _, _, _, .notRel _ _ => Iff.rfl
  | _, _, yVar, ρ, env, .posRel ⟨0, _⟩ args => by
      simp only [posSubstChi, eval_renamePos, comp_pairEnv, PosFormula.eval,
        stageInterp, Set.mem_ofPred_eq]
  | _, _, yVar, ρ, env, .posRel ⟨1, _⟩ args => by
      simp only [posSubstChi, PosFormula.eval, eval_renamePos, comp_pairEnv, stageInterp]
  | _, _, yVar, ρ, env, .and φ₁ φ₂ =>
      and_congr (eval_posSubstChi M χ Q yVar ρ env φ₁) (eval_posSubstChi M χ Q yVar ρ env φ₂)
  | _, _, yVar, ρ, env, .or φ₁ φ₂ =>
      or_congr (eval_posSubstChi M χ Q yVar ρ env φ₁) (eval_posSubstChi M χ Q yVar ρ env φ₂)
  | _, _, yVar, ρ, env, .all φ => by
      simp only [posSubstChi, PosFormula.eval]
      refine forall_congr' fun a => ?_
      rw [eval_posSubstChi M χ Q yVar.succ (liftRen ρ) (Fin.cons a env) φ,
        cons_comp_liftRen, Fin.cons_succ]
  | _, _, yVar, ρ, env, .ex φ => by
      simp only [posSubstChi, PosFormula.eval]
      refine exists_congr fun a => ?_
      rw [eval_posSubstChi M χ Q yVar.succ (liftRen ρ) (Fin.cons a env) φ,
        cons_comp_liftRen, Fin.cons_succ]

/-- The uniform `Q`-positive formula `ψ(x, y, Q)` whose least fixed point is `x ⪯ y`. -/
private def psiFormula {L : RelSignature} (φ : PosFormula L stageArity 1) :
    PosFormula L binArity 2 :=
  posSubstChi (chiFormula φ) ⟨1, Nat.one_lt_two⟩ (fun _ => ⟨0, Nat.zero_lt_two⟩) (tildeFormula φ)

private lemma eval_psiFormula {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) (Q : M.carrier → M.carrier → Prop) (x y : M.carrier) :
    PosFormula.eval M (binInterp Q) (pairEnv x y) (psiFormula φ) ↔
      PosFormula.eval M
        (stageInterp
          {x' | PosFormula.eval M (binInterp Q) (pairEnv x' y) (chiFormula φ)}
          (fun x' y' =>
            PosFormula.eval M (binInterp Q) (pairEnv y' y) (chiFormula φ) ∧
            PosFormula.eval M (binInterp Q) (pairEnv x' y') (chiFormula φ)))
        (fun _ => x) (tildeFormula φ) := by
  exact eval_posSubstChi M (chiFormula φ) Q ⟨1, Nat.one_lt_two⟩ (fun _ => ⟨0, Nat.zero_lt_two⟩)
    (pairEnv x y) (tildeFormula φ)

/-! ## Section 2: Unfolding Equations, Monotonicity, and Closure Ordinal -/

private lemma ord_cases (α : Ordinal.{0}) :
    α = 0 ∨ (∃ β : Ordinal.{0}, α = β + 1) ∨ Order.IsSuccLimit α := by
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · exact Or.inl rfl
  · intro β _
    exact Or.inr (Or.inl ⟨β, rfl⟩)
  · intro γ hlim _
    exact Or.inr (Or.inr hlim)

private lemma ord_lt_add_one_iff {α β : Ordinal.{0}} : α < β + 1 ↔ α ≤ β := by
  rw [← Order.succ_eq_add_one]
  exact Order.lt_succ_iff

private lemma stageS_zero {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) : stageS M φ 0 = ∅ := by
  unfold stageS
  rw [WellFounded.fix_eq]
  simp

private lemma stageS_limit {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {γ : Ordinal.{0}} (hγ : Order.IsSuccLimit γ) :
    stageS M φ γ = ⋃ (β : Ordinal.{0}) (_ : β < γ), stageS M φ β := by
  have hne : γ ≠ 0 := hγ.ne_bot
  unfold stageS
  rw [WellFounded.fix_eq]
  simp [hne, hγ]

private lemma stageS_add_one {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) (δ : Ordinal.{0}) :
    stageS M φ (δ + 1) =
      {x : M.carrier | PosFormula.eval M (stageInterp (stageS M φ δ) (stageR M φ δ)) (fun _ => x) φ} := by
  have hne : δ + 1 ≠ 0 := by simp
  have hnotlim : ¬ Order.IsSuccLimit (δ + 1) := Order.not_isSuccLimit_succ δ
  have hsucc : ∃ δ' : Ordinal.{0}, δ + 1 = δ' + 1 := ⟨δ, rfl⟩
  have hch : Classical.choose hsucc = δ := by
    have hspec : Order.succ δ = Order.succ (Classical.choose hsucc) := by
      simpa only [Order.succ_eq_add_one] using Classical.choose_spec hsucc
    exact (Order.succ_eq_succ_iff.mp hspec).symm
  conv_lhs => unfold stageS; rw [WellFounded.fix_eq]
  simp only [hne, ↓reduceDIte, hnotlim, hsucc]
  ext x
  simp only [Set.mem_ofPred_eq]
  apply eval_congr
  intro p v
  cases p with
  | mk val isLt =>
    match val with
    | 0 =>
      simp only [stageInterp]
      change v ⟨0, Nat.zero_lt_one⟩ ∈ stageS M φ (Classical.choose hsucc) ↔
        v ⟨0, Nat.zero_lt_one⟩ ∈ stageS M φ δ
      rw [hch]
    | 1 =>
      simp only [stageInterp, stageR]
      constructor
      · rintro ⟨ι, j, hι, hj, hx, hy, hmin⟩
        refine ⟨ι, j, hι, hch ▸ hj, hx, hy, fun l hl => hmin l hl⟩
      · rintro ⟨ι, j, hι, hj, hx, hy, hmin⟩
        refine ⟨ι, j, hι, hch.symm ▸ hj, hx, hy, fun l hl => hmin l hl⟩

private lemma stageR_mono {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {α β : Ordinal.{0}} (h : α ≤ β)
    {x y : M.carrier} (hR : stageR M φ α x y) : stageR M φ β x y := by
  rcases hR with ⟨ι, j, hι, hj, hx, hy, hmin⟩
  exact ⟨ι, j, hι, hj.trans h, hx, hy, hmin⟩

private lemma stageInterp_mono {A : Type} {S₁ S₂ : Set A} {R₁ R₂ : A → A → Prop}
    (hS : S₁ ⊆ S₂) (hR : ∀ x y, R₁ x y → R₂ x y) :
    ∀ p v, stageInterp S₁ R₁ p v → stageInterp S₂ R₂ p v
  | ⟨0, _⟩, _, h => hS h
  | ⟨1, _⟩, _, h => hR _ _ h

private lemma stageS_mono {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) :
    ∀ (α β : Ordinal.{0}), α ≤ β → stageS M φ α ⊆ stageS M φ β := by
  intro α β
  revert α
  refine Ordinal.limitRecOn β ?_ ?_ ?_
  · intro α hα
    rw [nonpos_iff_eq_zero.mp hα]
  · intro δ ih α hα
    have hstep : stageS M φ δ ⊆ stageS M φ (δ + 1) := by
      intro x hx
      let Sx : Set Ordinal.{0} := {γ | x ∈ stageS M φ γ}
      have hne : Sx.Nonempty := ⟨δ, hx⟩
      let γ₀ := wellFounded_lt.min Sx hne
      have hγ₀_mem : x ∈ stageS M φ γ₀ := wellFounded_lt.min_mem Sx hne
      have hγ₀_le : γ₀ ≤ δ := (wellFounded_lt (α := Ordinal.{0})).min_le (s := Sx) hx
      have hγ₀_ne0 : γ₀ ≠ 0 := by
        intro h0
        rw [h0, stageS_zero] at hγ₀_mem
        exact hγ₀_mem
      have hγ₀_notlim : ¬ Order.IsSuccLimit γ₀ := by
        intro hlim
        rw [stageS_limit M φ hlim] at hγ₀_mem
        simp only [Set.mem_iUnion] at hγ₀_mem
        rcases hγ₀_mem with ⟨γ', hγ'lt, hγ'mem⟩
        exact not_lt_of_ge (wellFounded_lt.min_le (s := Sx) hγ'mem) hγ'lt
      rcases ord_cases γ₀ with h0 | ⟨ι, hι⟩ | hlim
      · exact False.elim (hγ₀_ne0 h0)
      · rw [hι, stageS_add_one] at hγ₀_mem
        have hι_le : ι ≤ δ := by
          have h1 : ι < ι + 1 := ord_lt_add_one_iff.mpr le_rfl
          have h2 : ι + 1 ≤ δ := hι ▸ hγ₀_le
          exact le_of_lt (lt_of_lt_of_le h1 h2)
        rw [stageS_add_one]
        exact eval_mono M
          (stageInterp_mono (ih ι hι_le) (fun a b hR => stageR_mono M φ hι_le hR))
          (fun _ => x) φ hγ₀_mem
      · exact False.elim (hγ₀_notlim hlim)
    rcases eq_or_lt_of_le hα with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih α (ord_lt_add_one_iff.mp hlt)).trans hstep
  · intro γ hlim ih α hα
    rcases eq_or_lt_of_le hα with rfl | hlt
    · exact Set.Subset.rfl
    · intro x hx
      rw [stageS_limit M φ hlim]
      exact Set.mem_iUnion₂.mpr ⟨α, hlt, hx⟩

private lemma stageS_eq_of_add_one_eq {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {Γ : Ordinal.{0}}
    (hΓ : stageS M φ (Γ + 1) = stageS M φ Γ) :
    ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ := by
  intro α
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · intro h
    rw [nonpos_iff_eq_zero.mp h]
  · intro δ ih hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq]
    · have hΓδ : Γ ≤ δ := ord_lt_add_one_iff.mp hlt
      have hSδ : stageS M φ δ = stageS M φ Γ := ih hΓδ
      have hRδ : ∀ x y, stageR M φ δ x y ↔ stageR M φ Γ x y := by
        intro x y
        constructor
        · rintro ⟨ι, j, hι, hj, hx, hy, hmin⟩
          have hjΓ : j ≤ Γ := by
            by_contra hnot
            push Not at hnot
            have hyΓ : y ∈ stageS M φ Γ := by
              have : y ∈ stageS M φ δ := stageS_mono M φ j δ hj hy
              rwa [hSδ] at this
            exact hmin Γ hnot hyΓ
          exact ⟨ι, j, hι, hjΓ, hx, hy, hmin⟩
        · exact stageR_mono M φ hΓδ
      rw [stageS_add_one, ← hΓ, stageS_add_one]
      ext x
      simp only [Set.mem_ofPred_eq]
      apply eval_congr
      intro p v
      cases p with
      | mk val isLt =>
        match val with
        | 0 => simp only [stageInterp, hSδ]
        | 1 => simp only [stageInterp, hRδ]
  · intro γ hlim ih hΓγ
    apply Set.Subset.antisymm
    · intro x hx
      rw [stageS_limit M φ hlim] at hx
      simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨β, hβγ, hxβ⟩
      rcases le_total β Γ with hβΓ | hΓβ
      · exact stageS_mono M φ β Γ hβΓ hxβ
      · rwa [ih β hβγ hΓβ] at hxβ
    · exact stageS_mono M φ Γ γ hΓγ

private lemma exists_least_closure_ordinal {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) :
    ∃ Γ : Ordinal.{0},
      (∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ) ∧
      (∀ Γ' < Γ, ∃ α : Ordinal.{0}, Γ' ≤ α ∧ stageS M φ α ≠ stageS M φ Γ') := by
  let P : Set Ordinal.{0} := {Γ | ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ}
  have hPne : P.Nonempty := by
    by_contra hEmpty
    have hstrict : ∀ α : Ordinal.{0}, ∃ x : M.carrier, x ∈ stageS M φ (α + 1) ∧ x ∉ stageS M φ α := by
      intro α
      have hne : stageS M φ (α + 1) ≠ stageS M φ α := by
        intro heq
        exact hEmpty ⟨α, stageS_eq_of_add_one_eq M φ heq⟩
      have hsub : stageS M φ α ⊆ stageS M φ (α + 1) :=
        stageS_mono M φ α (α + 1) (le_of_lt (ord_lt_add_one_iff.mpr le_rfl))
      by_contra hno
      push Not at hno
      apply hne
      exact Set.Subset.antisymm (fun x hx => by_contra fun hnot => hnot (hno x hx)) hsub
    let κ : Cardinal.{0} := Order.succ (Cardinal.mk M.carrier)
    let θ : Ordinal.{0} := κ.ord
    let f : Set.Iio θ → ULift.{1, 0} M.carrier := fun α => ULift.up (Classical.choose (hstrict α.1))
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hab' : Classical.choose (hstrict a.1) = Classical.choose (hstrict b.1) :=
        congrArg ULift.down hab
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · exfalso
        have ha : Classical.choose (hstrict a.1) ∈ stageS M φ (a.1 + 1) :=
          (Classical.choose_spec (hstrict a.1)).1
        have hb : Classical.choose (hstrict b.1) ∉ stageS M φ b.1 :=
          (Classical.choose_spec (hstrict b.1)).2
        have hle : a.1 + 1 ≤ b.1 := by
          rw [← Order.succ_eq_add_one]
          exact Order.succ_le_of_lt hlt
        exact hb (hab' ▸ stageS_mono M φ (a.1 + 1) b.1 hle ha)
      · exact Subtype.ext heq
      · exfalso
        have hb : Classical.choose (hstrict b.1) ∈ stageS M φ (b.1 + 1) :=
          (Classical.choose_spec (hstrict b.1)).1
        have ha : Classical.choose (hstrict a.1) ∉ stageS M φ a.1 :=
          (Classical.choose_spec (hstrict a.1)).2
        have hle : b.1 + 1 ≤ a.1 := by
          rw [← Order.succ_eq_add_one]
          exact Order.succ_le_of_lt hgt
        exact ha (hab'.symm ▸ stageS_mono M φ (b.1 + 1) a.1 hle hb)
    have hcard : Cardinal.mk (Set.Iio θ) ≤ Cardinal.mk (ULift.{1, 0} M.carrier) :=
      Cardinal.mk_le_of_injective hf_inj
    rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord, Cardinal.mk_uLift] at hcard
    have hcard' : κ ≤ Cardinal.mk M.carrier := Cardinal.lift_le.mp hcard
    exact not_lt_of_ge hcard' (Order.lt_succ (Cardinal.mk M.carrier))
  let Γ₀ := wellFounded_lt.min P hPne
  refine ⟨Γ₀, wellFounded_lt.min_mem P hPne, fun Γ' hlt => ?_⟩
  have hnotP : Γ' ∉ P := fun hmem => not_lt_of_ge (wellFounded_lt.min_le (s := P) hmem) hlt
  simpa [P] using hnotP

/-! ## Section 3: Rank, Stage Preorders, and Equations (1) and (2) -/

private noncomputable def stageRank {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {Γ : Ordinal.{0}}
    {x : M.carrier} (hx : x ∈ stageS M φ Γ) : Ordinal.{0} :=
  wellFounded_lt.min {α : Ordinal.{0} | x ∈ stageS M φ α} ⟨Γ, hx⟩

private lemma mem_stageS_stageRank {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {Γ : Ordinal.{0}} {x : M.carrier}
    (hx : x ∈ stageS M φ Γ) : x ∈ stageS M φ (stageRank M φ hx) :=
  (wellFounded_lt (α := Ordinal.{0})).min_mem {α : Ordinal.{0} | x ∈ stageS M φ α} ⟨Γ, hx⟩

private lemma stageRank_le_of_mem {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {Γ : Ordinal.{0}} {x : M.carrier}
    (hx : x ∈ stageS M φ Γ) {α : Ordinal.{0}} (h : x ∈ stageS M φ α) :
    stageRank M φ hx ≤ α :=
  (wellFounded_lt (α := Ordinal.{0})).min_le (s := {β : Ordinal.{0} | x ∈ stageS M φ β}) h

private lemma not_mem_stageS_lt_stageRank {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {Γ : Ordinal.{0}} {x : M.carrier}
    (hx : x ∈ stageS M φ Γ) {l : Ordinal.{0}} (hl : l < stageRank M φ hx) :
    x ∉ stageS M φ l :=
  fun hmem => not_lt_of_ge (stageRank_le_of_mem M φ hx hmem) hl

private lemma mem_stageS_iff_stageRank_le {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {Γ : Ordinal.{0}} {x : M.carrier}
    (hx : x ∈ stageS M φ Γ) (α : Ordinal.{0}) :
    x ∈ stageS M φ α ↔ stageRank M φ hx ≤ α :=
  ⟨stageRank_le_of_mem M φ hx,
   fun h => stageS_mono M φ (stageRank M φ hx) α h (mem_stageS_stageRank M φ hx)⟩

private lemma stageRank_eq_add_one {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {Γ : Ordinal.{0}} {x : M.carrier}
    (hx : x ∈ stageS M φ Γ) : ∃ β : Ordinal.{0}, stageRank M φ hx = β + 1 := by
  have hmem := mem_stageS_stageRank M φ hx
  rcases ord_cases (stageRank M φ hx) with h0 | ⟨β, hβ⟩ | hlim
  · rw [h0, stageS_zero] at hmem
    exact False.elim hmem
  · exact ⟨β, hβ⟩
  · rw [stageS_limit M φ hlim] at hmem
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨α, hαlt, hxα⟩
    exact False.elim (not_mem_stageS_lt_stageRank M φ hx hαlt hxα)

private lemma stageR_iff_stageRank {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {Γ : Ordinal.{0}}
    (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ)
    (α : Ordinal.{0}) (x y : M.carrier) :
    stageR M φ α x y ↔
      ∃ (hx : x ∈ stageS M φ Γ) (hy : y ∈ stageS M φ Γ),
        stageRank M φ hx < stageRank M φ hy ∧ stageRank M φ hy ≤ α := by
  have mem_Γ_of_mem : ∀ {z : M.carrier} {β : Ordinal.{0}}, z ∈ stageS M φ β → z ∈ stageS M φ Γ := by
    intro z β hz
    rcases le_total β Γ with hle | hge
    · exact stageS_mono M φ β Γ hle hz
    · rwa [hΓ β hge] at hz
  constructor
  · rintro ⟨ι, j, hιj, hjα, hxι, hyj, hmin⟩
    have hxΓ : x ∈ stageS M φ Γ := mem_Γ_of_mem hxι
    have hyΓ : y ∈ stageS M φ Γ := mem_Γ_of_mem hyj
    have hr_y : stageRank M φ hyΓ = j := by
      apply le_antisymm (stageRank_le_of_mem M φ hyΓ hyj)
      by_contra hlt
      push Not at hlt
      exact hmin (stageRank M φ hyΓ) hlt (mem_stageS_stageRank M φ hyΓ)
    have hr_x : stageRank M φ hxΓ ≤ ι := stageRank_le_of_mem M φ hxΓ hxι
    exact ⟨hxΓ, hyΓ, lt_of_le_of_lt hr_x (hr_y.symm ▸ hιj), hr_y.symm ▸ hjα⟩
  · rintro ⟨hxΓ, hyΓ, hlt, hle⟩
    exact ⟨stageRank M φ hxΓ, stageRank M φ hyΓ, hlt, hle,
      mem_stageS_stageRank M φ hxΓ, mem_stageS_stageRank M φ hyΓ,
      fun l hl => not_mem_stageS_lt_stageRank M φ hyΓ hl⟩

private lemma eval_tildeFormula_stage {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) (α : Ordinal.{0}) (x : M.carrier) :
    PosFormula.eval M (stageInterp (stageS M φ α) (stageR M φ α)) (fun _ => x) (tildeFormula φ) ↔
      x ∈ stageS M φ (α + 1) := by
  rw [eval_tildeFormula, stageS_add_one]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro (hφ | hall)
    · exact hφ
    · have hxα : x ∈ stageS M φ α := hall x
      have hx_next : x ∈ stageS M φ (α + 1) :=
        stageS_mono M φ α (α + 1) (le_of_lt (ord_lt_add_one_iff.mpr le_rfl)) hxα
      rwa [stageS_add_one] at hx_next
  · exact Or.inl

private def preceq {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) (Γ : Ordinal.{0}) (x y : M.carrier) : Prop :=
  ∃ hx : x ∈ stageS M φ Γ, ∀ hy : y ∈ stageS M φ Γ, stageRank M φ hx ≤ stageRank M φ hy

private def prec {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) (Γ : Ordinal.{0}) (x y : M.carrier) : Prop :=
  ∃ hx : x ∈ stageS M φ Γ, ∀ hy : y ∈ stageS M φ Γ, stageRank M φ hx < stageRank M φ hy

private lemma mem_stageS_iff_preceq {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) (Γ : Ordinal.{0}) (x : M.carrier) :
    x ∈ stageS M φ Γ ↔ preceq M φ Γ x x :=
  ⟨fun hx => ⟨hx, fun _ => le_rfl⟩, fun ⟨hx, _⟩ => hx⟩

private lemma stageR_fin_iff_prec {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {Γ : Ordinal.{0}}
    (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ) (x y : M.carrier) :
    stageR M φ Γ x y ↔ prec M φ Γ x y ∧ preceq M φ Γ y y := by
  rw [stageR_iff_stageRank M φ hΓ Γ x y, ← mem_stageS_iff_preceq]
  constructor
  · rintro ⟨hx, hy, hlt, _⟩
    exact ⟨⟨hx, fun _ => hlt⟩, hy⟩
  · rintro ⟨⟨hx, hlt⟩, hy⟩
    exact ⟨hx, hy, hlt hy, stageRank_le_of_mem M φ hy hy⟩

private lemma eq1_preceq {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {Γ : Ordinal.{0}}
    (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ) (x y : M.carrier) :
    preceq M φ Γ x y ↔
      PosFormula.eval M
        (stageInterp {x' | prec M φ Γ x' y}
          (fun x' y' => prec M φ Γ y' y ∧ prec M φ Γ x' y'))
        (fun _ => x) (tildeFormula φ) := by
  by_cases hy : y ∈ stageS M φ Γ
  · rcases stageRank_eq_add_one M φ hy with ⟨β, hβ⟩
    have hS : ∀ x', prec M φ Γ x' y ↔ x' ∈ stageS M φ β := by
      intro x'
      constructor
      · rintro ⟨hx', hlt⟩
        have hlt' : stageRank M φ hx' < β + 1 := hβ ▸ hlt hy
        exact (mem_stageS_iff_stageRank_le M φ hx' β).mpr (ord_lt_add_one_iff.mp hlt')
      · intro hx'β
        have hx'Γ : x' ∈ stageS M φ Γ := by
          rcases le_total β Γ with hle | hge
          · exact stageS_mono M φ β Γ hle hx'β
          · rwa [hΓ β hge] at hx'β
        refine ⟨hx'Γ, fun _ => ?_⟩
        rw [hβ]
        exact ord_lt_add_one_iff.mpr (stageRank_le_of_mem M φ hx'Γ hx'β)
    have hR : ∀ x' y', (prec M φ Γ y' y ∧ prec M φ Γ x' y') ↔ stageR M φ β x' y' := by
      intro x' y'
      rw [stageR_iff_stageRank M φ hΓ β x' y']
      constructor
      · rintro ⟨⟨hy', hlt_y⟩, ⟨hx', hlt_x⟩⟩
        have hlt_y' : stageRank M φ hy' < β + 1 := hβ ▸ hlt_y hy
        exact ⟨hx', hy', hlt_x hy', ord_lt_add_one_iff.mp hlt_y'⟩
      · rintro ⟨hx', hy', hlt_x, hle_y⟩
        refine ⟨⟨hy', fun _ => ?_⟩, ⟨hx', fun _ => hlt_x⟩⟩
        rw [hβ]
        exact ord_lt_add_one_iff.mpr hle_y
    have hcongr :
        PosFormula.eval M
          (stageInterp {x' | prec M φ Γ x' y}
            (fun x' y' => prec M φ Γ y' y ∧ prec M φ Γ x' y'))
          (fun _ => x) (tildeFormula φ) ↔
        PosFormula.eval M (stageInterp (stageS M φ β) (stageR M φ β))
          (fun _ => x) (tildeFormula φ) := by
      apply eval_congr
      intro p v
      cases p with
      | mk val isLt =>
        match val with
        | 0 => exact hS _
        | 1 => exact hR _ _
    rw [hcongr, eval_tildeFormula_stage M φ β x]
    constructor
    · rintro ⟨hx, hle⟩
      exact (mem_stageS_iff_stageRank_le M φ hx (β + 1)).mpr (hβ ▸ hle hy)
    · intro hxβ
      have hxΓ : x ∈ stageS M φ Γ := by
        rcases le_total (β + 1) Γ with hle | hge
        · exact stageS_mono M φ (β + 1) Γ hle hxβ
        · rwa [hΓ (β + 1) hge] at hxβ
      refine ⟨hxΓ, fun _ => ?_⟩
      rw [hβ]
      exact stageRank_le_of_mem M φ hxΓ hxβ
  · have hS : ∀ x', prec M φ Γ x' y ↔ x' ∈ stageS M φ Γ := by
      intro x'
      exact ⟨fun ⟨hx', _⟩ => hx', fun hx' => ⟨hx', fun hy' => False.elim (hy hy')⟩⟩
    have hR : ∀ x' y', (prec M φ Γ y' y ∧ prec M φ Γ x' y') ↔ stageR M φ Γ x' y' := by
      intro x' y'
      rw [stageR_fin_iff_prec M φ hΓ x' y', ← mem_stageS_iff_preceq, hS y', and_comm]
    have hcongr :
        PosFormula.eval M
          (stageInterp {x' | prec M φ Γ x' y}
            (fun x' y' => prec M φ Γ y' y ∧ prec M φ Γ x' y'))
          (fun _ => x) (tildeFormula φ) ↔
        PosFormula.eval M (stageInterp (stageS M φ Γ) (stageR M φ Γ))
          (fun _ => x) (tildeFormula φ) := by
      apply eval_congr
      intro p v
      cases p with
      | mk val isLt =>
        match val with
        | 0 => exact hS _
        | 1 => exact hR _ _
    rw [hcongr, eval_tildeFormula_stage M φ Γ x,
      hΓ (Γ + 1) (le_of_lt (ord_lt_add_one_iff.mpr le_rfl))]
    exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, fun hy' => False.elim (hy hy')⟩⟩

private lemma eq2_not_prec {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {Γ : Ordinal.{0}}
    (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ) (x y : M.carrier) :
    ¬ prec M φ Γ x y ↔
      PosFormula.eval M
        (stageInterp {y' | ¬ preceq M φ Γ x y'}
          (fun x' y' => ¬ preceq M φ Γ x y' ∧ ¬ preceq M φ Γ y' x'))
        (fun _ => y) (tildeFormula φ) := by
  by_cases hx : x ∈ stageS M φ Γ
  · rcases stageRank_eq_add_one M φ hx with ⟨β, hβ⟩
    have hS : ∀ y', ¬ preceq M φ Γ x y' ↔ y' ∈ stageS M φ β := by
      intro y'
      constructor
      · intro hnot
        have hy' : y' ∈ stageS M φ Γ := by
          by_contra hnoty
          exact hnot ⟨hx, fun hy => False.elim (hnoty hy)⟩
        have hlt : stageRank M φ hy' < stageRank M φ hx := by
          by_contra hle
          push Not at hle
          exact hnot ⟨hx, fun _ => hle⟩
        rw [hβ] at hlt
        exact (mem_stageS_iff_stageRank_le M φ hy' β).mpr (ord_lt_add_one_iff.mp hlt)
      · intro hy'β hpre
        have hy'Γ : y' ∈ stageS M φ Γ := by
          rcases le_total β Γ with hle | hge
          · exact stageS_mono M φ β Γ hle hy'β
          · rwa [hΓ β hge] at hy'β
        rcases hpre with ⟨_, hle⟩
        have h1 : β + 1 ≤ stageRank M φ hy'Γ := hβ ▸ hle hy'Γ
        have h2 : stageRank M φ hy'Γ ≤ β := stageRank_le_of_mem M φ hy'Γ hy'β
        exact not_lt_of_ge (h1.trans h2) (ord_lt_add_one_iff.mpr le_rfl)
    have hR : ∀ x' y', (¬ preceq M φ Γ x y' ∧ ¬ preceq M φ Γ y' x') ↔ stageR M φ β x' y' := by
      intro x' y'
      rw [stageR_iff_stageRank M φ hΓ β x' y']
      constructor
      · rintro ⟨h1, h2⟩
        have hy'β : y' ∈ stageS M φ β := (hS y').mp h1
        have hy'Γ : y' ∈ stageS M φ Γ := by
          rcases le_total β Γ with hle | hge
          · exact stageS_mono M φ β Γ hle hy'β
          · rwa [hΓ β hge] at hy'β
        have hx'Γ : x' ∈ stageS M φ Γ := by
          by_contra hnotx
          exact h2 ⟨hy'Γ, fun hx' => False.elim (hnotx hx')⟩
        have hlt : stageRank M φ hx'Γ < stageRank M φ hy'Γ := by
          by_contra hle
          push Not at hle
          exact h2 ⟨hy'Γ, fun _ => hle⟩
        exact ⟨hx'Γ, hy'Γ, hlt, stageRank_le_of_mem M φ hy'Γ hy'β⟩
      · rintro ⟨hx'Γ, hy'Γ, hlt, hle⟩
        refine ⟨(hS y').mpr ((mem_stageS_iff_stageRank_le M φ hy'Γ β).mpr hle), ?_⟩
        rintro ⟨_, hle'⟩
        exact not_lt_of_ge (hle' hx'Γ) hlt
    have hcongr :
        PosFormula.eval M
          (stageInterp {y' | ¬ preceq M φ Γ x y'}
            (fun x' y' => ¬ preceq M φ Γ x y' ∧ ¬ preceq M φ Γ y' x'))
          (fun _ => y) (tildeFormula φ) ↔
        PosFormula.eval M (stageInterp (stageS M φ β) (stageR M φ β))
          (fun _ => y) (tildeFormula φ) := by
      apply eval_congr
      intro p v
      cases p with
      | mk val isLt =>
        match val with
        | 0 => exact hS _
        | 1 => exact hR _ _
    rw [hcongr, eval_tildeFormula_stage M φ β y]
    constructor
    · intro hnot
      have hyΓ : y ∈ stageS M φ Γ := by
        by_contra hnoty
        exact hnot ⟨hx, fun hy => False.elim (hnoty hy)⟩
      have hle : stageRank M φ hyΓ ≤ stageRank M φ hx := by
        by_contra hlt
        push Not at hlt
        exact hnot ⟨hx, fun _ => hlt⟩
      exact (mem_stageS_iff_stageRank_le M φ hyΓ (β + 1)).mpr (hβ ▸ hle)
    · intro hyβ hprec
      have hyΓ : y ∈ stageS M φ Γ := by
        rcases le_total (β + 1) Γ with hle | hge
        · exact stageS_mono M φ (β + 1) Γ hle hyβ
        · rwa [hΓ (β + 1) hge] at hyβ
      rcases hprec with ⟨_, hlt⟩
      have h1 : β + 1 < stageRank M φ hyΓ := hβ ▸ hlt hyΓ
      have h2 : stageRank M φ hyΓ ≤ β + 1 := stageRank_le_of_mem M φ hyΓ hyβ
      exact not_lt_of_ge h2 h1
  · have hS : {y' | ¬ preceq M φ Γ x y'} = Set.univ := by
      ext y'
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rintro ⟨hx', _⟩
      exact hx hx'
    rw [hS]
    exact ⟨fun _ => eval_tildeFormula_univ M φ _ y, fun _ ⟨hx', _⟩ => hx hx'⟩

private lemma prec_iff_chi_preceq {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {Γ : Ordinal.{0}}
    (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ) (x y : M.carrier) :
    prec M φ Γ x y ↔
      PosFormula.eval M (binInterp (preceq M φ Γ)) (pairEnv x y) (chiFormula φ) := by
  rw [eval_chiFormula, ← eq2_not_prec M φ hΓ x y, not_not]

private lemma preceq_iff_psi_preceq {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {Γ : Ordinal.{0}}
    (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ) (x y : M.carrier) :
    preceq M φ Γ x y ↔
      PosFormula.eval M (binInterp (preceq M φ Γ)) (pairEnv x y) (psiFormula φ) := by
  rw [eval_psiFormula, eq1_preceq M φ hΓ x y]
  apply eval_congr
  intro p v
  cases p with
  | mk val isLt =>
    match val with
    | 0 => exact prec_iff_chi_preceq M φ hΓ _ _
    | 1 => exact and_congr (prec_iff_chi_preceq M φ hΓ _ _) (prec_iff_chi_preceq M φ hΓ _ _)

/-! ## Section 4: Least Fixed Point `I_ψ` and `I_ψ = preceq` -/

private def binLfp {L : RelSignature} (M : RelStructure L)
    (ψ : PosFormula L binArity 2) (x y : M.carrier) : Prop :=
  ∀ Q : M.carrier → M.carrier → Prop,
    (∀ a b : M.carrier, PosFormula.eval M (binInterp Q) (pairEnv a b) ψ → Q a b) → Q x y

private lemma binInterp_mono {A : Type} {Q₁ Q₂ : A → A → Prop}
    (h : ∀ x y, Q₁ x y → Q₂ x y) :
    ∀ p v, binInterp Q₁ p v → binInterp Q₂ p v
  | ⟨0, _⟩, _, hQ => h _ _ hQ

private lemma binLfp_isBinLfp {L : RelSignature} (M : RelStructure L)
    (ψ : PosFormula L binArity 2) : IsBinLfp M ψ (binLfp M ψ) := by
  have hpre : ∀ x y : M.carrier,
      PosFormula.eval M (binInterp (binLfp M ψ)) (pairEnv x y) ψ → binLfp M ψ x y := by
    intro x y h Q hQ
    apply hQ x y
    exact eval_mono M (binInterp_mono fun a b hab => hab Q hQ) (pairEnv x y) ψ h
  refine ⟨fun x y => ⟨?_, hpre x y⟩, fun Q hQ x y hI => hI Q hQ⟩
  intro hI
  let Q' : M.carrier → M.carrier → Prop := fun a b =>
    PosFormula.eval M (binInterp (binLfp M ψ)) (pairEnv a b) ψ
  exact hI Q' fun a b hab =>
    eval_mono M (binInterp_mono hpre) (pairEnv a b) ψ hab

private lemma binLfp_iff_preceq {L : RelSignature} (M : RelStructure L)
    (φ : PosFormula L stageArity 1) {Γ : Ordinal.{0}}
    (hΓ : ∀ α : Ordinal.{0}, Γ ≤ α → stageS M φ α = stageS M φ Γ) (x y : M.carrier) :
    binLfp M (psiFormula φ) x y ↔ preceq M φ Γ x y := by
  let I := binLfp M (psiFormula φ)
  have hI_lfp : IsBinLfp M (psiFormula φ) I := binLfp_isBinLfp M (psiFormula φ)
  constructor
  · intro hI
    exact hI_lfp.2 (preceq M φ Γ) (fun a b hab => (preceq_iff_psi_preceq M φ hΓ a b).mpr hab) x y hI
  · intro hpre
    have hmain : ∀ α : Ordinal.{0},
        ∀ u v : M.carrier, ∀ hu : u ∈ stageS M φ Γ,
          stageRank M φ hu = α → preceq M φ Γ u v → I u v := by
      intro α
      induction α using (wellFounded_lt (α := Ordinal.{0})).induction with
      | h α ih =>
        intro u v hu hrank huv
        by_contra hnotI
        rcases stageRank_eq_add_one M φ hu with ⟨β, hβ⟩
        have hu_step : PosFormula.eval M (stageInterp (stageS M φ β) (stageR M φ β))
            (fun _ => u) (tildeFormula φ) := by
          rw [eval_tildeFormula_stage M φ β u, ← hβ]
          exact mem_stageS_stageRank M φ hu
        have hnot_psi : ¬ PosFormula.eval M
            (stageInterp
              {x' | PosFormula.eval M (binInterp I) (pairEnv x' v) (chiFormula φ)}
              (fun x' y' =>
                PosFormula.eval M (binInterp I) (pairEnv y' v) (chiFormula φ) ∧
                PosFormula.eval M (binInterp I) (pairEnv x' y') (chiFormula φ)))
            (fun _ => u) (tildeFormula φ) := by
          rw [← eval_psiFormula]
          exact fun hpsi => hnotI ((hI_lfp.1 u v).mpr hpsi)
        have hex_ab : ∃ (a b : M.carrier) (ha : a ∈ stageS M φ Γ),
            stageRank M φ ha < α ∧ prec M φ Γ a b ∧
            ¬ PosFormula.eval M (binInterp I) (pairEnv a b) (chiFormula φ) := by
          by_contra hno
          push Not at hno
          apply hnot_psi
          refine eval_mono M (stageInterp_mono ?_ ?_) (fun _ => u) (tildeFormula φ) hu_step
          · intro x' hx'β
            have hx'Γ : x' ∈ stageS M φ Γ := by
              rcases le_total β Γ with hle | hge
              · exact stageS_mono M φ β Γ hle hx'β
              · rwa [hΓ β hge] at hx'β
            have hlt_x' : stageRank M φ hx'Γ < α := by
              rw [← hrank, hβ]
              exact ord_lt_add_one_iff.mpr (stageRank_le_of_mem M φ hx'Γ hx'β)
            have hprec_x'v : prec M φ Γ x' v := by
              refine ⟨hx'Γ, fun hv => ?_⟩
              have hle_uv : stageRank M φ hu ≤ stageRank M φ hv := huv.2 hv
              exact lt_of_lt_of_le (hrank ▸ hlt_x') hle_uv
            exact hno x' v hx'Γ hlt_x' hprec_x'v
          · intro x' y' hR'
            rcases (stageR_iff_stageRank M φ hΓ β x' y').mp hR' with ⟨hx'Γ, hy'Γ, hlt_xy, hle_yβ⟩
            have hlt_y' : stageRank M φ hy'Γ < α := by
              rw [← hrank, hβ]
              exact ord_lt_add_one_iff.mpr hle_yβ
            have hlt_x' : stageRank M φ hx'Γ < α := lt_trans hlt_xy hlt_y'
            have hprec_y'v : prec M φ Γ y' v := by
              refine ⟨hy'Γ, fun hv => ?_⟩
              exact lt_of_lt_of_le (hrank ▸ hlt_y') (huv.2 hv)
            have hprec_x'y' : prec M φ Γ x' y' := ⟨hx'Γ, fun _ => hlt_xy⟩
            exact ⟨hno y' v hy'Γ hlt_y' hprec_y'v, hno x' y' hx'Γ hlt_x' hprec_x'y'⟩
        rcases hex_ab with ⟨a, b, ha, hlt_a, hprec_ab, hnot_chi⟩
        rw [eval_chiFormula, not_not] at hnot_chi
        have hsub_S : {y' | ¬ I a y'} ⊆ {y' | ¬ preceq M φ Γ a y'} := by
          intro y' hnotIay hpre_ay
          exact hnotIay (ih (stageRank M φ ha) hlt_a a y' ha rfl hpre_ay)
        have hsub_R : ∀ x' y', (¬ I a y' ∧ ¬ I y' x') →
            (¬ preceq M φ Γ a y' ∧ ¬ preceq M φ Γ y' x') := by
          intro x' y' ⟨hnotIay, hnotIyx⟩
          have hnot_ay : ¬ preceq M φ Γ a y' := hsub_S hnotIay
          refine ⟨hnot_ay, fun hpre_yx => hnotIyx ?_⟩
          have hy'Γ : y' ∈ stageS M φ Γ := hpre_yx.1
          have hlt_ya : stageRank M φ hy'Γ < stageRank M φ ha := by
            by_contra hle
            push Not at hle
            exact hnot_ay ⟨ha, fun _ => hle⟩
          exact ih (stageRank M φ hy'Γ) (lt_trans hlt_ya hlt_a) y' x' hy'Γ rfl hpre_yx
        have hnot_prec_ab : ¬ prec M φ Γ a b := by
          rw [eq2_not_prec M φ hΓ a b]
          exact eval_mono M (stageInterp_mono hsub_S hsub_R)
            (fun _ => b) (tildeFormula φ) hnot_chi
        exact hnot_prec_ab hprec_ab
    exact hmain (stageRank M φ hpre.1) x y hpre.1 rfl hpre

end OMA.S_mo_480056.Proof

theorem OMA.solution : type_of% @OMA.S_mo_480056.main := by
  intro L φ
  refine ⟨fun M => ⟨OMA.S_mo_480056.Proof.stageS_mono M φ,
    fun α β h x y hR => OMA.S_mo_480056.Proof.stageR_mono M φ h hR,
    OMA.S_mo_480056.Proof.exists_least_closure_ordinal M φ⟩, ?_⟩
  refine ⟨OMA.S_mo_480056.Proof.psiFormula φ, OMA.S_mo_480056.Proof.chiFormula φ, ?_⟩
  intro M Γ hΓ
  refine ⟨OMA.S_mo_480056.Proof.binLfp M (OMA.S_mo_480056.Proof.psiFormula φ),
    OMA.S_mo_480056.Proof.binLfp_isBinLfp M (OMA.S_mo_480056.Proof.psiFormula φ), ?_, ?_⟩
  · intro x
    rw [OMA.S_mo_480056.Proof.mem_stageS_iff_preceq M φ Γ x,
      OMA.S_mo_480056.Proof.binLfp_iff_preceq M φ hΓ x x]
  · intro x y
    rw [OMA.S_mo_480056.Proof.stageR_fin_iff_prec M φ hΓ x y,
      OMA.S_mo_480056.Proof.prec_iff_chi_preceq M φ hΓ x y,
      ← OMA.S_mo_480056.Proof.binLfp_iff_preceq M φ hΓ y y]
    refine and_congr ?_ Iff.rfl
    apply OMA.S_mo_480056.Proof.eval_congr
    intro p v
    cases p with
    | mk val isLt =>
      match val with
      | 0 => exact (OMA.S_mo_480056.Proof.binLfp_iff_preceq M φ hΓ _ _).symm
