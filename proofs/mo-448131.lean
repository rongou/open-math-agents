import OMAStatements.S_mo_448131

-- Crux:
-- ∀ (P : PCA) (I : Type) (D : DirectedEffSystem P I) (Y : EffObj P)
--   (F : Sigma0Carrier D → Y.carrier → Set P.A),
--   IsEffMorphism P (sigma0Obj D) Y F →
--   EffRelEq P (effCompRel P (d0Rel D) F) (effCompRel P (d1Rel D) F) →
--   ∃ r : P.A, ∀ (p q : Sigma0Carrier D) (y : Y.carrier) (a : P.A),
--     dirRel D p q → a ∈ F p y → ∃ b : P.A, P.app r a = some b ∧ b ∈ F q y.

open OMA.S_mo_448131

namespace OMA

private lemma id_app (P : PCA) (a : P.A) :
    P.app (idComb P) a = some a :=
  P.app_s2 P.k P.k a _ _ _ (P.app_k a) (P.app_k a) (P.app_k1 a _)

private inductive Code (P : PCA) (α : Type)
  | c : P.A → Code P α
  | v : α → Code P α
  | ap : Code P α → Code P α → Code P α

private instance {P : PCA} {α : Type} : Mul (Code P α) := ⟨Code.ap⟩

private def Code.eval {P : PCA} {α : Type} (env : α → P.A) :
    Code P α → Option P.A
  | .c a => some a
  | .v i => some (env i)
  | .ap f x => (f.eval env).bind fun a => (x.eval env).bind (P.app a)

private lemma eval_c {P : PCA} {α : Type} (env : α → P.A) (a : P.A) :
    (Code.c a).eval env = some a := rfl

private lemma eval_mul {P : PCA} {α : Type} (env : α → P.A) (f x : Code P α) :
    (f * x).eval env = (f.eval env).bind (fun a => (x.eval env).bind (P.app a)) := rfl

private def Code.abs {P : PCA} {α : Type} : Code P (Option α) → Code P α
  | .c a => .c (P.k1 a)
  | .v none => .c (idComb P)
  | .v (some i) => .c P.k * .v i
  | .ap f x => .c P.s * f.abs * x.abs

private def extend {A α : Type} (env : α → A) (a : A) : Option α → A
  | none => a
  | some i => env i

private lemma abs_eval {P : PCA} {α : Type} (env : α → P.A) (t : Code P (Option α)) :
    ∃ r, t.abs.eval env = some r ∧
      ∀ a b, t.eval (extend env a) = some b → P.app r a = some b := by
  induction t with
  | c v =>
    exact ⟨P.k1 v, rfl, fun a b h => by cases h; exact P.app_k1 v a⟩
  | v i =>
    cases i with
    | none => exact ⟨idComb P, rfl, fun a b h => by cases h; exact id_app P a⟩
    | some i =>
      exact ⟨P.k1 (env i), P.app_k _, fun a b h => by cases h; exact P.app_k1 _ _⟩
  | ap f x hf hx =>
    obtain ⟨u, hu, huf⟩ := hf
    obtain ⟨v, hv, hvx⟩ := hx
    refine ⟨P.s2 u v, ?_, ?_⟩
    · simp [Code.abs, eval_mul, eval_c, hu, hv, P.app_s, P.app_s1]
    · intro a b hab
      cases ef : f.eval (extend env a) with
      | none => simp [Code.eval, ef] at hab
      | some av =>
        cases ex : x.eval (extend env a) with
        | none => simp [Code.eval, ef, ex] at hab
        | some bv =>
          exact P.app_s2 _ _ _ _ _ _ (huf _ _ ef) (hvx _ _ ex)
            (by simpa [Code.eval, ef, ex] using hab)

private def noEnv (P : PCA) : Empty → P.A := Empty.elim

private abbrev input (P : PCA) := extend (noEnv P)
private abbrev input2 (P : PCA) (a b : P.A) := extend (input P a) b
private abbrev input3 (P : PCA) (a b c : P.A) := extend (input2 P a b) c

private lemma track1 {P : PCA} (e : Code P (Option Empty)) :
    ∃ r, ∀ a b, e.eval (input P a) = some b → P.app r a = some b := by
  obtain ⟨r, _, hr⟩ := abs_eval (noEnv P) e
  exact ⟨r, hr⟩

private lemma track2 {P : PCA} (e : Code P (Option (Option Empty))) :
    ∃ r, ∀ a, ∃ ra, P.app r a = some ra ∧
      ∀ b c, e.eval (input2 P a b) = some c → P.app ra b = some c := by
  obtain ⟨r, hr⟩ := track1 e.abs
  refine ⟨r, fun a => ?_⟩
  obtain ⟨ra, ha, hra⟩ := abs_eval (input P a) e
  exact ⟨ra, hr _ _ ha, hra⟩

private lemma track3 {P : PCA} (e : Code P (Option (Option (Option Empty)))) :
    ∃ r, ∀ a, ∃ ra, P.app r a = some ra ∧
      ∀ b, ∃ rb, P.app ra b = some rb ∧
      ∀ c d, e.eval (input3 P a b c) = some d → P.app rb c = some d := by
  obtain ⟨r, hr⟩ := track2 e.abs
  refine ⟨r, fun a => ?_⟩
  obtain ⟨ra, ha, hra⟩ := hr a
  refine ⟨ra, ha, fun b => ?_⟩
  obtain ⟨rb, hb, hrb⟩ := abs_eval (input2 P a b) e
  exact ⟨rb, hra _ _ hb, hrb⟩

private abbrev v0 {P : PCA} {α : Type} : Code P (Option α) := .v none
private abbrev v1 {P : PCA} {α : Type} : Code P (Option (Option α)) := .v (some none)
private abbrev v2 {P : PCA} {α : Type} : Code P (Option (Option (Option α))) :=
  .v (some (some none))

private abbrev C {P : PCA} {α : Type} := @Code.c P α

private def first {P : PCA} {α : Type} (p : Code P α) : Code P α := p * C P.k
private def second {P : PCA} {α : Type} (p : Code P α) : Code P α :=
  p * C (P.k1 (idComb P))

private lemma pair_app {P : PCA} {a b f u w : P.A}
    (h : P.app f a = some u) (h₂ : P.app u b = some w) :
    P.app (pairComb P a b) f = some w :=
  P.app_s2 _ _ _ _ _ _ (P.app_s2 _ _ _ _ _ _ (id_app P f) (P.app_k1 _ _) h)
    (P.app_k1 _ _) h₂

private lemma eval_first {P : PCA} {α : Type} {env : α → P.A}
    {p : Code P α} {a b : P.A} (h : p.eval env = some (pairComb P a b)) :
    (first p).eval env = some a := by
  simp [first, eval_mul, eval_c, h, pair_app (P.app_k a) (P.app_k1 a b)]

private lemma eval_second {P : PCA} {α : Type} {env : α → P.A}
    {p : Code P α} (a b : P.A) (h : p.eval env = some (pairComb P a b)) :
    (second p).eval env = some b := by
  simp [second, eval_mul, eval_c, h, pair_app (P.app_k1 (idComb P) a) (id_app P b)]

private def pair {P : PCA} {α : Type} (a b : Code P α) : Code P α :=
  C P.s * (C P.s * C (idComb P) * (C P.k * a)) * (C P.k * b)

private lemma eval_pair {P : PCA} {α : Type} {env : α → P.A}
    {a b : Code P α} {u v : P.A} (ha : a.eval env = some u) (hb : b.eval env = some v) :
    (pair a b).eval env = some (pairComb P u v) := by
  simp [pair, eval_mul, eval_c, ha, hb, P.app_s, P.app_s1, P.app_k, pairComb]

private lemma eval_app {P : PCA} {α : Type} {env : α → P.A}
    {f x : Code P α} {a b c : P.A}
    (hf : f.eval env = some a) (hx : x.eval env = some b) (h : P.app a b = some c) :
    (f * x).eval env = some c := by
  simp [eval_mul, hf, hx, h]

private def Entails (P : PCA) {α β : Type} (R S : α → β → Set P.A) : Prop :=
  ∃ r : P.A, ∀ x y a, a ∈ R x y → ∃ b, P.app r a = some b ∧ b ∈ S x y

private abbrev Comp (P : PCA) {α β γ : Type} := @effCompRel P α β γ

private lemma entail_code {P : PCA} {α β : Type} {R S : α → β → Set P.A}
    (e : Code P (Option Empty))
    (he : ∀ x y a, a ∈ R x y → ∃ b, e.eval (input P a) = some b ∧ b ∈ S x y) :
    Entails P R S := by
  obtain ⟨r, hr⟩ := track1 e
  exact ⟨r, fun x y a ha => by
    obtain ⟨b, hb, hs⟩ := he x y a ha
    exact ⟨b, hr _ _ hb, hs⟩⟩

private lemma entail_id {P : PCA} {α β : Type} {R S : α → β → Set P.A}
    (h : ∀ x y, R x y ⊆ S x y) : Entails P R S :=
  ⟨idComb P, fun x y a ha => ⟨a, id_app P a, h x y ha⟩⟩

private lemma entail_trans {P : PCA} {α β : Type} {R S T : α → β → Set P.A}
    (h : Entails P R S) (k : Entails P S T) : Entails P R T := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := k
  refine entail_code (C s * (C r * v0)) ?_
  intro x y a ha
  obtain ⟨b, hb, hsb⟩ := hr x y a ha
  obtain ⟨c, hc, htc⟩ := hs x y b hsb
  exact ⟨c, eval_app rfl (eval_app rfl rfl hb) hc, htc⟩

private lemma rel_refl {P : PCA} {α β : Type} (R : α → β → Set P.A) : EffRelEq P R R :=
  ⟨entail_id (fun _ _ _ h => h), entail_id (fun _ _ _ h => h)⟩

private lemma rel_symm {P : PCA} {α β : Type} {R S : α → β → Set P.A}
    (h : EffRelEq P R S) : EffRelEq P S R := ⟨h.2, h.1⟩

private lemma rel_trans {P : PCA} {α β : Type} {R S T : α → β → Set P.A}
    (h : EffRelEq P R S) (k : EffRelEq P S T) : EffRelEq P R T :=
  ⟨entail_trans h.1 k.1, entail_trans k.2 h.2⟩

private lemma entail_comp {P : PCA} {α β γ : Type}
    {F F' : α → β → Set P.A} {G G' : β → γ → Set P.A}
    (hF : Entails P F F') (hG : Entails P G G') : Entails P (Comp P F G) (Comp P F' G') := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨g, hg⟩ := hG
  refine entail_code (pair (C f * first v0) (C g * second v0)) ?_
  rintro x z _ ⟨y, a, b, ha, hb, rfl⟩
  obtain ⟨a', ea, ha'⟩ := hf x y a ha
  obtain ⟨b', eb, hb'⟩ := hg y z b hb
  exact ⟨_, eval_pair (eval_app rfl (eval_first rfl) ea)
    (eval_app rfl (eval_second a b rfl) eb), y, a', b', ha', hb', rfl⟩

private lemma rel_comp {P : PCA} {α β γ : Type}
    {F F' : α → β → Set P.A} {G G' : β → γ → Set P.A}
    (hF : EffRelEq P F F') (hG : EffRelEq P G G') :
    EffRelEq P (Comp P F G) (Comp P F' G') :=
  ⟨entail_comp hF.1 hG.1, entail_comp hF.2 hG.2⟩

private lemma rel_assoc {P : PCA} {α β γ δ : Type}
    (F : α → β → Set P.A) (G : β → γ → Set P.A) (H : γ → δ → Set P.A) :
    EffRelEq P (Comp P (Comp P F G) H) (Comp P F (Comp P G H)) := by
  constructor
  · refine entail_code (pair (first (first v0)) (pair (second (first v0)) (second v0))) ?_
    rintro x w _ ⟨z, _, c, ⟨y, a, b, ha, hb, rfl⟩, hc, rfl⟩
    have ep := eval_first (P := P) (env := input P (pairComb P (pairComb P a b) c))
      (p := v0) rfl
    exact ⟨_, eval_pair (eval_first ep)
      (eval_pair (eval_second a b ep) (eval_second _ c rfl)),
      y, a, _, ha, ⟨z, b, c, hb, hc, rfl⟩, rfl⟩
  · refine entail_code (pair (pair (first v0) (first (second v0))) (second (second v0))) ?_
    rintro x w _ ⟨y, a, _, ha, ⟨z, b, c, hb, hc, rfl⟩, rfl⟩
    have ep := eval_second (env := input P (pairComb P a (pairComb P b c))) (p := v0) a _ rfl
    exact ⟨_, eval_pair (eval_pair (eval_first rfl) (eval_first ep)) (eval_second b c ep),
      z, _, c, ⟨y, a, b, ha, hb, rfl⟩, hc, rfl⟩

private lemma compose_stage {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    {p q : Sigma0Carrier D} {i k : I}
    (hp : D.le p.1 i) (hq : D.le q.1 i) (hi : D.le i k)
    (h : D.g hp p.2 = D.g hq q.2) :
    D.g (D.le_trans hp hi) p.2 = D.g (D.le_trans hq hi) q.2 := by
  rw [← D.g_comp hp hi, ← D.g_comp hq hi, h]

private lemma dirRel_equiv {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    Equivalence (dirRel D) := by
  constructor
  · exact fun p => ⟨p.1, D.le_refl _, D.le_refl _, rfl⟩
  · rintro p q ⟨k, hp, hq, h⟩
    exact ⟨k, hq, hp, h.symm⟩
  · rintro p q r ⟨i, hp, hq, h⟩ ⟨j, hq', hr, h'⟩
    obtain ⟨k, hi, hj⟩ := D.directed i j
    exact ⟨k, D.le_trans hp hi, D.le_trans hr hj,
      (compose_stage D hp hq hi h).trans (compose_stage D hq' hr hj h')⟩

private lemma dir_of_eq {P : PCA} {I : Type} {D : DirectedEffSystem P I}
    {p q : Sigma0Carrier D} (h : Quot.mk (dirRel D) p = Quot.mk (dirRel D) q) :
    dirRel D p q :=
  @Quotient.exact _ ⟨dirRel D, dirRel_equiv D⟩ _ _ h

private lemma stage_eq {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    {p q : Sigma0Carrier D} {i : I} (hp : D.le p.1 i) (hq : D.le q.1 i)
    (h : Quot.mk (dirRel D) p = Quot.mk (dirRel D) q) : D.g hp p.2 = D.g hq q.2 := by
  obtain ⟨j, hp', hq', e⟩ := dir_of_eq h
  obtain ⟨k, hi, hj⟩ := D.directed i j
  apply D.g_inj hi
  rw [D.g_comp hp hi, D.g_comp hq hi]
  exact compose_stage D hp' hq' hj e

private lemma colim_at {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (p q : Sigma0Carrier D) {k : I} (hp : D.le p.1 k) (hq : D.le q.1 k) :
    colimE D (Quot.mk (dirRel D) p) (Quot.mk (dirRel D) q) =
      D.E k (D.g hp p.2) (D.g hq q.2) := by
  ext a
  constructor
  · rintro ⟨i, j, k', x, y, hx, hy, ex, ey, ha⟩
    obtain ⟨l, hk, hk'⟩ := D.directed k k'
    rw [← D.g_preserves_E hk, D.g_comp hp hk, D.g_comp hq hk]
    rw [← stage_eq D (D.le_trans hx hk') (D.le_trans hp hk) ex,
      ← stage_eq D (D.le_trans hy hk') (D.le_trans hq hk) ey]
    rwa [← D.g_comp hx hk', ← D.g_comp hy hk', D.g_preserves_E hk']
  · exact fun ha => ⟨p.1, q.1, k, p.2, q.2, hp, hq, rfl, rfl, ha⟩

private lemma colim_stage {P : PCA} {I : Type} (D : DirectedEffSystem P I) (i : I)
    (x y : D.X i) : colimE D (colimIncl D i x) (colimIncl D i y) = D.E i x y := by
  simpa [colimIncl, D.g_id] using colim_at D ⟨i, x⟩ ⟨i, y⟩ (D.le_refl i) (D.le_refl i)

private lemma arrow_eq {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    {i j : I} (h : D.le i j) (x : D.X i) :
    colimIncl D i x = colimIncl D j (D.g h x) :=
  Quot.sound (show dirRel D ⟨i, x⟩ ⟨j, D.g h x⟩ from
    ⟨j, h, D.le_refl j, (D.g_id j _).symm⟩)

private lemma colim_is_obj {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    IsEffObj P (colimObj D) := by
  obtain ⟨s, hs⟩ := D.sym_uniform
  obtain ⟨t, ht⟩ := D.trans_uniform
  refine ⟨⟨s, ?_⟩, ⟨t, ?_⟩⟩
  · intro x y
    induction x using Quot.inductionOn with | h p =>
    induction y using Quot.inductionOn with | h q =>
    obtain ⟨k, hp, hq⟩ := D.directed p.1 q.1
    change ∀ a, a ∈ colimE D _ _ → ∃ b, _ ∧ b ∈ colimE D _ _
    rw [colim_at D p q hp hq, colim_at D q p hq hp]
    exact hs k _ _
  · intro x y z
    induction x using Quot.inductionOn with | h p =>
    induction y using Quot.inductionOn with | h q =>
    induction z using Quot.inductionOn with | h r =>
    obtain ⟨i, hp', hq'⟩ := D.directed p.1 q.1
    obtain ⟨k, hi, hr⟩ := D.directed i r.1
    let hp := D.le_trans hp' hi
    let hq := D.le_trans hq' hi
    change ∀ a b, a ∈ colimE D _ _ → b ∈ colimE D _ _ → ∃ ta c, _ ∧ _ ∧ c ∈ colimE D _ _
    rw [colim_at D p q hp hq, colim_at D q r hq hr, colim_at D p r hp hr]
    exact ht k _ _ _

private lemma sigma0_same {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (i : I) (x y : D.X i) : (sigma0Obj D).E ⟨i, x⟩ ⟨i, y⟩ = D.E i x y := by
  ext a
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

private lemma sigma1_same {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (i : {q : I × I // D.le q.1 q.2}) (x y : D.X i.1.1) :
    (sigma1Obj D).E ⟨i, x⟩ ⟨i, y⟩ = D.E i.1.1 x y := by
  ext a
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

private lemma sigma0_is_obj {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    IsEffObj P (sigma0Obj D) := by
  obtain ⟨s, hs⟩ := D.sym_uniform
  obtain ⟨t, ht⟩ := D.trans_uniform
  refine ⟨⟨s, ?_⟩, ⟨t, ?_⟩⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ a ⟨e, ha⟩
    change i = j at e
    subst j
    obtain ⟨b, hb, hb'⟩ := hs i x y a ha
    exact ⟨b, hb, rfl, hb'⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ a b ⟨e, ha⟩ ⟨f, hb⟩
    change i = j at e
    change j = k at f
    subst j
    subst k
    obtain ⟨ta, c, hta, hc, hc'⟩ := ht i x y z a b ha hb
    exact ⟨ta, c, hta, hc, rfl, hc'⟩

private lemma diag_left {P : PCA} {X : EffObj P} (hX : IsEffObj P X) :
    Entails P X.E (fun x _ => X.E x x) := by
  obtain ⟨s, hs⟩ := hX.1
  obtain ⟨t, ht⟩ := hX.2
  refine entail_code (C t * v0 * (C s * v0)) ?_
  intro x y a ha
  obtain ⟨b, eb, hb⟩ := hs x y a ha
  obtain ⟨ta, c, eta, ec, hc⟩ := ht x y x a b ha hb
  exact ⟨c, eval_app (eval_app rfl rfl eta) (eval_app rfl rfl eb) ec, hc⟩

private lemma diag_right {P : PCA} {X : EffObj P} (hX : IsEffObj P X) :
    Entails P X.E (fun _ y => X.E y y) := by
  obtain ⟨s, hs⟩ := hX.1
  obtain ⟨t, ht⟩ := hX.2
  refine entail_code (C t * (C s * v0) * v0) ?_
  intro x y a ha
  obtain ⟨b, eb, hb⟩ := hs x y a ha
  obtain ⟨ta, c, eta, ec, hc⟩ := ht y x y b a hb ha
  exact ⟨c, eval_app (eval_app rfl (eval_app rfl rfl eb) eta) rfl ec, hc⟩

private def Tracked {P : PCA} {X Y : EffObj P} (f : X.carrier → Y.carrier) : Prop :=
  ∃ r : P.A, ∀ x x' a, a ∈ X.E x x' →
    ∃ b, P.app r a = some b ∧ b ∈ Y.E (f x) (f x')

private lemma tracked_id {P : PCA} {X Y : EffObj P} {f : X.carrier → Y.carrier}
    (h : ∀ x x', X.E x x' ⊆ Y.E (f x) (f x')) : Tracked f :=
  ⟨idComb P, fun x x' a ha => ⟨a, id_app P a, h x x' ha⟩⟩

private lemma graph_mor {P : PCA} {X Y : EffObj P} {f : X.carrier → Y.carrier}
    (hX : IsEffObj P X) (hY : IsEffObj P Y) (hf : Tracked f) :
    IsEffMorphism P X Y (graphRel P X Y f) := by
  obtain ⟨r, hr⟩ := hf
  obtain ⟨dx, hdx⟩ := diag_right hX
  obtain ⟨dy, hdy⟩ := diag_right hY
  obtain ⟨s, hs⟩ := hY.1
  obtain ⟨t, ht⟩ := hY.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact entail_code (first v0) (by
      rintro x y _ ⟨a, b, ha, hb, rfl⟩
      exact ⟨a, eval_first rfl, ha⟩)
  · refine entail_code (C dy * second v0) ?_
    rintro x y _ ⟨a, b, ha, hb, rfl⟩
    obtain ⟨c, ec, hc⟩ := hdy (f x) y b hb
    exact ⟨c, eval_app rfl (eval_second a b rfl) ec, hc⟩
  · obtain ⟨k, hk⟩ := track3
        (pair (C dx * v2) (C t * (C t * (C s * (C r * v2)) * second v0) * v1))
    refine ⟨k, ?_⟩
    rintro x x' y y' u v _ hu hv ⟨a, b, ha, hb, rfl⟩
    obtain ⟨d, ed, hd⟩ := hdx x x' u hu
    obtain ⟨e, ee, he⟩ := hr x x' u hu
    obtain ⟨e', ee', he'⟩ := hs _ _ e he
    obtain ⟨te', c, ete', ec, hc⟩ := ht _ _ _ e' b he' hb
    obtain ⟨tc, w, etc, ew, hw⟩ := ht _ _ _ c v hc hv
    obtain ⟨k₁, ek₁, hk₁⟩ := hk u
    obtain ⟨k₂, ek₂, hk₂⟩ := hk₁ v
    refine ⟨k₁, k₂, _, ek₁, ek₂, hk₂ _ _ ?_, d, w, hd, hw, rfl⟩
    exact eval_pair (eval_app rfl rfl ed)
      (eval_app (eval_app rfl
        (eval_app (eval_app rfl (eval_app rfl (eval_app rfl rfl ee) ee') ete')
          (eval_second a b rfl) ec) etc) rfl ew)
  · obtain ⟨k, hk⟩ := track2 (C t * (C s * second v1) * second v0)
    refine ⟨k, ?_⟩
    rintro x y y' _ _ ⟨a, b, ha, hb, rfl⟩ ⟨a', b', ha', hb', rfl⟩
    obtain ⟨c, ec, hc⟩ := hs _ _ b hb
    obtain ⟨tc, d, etc, ed, hd⟩ := ht _ _ _ c b' hc hb'
    obtain ⟨k₁, ek₁, hk₁⟩ := hk (pairComb P a b)
    exact ⟨k₁, d, ek₁, hk₁ _ _ (eval_app
      (eval_app rfl (eval_app rfl (eval_second a b rfl) ec) etc)
      (eval_second a' b' rfl) ed), hd⟩
  · obtain ⟨k, hk⟩ := track1 (pair v0 (C r * v0))
    refine ⟨k, fun x a ha => ?_⟩
    obtain ⟨b, eb, hb⟩ := hr x x a ha
    exact ⟨f x, _, hk _ _ (eval_pair rfl (eval_app rfl rfl eb)), a, b, ha, hb, rfl⟩

private lemma graph_comp {P : PCA} {X Y Z : EffObj P}
    {f : X.carrier → Y.carrier} {g : Y.carrier → Z.carrier}
    (hZ : IsEffObj P Z) (hf : Tracked f) (hg : Tracked g) :
    EffRelEq P (Comp P (graphRel P X Y f) (graphRel P Y Z g))
      (graphRel P X Z (g ∘ f)) := by
  obtain ⟨r, hr⟩ := hf
  obtain ⟨s, hs⟩ := hg
  obtain ⟨t, ht⟩ := hZ.2
  constructor
  · refine entail_code (pair (first (first v0))
        (C t * (C s * second (first v0)) * second (second v0))) ?_
    rintro x z _ ⟨y, _, _, ⟨a, b, ha, hb, rfl⟩, ⟨c, d, hc, hd, rfl⟩, rfl⟩
    obtain ⟨e, ee, he⟩ := hs _ _ b hb
    obtain ⟨te, w, ete, ew, hw⟩ := ht _ _ _ e d he hd
    exact ⟨_, eval_pair (eval_first (eval_first rfl))
      (eval_app (eval_app rfl (eval_app rfl (eval_second a b (eval_first rfl)) ee) ete)
        (eval_second c d (eval_second _ _ rfl)) ew), a, w, ha, hw, rfl⟩
  · refine entail_code (pair (pair (first v0) (C r * first v0))
        (pair (C r * first v0) (second v0))) ?_
    rintro x z _ ⟨a, b, ha, hb, rfl⟩
    obtain ⟨c, ec, hc⟩ := hr x x a ha
    have h := eval_app (env := input P (pairComb P a b)) (f := C r) rfl
      (eval_first (p := v0) rfl) ec
    exact ⟨_, eval_pair (eval_pair (eval_first rfl) h) (eval_pair h (eval_second a b rfl)),
      f x, _, _, ⟨a, c, ha, hc, rfl⟩, ⟨c, b, hc, hb, rfl⟩, rfl⟩

private lemma graph_id {P : PCA} {X : EffObj P} (hX : IsEffObj P X) :
    EffRelEq P (graphRel P X X id) X.E := by
  obtain ⟨d, hd⟩ := diag_left hX
  constructor
  · exact entail_code (second v0) (by
      rintro x y _ ⟨a, b, ha, hb, rfl⟩
      exact ⟨b, eval_second a b rfl, hb⟩)
  · refine entail_code (pair (C d * v0) v0) ?_
    intro x y a ha
    obtain ⟨b, eb, hb⟩ := hd x y a ha
    exact ⟨_, eval_pair (eval_app rfl rfl eb) rfl, b, a, hb, ha, rfl⟩

private lemma graph_pull {P : PCA} {X Y Z : EffObj P}
    {f : X.carrier → Y.carrier} {F : Y.carrier → Z.carrier → Set P.A}
    (hY : IsEffObj P Y) (hF : IsEffMorphism P Y Z F)
    (hf : ∀ x, Y.E (f x) (f x) ⊆ X.E x x) :
    EffRelEq P (Comp P (graphRel P X Y f) F) (fun x z => F (f x) z) := by
  obtain ⟨l, hl⟩ := hF.1
  obtain ⟨r, hr⟩ := hF.2.1
  obtain ⟨k, hk⟩ := hF.2.2.1
  obtain ⟨s, hs⟩ := hY.1
  constructor
  · refine entail_code (C k * (C s * second (first v0)) * (C r * second v0) * second v0) ?_
    rintro x z _ ⟨y, _, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
    obtain ⟨b', eb', hb'⟩ := hs _ _ b hb
    obtain ⟨d, ed, hd⟩ := hr y z c hc
    obtain ⟨k₁, k₂, e, ek₁, ek₂, ee, he⟩ := hk y (f x) z z b' d c hb' hd hc
    exact ⟨e, eval_app (eval_app
      (eval_app rfl (eval_app rfl (eval_second a b (eval_first rfl)) eb') ek₁)
      (eval_app rfl (eval_second _ c rfl) ed) ek₂) (eval_second _ c rfl) ee, he⟩
  · refine entail_code (pair (pair (C l * v0) (C l * v0)) v0) ?_
    intro x z a ha
    obtain ⟨b, eb, hb⟩ := hl (f x) z a ha
    exact ⟨_, eval_pair (eval_pair (eval_app rfl rfl eb) (eval_app rfl rfl eb)) rfl,
      f x, _, a, ⟨b, b, hf x hb, hb, rfl⟩, ha, rfl⟩

private abbrev d0Map {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (p : Sigma1Carrier D) : Sigma0Carrier D := ⟨p.1.1.1, p.2⟩

private abbrev d1Map {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (p : Sigma1Carrier D) : Sigma0Carrier D := ⟨p.1.1.2, D.g p.1.2 p.2⟩

private abbrev projMap {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (p : Sigma0Carrier D) : ColimCarrier D := Quot.mk (dirRel D) p

private lemma d0_tracked {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    Tracked (X := sigma1Obj D) (Y := sigma0Obj D) (d0Map D) := by
  apply tracked_id
  rintro ⟨i, x⟩ ⟨j, y⟩ a ⟨e, ha⟩
  change i = j at e
  subst j
  exact ⟨rfl, ha⟩

private lemma d1_tracked {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    Tracked (X := sigma1Obj D) (Y := sigma0Obj D) (d1Map D) := by
  apply tracked_id
  rintro ⟨i, x⟩ ⟨j, y⟩ a ⟨e, ha⟩
  change i = j at e
  subst j
  exact ⟨rfl, by simpa only [D.g_preserves_E] using ha⟩

private lemma proj_tracked {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    Tracked (X := sigma0Obj D) (Y := colimObj D) (projMap D) := by
  apply tracked_id
  rintro ⟨i, x⟩ ⟨j, y⟩ a ⟨e, ha⟩
  change i = j at e
  subst j
  change a ∈ colimE D (colimIncl D i x) (colimIncl D i y)
  rwa [colim_stage]

private lemma proj_diag {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (p : Sigma0Carrier D) : (colimObj D).E (projMap D p) (projMap D p) =
      (sigma0Obj D).E p p := by
  rcases p with ⟨i, x⟩
  exact (colim_stage D i x x).trans (sigma0_same D i x x).symm

private lemma d0_diag {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (p : Sigma1Carrier D) : (sigma0Obj D).E (d0Map D p) (d0Map D p) ⊆
      (sigma1Obj D).E p p := by
  rcases p with ⟨i, x⟩
  rw [sigma0_same, sigma1_same]

private lemma d1_diag {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (p : Sigma1Carrier D) : (sigma0Obj D).E (d1Map D p) (d1Map D p) ⊆
      (sigma1Obj D).E p p := by
  rcases p with ⟨i, x⟩
  rw [sigma0_same, sigma1_same, D.g_preserves_E]

private lemma proj_mor {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    IsEffMorphism P (sigma0Obj D) (colimObj D) (colimProjRel D) :=
  graph_mor (sigma0_is_obj D) (colim_is_obj D) (proj_tracked D)

private lemma proj_coequal {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    EffRelEq P (Comp P (d0Rel D) (colimProjRel D)) (Comp P (d1Rel D) (colimProjRel D)) := by
  have e : projMap D ∘ d0Map D = projMap D ∘ d1Map D := by
    funext p
    exact arrow_eq D p.1.2 p.2
  refine rel_trans (graph_comp (colim_is_obj D) (d0_tracked D) (proj_tracked D)) ?_
  have eg := congrArg (graphRel P (sigma1Obj D) (colimObj D)) e
  exact Eq.mpr (congrArg (fun r => EffRelEq P r (Comp P (d1Rel D) (colimProjRel D))) eg)
    (rel_symm (graph_comp (colim_is_obj D) (d1_tracked D) (proj_tracked D)))

private lemma coequal_transport {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (Y : EffObj P) (F : Sigma0Carrier D → Y.carrier → Set P.A)
    (hF : IsEffMorphism P (sigma0Obj D) Y F)
    (coeq : EffRelEq P (Comp P (d0Rel D) F) (Comp P (d1Rel D) F)) :
    ∃ r : P.A, ∀ (p q : Sigma0Carrier D) (y : Y.carrier) (a : P.A),
      dirRel D p q → a ∈ F p y → ∃ b, P.app r a = some b ∧ b ∈ F q y := by
  have h0 := graph_pull (X := sigma1Obj D) (Y := sigma0Obj D) (Z := Y)
    (f := d0Map D) (sigma0_is_obj D) hF (d0_diag D)
  have h1 := graph_pull (X := sigma1Obj D) (Y := sigma0Obj D) (Z := Y)
    (f := d1Map D) (sigma0_is_obj D) hF (d1_diag D)
  have h := rel_trans (rel_symm h0) (rel_trans coeq h1)
  obtain ⟨f, hf⟩ := h.1
  obtain ⟨g, hg⟩ := h.2
  obtain ⟨r, hr⟩ := track1 (C g * (C f * v0))
  refine ⟨r, ?_⟩
  rintro p q y a ⟨k, hp, hq, e⟩ ha
  let u : Sigma1Carrier D := ⟨⟨(p.1, k), hp⟩, p.2⟩
  let v : Sigma1Carrier D := ⟨⟨(q.1, k), hq⟩, q.2⟩
  have euv : d1Map D u = d1Map D v := congrArg (Sigma.mk k) e
  obtain ⟨b, eb, hb⟩ := hf u y a ha
  have hb' : b ∈ F (d1Map D v) y := euv ▸ hb
  obtain ⟨c, ec, hc⟩ := hg v y b hb'
  exact ⟨c, hr _ _ (eval_app rfl (eval_app rfl rfl eb) ec), hc⟩

private def descend {P : PCA} {I : Type} {D : DirectedEffSystem P I} {Y : EffObj P}
    (F : Sigma0Carrier D → Y.carrier → Set P.A) (x : ColimCarrier D) (y : Y.carrier) : Set P.A :=
  {a | ∃ p, projMap D p = x ∧ a ∈ F p y}

private lemma descend_mor {P : PCA} {I : Type} {D : DirectedEffSystem P I} {Y : EffObj P}
    {F : Sigma0Carrier D → Y.carrier → Set P.A}
    (hF : IsEffMorphism P (sigma0Obj D) Y F)
    (coeq : EffRelEq P (Comp P (d0Rel D) F) (Comp P (d1Rel D) F)) :
    IsEffMorphism P (colimObj D) Y (descend F) := by
  obtain ⟨t, ht⟩ := coequal_transport D Y F hF coeq
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩, ⟨k, hk⟩, ⟨s, hs⟩, ⟨f, hf⟩⟩ := hF
  refine ⟨⟨l, ?_⟩, ⟨r, ?_⟩, ?_, ?_, ⟨f, ?_⟩⟩
  · rintro x y a ⟨p, rfl, ha⟩
    obtain ⟨b, eb, hb⟩ := hl p y a ha
    exact ⟨b, eb, (proj_diag D p).symm ▸ hb⟩
  · rintro x y a ⟨p, rfl, ha⟩
    exact hr p y a ha
  · obtain ⟨j, hj⟩ := track3 (C k * v2 * v1 * (C t * v0))
    refine ⟨j, ?_⟩
    rintro x x' y y' u v a hu hv ⟨p, rfl, ha⟩
    induction x' using Quot.inductionOn with | h q =>
    obtain ⟨i, hp, hq⟩ := D.directed p.1 q.1
    let p' : Sigma0Carrier D := ⟨i, D.g hp p.2⟩
    let q' : Sigma0Carrier D := ⟨i, D.g hq q.2⟩
    have ep : projMap D p = projMap D p' := arrow_eq D hp p.2
    have eq : projMap D q = projMap D q' := arrow_eq D hq q.2
    have hu' : u ∈ (sigma0Obj D).E p' q' :=
      ⟨rfl, colim_at D p q hp hq ▸ hu⟩
    obtain ⟨b, eb, hb⟩ := ht p p' y a (dir_of_eq ep) ha
    obtain ⟨k₁, k₂, c, ek₁, ek₂, ec, hc⟩ := hk p' q' y y' u v b hu' hv hb
    obtain ⟨j₁, ej₁, hj₁⟩ := hj u
    obtain ⟨j₂, ej₂, hj₂⟩ := hj₁ v
    exact ⟨j₁, j₂, c, ej₁, ej₂, hj₂ _ _
      (eval_app (eval_app (eval_app rfl rfl ek₁) rfl ek₂) (eval_app rfl rfl eb) ec),
      q', eq.symm, hc⟩
  · obtain ⟨j, hj⟩ := track2 (C s * v1 * (C t * v0))
    refine ⟨j, ?_⟩
    rintro x y y' a b ⟨p, rfl, ha⟩ ⟨q, eq, hb⟩
    obtain ⟨c, ec, hc⟩ := ht q p y' b (dir_of_eq eq) hb
    obtain ⟨s₁, d, es₁, ed, hd⟩ := hs p y y' a c ha hc
    obtain ⟨j₁, ej₁, hj₁⟩ := hj a
    exact ⟨j₁, d, ej₁, hj₁ _ _ (eval_app (eval_app rfl rfl es₁) (eval_app rfl rfl ec) ed), hd⟩
  · intro x
    induction x using Quot.inductionOn with | h p =>
    intro a ha
    obtain ⟨y, b, eb, hb⟩ := hf p a (proj_diag D p ▸ ha)
    exact ⟨y, b, eb, p, rfl, hb⟩

private lemma proj_pull {P : PCA} {I : Type} (D : DirectedEffSystem P I) {Y : EffObj P}
    {G : ColimCarrier D → Y.carrier → Set P.A} (hG : IsEffMorphism P (colimObj D) Y G) :
    EffRelEq P (Comp P (colimProjRel D) G) (fun p y => G (projMap D p) y) :=
  graph_pull (colim_is_obj D) hG (fun p => (proj_diag D p).le)

private lemma proj_cancel {P : PCA} {I : Type} (D : DirectedEffSystem P I) {Y : EffObj P}
    {G H : ColimCarrier D → Y.carrier → Set P.A}
    (hG : IsEffMorphism P (colimObj D) Y G) (hH : IsEffMorphism P (colimObj D) Y H)
    (h : EffRelEq P (Comp P (colimProjRel D) G) (Comp P (colimProjRel D) H)) :
    EffRelEq P G H := by
  have e := rel_trans (rel_symm (proj_pull D hG)) (rel_trans h (proj_pull D hH))
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := e
  refine ⟨⟨r, ?_⟩, ⟨s, ?_⟩⟩
  · intro x
    induction x using Quot.inductionOn with | h p =>
    exact hr p
  · intro x
    induction x using Quot.inductionOn with | h p =>
    exact hs p

private lemma colim_factor {P : PCA} {I : Type} (D : DirectedEffSystem P I)
    (Y : EffObj P) (F : Sigma0Carrier D → Y.carrier → Set P.A)
    (hF : IsEffMorphism P (sigma0Obj D) Y F)
    (h : EffRelEq P (Comp P (d0Rel D) F) (Comp P (d1Rel D) F)) :
    ∃ B : ColimCarrier D → Y.carrier → Set P.A,
      IsEffMorphism P (colimObj D) Y B ∧ EffRelEq P (Comp P (colimProjRel D) B) F ∧
      ∀ G : ColimCarrier D → Y.carrier → Set P.A,
        IsEffMorphism P (colimObj D) Y G →
        EffRelEq P (Comp P (colimProjRel D) G) F → EffRelEq P G B := by
  have hB := descend_mor hF h
  obtain ⟨t, ht⟩ := coequal_transport D Y F hF h
  have e : EffRelEq P (Comp P (colimProjRel D) (descend F)) F :=
    rel_trans (proj_pull D hB)
      ⟨⟨t, by
         rintro p y a ⟨q, eq, ha⟩
         exact ht q p y a (dir_of_eq eq) ha⟩,
       entail_id (fun p _ _ ha => ⟨p, rfl, ha⟩)⟩
  exact ⟨descend F, hB, e, fun G hg eg => proj_cancel D hg hB (rel_trans eg (rel_symm e))⟩

private lemma mor_comp {P : PCA} {X Y Z : EffObj P}
    {F : X.carrier → Y.carrier → Set P.A} {G : Y.carrier → Z.carrier → Set P.A}
    (hF : IsEffMorphism P X Y F) (hG : IsEffMorphism P Y Z G) :
    IsEffMorphism P X Z (Comp P F G) := by
  obtain ⟨⟨lF, hlF⟩, ⟨rF, hrF⟩, ⟨kF, hkF⟩, ⟨sF, hsF⟩, ⟨tF, htF⟩⟩ := hF
  obtain ⟨_, ⟨rG, hrG⟩, ⟨kG, hkG⟩, ⟨sG, hsG⟩, ⟨tG, htG⟩⟩ := hG
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine entail_code (C lF * first v0) ?_
    rintro x z _ ⟨y, a, b, ha, hb, rfl⟩
    obtain ⟨d, ed, hd⟩ := hlF x y a ha
    exact ⟨d, eval_app rfl (eval_first rfl) ed, hd⟩
  · refine entail_code (C rG * second v0) ?_
    rintro x z _ ⟨y, a, b, ha, hb, rfl⟩
    obtain ⟨d, ed, hd⟩ := hrG y z b hb
    exact ⟨d, eval_app rfl (eval_second a b rfl) ed, hd⟩
  · obtain ⟨k, hk⟩ := track3 (pair
        (C kF * v2 * (C rF * first v0) * first v0)
        (C kG * (C rF * first v0) * v1 * second v0))
    refine ⟨k, ?_⟩
    rintro x x' z z' u v _ hu hv ⟨y, a, b, ha, hb, rfl⟩
    obtain ⟨d, ed, hd⟩ := hrF x y a ha
    obtain ⟨kF₁, kF₂, a', eF₁, eF₂, ea', ha'⟩ := hkF x x' y y u d a hu hd ha
    obtain ⟨kG₁, kG₂, b', eG₁, eG₂, eb', hb'⟩ := hkG y y z z' d v b hd hv hb
    obtain ⟨k₁, ek₁, hk₁⟩ := hk u
    obtain ⟨k₂, ek₂, hk₂⟩ := hk₁ v
    have ee := eval_app (f := C rF) (env := input3 P u v (pairComb P a b)) rfl
      (eval_first (p := v0) rfl) ed
    refine ⟨k₁, k₂, _, ek₁, ek₂, hk₂ _ _ ?_, y, a', b', ha', hb', rfl⟩
    exact eval_pair
      (eval_app (eval_app (eval_app rfl rfl eF₁) ee eF₂) (eval_first rfl) ea')
      (eval_app (eval_app (eval_app rfl ee eG₁) rfl eG₂) (eval_second a b rfl) eb')
  · obtain ⟨k, hk⟩ := track2 (C sG *
        (C kG * (C sF * first v1 * first v0) * (C rG * second v1) * second v1) *
        second v0)
    refine ⟨k, ?_⟩
    rintro x z z' _ _ ⟨y, a, b, ha, hb, rfl⟩ ⟨y', a', b', ha', hb', rfl⟩
    obtain ⟨sF₁, u, esF₁, eu, hu⟩ := hsF x y y' a a' ha ha'
    obtain ⟨v, ev, hv⟩ := hrG y z b hb
    obtain ⟨kG₁, kG₂, c, eG₁, eG₂, ec, hc⟩ := hkG y y' z z u v b hu hv hb
    obtain ⟨sG₁, d, esG₁, ed, hd⟩ := hsG y' z z' c b' hc hb'
    obtain ⟨k₁, ek₁, hk₁⟩ := hk (pairComb P a b)
    refine ⟨k₁, d, ek₁, hk₁ _ _ ?_, hd⟩
    have eb := eval_second (p := v1) (env := input2 P (pairComb P a b) (pairComb P a' b')) a b rfl
    have eU := eval_app (eval_app (f := C sF) rfl (eval_first (p := v1) rfl) esF₁)
      (eval_first (p := v0) (env := input2 P (pairComb P a b) (pairComb P a' b')) rfl) eu
    exact eval_app (eval_app rfl
      (eval_app (eval_app (eval_app rfl eU eG₁) (eval_app rfl eb ev) eG₂) eb ec) esG₁)
      (eval_second a' b' rfl) ed
  · obtain ⟨k, hk⟩ := track1 (pair (C tF * v0) (C tG * (C rF * (C tF * v0))))
    refine ⟨k, fun x a ha => ?_⟩
    obtain ⟨y, b, eb, hb⟩ := htF x a ha
    obtain ⟨c, ec, hc⟩ := hrF x y b hb
    obtain ⟨z, d, ed, hd⟩ := htG y c hc
    exact ⟨z, _, hk _ _ (eval_pair (eval_app rfl rfl eb)
      (eval_app rfl (eval_app rfl (eval_app rfl rfl eb) ec) ed)), y, b, d, hb, hd, rfl⟩

private lemma rel_unit_left {P : PCA} {X Y : EffObj P}
    {F : X.carrier → Y.carrier → Set P.A} (hX : IsEffObj P X)
    (hF : IsEffMorphism P X Y F) : EffRelEq P (Comp P X.E F) F :=
  rel_trans (rel_comp (rel_symm (graph_id hX)) (rel_refl F))
    (graph_pull (X := X) (f := id) hX hF (fun _ _ h => h))

private lemma rel_unit_right {P : PCA} {X Y : EffObj P}
    {F : X.carrier → Y.carrier → Set P.A} (hF : IsEffMorphism P X Y F) :
    EffRelEq P (Comp P F Y.E) F := by
  obtain ⟨l, hl⟩ := hF.1
  obtain ⟨r, hr⟩ := hF.2.1
  obtain ⟨k, hk⟩ := hF.2.2.1
  constructor
  · refine entail_code (C k * (C l * first v0) * second v0 * first v0) ?_
    rintro x z _ ⟨y, a, b, ha, hb, rfl⟩
    obtain ⟨u, eu, hu⟩ := hl x y a ha
    obtain ⟨k₁, k₂, d, ek₁, ek₂, ed, hd⟩ := hk x x y z u b a hu hb ha
    exact ⟨d, eval_app
      (eval_app (eval_app rfl (eval_app rfl (eval_first rfl) eu) ek₁)
        (eval_second a b rfl) ek₂) (eval_first rfl) ed, hd⟩
  · refine entail_code (pair v0 (C r * v0)) ?_
    intro x y a ha
    obtain ⟨b, eb, hb⟩ := hr x y a ha
    exact ⟨_, eval_pair rfl (eval_app rfl rfl eb), y, a, b, ha, hb, rfl⟩

private lemma sigma1_is_obj {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    IsEffObj P (sigma1Obj D) := by
  obtain ⟨s, hs⟩ := D.sym_uniform
  obtain ⟨t, ht⟩ := D.trans_uniform
  refine ⟨⟨s, ?_⟩, ⟨t, ?_⟩⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ a ⟨e, ha⟩
    change i = j at e
    subst j
    obtain ⟨b, hb, hb'⟩ := hs i.1.1 x y a ha
    exact ⟨b, hb, rfl, hb'⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ a b ⟨e, ha⟩ ⟨f, hb⟩
    change i = j at e
    change j = k at f
    subst j
    subst k
    obtain ⟨ta, c, hta, hc, hc'⟩ := ht i.1.1 x y z a b ha hb
    exact ⟨ta, c, hta, hc, rfl, hc'⟩

private lemma d0_mor {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    IsEffMorphism P (sigma1Obj D) (sigma0Obj D) (d0Rel D) :=
  graph_mor (sigma1_is_obj D) (sigma0_is_obj D) (d0_tracked D)

private lemma d1_mor {P : PCA} {I : Type} (D : DirectedEffSystem P I) :
    IsEffMorphism P (sigma1Obj D) (sigma0Obj D) (d1Rel D) :=
  graph_mor (sigma1_is_obj D) (sigma0_is_obj D) (d1_tracked D)

private lemma inverse_square {P : PCA} {X X' Y Y' : EffObj P}
    {A : X.carrier → Y.carrier → Set P.A} {A' : X'.carrier → Y'.carrier → Set P.A}
    {U : X.carrier → X'.carrier → Set P.A} {V : Y.carrier → Y'.carrier → Set P.A}
    {U' : X'.carrier → X.carrier → Set P.A} {V' : Y'.carrier → Y.carrier → Set P.A}
    (hX' : IsEffObj P X') (hA : IsEffMorphism P X Y A) (hA' : IsEffMorphism P X' Y' A')
    (hU' : EffRelEq P (Comp P U' U) X'.E) (hV' : EffRelEq P (Comp P V V') Y.E)
    (sq : EffRelEq P (Comp P A V) (Comp P U A')) :
    EffRelEq P (Comp P A' V') (Comp P U' A) := by
  have e₁ : EffRelEq P A' (Comp P U' (Comp P U A')) :=
    rel_trans (rel_symm (rel_unit_left hX' hA'))
      (rel_trans (rel_comp (rel_symm hU') (rel_refl A')) (rel_assoc U' U A'))
  have e₂ : EffRelEq P (Comp P U' (Comp P U A')) (Comp P U' (Comp P A V)) :=
    rel_comp (rel_refl U') (rel_symm sq)
  have e₃ : EffRelEq P (Comp P (Comp P U' (Comp P A V)) V') (Comp P U' A) :=
    rel_trans (rel_assoc U' (Comp P A V) V')
      (rel_comp (rel_refl U') (rel_trans (rel_assoc A V V')
        (rel_trans (rel_comp (rel_refl A) hV') (rel_unit_right hA))))
  exact rel_trans (rel_comp (rel_trans e₁ e₂) (rel_refl V')) e₃

private lemma transport_coeq {P : PCA} {I : Type} (D D' : DirectedEffSystem P I)
    {V : Sigma0Carrier D → Sigma0Carrier D' → Set P.A}
    {U : Sigma1Carrier D → Sigma1Carrier D' → Set P.A}
    (e0 : EffRelEq P (Comp P (d0Rel D) V) (Comp P U (d0Rel D')))
    (e1 : EffRelEq P (Comp P (d1Rel D) V) (Comp P U (d1Rel D'))) :
    EffRelEq P (Comp P (d0Rel D) (Comp P V (colimProjRel D')))
      (Comp P (d1Rel D) (Comp P V (colimProjRel D'))) := by
  let Q := colimProjRel D'
  have move (A : Sigma1Carrier D → Sigma0Carrier D → Set P.A)
      (A' : Sigma1Carrier D' → Sigma0Carrier D' → Set P.A)
      (e : EffRelEq P (Comp P A V) (Comp P U A')) :
      EffRelEq P (Comp P A (Comp P V Q)) (Comp P U (Comp P A' Q)) :=
    rel_trans (rel_symm (rel_assoc A V Q))
      (rel_trans (rel_comp e (rel_refl Q)) (rel_assoc U A' Q))
  exact rel_trans (move _ _ e0)
    (rel_trans (rel_comp (rel_refl U) (proj_coequal D')) (rel_symm (move _ _ e1)))

private lemma factor_inv {P : PCA} {I : Type} (D D' : DirectedEffSystem P I)
    {V : Sigma0Carrier D → Sigma0Carrier D' → Set P.A}
    {W : Sigma0Carrier D' → Sigma0Carrier D → Set P.A}
    {B : ColimCarrier D → ColimCarrier D' → Set P.A}
    {C' : ColimCarrier D' → ColimCarrier D → Set P.A}
    (hB : IsEffMorphism P (colimObj D) (colimObj D') B)
    (hC : IsEffMorphism P (colimObj D') (colimObj D) C')
    (eB : EffRelEq P (Comp P (colimProjRel D) B) (Comp P V (colimProjRel D')))
    (eC : EffRelEq P (Comp P (colimProjRel D') C') (Comp P W (colimProjRel D)))
    (eVW : EffRelEq P (Comp P V W) (sigma0Obj D).E) :
    EffRelEq P (Comp P B C') (colimObj D).E := by
  let Q := colimProjRel D
  let Q' := colimProjRel D'
  have hm := proj_mor D
  have e : EffRelEq P (Comp P Q (Comp P B C')) Q :=
    rel_trans (rel_symm (rel_assoc Q B C'))
      (rel_trans (rel_comp eB (rel_refl C'))
        (rel_trans (rel_assoc V Q' C')
          (rel_trans (rel_comp (rel_refl V) eC)
            (rel_trans (rel_symm (rel_assoc V W Q))
              (rel_trans (rel_comp eVW (rel_refl Q)) (rel_unit_left (sigma0_is_obj D) hm))))))
  have hg : IsEffMorphism P (colimObj D) (colimObj D) (graphRel P (colimObj D) (colimObj D) id) :=
    graph_mor (colim_is_obj D) (colim_is_obj D) (tracked_id (fun _ _ _ h => h))
  have eg := graph_id (colim_is_obj D)
  have e' := rel_trans (rel_comp (rel_refl Q) eg) (rel_unit_right hm)
  exact rel_trans (proj_cancel D (mor_comp hB hC) hg (rel_trans e (rel_symm e'))) eg

private lemma scott_step {P : PCA} (n z f : P.A) :
    ∃ q, P.app (scottSucc P n) z = some q ∧
      ∀ v, P.app f n = some v → P.app q f = some v := by
  refine ⟨P.s2 (idComb P) (P.k1 n), P.app_k1 _ _, fun v h => ?_⟩
  exact P.app_s2 _ _ _ _ _ _ (id_app P f) (P.app_k1 _ _) h

private lemma scott_ne_zero {P : PCA} {x y : P.A} (hne : x ≠ y) (n : Nat) :
    scottNum P 0 ≠ scottNum P (n + 1) := by
  intro e
  obtain ⟨q, eq, hq⟩ := scott_step (scottNum P n) x (P.k1 y)
  have ez : P.app (scottNum P 0) x = some (P.k1 x) := P.app_k x
  have es : P.app (scottNum P (n + 1)) x = some q := eq
  have eq' : P.k1 x = q := Option.some.inj (ez.symm.trans (e.symm ▸ es))
  have ey : P.app q (P.k1 y) = some y := hq _ (P.app_k1 _ _)
  exact hne (Option.some.inj ((P.app_k1 x (P.k1 y)).symm.trans (eq'.symm ▸ ey)))

private lemma scott_inj {P : PCA} {x y : P.A} (hne : x ≠ y) :
    Function.Injective (scottNum P) := by
  intro i
  induction i with
  | zero =>
    intro j e
    cases j with
    | zero => rfl
    | succ j => exact (scott_ne_zero hne j e).elim
  | succ i ih =>
    intro j e
    cases j with
    | zero => exact (scott_ne_zero hne i e.symm).elim
    | succ j =>
      obtain ⟨q, eq, hq⟩ := scott_step (scottNum P i) P.k (idComb P)
      obtain ⟨r, er, hr⟩ := scott_step (scottNum P j) P.k (idComb P)
      have eq' : P.app (scottNum P (i + 1)) P.k = some q := eq
      have er' : P.app (scottNum P (j + 1)) P.k = some r := er
      have e' : q = r := Option.some.inj (eq'.symm.trans (e.symm ▸ er'))
      apply congrArg Nat.succ
      apply ih
      exact Option.some.inj ((hq _ (id_app P _)).symm.trans (e'.symm ▸ hr _ (id_app P _)))

private lemma scott_finite (P : PCA) (n : Nat) (out : Nat → P.A) :
    ∃ r, ∀ i, i < n → P.app r (scottNum P i) = some (out i) := by
  induction n generalizing out with
  | zero => exact ⟨P.k, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih (fun i => out (i + 1))
    obtain ⟨r, hr⟩ := track1 (v0 * C (out 0) * C f)
    refine ⟨r, fun i hi => hr _ _ ?_⟩
    cases i with
    | zero => exact eval_app (eval_app rfl rfl (P.app_k _)) rfl (P.app_k1 _ _)
    | succ i =>
      obtain ⟨q, eq, hq⟩ := scott_step (scottNum P i) (out 0) f
      exact eval_app (eval_app rfl rfl eq) rfl (hq _ (hf i (Nat.lt_of_succ_lt_succ hi)))

private noncomputable def permute (b : Nat → Prop) (i : Nat) : Nat := by
  classical
  exact if b (i / 2) then 2 * (i / 2) + (1 - i % 2) else i

private lemma permute_block (b : Nat → Prop) (i : Nat) :
    permute b i / 2 = i / 2 := by
  classical
  unfold permute
  split <;> omega

private lemma permute_even (b : Nat → Prop) (i : Nat) :
    (b i → permute b (2 * i) = 2 * i + 1) ∧
    (¬ b i → permute b (2 * i) = 2 * i) := by
  classical
  have hdiv : 2 * i / 2 = i := by omega
  have hmod : (2 * i) % 2 = 0 := by omega
  exact ⟨fun h => by simp [permute, hdiv, hmod, h], fun h => by simp [permute, hdiv, h]⟩

private lemma permute_invol (b : Nat → Prop) (i : Nat) :
    permute b (permute b i) = i := by
  classical
  have h := permute_block b i
  by_cases hb : b (i / 2)
  · calc
      permute b (permute b i) = 2 * (i / 2) + (1 - permute b i % 2) := by
        rw [permute, h, if_pos hb]
      _ = i := by simp only [permute, if_pos hb]; omega
  · have e : permute b i = i := by simp [permute, hb]
    rw [e, e]

private noncomputable def permuteFin (b : Nat → Prop) (m : Nat) (u : Fin (2 * m)) :
    Fin (2 * m) :=
  ⟨permute b u.val, by have h := permute_block b u.val; have hu := u.isLt; omega⟩

private lemma permuteFin_invol (b : Nat → Prop) (m : Nat) :
    permuteFin b m ∘ permuteFin b m = id := by
  funext x
  exact Fin.ext (permute_invol b x.val)

private lemma fin_is_obj (P : PCA) (m : Nat) : IsEffObj P (finAsmObj P m) := by
  obtain ⟨s, hs⟩ := (finAsmSystem P).sym_uniform
  obtain ⟨t, ht⟩ := (finAsmSystem P).trans_uniform
  exact ⟨⟨s, hs m⟩, ⟨t, ht m⟩⟩

private lemma permute_tracked (P : PCA) (b : Nat → Prop) (m : Nat) :
    Tracked (X := finAsmObj P m) (Y := finAsmObj P m) (permuteFin b m) := by
  obtain ⟨r, hr⟩ := scott_finite P (2 * m) (scottNum P ∘ permute b)
  refine ⟨r, ?_⟩
  rintro u v a ⟨e, ea⟩
  subst v
  subst a
  exact ⟨_, hr u.val u.isLt, rfl, rfl⟩

private lemma fin_incl_tracked (P : PCA) {m n : Nat} (hmn : m ≤ n) :
    Tracked (X := finAsmObj P m) (Y := finAsmObj P n) (finIncl hmn) :=
  tracked_id (fun x y => ((finAsmSystem P).g_preserves_E hmn x y).ge)

private lemma fin_colim_tracked (P : PCA) (m : Nat) :
    Tracked (X := finAsmObj P m) (Y := colimObj (finAsmSystem P))
      (colimIncl (finAsmSystem P) m) :=
  tracked_id (fun x y => (colim_stage (finAsmSystem P) m x y).ge)

private lemma fin_colim_eq {P : PCA} {m : Nat} {x : Fin (2 * m)}
    {y : ColimCarrier (finAsmSystem P)} {a : P.A}
    (ha : a ∈ colimE (finAsmSystem P) (colimIncl (finAsmSystem P) m x) y) :
    colimIncl (finAsmSystem P) m x = y := by
  induction y using Quot.inductionOn with | h p =>
  obtain ⟨n, y⟩ := p
  let D := finAsmSystem P
  have hx : D.le m (max m n) := Nat.le_max_left _ _
  have hy : D.le n (max m n) := Nat.le_max_right _ _
  have hs := colim_at D ⟨m, x⟩ ⟨n, y⟩ hx hy
  have h : a ∈ D.E (max m n) (D.g hx x) (D.g hy y) := hs ▸ ha
  exact Quot.sound (show dirRel D ⟨m, x⟩ ⟨n, y⟩ from ⟨_, hx, hy, h.1⟩)

private noncomputable def stagePerm (P : PCA) (b : Nat → Prop) (m : Nat) :
    Fin (2 * m) → Fin (2 * m) → Set P.A :=
  graphRel P (finAsmObj P m) (finAsmObj P m) (permuteFin b m)

private lemma stagePerm_iso (P : PCA) (b : Nat → Prop) (m : Nat) :
    IsEffIso P (finAsmObj P m) (finAsmObj P m) (stagePerm P b m) := by
  have ht := permute_tracked P b m
  have ho := fin_is_obj P m
  have hm := graph_mor ho ho ht
  have e := graph_comp ho ht ht
  have e' := congrArg (graphRel P (finAsmObj P m) (finAsmObj P m)) (permuteFin_invol b m)
  have e'' := rel_trans e (Eq.mpr (congrArg (fun R => EffRelEq P R (finAsmObj P m).E) e')
    (graph_id ho))
  exact ⟨hm, stagePerm P b m, hm, e'', e''⟩

private lemma stagePerm_compatible (P : PCA) (b : Nat → Prop) (m n : Nat) (hmn : m ≤ n) :
    EffRelEq P (Comp P (stagePerm P b m) (graphRel P (finAsmObj P m) (finAsmObj P n) (finIncl hmn)))
      (Comp P (graphRel P (finAsmObj P m) (finAsmObj P n) (finIncl hmn)) (stagePerm P b n)) := by
  have ho := fin_is_obj P n
  have hf := fin_incl_tracked P hmn
  have e1 := graph_comp ho (permute_tracked P b m) hf
  have e2 := graph_comp ho hf (permute_tracked P b n)
  have e : finIncl hmn ∘ permuteFin b m = permuteFin b n ∘ finIncl hmn := by
    funext x
    exact Fin.ext rfl
  have e' := congrArg (graphRel P (finAsmObj P m) (finAsmObj P n)) e
  exact rel_trans e1
    (Eq.mpr (congrArg (fun R => EffRelEq P R (Comp P
      (graphRel P (finAsmObj P m) (finAsmObj P n) (finIncl hmn)) (stagePerm P b n))) e')
      (rel_symm e2))

private lemma stagePerm_extension_tracks (P : PCA) (b : Nat → Prop)
    (H : ColimCarrier (finAsmSystem P) → ColimCarrier (finAsmSystem P) → Set P.A)
    (hH : IsEffMorphism P (colimObj (finAsmSystem P)) (colimObj (finAsmSystem P)) H)
    (eH : ∀ m, EffRelEq P
      (Comp P (graphRel P (finAsmObj P m) (colimObj (finAsmSystem P)) (colimIncl (finAsmSystem P) m)) H)
      (Comp P (stagePerm P b m)
        (graphRel P (finAsmObj P m) (colimObj (finAsmSystem P)) (colimIncl (finAsmSystem P) m)))) :
    ∃ r : P.A, ∀ i, P.app r (scottNum P i) = some (scottNum P (permute b i)) := by
  let D := finAsmSystem P
  obtain ⟨k, hk⟩ := hH.2.1
  obtain ⟨t, ht⟩ := hH.2.2.2.2
  obtain ⟨r, hr⟩ := track1 (C k * (C t * v0))
  refine ⟨r, fun i => ?_⟩
  let m := i + 1
  let u : Fin (2 * m) := ⟨i, by dsimp [m]; omega⟩
  let x := colimIncl D m u
  have hx : scottNum P i ∈ (colimObj D).E x x := by
    change scottNum P i ∈ colimE D (colimIncl D m u) (colimIncl D m u)
    exact (colim_stage D m u u).symm ▸
      (show scottNum P i ∈ D.E m u u from ⟨rfl, rfl⟩)
  obtain ⟨y, a, ea, ha⟩ := ht x _ hx
  have pull := graph_pull (X := finAsmObj P m) (Y := colimObj D) (Z := colimObj D)
    (f := colimIncl D m) (colim_is_obj D) hH (fun w => (colim_stage D m w w).le)
  have gf := graph_comp (colim_is_obj D) (permute_tracked P b m) (fin_colim_tracked P m)
  have rel := rel_trans (rel_symm pull) (rel_trans (eH m) gf)
  obtain ⟨j, hj⟩ := rel.1
  obtain ⟨_, _, _, c, _, hc, _⟩ := hj u y a ha
  have ey : colimIncl D m (permuteFin b m u) = y := fin_colim_eq (a := c) hc
  obtain ⟨d, ed, hd⟩ := hk x y a ha
  have hd' : d ∈ colimE D (colimIncl D m (permuteFin b m u)) (colimIncl D m (permuteFin b m u)) :=
    ey.symm ▸ hd
  have hd'' : d ∈ D.E m (permuteFin b m u) (permuteFin b m u) :=
    colim_stage D m (permuteFin b m u) (permuteFin b m u) ▸ hd'
  have de : d = scottNum P (permute b i) := hd''.2
  exact hr _ _ (eval_app rfl (eval_app rfl rfl ea) (de ▸ ed))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_448131.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro P ⟨x, y, hxy⟩ ⟨enum, henum⟩
    let b (j : Nat) : Prop :=
      P.app (enum j) (scottNum P (2 * j)) = some (scottNum P (2 * j))
    refine ⟨stagePerm P b, stagePerm_iso P b, stagePerm_compatible P b, ?_⟩
    rintro ⟨H, hH, eH⟩
    obtain ⟨r, hr⟩ := stagePerm_extension_tracks P b H hH eH
    obtain ⟨j, ej⟩ := henum r
    have e := hr (2 * j)
    by_cases hb : b j
    · have h := (permute_even b j).1 hb
      rw [← ej, h] at e
      have hb' : P.app (enum j) (scottNum P (2 * j)) = some (scottNum P (2 * j)) := hb
      have en := scott_inj hxy (Option.some.inj (hb'.symm.trans e))
      omega
    · have h := (permute_even b j).2 hb
      rw [← ej, h] at e
      exact hb e
  · intro P I D
    exact ⟨colim_is_obj D, proj_mor D, proj_coequal D, fun Y _ F hf h => colim_factor D Y F hf h⟩
  · intro P I D D' V U hV hU e0 e1
    obtain ⟨hV, W, hW, eVW, eWV⟩ := hV
    obtain ⟨hU, T, hT, eUT, eTU⟩ := hU
    have e0' := inverse_square (sigma1_is_obj D') (d0_mor D) (d0_mor D') eTU eVW e0
    have e1' := inverse_square (sigma1_is_obj D') (d1_mor D) (d1_mor D') eTU eVW e1
    obtain ⟨B, hB, eB, un⟩ := colim_factor D (colimObj D') _
      (mor_comp hV (proj_mor D')) (transport_coeq D D' e0 e1)
    obtain ⟨C', hC, eC, _⟩ := colim_factor D' (colimObj D) _
      (mor_comp hW (proj_mor D)) (transport_coeq D' D e0' e1')
    exact ⟨B, ⟨hB, C', hC, factor_inv D D' hB hC eB eC eVW,
      factor_inv D' D hC hB eC eB eWV⟩, eB, un⟩
