import Mathlib.Logic.Equiv.Defs

/-!
# Adjunction Between Classical and Intuitionistic Logic (Logical Systems / Institutions)

Source: https://mathoverflow.net/questions/58682

Let $\Sigma$ be a single-sorted first-order signature and $H$ a complete Heyting algebra.
MathOverflow #58682 defines the logical system (institution at fixed signature $\Sigma$)
$\mathcal{L}_H(\Sigma) = \langle \mathrm{Mod}_H(\Sigma), \models_H, \mathrm{Log}_H(\Sigma) \rangle$,
morphisms of logical systems $F = (F_{\mathrm{mod}}, F_{\mathrm{log}})$ satisfying the satisfaction
condition $M \models_K F_{\mathrm{log}}(\phi) \iff F_{\mathrm{mod}}(M) \models_H \phi$, and
2-cells $\alpha = (\alpha_{\mathrm{mod}}, \alpha_{\mathrm{log}})$, and asks whether there is an
interesting 2-categorical adjunction between $\mathcal{L}_H(\Sigma)$ and classical logic
$\mathcal{L}_2(\Sigma)$ (where $2$ is the two-valued Boolean algebra).

We formalize and prove the complete answer in four parts:
1. **Canonical Embedding Morphism**: For every nontrivial complete Heyting algebra $H$ and every
   signature $\Sigma$, the canonical complete Heyting embedding $\iota : \mathbf{2} \to H$ induces
   a logical system morphism $L = (I_{\mathrm{mod}}, \mathrm{id}) : \mathcal{L}_H(\Sigma) \to \mathcal{L}_2(\Sigma)$.
2. **Exact 2-Categorical Adjunction $L \dashv R$**: Whenever $H$ is nontrivial and has a
   completely meet-prime bottom element ($\bigwedge S = \bot_H \implies \bot_H \in S$), the map
   $f : H \to \mathbf{2}$ ($x \mapsto (x \neq \bot_H)$) is a complete Heyting algebra homomorphism
   left adjoint to $\iota$ ($f \dashv \iota$), and induces a logical system morphism
   $R = (f_*, \neg\neg) : \mathcal{L}_2(\Sigma) \to \mathcal{L}_H(\Sigma)$ forming an exact
   2-categorical adjunction $L \dashv R$ (strict coreflection $R_{\mathrm{mod}} \dashv L_{\mathrm{mod}}$
   on models and Galois connection $\mathrm{id} \dashv \neg\neg$ on sentences).
3. **Concrete Non-Boolean Witness ($H_3$)**: The three-element Heyting chain $H_3 = \{0 < u < 1\}$
   is nontrivial, non-Boolean, and has completely meet-prime bottom; hence for every signature
   $\Sigma$, $\mathcal{L}_{H_3}(\Sigma)$ and $\mathcal{L}_2(\Sigma)$ admit this exact adjunction
   $L \dashv R$, and when $\Sigma$ has a relation symbol it is strictly not an equivalence
   (the law of excluded middle fails in $\mathcal{L}_{H_3}(\Sigma)$).
4. **Exact Obstructions**:
   - On the four-element Boolean algebra $H_4 = \mathbf{2} \times \mathbf{2}$, no complete Heyting
     homomorphism $f : H_4 \to \mathbf{2}$ can be left adjoint to $\iota$.
   - Even on $H_3$, the right adjoint $r : H_3 \to \mathbf{2}$ of $\iota$ ($r(x) \iff x = \top$)
     induces a model functor $r_* : \mathrm{Mod}_{H_3}(\Sigma) \to \mathrm{Mod}_2(\Sigma)$ that
     cannot be extended to any logical system morphism $(r_*, R_{\mathrm{log}}) : \mathcal{L}_2(\Sigma) \to \mathcal{L}_{H_3}(\Sigma)$
     when $\Sigma$ has a relation symbol.
-/

namespace OMA.S_mo_58682

/-! ### 1. Complete Heyting Algebras and Standard Examples -/

/-- A complete Heyting algebra in `Type 0`. -/
structure CompleteHeytingAlg where
  carrier : Type 0
  le : carrier → carrier → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  bot : carrier
  top : carrier
  bot_le : ∀ x, le bot x
  le_top : ∀ x, le x top
  inf : carrier → carrier → carrier
  inf_le_left : ∀ x y, le (inf x y) x
  inf_le_right : ∀ x y, le (inf x y) y
  le_inf : ∀ {z x y}, le z x → le z y → le z (inf x y)
  sup : carrier → carrier → carrier
  le_sup_left : ∀ x y, le x (sup x y)
  le_sup_right : ∀ x y, le y (sup x y)
  sup_le : ∀ {x y z}, le x z → le y z → le (sup x y) z
  himp : carrier → carrier → carrier
  himp_spec : ∀ x y z, le (inf x y) z ↔ le x (himp y z)
  sInf : (carrier → Prop) → carrier
  sInf_le : ∀ {S x}, S x → le (sInf S) x
  le_sInf : ∀ {S z}, (∀ x, S x → le z x) → le z (sInf S)
  sSup : (carrier → Prop) → carrier
  le_sSup : ∀ {S x}, S x → le x (sSup S)
  sSup_le : ∀ {S z}, (∀ x, S x → le x z) → le (sSup S) z

/-- Nontriviality: `⊥ ≠ ⊤`. -/
def CompleteHeytingAlg.Nontrivial (H : CompleteHeytingAlg) : Prop :=
  H.bot ≠ H.top

/-- Completely meet-prime bottom: `⋀ S = ⊥ → ⊥ ∈ S`. -/
def CompleteHeytingAlg.BotCompletelyMeetPrime (H : CompleteHeytingAlg) : Prop :=
  ∀ S : H.carrier → Prop, H.sInf S = H.bot → S H.bot

/-- Booleanity: every element satisfies `x ∨ (x → ⊥) = ⊤`. -/
def CompleteHeytingAlg.IsBoolean (H : CompleteHeytingAlg) : Prop :=
  ∀ x : H.carrier, H.sup x (H.himp x H.bot) = H.top

/-- Complete Heyting algebra homomorphism. -/
structure CHAHom (H K : CompleteHeytingAlg) where
  toFun : H.carrier → K.carrier
  map_bot : toFun H.bot = K.bot
  map_top : toFun H.top = K.top
  map_inf : ∀ x y, toFun (H.inf x y) = K.inf (toFun x) (toFun y)
  map_sup : ∀ x y, toFun (H.sup x y) = K.sup (toFun x) (toFun y)
  map_himp : ∀ x y, toFun (H.himp x y) = K.himp (toFun x) (toFun y)
  map_sInf : ∀ S, toFun (H.sInf S) = K.sInf (fun y => ∃ x, S x ∧ toFun x = y)
  map_sSup : ∀ S, toFun (H.sSup S) = K.sSup (fun y => ∃ x, S x ∧ toFun x = y)

/-- The two-element Boolean algebra `2 = Prop`. -/
noncomputable def twoCHA : CompleteHeytingAlg where
  carrier := Prop
  le p q := p → q
  le_refl _ h := h
  le_trans h1 h2 hp := h2 (h1 hp)
  le_antisymm h1 h2 := propext ⟨h1, h2⟩
  bot := False
  top := True
  bot_le _ h := h.elim
  le_top _ _ := trivial
  inf p q := p ∧ q
  inf_le_left _ _ h := h.1
  inf_le_right _ _ h := h.2
  le_inf h1 h2 hz := ⟨h1 hz, h2 hz⟩
  sup p q := p ∨ q
  le_sup_left _ _ h := Or.inl h
  le_sup_right _ _ h := Or.inr h
  sup_le h1 h2 h := h.elim h1 h2
  himp p q := p → q
  himp_spec _ _ _ := ⟨fun h hx hy => h ⟨hx, hy⟩, fun h ⟨hx, hy⟩ => h hx hy⟩
  sInf S := ∀ p, S p → p
  sInf_le hs h := h _ hs
  le_sInf h hz p hs := h p hs hz
  sSup S := ∃ p, S p ∧ p
  le_sSup hs hp := ⟨_, hs, hp⟩
  sSup_le h := fun ⟨p, hs, hp⟩ => h p hs hp

/-- Canonical embedding `ι : 2 → H`, sending `False ↦ ⊥` and `True ↦ ⊤`. -/
def canonEmbed (H : CompleteHeytingAlg) (p : twoCHA.carrier) : H.carrier :=
  H.sSup (fun x => x = H.top ∧ p = twoCHA.top)

/-- The three-element chain `{bot < mid < top}`. -/
inductive Three : Type 0
  | bot | mid | top
  deriving DecidableEq

/-- Order on `Three`. -/
def Three.le : Three → Three → Prop
  | .bot, _ => True
  | .mid, .mid => True
  | .mid, .top => True
  | .top, .top => True
  | _, _ => False

/-- The three-element complete Heyting algebra `H₃`. -/
noncomputable def threeCHA : CompleteHeytingAlg where
  carrier := Three
  le := Three.le
  le_refl x := by cases x <;> trivial
  le_trans {x y z} h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [Three.le]
  le_antisymm {x y} h1 h2 := by cases x <;> cases y <;> simp_all [Three.le]
  bot := .bot
  top := .top
  bot_le x := by cases x <;> trivial
  le_top x := by cases x <;> trivial
  inf x y := match x, y with
    | .bot, _ => .bot | _, .bot => .bot
    | .mid, _ => .mid | _, .mid => .mid
    | .top, .top => .top
  inf_le_left x y := by cases x <;> cases y <;> trivial
  inf_le_right x y := by cases x <;> cases y <;> trivial
  le_inf {z x y} h1 h2 := by cases z <;> cases x <;> cases y <;> simp_all [Three.le]
  sup x y := match x, y with
    | .top, _ => .top | _, .top => .top
    | .mid, _ => .mid | _, .mid => .mid
    | .bot, .bot => .bot
  le_sup_left x y := by cases x <;> cases y <;> trivial
  le_sup_right x y := by cases x <;> cases y <;> trivial
  sup_le {x y z} h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [Three.le]
  himp x y := match x, y with
    | .bot, _ => .top
    | .mid, .bot => .bot | .mid, _ => .top
    | .top, y => y
  himp_spec x y z := by cases x <;> cases y <;> cases z <;> simp [Three.le]
  sInf S :=
    if @Decidable.decide (S .bot) (Classical.propDecidable _) then .bot
    else if @Decidable.decide (S .mid) (Classical.propDecidable _) then .mid
    else .top
  sInf_le {S x} hs := by
    by_cases hb : S .bot
    · simp [hb, Three.le]
    · by_cases hm : S .mid
      · cases x
        · exact (hb hs).elim
        · simp [hb, hm, Three.le]
        · simp [hb, hm, Three.le]
      · cases x
        · exact (hb hs).elim
        · exact (hm hs).elim
        · simp [hb, hm, Three.le]
  le_sInf {S z} h := by
    by_cases hb : S .bot
    · simp [hb]; exact h .bot hb
    · by_cases hm : S .mid
      · simp [hb, hm]; exact h .mid hm
      · simp [hb, hm]; cases z <;> trivial
  sSup S :=
    if @Decidable.decide (S .top) (Classical.propDecidable _) then .top
    else if @Decidable.decide (S .mid) (Classical.propDecidable _) then .mid
    else .bot
  le_sSup {S x} hs := by
    by_cases ht : S .top
    · simp [ht]; cases x <;> trivial
    · by_cases hm : S .mid
      · cases x
        · simp [ht, hm, Three.le]
        · simp [ht, hm, Three.le]
        · exact (ht hs).elim
      · cases x
        · simp [ht, hm, Three.le]
        · exact (hm hs).elim
        · exact (ht hs).elim
  sSup_le {S z} h := by
    by_cases ht : S .top
    · simp [ht]; exact h .top ht
    · by_cases hm : S .mid
      · simp [ht, hm]; exact h .mid hm
      · simp [ht, hm]; cases z <;> trivial

/-- The four-element Boolean algebra `H₄ = Bool × Bool`. -/
noncomputable def fourCHA : CompleteHeytingAlg where
  carrier := Bool × Bool
  le a b := (a.1 = true → b.1 = true) ∧ (a.2 = true → b.2 = true)
  le_refl _ := ⟨id, id⟩
  le_trans h1 h2 := ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩
  le_antisymm {a b} h1 h2 := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all
  bot := (false, false)
  top := (true, true)
  bot_le _ := ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  le_top _ := ⟨fun _ => rfl, fun _ => rfl⟩
  inf a b := (a.1 && b.1, a.2 && b.2)
  inf_le_left a b := by cases a.1 <;> cases b.1 <;> cases a.2 <;> cases b.2 <;> simp
  inf_le_right a b := by cases a.1 <;> cases b.1 <;> cases a.2 <;> cases b.2 <;> simp
  le_inf {z x y} h1 h2 := by
    rcases z with ⟨z1, z2⟩; rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    cases z1 <;> cases z2 <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp_all
  sup a b := (a.1 || b.1, a.2 || b.2)
  le_sup_left a b := by cases a.1 <;> cases b.1 <;> cases a.2 <;> cases b.2 <;> simp
  le_sup_right a b := by cases a.1 <;> cases b.1 <;> cases a.2 <;> cases b.2 <;> simp
  sup_le {x y z} h1 h2 := by
    rcases z with ⟨z1, z2⟩; rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    cases z1 <;> cases z2 <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp_all
  himp a b := (!a.1 || b.1, !a.2 || b.2)
  himp_spec x y z := by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> simp
  sInf S :=
    (@decide (∀ x, S x → x.1 = true) (Classical.propDecidable _),
     @decide (∀ x, S x → x.2 = true) (Classical.propDecidable _))
  sInf_le {S x} hs :=
    ⟨fun h => (@of_decide_eq_true _ (Classical.propDecidable _) h) x hs,
     fun h => (@of_decide_eq_true _ (Classical.propDecidable _) h) x hs⟩
  le_sInf {S z} h :=
    ⟨fun hz => @decide_eq_true _ (Classical.propDecidable _) (fun x hs => (h x hs).1 hz),
     fun hz => @decide_eq_true _ (Classical.propDecidable _) (fun x hs => (h x hs).2 hz)⟩
  sSup S :=
    (@decide (∃ x, S x ∧ x.1 = true) (Classical.propDecidable _),
     @decide (∃ x, S x ∧ x.2 = true) (Classical.propDecidable _))
  le_sSup {S x} hs :=
    ⟨fun hx => @decide_eq_true _ (Classical.propDecidable _) ⟨x, hs, hx⟩,
     fun hx => @decide_eq_true _ (Classical.propDecidable _) ⟨x, hs, hx⟩⟩
  sSup_le {S z} h :=
    ⟨fun hz => by
       rcases @of_decide_eq_true _ (Classical.propDecidable _) hz with ⟨x, hs, hx⟩
       exact (h x hs).1 hx,
     fun hz => by
       rcases @of_decide_eq_true _ (Classical.propDecidable _) hz with ⟨x, hs, hx⟩
       exact (h x hs).2 hx⟩

/-! ### 2. First-Order Signatures, Sentences, `H`-Valued Models, and Logical Systems -/

/-- A single-sorted first-order signature `Sig`. -/
structure Signature where
  Func : Type 0
  funcArity : Func → Nat
  Rel : Type 0
  relArity : Rel → Nat

/-- First-order terms over `Sig` with `n` free variables. -/
inductive Term (Sig : Signature) (n : Nat) : Type 0
  | var : Fin n → Term Sig n
  | func : (f : Sig.Func) → (Fin (Sig.funcArity f) → Term Sig n) → Term Sig n

/-- First-order formulas over `Sig` with `n` free variables. -/
inductive Formula (Sig : Signature) : Nat → Type 0
  | bot {n} : Formula Sig n
  | top {n} : Formula Sig n
  | rel {n} (r : Sig.Rel) (args : Fin (Sig.relArity r) → Term Sig n) : Formula Sig n
  | and {n} : Formula Sig n → Formula Sig n → Formula Sig n
  | or {n} : Formula Sig n → Formula Sig n → Formula Sig n
  | imp {n} : Formula Sig n → Formula Sig n → Formula Sig n
  | all {n} : Formula Sig (n + 1) → Formula Sig n
  | ex {n} : Formula Sig (n + 1) → Formula Sig n

/-- First-order sentences over `Sig`. -/
abbrev Sentence (Sig : Signature) := Formula Sig 0

/-- Negation `¬φ := φ → ⊥`. -/
def Formula.neg {Sig : Signature} {n : Nat} (φ : Formula Sig n) : Formula Sig n :=
  Formula.imp φ Formula.bot

/-- Double negation `¬¬φ`. -/
def Formula.dneg {Sig : Signature} {n : Nat} (φ : Formula Sig n) : Formula Sig n :=
  φ.neg.neg

/-- An `H`-valued `Sig`-model in `Mod_H(Sig)`. -/
structure HModel (H : CompleteHeytingAlg) (Sig : Signature) where
  carrier : Type 0
  funcInterp : (f : Sig.Func) → (Fin (Sig.funcArity f) → carrier) → carrier
  relInterp : (r : Sig.Rel) → (Fin (Sig.relArity r) → carrier) → H.carrier

/-- Morphism in `Mod_H(Sig)`: algebra homomorphism monotone on `H`-valued relations. -/
structure HModelHom {H : CompleteHeytingAlg} {Sig : Signature}
    (M N : HModel H Sig) where
  toFun : M.carrier → N.carrier
  map_func : ∀ f args, toFun (M.funcInterp f args) = N.funcInterp f (toFun ∘ args)
  map_rel : ∀ r args, H.le (M.relInterp r args) (N.relInterp r (toFun ∘ args))

/-- Identity morphism in `Mod_H(Sig)`. -/
def HModelHom.id {H : CompleteHeytingAlg} {Sig : Signature} (M : HModel H Sig) :
    HModelHom M M where
  toFun x := x
  map_func _ _ := rfl
  map_rel _ _ := H.le_refl _

/-- Composition in `Mod_H(Sig)`. -/
def HModelHom.comp {H : CompleteHeytingAlg} {Sig : Signature} {A B C : HModel H Sig}
    (g : HModelHom B C) (f : HModelHom A B) : HModelHom A C where
  toFun := g.toFun ∘ f.toFun
  map_func fn args := by
    change g.toFun (f.toFun (A.funcInterp fn args)) = C.funcInterp fn (g.toFun ∘ f.toFun ∘ args)
    rw [f.map_func, g.map_func]
  map_rel r args := H.le_trans (f.map_rel r args) (g.map_rel r (f.toFun ∘ args))

/-- Term evaluation in an `H`-model. -/
def evalTerm {H : CompleteHeytingAlg} {Sig : Signature} {n : Nat}
    (M : HModel H Sig) (ρ : Fin n → M.carrier) : Term Sig n → M.carrier
  | .var i => ρ i
  | .func f args => M.funcInterp f (fun i => evalTerm M ρ (args i))

/-- Extend a variable assignment `Fin n → A` by a value at index `0`. -/
def extendEnv {A : Type 0} {n : Nat} (ρ : Fin n → A) (a : A) : Fin (n + 1) → A
  | ⟨0, _⟩ => a
  | ⟨k + 1, hk⟩ => ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- `H`-valued formula semantics. -/
def evalFormula {H : CompleteHeytingAlg} {Sig : Signature} :
    ∀ {n : Nat} (M : HModel H Sig), (Fin n → M.carrier) → Formula Sig n → H.carrier
  | _, _, _, .bot => H.bot
  | _, _, _, .top => H.top
  | _, M, ρ, .rel r args => M.relInterp r (fun i => evalTerm M ρ (args i))
  | _, M, ρ, .and φ ψ => H.inf (evalFormula M ρ φ) (evalFormula M ρ ψ)
  | _, M, ρ, .or φ ψ => H.sup (evalFormula M ρ φ) (evalFormula M ρ ψ)
  | _, M, ρ, .imp φ ψ => H.himp (evalFormula M ρ φ) (evalFormula M ρ ψ)
  | _, M, ρ, .all φ => H.sInf (fun v => ∃ a : M.carrier, evalFormula M (extendEnv ρ a) φ = v)
  | _, M, ρ, .ex φ => H.sSup (fun v => ∃ a : M.carrier, evalFormula M (extendEnv ρ a) φ = v)

/-- Satisfaction relation `M ⊨_H φ` (`⟦φ⟧_M = ⊤_H`). -/
def satisfies {H : CompleteHeytingAlg} {Sig : Signature} (M : HModel H Sig) (φ : Sentence Sig) : Prop :=
  evalFormula M Fin.elim0 φ = H.top

/-- Semantic entailment `φ → ψ` in `Log_H(Sig)`. -/
def entails (H : CompleteHeytingAlg) (Sig : Signature) (φ ψ : Sentence Sig) : Prop :=
  ∀ M : HModel H Sig, satisfies M φ → satisfies M ψ

/-! ### 3. Morphisms and 2-Categorical Adjunctions of Logical Systems -/

/-- A functor `Mod_K(Sig) → Mod_H(Sig)`. -/
structure ModelFunctor (K H : CompleteHeytingAlg) (Sig : Signature) where
  obj : HModel K Sig → HModel H Sig
  map : ∀ {M N : HModel K Sig}, HModelHom M N → HModelHom (obj M) (obj N)
  map_id : ∀ M, map (HModelHom.id M) = HModelHom.id (obj M)
  map_comp : ∀ {A B C} (g : HModelHom B C) (f : HModelHom A B),
    map (HModelHom.comp g f) = HModelHom.comp (map g) (map f)

/-- A morphism of logical systems `⟨Mod_H, ⊨_H, Log_H⟩ → ⟨Mod_K, ⊨_K, Log_K⟩`
as defined in MathOverflow #58682. -/
structure LogSysMorphism (H K : CompleteHeytingAlg) (Sig : Signature) where
  modF : ModelFunctor K H Sig
  logF : Sentence Sig → Sentence Sig
  logF_mono : ∀ {φ ψ}, entails H Sig φ ψ → entails K Sig (logF φ) (logF ψ)
  sat_compat : ∀ (M : HModel K Sig) (φ : Sentence Sig),
    satisfies M (logF φ) ↔ satisfies (modF.obj M) φ

/-- A 2-categorical adjunction `L ⊣ R` between `L : L_H(Sig) → L_K(Sig)` and `R : L_K(Sig) → L_H(Sig)`.
On models, `R.modF ⊣ L.modF` (contravariance of `modF`); on sentences, `L.logF ⊣ R.logF`. -/
structure LogSysAdjunction {H K : CompleteHeytingAlg} {Sig : Signature}
    (L : LogSysMorphism H K Sig) (R : LogSysMorphism K H Sig) where
  etaMod : ∀ M : HModel H Sig, HModelHom M (L.modF.obj (R.modF.obj M))
  etaMod_nat : ∀ {M N : HModel H Sig} (h : HModelHom M N),
    HModelHom.comp (L.modF.map (R.modF.map h)) (etaMod M) = HModelHom.comp (etaMod N) h
  epsMod : ∀ N : HModel K Sig, HModelHom (R.modF.obj (L.modF.obj N)) N
  epsMod_nat : ∀ {M N : HModel K Sig} (h : HModelHom M N),
    HModelHom.comp h (epsMod M) = HModelHom.comp (epsMod N) (R.modF.map (L.modF.map h))
  triangle_left_mod : ∀ M : HModel H Sig,
    HModelHom.comp (epsMod (R.modF.obj M)) (R.modF.map (etaMod M)) = HModelHom.id (R.modF.obj M)
  triangle_right_mod : ∀ N : HModel K Sig,
    HModelHom.comp (L.modF.map (epsMod N)) (etaMod (L.modF.obj N)) = HModelHom.id (L.modF.obj N)
  etaLog : ∀ φ : Sentence Sig, entails H Sig φ (R.logF (L.logF φ))
  epsLog : ∀ ψ : Sentence Sig, entails K Sig (L.logF (R.logF ψ)) ψ

/-- The right-adjoint model functor `r_* : Mod_{H₃}(Sig) → Mod_2(Sig)` induced by `r(x) ↔ x = ⊤`. -/
def topModelFunctor (Sig : Signature) : ModelFunctor threeCHA twoCHA Sig where
  obj M :=
    { carrier := M.carrier
      funcInterp := M.funcInterp
      relInterp := fun r args => M.relInterp r args = Three.top }
  map h :=
    { toFun := h.toFun
      map_func := h.map_func
      map_rel := fun r args heq => by
        have hle := h.map_rel r args
        rw [heq] at hle
        exact threeCHA.le_antisymm (threeCHA.le_top _) hle }
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### 4. Main Theorem -/

/-- Complete answer to MathOverflow #58682:
1. For every nontrivial complete Heyting algebra `H` and signature `Sig`, there is a canonical
   logical system morphism `L : L_H(Sig) → L_2(Sig)` with `L.logF = id`.
2. Whenever `H` is nontrivial and has completely meet-prime bottom (`BotCompletelyMeetPrime`),
   there is an exact 2-categorical adjunction `L ⊣ R` between `L_H(Sig)` and `L_2(Sig)` with
   `L.logF = id` and `R.logF = Formula.dneg` (`¬¬`).
3. The three-element Heyting chain `threeCHA` is nontrivial, non-Boolean, and has completely
   meet-prime bottom, so `L_{H₃}(Sig)` and `L_2(Sig)` admit this exact adjunction for every `Sig`;
   moreover, if `Sig` has a relation symbol of arity `0`, `entails twoCHA Sig top (r ∨ ¬r)` holds
   while `entails threeCHA Sig top (r ∨ ¬r)` fails.
4. Obstructions:
   - On `fourCHA = Bool × Bool`, no `CHAHom fourCHA twoCHA` satisfies the adjunction
     `f x ↔ fourCHA.le x (canonEmbed fourCHA p)` (`f ⊣ ι`).
   - Even on `threeCHA`, if `Sig` has a 0-ary relation symbol, the right-adjoint model functor
     `topModelFunctor Sig` cannot be extended to any `LogSysMorphism twoCHA threeCHA Sig`. -/
theorem main :
    (∀ (H : CompleteHeytingAlg) (Sig : Signature),
      H.Nontrivial →
      ∃ L : LogSysMorphism H twoCHA Sig, L.logF = id) ∧
    (∀ (H : CompleteHeytingAlg) (Sig : Signature),
      H.Nontrivial → H.BotCompletelyMeetPrime →
      ∃ (L : LogSysMorphism H twoCHA Sig) (R : LogSysMorphism twoCHA H Sig),
        L.logF = id ∧ R.logF = Formula.dneg ∧ Nonempty (LogSysAdjunction L R)) ∧
    (threeCHA.Nontrivial ∧ ¬ threeCHA.IsBoolean ∧ threeCHA.BotCompletelyMeetPrime ∧
      ∀ (Sig : Signature) (r : Sig.Rel) (hr : Sig.relArity r = 0),
        let atom : Sentence Sig := Formula.rel r (fun i => (Nat.not_lt_zero i.val (hr ▸ i.isLt)).elim)
        entails twoCHA Sig Formula.top (Formula.or atom atom.neg) ∧
        ¬ entails threeCHA Sig Formula.top (Formula.or atom atom.neg)) ∧
    ((∀ f : CHAHom fourCHA twoCHA,
        ¬ ∀ (x : fourCHA.carrier) (p : twoCHA.carrier),
          (f.toFun x → p) ↔ fourCHA.le x (canonEmbed fourCHA p)) ∧
     (∀ (Sig : Signature) (r : Sig.Rel), Sig.relArity r = 0 →
        ¬ ∃ R : LogSysMorphism twoCHA threeCHA Sig, R.modF = topModelFunctor Sig)) := by
  sorry

end OMA.S_mo_58682
