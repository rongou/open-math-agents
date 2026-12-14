import OMAStatements.S_mo_472761
import Mathlib

-- Problem: mo-472761
-- Upstream: https://mathoverflow.net/questions/472761
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_472761

open OMA.S_mo_472761

theorem countable_iff (α : Type) : IsCountable α ↔ Countable α :=
  (countable_iff_exists_injective α).symm

theorem finite_iff (α : Type) : IsFinite α ↔ Finite α := by
  constructor
  · rintro ⟨n, f, hf⟩
    exact Finite.of_injective f hf
  · intro h
    let := h
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    exact ⟨n, e, e.injective⟩

def asEquiv {α β : Type} (b : Bijection α β) : α ≃ β :=
  ⟨b.toFun, b.invFun, b.left_inv, b.right_inv⟩

def asBij {α β : Type} (e : α ≃ β) : Bijection α β :=
  ⟨e, e.symm, e.left_inv, e.right_inv⟩

noncomputable def code (α : Type) : Option Nat := by
  classical
  exact if Countable α then some (Nat.card α) else none

def EC := {p : Option Nat → Prop // ∃ N : Nat, ∀ n ≥ N, p (some n) ↔ p none}

noncomputable def sepLogic : AbstractLogic where
  Sentence := fun _ => EC
  models := fun M p => p.val (code M.Dom)
  iso_invariant := by
    intro τ M N h p
    obtain ⟨e⟩ := h
    let b := asEquiv e.toBij
    have hcnt : Countable M.Dom ↔ Countable N.Dom :=
      ⟨fun h => by let := h; exact Countable.of_equiv _ b,
       fun h => by let := h; exact Countable.of_equiv _ b.symm⟩
    classical
    change p.val (code M.Dom) ↔ p.val (code N.Dom)
    unfold code
    rw [propext hcnt, Nat.card_congr b]

theorem sepBoolean : HasBooleanOps sepLogic := by
  intro τ
  constructor
  · intro φ
    obtain ⟨N, hN⟩ := φ.property
    exact ⟨⟨fun a => ¬φ.val a, N, fun n hn => not_congr (hN n hn)⟩, fun _ => Iff.rfl⟩
  · intro φ ψ
    obtain ⟨N, hN⟩ := φ.property
    obtain ⟨K, hK⟩ := ψ.property
    refine ⟨⟨fun a => φ.val a ∧ ψ.val a, max N K, ?_⟩, fun _ => Iff.rfl⟩
    intro n hn
    exact and_congr (hN n (le_trans (le_max_left _ _) hn))
      (hK n (le_trans (le_max_right _ _) hn))

def trivialStruct (τ : RelVocab) (α : Type) : RelStruct τ :=
  ⟨α, fun _ _ => False⟩

theorem code_fin (n : Nat) : code (Fin n) = some n := by
  classical
  simp [code, show Countable (Fin n) from inferInstance]

theorem sepLS1 : HasLS1 sepLogic := by
  classical
  intro τ φ
  rintro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := φ.property
  change φ.val (code M.Dom) at hM
  cases hc : code M.Dom with
  | none =>
    refine ⟨trivialStruct τ (Fin N), (countable_iff (Fin N)).2 inferInstance, ?_⟩
    change φ.val (code (Fin N))
    rw [code_fin]
    rw [hc] at hM
    exact (hN N le_rfl).2 hM
  | some k =>
    refine ⟨trivialStruct τ (Fin k), (countable_iff (Fin k)).2 inferInstance, ?_⟩
    change φ.val (code (Fin k))
    rw [code_fin]
    rw [hc] at hM
    exact hM

def sepTheory (τ : RelVocab) (n : Nat) : sepLogic.Sentence τ :=
  ⟨fun a => match a with
    | none => True
    | some k => n ≤ k,
    n, fun _ h => iff_true_intro h⟩

theorem sepSat (τ : RelVocab) : ∃ M : RelStruct τ, ∀ n, sepLogic.models M (sepTheory τ n) := by
  classical
  refine ⟨trivialStruct τ (Set Nat), fun n => ?_⟩
  have hn : ¬ Countable (Set Nat) := by
    intro h
    obtain ⟨f, hf⟩ := (countable_iff_exists_injective _).1 h
    exact Function.cantor_injective f hf
  change (sepTheory τ n).val (code (Set Nat))
  simp [code, hn, sepTheory]

theorem sepFinite (τ : RelVocab) : HasCountableFiniteSubmodels sepLogic (sepTheory τ) := by
  intro N
  refine ⟨trivialStruct τ (Fin N), (countable_iff (Fin N)).2 inferInstance, ?_⟩
  intro n hn
  change (sepTheory τ n).val (code (Fin N))
  rw [code_fin]
  exact le_of_lt hn

theorem sepNoCountable (τ : RelVocab) :
    ¬∃ M : RelStruct τ, IsCountable M.Dom ∧ ∀ n, sepLogic.models M (sepTheory τ n) := by
  classical
  rintro ⟨M, hc, h⟩
  have hc' := (countable_iff _).1 hc
  specialize h (Nat.card M.Dom + 1)
  change (sepTheory τ _).val (code M.Dom) at h
  simp only [code, if_pos hc'] at h
  change Nat.card M.Dom + 1 ≤ Nat.card M.Dom at h
  omega

theorem sepResult :
    ∃ (L : AbstractLogic), HasBooleanOps L ∧ HasLS1 L ∧ ¬HasLSCountable L ∧
      ∃ (τ : RelVocab) (T : Nat → L.Sentence τ),
        (∃ M : RelStruct τ, ∀ n : Nat, L.models M (T n)) ∧
        HasCountableFiniteSubmodels L T ∧
        ¬∃ M : RelStruct τ, IsCountable M.Dom ∧ ∀ n : Nat, L.models M (T n) := by
  let τ : RelVocab := ⟨Unit, fun _ => 0⟩
  refine ⟨sepLogic, sepBoolean, sepLS1, ?_, τ, sepTheory τ, sepSat τ, sepFinite τ, sepNoCountable τ⟩
  intro h
  exact sepNoCountable τ (h τ (sepTheory τ) (sepSat τ))

theorem conjResult : ∀ L : AbstractLogic, HasCountableConj L → HasLS1 L → HasLSCountable L := by
  intro L hc hs τ T h
  obtain ⟨ψ, hψ⟩ := hc τ T
  obtain ⟨M, hM⟩ := h
  obtain ⟨N, hN, hsat⟩ := hs τ ψ ⟨M, (hψ M).2 hM⟩
  exact ⟨N, hN, (hψ N).1 hsat⟩

abbrev binVocab : RelVocab := ⟨Unit, fun _ => 2⟩

def allF {τ : RelVocab} {I : Type} {n : Nat} (φ : FOQFormula τ I (n+1)) :
    FOQFormula τ I n := .neg (.ex (.neg φ))

def impF {τ : RelVocab} {I : Type} {n : Nat} (φ ψ : FOQFormula τ I n) :
    FOQFormula τ I n := .neg (.conj φ (.neg ψ))

def relF {I : Type} {n : Nat} (i j : Fin n) : FOQFormula binVocab I n :=
  .rel () ![i, j]

def infF {I : Type} : FOQSentence binVocab I :=
  .conj (.ex (.eq 0 0)) <| .conj (allF (.neg (relF 0 0))) <|
    .conj (allF (.ex (relF 1 0))) <|
      allF (allF (allF (impF (.conj (relF 2 1) (relF 1 0)) (relF 2 0))))

def binRel (M : RelStruct binVocab) (a b : M.Dom) : Prop := M.interp () ![a,b]

theorem sat_rel {I : Type} (Q : I → CardQuantifier) (M : RelStruct binVocab)
    {n : Nat} (env : Fin n → M.Dom) (i j : Fin n) :
    foqSat Q M env (relF i j) ↔ binRel M (env i) (env j) := by
  change M.interp () (fun k => env (![i,j] k)) ↔ M.interp () ![env i, env j]
  have he : (fun (k : Fin 2) => env (![i,j] k)) = ![env i, env j] := by
    funext k
    fin_cases k <;> rfl
  rw [he]

theorem sat_all {I : Type} {τ : RelVocab} (Q : I → CardQuantifier) (M : RelStruct τ)
    {n : Nat} (env : Fin n → M.Dom) (φ : FOQFormula τ I (n+1)) :
    foqSat Q M env (allF φ) ↔ ∀ a : M.Dom, foqSat Q M (extendEnv a env) φ := by
  classical
  simp [allF, foqSat]

theorem sat_imp {I : Type} {τ : RelVocab} (Q : I → CardQuantifier) (M : RelStruct τ)
    {n : Nat} (env : Fin n → M.Dom) (φ ψ : FOQFormula τ I n) :
    foqSat Q M env (impF φ ψ) ↔ (foqSat Q M env φ → foqSat Q M env ψ) := by
  classical
  simp [impF, foqSat]

theorem infF_spec {I : Type} (Q : I → CardQuantifier) (M : RelStruct binVocab) :
    foqModels Q M infF ↔
      Nonempty M.Dom ∧ (∀ a, ¬binRel M a a) ∧ (∀ a, ∃ b, binRel M a b) ∧
        (∀ a b c, binRel M a b → binRel M b c → binRel M a c) := by
  unfold foqModels infF
  simp only [foqSat, sat_all, sat_imp, sat_rel, and_imp]
  exact and_congr (⟨fun ⟨a, _⟩ => ⟨a⟩, fun ⟨a⟩ => ⟨a, trivial⟩⟩) Iff.rfl

theorem infF_infinite {I : Type} (Q : I → CardQuantifier) (M : RelStruct binVocab)
    (h : foqModels Q M infF) : Infinite M.Dom := by
  obtain ⟨hne, hir, hser, htr⟩ := (infF_spec Q M).1 h
  classical
  by_contra hn
  have hfin : Finite M.Dom := not_infinite_iff_finite.1 hn
  let r : M.Dom → M.Dom → Prop := fun a b => binRel M b a
  let _ : IsTrans M.Dom r := ⟨fun a b c hab hbc => htr c b a hbc hab⟩
  let _ : Std.Irrefl r := ⟨hir⟩
  have hw := Finite.wellFounded_of_trans_of_irrefl r
  let a := hw.min Set.univ (Set.univ_nonempty (α := M.Dom))
  obtain ⟨b, hb⟩ := hser a
  exact hw.not_lt_min Set.univ (Set.mem_univ b) hb

theorem infF_exists {I : Type} (Q : I → CardQuantifier) (α : Type) [Infinite α] :
    ∃ M : RelStruct binVocab, M.Dom = α ∧ foqModels Q M infF := by
  classical
  let e := Infinite.natEmbedding α
  let g := Function.invFun e
  have hg : Function.LeftInverse g e := Function.leftInverse_invFun e.injective
  let M : RelStruct binVocab := ⟨α, fun _ v => g (v 0) < g (v 1)⟩
  refine ⟨M, rfl, (infF_spec Q M).2 ?_⟩
  refine ⟨inferInstance, fun a => ?_, fun a => ?_, fun a b c hab hbc => ?_⟩
  · change ¬g a < g a
    exact lt_irrefl _
  · refine ⟨e (g a + 1), ?_⟩
    change g a < g (e (g a + 1))
    rw [hg]
    omega
  · exact lt_trans hab hbc

def wholeF {I : Type} (i : I) : FOQSentence binVocab I := .quant i (.eq 0 0)

theorem wholeF_spec {I : Type} (Q : I → CardQuantifier) (M : RelStruct binVocab) (i : I) :
    foqModels Q M (wholeF i) ↔ (Q i).holds M.Dom := by
  change (Q i).holds {a : M.Dom // _} ↔ (Q i).holds M.Dom
  let e : {a : M.Dom // foqSat Q M (extendEnv a (fun k => Fin.elim0 k)) (.eq 0 0)} ≃ M.Dom :=
    ⟨Subtype.val, fun a => ⟨a, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  exact (Q i).bij_inv ⟨asBij e⟩

theorem const_of_ls1 {I : Type} (Q : I → CardQuantifier) (h : FOQHasLS1 Q) :
    ∀ i, (Q i).ConstOnInfinite := by
  classical
  intro i α ha
  have hinf : Infinite α := not_finite_iff_infinite.1 (fun hf => ha ((finite_iff α).2 hf))
  obtain ⟨M, rfl, hM⟩ := infF_exists Q α
  let φ := wholeF i
  have hTransfer : ∀ N : RelStruct binVocab, IsCountable N.Dom → foqModels Q N infF →
      ((Q i).holds N.Dom ↔ (Q i).holds Nat) := by
    intro N hc hn
    have : Countable N.Dom := (countable_iff _).1 hc
    have : Infinite N.Dom := infF_infinite Q N hn
    obtain ⟨e⟩ : Nonempty (N.Dom ≃ Nat) := nonempty_equiv_of_countable
    exact (Q i).bij_inv ⟨asBij e⟩
  by_cases hs : (Q i).holds M.Dom
  · have hp : foqModels Q M (.conj infF φ) := ⟨hM, (wholeF_spec Q M i).2 hs⟩
    obtain ⟨N, hc, hn⟩ := h binVocab (.conj infF φ) ⟨M, hp⟩
    change foqModels Q N infF ∧ foqModels Q N φ at hn
    have hnat := (hTransfer N hc hn.1).1 ((wholeF_spec Q N i).1 hn.2)
    exact iff_of_true hs hnat
  · have hp : foqModels Q M (.conj infF (.neg φ)) := ⟨hM, fun h' => hs ((wholeF_spec Q M i).1 h')⟩
    obtain ⟨N, hc, hn⟩ := h binVocab (.conj infF (.neg φ)) ⟨M, hp⟩
    change foqModels Q N infF ∧ ¬foqModels Q N φ at hn
    have hnat : ¬(Q i).holds Nat := fun hn' => hn.2 ((wholeF_spec Q N i).2 ((hTransfer N hc hn.1).2 hn'))
    exact iff_of_false hs hnat

def subF {τ : RelVocab} {I : Type} :
    {n : Nat} → FOQFormula τ I n → Set (Σ k : Nat, FOQFormula τ I k)
  | n, .eq i j => {⟨n, .eq i j⟩}
  | n, .rel r args => {⟨n, .rel r args⟩}
  | n, .neg φ => {⟨n, .neg φ⟩} ∪ subF φ
  | n, .conj φ ψ => {⟨n, .conj φ ψ⟩} ∪ (subF φ ∪ subF ψ)
  | n, .ex φ => {⟨n, .ex φ⟩} ∪ subF φ
  | n, .quant i φ => {⟨n, .quant i φ⟩} ∪ subF φ

theorem subF_countable {τ : RelVocab} {I : Type} {n : Nat} (φ : FOQFormula τ I n) :
    (subF φ).Countable := by
  induction φ with
  | eq => exact Set.countable_singleton _
  | rel => exact Set.countable_singleton _
  | neg φ ih => exact (Set.countable_singleton _).union ih
  | conj φ ψ ihφ ihψ => exact (Set.countable_singleton _).union (ihφ.union ihψ)
  | ex φ ih => exact (Set.countable_singleton _).union ih
  | quant i φ ih => exact (Set.countable_singleton _).union ih

theorem self_mem_subF {τ : RelVocab} {I : Type} {n : Nat} (φ : FOQFormula τ I n) :
    ⟨n, φ⟩ ∈ subF φ := by
  cases φ <;> simp [subF]

theorem sample_exists {α : Type} (S : Set α) :
    ∃ C : Set α, C.Countable ∧ C ⊆ S ∧ (S.Finite → C = S) ∧ (S.Infinite → C.Infinite) := by
  classical
  by_cases hf : S.Finite
  · exact ⟨S, hf.countable, le_rfl, fun _ => rfl, id⟩
  · have hi : S.Infinite := hf
    have : Infinite S := hi.to_subtype
    let e := Infinite.natEmbedding S
    let f : Nat → α := fun n => (e n).val
    refine ⟨Set.range f, Set.countable_range _, Set.range_subset_iff.2 (fun n => (e n).property),
      fun h => (hf h).elim, fun _ => Set.infinite_range_of_injective ?_⟩
    exact Subtype.val_injective.comp e.injective

noncomputable def sample {α : Type} (S : Set α) : Set α :=
  Classical.choose (sample_exists S)

theorem sample_spec {α : Type} (S : Set α) :
    (sample S).Countable ∧ sample S ⊆ S ∧
    (S.Finite → sample S = S) ∧ (S.Infinite → (sample S).Infinite) :=
  Classical.choose_spec (sample_exists S)

def req {τ : RelVocab} {I : Type} (F : Set (Σ k : Nat, FOQFormula τ I k)) :=
  {p : Σ n : Nat, FOQFormula τ I (n+1) // (⟨p.1+1, p.2⟩ : Σ k : Nat, FOQFormula τ I k) ∈ F}

theorem req_countable {τ : RelVocab} {I : Type} {F : Set (Σ k : Nat, FOQFormula τ I k)}
    (hF : F.Countable) : Countable (req F) := by
  have : Countable F := hF.to_subtype
  let f : req F → F := fun p => ⟨⟨p.val.1+1, p.val.2⟩, p.property⟩
  apply Function.Injective.countable (f := f)
  rintro ⟨⟨n, p⟩, hp⟩ ⟨⟨m, q⟩, hq⟩ h
  have he := Subtype.ext_iff.1 h
  change (⟨n+1, p⟩ : Σ k : Nat, FOQFormula τ I k) = ⟨m+1, q⟩ at he
  have hn : n = m := Nat.succ.inj (congrArg Sigma.fst he)
  subst m
  cases he
  rfl

def witnesses {τ : RelVocab} {I : Type} (Q : I → CardQuantifier) (M : RelStruct τ)
    {n : Nat} (φ : FOQFormula τ I (n+1)) (env : Fin n → M.Dom) : Set M.Dom :=
  {a | foqSat Q M (extendEnv a env) φ}

noncomputable def step {τ : RelVocab} {I : Type} (Q : I → CardQuantifier)
    (M : RelStruct τ) (F : Set (Σ k : Nat, FOQFormula τ I k)) (X : Set M.Dom) : Set M.Dom :=
  X ∪ ⋃ p : req F, ⋃ env : Fin p.val.1 → X,
    sample (witnesses Q M p.val.2 (fun k => (env k).val))

theorem step_countable {τ : RelVocab} {I : Type} (Q : I → CardQuantifier)
    (M : RelStruct τ) (F : Set (Σ k : Nat, FOQFormula τ I k)) (hF : F.Countable)
    (X : Set M.Dom) (hX : X.Countable) : (step Q M F X).Countable := by
  have : Countable (req F) := req_countable hF
  have : Countable X := hX.to_subtype
  exact hX.union (Set.countable_iUnion fun p =>
    Set.countable_iUnion fun env => (sample_spec (witnesses Q M p.val.2 (fun k => (env k).val))).1)

noncomputable def stage {τ : RelVocab} {I : Type} (Q : I → CardQuantifier)
    (M : RelStruct τ) (F : Set (Σ k : Nat, FOQFormula τ I k)) : Nat → Set M.Dom
  | 0 => ∅
  | n + 1 => step Q M F (stage Q M F n)

theorem stage_countable {τ : RelVocab} {I : Type} (Q : I → CardQuantifier)
    (M : RelStruct τ) (F : Set (Σ k : Nat, FOQFormula τ I k)) (hF : F.Countable)
    (n : Nat) : (stage Q M F n).Countable := by
  induction n with
  | zero => exact Set.countable_empty
  | succ n ih => exact step_countable Q M F hF _ ih

theorem stage_mono {τ : RelVocab} {I : Type} (Q : I → CardQuantifier)
    (M : RelStruct τ) (F : Set (Σ k : Nat, FOQFormula τ I k)) :
    Monotone (stage Q M F) := by
  apply monotone_nat_of_le_succ
  intro n
  exact Set.subset_union_left

noncomputable def hull {τ : RelVocab} {I : Type} (Q : I → CardQuantifier)
    (M : RelStruct τ) (F : Set (Σ k : Nat, FOQFormula τ I k)) : Set M.Dom :=
  ⋃ n, stage Q M F n

theorem hull_countable {τ : RelVocab} {I : Type} (Q : I → CardQuantifier)
    (M : RelStruct τ) (F : Set (Σ k : Nat, FOQFormula τ I k)) (hF : F.Countable) :
    (hull Q M F).Countable :=
  Set.countable_iUnion (stage_countable Q M F hF)

theorem hull_closed {τ : RelVocab} {I : Type} (Q : I → CardQuantifier)
    (M : RelStruct τ) (F : Set (Σ k : Nat, FOQFormula τ I k)) {n : Nat}
    (φ : FOQFormula τ I (n+1)) (hφ : ⟨n+1, φ⟩ ∈ F)
    (env : Fin n → hull Q M F) :
    sample (witnesses Q M φ (fun k => (env k).val)) ⊆ hull Q M F := by
  classical
  have h : ∀ k, ∃ m, (env k).val ∈ stage Q M F m :=
    fun k => Set.mem_iUnion.1 (env k).property
  choose m hm using h
  let N := Finset.univ.sup m
  have hN : ∀ k, (env k).val ∈ stage Q M F N := fun k =>
    stage_mono Q M F (Finset.le_sup (f := m) (Finset.mem_univ k)) (hm k)
  let e : Fin n → stage Q M F N := fun k => ⟨(env k).val, hN k⟩
  let p : req F := ⟨⟨n, φ⟩, hφ⟩
  intro a ha
  apply Set.mem_iUnion.2
  refine ⟨N+1, ?_⟩
  change a ∈ step Q M F (stage Q M F N)
  apply Or.inr
  exact Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨e, ha⟩⟩

theorem sample_ex {α : Type} (S X : Set α) (hX : sample S ⊆ X) :
    (∃ a : X, (a : α) ∈ S) ↔ ∃ a : α, a ∈ S := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.val, ha⟩
  · rintro ⟨a, ha⟩
    obtain ⟨_, hsub, hfin, hinf⟩ := sample_spec S
    classical
    by_cases hf : S.Finite
    · have hs : a ∈ sample S := by rw [hfin hf]; exact ha
      exact ⟨⟨a, hX hs⟩, ha⟩
    · obtain ⟨b, hb⟩ := (hinf hf).nonempty
      exact ⟨⟨b, hX hb⟩, hsub hb⟩

theorem sample_quant {α : Type} (q : CardQuantifier) (hq : q.ConstOnInfinite)
    (S X : Set α) (hX : sample S ⊆ X) :
    q.holds {a : X // (a : α) ∈ S} ↔ q.holds S := by
  classical
  obtain ⟨_, hsub, hfin, hinf⟩ := sample_spec S
  by_cases hf : S.Finite
  · have hSX : S ⊆ X := by simpa only [hfin hf] using hX
    let e : {a : X // (a : α) ∈ S} ≃ S :=
      ⟨fun a => ⟨a.val.val, a.property⟩,
       fun a => ⟨⟨a.val, hSX a.property⟩, a.property⟩,
       fun _ => rfl, fun _ => rfl⟩
    exact q.bij_inv ⟨asBij e⟩
  · have hs : Infinite S := Set.Infinite.to_subtype hf
    have hc : Infinite (sample S) := (hinf hf).to_subtype
    let f : sample S → {a : X // (a : α) ∈ S} :=
      fun a => ⟨⟨a.val, hX a.property⟩, hsub a.property⟩
    have hfi : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun v : {a : X // (a : α) ∈ S} => v.val.val) h
    have hr : Infinite {a : X // (a : α) ∈ S} := Infinite.of_injective f hfi
    have hn : ∀ β : Type, Infinite β → ¬ IsFinite β := by
      intro β hβ h
      exact (not_finite_iff_infinite.2 hβ) ((finite_iff β).1 h)
    exact (hq _ (hn _ hr)).trans (hq _ (hn _ hs)).symm

def restrictStruct {τ : RelVocab} (M : RelStruct τ) (X : Set M.Dom) : RelStruct τ :=
  ⟨X, fun r v => M.interp r (fun k => (v k).val)⟩

theorem extend_map {α β : Type} {n : Nat} (f : α → β) (a : α) (env : Fin n → α) :
    (fun k => f (extendEnv a env k)) = extendEnv (f a) (fun k => f (env k)) := by
  funext k
  rcases k with ⟨_ | k, hk⟩ <;> rfl

theorem sat_hull {τ : RelVocab} {I : Type} (Q : I → CardQuantifier)
    (M : RelStruct τ) (F : Set (Σ k : Nat, FOQFormula τ I k))
    (hQ : ∀ i, (Q i).ConstOnInfinite)
    {n : Nat} (φ : FOQFormula τ I n) (hφ : subF φ ⊆ F)
    (env : Fin n → hull Q M F) :
    foqSat Q (restrictStruct M (hull Q M F)) env φ ↔ foqSat Q M (fun k => (env k).val) φ := by
  induction φ with
  | eq i j => exact Subtype.ext_iff
  | rel r args => rfl
  | neg φ ih =>
    exact not_congr (ih (fun _ hp => hφ (Or.inr hp)) env)
  | conj φ ψ ihφ ihψ =>
    exact and_congr (ihφ (fun _ hp => hφ (Or.inr (Or.inl hp))) env)
      (ihψ (fun _ hp => hφ (Or.inr (Or.inr hp))) env)
  | ex φ ih =>
    have hsub : subF φ ⊆ F := fun _ hp => hφ (Or.inr hp)
    have hclosed := hull_closed Q M F φ (hsub (self_mem_subF φ)) env
    let S := witnesses Q M φ (fun k => (env k).val)
    have hp : ∀ a : hull Q M F,
        foqSat Q (restrictStruct M (hull Q M F)) (extendEnv a env) φ ↔ (a : M.Dom) ∈ S := by
      intro a
      have h := ih hsub (extendEnv a env)
      rw [extend_map Subtype.val a env] at h
      exact h
    exact (exists_congr hp).trans (sample_ex S _ hclosed)
  | quant i φ ih =>
    have hsub : subF φ ⊆ F := fun _ hp => hφ (Or.inr hp)
    have hclosed := hull_closed Q M F φ (hsub (self_mem_subF φ)) env
    let S := witnesses Q M φ (fun k => (env k).val)
    have hp : ∀ a : hull Q M F,
        foqSat Q (restrictStruct M (hull Q M F)) (extendEnv a env) φ ↔ (a : M.Dom) ∈ S := by
      intro a
      have h := ih hsub (extendEnv a env)
      rw [extend_map Subtype.val a env] at h
      exact h
    exact ((Q i).bij_inv ⟨asBij (Equiv.subtypeEquivRight hp)⟩).trans
      (sample_quant (Q i) (hQ i) S _ hclosed)

theorem lsCountable_of_const {I : Type} (Q : I → CardQuantifier)
    (hQ : ∀ i, (Q i).ConstOnInfinite) : FOQHasLSCountable Q := by
  intro τ T
  rintro ⟨M, hM⟩
  let F := ⋃ n, subF (T n)
  have hF : F.Countable := Set.countable_iUnion fun n => subF_countable (T n)
  let X := hull Q M F
  let N := restrictStruct M X
  refine ⟨N, (countable_iff X).2 (hull_countable Q M F hF).to_subtype, ?_⟩
  intro n
  have hsub : subF (T n) ⊆ F := fun _ hp => Set.mem_iUnion.2 ⟨n, hp⟩
  have he := sat_hull Q M F hQ (T n) hsub (fun k => Fin.elim0 k)
  have henv : (fun k : Fin 0 => ((Fin.elim0 k : X) : M.Dom)) = fun k => Fin.elim0 k :=
    funext fun k => Fin.elim0 k
  rw [henv] at he
  exact he.2 (hM n)

theorem ls1_of_lsCountable {I : Type} (Q : I → CardQuantifier)
    (h : FOQHasLSCountable Q) : FOQHasLS1 Q := by
  intro τ φ hφ
  obtain ⟨M, hM⟩ := hφ
  obtain ⟨N, hc, hn⟩ := h τ (fun _ => φ) ⟨M, fun _ => hM⟩
  exact ⟨N, hc, hn 0⟩

theorem equivalences (I : Type) (Q : I → CardQuantifier) :
    (FOQHasLS1 Q ↔ (∀ i : I, (Q i).ConstOnInfinite)) ∧
    (FOQHasLS1 Q ↔ FOQHasLSCountable Q) := by
  exact ⟨⟨const_of_ls1 Q, fun h => ls1_of_lsCountable Q (lsCountable_of_const Q h)⟩,
    ⟨fun h => lsCountable_of_const Q (const_of_ls1 Q h), ls1_of_lsCountable Q⟩⟩

end OMA.Aux_mo_472761

theorem OMA.solution : type_of% @OMA.S_mo_472761.main := by
  exact ⟨OMA.Aux_mo_472761.sepResult, OMA.Aux_mo_472761.equivalences, OMA.Aux_mo_472761.conjResult⟩
