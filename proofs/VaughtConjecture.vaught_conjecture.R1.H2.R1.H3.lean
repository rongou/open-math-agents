import OMAReductions.R_VaughtConjecture_vaught_conjecture_R1_H2_R1

-- Step VaughtConjecture.vaught_conjecture.R1.H2.R1.H3: hypothesis H3 of reduction VaughtConjecture.vaught_conjecture.R1.H2.R1
-- Credit: @MatEE404
-- H3 := ∀ {L : FirstOrder.Language.{0,0}} (T : L.Theory), T.IsComplete → ∀ M N : T.ModelType.{0,0,0}, Countable M → Countable N → Atomic M → Atomic N → Nonempty (M ≃[L] N)

open FirstOrder FirstOrder.Language

namespace VaughtAtomicUnique

/-- Every finite tuple has an isolated type (the unfolded form of `Atomic`). -/
def AtomicM {L : FirstOrder.Language.{0,0}} {T : L.Theory} (M : T.ModelType.{0,0,0}) : Prop :=
  ∀ (n : ℕ) (v : Fin n → M), ∃ φ : L[[Fin n]].Sentence, φ ∈ T.typeOf v ∧
    ∀ q : T.CompleteType (Fin n), φ ∈ q → q = T.typeOf v

lemma realize_iff_of_typeOf {L : FirstOrder.Language.{0,0}} {T : L.Theory}
    {M N : T.ModelType.{0,0,0}} {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : T.typeOf a = T.typeOf b) (ψ : L.Formula (Fin n)) : ψ.Realize a ↔ ψ.Realize b := by
  have h1 := Theory.CompleteType.formula_mem_typeOf (T := T) (v := a) (φ := ψ)
  have h2 := Theory.CompleteType.formula_mem_typeOf (T := T) (v := b) (φ := ψ)
  rw [← h1, ← h2, h]

/-- Forth step: a type-preserving pair of tuples extends by any element on the atomic side. -/
lemma extend {L : FirstOrder.Language.{0,0}} {T : L.Theory}
    {M N : T.ModelType.{0,0,0}} (hM : AtomicM M) {n : ℕ} (a : Fin n → M) (b : Fin n → N)
    (h : T.typeOf a = T.typeOf b) (m : M) :
    ∃ y : N, T.typeOf (Fin.snoc a m : Fin (n+1) → M) = T.typeOf (Fin.snoc b y : Fin (n+1) → N) := by
  obtain ⟨φ, hφ, hiso⟩ := hM (n+1) (Fin.snoc a m)
  let ψ : L.Formula (Fin (n+1)) := Formula.equivSentence.symm φ
  have hφψ : φ = Formula.equivSentence ψ := by simp [ψ]
  let g : Fin (n+1) → Fin n ⊕ Unit := Fin.lastCases (Sum.inr ()) Sum.inl
  have key : ∀ {P : Type} (c : Fin n → P) (i : Unit → P),
      (Sum.elim c i) ∘ g = (Fin.snoc c (i ()) : Fin (n+1) → P) := by
    intro P c i
    funext j
    induction j using Fin.lastCases with
    | last => simp [g]
    | cast j => simp [g]
  let χ : L.Formula (Fin n) := (ψ.relabel g).iExs Unit
  have hψa : ψ.Realize (Fin.snoc a m : Fin (n+1) → M) := by
    rw [hφψ] at hφ
    exact (Theory.CompleteType.formula_mem_typeOf (T := T)).1 hφ
  have hχa : χ.Realize a := by
    simp only [χ, Formula.realize_iExs, Formula.realize_relabel]
    refine ⟨fun _ => m, ?_⟩
    rw [key]
    exact hψa
  have hχb : χ.Realize b := (realize_iff_of_typeOf h χ).1 hχa
  simp only [χ, Formula.realize_iExs, Formula.realize_relabel] at hχb
  obtain ⟨i, hi⟩ := hχb
  refine ⟨i (), ?_⟩
  rw [key] at hi
  have hmem : φ ∈ T.typeOf (Fin.snoc b (i ()) : Fin (n+1) → N) := by
    rw [hφψ]; exact (Theory.CompleteType.formula_mem_typeOf (T := T)).2 hi
  exact (hiso _ hmem).symm

lemma base {L : FirstOrder.Language.{0,0}} {T : L.Theory} (hT : T.IsComplete)
    (M N : T.ModelType.{0,0,0}) :
    T.typeOf (Fin.elim0 : Fin 0 → M) = T.typeOf (Fin.elim0 : Fin 0 → N) := by
  apply SetLike.ext
  intro φ
  rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
  have e : ∀ (P : T.ModelType.{0,0,0}), (Formula.equivSentence.symm φ).Realize (Fin.elim0 : Fin 0 → P)
      ↔ P ⊨ ((Formula.equivSentence.symm φ).relabel (Fin.elim0 : Fin 0 → Empty)) := by
    intro P
    rw [Sentence.Realize, Formula.realize_relabel]
    exact iff_of_eq (congrArg _ (funext (fun i => i.elim0)))
  rw [e M, e N, hT.realize_sentence_iff, hT.realize_sentence_iff]

structure Stage {L : FirstOrder.Language.{0,0}} (T : L.Theory) (M N : T.ModelType.{0,0,0})
    (k : ℕ) where
  a : Fin k → M
  b : Fin k → N
  h : T.typeOf a = T.typeOf b

/-- Alternate forth (even stages) and back (odd stages). -/
noncomputable def stage {L : FirstOrder.Language.{0,0}} {T : L.Theory} (hT : T.IsComplete)
    (M N : T.ModelType.{0,0,0}) (hM : AtomicM M) (hN : AtomicM N) (e : ℕ → M) (e' : ℕ → N) :
    (k : ℕ) → Stage T M N k
  | 0 => ⟨Fin.elim0, Fin.elim0, base hT M N⟩
  | k+1 =>
    if k % 2 = 0 then
      ⟨Fin.snoc (stage hT M N hM hN e e' k).a (e (k/2)),
        Fin.snoc (stage hT M N hM hN e e' k).b (Classical.choose (extend hM
          (stage hT M N hM hN e e' k).a (stage hT M N hM hN e e' k).b
          (stage hT M N hM hN e e' k).h (e (k/2)))),
        Classical.choose_spec (extend hM
          (stage hT M N hM hN e e' k).a (stage hT M N hM hN e e' k).b
          (stage hT M N hM hN e e' k).h (e (k/2)))⟩
    else
      ⟨Fin.snoc (stage hT M N hM hN e e' k).a (Classical.choose (extend hN
          (stage hT M N hM hN e e' k).b (stage hT M N hM hN e e' k).a
          (stage hT M N hM hN e e' k).h.symm (e' (k/2)))),
        Fin.snoc (stage hT M N hM hN e e' k).b (e' (k/2)),
        (Classical.choose_spec (extend hN
          (stage hT M N hM hN e e' k).b (stage hT M N hM hN e e' k).a
          (stage hT M N hM hN e e' k).h.symm (e' (k/2)))).symm⟩

lemma stage_succ {L : FirstOrder.Language.{0,0}} {T : L.Theory} (hT : T.IsComplete)
    (M N : T.ModelType.{0,0,0}) (hM : AtomicM M) (hN : AtomicM N) (e : ℕ → M) (e' : ℕ → N)
    (k : ℕ) : ∃ z w, (stage hT M N hM hN e e' (k+1)).a = Fin.snoc (stage hT M N hM hN e e' k).a z ∧
      (stage hT M N hM hN e e' (k+1)).b = Fin.snoc (stage hT M N hM hN e e' k).b w := by
  rw [stage]
  split_ifs
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩

lemma stage_even {L : FirstOrder.Language.{0,0}} {T : L.Theory} (hT : T.IsComplete)
    (M N : T.ModelType.{0,0,0}) (hM : AtomicM M) (hN : AtomicM N) (e : ℕ → M) (e' : ℕ → N)
    (j : ℕ) : (stage hT M N hM hN e e' (2*j+1)).a (Fin.last (2*j)) = e j := by
  rw [stage, if_pos (by omega)]
  simp only [Fin.snoc_last]
  congr 1
  omega

lemma stage_odd {L : FirstOrder.Language.{0,0}} {T : L.Theory} (hT : T.IsComplete)
    (M N : T.ModelType.{0,0,0}) (hM : AtomicM M) (hN : AtomicM N) (e : ℕ → M) (e' : ℕ → N)
    (j : ℕ) : (stage hT M N hM hN e e' (2*j+1+1)).b (Fin.last (2*j+1)) = e' j := by
  rw [stage, if_neg (by omega)]
  simp only [Fin.snoc_last]
  congr 1
  omega

lemma stage_coh {L : FirstOrder.Language.{0,0}} {T : L.Theory} (hT : T.IsComplete)
    (M N : T.ModelType.{0,0,0}) (hM : AtomicM M) (hN : AtomicM N) (e : ℕ → M) (e' : ℕ → N)
    (i d : ℕ) :
    (stage hT M N hM hN e e' (i+1+d)).a ⟨i, by omega⟩ = (stage hT M N hM hN e e' (i+1)).a (Fin.last i) ∧
    (stage hT M N hM hN e e' (i+1+d)).b ⟨i, by omega⟩ = (stage hT M N hM hN e e' (i+1)).b (Fin.last i) := by
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    obtain ⟨z, w, hz, hw⟩ := stage_succ hT M N hM hN e e' (i+1+d)
    have hz' : (stage hT M N hM hN e e' (i+1+(d+1))).a =
        Fin.snoc (stage hT M N hM hN e e' (i+1+d)).a z := hz
    have hw' : (stage hT M N hM hN e e' (i+1+(d+1))).b =
        Fin.snoc (stage hT M N hM hN e e' (i+1+d)).b w := hw
    refine ⟨?_, ?_⟩
    · rw [hz']
      show Fin.snoc (α := fun _ => (M : Type)) (stage hT M N hM hN e e' (i+1+d)).a z
        (Fin.castSucc (⟨i, by omega⟩ : Fin (i+1+d))) = _
      rw [Fin.snoc_castSucc]
      exact ih.1
    · rw [hw']
      show Fin.snoc (α := fun _ => (N : Type)) (stage hT M N hM hN e e' (i+1+d)).b w
        (Fin.castSucc (⟨i, by omega⟩ : Fin (i+1+d))) = _
      rw [Fin.snoc_castSucc]
      exact ih.2

theorem iso {L : FirstOrder.Language.{0,0}} (T : L.Theory) (hT : T.IsComplete)
    (M N : T.ModelType.{0,0,0}) (hMc : Countable M) (hNc : Countable N)
    (hM : AtomicM M) (hN : AtomicM N) : Nonempty (M ≃[L] N) := by
  obtain ⟨e, he⟩ := exists_surjective_nat M
  obtain ⟨e', he'⟩ := exists_surjective_nat N
  let S := stage hT M N hM hN e e'
  let x : ℕ → M := fun i => (S (i+1)).a (Fin.last i)
  let y : ℕ → N := fun i => (S (i+1)).b (Fin.last i)
  have coh : ∀ k, (S k).a = (fun j : Fin k => x j) ∧ (S k).b = (fun j : Fin k => y j) := by
    intro k
    constructor
    · funext j
      obtain ⟨j, hj⟩ := j
      obtain ⟨d, rfl⟩ : ∃ d, k = j+1+d := ⟨k - j - 1, by omega⟩
      exact (stage_coh hT M N hM hN e e' j d).1
    · funext j
      obtain ⟨j, hj⟩ := j
      obtain ⟨d, rfl⟩ : ∃ d, k = j+1+d := ⟨k - j - 1, by omega⟩
      exact (stage_coh hT M N hM hN e e' j d).2
  have hxy : ∀ k (ψ : L.Formula (Fin k)), ψ.Realize (fun j : Fin k => x j) ↔
      ψ.Realize (fun j : Fin k => y j) := by
    intro k ψ
    have h := (S k).h
    rw [(coh k).1, (coh k).2] at h
    exact realize_iff_of_typeOf h ψ
  have eqiff : ∀ i j, x i = x j ↔ y i = y j := by
    intro i j
    have := hxy (i+j+1) ((Term.var (⟨i, by omega⟩ : Fin (i+j+1))).equal (Term.var ⟨j, by omega⟩))
    simpa using this
  have hxs : ∀ m, ∃ i, x i = m := by
    intro m
    obtain ⟨j, hj⟩ := he m
    exact ⟨2*j, by rw [← hj]; exact stage_even hT M N hM hN e e' j⟩
  have hys : ∀ n, ∃ i, y i = n := by
    intro n
    obtain ⟨j, hj⟩ := he' n
    exact ⟨2*j+1, by rw [← hj]; exact stage_odd hT M N hM hN e e' j⟩
  let F : M → N := fun m => y (Classical.choose (hxs m))
  have hF : ∀ i, F (x i) = y i := fun i => (eqiff _ i).1 (Classical.choose_spec (hxs (x i)))
  let G : N → M := fun n => x (Classical.choose (hys n))
  have hG : ∀ i, G (y i) = x i := fun i => (eqiff _ i).2 (Classical.choose_spec (hys (y i)))
  refine ⟨⟨⟨F, G, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro m
    obtain ⟨i, rfl⟩ := hxs m
    rw [hF, hG]
  · intro n
    obtain ⟨i, rfl⟩ := hys n
    rw [hG, hF]
  · intro l f v
    choose idx hidx using fun t => hxs (v t)
    obtain ⟨j, hj⟩ := hxs (Structure.funMap f v)
    have hb : ∀ t, idx t < j + Finset.univ.sup idx + 1 := fun t => by
      have := Finset.le_sup (f := idx) (Finset.mem_univ t)
      omega
    let K := j + Finset.univ.sup idx + 1
    have h := hxy K ((Term.func f (fun t => Term.var (⟨idx t, hb t⟩ : Fin K))).equal
      (Term.var ⟨j, by omega⟩))
    simp only [Formula.realize_equal, Term.realize_func, Term.realize_var] at h
    have hv : (fun t => x (idx t)) = v := funext hidx
    have hFv : (F ∘ v) = (fun t => y (idx t)) := by
      funext t; simp only [Function.comp_apply, ← hidx t, hF]
    rw [hv, hj] at h
    show F (Structure.funMap f v) = Structure.funMap f (F ∘ v)
    rw [hFv, h.1 rfl, ← hj, hF]
  · intro l r v
    choose idx hidx using fun t => hxs (v t)
    have hb : ∀ t, idx t < Finset.univ.sup idx + 1 := fun t => by
      have := Finset.le_sup (f := idx) (Finset.mem_univ t)
      omega
    let K := Finset.univ.sup idx + 1
    have h := hxy K (r.formula (fun t => Term.var (⟨idx t, hb t⟩ : Fin K)))
    simp only [Formula.realize_rel, Term.realize_var] at h
    have hv : (fun t => x (idx t)) = v := funext hidx
    have hFv : (F ∘ v) = (fun t => y (idx t)) := by
      funext t; simp only [Function.comp_apply, ← hidx t, hF]
    rw [hv] at h
    show Structure.RelMap r (F ∘ v) ↔ Structure.RelMap r v
    rw [hFv, h]

end VaughtAtomicUnique

theorem OMA.solution : OMA.R_VaughtConjecture_vaught_conjecture_R1_H2_R1.H3 := by
  intro L T hT M N hMc hNc hMa hNa
  exact VaughtAtomicUnique.iso T hT M N hMc hNc hMa hNa
