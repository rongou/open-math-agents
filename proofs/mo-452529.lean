import OMAStatements.S_mo_452529

/-
Crux. For every set A of naturals with a computable characteristic function,
there is a partial recursive function u on pairs of naturals. For every set B
of naturals, every valid notation α, every A-hierarchy H and B-hierarchy K
through α, every β ≤ₒ α,
and every n, u(β,n) terminates and gives an instruction which computes
characteristic (H β) n, either as a constant bit or by one query to K β.
At a limit notation the instruction is inherited from its fundamental
sequence, with its oracle query moved to the corresponding column.
-/

namespace OMA.S_mo_452529

private theorem stepShape {a b : ℕ} (h : NotationStep a b) :
    (a ≠ 0 ∧ b = 2 ^ a) ∨
      ∃ (e : Program) (n : ℕ), a ∈ e.eval n ∧ b = 3 * 5 ^ e.encodeCode := by
  cases h with
  | succ a ha => exact Or.inl ⟨ha, rfl⟩
  | limit e n a ha => exact Or.inr ⟨e, n, ha, rfl⟩

private theorem succParity {a : ℕ} (ha : a ≠ 0) : 2 ^ a % 2 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  rw [pow_succ, Nat.mul_mod]
  simp

private theorem limitParity (a : ℕ) : (3 * 5 ^ a) % 2 = 1 := by
  have hp : 5 ^ a % 2 = 1 := by
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ, Nat.mul_mod, ih]
  rw [Nat.mul_mod, hp]

private theorem succ_ne_limit {a : ℕ} (ha : a ≠ 0) (e : Program) :
    2 ^ a ≠ 3 * 5 ^ e.encodeCode := by
  intro h
  have hm := congrArg (fun n : ℕ => n % 2) h
  rw [succParity ha, limitParity] at hm
  omega

private theorem limit_ne_one (e : Program) : 3 * 5 ^ e.encodeCode ≠ 1 := by
  have h : 0 < 5 ^ e.encodeCode := pow_pos (by decide) _
  omega

private theorem no_step_one {a : ℕ} (h : NotationStep a 1) : False := by
  rcases stepShape h with ⟨ha, he⟩ | ⟨e, _, _, he⟩
  · have hm := congrArg (fun n : ℕ => n % 2) he
    rw [succParity ha] at hm
    omega
  · exact limit_ne_one e he.symm

private theorem step_into_succ {a b : ℕ} (ha : a ≠ 0)
    (h : NotationStep b (2 ^ a)) : b = a := by
  rcases stepShape h with ⟨_, he⟩ | ⟨e, _, _, he⟩
  · exact (Nat.pow_right_injective (by decide : 1 < 2) he).symm
  · exact (succ_ne_limit ha e he).elim

private theorem step_into_limit {e : Program} {a : ℕ}
    (h : NotationStep a (3 * 5 ^ e.encodeCode)) : ∃ n, a ∈ e.eval n := by
  rcases stepShape h with ⟨ha, he⟩ | ⟨d, n, hn, he⟩
  · exact (succ_ne_limit ha e he.symm).elim
  · have hp : 5 ^ e.encodeCode = 5 ^ d.encodeCode := by omega
    have hcode := Nat.pow_right_injective (by decide : 1 < 5) hp
    have hed : e = d := Encodable.encode_injective (by
      simpa only [Nat.Partrec.Code.encodeCode_eq] using hcode)
    exact ⟨n, hed ▸ hn⟩

private theorem valid_ne_zero {a : ℕ} (h : KleeneO a) : a ≠ 0 := by
  cases h with
  | zero => decide
  | succ a _ => exact pow_ne_zero _ (by decide)
  | limit e _ _ _ _ => exact mul_ne_zero (by decide) (pow_ne_zero _ (by decide))

private theorem valid_acc {a : ℕ} (h : KleeneO a) : Acc NotationStep a := by
  induction h with
  | zero => exact ⟨_, fun _ hs => (no_step_one hs).elim⟩
  | succ a ha ih =>
      refine ⟨_, fun b hs => ?_⟩
      rwa [step_into_succ (valid_ne_zero ha) hs]
  | limit e s evals _ _ ih =>
      refine ⟨_, fun b hs => ?_⟩
      obtain ⟨n, hn⟩ := step_into_limit hs
      rw [Part.mem_unique hn (evals n)]
      exact ih n

private theorem step_valid {a b : ℕ} (hs : NotationStep a b)
    (hb : KleeneO b) : KleeneO a := by
  cases hb with
  | zero => exact (no_step_one hs).elim
  | succ b hb => rwa [step_into_succ (valid_ne_zero hb) hs]
  | limit e s evals valid _ =>
      obtain ⟨n, hn⟩ := step_into_limit hs
      rw [Part.mem_unique hn (evals n)]
      exact valid n

private theorem valid_below {a b : ℕ} (hle : kleeneLE a b)
    (hb : KleeneO b) : KleeneO a := by
  rcases hle with rfl | hlt
  · exact hb
  · induction hlt with
    | single h => exact step_valid h hb
    | tail _ h ih => exact ih (step_valid h hb)

private theorem below_step {a b c : ℕ} (h : NotationStep a b)
    (hle : kleeneLE b c) : kleeneLE a c := by
  refine Or.inr ?_
  rcases hle with rfl | hbc
  · exact .single h
  · exact (.single h : Relation.TransGen NotationStep a b).trans hbc

private noncomputable def nextStage (A : Set ℕ) (a : ℕ)
    (prev : ∀ b, NotationStep b a → Set ℕ) : Set ℕ := by
  classical
  exact if hs : ∃ b, b ≠ 0 ∧ a = 2 ^ b then
    turingJump (prev hs.choose (by
      have h := NotationStep.succ hs.choose hs.choose_spec.1
      exact Eq.mp (congrArg (NotationStep hs.choose) hs.choose_spec.2.symm) h))
  else if hl : ∃ e : Program, a = 3 * 5 ^ e.encodeCode then
    {p | ∃ (b : ℕ) (hb : b ∈ hl.choose.eval (Nat.unpair p).1),
      (Nat.unpair p).2 ∈ prev b (by
        have h := NotationStep.limit hl.choose (Nat.unpair p).1 b hb
        exact Eq.mp (congrArg (NotationStep b) hl.choose_spec.symm) h)}
  else A

private noncomputable def stage (A : Set ℕ) (a : ℕ) (h : Acc NotationStep a) : Set ℕ :=
  h.recOn (motive := fun _ _ => Set ℕ) fun b _ prev => nextStage A b prev

private theorem stage_eq (A : Set ℕ) (a : ℕ) (h : Acc NotationStep a) :
    stage A a h = nextStage A a (fun b hb => stage A b (h.inv hb)) := by
  cases h
  rfl

private noncomputable def allStages (A : Set ℕ) (a : ℕ) : Set ℕ := by
  classical
  exact if ha : Acc NotationStep a then stage A a ha else ∅

private theorem allStages_eq (A : Set ℕ) (a : ℕ) (h : Acc NotationStep a) :
    allStages A a = nextStage A a (fun b _ => allStages A b) := by
  rw [allStages, dif_pos h, stage_eq]
  congr 1
  funext b hb
  rw [allStages, dif_pos (h.inv hb)]

private theorem allStages_hierarchy (A : Set ℕ) {α : ℕ} (ha : KleeneO α) :
    JumpHierarchy A α (allStages A) := by
  classical
  constructor
  · rw [allStages_eq _ _ (valid_acc KleeneO.zero), nextStage]
    have nhs : ¬ ∃ b : ℕ, b ≠ 0 ∧ 1 = 2 ^ b := by
      rintro ⟨b, hb, h⟩
      exact no_step_one (h.symm ▸ NotationStep.succ b hb)
    have nhl : ¬ ∃ e : Program, 1 = 3 * 5 ^ e.encodeCode := by
      rintro ⟨e, he⟩
      exact limit_ne_one e he.symm
    rw [dif_neg nhs, dif_neg nhl]
  · intro a ha0 hle
    rw [allStages_eq _ _ (valid_acc (valid_below hle ha)), nextStage]
    have hs : ∃ b : ℕ, b ≠ 0 ∧ 2 ^ a = 2 ^ b := ⟨a, ha0, rfl⟩
    rw [dif_pos hs]
    exact congrArg (fun b => turingJump (allStages A b))
      (Nat.pow_right_injective (by decide : 1 < 2) hs.choose_spec.2).symm
  · intro e hle
    rw [allStages_eq _ _ (valid_acc (valid_below hle ha)), nextStage]
    have nhs : ¬ ∃ b : ℕ, b ≠ 0 ∧ 3 * 5 ^ e.encodeCode = 2 ^ b := by
      rintro ⟨b, hb, h⟩
      exact succ_ne_limit hb e h.symm
    have hl : ∃ d : Program, 3 * 5 ^ e.encodeCode = 3 * 5 ^ d.encodeCode := ⟨e, rfl⟩
    rw [dif_neg nhs, dif_pos hl]
    have he := hl.choose_spec
    have hp : 5 ^ e.encodeCode = 5 ^ hl.choose.encodeCode := by omega
    have hc := Nat.pow_right_injective (by decide : 1 < 5) hp
    have hd : hl.choose = e := Encodable.encode_injective (by
      simpa only [Nat.Partrec.Code.encodeCode_eq] using hc.symm)
    simp only [hd, exists_prop]

private def zeroTree : Set (List ℕ) := {s | ∀ x ∈ s, x = 0}

private theorem zeroTree_path : IsPath zeroTree (fun _ => 0) := by
  intro n x hx
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
  exact hi.symm

private theorem path_zeroTree {f : ℕ → ℕ} (hf : IsPath zeroTree f) : f = fun _ => 0 := by
  funext n
  exact hf (n + 1) (f n) (List.mem_ofFn.mpr ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩)

private theorem zeroTree_computable : IsComputableTree zeroTree := by
  refine ⟨?_, fun s => decide (s.map (fun _ => 0) = s), ?_, ?_⟩
  · intro s t h x hx
    exact h x (List.mem_append_left _ hx)
  · exact (Primrec.eq.comp (Primrec.list_map Primrec.id (Primrec.const 0).to₂)
      Primrec.id).decide.to_comp
  · intro s
    change decide (s.map (fun _ => 0) = s) = true ↔ ∀ x ∈ s, x = 0
    simp only [decide_eq_true_eq]
    induction s with
    | nil => simp
    | cons x s ih =>
      simp only [List.map_cons, List.cons.injEq]
      constructor
      · rintro ⟨hx, hs⟩ y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx.symm
        · exact ih.mp hs y hy
      · intro h
        exact ⟨(h x (List.mem_cons_self ..)).symm,
          ih.mpr fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

open Nat.Partrec.Code

-- Instructions 0 and 1 are constant bits. Instruction q + 2 reads oracle bit q.
private noncomputable def answer (B : Set ℕ) (q : ℕ) : ℕ :=
  if q < 2 then q else characteristic B (q - 2)

private def translates (c : Program) (a : ℕ) (A B : Set ℕ) : Prop :=
  ∀ n, ∃ q ∈ c.eval (Nat.pair a n), answer B q = characteristic A n

private def finiteAnswer (s : List ℕ) (q : ℕ) : Option ℕ :=
  if q < 2 then some q else s[q - 2]?

private theorem finiteAnswer_comp : Computable₂ finiteAnswer :=
  (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const 2))
    (Primrec.option_some.comp Primrec.snd)
    (Primrec.list_getElem?.comp Primrec.fst
      (Primrec.nat_sub.comp Primrec.snd (Primrec.const 2)))).to_comp

private theorem finiteAnswer_sound {B : Set ℕ} {m q x : ℕ}
    (h : x ∈ (finiteAnswer (initialSegment (characteristic B) m) q : Part ℕ)) :
    x = answer B q := by
  by_cases hq : q < 2
  · simpa [finiteAnswer, answer, hq] using h
  · simp only [finiteAnswer, answer, hq, if_false, initialSegment, List.getElem?_ofFn] at h ⊢
    split at h <;> simp_all

private theorem finiteAnswer_full {B : Set ℕ} {m q : ℕ} (hm : q < m) :
    (finiteAnswer (initialSegment (characteristic B) m) q : Part ℕ) =
      Part.some (answer B q) := by
  have hsub : q - 2 < m := by omega
  by_cases hq : q < 2 <;> simp [finiteAnswer, answer, hq, initialSegment, List.getElem?_ofFn, hsub]

private def makePrefix (c : Program) (a : ℕ) (s : List ℕ) (n : ℕ) : Part (List ℕ) :=
  n.rec (Part.some []) fun i ih => ih.bind fun t =>
    (c.eval (Nat.pair a i)).bind fun q =>
    (finiteAnswer s q : Part ℕ).map fun x => t ++ [x]

private theorem makePrefix_partrec :
    Partrec (fun p : (Program × ℕ) × (List ℕ × ℕ) => makePrefix p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold makePrefix
  refine Partrec.nat_rec (g := fun _ => Part.some []) (h :=
    fun (p : (Program × ℕ) × (List ℕ × ℕ)) (z : ℕ × List ℕ) =>
    (p.1.1.eval (Nat.pair p.1.2 z.1)).bind fun q =>
      (finiteAnswer p.2.1 q : Part ℕ).map fun x => z.2 ++ [x])
    (Computable.snd.comp Computable.snd) (Computable.const ([] : List ℕ)) ?_
  let Z := ((Program × ℕ) × (List ℕ × ℕ)) × (ℕ × List ℕ)
  have hEval : Partrec (fun p : Z => p.1.1.1.eval (Nat.pair p.1.1.2 p.2.1)) :=
    eval_part.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Primrec₂.natPair.to_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
        (Computable.fst.comp Computable.snd))
  have hRead : Partrec (fun p : Z × ℕ => (finiteAnswer p.1.1.2.1 p.2 : Part ℕ)) :=
    (finiteAnswer_comp.comp (Computable.fst.comp (Computable.snd.comp
      (Computable.fst.comp Computable.fst))) Computable.snd).ofOption
  have hAppend : Computable₂ (fun (p : Z × ℕ) (x : ℕ) => p.1.2.2 ++ [x]) :=
    (Computable.list_concat.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.fst.comp Computable.fst))) Computable.snd).to₂
  exact (hEval.bind (hRead.map hAppend).to₂).to₂

private theorem segment_succ (f : ℕ → ℕ) (n : ℕ) :
    initialSegment f (n + 1) = initialSegment f n ++ [f n] := by
  simpa [initialSegment, List.concat_eq_append] using
    (List.ofFn_succ' (fun i : Fin (n + 1) => f i))

private theorem makePrefix_sound {c : Program} {a : ℕ} {A B : Set ℕ}
    (h : translates c a A B) (m n : ℕ) {t : List ℕ}
    (ht : t ∈ makePrefix c a (initialSegment (characteristic B) m) n) :
    t = initialSegment (characteristic A) n := by
  induction n generalizing t with
  | zero => simpa [makePrefix, initialSegment] using ht
  | succ n ih =>
    obtain ⟨u, hu, ht⟩ := Part.mem_bind_iff.mp ht
    obtain ⟨q, hq, ht⟩ := Part.mem_bind_iff.mp ht
    obtain ⟨x, hx, rfl⟩ := (Part.mem_map_iff _).mp ht
    obtain ⟨q', hq', he⟩ := h n
    have hqq := Part.mem_unique hq' hq
    subst q'
    rw [segment_succ, ih hu, finiteAnswer_sound hx, he]

private theorem makePrefix_full {c : Program} {a : ℕ} {A B : Set ℕ}
    (h : translates c a A B) (n : ℕ) : ∃ k, ∀ m ≥ k,
    makePrefix c a (initialSegment (characteristic B) m) n =
      Part.some (initialSegment (characteristic A) n) := by
  induction n with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨q, hq, he⟩ := h n
    refine ⟨max k (q + 1), fun m hm => ?_⟩
    change (makePrefix c a (initialSegment (characteristic B) m) n).bind
      (fun t => (c.eval (Nat.pair a n)).bind fun q =>
        (finiteAnswer (initialSegment (characteristic B) m) q : Part ℕ).map
          fun x => t ++ [x]) = _
    rw [hk m (by omega), Part.bind_some, Part.eq_some_iff.mpr hq, Part.bind_some,
      finiteAnswer_full (by omega), Part.map_some, he, segment_succ]

-- A length of Nat.pair n k requests n source bits and allows arbitrary padding k.
private def liftedRun (p : Program × (ℕ × ℕ)) (s : List ℕ) : Part ℕ :=
  (makePrefix p.1 p.2.1 s (Nat.unpair s.length).1).bind fun t =>
    (ofNatCode p.2.2).eval (Encodable.encode t)

private theorem ofNatCode_comp : Computable ofNatCode := by
  rw [← ofNatCode_eq]
  exact Computable.ofNat _

private theorem liftedRun_partrec : Partrec₂ liftedRun := by
  have hInput : Computable (fun p : (Program × (ℕ × ℕ)) × List ℕ =>
      ((p.1.1, p.1.2.1), p.2, (Nat.unpair p.2.length).1)) :=
    ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp
      (Computable.snd.comp Computable.fst))).pair (Computable.snd.pair
        (Computable.fst.comp (Computable.unpair.comp (Computable.list_length.comp Computable.snd))))
  have hRun : Partrec₂ (fun (p : (Program × (ℕ × ℕ)) × List ℕ) (s : List ℕ) =>
      (ofNatCode p.1.2.2).eval (Encodable.encode s)) :=
    (eval_part.comp (ofNatCode_comp.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.fst.comp Computable.fst)))) (Computable.encode.comp Computable.snd)).to₂
  exact (makePrefix_partrec.comp hInput).bind hRun

private theorem liftedRun_correct {c : Program} {a e : ℕ} {A B : Set ℕ}
    (h : translates c a A B) :
    (∃ m, (liftedRun (c, a, e) (initialSegment (characteristic B) m)).Dom) ↔
      e ∈ turingJump A := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hm
    obtain ⟨t, ht, hx⟩ := Part.mem_bind_iff.mp hx
    have he := makePrefix_sound h m _ ht
    exact ⟨(Nat.unpair (initialSegment (characteristic B) m).length).1,
      Part.dom_iff_mem.mpr ⟨x, he ▸ hx⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := makePrefix_full h n
    refine ⟨Nat.pair n k, ?_⟩
    have hLen : (initialSegment (characteristic B) (Nat.pair n k)).length = Nat.pair n k := by
      simp [initialSegment]
    simp only [liftedRun, hLen, Nat.unpair_pair]
    rw [hk _ (Nat.right_le_pair _ _), Part.bind_some]
    exact hn

private theorem exists_lift : ∃ lift : Program × (ℕ × ℕ) → ℕ,
    Computable lift ∧ ∀ (c : Program) (a e : ℕ) (s : List ℕ),
      (ofNatCode (lift (c, a, e))).eval (Encodable.encode s) = liftedRun (c, a, e) s := by
  let run : ℕ →. ℕ := fun n => liftedRun
    ((Encodable.decode (Nat.unpair n).1).getD (Nat.Partrec.Code.zero, 0, 0))
    ((Encodable.decode (Nat.unpair n).2).getD [])
  have hr : Partrec run := liftedRun_partrec.comp
    ((Computable.decode.comp (Computable.fst.comp Computable.unpair)).option_getD
      (Computable.const (Nat.Partrec.Code.zero, 0, 0)))
    ((Computable.decode.comp (Computable.snd.comp Computable.unpair)).option_getD (Computable.const []))
  obtain ⟨d, hd⟩ := exists_code.mp (Partrec.nat_iff.mp hr)
  obtain ⟨sm, hsm, hs⟩ := smn
  refine ⟨fun p => (sm d (Encodable.encode p)).encodeCode, ?_, ?_⟩
  · simpa only [← encodeCode_eq] using Computable.encode.comp
      (hsm.comp (Computable.const d) Computable.encode)
  · intro c a e s
    rw [← ofNatCode_eq, ← encodeCode_eq, Denumerable.ofNat_encode, hs, hd]
    simp [run]

private def findPower (b d a : ℕ) : Part ℕ :=
  Nat.rfind fun k => Part.some (decide (d * b ^ k = a))

private theorem pow_primrec (b : ℕ) : Primrec (fun k : ℕ => b ^ k) := by
  apply (Primrec.nat_rec₁ 1 (show Primrec₂ (fun (_ : ℕ) (v : ℕ) => v * b) from
    Primrec.nat_mul.comp Primrec.snd (Primrec.const b))).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x : ℕ => x * b) ih

private theorem findPower_partrec (b d : ℕ) : Partrec (findPower b d) :=
  Partrec.rfind ((Primrec.eq.comp
    (Primrec.nat_mul.comp (Primrec.const d) ((pow_primrec b).comp Primrec.snd))
    Primrec.fst).decide.to_comp.to₂.partrec₂)

private theorem findPower_at {b d : ℕ} (hb : 1 < b) (hd : 0 < d) (a : ℕ) :
    findPower b d (d * b ^ a) = Part.some a := by
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  refine ⟨by simp, ?_⟩
  intro k hk
  have hn : d * b ^ k ≠ d * b ^ a := by
    intro he
    have hp : b ^ k = b ^ a := Nat.eq_of_mul_eq_mul_left hd he
    exact (Nat.ne_of_lt hk) (Nat.pow_right_injective hb hp)
  simp [hn]

private def moveQuery (i q : ℕ) : ℕ := if q < 2 then q else Nat.pair i (q - 2) + 2

private theorem moveQuery_comp : Computable₂ moveQuery :=
  (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const 2)) Primrec.snd
    (Primrec.nat_add.comp (Primrec₂.natPair.comp Primrec.fst
      (Primrec.nat_sub.comp Primrec.snd (Primrec.const 2))) (Primrec.const 2))).to_comp

private def limitRun (c : Program) (e n : ℕ) : Part ℕ :=
  ((ofNatCode e).eval (Nat.unpair n).1).bind fun b =>
    (c.eval (Nat.pair b (Nat.unpair n).2)).map (moveQuery (Nat.unpair n).1)

private theorem limitRun_partrec :
    Partrec (fun p : Program × (ℕ × ℕ) => limitRun p.1 p.2.1 p.2.2) := by
  let P := Program × (ℕ × ℕ)
  have hE : Partrec (fun p : P => (ofNatCode p.2.1).eval (Nat.unpair p.2.2).1) :=
    eval_part.comp (ofNatCode_comp.comp (Computable.fst.comp Computable.snd))
      (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.snd)))
  have hC : Partrec (fun p : P × ℕ => p.1.1.eval (Nat.pair p.2 (Nat.unpair p.1.2.2).2)) :=
    eval_part.comp (Computable.fst.comp Computable.fst)
      (Primrec₂.natPair.to_comp.comp Computable.snd (Computable.snd.comp
        (Computable.unpair.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))))
  have hM : Computable₂ (fun (p : P × ℕ) q => moveQuery (Nat.unpair p.1.2.2).1 q) :=
    (moveQuery_comp.comp (Computable.fst.comp (Computable.unpair.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))))
      Computable.snd).to₂
  exact hE.bind (hC.map hM).to₂

private def translateBody (L : Program × (ℕ × ℕ) → ℕ) (root : ℕ → ℕ)
    (p : Program × (ℕ × ℕ)) : Part ℕ :=
  bif p.2.1 == 1 then Part.some (root p.2.2)
  else bif p.2.1 % 2 == 0 then
    (findPower 2 1 p.2.1).map fun b => L (p.1, b, p.2.2) + 2
  else (findPower 5 3 p.2.1).bind fun e => limitRun p.1 e p.2.2

private theorem translateBody_partrec {L : Program × (ℕ × ℕ) → ℕ} {root : ℕ → ℕ}
    (hL : Computable L) (hr : Computable root) : Partrec (translateBody L root) := by
  apply Partrec.cond
  · exact (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)).to_comp
  · exact (hr.comp (Computable.snd.comp Computable.snd)).partrec
  apply Partrec.cond
  · exact (Primrec.beq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.const 2)) (Primrec.const 0)).to_comp
  · apply Partrec.map ((findPower_partrec 2 1).comp (Computable.fst.comp Computable.snd))
    exact (Primrec.nat_add.to_comp.comp (hL.comp ((Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)))))
      (Computable.const 2)).to₂
  · apply Partrec.bind ((findPower_partrec 5 3).comp (Computable.fst.comp Computable.snd))
    exact (limitRun_partrec.comp ((Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))))).to₂

private theorem characteristic_lt (A : Set ℕ) (n : ℕ) : characteristic A n < 2 := by
  classical
  simp only [characteristic]
  split <;> decide

private theorem characteristic_congr {A B : Set ℕ} {m n : ℕ} (h : m ∈ A ↔ n ∈ B) :
    characteristic A m = characteristic B n := by
  classical
  simp only [characteristic]
  rw [h]

private theorem column_mem {A : Set ℕ} {α : ℕ} {H : ℕ → Set ℕ} {e : Program}
    (hH : JumpHierarchy A α H) (hle : kleeneLE (3 * 5 ^ e.encodeCode) α)
    {i b x : ℕ} (hb : b ∈ e.eval i) :
    Nat.pair i x ∈ H (3 * 5 ^ e.encodeCode) ↔ x ∈ H b := by
  rw [hH.limit e hle]
  change (∃ a, a ∈ e.eval (Nat.unpair (Nat.pair i x)).1 ∧ _ ) ↔ _
  simp only [Nat.unpair_pair]
  constructor
  · rintro ⟨a, ha, hx⟩
    exact Part.mem_unique ha hb ▸ hx
  · exact fun hx => ⟨b, hb, hx⟩

private theorem moved_answer {B : Set ℕ} {α : ℕ} {K : ℕ → Set ℕ} {e : Program}
    (hK : JumpHierarchy B α K) (hle : kleeneLE (3 * 5 ^ e.encodeCode) α)
    {i b : ℕ} (hb : b ∈ e.eval i) (q : ℕ) :
    answer (K (3 * 5 ^ e.encodeCode)) (moveQuery i q) = answer (K b) q := by
  by_cases hq : q < 2
  · simp [answer, moveQuery, hq]
  · rw [moveQuery, if_neg hq, answer, if_neg (by omega), Nat.add_sub_cancel,
      answer, if_neg hq]
    exact characteristic_congr (column_mem hK hle hb)

private theorem uniform_translates {A : Set ℕ} (hA : Computable (characteristic A)) :
    ∃ c : Program, ∀ (B : Set ℕ) (α : ℕ) (H K : ℕ → Set ℕ),
      KleeneO α → JumpHierarchy A α H → JumpHierarchy B α K →
      ∀ β, kleeneLE β α → translates c β (H β) (K β) := by
  obtain ⟨L, hL, L_spec⟩ := exists_lift
  obtain ⟨c, hc⟩ := fixed_point₂ ((translateBody_partrec hL hA).comp
    (Computable.fst.pair (Computable.unpair.comp Computable.snd))).to₂
  have unfold_c (a n : ℕ) : c.eval (Nat.pair a n) =
      translateBody L (characteristic A) (c, a, n) := by
    rw [hc]
    simp [Nat.unpair_pair]
  refine ⟨c, ?_⟩
  intro B α H K hα hH hK β hle
  have hv := valid_below hle hα
  induction hv with
  | zero =>
    intro n
    refine ⟨characteristic A n, ?_, ?_⟩
    · simp [unfold_c, translateBody]
    · rw [answer, if_pos (characteristic_lt A n), hH.zero]
  | succ a ha ih =>
    have ha0 := valid_ne_zero ha
    have ha1 : 2 ^ a ≠ 1 := by
      have hm := succParity ha0
      omega
    have ht := ih (below_step (.succ a ha0) hle)
    have hfind : findPower 2 1 (2 ^ a) = Part.some a := by
      simpa using (findPower_at (by decide : 1 < 2) (by decide : 0 < 1) a)
    have hflag : ((2 ^ a : ℕ) == 1) = false := beq_false_of_ne ha1
    intro n
    refine ⟨L (c, a, n) + 2, ?_, ?_⟩
    · simp [unfold_c, translateBody, hflag, succParity ha0, hfind]
    · rw [answer, if_neg (by omega), Nat.add_sub_cancel, hH.succ a ha0 hle, hK.succ a ha0 hle]
      apply characteristic_congr
      simpa only [turingJump, Set.mem_setOf_eq, L_spec] using liftedRun_correct (e := n) ht
  | limit e s evals _ _ ih =>
    intro n
    let i := (Nat.unpair n).1
    let j := (Nat.unpair n).2
    have ht := ih i (below_step (.limit e i (s i) (evals i)) hle)
    obtain ⟨q, hq, hanswer⟩ := ht j
    refine ⟨moveQuery i q, ?_, ?_⟩
    · have hcode : ofNatCode e.encodeCode = e := by
        rw [← ofNatCode_eq, ← encodeCode_eq, Denumerable.ofNat_encode]
      have hRun : moveQuery i q ∈ limitRun c e.encodeCode n := by
        rw [limitRun, hcode]
        exact Part.mem_bind_iff.mpr ⟨s i, evals i, (Part.mem_map_iff _).mpr ⟨q, hq, rfl⟩⟩
      have hflag : ((3 * 5 ^ e.encodeCode : ℕ) == 1) = false := beq_false_of_ne (limit_ne_one e)
      simpa [unfold_c, translateBody, hflag, limitParity,
        findPower_at (by decide : 1 < 5) (by decide : 0 < 3)] using hRun
    · rw [moved_answer hK hle (evals i), hanswer]
      apply characteristic_congr
      have hp : Nat.pair i j = n := Nat.pair_unpair n
      change j ∈ H (s i) ↔ n ∈ H (3 * 5 ^ e.encodeCode)
      rw [← hp]
      exact (column_mem hH hle (evals i)).symm

private theorem recursive_of_primrec {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (h : Primrec f) :
    Nat.RecursiveIn O (fun n => Part.some (f n)) :=
  (Partrec.nat_iff.mp h.to_comp.partrec).recursiveIn

private theorem reduces_by_answer {A B : Set ℕ} {u : ℕ →. ℕ} (hu : Partrec u)
    (hs : ∀ n, ∃ q ∈ u n, answer B q = characteristic A n) : reducesTo A B := by
  let O : Set (ℕ →. ℕ) := {fun n => Part.some (characteristic B n)}
  change RecursiveIn O (fun n => Part.some (characteristic A n))
  apply RecursiveIn.iff_nat.mpr
  have hOracle : Nat.RecursiveIn O (fun n => Part.some (characteristic B n)) :=
    .oracle _ (Set.mem_singleton_iff.mpr rfl)
  have hSub : Nat.RecursiveIn O (fun n => Part.some (n - 2)) :=
    recursive_of_primrec (Primrec.nat_sub.comp Primrec.id (Primrec.const 2))
  have hId : Nat.RecursiveIn O (fun n => Part.some n) := recursive_of_primrec Primrec.id
  have hSelect : Nat.RecursiveIn O (fun n => Part.some
      (if (Nat.unpair n).1 < 2 then (Nat.unpair n).1 else (Nat.unpair n).2)) :=
    recursive_of_primrec (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.const 2)) (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
  have hRead : Nat.RecursiveIn O (fun n => Part.some (answer B n)) := by
    apply (hSelect.comp (hId.pair (hOracle.comp hSub))).of_eq
    intro n
    simp [Seq.seq, answer]
  apply (hRead.comp (Partrec.nat_iff.mp hu).recursiveIn).of_eq_tot
  intro n
  obtain ⟨q, hq, he⟩ := hs n
  exact Part.mem_bind_iff.mpr ⟨q, hq, Part.mem_some_iff.mpr he.symm⟩

private theorem translates_reduces {c : Program} {a : ℕ} {A B : Set ℕ}
    (h : translates c a A B) : reducesTo A B :=
  reduces_by_answer ((eval_part.comp (Computable.const c)
    (Primrec₂.natPair.to_comp.comp (Computable.const a) Computable.id))) h

private theorem join_to_left {A B : Set ℕ} (hB : Computable (characteristic B)) :
    reducesTo (turingJoin A B) A := by
  let u : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 + 2 else characteristic B (n / 2)
  have hu : Computable u := by
    apply (Computable.cond (c := fun n : ℕ => n % 2 == 0)
      (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0)).to_comp
      (Primrec.nat_add.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
        (Primrec.const 2)).to_comp
      (hB.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp)).of_eq
    intro n
    by_cases h : n % 2 = 0
    · simp [u, h]
    · have hb : (n % 2 == 0) = false := beq_false_of_ne h
      simp [u, h, hb]
  refine reduces_by_answer hu.partrec fun n => ⟨u n, Part.mem_some _, ?_⟩
  dsimp only [u]
  by_cases h : n % 2 = 0
  · rw [if_pos h, answer, if_neg (by omega), Nat.add_sub_cancel]
    apply characteristic_congr
    change _ ↔ (n % 2 = 0 ∧ n / 2 ∈ A) ∨ (n % 2 = 1 ∧ n / 2 ∈ B)
    simp [h]
  · have h1 : n % 2 = 1 := by omega
    rw [if_neg h, answer, if_pos (characteristic_lt B _)]
    apply characteristic_congr
    change _ ↔ (n % 2 = 0 ∧ n / 2 ∈ A) ∨ (n % 2 = 1 ∧ n / 2 ∈ B)
    simp [h1]

private theorem left_to_join (A B : Set ℕ) : reducesTo A (turingJoin A B) := by
  let u : ℕ → ℕ := fun n => 2 * n + 2
  have hu : Computable u := (Primrec.nat_add.comp Primrec.nat_double (Primrec.const 2)).to_comp
  refine reduces_by_answer hu.partrec fun n => ⟨u n, Part.mem_some _, ?_⟩
  dsimp only [u]
  rw [answer, if_neg (by omega), Nat.add_sub_cancel]
  apply characteristic_congr
  change ((2 * n) % 2 = 0 ∧ (2 * n) / 2 ∈ A) ∨
    ((2 * n) % 2 = 1 ∧ (2 * n) / 2 ∈ B) ↔ _
  simp

private theorem zero_graph_comp : Computable (characteristic (graph (fun _ => 0))) := by
  apply (Primrec.ite (Primrec.eq.comp (Primrec.const (0 : ℕ))
    (Primrec.snd.comp Primrec.unpair)) (Primrec.const (1 : ℕ)) (Primrec.const 0)).to_comp.of_eq
  intro n
  classical
  by_cases h : 0 = (Nat.unpair n).2 <;> simp [characteristic, graph, h]

private theorem computable_subgeneric {f : ℕ → ℕ} (hf : Computable (characteristic (graph f)))
    {α : ℕ} (hα : KleeneO α) : Subgeneric f α := by
  let H := allStages ∅
  let K := allStages (graph f)
  have hH := allStages_hierarchy ∅ hα
  have hK := allStages_hierarchy (graph f) hα
  have hEmpty : Computable (characteristic (∅ : Set ℕ)) :=
    (Computable.const 0).of_eq (by intro n; simp [characteristic])
  obtain ⟨c, hc⟩ := uniform_translates hEmpty
  obtain ⟨d, hd⟩ := uniform_translates hf
  have hHK β (hβ : kleeneLE β α) : reducesTo (H β) (K β) :=
    translates_reduces (hc (graph f) α H K hα hH hK β hβ)
  have hKH β (hβ : kleeneLE β α) : reducesTo (K β) (H β) :=
    translates_reduces (hd ∅ α K H hα hK hH β hβ)
  refine ⟨H, K, hH, hK, ?_, ?_⟩
  · intro β hβ
    exact ⟨TuringReducible.trans (join_to_left hf) (hHK β hβ),
      TuringReducible.trans (hKH β hβ) (left_to_join _ _)⟩
  · intro X _ β hβ hX
    exact TuringReducible.trans hX (hKH β hβ)

end OMA.S_mo_452529

open OMA.S_mo_452529 in
theorem OMA.solution : type_of% @OMA.S_mo_452529.main := by
  refine ⟨zeroTree, zeroTree_computable, ⟨fun _ => 0, zeroTree_path⟩, ?_⟩
  intro f hf α hα
  rw [path_zeroTree hf]
  exact computable_subgeneric zero_graph_comp hα
