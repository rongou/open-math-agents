import OMAReductions.R_Constant14_c14_ge_5_R1_H3_R1

-- Reduction Constant14.c14_ge_5.R1.H3.R1.H1.R1 of step Constant14.c14_ge_5.R1.H3.R1.H1
-- Credit: @gravengaard

/-!
# Reduction `Constant14.c14_ge_5.R1.H3.R1.H1.R1`

To resolve the 512 KiB single-file limit separating the ZFC completeness and invariant soundness
machinery (~310 KiB) from the four-state Busy Beaver TNF decider certificates, we factor
`OMA.R_Constant14_c14_ge_5_R1_H3_R1.H1` through explicit finitary non-halting witnesses into four
orthogonal hypotheses:

* `H1`: **ZFC Soundness of Finitary Four-State Non-Halting Witnesses**: any active partial
  four-state binary Turing machine possessing (i) a total transition table, (ii) a guarded
  repeatable segment (translated cycler), (iii) one of the two exceptional two-counter `RepWL`
  sweepers (`[6,3,3,8,15,10,16,1]` or `[6,4,11,6,16,13,2,15]`), or (iv) a Finite Automata
  Reduction (`FAR`) DFA/NFA certificate is `𝗭𝗙𝗖`-provably non-halting.
* `H2`: **Combinatorial TNF Classification for `P 0 0 = 1RA`**: every canonical surviving partial
  four-state table with `P 0 0 = some (some 1, Stmt.write 0 Dir.right)` admits a total table, a
  guarded repeatable segment, or a `FAR` certificate.
* `H3`: **Combinatorial TNF Classification for `P 0 0 = 1RB` (Branch A)**: every canonical
  surviving partial four-state table with `P 0 0 = some (some 1, Stmt.write 1 Dir.right)` whose
  second transition `P 1 0` targets `{0, 1}` or writes `0` (excluding `[6,3,3,8,15,10,16,1]`)
  admits a total table, a guarded repeatable segment, or a `FAR` certificate.
* `H4`: **Combinatorial TNF Classification for `P 0 0 = 1RB` (Branch B)**: every canonical
  surviving partial four-state table with `P 0 0 = some (some 1, Stmt.write 1 Dir.right)` whose
  second transition `P 1 0` targets `2` and writes `1` (excluding `[6,4,11,6,16,13,2,15]`)
  admits a total table, a guarded repeatable segment, or a `FAR` certificate.

Inside `main`, we discharge self-looping `q₀ = 0` tables directly via a 1-step guarded repeatable
segment, deduce from canonical first-visit order that `P 1 0` cannot enter state `3`, route the
two `RepWL` tables directly to `H1`, and assemble `H1`–`H4`.
-/

namespace OMA.R_Constant14_c14_ge_5_R1_H3_R1_H1_R1

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- ZFC soundness of finitary four-state non-halting certificates (total active table, guarded
repeatable segment, the two `RepWL` sweepers, or a Finite Automata Reduction certificate). -/
def H1 : Prop := ∀ P : Machine (Fin 2) (Fin 4),
  (∀ q a out, P q a = some out → out.1 ≠ none) →
  ((∀ q a, (P q a).isSome) ∨
  (∃ (i p : ℕ) (q : Fin 4) (a : Fin 2) (s : Bool) (u : List (Fin 2)) (f : ListBlank (Fin 2)),
    0 < p ∧
    let c := fun t : ListBlank (Fin 2) => (⟨some q,
      if s then ⟨a, u.foldr ListBlank.cons t, f⟩ else ⟨a, f, u.foldr ListBlank.cons t⟩⟩ :
      Cfg (Fin 2) (Fin 4))
    (∃ t, P.multiStep (Machine.init []) i = some (c t)) ∧
    ∀ t, ∃ t', P.multiStep (c t) p = some (c t')) ∨
  (∃ b : Bool, ∀ q a, P q a =
    let l : List ℕ := if b then [6,4,11,6,16,13,2,15] else [6,3,3,8,15,10,16,1]
    let v := l.getD (2 * q.val + a.val) 16
    if v = 16 then none else some (some ⟨v / 4 % 4, Nat.mod_lt _ (by decide)⟩,
      ⟨⟨v / 2 % 2, Nat.mod_lt _ (by decide)⟩, if v % 2 = 0 then .right else .left⟩)) ∨
  ∃ (m : Bool) (k : ℕ) (nx : Fin 2 → Fin (k + 1) → Fin (k + 1))
    (ed : Option (Fin 4 × Fin (k + 1)) → Fin 2 → Option (Fin 4 × Fin (k + 1)) → Bool)
    (bk : Option (Fin 4 × Fin (k + 1)) → Bool),
    nx 0 0 = 0 ∧ (∀ a r, ed none a r = r.isNone) ∧ bk (some (0, 0)) = true ∧ bk none = false ∧
    (∀ p r, bk p = true → ed p 0 r = true → bk r = true) ∧
    ∀ q a l, ed (some (q, l)) a none = true ∨ ∃ q' z, P q a = some (some q', z) ∧
      if (match z.dir with | .left => !m | .right => m) then
        ∀ l' a', nx a' l' = l → ∀ s t,
          ed (some (q', l')) a' s = true → ed s z.symbol t = true → ed (some (q, l)) a t = true
      else ed (some (q, l)) a (some (q', nx z.symbol l)) = true) →
  FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)

/-- Combinatorial TNF non-halting classification for `P 0 0 = 1RA`. -/
def H2 : Prop := ∀ P : Machine (Fin 2) (Fin 4),
  P 0 0 = some (some 1, ⟨0, .right⟩) →
  (∃ q T, P.multiStep (Machine.init []) 107 = some ⟨some q, T⟩) →
  (∀ q a out, P q a = some out → out.1 ≠ none ∧
    ∃ j < 107, ∃ T : Tape (Fin 2), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) →
  (∀ j ≤ 107, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  (∀ q a, (P q a).isSome) ∨
  (∃ (i p : ℕ) (q : Fin 4) (a : Fin 2) (s : Bool) (u : List (Fin 2)) (f : ListBlank (Fin 2)),
    0 < p ∧
    let c := fun t : ListBlank (Fin 2) => (⟨some q,
      if s then ⟨a, u.foldr ListBlank.cons t, f⟩ else ⟨a, f, u.foldr ListBlank.cons t⟩⟩ :
      Cfg (Fin 2) (Fin 4))
    (∃ t, P.multiStep (Machine.init []) i = some (c t)) ∧
    ∀ t, ∃ t', P.multiStep (c t) p = some (c t')) ∨
  ∃ (m : Bool) (k : ℕ) (nx : Fin 2 → Fin (k + 1) → Fin (k + 1))
    (ed : Option (Fin 4 × Fin (k + 1)) → Fin 2 → Option (Fin 4 × Fin (k + 1)) → Bool)
    (bk : Option (Fin 4 × Fin (k + 1)) → Bool),
    nx 0 0 = 0 ∧ (∀ a r, ed none a r = r.isNone) ∧ bk (some (0, 0)) = true ∧ bk none = false ∧
    (∀ p r, bk p = true → ed p 0 r = true → bk r = true) ∧
    ∀ q a l, ed (some (q, l)) a none = true ∨ ∃ q' z, P q a = some (some q', z) ∧
      if (match z.dir with | .left => !m | .right => m) then
        ∀ l' a', nx a' l' = l → ∀ s t,
          ed (some (q', l')) a' s = true → ed s z.symbol t = true → ed (some (q, l)) a t = true
      else ed (some (q, l)) a (some (q', nx z.symbol l)) = true

/-- Combinatorial TNF non-halting classification for `P 0 0 = 1RB` when `P 1 0` targets `{0, 1}`
or writes `0`, excluding the first `RepWL` sweeper `[6,3,3,8,15,10,16,1]`. -/
def H3 : Prop := ∀ P : Machine (Fin 2) (Fin 4),
  P 0 0 = some (some 1, ⟨1, .right⟩) →
  (∃ (q' : Fin 4) (c : Fin 2) (d : Dir), (q' = 0 ∨ q' = 1 ∨ c = 0) ∧ P 1 0 = some (some q', ⟨c, d⟩)) →
  (∃ q T, P.multiStep (Machine.init []) 107 = some ⟨some q, T⟩) →
  (∀ q a out, P q a = some out → out.1 ≠ none ∧
    ∃ j < 107, ∃ T : Tape (Fin 2), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) →
  (∀ j ≤ 107, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  (¬ ∀ q a, P q a =
    let l : List ℕ := [6,3,3,8,15,10,16,1]
    let v := l.getD (2 * q.val + a.val) 16
    if v = 16 then none else some (some ⟨v / 4 % 4, Nat.mod_lt _ (by decide)⟩,
      ⟨⟨v / 2 % 2, Nat.mod_lt _ (by decide)⟩, if v % 2 = 0 then .right else .left⟩)) →
  (∀ q a, (P q a).isSome) ∨
  (∃ (i p : ℕ) (q : Fin 4) (a : Fin 2) (s : Bool) (u : List (Fin 2)) (f : ListBlank (Fin 2)),
    0 < p ∧
    let c := fun t : ListBlank (Fin 2) => (⟨some q,
      if s then ⟨a, u.foldr ListBlank.cons t, f⟩ else ⟨a, f, u.foldr ListBlank.cons t⟩⟩ :
      Cfg (Fin 2) (Fin 4))
    (∃ t, P.multiStep (Machine.init []) i = some (c t)) ∧
    ∀ t, ∃ t', P.multiStep (c t) p = some (c t')) ∨
  ∃ (m : Bool) (k : ℕ) (nx : Fin 2 → Fin (k + 1) → Fin (k + 1))
    (ed : Option (Fin 4 × Fin (k + 1)) → Fin 2 → Option (Fin 4 × Fin (k + 1)) → Bool)
    (bk : Option (Fin 4 × Fin (k + 1)) → Bool),
    nx 0 0 = 0 ∧ (∀ a r, ed none a r = r.isNone) ∧ bk (some (0, 0)) = true ∧ bk none = false ∧
    (∀ p r, bk p = true → ed p 0 r = true → bk r = true) ∧
    ∀ q a l, ed (some (q, l)) a none = true ∨ ∃ q' z, P q a = some (some q', z) ∧
      if (match z.dir with | .left => !m | .right => m) then
        ∀ l' a', nx a' l' = l → ∀ s t,
          ed (some (q', l')) a' s = true → ed s z.symbol t = true → ed (some (q, l)) a t = true
      else ed (some (q, l)) a (some (q', nx z.symbol l)) = true

/-- Combinatorial TNF non-halting classification for `P 0 0 = 1RB` when `P 1 0` targets `2` and
writes `1`, excluding the second `RepWL` sweeper `[6,4,11,6,16,13,2,15]`. -/
def H4 : Prop := ∀ P : Machine (Fin 2) (Fin 4),
  P 0 0 = some (some 1, ⟨1, .right⟩) →
  (∃ d : Dir, P 1 0 = some (some 2, ⟨1, d⟩)) →
  (∃ q T, P.multiStep (Machine.init []) 107 = some ⟨some q, T⟩) →
  (∀ q a out, P q a = some out → out.1 ≠ none ∧
    ∃ j < 107, ∃ T : Tape (Fin 2), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ T.head = a) →
  (∀ j ≤ 107, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  (¬ ∀ q a, P q a =
    let l : List ℕ := [6,4,11,6,16,13,2,15]
    let v := l.getD (2 * q.val + a.val) 16
    if v = 16 then none else some (some ⟨v / 4 % 4, Nat.mod_lt _ (by decide)⟩,
      ⟨⟨v / 2 % 2, Nat.mod_lt _ (by decide)⟩, if v % 2 = 0 then .right else .left⟩)) →
  (∀ q a, (P q a).isSome) ∨
  (∃ (i p : ℕ) (q : Fin 4) (a : Fin 2) (s : Bool) (u : List (Fin 2)) (f : ListBlank (Fin 2)),
    0 < p ∧
    let c := fun t : ListBlank (Fin 2) => (⟨some q,
      if s then ⟨a, u.foldr ListBlank.cons t, f⟩ else ⟨a, f, u.foldr ListBlank.cons t⟩⟩ :
      Cfg (Fin 2) (Fin 4))
    (∃ t, P.multiStep (Machine.init []) i = some (c t)) ∧
    ∀ t, ∃ t', P.multiStep (c t) p = some (c t')) ∨
  ∃ (m : Bool) (k : ℕ) (nx : Fin 2 → Fin (k + 1) → Fin (k + 1))
    (ed : Option (Fin 4 × Fin (k + 1)) → Fin 2 → Option (Fin 4 × Fin (k + 1)) → Bool)
    (bk : Option (Fin 4 × Fin (k + 1)) → Bool),
    nx 0 0 = 0 ∧ (∀ a r, ed none a r = r.isNone) ∧ bk (some (0, 0)) = true ∧ bk none = false ∧
    (∀ p r, bk p = true → ed p 0 r = true → bk r = true) ∧
    ∀ q a l, ed (some (q, l)) a none = true ∨ ∃ q' z, P q a = some (some q', z) ∧
      if (match z.dir with | .left => !m | .right => m) then
        ∀ l' a', nx a' l' = l → ∀ s t,
          ed (some (q', l')) a' s = true → ed s z.symbol t = true → ed (some (q, l)) a t = true
      else ed (some (q, l)) a (some (q', nx z.symbol l)) = true

lemma lift_cert {P : Machine (Fin 2) (Fin 4)} (h1 : H1)
    (hact : ∀ q a out, P q a = some out → out.1 ≠ none)
    (hw : (∀ q a, (P q a).isSome) ∨
      (∃ (i p : ℕ) (q : Fin 4) (a : Fin 2) (s : Bool) (u : List (Fin 2)) (f : ListBlank (Fin 2)),
        0 < p ∧
        let c := fun t : ListBlank (Fin 2) => (⟨some q,
          if s then ⟨a, u.foldr ListBlank.cons t, f⟩ else ⟨a, f, u.foldr ListBlank.cons t⟩⟩ :
          Cfg (Fin 2) (Fin 4))
        (∃ t, P.multiStep (Machine.init []) i = some (c t)) ∧
        ∀ t, ∃ t', P.multiStep (c t) p = some (c t')) ∨
      ∃ (m : Bool) (k : ℕ) (nx : Fin 2 → Fin (k + 1) → Fin (k + 1))
        (ed : Option (Fin 4 × Fin (k + 1)) → Fin 2 → Option (Fin 4 × Fin (k + 1)) → Bool)
        (bk : Option (Fin 4 × Fin (k + 1)) → Bool),
        nx 0 0 = 0 ∧ (∀ a r, ed none a r = r.isNone) ∧
        bk (some (0, 0)) = true ∧ bk none = false ∧
        (∀ p r, bk p = true → ed p 0 r = true → bk r = true) ∧
        ∀ q a l, ed (some (q, l)) a none = true ∨
          ∃ q' z, P q a = some (some q', z) ∧
            if (match z.dir with | .left => !m | .right => m) then
              ∀ l' a', nx a' l' = l → ∀ s t,
                ed (some (q', l')) a' s = true → ed s z.symbol t = true →
                  ed (some (q, l)) a t = true
            else ed (some (q, l)) a (some (q', nx z.symbol l)) = true) :
    FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P) := by
  rcases hw with htot | hrep | hfar
  · exact h1 P hact (Or.inl htot)
  · exact h1 P hact (Or.inr (Or.inl hrep))
  · exact h1 P hact (Or.inr (Or.inr (Or.inr hfar)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_ge_5_R1_H3_R1.H1 := by
  classical
  intro h1 h2 h3 h4 P hfirst hlive hused horder
  have hact : ∀ q a out, P q a = some out → out.1 ≠ none :=
    fun q a out h => (hused q a out h).1
  obtain ⟨q₀, b₀, hq₀, hP00⟩ := hfirst
  rcases hq₀ with rfl | rfl
  · apply h1 P hact
    refine Or.inr (Or.inl ⟨0, 1, 0, 0, true, [], ListBlank.mk [], by decide, ?_, ?_⟩)
    · exact ⟨ListBlank.mk [], rfl⟩
    · intro t
      refine ⟨t.cons b₀, ?_⟩
      rw [Machine.multiStep_one]
      simp [Machine.step, hP00, Tape.write, Tape.move]
  · have hb₀ : b₀ = 0 ∨ b₀ = 1 := by fin_cases b₀ <;> simp
    rcases hb₀ with rfl | rfl
    · exact lift_cert h1 hact (h2 P hP00 hlive hused horder)
    · have hstep1 : P.multiStep (Machine.init []) 1 =
          some ⟨some 1, ((Tape.mk₁ []).write 1).move Dir.right⟩ := by
        rw [Machine.multiStep_one]
        change (P 0 0).map _ = _
        rw [hP00]
        rfl
      have hhead1 : (((Tape.mk₁ ([] : List (Fin 2))).write 1).move Dir.right).head = 0 := rfl
      have hdef10 : ∃ q₂ c₂ d₂, P 1 0 = some (some q₂, Stmt.write c₂ d₂) := by
        cases h10 : P 1 0 with
        | none =>
          have hstep2 : P.multiStep (Machine.init []) 2 = none := by
            rw [Machine.multiStep_succ (n := 1), hstep1]
            simp [Machine.step, hhead1, h10]
          have h107 := Machine.multiStep_eq_none_mono hstep2 (by decide : 2 ≤ 107)
          obtain ⟨qL, TL, hL⟩ := hlive
          rw [h107] at hL
          cases hL
        | some out =>
          obtain ⟨qOpt, ⟨c₂, d₂⟩⟩ := out
          have hne := hact 1 0 _ h10
          cases qOpt with
          | none => exact (hne rfl).elim
          | some q₂ => exact ⟨q₂, c₂, d₂, rfl⟩
      obtain ⟨q₂, c₂, d₂, hP10⟩ := hdef10
      have hstep2 : P.multiStep (Machine.init []) 2 =
          some ⟨some q₂, ((((Tape.mk₁ []).write 1).move Dir.right).write c₂).move d₂⟩ := by
        rw [Machine.multiStep_succ (n := 1), hstep1]
        simp [Machine.step, hhead1, hP10]
      have hq₂_ne_3 : q₂ ≠ 3 := by
        intro hq3
        subst hq3
        obtain ⟨i, hi, U, atI⟩ := horder 2 (by decide) 3 _ hstep2 2 (by decide)
        have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · rw [Machine.multiStep_zero] at atI
          simp [Machine.init] at atI
        · rw [hstep1] at atI
          simp at atI
      by_cases hbranch : q₂ = 0 ∨ q₂ = 1 ∨ c₂ = 0
      · by_cases hsp0 : ∀ q a, P q a =
            let l : List ℕ := [6,3,3,8,15,10,16,1]
            let v := l.getD (2 * q.val + a.val) 16
            if v = 16 then none else some (some ⟨v / 4 % 4, Nat.mod_lt _ (by decide)⟩,
              ⟨⟨v / 2 % 2, Nat.mod_lt _ (by decide)⟩, if v % 2 = 0 then .right else .left⟩)
        · exact h1 P hact (Or.inr (Or.inr (Or.inl ⟨false, hsp0⟩)))
        · exact lift_cert h1 hact
            (h3 P hP00 ⟨q₂, c₂, d₂, hbranch, hP10⟩ hlive hused horder hsp0)
      · have hq₂_eq_2 : q₂ = 2 := by
          have hqcases : q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 ∨ q₂ = 3 := by fin_cases q₂ <;> simp
          rcases hqcases with h | h | h | h
          · exact (hbranch (Or.inl h)).elim
          · exact (hbranch (Or.inr (Or.inl h))).elim
          · exact h
          · exact (hq₂_ne_3 h).elim
        have hc₂_eq_1 : c₂ = 1 := by
          have hccases : c₂ = 0 ∨ c₂ = 1 := by fin_cases c₂ <;> simp
          rcases hccases with h | h
          · exact (hbranch (Or.inr (Or.inr h))).elim
          · exact h
        subst hq₂_eq_2 hc₂_eq_1
        by_cases hsp1 : ∀ q a, P q a =
            let l : List ℕ := [6,4,11,6,16,13,2,15]
            let v := l.getD (2 * q.val + a.val) 16
            if v = 16 then none else some (some ⟨v / 4 % 4, Nat.mod_lt _ (by decide)⟩,
              ⟨⟨v / 2 % 2, Nat.mod_lt _ (by decide)⟩, if v % 2 = 0 then .right else .left⟩)
        · exact h1 P hact (Or.inr (Or.inr (Or.inl ⟨true, hsp1⟩)))
        · exact lift_cert h1 hact (h4 P hP00 ⟨d₂, hP10⟩ hlive hused horder hsp1)

end OMA.R_Constant14_c14_ge_5_R1_H3_R1_H1_R1
