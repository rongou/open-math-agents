import FormalConjectures.Wikipedia.BusyBeaver

/-!
SPDX-License-Identifier: Apache-2.0
Original proof: Ian Qvist (@Genbox).
Previous shorter proofs: @MMexicann and @thatoneguy006.
Further simplification: @bamlokiAT, using an injective finite instruction encoding.
Transport halting times by option-valued semiconjugacy and bound the candidate set
by the finite image of the relabelled machines.
-/

open Turing Turing.BusyBeaver
open Machine

theorem OMA.solution : type_of% @BusyBeaver.sanity_check := by
  intro n _
  let S := {k : ℕ | ∃ C : BusyBeaver.Candidate n, C.M.haltingNumber = ↑k}
  let T := {t | ∃ (M : Machine (Fin 2) (Fin n)) (_ : M.IsHalting), M.haltingNumber = t}
  have he : T = (fun k : ℕ => (k : ℕ∞)) '' S := by
    ext t; constructor
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨k, hk⟩ := (isHalting_iff_exists_haltsAt M).mp hM
      obtain ⟨l, hl, _⟩ := ENat.le_natCast_iff.mp
        (sInf_le ⟨k, hk, rfl⟩ : M.haltingNumber ≤ ↑k)
      exact ⟨l, ⟨⟨Fin 2, Fin n, inferInstance, by simp, inferInstance, inferInstance,
        by simp, inferInstance, M, hM⟩, hl⟩, hl.symm⟩
    · rintro ⟨k, ⟨C, hC⟩, rfl⟩
      have pointed {α : Type} [Fintype α] [Inhabited α] {m : ℕ} [NeZero m]
          (h : Fintype.card α = m) : ∃ e : α ≃ Fin m, e default = default := by
        let e := Fintype.equivFinOfCardEq h
        exact ⟨e.trans (Equiv.swap (e default) default), by simp⟩
      obtain ⟨eΓ, hΓ⟩ := pointed C.Γ_card
      obtain ⟨eΛ, hΛ⟩ := pointed C.Λ_card
      let M' : Machine (Fin 2) (Fin n) := fun q a => (C.M (eΛ.symm q) (eΓ.symm a)).map
        fun (q', s) => (q'.map eΛ, Stmt.write (eΓ s.symbol) s.dir)
      let cfg : Cfg C.Γ C.Λ → Cfg (Fin 2) (Fin n) := fun c => ⟨c.q.map eΛ, c.tape.map ⟨eΓ, hΓ⟩⟩
      have hs : Function.Semiconj (Option.map cfg) (·.bind C.M.step) (·.bind M'.step) := by
        rintro (_ | ⟨_ | q, tape⟩) <;> try rfl
        simp only [cfg, Option.bind_some, Option.map_some, step, M', Tape.map_fst,
          Equiv.symm_apply_apply]
        rcases C.M q tape.head with _ | ⟨q', ⟨s, d⟩⟩ <;> simp [Tape.map_move, Tape.map_write]
      have halts (m : ℕ) : M'.HaltsAfter (init []) m ↔
          C.M.HaltsAfter (init []) m := by
        simpa [HaltsAfter, multiStep, cfg, init, hΛ, Tape.map_mk₁] using
          (congrArg (· = none) (hs.iterate_right (m + 1) (some (init [])))).symm
      exact ⟨M', by simpa [isHalting_iff_exists_haltsAt, halts] using C.M_isHalting,
        by simpa [haltingNumber, halts] using hC⟩
  have : Finite (Stmt (Fin 2)) := Finite.of_injective
    (fun s => (s.symbol, decide (s.dir = .left)))
    (by rintro ⟨a, d⟩ ⟨b, e⟩; cases d <;> cases e <;> simp)
  have : Finite (Machine (Fin 2) (Fin n)) := by unfold Machine; infer_instance
  have hbdd : BddAbove S := by
    refine (Set.Finite.of_finite_image (f := ((↑) : ℕ → ℕ∞)) ?_ (by aesop)).bddAbove
    rw [← he]
    exact (Set.finite_range haltingNumber).subset fun _ ⟨M, _, h⟩ => ⟨M, h⟩
  change (↑(sSup S) : ℕ∞) = sSup T
  rw [he, ENat.natCast_sSup hbdd, sSup_image]
