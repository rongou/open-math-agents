import OMAStatements.S_mo_443008

open OMA.S_mo_443008

variable {S T : Type} {ar : S → ℕ} {br : T → ℕ}

def M (f : ∀ s, (Fin (ar s) → Form br ℕ) → Form br ℕ) : Form ar ℕ → Form br ℕ
  | .atom x => .atom x
  | .conj a b => .conj (M f a) (M f b)
  | .disj a b => .disj (M f a) (M f b)
  | .impl a b => .impl (M f a) (M f b)
  | .app s a => f s fun i => M f (a i)

theorem tr {R : Rules ar} {U : Rules br} (f)
    (hs : ∀ r ∈ R, ∀ v, (∀ p ∈ r.premises, Prov U ((p.map (Form.sub v)).map (M f))) →
      Prov U ((r.result.map (Form.sub v)).map (M f))) {q} (h : Prov R q) :
    Prov U (q.map (M f)) := by
  induction h with
  | hyp h => exact .hyp (List.mem_map_of_mem h)
  | weaken h _ ih => exact .weaken (List.map_subset _ h) ih
  | cut _ _ h₁ h₂ => exact .cut h₁ h₂
  | conjI _ _ h₁ h₂ => exact .conjI h₁ h₂
  | conjL _ ih => exact .conjL ih
  | conjR _ ih => exact .conjR ih
  | disjL _ ih => exact .disjL ih
  | disjR _ ih => exact .disjR ih
  | disjE _ _ _ h₁ h₂ h₃ => exact .disjE h₁ h₂ h₃
  | implI _ ih => exact .implI ih
  | implE _ _ h₁ h₂ => exact .implE h₁ h₂
  | scheme r h v _ ih => exact hs r h v ih

theorem mo (f : ∀ s, (Fin (ar s) → Form br ℕ) → Form br ℕ) (t : Form baseAr ℕ) :
    M f (old ar t) = old br t := by
  induction t with | app s => cases s | _ => simp_all [old, Form.interp, M]

theorem ob (t : Form baseAr ℕ) : old baseAr t = t := by
  induction t with | app s => cases s | _ => simp_all [old, Form.interp]

def ψ (n : ℕ) : ∀ s, (Fin (pairAr 0 n s) → Form (solo n) ℕ) → Form (solo n) ℕ
  | false, _ => .atom 0
  | true, a => .app () a

theorem ir (n : ℕ) (v : ℕ → Form (pairAr 0 n) ℕ) (t : Form (solo n) ℕ) :
    M (ψ n) ((includeRight 0 n t).sub v) = t.sub fun x => M (ψ n) (v x) := by
  induction t <;> (try cases ‹Unit›) <;> simp_all [includeRight, Form.interp, Form.sub, M, ψ]
  exact congrArg _ (funext ‹_›)

theorem OMA.solution : type_of% @OMA.S_mo_443008.main := by
  refine ⟨0, ∅, ⟨fun q h => ?_, fun n U hU q h => hU q ?_⟩, ?_⟩
  · have := tr (U := (∅ : Rules baseAr)) (fun _ _ => .atom 0) (fun _ h => h.elim) h
    cases q; simpa [Seq.map, Function.comp_def, mo, ob] using this
  · have := tr (U := U) (ψ n) ?_ h
    · cases q; simpa [Seq.map, Function.comp_def, mo] using this
    rintro _ (⟨r, ⟨⟩, rfl⟩ | ⟨r, hr, rfl⟩) v hv
    have e (p : Seq (Form (solo n) ℕ)) : ((p.map (includeRight 0 n)).map (Form.sub v)).map (M (ψ n)) =
        p.map (Form.sub fun x => M (ψ n) (v x)) := by cases p; simp [Seq.map, ir, Function.comp_def]
    have := Prov.scheme r hr _ fun p hp => e p ▸ hv _ (List.mem_map_of_mem hp)
    rw [← e] at this
    exact this
  · rintro ⟨t, -⟩
    induction t with | atom x => exact x.elim0 | app s => cases s | _ => assumption
