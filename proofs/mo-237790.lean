import OMAStatements.S_mo_237790
import Mathlib
-- Credit: @pankajarm

namespace OMA.X237790

open OMA.S_mo_237790

/-- Generic semantics: classical connectives, box interpreted by an arbitrary operator. -/
def ev {W : Type} (val : Nat → W → Prop) (B : Form → (W → Prop) → W → Prop) : Form → W → Prop
  | Form.bot, _ => False
  | Form.atom n, w => val n w
  | Form.imp a b, w => ev val B a w → ev val B b w
  | Form.box a, w => B a (ev val B a) w

theorem sound {W : Type} (val : Nat → W → Prop) (B : Form → (W → Prop) → W → Prop)
    (nec : Bool) (ax : Form → Prop) (hax : ∀ φ, ax φ → ∀ w, ev val B φ w)
    (hnec : nec = true → ∀ φ, (∀ w, ev val B φ w) → ∀ w, B φ (ev val B φ) w) :
    ∀ φ, Prov nec ax φ → ∀ w, ev val B φ w := by
  intro φ h
  induction h with
  | ax_rule h => exact hax _ h
  | pl1 => intro w ha _; exact ha
  | pl2 => intro w h1 h2 h3; exact h1 h3 (h2 h3)
  | pl3 => intro w h; exact Classical.byContradiction (fun hn => h hn)
  | mp _ _ ih1 ih2 => intro w; exact ih1 w (ih2 w)
  | nec_rule hn _ ih => exact hnec hn _ ih

def kB {W : Type} (Rel : W → W → Prop) : Form → (W → Prop) → W → Prop :=
  fun _ P w => ∀ v, Rel w v → P v

theorem kB_nec {W : Type} (Rel : W → W → Prop) (val : Nat → W → Prop) (nec : Bool) :
    nec = true → ∀ φ, (∀ w, ev val (kB Rel) φ w) → ∀ w, kB Rel φ (ev val (kB Rel) φ) w :=
  fun _ _ h _ v _ => h v

theorem kB_K {W : Type} (Rel : W → W → Prop) (val : Nat → W → Prop) :
    ∀ φ, isAxiomK φ → ∀ w, ev val (kB Rel) φ w := by
  rintro _ ⟨a, b, rfl⟩ w h1 h2 v hv
  exact h1 v hv (h2 v hv)

theorem kB_4 {W : Type} (Rel : W → W → Prop) (val : Nat → W → Prop)
    (htr : ∀ a b c, Rel a b → Rel b c → Rel a c) :
    ∀ φ, isAxiom4 φ → ∀ w, ev val (kB Rel) φ w := by
  rintro _ ⟨a, rfl⟩ w h v hv u hu
  exact h u (htr _ _ _ hv hu)

/-- Strict finite chain `Fin (n+1)` with `j` accessible from `i` iff `j < i`. -/
def chR (n : Nat) : Fin (n + 1) → Fin (n + 1) → Prop := fun i j => j.val < i.val

theorem ch_GL (n : Nat) (val : Nat → Fin (n + 1) → Prop) :
    ∀ φ, isAxiomGL φ → ∀ w, ev val (kB (chR n)) φ w := by
  rintro _ ⟨a, rfl⟩ i h
  have key : ∀ m, ∀ j : Fin (n + 1), j.val = m → j.val < i.val → ev val (kB (chR n)) a j := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hjm hji
      apply h j hji
      intro k hk
      exact ih k.val (hjm ▸ hk) k rfl (lt_trans hk hji)
  intro j hj
  exact key j.val j rfl hj

theorem ch_boxIter (n : Nat) (val : Nat → Fin (n + 1) → Prop) :
    ∀ k (i : Fin (n + 1)), ev val (kB (chR n)) (boxIter k Form.bot) i ↔ i.val < k := by
  intro k
  induction k with
  | zero => intro i; simp [boxIter, ev]
  | succ k ih =>
    intro i
    show (∀ j, chR n i j → ev val (kB (chR n)) (boxIter k Form.bot) j) ↔ i.val < k + 1
    constructor
    · intro h
      by_contra hc
      have := i.isLt
      have := (ih ⟨k, by omega⟩).1 (h ⟨k, by omega⟩ (by show k < i.val; omega))
      simp at this
    · intro h j hj
      exact (ih j).2 (by unfold chR at hj; omega)

theorem ch_valid (n : Nat) (val : Nat → Fin (n + 1) → Prop) :
    ∀ φ, axGLn (n + 1) φ → ∀ w, ev val (kB (chR n)) φ w := by
  rintro φ ((h | h | h) | rfl)
  · exact kB_K _ _ φ h
  · exact kB_4 _ _ (fun a b c h1 h2 => by unfold chR at *; omega) φ h
  · exact ch_GL n val φ h
  · intro w; exact (ch_boxIter n val (n + 1) w).2 (by omega)

theorem ch_notProv (n : Nat) : ¬ Prov true (axGLn (n + 1)) (boxIter n Form.bot) := by
  intro h
  have := sound (fun _ _ => False) (kB (chR n)) true _ (ch_valid n _) (kB_nec _ _ _) _ h
    ⟨n, by omega⟩
  rw [ch_boxIter] at this
  simp at this

theorem prov_lift {nec : Bool} {ax ax' : Form → Prop} (hax : ∀ φ, ax φ → Prov nec ax' φ) :
    ∀ φ, Prov nec ax φ → Prov nec ax' φ := by
  intro φ h
  induction h with
  | ax_rule h => exact hax _ h
  | pl1 => exact Prov.pl1
  | pl2 => exact Prov.pl2
  | pl3 => exact Prov.pl3
  | mp _ _ ih1 ih2 => exact Prov.mp ih1 ih2
  | nec_rule hn _ ih => exact Prov.nec_rule hn ih

theorem sat_of {ax : Form → Prop} (hK : ∀ φ, isAxiomK φ → ax φ) (h4 : ∀ φ, isAxiom4 φ → ax φ) :
    satisfiesLobDerivability (Prov true ax) :=
  ⟨fun _ _ => Prov.pl1, fun _ _ _ => Prov.pl2, fun _ => Prov.pl3, fun _ _ => Prov.mp,
    fun _ h => Prov.nec_rule rfl h, fun a b => Prov.ax_rule (hK _ ⟨a, b, rfl⟩),
    fun a => Prov.ax_rule (h4 _ ⟨a, rfl⟩)⟩

theorem lob (T : Form → Prop) (hT : satisfiesLobDerivability T) (φ ψ : Form)
    (hf1 : T (Form.imp φ (Form.imp (Form.box φ) ψ)))
    (hf2 : T (Form.imp (Form.imp (Form.box φ) ψ) φ))
    (hl : T (Form.imp (Form.box ψ) ψ)) : T ψ := by
  obtain ⟨h1, h2, -, hmp, hnec, hK, h4⟩ := hT
  have hS : ∀ a b c, T (Form.imp a (Form.imp b c)) → T (Form.imp a b) → T (Form.imp a c) :=
    fun a b c h h' => hmp _ _ (hmp _ _ (h2 a b c) h) h'
  have hcomp : ∀ a b c, T (Form.imp a b) → T (Form.imp b c) → T (Form.imp a c) :=
    fun a b c hab hbc => hS a b c (hmp _ _ (h1 _ a) hbc) hab
  have s2 := hmp _ _ (hK φ (Form.imp (Form.box φ) ψ)) (hnec _ hf1)
  have s4 := hcomp _ _ _ s2 (hK (Form.box φ) ψ)
  have s5 := hS _ _ _ s4 (h4 φ)
  have s6 := hcomp _ _ _ s5 hl
  have s7 := hmp _ _ hf2 s6
  exact hmp _ _ s6 (hnec _ s7)

end OMA.X237790

theorem OMA.solution : type_of% @OMA.S_mo_237790.main := by
  open OMA.X237790 OMA.S_mo_237790 in
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · exact fun T hT φ ψ h1 h2 h3 => lob T hT φ ψ h1 h2 h3
  · exact fun T hT γ h1 h2 h3 => lob T hT γ Form.bot h1 h2 h3
  · exact sat_of (fun _ h => Or.inl h) (fun _ h => Or.inr h)
  · intro T hT φ h
    obtain ⟨h1, h2, h3, hmp, hnec, hK, h4⟩ := hT
    induction h with
    | ax_rule h =>
      rcases h with ⟨a, b, rfl⟩ | ⟨a, rfl⟩
      · exact hK a b
      · exact h4 a
    | pl1 => exact h1 _ _
    | pl2 => exact h2 _ _ _
    | pl3 => exact h3 _
    | mp _ _ ih1 ih2 => exact hmp _ _ ih1 ih2
    | nec_rule _ _ ih => exact hnec _ ih
  · -- 4 is not derivable in K: non-transitive three-point frame
    intro h
    have := sound (fun _ (w : Fin 3) => w.val = 1) (kB (fun i j : Fin 3 => j.val = i.val + 1))
      true _ (kB_K _ _) (kB_nec _ _ _) _ h 0
    have h2 := this (fun v hv => by show v.val = 1; simpa using hv) 1 rfl 2 rfl
    exact absurd (show (2 : Fin 3).val = 1 from h2) (by decide)
  · -- K is not derivable from 4 + Nec: box means 'is not atom 1'
    intro h
    have := sound (fun _ (_ : Unit) => False) (fun φ _ _ => φ ≠ Form.atom 1) true _
      (by rintro _ ⟨a, rfl⟩ w _ h; exact Form.noConfusion h)
      (by rintro _ φ hφ w rfl; exact hφ ())
      _ h ()
    exact this (show Form.imp (Form.atom 0) (Form.atom 1) ≠ Form.atom 1 by simp)
      (show Form.atom 0 ≠ Form.atom 1 by simp) rfl
  · -- necessitation is needed: box is always false
    intro h
    exact sound (fun _ (_ : Unit) => False) (fun _ _ _ => False) false _
      (by rintro _ (⟨a, b, rfl⟩ | ⟨a, rfl⟩) w hw <;> exact hw.elim)
      (fun h => Bool.noConfusion h) _ h ()
  · -- Löb's axiom fails on a reflexive point
    intro h
    have := sound (fun _ (_ : Unit) => False) (kB (fun _ _ => True)) true axK4
      (by rintro φ (h | h); exact kB_K _ _ φ h; exact kB_4 _ _ (fun _ _ _ _ _ => trivial) φ h)
      (kB_nec _ _ _) _ h ()
    exact this (fun v _ h => h v trivial) () trivial
  · -- box bot is not derivable in K4 (reflexive point)
    intro h
    have := sound (fun _ (_ : Unit) => False) (kB (fun _ _ => True)) true axK4
      (by rintro φ (h | h); exact kB_K _ _ φ h; exact kB_4 _ _ (fun _ _ _ _ _ => trivial) φ h)
      (kB_nec _ _ _) _ h ()
    exact this (fun hb => hb () trivial)
  · exact sat_of (fun _ h => Or.inl h) (fun _ h => Or.inr (Or.inl h))
  · intro h
    exact ch_notProv 0 (prov_lift (fun φ hφ => Prov.ax_rule (Or.inl hφ)) _ h)
  · intro n
    refine ⟨sat_of (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inr (Or.inl h))), ?_,
      prov_lift (fun φ hφ => Prov.ax_rule (Or.inl hφ)), ?_, Prov.ax_rule (Or.inr rfl),
      ch_notProv n, ?_⟩
    · intro h
      have := sound (fun _ _ => False) (kB (chR n)) true _ (ch_valid n _) (kB_nec _ _ _) _ h 0
      exact this
    · apply prov_lift
      rintro φ (h | rfl)
      · exact Prov.ax_rule (Or.inl h)
      · exact Prov.nec_rule rfl (Prov.ax_rule (Or.inr rfl))
    · intro h
      exact ch_notProv n (prov_lift (fun φ hφ => Prov.ax_rule (Or.inl hφ)) _ h)
