import OMAStatements.S_mo_403498

open OMA.S_mo_403498

namespace OMA.P_mo_403498

def allF {F P : ℕ → Type} {W : Type} : (k : ℕ) → (Fin k → Form F P W) → Form F P W → Form F P W
  | 0, _, b => b
  | k+1, φ, b => Form.conj (φ 0) (allF k (fun i => φ i.succ) b)

theorem allF_sat {F P : ℕ → Type} {W D : Type} (A : ∀ k, F k → (Fin k → D) → D)
    (R : ∀ k, P k → (Fin k → D) → Prop) (f : D → D) (v : W → D) :
    ∀ (k : ℕ) (φ : Fin k → Form F P W) (b : Form F P W),
      (allF k φ b).sat A R f v ↔ (∀ i, (φ i).sat A R f v) ∧ b.sat A R f v
  | 0, φ, b => by simp [allF]
  | k+1, φ, b => by
      simp only [allF, Form.sat, allF_sat A R f v k]
      constructor
      · rintro ⟨h0, hs, hb⟩
        refine ⟨fun i => ?_, hb⟩
        induction i using Fin.cases with
        | zero => exact h0
        | succ j => exact hs j
      · rintro ⟨h, hb⟩
        exact ⟨h 0, fun i => h i.succ, hb⟩

theorem allF_flat {F P : ℕ → Type} {W : Type} :
    ∀ (k : ℕ) (φ : Fin k → Form F P W) (b : Form F P W),
      (∀ i, (φ i).flat) → b.flat → (allF k φ b).flat
  | 0, _, _, _, hb => hb
  | k+1, φ, b, h, hb => by
      simp only [allF, Form.flat]
      exact ⟨h 0, allF_flat k _ b (fun i => h i.succ) hb⟩

def Gr {F P : ℕ → Type} {V : Type} : {W : Type} → (V → W) → T F V → W → Form F P W
  | _, ρ, .var u, x => .eq (.var x) (.var (ρ u))
  | _, ρ, .op t, x => .ex 1 (.conj (Gr (Sum.inr ∘ ρ) t (Sum.inl 0))
      (.eq (.var (Sum.inr x)) (.op (.var (Sum.inl 0)))))
  | _, ρ, @T.app _ _ k g ts, x => .ex k (allF k (fun i => Gr (Sum.inr ∘ ρ) (ts i) (Sum.inl i))
      (.eq (.var (Sum.inr x)) (.app g (fun i => .var (Sum.inl i)))))

theorem Gr_sat {F P : ℕ → Type} {V D : Type} (A : ∀ k, F k → (Fin k → D) → D)
    (R : ∀ k, P k → (Fin k → D) → Prop) (f : D → D) (t : T F V) :
    ∀ {W : Type} (ρ : V → W) (x : W) (v : W → D),
      (Gr ρ t x : Form F P W).sat A R f v ↔ v x = t.val A f (v ∘ ρ) := by
  induction t with
  | var u => intro W ρ x v; simp [Gr, Form.sat, T.val]
  | @app k g ts ih =>
    intro W ρ x v
    simp only [Gr, Form.sat, allF_sat, ih, T.val]
    constructor
    · rintro ⟨w, hw, hx⟩
      refine hx.trans ?_
      congr 1
      funext i
      exact hw i
    · intro hx
      exact ⟨fun i => (ts i).val A f (v ∘ ρ), fun i => rfl, hx⟩
  | op t ih =>
    intro W ρ x v
    simp only [Gr, Form.sat, ih, T.val]
    constructor
    · rintro ⟨w, hw, hx⟩
      exact hx.trans (congrArg f hw)
    · intro hx
      exact ⟨fun _ => t.val A f (v ∘ ρ), rfl, hx⟩

theorem Gr_flat {F P : ℕ → Type} {V : Type} (t : T F V) :
    ∀ {W : Type} (ρ : V → W) (x : W), (Gr ρ t x : Form F P W).flat := by
  induction t with
  | var u => intro W ρ x; simp [Gr, Form.flat, T.flat]
  | @app k g ts ih =>
    intro W ρ x
    simp only [Gr, Form.flat]
    exact allF_flat _ _ _ (fun i => ih i _ _) (by simp [Form.flat, T.flat])
  | op t ih =>
    intro W ρ x
    simp only [Gr, Form.flat]
    exact ⟨ih _ _, by simp [T.flat, T.clean]⟩

end OMA.P_mo_403498

open OMA.P_mo_403498

theorem OMA.solution : type_of% @OMA.S_mo_403498.main := by
  intro F P V p
  induction p with
  | @eq V t u =>
    refine ⟨.ex 2 (.conj (Gr Sum.inr t (Sum.inl 0)) (.conj (Gr Sum.inr u (Sum.inl 1))
      (.eq (.var (Sum.inl 0)) (.var (Sum.inl 1))))), ?_, ?_⟩
    · simp only [Form.flat]
      exact ⟨Gr_flat _ _ _, Gr_flat _ _ _, by simp [T.flat]⟩
    · intro D A R f v
      simp only [Form.sat, Gr_sat, T.val, Sum.elim_inl, Sum.elim_comp_inr]
      constructor
      · rintro ⟨w, h0, h1, h⟩
        exact h0.symm.trans (h.trans h1)
      · intro h
        exact ⟨fun _ => t.val A f v, rfl, h, rfl⟩
  | @rel V k r ts =>
    refine ⟨.ex k (allF k (fun i => Gr Sum.inr (ts i) (Sum.inl i))
      (.rel r (fun i => .var (Sum.inl i)))), ?_, ?_⟩
    · simp only [Form.flat]
      exact allF_flat _ _ _ (fun i => Gr_flat _ _ _) (by simp [Form.flat, T.flat])
    · intro D A R f v
      simp only [Form.sat, allF_sat, Gr_sat, T.val, Sum.elim_inl, Sum.elim_comp_inr]
      constructor
      · rintro ⟨w, hw, h⟩
        have : w = fun i => (ts i).val A f v := funext hw
        subst this
        exact h
      · intro h
        exact ⟨fun i => (ts i).val A f v, fun i => rfl, h⟩
  | @neg V p ih =>
    obtain ⟨q, hq, hs⟩ := ih
    exact ⟨.neg q, hq, fun D A R f v => by simp only [Form.sat, hs]⟩
  | @conj V p p' ih ih' =>
    obtain ⟨q, hq, hs⟩ := ih
    obtain ⟨q', hq', hs'⟩ := ih'
    exact ⟨.conj q q', ⟨hq, hq'⟩, fun D A R f v => by simp only [Form.sat, hs, hs']⟩
  | @ex V k p ih =>
    obtain ⟨q, hq, hs⟩ := ih
    exact ⟨.ex k q, hq, fun D A R f v => by simp only [Form.sat, hs]⟩
