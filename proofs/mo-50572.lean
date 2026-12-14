import OMAStatements.S_mo_50572

namespace OMA.Ex50572
open OMA.S_mo_50572

def W : Fin 4 → Fin 4 := ![2, 2, 2, 3]
def N : Fin 4 → Fin 4 := ![1, 3, 3, 3]

noncomputable def G : SwitchGraph (Fin 4) where
  edges := ![{2, 1}, {2, 3}, {2, 3}, {3}]
  weights x y := if y = W x then 1 else 0
  switches := {0, 1}
  next x c := if c then N x else W x
  target := 3
  weights_nonneg x y := by split_ifs <;> norm_num
  weights_zero x y h := by
    rw [if_neg]; rintro rfl; revert h; revert x; decide
  weights_sum x := by simp
  target_edges := rfl
  target_not_switch := by decide
  switch_edges x hx := by revert x; decide

@[simp] lemma G_target : G.target = 3 := rfl
@[simp] lemma G_switches : G.switches = {0, 1} := rfl
@[simp] lemma G_next (x : Fin 4) (c : Bool) : G.next x c = if c then N x else W x := rfl
@[simp] lemma G_weights (x y : Fin 4) : G.weights x y = if y = W x then 1 else 0 := rfl
@[simp] lemma G_edges (x : Fin 4) : G.edges x = ![{2, 1}, {2, 3}, {2, 3}, {3}] x := rfl

lemma hw (p : Policy (Fin 4)) (n : ℕ) (x : Fin 4) :
    ∑ y, G.weights x y * hitWithin G p n y = hitWithin G p n (W x) := by
  simp

lemma h_le (p : Policy (Fin 4)) : ∀ n x, hitWithin G p n x ≤ 1 := by
  intro n
  induction n with
  | zero => intro x; simp only [hitWithin]; split_ifs <;> norm_num
  | succ n ih =>
    intro x
    simp only [hitWithin]
    split_ifs
    · norm_num
    · have h1 := (p x).2.1; have h2 := (p x).2.2
      nlinarith [ih (G.next x false), ih (G.next x true)]
    · rw [hw]; exact ih _

lemma h_d (p : Policy (Fin 4)) : ∀ n, hitWithin G p n 2 = 0 := by
  intro n
  induction n with
  | zero => simp [hitWithin]
  | succ n ih =>
    rw [hitWithin, hw]
    simpa [W] using ih

lemma h_b (p : Policy (Fin 4)) (hp : (p 1 : ℝ) = 0) : ∀ n, hitWithin G p n 1 = 0 := by
  intro n
  cases n with
  | zero => simp [hitWithin]
  | succ n =>
    rw [hitWithin]
    have := h_d p n
    simp [W, N, hp, this]

lemma h_s (p : Policy (Fin 4)) (hp : (p 0 : ℝ) = 0 ∨ (p 1 : ℝ) = 0) :
    ∀ n, hitWithin G p n 0 = 0 := by
  intro n
  cases n with
  | zero => simp [hitWithin]
  | succ n =>
    rw [hitWithin]
    have := h_d p n
    rcases hp with hp | hp
    · simp [W, N, hp, this]
    · simp [W, N, h_b p hp n, this]

end OMA.Ex50572

open OMA.Ex50572 OMA.S_mo_50572 in
theorem OMA.solution : type_of% @OMA.S_mo_50572.main := by
  refine ⟨Fin 4, inferInstance, inferInstance, G, 0, ?_, ?_⟩
  · have e : ∀ a b : Fin 4, b ∈ G.edges a →
        Relation.ReflTransGen (fun a b => b ∈ G.edges a) a b :=
      fun a b h => Relation.ReflTransGen.single h
    have s1 : Relation.ReflTransGen (fun a b => b ∈ G.edges a) 0 1 := e 0 1 (by decide)
    have s2 : Relation.ReflTransGen (fun a b => b ∈ G.edges a) 0 2 := e 0 2 (by decide)
    have t1 : Relation.ReflTransGen (fun a b => b ∈ G.edges a) 1 3 := e 1 3 (by decide)
    have t2 : Relation.ReflTransGen (fun a b => b ∈ G.edges a) 2 3 := e 2 3 (by decide)
    intro x
    fin_cases x
    · exact ⟨.refl, s1.trans t1⟩
    · exact ⟨s1, t1⟩
    · exact ⟨s2, t2⟩
    · exact ⟨s1.trans t1, .refl⟩
  · refine ⟨fun _ => ⟨0, by simp⟩, fun _ => ⟨1, by simp⟩, ?_, ?_⟩
    · intro x hx p' hp'
      have hx' : x = 0 ∨ x = 1 := by simpa using hx
      have : (p' 0 : ℝ) = 0 ∨ (p' 1 : ℝ) = 0 := by
        rcases hx' with rfl | rfl
        · right; rw [hp' 1 (by simp) (by decide)]
        · left; rw [hp' 0 (by simp) (by decide)]
      unfold OMA.S_mo_50572.reach
      refine (ciSup_le (fun n => (h_s p' this n).le)).trans ?_
      refine le_trans ?_ (le_ciSup ⟨1, ?_⟩ 0)
      · simp [hitWithin]
      · rintro _ ⟨n, rfl⟩; exact h_le _ n 0
    · have h2 : hitWithin G (fun _ => ⟨1, by simp⟩) 2 0 = 1 := by
        simp [hitWithin, W, N]
      have := le_ciSup (f := fun n => hitWithin G (fun _ => ⟨1, by simp⟩) n 0)
        ⟨1, by rintro _ ⟨n, rfl⟩; exact h_le _ n 0⟩ 2
      have h0 : OMA.S_mo_50572.reach G (fun _ => ⟨0, by simp⟩) 0 ≤ 0 :=
        ciSup_le (fun n => (h_s _ (Or.inl rfl) n).le)
      unfold OMA.S_mo_50572.reach at *
      linarith
