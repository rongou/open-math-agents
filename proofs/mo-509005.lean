import OMAStatements.S_mo_509005
import Mathlib.Tactic

-- Upstream: statements/mo-509005.lean (declaration OMA.S_mo_509005.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)

open OMA.S_mo_509005

private lemma lin_le (x : Sign) (xs : List Sign) : linChanges (x :: xs) ≤ xs.length := by
  induction xs generalizing x with
  | nil => simp [linChanges]
  | cons y ys ih =>
    have := ih y
    simp only [linChanges, List.length_cons]
    split <;> omega

private lemma strip_len (L : List Sign) : (stripZeros L).length ≤ L.length := by
  induction L with
  | nil => simp [stripZeros]
  | cons x xs ih =>
    cases x <;> simp [stripZeros] <;> omega

private lemma cyc_le (L : List Sign) : cyclicChanges L ≤ L.length := by
  have h := strip_len L
  unfold cyclicChanges
  split
  · omega
  · next x xs hx =>
    rw [hx] at h
    have := lin_le x xs
    simp only [List.length_cons] at h
    split <;> omega

private lemma cyc_small (L : List Sign) (h : L.length ≤ 3) : cyclicChanges L ≤ 2 := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, L⟩⟩⟩⟩
  · decide
  · cases a <;> decide
  · cases a <;> cases b <;> decide
  · cases a <;> cases b <;> cases c <;> decide
  · simp at h; omega

private lemma cyc_big (L : List Sign) (h : 3 ≤ L.length) :
    cyclicChanges L ≤ 2 * (L.length - 2) := by
  rcases Nat.lt_or_ge L.length 4 with h4 | h4
  · have := cyc_small L (by omega); omega
  · have := cyc_le L; omega

private lemma sumFin_mono (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h _)
    have := h ⟨0, Nat.zero_lt_succ n⟩
    omega

private lemma sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin]; rw [ih]; ring

private lemma sumFin_add (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring

private lemma platonic (p q V E F : Nat) (hp : 3 ≤ p) (hq : 3 ≤ q) (hE : 1 ≤ E)
    (he : V + F = E + 2) (hf : p * F = 2 * E) (hv : q * V = 2 * E) :
    IsPlatonicSchlafli p q ∧ (p = 3 → q = 5 → V = 12 ∧ E = 30 ∧ F = 20) := by
  have key : p * q * (E + 2) = 2 * E * (p + q) := by
    have h1 : p * q * (V + F) = p * (q * V) + q * (p * F) := by ring
    rw [he, hv, hf] at h1
    rw [h1]; ring
  have hp5 : p ≤ 5 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul hc.le hq (by omega) (by omega)]
  have hq5 : q ≤ 5 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul hp hc.le (by omega) (by omega)]
  refine ⟨?_, ?_⟩
  · unfold IsPlatonicSchlafli
    interval_cases p <;> interval_cases q <;> omega
  · rintro rfl rfl
    omega

theorem OMA.solution : type_of% @OMA.S_mo_509005.main := by
  refine ⟨fun p q V E F hp hq hE he hf hv => platonic p q V E F hp hq hE he hf hv,
    fun L hL => cyc_small L hL, fun L hL => cyc_big L hL, ?_⟩
  intro E Angle M
  have hnv : M.nv = 0 := by
    by_contra hne
    have h1 : 1 ≤ M.nv := Nat.one_le_iff_ne_zero.mpr hne
    have heul := M.euler_active h1
    have hv : sumFin M.nv (fun _ => 4) ≤ sumFin M.nv (fun v => cyclicChanges (M.vSigns v)) :=
      sumFin_mono _ _ _ (fun v => M.cauchy_arm_lemma v)
    rw [sumFin_const, M.corner_duality] at hv
    have hf : sumFin M.nf (fun f => cyclicChanges (M.fSigns f) + 4) ≤
        sumFin M.nf (fun f => 2 * (M.fSigns f).length) := by
      apply sumFin_mono
      intro f
      have h3 := M.face_deg_ge_three f
      have := cyc_big _ h3
      omega
    rw [sumFin_add, sumFin_const] at hf
    have h2 : sumFin M.nf (fun f => 2 * (M.fSigns f).length) =
        2 * sumFin M.nf (fun f => (M.fSigns f).length) := by
      have := sumFin_add M.nf (fun f => (M.fSigns f).length) (fun f => (M.fSigns f).length)
      simp only [← two_mul] at this
      exact this
    rw [h2, M.handshaking] at hf
    omega
  have hθ : ∀ e : E, M.θ e = M.θ₀ := by
    intro e
    apply (M.zero_iff_eq e).mp
    by_contra hz
    have := M.nonzero_implies_active ⟨e, hz⟩
    omega
  exact ⟨hnv, hθ, fun e₁ e₂ => by rw [hθ e₁, hθ e₂]⟩
