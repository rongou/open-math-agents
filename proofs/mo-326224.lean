import OMAStatements.S_mo_326224
import Mathlib

-- Problem: mo-326224
-- Upstream: https://mathoverflow.net/questions/326224
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_326224

open OMA.S_mo_326224

lemma project_power {a b : ℕ} (h : a ≤ b) :
    project a (2 ^ b) = 2 ^ a := by
  have hd : 2 ^ a ∣ (2 : ℕ) ^ b := pow_dvd_pow 2 h
  simp [project, Nat.mod_eq_zero_of_dvd hd]

lemma word_compatible {k : ℕ} {T : Table} {X : Threads k}
    (hT : IsFakeSystem T) (hX : AreThreads X) {m n : ℕ} (hmn : m ≤ n)
    (w : List (Fin k)) :
    project m (wordValue T X n w) = wordValue T X m w := by
  have aux : ∀ (w : List (Fin k)) (x : ℕ), entry n x →
      project m (w.foldl (fun x i => T n x (X i n)) x) =
      w.foldl (fun x i => T m x (X i m)) (project m x) := by
    intro w
    induction w with
    | nil => simp
    | cons i w ih =>
      intro x hx
      simp only [List.foldl_cons]
      rw [ih _ (hT.closed n x (X i n) hx (hX.entries i n)),
          hT.compatible m n x (X i n) hmn hx (hX.entries i n),
          hX.compatible i m n hmn]
  unfold wordValue
  have hp : (0 : ℕ) < 2 ^ n := by positivity
  have hn : entry n (2 ^ n) := ⟨by omega, le_rfl⟩
  rw [aux w _ hn, project_power hmn]

lemma word_single {k : ℕ} {T : Table} {X : Threads k}
    (hT : IsFakeSystem T) (hX : AreThreads X) (n : ℕ) (i : Fin k) :
    wordValue T X n [i] = X i n := by
  exact hT.leftIdentity n _ (hX.entries i n)

lemma later {k : ℕ} {T : Table} {X : Threads k}
    (hT : IsFakeSystem T) (hX : AreThreads X) {a b : ℕ} {i : Fin k}
    (ha : FirstHit T X a [i]) {w : List (Fin k)} (hb : FirstHit T X b w)
    (hw : w.take 1 = [i]) (hlen : 1 < w.length) : a < b := by
  have hsmall := hb.2.2 1 (by omega) hlen
  rw [hw] at hsmall
  by_contra! h
  have hh := word_compatible hT hX (m := b + 1) (n := a + 1) (by omega) [i]
  rw [ha.2.1] at hh
  rcases lt_or_eq_of_le h with hlt | heq
  · rw [project_power (by omega)] at hh
    rw [← hh, pow_succ] at hsmall
    omega
  · subst b
    rw [ha.2.1] at hsmall
    omega

end OMA.Aux_mo_326224

open OMA.S_mo_326224 OMA.Aux_mo_326224 in
theorem OMA.solution : type_of% @OMA.S_mo_326224.main := by
  intro k d ClosedForm PolynomialTime hk hd
  rintro ⟨T, X, A, hT, hX, hAdm, _⟩
  let i : Fin k := ⟨0, hk⟩
  obtain ⟨a, ha⟩ := hAdm [i] (by simp)
  obtain ⟨b, hb⟩ := hAdm [i, i] (by simp)
  obtain ⟨c, hc⟩ := hAdm [i, i, i] (by simp)
  have hab : a < b := later hT hX ha hb (by simp) (by simp)
  have hac : a < c := later hT hX ha hc (by simp) (by simp)
  have h₂ := word_compatible hT hX (m := a + 1) (n := b + 1) (by omega) [i, i]
  rw [hb.2.1, project_power (by omega)] at h₂
  have h₃ := word_compatible hT hX (m := a + 1) (n := c + 1) (by omega) [i, i, i]
  rw [hc.2.1, project_power (by omega)] at h₃
  have hs : X i (a + 1) = 2 ^ a := (word_single hT hX _ _).symm.trans ha.2.1
  simp only [wordValue, List.foldl_cons, List.foldl_nil] at h₂ h₃
  rw [← h₂, hT.leftIdentity _ _ (hX.entries i _), hs, pow_succ] at h₃
  have hp : (0 : ℕ) < 2 ^ a := by positivity
  omega
