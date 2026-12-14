import OMAStatements.S_oeis_a395111
import Mathlib.NumberTheory.Bertrand
open OMA.S_oeis_a395111
namespace O

open Filter Topology

lemma m (n : ℕ) : Monotone (fun L => squareWays L n) := by
  apply monotone_nat_of_le_succ
  intro L
  exact Nat.le_add_right _ _

lemma a {n p : ℕ} (hp : p.Prime) : squareWays (p-1) n ≤ squareWays p (n+p) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  subst p
  simp [squareWays, hp.squarefree]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
lemma w : A 44 = 53 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
lemma s : ∀ n : Fin 33, B n ≠ 53 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
lemma b : ∀ j : Fin 38, 54 ≤ squareWays 18 (33+j.val) := by decide +kernel

lemma y (n : ℕ) (hn : 33 ≤ n) : 54 ≤ squareWays (max 18 (n-33)) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 70
    · let j : Fin 38 := ⟨n-33, by omega⟩
      have h := b j
      change 54 ≤ squareWays 18 (33+(n-33)) at h
      rw [show 33+(n-33)=n by omega] at h
      exact h.trans (m n (le_max_left ..))
    · obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul ((n-33)/2) (by omega)
      have h := ih (n-p) (by omega) (by omega)
      have hsmall : max 18 (n-p-33) ≤ p-1 := by omega
      have hlarge : p ≤ max 18 (n-33) := by omega
      have hh := (h.trans (m _ hsmall)).trans (a hp)
      rw [show n-p+p=n by omega] at hh
      exact hh.trans (m _ hlarge)

theorem x (n : ℕ) : B n ≠ 53 := by
  by_cases hn : n < 33
  · exact s ⟨n,hn⟩
  · have hh := (y n (by omega)).trans (m n (show max 18 (n-33) ≤ n by omega))
    change 54 ≤ squareWays n n at hh
    exact Nat.ne_of_gt hh

theorem d : ¬ (Set.range A = Set.range B ∧
    Tendsto (fun N : ℕ => ((((Finset.range N).filter (fun n => A n = 1)).card : ℕ) : ℝ) / N)
      atTop (𝓝 0)) := by
  rintro ⟨he,_⟩
  have h : 53 ∈ Set.range A := ⟨44,w⟩
  rw [he] at h
  obtain ⟨n,h⟩ := h
  exact x n h

end O

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a395111.main) :=
  O.d

