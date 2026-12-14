import OMAReductions.R_oeis_a387759_R1
import Mathlib

-- Step oeis-a387759.R1.H1: hypothesis H1 of reduction oeis-a387759.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.AuxStep
open OMA.S_oeis_a387759

def b : ℕ → ℕ
  | 0 => 4
  | 1 => 9
  | n + 2 => b n ^ 3

lemma adjacent (n : ℕ) : b n < b (n+1) ∧ (b n).Coprime (b (n+1)) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h _ =>
    simp only [b]
    exact ⟨Nat.pow_lt_pow_left h.1 (by decide), h.2.pow 3 3⟩

def seq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => b n

lemma existsGood : ∃ f, Good f := by
  have sm : StrictMono seq := by
    apply strictMono_nat_of_lt_succ
    intro n
    match n with
    | 0 => decide
    | 1 => decide
    | n+2 => exact (adjacent n).1
  refine ⟨seq, rfl, rfl, rfl, fun n hn => sm (show 0 < n from hn),
    sm.injective.injOn, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 4 k]
  change Rule (b k) (b (k+1)) (b (k+2))
  rw [b]
  refine ⟨fun h => False.elim ((adjacent k).1.not_ge h.le), fun _ =>
    ⟨(adjacent k).2.pow_left 3, ?_⟩⟩
  rw [Nat.gcd_eq_right (dvd_pow_self _ (by decide : 3 ≠ 0))]
  exact sm (show 1 < k+2 by omega)

lemma extendible (k : ℕ) : (terms k).length = k ∧
    ∃ f, Good f ∧ ∀ i < k, f (i+1) = (terms k).getD i 0 := by
  induction k with
  | zero =>
    obtain ⟨f,h⟩ := existsGood
    exact ⟨by simp [terms], f, h, by simp⟩
  | succ k ih =>
    obtain ⟨hl, f, hf, he⟩ := ih
    let S := {v | ∃ g, Good g ∧ (∀ i < k, g (i+1) = (terms k).getD i 0) ∧ g (k+1) = v}
    have hs : S.Nonempty := ⟨_, f, hf, he, rfl⟩
    obtain ⟨g,hg,hp,hv⟩ := Nat.sInf_mem hs
    rw [terms]
    refine ⟨by simp [hl], g, hg, ?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact hp i h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl,
        Nat.sub_self]
      exact hv

lemma impossible {x y z : ℕ} (h : Rule x y z) (lt : x < y) (d : x ∣ y) : False := by
  obtain ⟨hc, hg⟩ := h.2 lt
  have he : z.gcd x = 1 := Nat.Coprime.of_dvd_right d hc
  omega

lemma divides {p x : ℕ} (hp : p.Prime) (h : 1 < p.gcd x) : p ∣ x := by
  by_contra hn
  have he : p.gcd x = 1 := hp.coprime_iff_not_dvd.mpr hn
  omega

lemma composite {f : ℕ → ℕ} (hf : Good f) (n : ℕ) (hn : 1 ≤ n) : ¬ (f n).Prime := by
  obtain ⟨h1,h2,h3,pos,inj,rule⟩ := hf
  by_cases small : n < 4
  · interval_cases n <;> simp only [h1,h2,h3] <;> decide
  intro hp
  have r := rule n (by omega)
  have s := rule (n+1) (by omega)
  have t := rule (n+2) (by omega)
  rw [show n+1-2 = n-1 by omega, Nat.add_sub_cancel] at s
  rw [Nat.add_sub_cancel, show n+2-1 = n+1 by omega] at t
  have ne : f (n-2) ≠ f (n-1) := fun e => by
    have := inj (show 1 ≤ n-2 by omega) (show 1 ≤ n-1 by omega) e
    omega
  have nv : f n ≠ f (n-1) := fun e => by
    have := inj hn (show 1 ≤ n-1 by omega) e
    omega
  have lt : f n < f (n-1) := by
    rcases lt_or_gt_of_ne ne with a | a
    · exact lt_of_le_of_lt (Nat.le_of_dvd (pos _ (by omega)) (divides hp (r.2 a).2)) a
    · exact lt_of_le_of_ne (Nat.le_of_dvd (pos _ (by omega)) (divides hp (r.1 a).1)) nv
  have d := divides hp (by rw [Nat.gcd_comm]; exact (s.1 lt).1 : 1 < (f n).gcd (f (n+1)))
  apply impossible t _ d
  exact lt_of_le_of_ne (Nat.le_of_dvd (pos _ (by omega)) d) fun e => by
    have := inj hn (show 1 ≤ n+1 by omega) e
    omega

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a387759_R1.H1 := by
  unfold OMA.R_oeis_a387759_R1.H1
  rintro _ ⟨n, hn, rfl⟩
  change 1 ≤ n at hn
  obtain ⟨_, f, hf, he⟩ := OMA.AuxStep.extendible n
  have eq := he (n-1) (by omega)
  rw [Nat.sub_add_cancel hn] at eq
  unfold OMA.S_oeis_a387759.a
  rw [← eq]
  exact ⟨hf.2.2.2.1 n hn, OMA.AuxStep.composite hf n hn⟩
