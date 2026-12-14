import OMAStatements.S_mo_309940
import Mathlib

open OMA.S_mo_309940
open scoped BigOperators

namespace OMA.P_mo_309940

lemma concat_bound {α : Type} (ps : List (List α)) (L : ℕ)
    (h : ∀ x ∈ ps, 5 * x.length ≤ L) :
    5 * ps.flatten.length ≤ ps.length * L := by
  induction ps with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

lemma no_power {α : Type} {r : List α} (hn : r.Nodup) (hl : 0 < r.length) :
    ¬ IsProperPower r := by
  rintro ⟨u,k,hk,he⟩
  have hu : u ≠ [] := by
    intro h
    subst u
    simp at he
    simp [he] at hl
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k-2, by omega⟩
  rw [he] at hn
  simp only [List.replicate_succ, List.flatten_cons] at hn
  have hh := (List.nodup_append.mp hn).2.2
  exact hh a (by simp) a (by simp) rfl

lemma distinct_letters :
    ∀ r ∈ dodecaRelators, r.length = 5 ∧ (r.map Prod.fst).Nodup := by
  decide +kernel

lemma letter_ne_inverse (r : List (Fin 30 × Bool)) (h : (r.map Prod.fst).Nodup)
    (i j : ℕ) (hi : i < r.length) (hj : j < r.length) (hne : i ≠ j) :
    r[i] ≠ invLetter r[j] := by
  intro he
  have hh : (r.map Prod.fst)[i]'(by simpa) = (r.map Prod.fst)[j]'(by simpa) := by
    simpa [invLetter] using congrArg Prod.fst he
  exact hne ((h.getElem_inj_iff).mp hh)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma unique_suffix :
    ((symmetrized dodecaRelators).map (fun w => w.reverse.take 2)).Nodup := by
  decide +kernel

lemma suffix_key {α : Type} {x w : List α} (h : x <:+ w) (hl : 2 ≤ x.length) :
    w.reverse.take 2 = x.reverse.take 2 := by
  obtain ⟨pre, rfl⟩ := h
  rw [List.reverse_append, List.take_append_of_le_length]
  simpa using hl

lemma one_piece : ∃ x : List (Fin 30 × Bool), IsPiece dodecaRelators x ∧ x.length = 1 := by
  refine ⟨[(0, true)], ⟨[(3, true), (5, true), (7, true), (1, false), (0, true)],
    [(4, true), (12, true), (10, false), (2, false), (0, true)], ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  all_goals decide +kernel

lemma zero_boundary :
    ∀ e : Fin 30, cellularBoundary₂ dodecaRelators (fun _ => 1) e = 0 := by
  decide +kernel

lemma closed_cycles :
    ∀ r ∈ dodecaRelators, 0 < r.length ∧
      ∀ i : Fin r.length,
        (directedEndpoints r[i.val]).2 =
          (directedEndpoints (r[(i.val + 1) % r.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).1 := by
  decide +kernel

end OMA.P_mo_309940

open OMA.P_mo_309940

theorem OMA.solution : type_of% @OMA.S_mo_309940.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S R Λ p q hΛ hq hp hR hpiece
    have hstrict : ∀ r ∈ R, ∀ x, IsPiece R x → 5*x.length < r.length := by
      intro r hr x hx
      have hh := hpiece x hx
      have hr' := hR r hr
      by_contra! h
      have hpos : 0 < x.length := by omega
      have h1 := Nat.mul_le_mul_left p (show Λ ≤ 5 * x.length by omega)
      have h2 := Nat.mul_lt_mul_of_pos_right hp hpos
      nlinarith
    refine ⟨hstrict, ?_⟩
    intro r hr ps hps he
    have hb := concat_bound ps (r.length-1) (fun x hx => by
      have := hstrict r hr x (hps x hx)
      omega)
    rw [he] at hb
    by_contra! h
    have hmul := Nat.mul_le_mul_right (r.length - 1) (show ps.length ≤ 5 by omega)
    have hpos := hR r hr
    omega
  · intro ι F V E deg he hV hdeg
    have hv : 3*(V:ℤ) ≤ 2*(E:ℤ) := by exact_mod_cast hV
    have hd : ∑ f ∈ F, (deg f : ℤ) = 2*(E:ℤ) := by exact_mod_cast hdeg
    have hh : (∑ f ∈ F, ((6 : ℤ) - (deg f : ℤ))) =
        6*(F.card:ℤ) - 2*(E:ℤ) := by
      rw [Finset.sum_sub_distrib, hd, Finset.sum_const, nsmul_eq_mul]
      ring
    have hb : (12 : ℤ) ≤ ∑ f ∈ F, ((6 : ℤ) - (deg f : ℤ)) := by
      rw [hh]
      omega
    refine ⟨hb, ?_⟩
    by_contra! h
    have hn : (∑ f ∈ F, ((6 : ℤ) - (deg f : ℤ))) ≤ 0 :=
      Finset.sum_nonpos (fun f hf => by have := h f hf; omega)
    omega
  · refine ⟨rfl, ?_, ?_, one_piece, ?_, ?_⟩
    · intro r hr
      obtain ⟨hl, hn⟩ := distinct_letters r hr
      refine ⟨hl, ⟨?_, ?_⟩, no_power (List.Nodup.of_map Prod.fst hn) (by omega)⟩
      · intro i hi
        exact letter_ne_inverse r hn i (i+1) (by omega) hi (by omega)
      · intro h
        exact letter_ne_inverse r hn (r.length-1) 0 (by omega) h (by omega)
    · intro x hx
      obtain ⟨w₁,w₂,h₁,h₂,hne,hs₁,hs₂⟩ := hx
      by_contra! h
      have hl : 2 ≤ x.length := by omega
      exact hne (List.inj_on_of_nodup_map unique_suffix h₁ h₂
        ((suffix_key hs₁ hl).trans (suffix_key hs₂ hl).symm))
    · funext e
      exact zero_boundary e
    · intro r hr
      obtain ⟨hl, hc⟩ := closed_cycles r hr
      exact ⟨hl, fun i hi => hc ⟨i,hi⟩⟩
