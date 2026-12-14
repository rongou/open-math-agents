import OMAStatements.S_mo_485315
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

open OMA.S_mo_485315

namespace OMA.P_mo_485315

theorem finite (T : ArithTheory) (ψ : T.Form1) (n : Nat) (d : DP T)
    (hn : 1 ≤ n) (hp : T.Prov (T.finDisj ψ n)) :
    ∃ k : Nat, k < n ∧ T.Prov (T.subst1 ψ k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ⟨0, by omega, hp⟩
    | succ n =>
      rw [ArithTheory.finDisj] at hp
      rcases d _ _ hp with h | h
      · obtain ⟨k, hk, hpk⟩ := ih (by omega) h
        exact ⟨k, by omega, hpk⟩
      · exact ⟨n+1, by omega, h⟩

theorem bound (T : ArithTheory) (h : HasFriedmanBound T) (d : DP T) : NEP T := by
  intro ψ hp
  obtain ⟨n, hn, hd⟩ := h ψ hp
  obtain ⟨k, _, hk⟩ := finite T ψ n d hn hd
  exact ⟨k, hk⟩

theorem stepAlong (a b c : Nat) (h : unpairStep c = (a+b, 0)) :
    unpairStep (c+b) = (a,b) := by
  induction b generalizing a with
  | zero => simpa using h
  | succ b ih =>
    have h' : unpairStep (c+b) = (a+1,b) := ih (a+1) (by
      rw [h]
      congr 1 <;> omega)
    simpa [unpairStep, h'] 

theorem diagonal (n : Nat) : ∃ c, unpairStep c = (n,0) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨c,h⟩ := ih
    have hz := stepAlong 0 n c (by simpa using h)
    exact ⟨c+n+1, by simp [unpairStep, hz]⟩

theorem covers (a b : Nat) : ∃ c, unpairStep c = (a,b) := by
  obtain ⟨c,h⟩ := diagonal (a+b)
  exact ⟨c+b, stepAlong a b c h⟩

theorem weak (T : ArithTheory) (u : HasUnivInst T) (e : NEP T) : WeakCR T := by
  intro φ hp
  let P (m c : Nat) : Prop :=
    T.prf (unpairStep c).2 (T.subst1 (T.instX φ m) (unpairStep c).1) = true
  letI (m : Nat) : DecidablePred (P m) := fun c => inferInstanceAs (Decidable (_ = true))
  have h (m : Nat) : ∃ c, P m c := by
    obtain ⟨y,p, hy⟩ := e _ (u φ m hp)
    obtain ⟨c,hc⟩ := covers y p
    exact ⟨c, by simpa [P,hc] using hy⟩
  let f (m : Nat) := (unpairStep (Nat.find (h m))).1
  refine ⟨f, ?_, ?_⟩
  · intro m
    refine ⟨Nat.find (h m), rfl, Nat.find_spec (h m), ?_⟩
    intro j hj
    have hn := Nat.find_min (h m) hj
    cases he : T.prf (unpairStep j).2 (T.subst1 (T.instX φ m) (unpairStep j).1) with
    | false => rfl
    | true => exact False.elim (hn he)
  · intro m
    exact ⟨(unpairStep (Nat.find (h m))).2, Nat.find_spec (h m)⟩

theorem internal (T : ArithTheory) (u : HasUnivInst T) (b : HasFriedmanBound T)
    (r : HasSearchReflection T) (d : DP T) : InternalCR T := by
  intro φ hp
  obtain ⟨f, hf, _⟩ := weak T u (bound T b d) φ hp
  obtain ⟨c, hc, hg⟩ := r φ f hf
  exact ⟨c, fun m => hc m ▸ hf m, hg⟩

theorem sound (T : ArithTheory) (s : HasGraphSoundness T) (i : InternalCR T) :
    WeakCR T := by
  intro φ hp
  obtain ⟨c, hc, hg⟩ := i φ hp
  exact ⟨T.evalFn c, hc, s c φ hg⟩

theorem toyProv (g d : Bool) (φ : ToyForm) :
    (mkToyTheory g d).Prov φ ↔ toyCheck g d φ = true := by
  change (∃ p : Nat, toyCheck g d φ = true) ↔ _
  exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨0,h⟩⟩

theorem toyDP (g : Bool) : DP (mkToyTheory g false) := by
  intro a b h
  change (mkToyTheory g false).Prov (ToyForm.orF a b) at h
  rw [toyProv] at h
  have hh : toyCheck g false a = true ∨ toyCheck g false b = true := by
    simpa [toyCheck] using h
  exact hh.elim (fun ha => Or.inl ((toyProv g false a).mpr ha))
    (fun hb => Or.inr ((toyProv g false b).mpr hb))

theorem toyU (g : Bool) : HasUnivInst (mkToyTheory g false) := by
  intro φ m hp
  cases φ with
  | addK k => exact ⟨0, rfl⟩
  | false2 => obtain ⟨_,h⟩ := hp; cases h

theorem toyB (g : Bool) : HasFriedmanBound (mkToyTheory g false) := by
  intro ψ hp
  cases ψ with
  | false1 => obtain ⟨_,h⟩ := hp; cases h
  | eqK k =>
    refine ⟨k+1, by omega, 0, ?_⟩
    cases k with
    | zero => rfl
    | succ k =>
      change toyCheck g false (ToyForm.orF _ (if k+1 = k+1 then ToyForm.tt else ToyForm.ff)) = true
      simp [toyCheck]

theorem toyR : HasSearchReflection thFull := by
  intro φ f hf
  cases φ with
  | false2 =>
    obtain ⟨c, _, hc, _⟩ := hf 0
    cases hc
  | addK k =>
    refine ⟨k, ?_, ⟨0, by simp [thFull, mkToyTheory, toyCheck]⟩⟩
    intro m
    obtain ⟨c, hy, hc, _⟩ := hf m
    change toyCheck true false (if (unpairStep c).1 = m+k then ToyForm.tt else ToyForm.ff) = true at hc
    split at hc
    · rename_i he
      exact he.symm.trans hy
    · cases hc

theorem noDP : ¬ DP thNoDP := by
  intro h
  rcases h ToyForm.atomA ToyForm.atomB ⟨0,rfl⟩ with ⟨_,h⟩ | ⟨_,h⟩ <;> cases h

theorem noInternal : ¬ InternalCR thDPNotInternalCR := by
  intro h
  obtain ⟨c, _, p, hp⟩ := h (ToyForm2.addK 0) ⟨0,rfl⟩
  change toyCheck false false (ToyForm.allGraphF c (ToyForm2.addK 0)) = true at hp
  simp [toyCheck] at hp

theorem toyFalse (g d : Bool) : ¬ (mkToyTheory g d).Prov ToyForm.ff := by
  intro ⟨_,h⟩
  cases h

end OMA.P_mo_485315

open OMA.P_mo_485315

theorem OMA.solution : type_of% @OMA.S_mo_485315.main := by
  refine ⟨⟨finite, bound⟩, ⟨weak, fun T u b d => weak T u (bound T b d)⟩,
    ⟨internal, sound⟩, ?_, ?_, ?_⟩
  · exact ⟨⟨0,rfl⟩, toyFalse true false, toyU true, toyB true, toyR,
      toyDP true, bound _ (toyB true) (toyDP true),
      weak _ (toyU true) (bound _ (toyB true) (toyDP true)),
      internal _ (toyU true) (toyB true) toyR (toyDP true)⟩
  · exact ⟨⟨0,rfl⟩, toyFalse true true, noDP⟩
  · exact ⟨⟨0,rfl⟩, toyFalse false false, toyU false, toyB false,
      toyDP false, bound _ (toyB false) (toyDP false),
      weak _ (toyU false) (bound _ (toyB false) (toyDP false)), noInternal⟩
