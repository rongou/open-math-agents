import OMAStatements.S_mo_396913

open OMA.S_mo_396913
open scoped BigOperators

lemma oma396913Spanning (m : ℕ) (hm : 2 ≤ m) :
    ∀ c ≤ m, ∀ v : Fin m ⊕ Fin m, ∃ w, w ≠ v ∧ col m v w = c := by
  let : NeZero m := ⟨by omega⟩
  intro c hc v
  rcases eq_or_lt_of_le hc with h | hc
  · subst c
    have different (i : Fin m) : ∃ j : Fin m, j ≠ i := by
      by_cases h : i.val = 0
      · refine ⟨⟨1, by omega⟩, fun e => ?_⟩
        have e' := congrArg Fin.val e
        change 1 = i.val at e'
        omega
      · exact ⟨⟨0, by omega⟩, fun e => h (congrArg Fin.val e).symm⟩
    cases v with
    | inl i =>
      obtain ⟨j, hj⟩ := different i
      exact ⟨.inl j, fun e => hj (Sum.inl.inj e), rfl⟩
    | inr i =>
      obtain ⟨j, hj⟩ := different i
      exact ⟨.inr j, fun e => hj (Sum.inr.inj e), rfl⟩
  · have partner (i : Fin m) : ∃ j : Fin m, (i.val + 1 + (j.val + 1)) % m = c := by
      let z : ZMod m := (c : ZMod m) - (i.val : ZMod m) - 2
      let j : Fin m := ⟨z.val, ZMod.val_lt z⟩
      have hj : (j.val : ZMod m) = z := ZMod.natCast_zmod_val z
      have hz : ((i.val + 1 + (j.val + 1) : ℕ) : ZMod m) = (c : ZMod m) := by
        push_cast
        rw [hj]
        dsimp [z]
        ring
      exact ⟨j, by simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hc] using congrArg ZMod.val hz⟩
    cases v with
    | inl i =>
      obtain ⟨j, hj⟩ := partner i
      exact ⟨.inr j, by simp, hj⟩
    | inr i =>
      obtain ⟨j, hj⟩ := partner i
      exact ⟨.inl j, by simp, by simpa only [col, Nat.add_comm (j.val + 1) (i.val + 1)] using hj⟩

lemma oma396913Finite {m : ℕ} {f : Fin m → Fin m} (hf : Function.Injective f) :
    Function.Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, rfl⟩

lemma oma396913Cross {m : ℕ} (s : Equiv.Perm (Fin m ⊕ Fin m))
    (hi : Function.Involutive s)
    (hr : ∀ v w, col m v (s v) = col m w (s w) → w = v ∨ w = s v) :
    ∃ f : Fin m → Fin m, Function.Injective f ∧ ∀ i, s (.inl i) = .inr (f i) := by
  classical
  have notLeft (i j : Fin m) (h : s (.inl i) = .inl j) : False := by
    have right (a : Fin m) : ∃ b : Fin m, s (.inr a) = .inl b := by
      cases e : s (.inr a) with
      | inl b => exact ⟨b, rfl⟩
      | inr b =>
        have q : col m (.inl i) (s (.inl i)) = col m (.inr a) (s (.inr a)) := by
          rw [h, e]
          rfl
        rcases hr (.inl i) (.inr a) q with h' | h'
        · cases h'
        · rw [h] at h'
          cases h'
    choose g hg using right
    have inj : Function.Injective g := by
      intro a b e
      apply Sum.inr.inj (β := Fin m) (α := Fin m)
      apply s.injective
      rw [hg, hg, e]
    obtain ⟨a, ha⟩ := (oma396913Finite inj).2 i
    have e' := hi (.inr a)
    rw [hg, ha, h] at e'
    cases e'
  have left (i : Fin m) : ∃ j : Fin m, s (.inl i) = .inr j := by
    cases e : s (.inl i) with
    | inl j => exact (notLeft i j e).elim
    | inr j => exact ⟨j, rfl⟩
  choose f hf using left
  refine ⟨f, ?_, hf⟩
  intro i j e
  apply Sum.inl.inj (α := Fin m) (β := Fin m)
  apply s.injective
  rw [hf, hf, e]

lemma oma396913ModSum {m : ℕ} (hm : 2 ≤ m) (he : Even m)
    (f : Fin m → Fin m) (hf : Function.Injective f) :
    ¬ Function.Injective (fun i => ((i.val + 1) + ((f i).val + 1)) % m) := by
  intro hinj
  let c (i : Fin m) : Fin m := ⟨(i.val + 1 + ((f i).val + 1)) % m, Nat.mod_lt _ (by omega)⟩
  change Function.Injective (fun i => (c i).val) at hinj
  have hc : Function.Bijective c := oma396913Finite (fun _ _ e => hinj (congrArg Fin.val e))
  let A : ZMod m := ∑ i : Fin m, (i.val : ZMod m)
  have hA : A = (A + A) + (m : ZMod m) * 2 := by
    calc
      A = ∑ i : Fin m, ((c i).val : ZMod m) := (hc.sum_comp fun i => (i.val : ZMod m)).symm
      _ = ∑ i : Fin m, ((i.val : ZMod m) + (f i).val + 2) := by
        apply Finset.sum_congr rfl
        intro i _
        change (((i.val + 1 + ((f i).val + 1)) % m : ℕ) : ZMod m) = _
        simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          (oma396913Finite hf).sum_comp (fun i => (i.val : ZMod m))]
        simp [A, nsmul_eq_mul]
  have hzero : A = 0 := by
    rw [ZMod.natCast_self, zero_mul, add_zero] at hA
    exact add_left_cancel (show A + A = A + 0 by rw [← hA, add_zero])
  let S : ℕ := ∑ i : Fin m, i.val
  have hs : (S : ZMod m) = 0 := by simpa only [S, Nat.cast_sum, A] using hzero
  obtain ⟨k, hk⟩ := he
  have hgauss : S * 2 = m * (m - 1) := by
    rw [show S = ∑ i ∈ Finset.range m, i from (Finset.sum_range id).symm]
    exact Finset.sum_range_id_mul_two m
  have hprod : S = k * (m - 1) := by
    have hdouble : S * 2 = (k * (m - 1)) * 2 := by
      calc
        S * 2 = m * (m - 1) := hgauss
        _ = (k + k) * (m - 1) := congrArg (· * (m - 1)) hk
        _ = _ := by ring
    omega
  have heq : S + k = k * m := by
    rw [hprod]
    calc
      k * (m - 1) + k = k * ((m - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = k * m := by rw [show m - 1 + 1 = m by omega]
  have hcast := congrArg (fun a : ℕ => (a : ZMod m)) heq
  have hkc : (k : ZMod m) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, hs, ZMod.natCast_self, zero_add, mul_zero] using hcast
  exact (show ¬ m ≤ k by omega) (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k m).1 hkc))

theorem OMA.solution : type_of% @OMA.S_mo_396913.main := by
  intro m hm he
  refine ⟨oma396913Spanning m hm, ?_⟩
  rintro ⟨s, _, hi, hr⟩
  obtain ⟨f, hf, hs⟩ := oma396913Cross s hi hr
  apply oma396913ModSum hm he f hf
  intro i j h
  have e : col m (.inl i) (s (.inl i)) = col m (.inl j) (s (.inl j)) := by
    simpa only [hs, col] using h
  rcases hr (.inl i) (.inl j) e with h' | h'
  · exact (Sum.inl.inj h').symm
  · rw [hs] at h'
    cases h'
