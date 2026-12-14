import OMAStatements.S_mo_452473
import Mathlib

-- Problem: mo-452473
-- Upstream: https://mathoverflow.net/questions/452473
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_452473

open OMA.S_mo_452473

private theorem sft_period (α : Type) [Fintype α] (L : ℕ) (hL : 1 ≤ L)
    (allowed : Set (Fin L → α)) (X : Set (ℤ → α))
    (hX : IsSFT1D L allowed X) (hne : X.Nonempty) :
    ∃ y ∈ X, ∃ p : ℕ, 1 ≤ p ∧ p ≤ Fintype.card α ^ (L - 1) ∧
      ∀ n : ℤ, y (n + p) = y n := by
  classical
  rcases hne with ⟨x, hx⟩
  unfold IsSFT1D at hX
  rw [hX] at hx ⊢
  let N := Fintype.card α ^ (L - 1)
  let f (a : Fin (N + 1)) (i : Fin (L - 1)) := x ((a.val : ℤ) + i.val)
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp [N])
  suffices splice : ∀ (a b : Fin (N + 1)), a.val < b.val → f a = f b →
      ∃ y : ℤ → α, (∀ n : ℤ, (fun i : Fin L => y (n + i.val)) ∈ allowed) ∧
        ∃ p : ℕ, 1 ≤ p ∧ p ≤ N ∧ ∀ n : ℤ, y (n + p) = y n by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact splice a b hlt he
    · exact splice b a hgt he.symm
  intro a b hab he
  let p := b.val - a.val
  have hp : 0 < p := by omega
  have hpi : (0 : ℤ) < p := by exact_mod_cast hp
  let y (n : ℤ) := x ((a.val : ℤ) + n % (p : ℤ))
  refine ⟨y, ?_, p, hp, ?_, ?_⟩
  · intro n
    let r := n % (p : ℤ)
    have hr₀ : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hr₁ : r < (p : ℤ) := Int.emod_lt_of_pos _ hpi
    have reduce : ∀ t : ℤ, 0 ≤ t → t < (p : ℤ) + (L - 1 : ℕ) →
        x ((a.val : ℤ) + t % (p : ℤ)) = x ((a.val : ℤ) + t) := by
      have aux : ∀ k : ℕ, (k : ℤ) < (p : ℤ) + (L - 1 : ℕ) →
          x ((a.val : ℤ) + (k : ℤ) % (p : ℤ)) = x ((a.val : ℤ) + k) := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          by_cases hkp : k < p
          · rw [Int.emod_eq_of_lt (by omega) (by omega)]
          · have hd : k - p < L - 1 := by omega
            have hi := congrFun he ⟨k - p, hd⟩
            change x ((a.val : ℤ) + ((k - p : ℕ) : ℤ)) =
              x ((b.val : ℤ) + ((k - p : ℕ) : ℤ)) at hi
            have hadd : (k : ℤ) = ((k - p : ℕ) : ℤ) + p := by omega
            calc
              _ = x ((a.val : ℤ) + ((k - p : ℕ) : ℤ) % (p : ℤ)) := by
                rw [hadd, Int.add_emod_right]
              _ = x ((a.val : ℤ) + ((k - p : ℕ) : ℤ)) :=
                ih (k - p) (by omega) (by omega)
              _ = _ := hi.trans (congrArg x (by omega))
      intro t ht hb
      simpa only [Int.toNat_of_nonneg ht] using aux t.toNat (by simpa only [Int.toNat_of_nonneg ht])
    convert hx ((a.val : ℤ) + r) using 1
    funext i
    change x ((a.val : ℤ) + (n + i.val) % (p : ℤ)) = x ((a.val : ℤ) + r + i.val)
    have hm : (n + (i.val : ℤ)) % (p : ℤ) = (r + i.val) % (p : ℤ) := by
      simp only [r, Int.emod_add_emod]
    rw [hm, reduce (r + i.val) (by omega) (by have := i.isLt; omega), add_assoc]
  · have := b.isLt
    omega
  · intro n
    simp only [y, Int.add_emod_right]

private theorem tm_even (n : ℕ) : thueMorse (2 * n) = thueMorse n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h, thueMorse]
    have hm : (2 * n + 1 + 1) % 2 = 0 := by omega
    have hd : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    rw [if_pos hm, hd]

private theorem tm_odd (n : ℕ) : thueMorse (2 * n + 1) = !thueMorse n := by
  rw [thueMorse]
  have hm : (2 * n + 1) % 2 ≠ 0 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  rw [if_neg hm, hd]

private theorem tm_div (n : ℕ) :
    thueMorse n = if n % 2 = 0 then thueMorse (n / 2) else !thueMorse (n / 2) := by
  cases n with
  | zero => rfl
  | succ n => rw [thueMorse]

private theorem tm_block (r a i : ℕ) (hi : i < 2 ^ r) :
    thueMorse (2 ^ r * a + i) =
      if thueMorse a then !thueMorse i else thueMorse i := by
  induction r generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    cases h : thueMorse a <;> simp [h, thueMorse]
  | succ r ih =>
    have hi' : i / 2 < 2 ^ r := by rw [pow_succ] at hi; omega
    have hp : 2 ^ (r + 1) * a = 2 * (2 ^ r * a) := by ring
    rw [hp, tm_div (2 * (2 ^ r * a) + i), tm_div i]
    have hd : (2 * (2 ^ r * a) + i) / 2 = 2 ^ r * a + i / 2 := by omega
    have hm : (2 * (2 ^ r * a) + i) % 2 = i % 2 := by omega
    rw [hd, hm, ih _ hi']
    cases thueMorse a <;> split <;> simp_all

private theorem tm_overlap (p : ℕ) (hp : 0 < p) (m : ℕ) :
    ¬ ∀ i : ℕ, i ≤ p → thueMorse (m + i) = thueMorse (m + p + i) := by
  induction p using Nat.strong_induction_on generalizing m with
  | h p ih =>
    intro h
    by_cases hpar : p % 2 = 0
    · apply ih (p / 2) (by omega) (by omega) (m / 2)
      intro i hi
      have he := h (2 * i) (by omega)
      rw [tm_div (m + 2 * i), tm_div (m + p + 2 * i)] at he
      have h₁ : (m + 2 * i) / 2 = m / 2 + i := by omega
      have h₂ : (m + p + 2 * i) / 2 = m / 2 + p / 2 + i := by omega
      have h₃ : (m + 2 * i) % 2 = m % 2 := by omega
      have h₄ : (m + p + 2 * i) % 2 = m % 2 := by omega
      rw [h₁, h₂, h₃, h₄] at he
      split at he <;> simpa using he
    · have even_pair (k : ℕ) (hk : k % 2 = 0) :
          thueMorse (k + 1) = !thueMorse k := by
        have hd : k = 2 * (k / 2) := by omega
        conv_lhs => rw [show k + 1 = 2 * (k / 2) + 1 by omega, tm_odd]
        rw [show thueMorse k = thueMorse (k / 2) by
          conv_lhs => rw [hd, tm_even]]
      have adj (i : ℕ) (hi : i < p) :
          thueMorse (m + i + 1) = !thueMorse (m + i) := by
        by_cases he : (m + i) % 2 = 0
        · exact even_pair (m + i) he
        · have hs := even_pair (m + p + i) (by omega)
          rw [show m + p + i + 1 = m + p + (i + 1) by omega,
            ← h (i + 1) (by omega), ← h i (by omega)] at hs
          simpa only [Nat.add_assoc] using hs
      have alt : ∀ i : ℕ, i ≤ p →
          thueMorse (m + i) = if i % 2 = 0 then thueMorse m else !thueMorse m := by
        intro i
        induction i with
        | zero => simp
        | succ i hi =>
          intro hb
          rw [show m + (i + 1) = m + i + 1 by omega, adj i (by omega), hi (by omega)]
          by_cases hpi : i % 2 = 0
          · rw [if_pos hpi, if_neg (by omega)]
          · rw [if_neg hpi, if_pos (by omega), Bool.not_not]
      have ht := alt p le_rfl
      rw [if_neg hpar] at ht
      have hs := h 0 (Nat.zero_le _)
      simp only [Nat.add_zero] at hs
      rw [ht] at hs
      cases ht' : thueMorse m <;> simp [ht'] at hs


private theorem tm_nonempty : thueMorseSubshift.Nonempty := by
  let translate (k : ℕ) (n : ℤ) := thueMorse (n + (k : ℤ)).toNat
  let C (N : ℕ) := closure (Set.range fun k : ℕ => translate (N + k))
  have hclosed (N : ℕ) : IsClosed (C N) := isClosed_closure
  have hnonempty (N : ℕ) : (C N).Nonempty :=
    ⟨translate (N + 0), subset_closure ⟨0, rfl⟩⟩
  have hstep (N : ℕ) : C (N + 1) ⊆ C N := by
    apply closure_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨1 + k, congrArg translate (Nat.add_assoc N 1 k).symm⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hstep hnonempty (hclosed 0).isCompact hclosed
  refine ⟨x, ?_⟩
  intro m len
  let W (y : ℤ → Bool) (i : Fin len) := y (m + i.val)
  let A : Set (Fin len → Bool) :=
    Set.range fun k : ℕ => fun i : Fin len => thueMorse (k + i.val)
  have hc : IsClosed (W ⁻¹' A) :=
    (isClosed_discrete A).preimage (continuous_pi fun i => continuous_apply (m + i.val))
  have hs : C m.natAbs ⊆ W ⁻¹' A := by
    apply closure_minimal _ hc
    rintro _ ⟨k, rfl⟩
    let j := m + ((m.natAbs + k : ℕ) : ℤ)
    have hj : 0 ≤ j := by
      have h : -m ≤ (Int.natAbs (-m) : ℤ) := Int.le_natAbs
      rw [Int.natAbs_neg] at h
      dsimp [j]
      omega
    refine ⟨j.toNat, ?_⟩
    funext i
    change thueMorse (j.toNat + i.val) =
      thueMorse (m + i.val + ((m.natAbs + k : ℕ) : ℤ)).toNat
    congr 1
    omega
  obtain ⟨k, hk⟩ := hs (Set.mem_iInter.mp hx m.natAbs)
  exact ⟨k, fun i => (congrFun hk i).symm⟩

private theorem tm_occurrence (k₀ len : ℕ) :
    ∃ B : ℕ, ∀ k : ℕ, ∃ j : ℕ, j < B ∧
      ∀ i : Fin len, thueMorse (k + j + i.val) = thueMorse (k₀ + i.val) := by
  let r := k₀ + len
  let D := 2 ^ r
  have hr : r < D := Nat.lt_two_pow_self
  have hD : 0 < D := by omega
  refine ⟨4 * D, fun k => ?_⟩
  let q := k / (2 * D)
  obtain ⟨δ, hδ, ht⟩ : ∃ δ : ℕ, δ ≤ 1 ∧ thueMorse (2 * (q + 1) + δ) = false := by
    cases hb : thueMorse (q + 1)
    · exact ⟨0, by omega, by simpa [tm_even] using hb⟩
    · exact ⟨1, by omega, by simp only [tm_odd, hb, Bool.not_true]⟩
  let b := 2 * (q + 1) + δ
  have hrem : k % (2 * D) < 2 * D := Nat.mod_lt _ (by omega)
  have hdiv : k % (2 * D) + (2 * D) * q = k := Nat.mod_add_div _ _
  have hb : D * b = (2 * D) * q + 2 * D + D * δ := by dsimp [b]; ring
  have hδD : D * δ ≤ D := by simpa using Nat.mul_le_mul_left D hδ
  let j := D * b - k + k₀
  have hkb : k ≤ D * b := by omega
  refine ⟨j, by dsimp [j]; dsimp [r] at hr; omega, ?_⟩
  intro i
  have hi := i.isLt
  have he : k + j + i.val = D * b + (k₀ + i.val) := by dsimp [j]; omega
  have hlt : k₀ + i.val < D := by dsimp [r] at hr; omega
  rw [he, tm_block r b _ hlt, show thueMorse b = false from ht]
  rfl

private theorem tm_recurrent (k₀ len : ℕ) :
    ∃ B : ℕ, ∀ x ∈ thueMorseSubshift, ∀ m : ℤ,
      ∃ j : ℕ, j < B ∧ ∀ i : Fin len, x (m + j + i.val) = thueMorse (k₀ + i.val) := by
  obtain ⟨B, hB⟩ := tm_occurrence k₀ len
  refine ⟨B, ?_⟩
  intro x hx m
  obtain ⟨k, hk⟩ := hx m (B + len)
  obtain ⟨j, hj, hj'⟩ := hB k
  refine ⟨j, hj, fun i => ?_⟩
  have hi := i.isLt
  calc
    x (m + j + i.val) = thueMorse (k + j + i.val) := by
      simpa only [Nat.cast_add, add_assoc] using hk ⟨j + i.val, by omega⟩
    _ = _ := hj' i

private theorem tm_shift (x : ℤ → Bool) (hx : x ∈ thueMorseSubshift) (s : ℤ) :
    (fun n => x (n + s)) ∈ thueMorseSubshift := by
  intro m len
  obtain ⟨k, hk⟩ := hx (m + s) len
  exact ⟨k, fun i => by simpa only [add_right_comm m (i.val : ℤ) s] using hk i⟩

private theorem tm_aperiodic (x : ℤ → Bool) (hx : x ∈ thueMorseSubshift) :
    IsOverlapFree x ∧ ¬ IsPeriodic1D x := by
  have hof : IsOverlapFree x := by
    intro m p hp
    obtain ⟨k, hk⟩ := hx m (2 * p + 1)
    have h := tm_overlap p hp k
    push Not at h
    obtain ⟨i, hi, hne⟩ := h
    refine ⟨i, hi, ?_⟩
    have e₁ := hk ⟨i, by omega⟩
    have e₂ := hk ⟨p + i, by omega⟩
    change x (m + (i : ℤ)) = thueMorse (k + i) at e₁
    change x (m + ((p + i : ℕ) : ℤ)) = thueMorse (k + (p + i)) at e₂
    rw [Nat.cast_add, ← Int.add_assoc, ← Nat.add_assoc] at e₂
    rw [e₁, e₂]
    exact hne
  refine ⟨hof, ?_⟩
  rintro ⟨p, hp, hperiod⟩
  obtain ⟨i, _, hi⟩ := hof 0 p hp
  exact hi (by simpa only [zero_add, add_comm (p : ℤ) (i : ℤ)] using (hperiod i).symm)

private theorem tm_no_int_period (x : ℤ → Bool)
    (hx : x ∈ thueMorseSubshift) (p : ℤ) (hp : p ≠ 0) :
    ∃ m : ℤ, x (m + p) ≠ x m := by
  by_contra hn
  push Not at hn
  apply (tm_aperiodic x hx).2
  refine ⟨p.natAbs, by omega, ?_⟩
  cases le_or_gt 0 p with
  | inl h => simpa only [Int.natAbs_of_nonneg h] using hn
  | inr h =>
    intro m
    have he : (p.natAbs : ℤ) = -p := by omega
    rw [he]
    exact (by simpa only [neg_add_cancel_right] using (hn (m + -p)).symm)

private theorem tm_product :
    thueMorseSubshift2D.Nonempty ∧
      ∀ x ∈ thueMorseSubshift2D, ∀ (p q : ℤ), (p ≠ 0 ∨ q ≠ 0) →
        ∃ m n : ℤ, x (m + p, n + q) ≠ x (m, n) := by
  constructor
  · obtain ⟨x, hx⟩ := tm_nonempty
    exact ⟨fun z => (x z.1, x z.2), x, hx, x, hx, fun _ _ => rfl⟩
  · intro x hx p q hpq
    rcases hx with ⟨u, hu, v, hv, he⟩
    rcases hpq with hp | hq
    · obtain ⟨m, hm⟩ := tm_no_int_period u hu p hp
      refine ⟨m, 0, fun h => hm ?_⟩
      rw [he, he] at h
      exact congrArg Prod.fst h
    · obtain ⟨n, hn⟩ := tm_no_int_period v hv q hq
      refine ⟨0, n, fun h => hn ?_⟩
      rw [he, he] at h
      exact congrArg Prod.snd h

end OMA.Aux_mo_452473

open OMA.S_mo_452473 OMA.Aux_mo_452473 in
theorem OMA.solution : type_of% @OMA.S_mo_452473.main := by
  refine ⟨sft_period, ⟨?_, tm_nonempty, tm_shift, tm_recurrent, tm_aperiodic, ?_⟩, tm_product⟩
  · intro n
    exact ⟨tm_even n, tm_odd n⟩
  · intro L hL allowed hSFT
    obtain ⟨x, hx, p, hp, _, hperiod⟩ :=
      sft_period Bool L hL allowed thueMorseSubshift hSFT tm_nonempty
    exact (tm_aperiodic x hx).2 ⟨p, hp, hperiod⟩
