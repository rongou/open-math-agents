import OMAReductions.R_OeisA103151_conjecture_R1_H1_R3

-- Step OeisA103151.conjecture.R1.H1.R3.H1: hypothesis H1 of reduction OeisA103151.conjecture.R1.H1.R3
-- Credit: @NickPlaysCrypto
-- H1 := ∀ (P S : Finset ℕ) (N : ℕ), (∀ l ∈ S, l.Prime ∧ 2 < l) →     let V := ∏ l ∈ S, (1 - 1 / ((l : ℚ) - 1))     let E := ∑ T ∈ S.powerset,       let d := ∏ l ∈ T, l       (-1 : ℚ)^T.card *         (((P.filter (fun p => 2*p ≡ N [MOD d])).card : ℚ) - (P.card : ℚ)/d.totient)     (((P.filter (fun p => ∀ l ∈ S, ¬ (2*p ≡ N [MOD l]))).card : ℚ)) = P.card * V + E

/-
Exact inclusion-exclusion sieve identity for distinct odd primes

For a finite set `S` of odd primes, expanding `∏ l ∈ S, (1 - 1 / (l - 1))` over `S.powerset`
cancels the main-term totient denominators `(∏ l ∈ T, l).totient = ∏ l ∈ T, (l - 1)` in `E`.
Applying the Chinese Remainder Theorem for products of distinct primes and interchanging the
summations over `T ⊆ S` and `p ∈ P` reduces the remaining sum to the exact sifted count.
-/

open Finset

private theorem prod_one_add_eq_sum_powerset {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℚ) :
    ∏ x ∈ S, (1 + f x) = ∑ T ∈ S.powerset, ∏ x ∈ T, f x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [add_mul, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun h => has (Finset.mem_powerset.mp hT h)
        rw [Finset.prod_insert haT]
      · intro T₁ hT₁ T₂ hT₂ hEq
        have ha1 : a ∉ T₁ := fun h => has (Finset.mem_powerset.mp hT₁ h)
        have ha2 : a ∉ T₂ := fun h => has (Finset.mem_powerset.mp hT₂ h)
        have h := congrArg (fun u => Finset.erase u a) hEq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h
    · rw [Finset.disjoint_left]
      intro T hT hImg
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hImg
      exact has (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))

private theorem totient_prod_primes (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) :
    (∏ l ∈ T, l).totient = ∏ l ∈ T, (l - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs : ∀ l ∈ s, l.Prime := fun l hl => hT l (Finset.mem_insert_of_mem hl)
    have hcop : Nat.Coprime a (∏ l ∈ s, l) :=
      Nat.Coprime.prod_right fun l hl =>
        (Nat.coprime_primes ha (hs l hl)).mpr fun h => has (h ▸ hl)
    rw [Finset.prod_insert has, Nat.totient_mul hcop, Nat.totient_prime ha, ih hs,
      Finset.prod_insert has]

private theorem modEq_prod_primes_iff (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) (a b : ℕ) :
    a ≡ b [MOD ∏ l ∈ T, l] ↔ ∀ l ∈ T, a ≡ b [MOD l] := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert x s hxs ih =>
    have hx : x.Prime := hT x (Finset.mem_insert_self x s)
    have hs : ∀ l ∈ s, l.Prime := fun l hl => hT l (Finset.mem_insert_of_mem hl)
    have hcop : Nat.Coprime x (∏ l ∈ s, l) :=
      Nat.Coprime.prod_right fun l hl =>
        (Nat.coprime_primes hx (hs l hl)).mpr fun h => hxs (h ▸ hl)
    rw [Finset.prod_insert hxs, ← Nat.modEq_and_modEq_iff_modEq_mul hcop, ih hs]
    simp

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H1_R3.H1 := by
  intro P S N hS
  dsimp only
  have hSprime : ∀ l ∈ S, l.Prime := fun l hl => (hS l hl).1
  have hV : ∏ l ∈ S, (1 - 1 / ((l : ℚ) - 1)) =
      ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card / ((∏ l ∈ T, l).totient : ℚ) := by
    have h1 : ∏ l ∈ S, (1 - 1 / ((l : ℚ) - 1)) = ∏ l ∈ S, (1 + (-(1 / ((l : ℚ) - 1)))) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [h1, prod_one_add_eq_sum_powerset]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    have hTprime : ∀ l ∈ T, l.Prime := fun l hl => hSprime l (hTsub hl)
    have htot : ((∏ l ∈ T, l).totient : ℚ) = ∏ l ∈ T, ((l : ℚ) - 1) := by
      rw [totient_prod_primes T hTprime, Nat.cast_prod]
      refine Finset.prod_congr rfl fun l hl => ?_
      have hl1 : 1 ≤ l := (hTprime l hl).one_le
      rw [Nat.cast_sub hl1, Nat.cast_one]
    rw [htot]
    have hprod_neg : ∏ l ∈ T, (-(1 / ((l : ℚ) - 1))) =
        ∏ l ∈ T, ((-1 : ℚ) * ((l : ℚ) - 1)⁻¹) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [hprod_neg, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_inv_distrib,
      div_eq_mul_inv]
  have hcancel :
      (P.card : ℚ) * (∏ l ∈ S, (1 - 1 / ((l : ℚ) - 1))) +
        ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
          (((P.filter (fun p => 2 * p ≡ N [MOD ∏ l ∈ T, l])).card : ℚ) -
            (P.card : ℚ) / ((∏ l ∈ T, l).totient : ℚ)) =
      ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
        ((P.filter (fun p => 2 * p ≡ N [MOD ∏ l ∈ T, l])).card : ℚ) := by
    rw [hV, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hcancel]
  have hcrt :
      ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card *
        ((P.filter (fun p => 2 * p ≡ N [MOD ∏ l ∈ T, l])).card : ℚ) =
      ∑ T ∈ S.powerset, ∑ p ∈ P,
        if ∀ l ∈ T, 2 * p ≡ N [MOD l] then (-1 : ℚ) ^ T.card else 0 := by
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTprime : ∀ l ∈ T, l.Prime := fun l hl => hSprime l (Finset.mem_powerset.mp hT hl)
    have hfilt : P.filter (fun p => 2 * p ≡ N [MOD ∏ l ∈ T, l]) =
        P.filter (fun p => ∀ l ∈ T, 2 * p ≡ N [MOD l]) := by
      refine Finset.filter_congr fun p _ => ?_
      exact modEq_prod_primes_iff T hTprime (2 * p) N
    rw [hfilt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  rw [hcrt, Finset.sum_comm]
  have hinner : ∀ p ∈ P,
      (∑ T ∈ S.powerset, if ∀ l ∈ T, 2 * p ≡ N [MOD l] then (-1 : ℚ) ^ T.card else 0) =
      if ∀ l ∈ S, ¬ (2 * p ≡ N [MOD l]) then (1 : ℚ) else 0 := by
    intro p _
    let A : Finset ℕ := S.filter (fun l => 2 * p ≡ N [MOD l])
    have hsub : S.powerset.filter (fun T => ∀ l ∈ T, 2 * p ≡ N [MOD l]) = A.powerset := by
      ext T
      simp [A, Finset.mem_powerset, Finset.subset_iff]
      exact ⟨fun ⟨h1, h2⟩ x hx => ⟨h1 hx, h2 x hx⟩, fun h => ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩⟩
    have hsumA :
        (∑ T ∈ S.powerset, if ∀ l ∈ T, 2 * p ≡ N [MOD l] then (-1 : ℚ) ^ T.card else 0) =
        ∑ T ∈ A.powerset, (-1 : ℚ) ^ T.card := by
      rw [← Finset.sum_filter, hsub]
    rw [hsumA]
    have hpow : ∑ T ∈ A.powerset, (-1 : ℚ) ^ T.card = ∏ _x ∈ A, (1 + (-1 : ℚ)) := by
      rw [prod_one_add_eq_sum_powerset]
      refine Finset.sum_congr rfl fun T _ => by simp
    rw [hpow]
    by_cases hA : A = ∅
    · have hnone : ∀ l ∈ S, ¬ (2 * p ≡ N [MOD l]) := by
        intro l hl hmod
        have : l ∈ A := Finset.mem_filter.mpr ⟨hl, hmod⟩
        rw [hA] at this
        exact Finset.notMem_empty l this
      rw [hA, if_pos hnone]
      simp
    · have hex : ¬ (∀ l ∈ S, ¬ (2 * p ≡ N [MOD l])) := by
        obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr hA
        have hl' := Finset.mem_filter.mp hl
        intro hall
        exact hall l hl'.1 hl'.2
      rw [if_neg hex]
      obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      exact Finset.prod_eq_zero hl (by ring)
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]
