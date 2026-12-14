import OMAReductions.R_erdos_404_R1_H1_R1

/-!
One level `[a, (j + 1) p)` with `j p ≤ a ≤ j p + 1` and `p ∤ j + 1` covers.

* Every `i!` with `a ≤ i < (j + 1) p` has the same `p`-adic valuation `v = v_p(a!)`, since no
  factor in `(j p, (j + 1) p)` is a multiple of `p`; its unit part `i! / p ^ v` is nonzero mod `p`.
* `v_p(((j + 1) p)!) = v + 1`, because `v_p((j + 1) p) = 1`.
* The window has at least `p - 1` indices, and by Cauchy–Davenport the subset sums of `p - 1`
  nonzero residues fill `ZMod p`, so a subset hits `y` mod `p`; multiplying by `p ^ v` gives the
  required divisibility by `p ^ (v + 1)`.
-/

open scoped Pointwise

/-- Subset sums of nonzero residues: by Cauchy–Davenport each new nonzero summand enlarges the
set of subset sums by at least one element, until it is all of `ZMod p`. -/
private lemma subset_sums_card (p : ℕ) (hp : p.Prime) (w : ℕ → ZMod p) :
    ∀ T : Finset ℕ, (∀ i ∈ T, w i ≠ 0) →
      min p (T.card + 1) ≤ (T.powerset.image (fun S => ∑ i ∈ S, w i)).card := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert x T hx ih =>
    intro hw
    have ih' := ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
    set R := T.powerset.image (fun S => ∑ i ∈ S, w i) with hR
    have hwx : w x ≠ 0 := hw x (Finset.mem_insert_self x T)
    have hRne : R.Nonempty :=
      ⟨0, Finset.mem_image.2 ⟨∅, Finset.empty_mem_powerset T, by simp⟩⟩
    have htne : ({0, w x} : Finset (ZMod p)).Nonempty := ⟨0, by simp⟩
    have hcard2 : ({0, w x} : Finset (ZMod p)).card = 2 := Finset.card_pair (Ne.symm hwx)
    have hsub : R + {0, w x} ⊆ (insert x T).powerset.image (fun S => ∑ i ∈ S, w i) := by
      intro z hz
      obtain ⟨r, hr, b, hb, rfl⟩ := Finset.mem_add.1 hz
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hr
      have hST : S ⊆ T := Finset.mem_powerset.1 hS
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Finset.mem_image.2
          ⟨S, Finset.mem_powerset.2 (hST.trans (Finset.subset_insert x T)), by simp⟩
      · rw [Finset.mem_singleton] at hb
        subst hb
        have hxS : x ∉ S := fun h => hx (hST h)
        refine Finset.mem_image.2
          ⟨insert x S, Finset.mem_powerset.2 (Finset.insert_subset_insert x hST), ?_⟩
        rw [Finset.sum_insert hxS, add_comm]
    have hcd := ZMod.cauchy_davenport hp hRne htne
    rw [hcard2] at hcd
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx]
    omega

/-- No multiple of `p` lies strictly between `j p` and `(j + 1) p`. -/
private lemma not_dvd_of_between {p j n : ℕ} (hlo : j * p < n) (hhi : n < (j + 1) * p) :
    ¬ p ∣ n := by
  rintro ⟨t, rfl⟩
  rw [Nat.mul_comm p t] at hlo hhi
  have h1 := Nat.lt_of_mul_lt_mul_right hlo
  have h2 := Nat.lt_of_mul_lt_mul_right hhi
  omega

/-- The valuation of `i!` is constant on the window `[a, (j + 1) p)`. -/
private lemma val_const {p j a : ℕ} (hp : p.Prime) (h1 : j * p ≤ a) :
    ∀ i, a ≤ i → i < (j + 1) * p →
      padicValNat p i.factorial = padicValNat p a.factorial := by
  haveI := Fact.mk hp
  intro i hai
  induction i, hai using Nat.le_induction with
  | base => intro _; rfl
  | succ i hai ih =>
    intro hib
    have hnd : ¬ p ∣ i + 1 := not_dvd_of_between (by omega) hib
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero i),
      padicValNat.eq_zero_of_not_dvd hnd, zero_add]
    exact ih (by omega)

/-- The valuation rises by exactly one at the top of the window. -/
private lemma val_top {p j a : ℕ} (hp : p.Prime) (h1 : j * p ≤ a) (h2 : a ≤ j * p + 1)
    (hj : ¬ p ∣ j + 1) :
    padicValNat p ((j + 1) * p).factorial = padicValNat p a.factorial + 1 := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have hjp : (j + 1) * p = j * p + p := by ring
  obtain ⟨c, hc⟩ : ∃ c, (j + 1) * p = c + 1 := ⟨(j + 1) * p - 1, by omega⟩
  have hac : a ≤ c := by omega
  have hcb : c < (j + 1) * p := by omega
  have hvc := val_const hp h1 c hac hcb
  rw [hc, Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero c), hvc, ← hc,
    padicValNat.mul (by omega) hp.ne_zero, padicValNat.eq_zero_of_not_dvd hj, padicValNat_self]
  omega

theorem OMA.solution : OMA.R_erdos_404_R1_H1_R1.H2 := by
  intro p j a hp h1 h2 hj y
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have hval : ∀ i ∈ Finset.Ico a ((j + 1) * p),
      padicValNat p i.factorial = padicValNat p a.factorial := by
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    exact val_const hp h1 i hi'.1 hi'.2
  have htop := val_top hp h1 h2 hj
  generalize hv : padicValNat p a.factorial = v at hval htop ⊢
  rw [htop]
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℕ, ∀ i, q i = i.factorial / p ^ v := ⟨_, fun _ => rfl⟩
  have hfac : ∀ i ∈ Finset.Ico a ((j + 1) * p), i.factorial = p ^ v * q i := by
    intro i hi
    have hdvd : p ^ v ∣ i.factorial := by
      rw [← hval i hi]
      exact pow_padicValNat_dvd
    rw [hq i]
    exact (Nat.mul_div_cancel' hdvd).symm
  have hw : ∀ i ∈ Finset.Ico a ((j + 1) * p), ((q i : ℕ) : ZMod p) ≠ 0 := by
    intro i hi h0
    have hpd : p ∣ q i := (ZMod.natCast_eq_zero_iff _ _).1 h0
    have hpow : p ^ (v + 1) ∣ i.factorial := by
      rw [hfac i hi, pow_succ]
      exact Nat.mul_dvd_mul_left _ hpd
    rw [← hval i hi] at hpow
    exact pow_succ_padicValNat_not_dvd (Nat.factorial_ne_zero i) hpow
  have hcardT : p - 1 ≤ (Finset.Ico a ((j + 1) * p)).card := by
    rw [Nat.card_Ico]
    have hjp : (j + 1) * p = j * p + p := by ring
    omega
  have hcov := subset_sums_card p hp (fun i => ((q i : ℕ) : ZMod p))
    (Finset.Ico a ((j + 1) * p)) hw
  have hfull : (Finset.Ico a ((j + 1) * p)).powerset.image
      (fun S => ∑ i ∈ S, ((q i : ℕ) : ZMod p)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    apply le_antisymm (Finset.card_le_univ _)
    rw [ZMod.card]
    omega
  have hy : (y : ZMod p) ∈ (Finset.Ico a ((j + 1) * p)).powerset.image
      (fun S => ∑ i ∈ S, ((q i : ℕ) : ZMod p)) := by
    rw [hfull]
    exact Finset.mem_univ _
  obtain ⟨S, hS, hsum⟩ := Finset.mem_image.1 hy
  have hST : S ⊆ Finset.Ico a ((j + 1) * p) := Finset.mem_powerset.1 hS
  refine ⟨S, hST, ?_⟩
  have hsumfac : (∑ i ∈ S, (i.factorial : ℤ)) = (p : ℤ) ^ v * ∑ i ∈ S, ((q i : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have h := hfac i (hST hi)
    exact_mod_cast h
  rw [hsumfac, ← mul_sub, pow_succ]
  apply mul_dvd_mul_left
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
  push_cast
  rw [sub_eq_zero]
  exact hsum
