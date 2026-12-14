import OMAStatements.S_mo_387337
import Mathlib

open OMA.S_mo_387337

namespace OMA.P_mo_387337

lemma ch (n k : Nat) : chooseNat n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k with
    | zero => rfl
    | succ k => simp [chooseNat, Nat.choose_succ_succ, ih]

lemma pb {r : Nat} (a b : Fin r → Nat) :
    prodBinom r a b = ∏ i, (a i + b i).choose (a i) := by
  induction r with
  | zero => simp [prodBinom]
  | succ r ih => rw [prodBinom, ih, Fin.prod_univ_castSucc]; simp [ch, Fin.last]

lemma zm {r : Nat} (a : Fin r → Nat) :
    isZeroMulti r a = true ↔ ∀ i, a i = 0 := by
  induction r with
  | zero => simp [isZeroMulti]
  | succ r ih =>
    rw [isZeroMulti, Bool.and_eq_true, ih, Fin.forall_iff_castSucc]
    simp [Fin.last, and_comm]

lemma zf {r : Nat} (a : Fin r → Nat) : isZeroMulti r a = true ↔ a = fun _ => 0 := by
  rw [zm, funext_iff]

lemma prime_part (p r : Nat) (hp : IsPrimeNat p)
    (f : (Fin r → Nat) → Nat) (hr : ∀ e, f e < p) :
    IsPrimitive p r f ↔ ∀ e, f e ≠ 0 → IsPurePrimePower p r e := by
  classical
  have hp2 := hp.1
  have hp' : Nat.Prime p := Nat.prime_iff.mpr ⟨by omega, by simp; omega, hp.2⟩
  letI : Fact p.Prime := ⟨hp'⟩
  constructor
  · intro h
    have hz : f (fun _ => 0) = 0 := by
      have hh := h (fun _ => 0) (fun _ => 0)
      have zz : isZeroMulti r (fun _ => 0) = true := (zm _).2 (by simp)
      simp [deltaCoeff, sumCoeff, zz, pb] at hh
      have hm : Nat.ModEq p (f (fun _ => 0) + 0) (f (fun _ => 0) + f (fun _ => 0)) := by
        simpa [Nat.ModEq] using hh
      have hc := Nat.ModEq.add_left_cancel' (f (fun _ => 0)) hm
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (hr _)] using hc.symm
    intro e he
    have hex : ∃ i, e i ≠ 0 := by
      by_contra! hh
      exact he (by rw [show e = (fun _ => 0) by funext i; exact hh i]; exact hz)
    obtain ⟨i, hi⟩ := hex
    have cross (a b : Fin r → Nat) (hab : (fun j => a j + b j) = e)
        (ha : a ≠ fun _ => 0) (hb : b ≠ fun _ => 0) :
        p ∣ prodBinom r a b := by
      have hh := h a b
      have za : isZeroMulti r a = false := Bool.eq_false_iff.mpr (mt (zf a).mp ha)
      have zb : isZeroMulti r b = false := Bool.eq_false_iff.mpr (mt (zf b).mp hb)
      simp [deltaCoeff, sumCoeff, za, zb, hab] at hh
      exact (hp.2 _ _ (Nat.dvd_of_mod_eq_zero hh)).resolve_left
        (fun hd => he (by have := Nat.mod_eq_zero_of_dvd hd; rwa [Nat.mod_eq_of_lt (hr e)] at this))
    have split_at (t : Nat) (ht : t ≤ e i) (ht0 : t ≠ 0)
        (hb : (fun j => e j - (if j = i then t else 0)) ≠ fun _ => 0) :
        p ∣ (e i).choose t := by
      let a : Fin r → Nat := fun j => if j = i then t else 0
      let b : Fin r → Nat := fun j => e j - a j
      have hab : (fun j => a j + b j) = e := by
        funext j
        by_cases hj : j = i <;> simp [a, b, hj] <;> omega
      have ha : a ≠ fun _ => 0 := by
        intro h0
        exact ht0 (by simpa [a] using congrFun h0 i)
      have hd := cross a b hab ha hb
      rw [pb] at hd
      have hh (j : Fin r) := congrFun hab j
      simp_rw [hh] at hd
      rw [Finset.prod_eq_single i] at hd
      · simpa [a] using hd
      · intro j _ hj
        simp [a, hj]
      · simp
    have hj (j : Fin r) (hji : j ≠ i) : e j = 0 := by
      by_contra hj0
      have hd := split_at (e i) le_rfl hi (by
        intro h0
        exact hj0 (by simpa [hji] using congrFun h0 j))
      simpa [Nat.choose_self, hp'.not_dvd_one] using hd
    refine ⟨i, multiplicity p (e i), ?_, hj⟩
    apply Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (Nat.pos_of_ne_zero hi)
    intro t ht
    simp only [Finset.mem_Icc] at ht
    have hd := split_at t (by omega) (by omega) (by
      intro h0
      have hh := congrFun h0 i
      simp at hh
      omega)
    simpa [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd]
  · intro h a b
    by_cases ha : a = fun _ => 0
    · subst a
      by_cases hb : b = fun _ => 0
      · subst b
        have hz : f (fun _ => 0) = 0 := by
          by_contra hn
          obtain ⟨i,k,hk,_⟩ := h _ hn
          have := pow_pos hp'.pos k
          simp at hk
          omega
        have zz : isZeroMulti r (fun _ => 0) = true := (zm _).2 (by simp)
        simp [deltaCoeff, sumCoeff, pb, zz, hz]
      · simp [deltaCoeff, sumCoeff, pb, (zf _).2 rfl, Bool.eq_false_iff.mpr (mt (zf b).mp hb)]
    · by_cases hb : b = fun _ => 0
      · subst b
        simp [deltaCoeff, sumCoeff, pb, (zf _).2 rfl, Bool.eq_false_iff.mpr (mt (zf a).mp ha)]
      · simp [deltaCoeff, sumCoeff, Bool.eq_false_iff.mpr (mt (zf a).mp ha),
          Bool.eq_false_iff.mpr (mt (zf b).mp hb)]
        by_cases he : f (fun j => a j + b j) = 0
        · simp [he]
        · obtain ⟨i,k,hk,hj⟩ := h _ he
          have h0 (j : Fin r) (hne : j ≠ i) : a j = 0 ∧ b j = 0 := by
            have := hj j hne
            simp only at this
            omega
          have hai : a i ≠ 0 := by
            intro hh
            apply ha
            funext j
            by_cases hj : j = i
            · simpa [hj] using hh
            · exact (h0 j hj).1
          have hbi : b i ≠ 0 := by
            intro hh
            apply hb
            funext j
            by_cases hj : j = i
            · simpa [hj] using hh
            · exact (h0 j hj).2
          have hd : p ∣ (a i + b i).choose (a i) := by
            simp only at hk
            rw [hk]
            exact hp'.dvd_choose_pow hai (by omega)
          rw [← Nat.dvd_iff_mod_eq_zero, pb]
          exact dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem (fun j => (a j + b j).choose (a j)) (Finset.mem_univ i))) _

lemma step (m : Nat) (hm : 1 ≤ m) (I : List Nat)
    (ha : Admissible I) (he : excess I ≤ m) :
    Admissible ((m + seqDeg I) :: I) ∧ excess ((m + seqDeg I) :: I) ≤ m := by
  constructor
  · cases I with
    | nil => simpa [Admissible, seqDeg] using hm
    | cons a l =>
      simp only [Admissible]
      exact ⟨by simp [excess, seqDeg] at he ⊢; omega, ha⟩
  · simp [excess, seqDeg]; omega

end OMA.P_mo_387337

open OMA.P_mo_387337

theorem OMA.solution : type_of% @OMA.S_mo_387337.main := by
  refine ⟨prime_part, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro m hm I ha he k
    suffices H : Admissible (iterSqFrob m I k) ∧
        excess (iterSqFrob m I k) ≤ m ∧
        m + seqDeg (iterSqFrob m I k) = (m + seqDeg I) * 2 ^ k from ⟨H.1,H.2.2⟩
    induction k with
    | zero => exact ⟨ha, by simpa [iterSqFrob] using he.le, by simp [iterSqFrob]⟩
    | succ k ih =>
      obtain ⟨h1,h2⟩ := step m hm _ ih.1 ih.2.1
      refine ⟨h1,h2,?_⟩
      simp only [iterSqFrob, seqDeg, pow_succ, ← mul_assoc]
      omega
  · intro I _
    cases I <;> simp [excess, seqDeg] <;> omega
  · intro k terms h I
    have ex (J : List Nat) : excess J ≤ seqDeg J := by
      cases J <;> simp [excess, seqDeg] <;> omega
    have hfull : unstableRestrict (k+1) terms = terms := by
      apply List.filter_eq_self.mpr
      intro J hJ
      have := ex J
      have := (h J hJ).2
      simp
      omega
    rw [hfull]
  · intros
    exact mul_add _ _ _
  · rintro ⟨ψ,h0,h⟩
    specialize h (-1)
    norm_num [adamsPsi2] at h0 h
    omega
  · rintro ⟨θ,h0,h1⟩
    norm_num [adamsPsi2] at h0 h1
    omega
