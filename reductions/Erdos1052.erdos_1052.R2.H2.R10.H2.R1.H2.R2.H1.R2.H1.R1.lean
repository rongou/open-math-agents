import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H1_R2_H1_R1

-- Chain deletion follows the telescoping argument of @yuka30240.
lemma telescoping_chain (e j : ℕ) :
    (∏ i ∈ Finset.range (j+1), (1 + (2^i*e+1))) * (2^j*e+1) =
      (2^j*(e+2)) * ∏ i ∈ Finset.range (j+1), (2^i*e+1) := by
  induction j with
  | zero => simp [Nat.add_comm]; omega
  | succ j ih =>
    rw [Finset.prod_range_succ _ (j+1), Finset.prod_range_succ _ (j+1)]
    have step : 1 + (2^(j+1)*e+1) = 2*(2^j*e+1) := by rw [pow_succ]; ring
    rw [step]
    calc
      _ = ((∏ i ∈ Finset.range (j+1), (1+(2^i*e+1))) * (2^j*e+1)) *
            (2*(2^(j+1)*e+1)) := by ac_rfl
      _ = _ := by rw [ih, pow_succ]; ring

lemma chain_strictMono {e : ℕ} (he : 0 < e) :
    StrictMono fun i : ℕ => 2^i*e+1 := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hp : 0 < 2^i*e := Nat.mul_pos (Nat.two_pow_pos _) he
  rw [pow_succ]
  nlinarith only [hp]

/-- Deleting or restoring the chain preserves the balance exactly. -/
lemma remove_chain {u v e j : ℕ} {S : Finset ℕ} (he : 0 < e)
    (hin : ∀ i ≤ j, 2^i*e+1 ∈ S) :
    let C := (Finset.range (j+1)).image fun i : ℕ => 2^i*e+1
    let T := S \ C
    (u * (∏ s ∈ S, (1+s)) = v * ∏ s ∈ S, s) ↔
      (u * ∏ s ∈ T, (1+s)) * (2^j*(e+2)) = (v * ∏ s ∈ T, s) * (2^j*e+1) := by
  classical
  intro C T
  have sub : C ⊆ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact hin i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hprod : (∏ s ∈ C, (1+s)) * (2^j*e+1) = (2^j*(e+2)) * ∏ s ∈ C, s := by
    dsimp only [C]
    simp only [Finset.prod_image (chain_strictMono he).injective.injOn]
    exact telescoping_chain e j
  have hpos : 0 < ∏ s ∈ C, s := by
    apply Finset.prod_pos
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Nat.succ_pos _
  have left_eq : (u * ∏ s ∈ S, (1+s)) * (2^j*e+1) =
      ((u * ∏ s ∈ T, (1+s)) * (2^j*(e+2))) * ∏ s ∈ C, s := by
    rw [← Finset.prod_sdiff (f := fun s : ℕ => 1+s) sub]
    calc
      _ = (u * ∏ s ∈ T, (1+s)) * ((∏ s ∈ C, (1+s)) * (2^j*e+1)) := by ac_rfl
      _ = _ := by rw [hprod]; ac_rfl
  have right_eq : (v * ∏ s ∈ S, s) * (2^j*e+1) =
      ((v * ∏ s ∈ T, s) * (2^j*e+1)) * ∏ s ∈ C, s := by
    rw [← Finset.prod_sdiff (f := fun s : ℕ => s) sub]
    ac_rfl
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [← left_eq, ← right_eq, h]
  · intro h
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (2^j*e))
    rw [left_eq, right_eq, h]


/-- Terminal prime supplied by the core numerator. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ B : ℕ, ∀ (a t j : ℕ) (T : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let x := fun i : ℕ => 2^i*t+1
      5 ≤ a → 0 < t → 15 ∣ t → 4 ≤ T.card+j+1 →
      (∀ p ∈ T, p ∈ Finset.Icc 3 u ∧ p.Prime ∧ ¬p ∣ b) →
      (∀ i ≤ j, x i ∈ Finset.Icc 3 u ∧ (x i).Prime ∧ ¬x i ∣ b ∧ x i ∉ T) →
      (u * ∏ p ∈ T, (1+p)) * (2^j*(t+2)) = (2*b * ∏ p ∈ T, p) * x j →
      x j ∣ u → j ≤ B

/-- External supplier with multiplier strictly greater than two. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ B : ℕ, ∀ (a t j : ℕ) (T : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let x := fun i : ℕ => 2^i*t+1
      5 ≤ a → 0 < t → 15 ∣ t → 4 ≤ T.card+j+1 →
      (∀ p ∈ T, p ∈ Finset.Icc 3 u ∧ p.Prime ∧ ¬p ∣ b) →
      (∀ i ≤ j, x i ∈ Finset.Icc 3 u ∧ (x i).Prime ∧ ¬x i ∣ b ∧ x i ∉ T) →
      (u * ∏ p ∈ T, (1+p)) * (2^j*(t+2)) = (2*b * ∏ p ∈ T, p) * x j →
      (∃ w ∈ T, x j ∣ 1+w ∧ 2*x j < 1+w) → j ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H1_R2.H1 := by
  classical
  intro h₁ h₂ c hc hf he
  obtain ⟨A, ha⟩ := h₁ c hc hf he
  obtain ⟨B, hb⟩ := h₂ c hc hf he
  refine ⟨max A B + 1, ?_⟩
  intro a S b u h5 h4 hsub hp hbal t ht
  let x := fun i : ℕ => 2^i*t+1
  change ∃ i ≤ _, 1+2^i*t ∉ S
  by_cases hz : x 0 ∈ S
  · have tpos : 0 < t := by
      have := (Finset.mem_Icc.mp (hsub hz)).1
      simpa [x] using (show 0 < t by simp [x] at this; omega)
    have miss : ∃ i, x i ∉ S := by
      refine ⟨u+1, fun hin => ?_⟩
      have h := (Finset.mem_Icc.mp (hsub hin)).2
      have hl := Nat.lt_two_pow_self (n := u+1)
      change 2^(u+1)*t+1 ≤ u at h
      nlinarith only [h, hl, Nat.mul_le_mul_left (2^(u+1)) tpos]
    let j := Nat.find miss - 1
    have succj : j+1 = Nat.find miss := by
      have hn := Nat.find_spec miss
      have hne : Nat.find miss ≠ 0 := fun h => hn (h ▸ hz)
      dsimp [j]; omega
    have inside (i : ℕ) (hi : i ≤ j) : x i ∈ S :=
      not_not.mp (Nat.find_min miss (m := i) (by omega))
    have outside : x (j+1) ∉ S := succj ▸ Nat.find_spec miss
    let C := (Finset.range (j+1)).image x
    let T := S \ C
    have sub : C ⊆ S := by
      intro p h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact inside i (by simpa using Finset.mem_range.mp hi)
    have cardC : C.card = j+1 := by
      simp [C, Finset.card_image_of_injective _ (chain_strictMono tpos).injective, x]
    have count := Finset.card_sdiff_add_card_eq_card sub
    change T.card+C.card = S.card at count
    have card : 4 ≤ T.card+j+1 := by omega
    have good (p : ℕ) (h : p ∈ T) := And.intro (hsub (Finset.mem_sdiff.mp h).1) (hp p (Finset.mem_sdiff.mp h).1)
    have run (i : ℕ) (hi : i ≤ j) :
        x i ∈ Finset.Icc 3 u ∧ (x i).Prime ∧ ¬x i ∣ b ∧ x i ∉ T := by
      have ih := inside i hi
      exact ⟨hsub ih,(hp _ ih).1,(hp _ ih).2,fun h => (Finset.mem_sdiff.mp h).2
        (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)⟩
    have eqn := (remove_chain (u := u) (v := 2*b) tpos inside).mp hbal
    have jp := (run j le_rfl).2.1
    have jd : x j ∣ (u * ∏ p ∈ T, (1+p)) * (2^j*(t+2)) := by
      rw [eqn]; exact dvd_mul_left _ _
    have limited : j ≤ max A B := by
      by_cases core : x j ∣ u
      · exact (ha a t j T h5 tpos ht card good run eqn core).trans (le_max_left _ _)
      · by_cases zero : j = 0
        · omega
        · have tlarge : 15 ≤ t := Nat.le_of_dvd tpos ht
          have power : 2 ≤ 2^j := by
            exact le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
          have larger : t+2 < x j := by dsimp [x]; nlinarith [Nat.mul_le_mul_right t power]
          have not2 : ¬ x j ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
          have nott : ¬ x j ∣ t+2 := fun h => by have := Nat.le_of_dvd (by omega : 0<t+2) h; omega
          have pd := (jp.dvd_mul.mp ((jp.dvd_mul.mp jd).resolve_right
            (fun h => (jp.dvd_mul.mp h).elim (fun h' => not2 (jp.dvd_of_dvd_pow h')) nott))).resolve_left core
          obtain ⟨w,hw,hd⟩ := (Prime.dvd_finsetProd_iff jp.prime _).mp pd
          have wprime := (good w hw).2.1
          have w3 := (Finset.mem_Icc.mp (good w hw).1).1
          have oddw := wprime.odd_of_ne_two (by omega)
          have oddx := jp.odd_of_ne_two (by omega)
          obtain ⟨k,hk⟩ := hd
          have evenk : Even k := by
            by_contra hn
            have ho := oddx.mul (Nat.not_even_iff_odd.mp hn)
            rw [← hk] at ho
            obtain ⟨m,hm⟩ := oddw
            obtain ⟨n,hn'⟩ := ho
            omega
          have k2 : k ≠ 2 := by
            intro h
            have step : x (j+1) = w := by dsimp [x] at hk ⊢; rw [pow_succ]; subst k; nlinarith
            exact outside (step ▸ (Finset.mem_sdiff.mp hw).1)
          obtain ⟨m,hm⟩ := evenk
          have kpos : 0 < k := by by_contra! H; simp [show k = 0 by omega] at hk
          have kgt : 2 < k := by omega
          have gt : 2*x j < 1+w := by nlinarith [Nat.mul_lt_mul_of_pos_left kgt jp.pos]
          exact (hb a t j T h5 tpos ht card good run eqn ⟨w,hw,⟨k,hk⟩,gt⟩).trans (le_max_right _ _)
    exact ⟨j+1,by omega,by simpa [x,Nat.add_comm] using outside⟩
  · exact ⟨0,by omega,by simpa [x,Nat.add_comm] using hz⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H1_R2_H1_R1
