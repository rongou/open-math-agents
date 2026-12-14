import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1_H1_R2
import Mathlib

open Finset

namespace E1Cap

theorem digitCount2 (p k : ℕ) (hp : 0 < p) (d : ℕ) (S : Finset ℕ)
    (hs : ∀ x ∈ S, x < p ^ (d + 1) ∧ x % p ≤ k ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ d + 1 → 2 * (x % p ^ j) < p ^ j) :
    S.card ≤ (k + 1) * ((p + 1) / 2) ^ d := by
  classical
  induction d generalizing S with
  | zero =>
    simp only [pow_zero, mul_one]
    apply (card_le_card (t := range (k + 1)) ?_).trans_eq (card_range _)
    intro x hx
    obtain ⟨hlt, hlo, _⟩ := hs x hx
    simp only [zero_add, pow_one] at hlt
    rw [Nat.mod_eq_of_lt hlt] at hlo
    exact mem_range.mpr (by omega)
  | succ d ih =>
    let q := p ^ (d + 1)
    have hq : 0 < q := pow_pos hp _
    let R := S.image fun x => x % q
    have hnest (x j : ℕ) (hj : j ≤ d + 1) :
        x % q % p ^ j = x % p ^ j :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)
    have hR := ih R (by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
      refine ⟨Nat.mod_lt _ hq, ?_, ?_⟩
      · have h := hnest x 1 (by omega)
        simp only [pow_one] at h
        rw [h]
        exact (hs x hx).2.1
      · intro j hj hj'
        rw [hnest x j hj']
        exact (hs x hx).2.2 j hj (by omega))
    have hc := card_le_card_of_injOn (s := S) (t := R ×ˢ range ((p + 1) / 2))
      (fun x => (x % q, x / q)) (by
        intro x hx
        refine mem_product.mpr ⟨mem_image_of_mem _ hx, mem_range.mpr ?_⟩
        obtain ⟨hlt, _, hall⟩ := hs x hx
        have h := hall _ (by omega) le_rfl
        rw [Nat.mod_eq_of_lt hlt, pow_succ p (d + 1)] at h
        change 2 * x < q * p at h
        have hle := Nat.div_mul_le_self x q
        show x / q < (p + 1) / 2
        by_contra hn
        have hh : p ≤ 2 * (x / q) := by omega
        have h5 := Nat.mul_le_mul_right q hh
        have e : 2 * (x / q) * q = 2 * (x / q * q) := by ring
        rw [e, Nat.mul_comm p q] at h5
        omega) (by
          intro x hx y hy he
          have ha := congrArg Prod.fst he
          have hb := congrArg Prod.snd he
          dsimp at ha hb
          calc
            x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
            _ = y := by rw [ha, hb, Nat.div_add_mod])
    rw [card_product, card_range] at hc
    rw [pow_succ, ← mul_assoc]
    exact hc.trans (Nat.mul_le_mul_right _ hR)

theorem perp (A k T r p : ℕ) (hA : k + 1 < A) (hp3 : 3 ≤ p) (hkp : k < p)
    (hcop : Nat.Coprime A p) (hT : p ^ (2 * r + 1) ≤ T) (G : Finset ℕ)
    (hG : ∀ u ∈ G, u < T ∧ ∃ i ≤ k, p ∣ A * (u + 1) - 1 - i ∧
      ∀ j : ℕ, 1 ≤ j → 2 * ((A * (u + 1) - 1) % p ^ j) < p ^ j) :
    2 ^ r * G.card * p ≤ 2 * (k + 1) * T := by
  classical
  let q := p ^ (2 * r + 1)
  let n := fun u : ℕ => A * (u + 1) - 1
  let R := G.image fun u => n u % q
  have hq : 0 < q := pow_pos (by omega) _
  have hR := digitCount2 p k (by omega) (2 * r) R (by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨_, i, hik, hdvd, hall⟩ := hG u hu
    refine ⟨Nat.mod_lt _ hq, ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : 2 * r + 1 ≠ 0))]
      obtain ⟨c, hc⟩ := hdvd
      have hAu : A ≤ A * (u + 1) := Nat.le_mul_of_pos_right A (Nat.succ_pos u)
      have heq : n u = i + p * c := by
        show A * (u + 1) - 1 = i + p * c
        omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show i < p by omega)]
      exact hik
    · intro j hj2 hjd
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hjd)]
      exact hall j (by omega))
  have hcount := card_le_card_of_injOn (s := G) (t := range (T / q + 1) ×ˢ R)
    (fun u => (u / q, n u % q)) (by
      intro u hu
      have hlt := (hG u hu).1
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right hlt.le)), mem_image_of_mem _ hu⟩) (by
      intro x hx y hy he
      have ha := congrArg Prod.fst he
      have hb : n x ≡ n y [MOD q] := congrArg Prod.snd he
      have addBack (t : ℕ) : n t + 1 = A * (t + 1) := by
        exact Nat.sub_add_cancel (Nat.mul_pos (by omega) (Nat.succ_pos t))
      have hh := hb.add_right 1
      rw [addBack, addBack] at hh
      have hm := (Nat.ModEq.cancel_left_of_coprime (hcop.symm.pow_left (2 * r + 1)) hh).add_right_cancel' 1
      change x % q = y % q at hm
      change x / q = y / q at ha
      calc
        x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
        _ = y := by rw [ha, hm, Nat.div_add_mod])
  rw [card_product, card_range] at hcount
  have hGc : G.card ≤ (T / q + 1) * ((k + 1) * ((p + 1) / 2) ^ (2 * r)) :=
    hcount.trans (Nat.mul_le_mul_left _ hR)
  have hblocks : (T / q + 1) * q ≤ 2 * T := by
    have := Nat.div_mul_le_self T q
    change q ≤ T at hT
    rw [add_mul, one_mul]
    omega
  have h2h : 2 * ((p + 1) / 2) ≤ p + 1 := by omega
  have e1 : (2 * ((p + 1) / 2)) * (2 * ((p + 1) / 2)) ≤ (p + 1) * (p + 1) :=
    Nat.mul_le_mul h2h h2h
  have e2 : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
  have hsq : 2 * ((p + 1) / 2) ^ 2 ≤ p ^ 2 := by nlinarith [e1, e2, hp3]
  have hpow : (2 * ((p + 1) / 2) ^ 2) ^ r ≤ (p ^ 2) ^ r := Nat.pow_le_pow_left hsq r
  have e3 : 2 ^ r * ((p + 1) / 2) ^ (2 * r) = (2 * ((p + 1) / 2) ^ 2) ^ r := by
    rw [mul_pow, pow_mul]
  have e4 : (p ^ 2) ^ r * p = p ^ (2 * r + 1) := by
    rw [← pow_mul, ← pow_succ]
  have hkey : 2 ^ r * ((p + 1) / 2) ^ (2 * r) * p ≤ p ^ (2 * r + 1) := by
    rw [e3, ← e4]
    exact Nat.mul_le_mul_right p hpow
  have hkey' : 2 ^ r * ((p + 1) / 2) ^ (2 * r) * p ≤ q := hkey
  calc 2 ^ r * G.card * p
      ≤ 2 ^ r * ((T / q + 1) * ((k + 1) * ((p + 1) / 2) ^ (2 * r))) * p :=
        Nat.mul_le_mul_right p (Nat.mul_le_mul_left _ hGc)
    _ = (k + 1) * (T / q + 1) * (2 ^ r * ((p + 1) / 2) ^ (2 * r) * p) := by ring
    _ ≤ (k + 1) * (T / q + 1) * q := Nat.mul_le_mul_left _ hkey'
    _ = (k + 1) * ((T / q + 1) * q) := by ring
    _ ≤ (k + 1) * (2 * T) := Nat.mul_le_mul_left _ hblocks
    _ = 2 * (k + 1) * T := by ring

theorem dyadic (X : ℕ) : ∀ L : ℕ, ∑ p ∈ Finset.Ico 2 (2 ^ L), X / p ≤ X * L := by
  intro L
  induction L with
  | zero =>
    have h0 : Finset.Ico 2 (2 ^ 0) = ∅ := Finset.Ico_eq_empty_of_le (by norm_num)
    rw [h0, Finset.sum_empty]
    exact Nat.zero_le _
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL
      have h0 : Finset.Ico 2 (2 ^ (0 + 1)) = ∅ := Finset.Ico_eq_empty_of_le (by norm_num)
      rw [h0, Finset.sum_empty]
      exact Nat.zero_le _
    · have h2 : 2 ≤ 2 ^ L := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
      have h3 : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [← Finset.sum_Ico_consecutive _ h2 h3]
      have hcardI : (Finset.Ico (2 ^ L) (2 ^ (L + 1))).card = 2 ^ L := by
        rw [Nat.card_Ico, pow_succ]
        omega
      have hblock : ∑ p ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), X / p ≤ X := by
        calc ∑ p ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), X / p
            ≤ ∑ p ∈ Finset.Ico (2 ^ L) (2 ^ (L + 1)), X / 2 ^ L :=
              Finset.sum_le_sum (fun p hp =>
                Nat.div_le_div_left (Finset.mem_Ico.mp hp).1 (by positivity))
          _ = 2 ^ L * (X / 2 ^ L) := by
              rw [Finset.sum_const, hcardI, smul_eq_mul]
          _ ≤ X := Nat.mul_div_le X (2 ^ L)
      rw [mul_add, mul_one]
      omega

end E1Cap

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1_H1_R2.H1 := by
  classical
  intro A k T r L hA hTL E hEsub hE
  let P := (Finset.Icc 3 T).filter (fun p => k < p ∧ Nat.Coprime A p ∧ p ^ (2 * r + 1) ≤ T)
  let G := fun p : ℕ => (Finset.range T).filter (fun u => ∃ i ≤ k, p ∣ A * (u + 1) - 1 - i ∧
    ∀ j : ℕ, 1 ≤ j → 2 * ((A * (u + 1) - 1) % p ^ j) < p ^ j)
  have hsub : E ⊆ P.biUnion G := by
    intro u hu
    obtain ⟨p, i, hik, hp3, hkp, hcop, hpT, hdvd, hall⟩ := hE u hu
    rw [Finset.mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · have hpp : p ≤ p ^ (2 * r + 1) := le_self_pow (by omega) (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, by omega⟩, hkp, hcop, hpT⟩
    · exact Finset.mem_filter.mpr ⟨hEsub hu, i, hik, hdvd, hall⟩
  have hperp : ∀ p ∈ P, 2 ^ r * (G p).card ≤ 2 * (k + 1) * T / p := by
    intro p hp
    obtain ⟨hpI, hkp, hcop, hpT⟩ := Finset.mem_filter.mp hp
    have hp3 := (Finset.mem_Icc.mp hpI).1
    rw [Nat.le_div_iff_mul_le (show 0 < p by omega)]
    exact E1Cap.perp A k T r p hA hp3 hkp hcop hpT (G p) (fun u hu => by
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
      exact ⟨Finset.mem_range.mp hu1, hu2⟩)
  have hPsub : P ⊆ Finset.Ico 2 (2 ^ L) := by
    intro p hp
    have hpI := (Finset.mem_filter.mp hp).1
    have h1 := Finset.mem_Icc.mp hpI
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hdy := E1Cap.dyadic (2 * (k + 1) * T) L
  calc 2 ^ r * E.card ≤ 2 ^ r * (P.biUnion G).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ 2 ^ r * ∑ p ∈ P, (G p).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ p ∈ P, 2 ^ r * (G p).card := by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ P, 2 * (k + 1) * T / p := Finset.sum_le_sum hperp
    _ ≤ ∑ p ∈ Finset.Ico 2 (2 ^ L), 2 * (k + 1) * T / p := Finset.sum_le_sum_of_subset hPsub
    _ ≤ 2 * (k + 1) * T * L := hdy
    _ = 2 * (k + 1) * L * T := by ring
