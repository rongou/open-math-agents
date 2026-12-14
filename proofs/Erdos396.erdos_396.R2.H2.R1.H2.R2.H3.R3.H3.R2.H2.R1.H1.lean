import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R2_H2_R1
import Mathlib

open Finset

namespace E1DigitBox

theorem digit_of_mod (x p j e : ℕ) (hje : j + 1 < e) :
    (x % p ^ e) / p / p ^ j % p = x / p / p ^ j % p := by
  have hA : ∀ y : ℕ, y / p / p ^ j = y / p ^ (j + 1) := by
    intro y
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
  rw [hA, hA]
  have he : p ^ e = p ^ (j + 1) * p ^ (e - (j + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : e - (j + 1) ≠ 0))]

theorem digitCount (p : ℕ) (hp : 0 < p) (d : ℕ) (S : Finset ℕ)
    (hs : ∀ x ∈ S, x < p ^ (d + 1) ∧ x % p = 0 ∧
      ∀ j < d, 2 * (x / p / p ^ j % p) < p) :
    S.card ≤ ((p + 1) / 2) ^ d := by
  classical
  induction d generalizing S with
  | zero =>
    simp only [pow_zero]
    apply (card_le_card (t := range 1) ?_).trans_eq (card_range _)
    intro x hx
    obtain ⟨hlt, hz, _⟩ := hs x hx
    simp only [zero_add, pow_one] at hlt
    rw [Nat.mod_eq_of_lt hlt] at hz
    exact mem_range.mpr (by omega)
  | succ d ih =>
    let q := p ^ (d + 1)
    have hq : 0 < q := pow_pos hp _
    let R := S.image fun x => x % q
    have hR := ih R (by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
      obtain ⟨_, hz, hall⟩ := hs x hx
      refine ⟨Nat.mod_lt _ hq, ?_, ?_⟩
      · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : d + 1 ≠ 0))]
        exact hz
      · intro j hj
        rw [show x % q / p / p ^ j % p = x / p / p ^ j % p from
          digit_of_mod x p j (d + 1) (by omega)]
        exact hall j (by omega))
    have hc := card_le_card_of_injOn (s := S) (t := R ×ˢ range ((p + 1) / 2))
      (fun x => (x % q, x / q)) (by
        intro x hx
        refine mem_product.mpr ⟨mem_image_of_mem _ hx, mem_range.mpr ?_⟩
        obtain ⟨hlt, _, hall⟩ := hs x hx
        have h := hall d (by omega)
        have hdiv : x / p / p ^ d = x / p ^ (d + 1) := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ']
        have hxq : x / p ^ (d + 1) < p := by
          rw [Nat.div_lt_iff_lt_mul (pow_pos hp _), ← pow_succ']
          exact hlt
        rw [hdiv, Nat.mod_eq_of_lt hxq] at h
        show x / p ^ (d + 1) < (p + 1) / 2
        omega) (by
          intro x hx y hy he
          have ha := congrArg Prod.fst he
          have hb := congrArg Prod.snd he
          dsimp at ha hb
          calc
            x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
            _ = y := by rw [ha, hb, Nat.div_add_mod])
    rw [card_product, card_range] at hc
    rw [pow_succ]
    exact hc.trans (Nat.mul_le_mul_right _ hR)

end E1DigitBox

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R2_H2_R1.H1 := by
  classical
  intro M T i p d hi hp hcop hT F
  let q := p ^ (d + 1)
  let n := fun t : ℕ => M * (t + 1) - 1 - i
  let R := F.image fun t => n t % q
  have hq : 0 < q := pow_pos hp.pos _
  have hc := E1DigitBox.digitCount p hp.pos d R (by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨_, hdvd, hall⟩ := mem_filter.mp ht
    refine ⟨Nat.mod_lt _ hq, ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : d + 1 ≠ 0))]
      exact Nat.mod_eq_zero_of_dvd hdvd
    · intro j hj
      rw [E1DigitBox.digit_of_mod _ p j (d + 1) (by omega)]
      exact hall j hj)
  have hcount := card_le_card_of_injOn (s := F) (t := range (T / q + 1) ×ˢ R)
    (fun t => (t / q, n t % q)) (by
      intro t ht
      have hlt := mem_range.mp (mem_filter.mp ht).1
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right hlt.le)), mem_image_of_mem _ ht⟩) (by
      intro x hx y hy he
      have ha := congrArg Prod.fst he
      have hb : n x ≡ n y [MOD q] := congrArg Prod.snd he
      have addBack (t : ℕ) : n t + (1 + i) = M * (t + 1) := by
        have h1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
        show M * (t + 1) - 1 - i + (1 + i) = M * (t + 1)
        omega
      have hh := hb.add_right (1 + i)
      rw [addBack, addBack] at hh
      have hm := (Nat.ModEq.cancel_left_of_coprime (hcop.pow_left (d + 1)) hh).add_right_cancel' 1
      change x % q = y % q at hm
      change x / q = y / q at ha
      calc
        x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
        _ = y := by rw [ha, hm, Nat.div_add_mod])
  rw [card_product, card_range] at hcount
  have hblocks : (T / q + 1) * q ≤ 2 * T := by
    have := Nat.div_mul_le_self T q
    change q ≤ T at hT
    rw [add_mul, one_mul]
    omega
  have hnat := (Nat.mul_le_mul_right q (hcount.trans (Nat.mul_le_mul_left _ hc)))
  have hbound : F.card * q ≤ 2 * T * (((p + 1) / 2) ^ d) := by
    calc
      _ ≤ _ := hnat
      _ = ((T / q + 1) * q) * (((p + 1) / 2) ^ d) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hblocks
  have hratio : 3 * ((p + 1) / 2) ≤ 2 * p := by
    have := hp.two_le
    omega
  have hbase : (((p + 1) / 2 : ℕ) : ℚ) ≤ (2 / 3 : ℚ) * p := by
    have h : (3 : ℚ) * ↑((p + 1) / 2 : ℕ) ≤ 2 * p := by exact_mod_cast hratio
    linarith
  have hQ : (F.card : ℚ) * (p : ℚ) ^ (d + 1) ≤
      2 * T * ((((p + 1) / 2 : ℕ) : ℚ) ^ d) := by
    dsimp [q] at hbound
    exact_mod_cast hbound
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  apply (le_div_iff₀ hpQ).2
  apply (mul_le_mul_iff_left₀ (pow_pos hpQ d)).mp
  calc
    _ = (F.card : ℚ) * (p : ℚ) ^ (d + 1) := by ring
    _ ≤ _ := hQ
    _ ≤ 2 * T * (((2 / 3 : ℚ) * p) ^ d) := by gcongr
    _ = _ := by rw [mul_pow]; ring
