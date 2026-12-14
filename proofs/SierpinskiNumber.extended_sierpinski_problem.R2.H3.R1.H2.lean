import OMAReductions.R_SierpinskiNumber_extended_sierpinski_problem_R2_H3_R1
import Mathlib

namespace SierK15H2

noncomputable def sq (N b : Nat) (t : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (b % N) (fun _ x => x * x % N) t

theorem sq_succ (N b t : Nat) : sq N b (t + 1) = sq N b t * sq N b t % N := rfl

theorem sq_eq (N b : Nat) : ∀ t : Nat, sq N b t = b ^ (2 ^ t) % N := by
  intro t
  induction t with
  | zero => show b % N = b ^ (2 ^ 0) % N; rw [Nat.pow_zero, Nat.pow_one]
  | succ t ih =>
    rw [sq_succ, ih, ← Nat.mul_mod, Nat.pow_succ, Nat.pow_mul, Nat.pow_two]

theorem cert_to (k n a : Nat) (h : sq (k * 2 ^ n + 1) (a ^ k) (n - 1) = k * 2 ^ n) :
    a ^ (k * 2 ^ (n - 1)) % (k * 2 ^ n + 1) = k * 2 ^ n := by
  rw [sq_eq] at h
  rw [Nat.pow_mul]
  exact h

theorem proth_prime (k n a : ℕ) (hk0 : 0 < k) (hn : 0 < n) (hk : k < 2 ^ n)
    (h : a ^ (k * 2 ^ (n - 1)) % (k * 2 ^ n + 1) = k * 2 ^ n) : (k * 2 ^ n + 1).Prime := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  first
  | rw [Nat.add_sub_cancel] at h
  | simp only [Nat.add_sub_cancel] at h
  have hTpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos _
  have hkT : 0 < k * 2 ^ (m + 1) := Nat.mul_pos hk0 hTpos
  have hNpos : 0 < k * 2 ^ (m + 1) + 1 := Nat.succ_pos _
  have hN1 : k * 2 ^ (m + 1) + 1 ≠ 1 := by omega
  have hodd : k * 2 ^ (m + 1) + 1 = 2 * (k * 2 ^ m) + 1 := by ring
  refine Classical.byContradiction (fun hN => ?_)
  have hp : (k * 2 ^ (m + 1) + 1).minFac.Prime := Nat.minFac_prime hN1
  have hpN : (k * 2 ^ (m + 1) + 1).minFac ∣ k * 2 ^ (m + 1) + 1 := Nat.minFac_dvd _
  have hsq : (k * 2 ^ (m + 1) + 1).minFac ^ 2 ≤ k * 2 ^ (m + 1) + 1 :=
    Nat.minFac_sq_le_self hNpos hN
  generalize hpdef : (k * 2 ^ (m + 1) + 1).minFac = p at hp hpN hsq
  haveI : Fact p.Prime := ⟨hp⟩
  have hNz : (((k * 2 ^ (m + 1) + 1 : ℕ)) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hpN
  have hmodp : (((a ^ (k * 2 ^ m) % (k * 2 ^ (m + 1) + 1) : ℕ)) : ZMod p)
      = ((a ^ (k * 2 ^ m) : ℕ) : ZMod p) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact Nat.mod_mod_of_dvd _ hpN
  rw [h] at hmodp
  have hneg : ((k * 2 ^ (m + 1) : ℕ) : ZMod p) = -1 := by
    have h2 : ((k * 2 ^ (m + 1) : ℕ) : ZMod p) + 1 = 0 := by
      first
      | exact_mod_cast hNz
      | (have h3 := hNz; push_cast at h3 ⊢; exact h3)
    exact eq_neg_of_add_eq_zero_left h2
  have hx1 : ((a : ZMod p) ^ k) ^ (2 ^ m) = -1 := by
    rw [← pow_mul, ← hneg, hmodp, Nat.cast_pow]
  have hx2 : ((a : ZMod p) ^ k) ^ (2 ^ (m + 1)) = 1 := by
    rw [show 2 ^ (m + 1) = 2 ^ m * 2 by ring, pow_mul, hx1]
    norm_num
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2, hodd] at hpN
    omega
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro hm
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      calc ((2 : ℕ) : ZMod p) = 1 + 1 := by norm_num
        _ = -1 + 1 := by rw [hm]
        _ = 0 := by ring
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  have hord : orderOf ((a : ZMod p) ^ k) = 2 ^ (m + 1) :=
    orderOf_eq_prime_pow (by rw [hx1]; exact hne) hx2
  have hx0 : (a : ZMod p) ^ k ≠ 0 := by
    intro h0
    have h00 : ((a : ZMod p) ^ k) ^ (2 ^ (m + 1)) = 0 := by
      rw [h0]
      exact zero_pow (pow_ne_zero _ two_ne_zero)
    rw [h00] at hx2
    exact zero_ne_one hx2
  have hdvd : 2 ^ (m + 1) ∣ p - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  have hp1 : 2 ≤ p := hp.two_le
  have hle : 2 ^ (m + 1) ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  have hA : (2 ^ (m + 1) + 1) * (2 ^ (m + 1) + 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  have hB : (k + 1) * 2 ^ (m + 1) ≤ 2 ^ (m + 1) * 2 ^ (m + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hsq' : p * p ≤ k * 2 ^ (m + 1) + 1 := by
    first
    | (rw [← pow_two]; exact hsq)
    | nlinarith [hsq]
  nlinarith [hA, hB, hsq', hTpos]

theorem c81091 : sq (81091 * 2 ^ 6504 + 1) (3 ^ 81091) (6504 - 1) = 81091 * 2 ^ 6504 := by
  decide +kernel

theorem p81091 : (81091 * 2 ^ 6504 + 1).Prime :=
  proth_prime 81091 6504 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c81091)

theorem c82283 : sq (82283 * 2 ^ 2469 + 1) (3 ^ 82283) (2469 - 1) = 82283 * 2 ^ 2469 := by
  decide +kernel

theorem p82283 : (82283 * 2 ^ 2469 + 1).Prime :=
  proth_prime 82283 2469 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c82283)

theorem c86761 : sq (86761 * 2 ^ 3896 + 1) (3 ^ 86761) (3896 - 1) = 86761 * 2 ^ 3896 := by
  decide +kernel

theorem p86761 : (86761 * 2 ^ 3896 + 1).Prime :=
  proth_prime 86761 3896 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c86761)

theorem c87469 : sq (87469 * 2 ^ 2110 + 1) (3 ^ 87469) (2110 - 1) = 87469 * 2 ^ 2110 := by
  decide +kernel

theorem p87469 : (87469 * 2 ^ 2110 + 1).Prime :=
  proth_prime 87469 2110 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c87469)

theorem c88549 : sq (88549 * 2 ^ 4882 + 1) (3 ^ 88549) (4882 - 1) = 88549 * 2 ^ 4882 := by
  decide +kernel

theorem p88549 : (88549 * 2 ^ 4882 + 1).Prime :=
  proth_prime 88549 4882 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c88549)

theorem c90949 : sq (90949 * 2 ^ 2254 + 1) (3 ^ 90949) (2254 - 1) = 90949 * 2 ^ 2254 := by
  decide +kernel

theorem p90949 : (90949 * 2 ^ 2254 + 1).Prime :=
  proth_prime 90949 2254 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c90949)

theorem c93593 : sq (93593 * 2 ^ 3597 + 1) (3 ^ 93593) (3597 - 1) = 93593 * 2 ^ 3597 := by
  decide +kernel

theorem p93593 : (93593 * 2 ^ 3597 + 1).Prime :=
  proth_prime 93593 3597 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c93593)

theorem c94639 : sq (94639 * 2 ^ 2654 + 1) (3 ^ 94639) (2654 - 1) = 94639 * 2 ^ 2654 := by
  decide +kernel

theorem p94639 : (94639 * 2 ^ 2654 + 1).Prime :=
  proth_prime 94639 2654 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c94639)

theorem c96983 : sq (96983 * 2 ^ 5917 + 1) (3 ^ 96983) (5917 - 1) = 96983 * 2 ^ 5917 := by
  decide +kernel

theorem p96983 : (96983 * 2 ^ 5917 + 1).Prime :=
  proth_prime 96983 5917 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c96983)

theorem c97555 : sq (97555 * 2 ^ 5196 + 1) (3 ^ 97555) (5196 - 1) = 97555 * 2 ^ 5196 := by
  decide +kernel

theorem p97555 : (97555 * 2 ^ 5196 + 1).Prime :=
  proth_prime 97555 5196 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c97555)

theorem c97697 : sq (97697 * 2 ^ 2139 + 1) (3 ^ 97697) (2139 - 1) = 97697 * 2 ^ 2139 := by
  decide +kernel

theorem p97697 : (97697 * 2 ^ 2139 + 1).Prime :=
  proth_prime 97697 2139 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c97697)

theorem c99557 : sq (99557 * 2 ^ 2931 + 1) (3 ^ 99557) (2931 - 1) = 99557 * 2 ^ 2931 := by
  decide +kernel

theorem p99557 : (99557 * 2 ^ 2931 + 1).Prime :=
  proth_prime 99557 2931 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c99557)

theorem c99587 : sq (99587 * 2 ^ 6747 + 1) (3 ^ 99587) (6747 - 1) = 99587 * 2 ^ 6747 := by
  decide +kernel

theorem p99587 : (99587 * 2 ^ 6747 + 1).Prime :=
  proth_prime 99587 6747 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c99587)

theorem c104431 : sq (104431 * 2 ^ 2944 + 1) (3 ^ 104431) (2944 - 1) = 104431 * 2 ^ 2944 := by
  decide +kernel

theorem p104431 : (104431 * 2 ^ 2944 + 1).Prime :=
  proth_prime 104431 2944 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c104431)

theorem c104809 : sq (104809 * 2 ^ 2190 + 1) (3 ^ 104809) (2190 - 1) = 104809 * 2 ^ 2190 := by
  decide +kernel

theorem p104809 : (104809 * 2 ^ 2190 + 1).Prime :=
  proth_prime 104809 2190 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c104809)

theorem c105293 : sq (105293 * 2 ^ 3389 + 1) (3 ^ 105293) (3389 - 1) = 105293 * 2 ^ 3389 := by
  decide +kernel

theorem p105293 : (105293 * 2 ^ 3389 + 1).Prime :=
  proth_prime 105293 3389 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c105293)

theorem c105421 : sq (105421 * 2 ^ 3624 + 1) (3 ^ 105421) (3624 - 1) = 105421 * 2 ^ 3624 := by
  decide +kernel

theorem p105421 : (105421 * 2 ^ 3624 + 1).Prime :=
  proth_prime 105421 3624 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c105421)

theorem c108383 : sq (108383 * 2 ^ 4437 + 1) (3 ^ 108383) (4437 - 1) = 108383 * 2 ^ 4437 := by
  decide +kernel

theorem p108383 : (108383 * 2 ^ 4437 + 1).Prime :=
  proth_prime 108383 4437 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c108383)

theorem c108391 : sq (108391 * 2 ^ 5628 + 1) (3 ^ 108391) (5628 - 1) = 108391 * 2 ^ 5628 := by
  decide +kernel

theorem p108391 : (108391 * 2 ^ 5628 + 1).Prime :=
  proth_prime 108391 5628 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c108391)

theorem c111677 : sq (111677 * 2 ^ 3923 + 1) (3 ^ 111677) (3923 - 1) = 111677 * 2 ^ 3923 := by
  decide +kernel

theorem p111677 : (111677 * 2 ^ 3923 + 1).Prime :=
  proth_prime 111677 3923 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c111677)

theorem c112973 : sq (112973 * 2 ^ 2381 + 1) (3 ^ 112973) (2381 - 1) = 112973 * 2 ^ 2381 := by
  decide +kernel

theorem p112973 : (112973 * 2 ^ 2381 + 1).Prime :=
  proth_prime 112973 2381 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c112973)

theorem c113221 : sq (113221 * 2 ^ 2696 + 1) (3 ^ 113221) (2696 - 1) = 113221 * 2 ^ 2696 := by
  decide +kernel

theorem p113221 : (113221 * 2 ^ 2696 + 1).Prime :=
  proth_prime 113221 2696 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c113221)

theorem c114017 : sq (114017 * 2 ^ 4443 + 1) (3 ^ 114017) (4443 - 1) = 114017 * 2 ^ 4443 := by
  decide +kernel

theorem p114017 : (114017 * 2 ^ 4443 + 1).Prime :=
  proth_prime 114017 4443 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c114017)

theorem c117061 : sq (117061 * 2 ^ 6004 + 1) (3 ^ 117061) (6004 - 1) = 117061 * 2 ^ 6004 := by
  decide +kernel

theorem p117061 : (117061 * 2 ^ 6004 + 1).Prime :=
  proth_prime 117061 6004 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c117061)

theorem c117947 : sq (117947 * 2 ^ 3255 + 1) (3 ^ 117947) (3255 - 1) = 117947 * 2 ^ 3255 := by
  decide +kernel

theorem p117947 : (117947 * 2 ^ 3255 + 1).Prime :=
  proth_prime 117947 3255 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c117947)

theorem c117953 : sq (117953 * 2 ^ 5853 + 1) (3 ^ 117953) (5853 - 1) = 117953 * 2 ^ 5853 := by
  decide +kernel

theorem p117953 : (117953 * 2 ^ 5853 + 1).Prime :=
  proth_prime 117953 5853 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c117953)

theorem c119327 : sq (119327 * 2 ^ 5827 + 1) (3 ^ 119327) (5827 - 1) = 119327 * 2 ^ 5827 := by
  decide +kernel

theorem p119327 : (119327 * 2 ^ 5827 + 1).Prime :=
  proth_prime 119327 5827 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c119327)

theorem c119465 : sq (119465 * 2 ^ 3717 + 1) (3 ^ 119465) (3717 - 1) = 119465 * 2 ^ 3717 := by
  decide +kernel

theorem p119465 : (119465 * 2 ^ 3717 + 1).Prime :=
  proth_prime 119465 3717 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c119465)

theorem c119629 : sq (119629 * 2 ^ 2086 + 1) (3 ^ 119629) (2086 - 1) = 119629 * 2 ^ 2086 := by
  decide +kernel

theorem p119629 : (119629 * 2 ^ 2086 + 1).Prime :=
  proth_prime 119629 2086 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c119629)

theorem c121643 : sq (121643 * 2 ^ 3093 + 1) (3 ^ 121643) (3093 - 1) = 121643 * 2 ^ 3093 := by
  decide +kernel

theorem p121643 : (121643 * 2 ^ 3093 + 1).Prime :=
  proth_prime 121643 3093 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c121643)

theorem c125089 : sq (125089 * 2 ^ 2710 + 1) (3 ^ 125089) (2710 - 1) = 125089 * 2 ^ 2710 := by
  decide +kernel

theorem p125089 : (125089 * 2 ^ 2710 + 1).Prime :=
  proth_prime 125089 2710 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c125089)

theorem c125273 : sq (125273 * 2 ^ 2393 + 1) (3 ^ 125273) (2393 - 1) = 125273 * 2 ^ 2393 := by
  decide +kernel

theorem p125273 : (125273 * 2 ^ 2393 + 1).Prime :=
  proth_prime 125273 2393 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c125273)

theorem c130331 : sq (130331 * 2 ^ 3511 + 1) (3 ^ 130331) (3511 - 1) = 130331 * 2 ^ 3511 := by
  decide +kernel

theorem p130331 : (130331 * 2 ^ 3511 + 1).Prime :=
  proth_prime 130331 3511 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c130331)

theorem c131087 : sq (131087 * 2 ^ 3763 + 1) (3 ^ 131087) (3763 - 1) = 131087 * 2 ^ 3763 := by
  decide +kernel

theorem p131087 : (131087 * 2 ^ 3763 + 1).Prime :=
  proth_prime 131087 3763 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c131087)

theorem c132779 : sq (132779 * 2 ^ 6921 + 1) (3 ^ 132779) (6921 - 1) = 132779 * 2 ^ 6921 := by
  decide +kernel

theorem p132779 : (132779 * 2 ^ 6921 + 1).Prime :=
  proth_prime 132779 6921 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c132779)

theorem c134221 : sq (134221 * 2 ^ 7668 + 1) (3 ^ 134221) (7668 - 1) = 134221 * 2 ^ 7668 := by
  decide +kernel

theorem p134221 : (134221 * 2 ^ 7668 + 1).Prime :=
  proth_prime 134221 7668 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c134221)

theorem c134671 : sq (134671 * 2 ^ 2172 + 1) (3 ^ 134671) (2172 - 1) = 134671 * 2 ^ 2172 := by
  decide +kernel

theorem p134671 : (134671 * 2 ^ 2172 + 1).Prime :=
  proth_prime 134671 2172 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c134671)

theorem c135923 : sq (135923 * 2 ^ 5301 + 1) (3 ^ 135923) (5301 - 1) = 135923 * 2 ^ 5301 := by
  decide +kernel

theorem p135923 : (135923 * 2 ^ 5301 + 1).Prime :=
  proth_prime 135923 5301 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c135923)

theorem c136171 : sq (136171 * 2 ^ 6176 + 1) (3 ^ 136171) (6176 - 1) = 136171 * 2 ^ 6176 := by
  decide +kernel

theorem p136171 : (136171 * 2 ^ 6176 + 1).Prime :=
  proth_prime 136171 6176 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c136171)

theorem c139039 : sq (139039 * 2 ^ 3514 + 1) (3 ^ 139039) (3514 - 1) = 139039 * 2 ^ 3514 := by
  decide +kernel

theorem p139039 : (139039 * 2 ^ 3514 + 1).Prime :=
  proth_prime 139039 3514 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c139039)

theorem c141469 : sq (141469 * 2 ^ 3718 + 1) (3 ^ 141469) (3718 - 1) = 141469 * 2 ^ 3718 := by
  decide +kernel

theorem p141469 : (141469 * 2 ^ 3718 + 1).Prime :=
  proth_prime 141469 3718 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c141469)

theorem c142291 : sq (142291 * 2 ^ 3152 + 1) (3 ^ 142291) (3152 - 1) = 142291 * 2 ^ 3152 := by
  decide +kernel

theorem p142291 : (142291 * 2 ^ 3152 + 1).Prime :=
  proth_prime 142291 3152 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c142291)

theorem c143701 : sq (143701 * 2 ^ 7108 + 1) (3 ^ 143701) (7108 - 1) = 143701 * 2 ^ 7108 := by
  decide +kernel

theorem p143701 : (143701 * 2 ^ 7108 + 1).Prime :=
  proth_prime 143701 7108 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c143701)

theorem c145997 : sq (145997 * 2 ^ 6027 + 1) (3 ^ 145997) (6027 - 1) = 145997 * 2 ^ 6027 := by
  decide +kernel

theorem p145997 : (145997 * 2 ^ 6027 + 1).Prime :=
  proth_prime 145997 6027 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c145997)

theorem c151927 : sq (151927 * 2 ^ 2092 + 1) (3 ^ 151927) (2092 - 1) = 151927 * 2 ^ 2092 := by
  decide +kernel

theorem p151927 : (151927 * 2 ^ 2092 + 1).Prime :=
  proth_prime 151927 2092 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c151927)

theorem c152779 : sq (152779 * 2 ^ 4714 + 1) (3 ^ 152779) (4714 - 1) = 152779 * 2 ^ 4714 := by
  decide +kernel

theorem p152779 : (152779 * 2 ^ 4714 + 1).Prime :=
  proth_prime 152779 4714 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c152779)

theorem c153653 : sq (153653 * 2 ^ 3257 + 1) (3 ^ 153653) (3257 - 1) = 153653 * 2 ^ 3257 := by
  decide +kernel

theorem p153653 : (153653 * 2 ^ 3257 + 1).Prime :=
  proth_prime 153653 3257 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c153653)

theorem c154021 : sq (154021 * 2 ^ 6328 + 1) (3 ^ 154021) (6328 - 1) = 154021 * 2 ^ 6328 := by
  decide +kernel

theorem p154021 : (154021 * 2 ^ 6328 + 1).Prime :=
  proth_prime 154021 6328 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c154021)

theorem c155311 : sq (155311 * 2 ^ 5812 + 1) (3 ^ 155311) (5812 - 1) = 155311 * 2 ^ 5812 := by
  decide +kernel

theorem p155311 : (155311 * 2 ^ 5812 + 1).Prime :=
  proth_prime 155311 5812 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c155311)

theorem c158717 : sq (158717 * 2 ^ 4907 + 1) (3 ^ 158717) (4907 - 1) = 158717 * 2 ^ 4907 := by
  decide +kernel

theorem p158717 : (158717 * 2 ^ 4907 + 1).Prime :=
  proth_prime 158717 4907 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c158717)

theorem c160039 : sq (160039 * 2 ^ 4194 + 1) (3 ^ 160039) (4194 - 1) = 160039 * 2 ^ 4194 := by
  decide +kernel

theorem p160039 : (160039 * 2 ^ 4194 + 1).Prime :=
  proth_prime 160039 4194 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c160039)

theorem c170567 : sq (170567 * 2 ^ 3123 + 1) (3 ^ 170567) (3123 - 1) = 170567 * 2 ^ 3123 := by
  decide +kernel

theorem p170567 : (170567 * 2 ^ 3123 + 1).Prime :=
  proth_prime 170567 3123 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c170567)

theorem c173911 : sq (173911 * 2 ^ 2592 + 1) (3 ^ 173911) (2592 - 1) = 173911 * 2 ^ 2592 := by
  decide +kernel

theorem p173911 : (173911 * 2 ^ 2592 + 1).Prime :=
  proth_prime 173911 2592 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c173911)

theorem c174023 : sq (174023 * 2 ^ 3209 + 1) (3 ^ 174023) (3209 - 1) = 174023 * 2 ^ 3209 := by
  decide +kernel

theorem p174023 : (174023 * 2 ^ 3209 + 1).Prime :=
  proth_prime 174023 3209 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c174023)

theorem c174691 : sq (174691 * 2 ^ 2500 + 1) (3 ^ 174691) (2500 - 1) = 174691 * 2 ^ 2500 := by
  decide +kernel

theorem p174691 : (174691 * 2 ^ 2500 + 1).Prime :=
  proth_prime 174691 2500 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c174691)

theorem c177649 : sq (177649 * 2 ^ 7634 + 1) (3 ^ 177649) (7634 - 1) = 177649 * 2 ^ 7634 := by
  decide +kernel

theorem p177649 : (177649 * 2 ^ 7634 + 1).Prime :=
  proth_prime 177649 7634 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c177649)

theorem c179521 : sq (179521 * 2 ^ 2360 + 1) (3 ^ 179521) (2360 - 1) = 179521 * 2 ^ 2360 := by
  decide +kernel

theorem p179521 : (179521 * 2 ^ 2360 + 1).Prime :=
  proth_prime 179521 2360 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c179521)

theorem c183053 : sq (183053 * 2 ^ 2933 + 1) (3 ^ 183053) (2933 - 1) = 183053 * 2 ^ 2933 := by
  decide +kernel

theorem p183053 : (183053 * 2 ^ 2933 + 1).Prime :=
  proth_prime 183053 2933 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c183053)

theorem c184621 : sq (184621 * 2 ^ 2384 + 1) (3 ^ 184621) (2384 - 1) = 184621 * 2 ^ 2384 := by
  decide +kernel

theorem p184621 : (184621 * 2 ^ 2384 + 1).Prime :=
  proth_prime 184621 2384 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c184621)

theorem c184943 : sq (184943 * 2 ^ 5753 + 1) (3 ^ 184943) (5753 - 1) = 184943 * 2 ^ 5753 := by
  decide +kernel

theorem p184943 : (184943 * 2 ^ 5753 + 1).Prime :=
  proth_prime 184943 5753 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c184943)

theorem c185417 : sq (185417 * 2 ^ 3099 + 1) (3 ^ 185417) (3099 - 1) = 185417 * 2 ^ 3099 := by
  decide +kernel

theorem p185417 : (185417 * 2 ^ 3099 + 1).Prime :=
  proth_prime 185417 3099 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c185417)

theorem c186541 : sq (186541 * 2 ^ 3696 + 1) (3 ^ 186541) (3696 - 1) = 186541 * 2 ^ 3696 := by
  decide +kernel

theorem p186541 : (186541 * 2 ^ 3696 + 1).Prime :=
  proth_prime 186541 3696 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c186541)

theorem c186829 : sq (186829 * 2 ^ 5254 + 1) (3 ^ 186829) (5254 - 1) = 186829 * 2 ^ 5254 := by
  decide +kernel

theorem p186829 : (186829 * 2 ^ 5254 + 1).Prime :=
  proth_prime 186829 5254 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c186829)

theorem c188117 : sq (188117 * 2 ^ 4727 + 1) (3 ^ 188117) (4727 - 1) = 188117 * 2 ^ 4727 := by
  decide +kernel

theorem p188117 : (188117 * 2 ^ 4727 + 1).Prime :=
  proth_prime 188117 4727 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c188117)

theorem c189991 : sq (189991 * 2 ^ 2164 + 1) (3 ^ 189991) (2164 - 1) = 189991 * 2 ^ 2164 := by
  decide +kernel

theorem p189991 : (189991 * 2 ^ 2164 + 1).Prime :=
  proth_prime 189991 2164 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c189991)

theorem c195383 : sq (195383 * 2 ^ 4757 + 1) (3 ^ 195383) (4757 - 1) = 195383 * 2 ^ 4757 := by
  decide +kernel

theorem p195383 : (195383 * 2 ^ 4757 + 1).Prime :=
  proth_prime 195383 4757 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c195383)

theorem c196489 : sq (196489 * 2 ^ 2554 + 1) (3 ^ 196489) (2554 - 1) = 196489 * 2 ^ 2554 := by
  decide +kernel

theorem p196489 : (196489 * 2 ^ 2554 + 1).Prime :=
  proth_prime 196489 2554 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c196489)

theorem c196943 : sq (196943 * 2 ^ 3909 + 1) (3 ^ 196943) (3909 - 1) = 196943 * 2 ^ 3909 := by
  decide +kernel

theorem p196943 : (196943 * 2 ^ 3909 + 1).Prime :=
  proth_prime 196943 3909 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c196943)

theorem c198167 : sq (198167 * 2 ^ 6947 + 1) (3 ^ 198167) (6947 - 1) = 198167 * 2 ^ 6947 := by
  decide +kernel

theorem p198167 : (198167 * 2 ^ 6947 + 1).Prime :=
  proth_prime 198167 6947 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c198167)

theorem c199051 : sq (199051 * 2 ^ 3344 + 1) (3 ^ 199051) (3344 - 1) = 199051 * 2 ^ 3344 := by
  decide +kernel

theorem p199051 : (199051 * 2 ^ 3344 + 1).Prime :=
  proth_prime 199051 3344 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c199051)

theorem c199433 : sq (199433 * 2 ^ 4413 + 1) (3 ^ 199433) (4413 - 1) = 199433 * 2 ^ 4413 := by
  decide +kernel

theorem p199433 : (199433 * 2 ^ 4413 + 1).Prime :=
  proth_prime 199433 4413 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c199433)

theorem c203933 : sq (203933 * 2 ^ 6417 + 1) (3 ^ 203933) (6417 - 1) = 203933 * 2 ^ 6417 := by
  decide +kernel

theorem p203933 : (203933 * 2 ^ 6417 + 1).Prime :=
  proth_prime 203933 6417 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c203933)

theorem c205609 : sq (205609 * 2 ^ 7486 + 1) (3 ^ 205609) (7486 - 1) = 205609 * 2 ^ 7486 := by
  decide +kernel

theorem p205609 : (205609 * 2 ^ 7486 + 1).Prime :=
  proth_prime 205609 7486 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c205609)

theorem c207527 : sq (207527 * 2 ^ 4819 + 1) (3 ^ 207527) (4819 - 1) = 207527 * 2 ^ 4819 := by
  decide +kernel

theorem p207527 : (207527 * 2 ^ 4819 + 1).Prime :=
  proth_prime 207527 4819 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c207527)

theorem c214547 : sq (214547 * 2 ^ 2495 + 1) (3 ^ 214547) (2495 - 1) = 214547 * 2 ^ 2495 := by
  decide +kernel

theorem p214547 : (214547 * 2 ^ 2495 + 1).Prime :=
  proth_prime 214547 2495 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c214547)

theorem c215809 : sq (215809 * 2 ^ 2126 + 1) (3 ^ 215809) (2126 - 1) = 215809 * 2 ^ 2126 := by
  decide +kernel

theorem p215809 : (215809 * 2 ^ 2126 + 1).Prime :=
  proth_prime 215809 2126 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c215809)

theorem c218393 : sq (218393 * 2 ^ 2385 + 1) (3 ^ 218393) (2385 - 1) = 218393 * 2 ^ 2385 := by
  decide +kernel

theorem p218393 : (218393 * 2 ^ 2385 + 1).Prime :=
  proth_prime 218393 2385 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c218393)

theorem c219617 : sq (219617 * 2 ^ 3595 + 1) (3 ^ 219617) (3595 - 1) = 219617 * 2 ^ 3595 := by
  decide +kernel

theorem p219617 : (219617 * 2 ^ 3595 + 1).Prime :=
  proth_prime 219617 3595 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c219617)

theorem c221483 : sq (221483 * 2 ^ 2145 + 1) (3 ^ 221483) (2145 - 1) = 221483 * 2 ^ 2145 := by
  decide +kernel

theorem p221483 : (221483 * 2 ^ 2145 + 1).Prime :=
  proth_prime 221483 2145 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c221483)

theorem c222743 : sq (222743 * 2 ^ 5289 + 1) (3 ^ 222743) (5289 - 1) = 222743 * 2 ^ 5289 := by
  decide +kernel

theorem p222743 : (222743 * 2 ^ 5289 + 1).Prime :=
  proth_prime 222743 5289 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c222743)

theorem c222871 : sq (222871 * 2 ^ 2056 + 1) (3 ^ 222871) (2056 - 1) = 222871 * 2 ^ 2056 := by
  decide +kernel

theorem p222871 : (222871 * 2 ^ 2056 + 1).Prime :=
  proth_prime 222871 2056 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c222871)

theorem c226441 : sq (226441 * 2 ^ 7152 + 1) (3 ^ 226441) (7152 - 1) = 226441 * 2 ^ 7152 := by
  decide +kernel

theorem p226441 : (226441 * 2 ^ 7152 + 1).Prime :=
  proth_prime 226441 7152 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c226441)

theorem c226757 : sq (226757 * 2 ^ 3439 + 1) (3 ^ 226757) (3439 - 1) = 226757 * 2 ^ 3439 := by
  decide +kernel

theorem p226757 : (226757 * 2 ^ 3439 + 1).Prime :=
  proth_prime 226757 3439 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c226757)

theorem c227507 : sq (227507 * 2 ^ 4295 + 1) (3 ^ 227507) (4295 - 1) = 227507 * 2 ^ 4295 := by
  decide +kernel

theorem p227507 : (227507 * 2 ^ 4295 + 1).Prime :=
  proth_prime 227507 4295 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c227507)

theorem c227509 : sq (227509 * 2 ^ 2730 + 1) (3 ^ 227509) (2730 - 1) = 227509 * 2 ^ 2730 := by
  decide +kernel

theorem p227509 : (227509 * 2 ^ 2730 + 1).Prime :=
  proth_prime 227509 2730 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c227509)

theorem c232313 : sq (232313 * 2 ^ 2141 + 1) (3 ^ 232313) (2141 - 1) = 232313 * 2 ^ 2141 := by
  decide +kernel

theorem p232313 : (232313 * 2 ^ 2141 + 1).Prime :=
  proth_prime 232313 2141 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c232313)

theorem c234295 : sq (234295 * 2 ^ 4014 + 1) (3 ^ 234295) (4014 - 1) = 234295 * 2 ^ 4014 := by
  decide +kernel

theorem p234295 : (234295 * 2 ^ 4014 + 1).Prime :=
  proth_prime 234295 4014 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c234295)

theorem c235429 : sq (235429 * 2 ^ 2050 + 1) (3 ^ 235429) (2050 - 1) = 235429 * 2 ^ 2050 := by
  decide +kernel

theorem p235429 : (235429 * 2 ^ 2050 + 1).Prime :=
  proth_prime 235429 2050 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c235429)

theorem c236851 : sq (236851 * 2 ^ 6896 + 1) (3 ^ 236851) (6896 - 1) = 236851 * 2 ^ 6896 := by
  decide +kernel

theorem p236851 : (236851 * 2 ^ 6896 + 1).Prime :=
  proth_prime 236851 6896 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c236851)

theorem c237947 : sq (237947 * 2 ^ 3779 + 1) (3 ^ 237947) (3779 - 1) = 237947 * 2 ^ 3779 := by
  decide +kernel

theorem p237947 : (237947 * 2 ^ 3779 + 1).Prime :=
  proth_prime 237947 3779 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c237947)

theorem c238999 : sq (238999 * 2 ^ 3778 + 1) (3 ^ 238999) (3778 - 1) = 238999 * 2 ^ 3778 := by
  decide +kernel

theorem p238999 : (238999 * 2 ^ 3778 + 1).Prime :=
  proth_prime 238999 3778 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c238999)

theorem c239209 : sq (239209 * 2 ^ 3738 + 1) (3 ^ 239209) (3738 - 1) = 239209 * 2 ^ 3738 := by
  decide +kernel

theorem p239209 : (239209 * 2 ^ 3738 + 1).Prime :=
  proth_prime 239209 3738 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c239209)

theorem c241223 : sq (241223 * 2 ^ 2745 + 1) (3 ^ 241223) (2745 - 1) = 241223 * 2 ^ 2745 := by
  decide +kernel

theorem p241223 : (241223 * 2 ^ 2745 + 1).Prime :=
  proth_prime 241223 2745 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c241223)

theorem c243563 : sq (243563 * 2 ^ 4557 + 1) (3 ^ 243563) (4557 - 1) = 243563 * 2 ^ 4557 := by
  decide +kernel

theorem p243563 : (243563 * 2 ^ 4557 + 1).Prime :=
  proth_prime 243563 4557 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c243563)

theorem c246077 : sq (246077 * 2 ^ 7199 + 1) (3 ^ 246077) (7199 - 1) = 246077 * 2 ^ 7199 := by
  decide +kernel

theorem p246077 : (246077 * 2 ^ 7199 + 1).Prime :=
  proth_prime 246077 7199 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c246077)

theorem c247441 : sq (247441 * 2 ^ 2164 + 1) (3 ^ 247441) (2164 - 1) = 247441 * 2 ^ 2164 := by
  decide +kernel

theorem p247441 : (247441 * 2 ^ 2164 + 1).Prime :=
  proth_prime 247441 2164 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c247441)

theorem c248959 : sq (248959 * 2 ^ 7062 + 1) (3 ^ 248959) (7062 - 1) = 248959 * 2 ^ 7062 := by
  decide +kernel

theorem p248959 : (248959 * 2 ^ 7062 + 1).Prime :=
  proth_prime 248959 7062 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c248959)

theorem c250577 : sq (250577 * 2 ^ 3315 + 1) (3 ^ 250577) (3315 - 1) = 250577 * 2 ^ 3315 := by
  decide +kernel

theorem p250577 : (250577 * 2 ^ 3315 + 1).Prime :=
  proth_prime 250577 3315 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c250577)

theorem c253219 : sq (253219 * 2 ^ 4142 + 1) (3 ^ 253219) (4142 - 1) = 253219 * 2 ^ 4142 := by
  decide +kernel

theorem p253219 : (253219 * 2 ^ 4142 + 1).Prime :=
  proth_prime 253219 4142 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c253219)

theorem c253793 : sq (253793 * 2 ^ 3177 + 1) (3 ^ 253793) (3177 - 1) = 253793 * 2 ^ 3177 := by
  decide +kernel

theorem p253793 : (253793 * 2 ^ 3177 + 1).Prime :=
  proth_prime 253793 3177 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c253793)

theorem c254243 : sq (254243 * 2 ^ 2205 + 1) (3 ^ 254243) (2205 - 1) = 254243 * 2 ^ 2205 := by
  decide +kernel

theorem p254243 : (254243 * 2 ^ 2205 + 1).Prime :=
  proth_prime 254243 2205 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c254243)

theorem c254633 : sq (254633 * 2 ^ 6577 + 1) (3 ^ 254633) (6577 - 1) = 254633 * 2 ^ 6577 := by
  decide +kernel

theorem p254633 : (254633 * 2 ^ 6577 + 1).Prime :=
  proth_prime 254633 6577 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c254633)

theorem c256759 : sq (256759 * 2 ^ 3446 + 1) (3 ^ 256759) (3446 - 1) = 256759 * 2 ^ 3446 := by
  decide +kernel

theorem p256759 : (256759 * 2 ^ 3446 + 1).Prime :=
  proth_prime 256759 3446 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c256759)

theorem c262427 : sq (262427 * 2 ^ 2195 + 1) (3 ^ 262427) (2195 - 1) = 262427 * 2 ^ 2195 := by
  decide +kernel

theorem p262427 : (262427 * 2 ^ 2195 + 1).Prime :=
  proth_prime 262427 2195 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c262427)

theorem c263689 : sq (263689 * 2 ^ 4078 + 1) (3 ^ 263689) (4078 - 1) = 263689 * 2 ^ 4078 := by
  decide +kernel

theorem p263689 : (263689 * 2 ^ 4078 + 1).Prime :=
  proth_prime 263689 4078 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c263689)

theorem c264421 : sq (264421 * 2 ^ 2964 + 1) (3 ^ 264421) (2964 - 1) = 264421 * 2 ^ 2964 := by
  decide +kernel

theorem p264421 : (264421 * 2 ^ 2964 + 1).Prime :=
  proth_prime 264421 2964 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c264421)

theorem c265523 : sq (265523 * 2 ^ 2989 + 1) (3 ^ 265523) (2989 - 1) = 265523 * 2 ^ 2989 := by
  decide +kernel

theorem p265523 : (265523 * 2 ^ 2989 + 1).Prime :=
  proth_prime 265523 2989 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c265523)

theorem c266989 : sq (266989 * 2 ^ 6438 + 1) (3 ^ 266989) (6438 - 1) = 266989 * 2 ^ 6438 := by
  decide +kernel

theorem p266989 : (266989 * 2 ^ 6438 + 1).Prime :=
  proth_prime 266989 6438 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c266989)

theorem c271069 : sq (271069 * 2 ^ 3150 + 1) (3 ^ 271069) (3150 - 1) = 271069 * 2 ^ 3150 := by
  decide +kernel

theorem p271069 : (271069 * 2 ^ 3150 + 1).Prime :=
  proth_prime 271069 3150 3 (by norm_num) (by norm_num) (by decide +kernel) (cert_to _ _ _ c271069)

end SierK15H2

theorem OMA.solution : OMA.R_SierpinskiNumber_extended_sierpinski_problem_R2_H3_R1.H2 := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨6504, by norm_num, SierK15H2.p81091⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2469, by norm_num, SierK15H2.p82283⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3896, by norm_num, SierK15H2.p86761⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2110, by norm_num, SierK15H2.p87469⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4882, by norm_num, SierK15H2.p88549⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2254, by norm_num, SierK15H2.p90949⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3597, by norm_num, SierK15H2.p93593⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2654, by norm_num, SierK15H2.p94639⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨5917, by norm_num, SierK15H2.p96983⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨5196, by norm_num, SierK15H2.p97555⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2139, by norm_num, SierK15H2.p97697⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2931, by norm_num, SierK15H2.p99557⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨6747, by norm_num, SierK15H2.p99587⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2944, by norm_num, SierK15H2.p104431⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2190, by norm_num, SierK15H2.p104809⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3389, by norm_num, SierK15H2.p105293⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3624, by norm_num, SierK15H2.p105421⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4437, by norm_num, SierK15H2.p108383⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨5628, by norm_num, SierK15H2.p108391⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3923, by norm_num, SierK15H2.p111677⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2381, by norm_num, SierK15H2.p112973⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2696, by norm_num, SierK15H2.p113221⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4443, by norm_num, SierK15H2.p114017⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨6004, by norm_num, SierK15H2.p117061⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3255, by norm_num, SierK15H2.p117947⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨5853, by norm_num, SierK15H2.p117953⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨5827, by norm_num, SierK15H2.p119327⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3717, by norm_num, SierK15H2.p119465⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2086, by norm_num, SierK15H2.p119629⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3093, by norm_num, SierK15H2.p121643⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2710, by norm_num, SierK15H2.p125089⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2393, by norm_num, SierK15H2.p125273⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3511, by norm_num, SierK15H2.p130331⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3763, by norm_num, SierK15H2.p131087⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨6921, by norm_num, SierK15H2.p132779⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨7668, by norm_num, SierK15H2.p134221⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2172, by norm_num, SierK15H2.p134671⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨5301, by norm_num, SierK15H2.p135923⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨6176, by norm_num, SierK15H2.p136171⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3514, by norm_num, SierK15H2.p139039⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3718, by norm_num, SierK15H2.p141469⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3152, by norm_num, SierK15H2.p142291⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨7108, by norm_num, SierK15H2.p143701⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨6027, by norm_num, SierK15H2.p145997⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2092, by norm_num, SierK15H2.p151927⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4714, by norm_num, SierK15H2.p152779⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3257, by norm_num, SierK15H2.p153653⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨6328, by norm_num, SierK15H2.p154021⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨5812, by norm_num, SierK15H2.p155311⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4907, by norm_num, SierK15H2.p158717⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4194, by norm_num, SierK15H2.p160039⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3123, by norm_num, SierK15H2.p170567⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2592, by norm_num, SierK15H2.p173911⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3209, by norm_num, SierK15H2.p174023⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2500, by norm_num, SierK15H2.p174691⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨7634, by norm_num, SierK15H2.p177649⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2360, by norm_num, SierK15H2.p179521⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2933, by norm_num, SierK15H2.p183053⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2384, by norm_num, SierK15H2.p184621⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨5753, by norm_num, SierK15H2.p184943⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3099, by norm_num, SierK15H2.p185417⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3696, by norm_num, SierK15H2.p186541⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨5254, by norm_num, SierK15H2.p186829⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4727, by norm_num, SierK15H2.p188117⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2164, by norm_num, SierK15H2.p189991⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4757, by norm_num, SierK15H2.p195383⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2554, by norm_num, SierK15H2.p196489⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3909, by norm_num, SierK15H2.p196943⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨6947, by norm_num, SierK15H2.p198167⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3344, by norm_num, SierK15H2.p199051⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4413, by norm_num, SierK15H2.p199433⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨6417, by norm_num, SierK15H2.p203933⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨7486, by norm_num, SierK15H2.p205609⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4819, by norm_num, SierK15H2.p207527⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2495, by norm_num, SierK15H2.p214547⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2126, by norm_num, SierK15H2.p215809⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2385, by norm_num, SierK15H2.p218393⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3595, by norm_num, SierK15H2.p219617⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2145, by norm_num, SierK15H2.p221483⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨5289, by norm_num, SierK15H2.p222743⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2056, by norm_num, SierK15H2.p222871⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨7152, by norm_num, SierK15H2.p226441⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3439, by norm_num, SierK15H2.p226757⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4295, by norm_num, SierK15H2.p227507⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2730, by norm_num, SierK15H2.p227509⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2141, by norm_num, SierK15H2.p232313⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4014, by norm_num, SierK15H2.p234295⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2050, by norm_num, SierK15H2.p235429⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨6896, by norm_num, SierK15H2.p236851⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3779, by norm_num, SierK15H2.p237947⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3778, by norm_num, SierK15H2.p238999⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3738, by norm_num, SierK15H2.p239209⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2745, by norm_num, SierK15H2.p241223⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4557, by norm_num, SierK15H2.p243563⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨7199, by norm_num, SierK15H2.p246077⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2164, by norm_num, SierK15H2.p247441⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨7062, by norm_num, SierK15H2.p248959⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3315, by norm_num, SierK15H2.p250577⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4142, by norm_num, SierK15H2.p253219⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3177, by norm_num, SierK15H2.p253793⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2205, by norm_num, SierK15H2.p254243⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨6577, by norm_num, SierK15H2.p254633⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3446, by norm_num, SierK15H2.p256759⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2195, by norm_num, SierK15H2.p262427⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨4078, by norm_num, SierK15H2.p263689⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2964, by norm_num, SierK15H2.p264421⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨2989, by norm_num, SierK15H2.p265523⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨6438, by norm_num, SierK15H2.p266989⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨3150, by norm_num, SierK15H2.p271069⟩
  first
  | simp at hk
  | cases hk
