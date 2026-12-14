import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H2_R1.H1 := by
  intro p e q hq hq2 hsq
  have hex : ∃ j, q ∣ 1 + p ^ j := ⟨e, dvd_trans (dvd_pow_self q two_ne_zero) hsq⟩
  classical
  set d := Nat.find hex with hd_def
  have hd : q ∣ 1 + p ^ d := Nat.find_spec hex
  have hmin : ∀ j < d, ¬ q ∣ 1 + p ^ j := fun j hj => Nat.find_min hex hj
  have hqe : q ∣ 1 + p ^ e := dvd_trans (dvd_pow_self q two_ne_zero) hsq
  have := Fact.mk hq
  have key : ∀ j, q ∣ 1 + p ^ j ↔ ((p : ZMod q)) ^ j = -1 := by
    intro j
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  have hxd := (key d).1 hd
  have hxe := (key e).1 hqe
  have h2d : ((p : ZMod q)) ^ (2 * d) = 1 := by
    rw [pow_mul', hxd]; norm_num
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso
      rw [h] at hd
      norm_num at hd
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    · exact h
  set a := e / (2 * d)
  set r := e % (2 * d)
  have her : e = 2 * d * a + r := (Nat.div_add_mod e (2 * d)).symm
  have hrlt : r < 2 * d := Nat.mod_lt _ (by omega)
  have hxr : ((p : ZMod q)) ^ r = -1 := by
    rw [her, pow_add, pow_mul, h2d, one_pow, one_mul] at hxe
    exact hxe
  have hrd : r = d := by
    rcases lt_trichotomy r d with h | h | h
    · exact absurd ((key r).2 hxr) (hmin r h)
    · exact h
    · exfalso
      have h1 : ((p : ZMod q)) ^ (r - d) = 1 := by
        have : ((p : ZMod q)) ^ r = (p : ZMod q) ^ d * (p : ZMod q) ^ (r - d) := by
          rw [← pow_add]; congr 1; omega
        rw [hxd, hxr] at this
        linear_combination this
      have h2 : ((p : ZMod q)) ^ (2 * d - r) = -1 := by
        have : ((p : ZMod q)) ^ d = (p : ZMod q) ^ (2 * d - r) * (p : ZMod q) ^ (r - d) := by
          rw [← pow_add]; congr 1; omega
        rw [h1, mul_one, hxd] at this
        exact this.symm
      exact hmin (2 * d - r) (by omega) ((key _).2 h2)
  refine ⟨d, 2 * a + 1, by rw [her, hrd]; ring, odd_two_mul_add_one a, hd, hmin, ?_⟩
  by_cases hk : q ∣ 2 * a + 1
  · exact Or.inl hk
  · right
    have hodd : Odd q := hq.odd_of_ne_two (by omega)
    have hpd : ¬ q ∣ p ^ d := by
      intro h
      have : q ∣ 1 := (Nat.dvd_add_right h).1 (by rwa [Nat.add_comm] at hd)
      exact hq.one_lt.ne' (Nat.dvd_one.1 this)
    have hxy : q ∣ p ^ d + 1 := by rwa [Nat.add_comm] at hd
    have hv := padicValNat.pow_add_pow hodd (x := p ^ d) (y := 1) hxy hpd
      (odd_two_mul_add_one a)
    have hk0 : padicValNat q (2 * a + 1) = 0 := padicValNat.eq_zero_of_not_dvd hk
    rw [hk0, add_zero, one_pow, ← pow_mul] at hv
    have hee : d * (2 * a + 1) = e := by rw [her, hrd]; ring
    rw [hee] at hv
    have hne : p ^ e + 1 ≠ 0 := by omega
    have hne' : p ^ d + 1 ≠ 0 := by omega
    rw [Nat.add_comm 1] at hsq ⊢
    rw [padicValNat_dvd_iff_le hne] at hsq
    rw [padicValNat_dvd_iff_le hne', ← hv]
    exact hsq
