import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2_H1_R1

namespace OMA.Aux1052H3

theorem memS {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (he : (2 ^ a + 1) * (∏ p ∈ S, (p + 1)) = 2 * (2 ^ a * S.prod id)) {r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : r ∣ (2 ^ a + 1) * (∏ p ∈ S, (p + 1))) : r ∈ S := by
  rw [he] at hd
  have hcop : Nat.Coprime r 2 := (Nat.coprime_primes hr Nat.prime_two).mpr hr2
  have h1 : r ∣ 2 ^ a * S.prod id := hcop.dvd_of_dvd_mul_left hd
  have hcop2 : Nat.Coprime r (2 ^ a) := Nat.Coprime.pow_right _ hcop
  have h2 : r ∣ S.prod id := hcop2.dvd_of_dvd_mul_left h1
  obtain ⟨p, hpS, hrp⟩ := (Prime.dvd_finset_prod_iff hr.prime _).mp h2
  have hrp' : r ∣ p := hrp
  have := (Nat.prime_dvd_prime_iff_eq hr (hp p hpS).1).mp hrp'
  subst this
  exact hpS

theorem good_mem {m : ℕ} {C : Finset ℕ} (hm : m ≠ 0)
    (h : ∀ d ∈ Finset.range (m + 1), d ∣ m →
      d ∈ C ∨ d = 1 ∨ d % 2 = 0 ∨ ∃ e ∈ Finset.range d, 1 < e ∧ e ∣ d)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ m) : p ∈ C := by
  have hle : p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd
  rcases h p (Finset.mem_range.mpr (by omega)) hd with h | h | h | ⟨e, he, he1, hed⟩
  · exact h
  · exact absurd h hp.one_lt.ne'
  · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm hp2
  · rw [Finset.mem_range] at he
    rcases hp.eq_one_or_self_of_dvd e hed with h' | h' <;> omega

theorem sub_closure {a : ℕ} {S C : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (he : (2 ^ a + 1) * (∏ p ∈ S, (p + 1)) = 2 * (2 ^ a * S.prod id))
    (h1 : ∀ d ∈ Finset.range (2 ^ a + 1 + 1), d ∣ 2 ^ a + 1 →
      d ∈ C ∨ d = 1 ∨ d % 2 = 0 ∨ ∃ e ∈ Finset.range d, 1 < e ∧ e ∣ d)
    (h2 : ∀ q ∈ C, ∀ d ∈ Finset.range (q + 1 + 1), d ∣ q + 1 →
      d ∈ C ∨ d = 1 ∨ d % 2 = 0 ∨ ∃ e ∈ Finset.range d, 1 < e ∧ e ∣ d) :
    S ⊆ C := by
  by_contra hns
  have hT : (S.filter (· ∉ C)).Nonempty := by
    rw [Finset.not_subset] at hns
    obtain ⟨x, hx, hxc⟩ := hns
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxc⟩⟩
  have hpT : (S.filter (· ∉ C)).max' hT ∈ S.filter (· ∉ C) := Finset.max'_mem _ hT
  generalize hpdef : (S.filter (· ∉ C)).max' hT = p at hpT
  obtain ⟨hpS, hpC⟩ := Finset.mem_filter.mp hpT
  have hpp := (hp p hpS).1
  have hp2 := (hp p hpS).2
  have hdR : p ∣ 2 * (2 ^ a * S.prod id) :=
    Dvd.dvd.mul_left (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem id hpS) _) _
  rw [← he] at hdR
  rcases (Nat.Prime.dvd_mul hpp).mp hdR with hd | hd
  · exact hpC (good_mem (Nat.succ_ne_zero _) h1 hpp hp2 hd)
  · obtain ⟨q, hqS, hpq⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).mp hd
    have hpq' : p ∣ q + 1 := hpq
    have hq := hp q hqS
    have hlt : p < q := by
      have hle : p ≤ q + 1 := Nat.le_of_dvd (by omega) hpq'
      have hp1 : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
      have hq1 : q % 2 = 1 := hq.1.eq_two_or_odd.resolve_left hq.2
      have hne : p ≠ q := by
        rintro rfl
        have : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hpq'
        exact hpp.one_lt.ne' (Nat.dvd_one.mp this)
      omega
    have hqC : q ∈ C := by
      by_contra hqC
      have : q ≤ (S.filter (· ∉ C)).max' hT :=
        Finset.le_max' _ q (Finset.mem_filter.mpr ⟨hqS, hqC⟩)
      omega
    exact hpC (good_mem (Nat.succ_ne_zero _) (h2 q hqC) hpp hp2 hpq')

end OMA.Aux1052H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2_H1_R1.H3 := by
  intro a S ha ha10 hp he
  have dA : ∀ r, r ∣ 2 ^ a + 1 → r ∣ (2 ^ a + 1) * (∏ p ∈ S, (p + 1)) :=
    fun r h => Dvd.dvd.mul_right h _
  have dB : ∀ r q, q ∈ S → r ∣ q + 1 → r ∣ (2 ^ a + 1) * (∏ p ∈ S, (p + 1)) :=
    fun r q hq h => Dvd.dvd.mul_left (h.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hq)) _
  interval_cases a
  · have hsub : S ⊆ {3} := OMA.Aux1052H3.sub_closure hp he (by decide +kernel) (by decide +kernel)
    have h3 : 3 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dA 3 (by norm_num))
    have hS : S = {3} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h3)
    left; exact ⟨rfl, hS⟩
  · have hsub : S ⊆ {3, 5} := OMA.Aux1052H3.sub_closure hp he (by decide +kernel) (by decide +kernel)
    have h5 : 5 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dA 5 (by norm_num))
    have h3 : 3 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dB 3 5 h5 (by norm_num))
    have hS : S = {3, 5} := Finset.Subset.antisymm hsub (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨h3, h5⟩)
    right; left; exact ⟨rfl, hS⟩
  · have hsub : S ⊆ {3} := OMA.Aux1052H3.sub_closure hp he (by decide +kernel) (by decide +kernel)
    have h3 : 3 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dA 3 (by norm_num))
    have hS : S = {3} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h3)
    subst hS
    exact absurd he (by decide +kernel)
  · have hsub : S ⊆ {3, 17} := OMA.Aux1052H3.sub_closure hp he (by decide +kernel) (by decide +kernel)
    have h17 : 17 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dA 17 (by norm_num))
    have h3 : 3 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dB 3 17 h17 (by norm_num))
    have hS : S = {3, 17} := Finset.Subset.antisymm hsub (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨h3, h17⟩)
    subst hS
    exact absurd he (by decide +kernel)
  · have hsub : S ⊆ {3, 11} := OMA.Aux1052H3.sub_closure hp he (by decide +kernel) (by decide +kernel)
    have h11 : 11 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dA 11 (by norm_num))
    have h3 : 3 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dA 3 (by norm_num))
    have hS : S = {3, 11} := Finset.Subset.antisymm hsub (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨h3, h11⟩)
    subst hS
    exact absurd he (by decide +kernel)
  · have hsub : S ⊆ {3, 5, 7, 13} := OMA.Aux1052H3.sub_closure hp he (by decide +kernel) (by decide +kernel)
    have h5 : 5 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dA 5 (by norm_num))
    have h13 : 13 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dA 13 (by norm_num))
    have h7 : 7 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dB 7 13 h13 (by norm_num))
    have h3 : 3 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dB 3 5 h5 (by norm_num))
    have hS : S = {3, 5, 7, 13} := Finset.Subset.antisymm hsub (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨h3, h5, h7, h13⟩)
    right; right; exact ⟨rfl, hS⟩
  · have hsub : S ⊆ {3, 11, 43} := OMA.Aux1052H3.sub_closure hp he (by decide +kernel) (by decide +kernel)
    have h43 : 43 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dA 43 (by norm_num))
    have h3 : 3 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dA 3 (by norm_num))
    have h11 : 11 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dB 11 43 h43 (by norm_num))
    have hS : S = {3, 11, 43} := Finset.Subset.antisymm hsub (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨h3, h11, h43⟩)
    subst hS
    exact absurd he (by decide +kernel)
  · have hsub : S ⊆ {3, 11, 43, 257} := OMA.Aux1052H3.sub_closure hp he (by decide +kernel) (by decide +kernel)
    have h257 : 257 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dA 257 (by norm_num))
    have h43 : 43 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dB 43 257 h257 (by norm_num))
    have h3 : 3 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dB 3 257 h257 (by norm_num))
    have h11 : 11 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dB 11 43 h43 (by norm_num))
    have hS : S = {3, 11, 43, 257} := Finset.Subset.antisymm hsub (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨h3, h11, h43, h257⟩)
    subst hS
    exact absurd he (by decide +kernel)
  · have hsub : S ⊆ {3, 5, 19} := OMA.Aux1052H3.sub_closure hp he (by decide +kernel) (by decide +kernel)
    have h19 : 19 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dA 19 (by norm_num))
    have h3 : 3 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dA 3 (by norm_num))
    have h5 : 5 ∈ S := OMA.Aux1052H3.memS hp he (by norm_num) (by norm_num) (dB 5 19 h19 (by norm_num))
    have hS : S = {3, 5, 19} := Finset.Subset.antisymm hsub (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨h3, h5, h19⟩)
    subst hS
    exact absurd he (by decide +kernel)
