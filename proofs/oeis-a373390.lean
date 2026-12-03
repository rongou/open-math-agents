import OMAStatements.S_oeis_a373390

open OMA.S_oeis_a373390

namespace OMA.A373390

private def Eligible (n x : ℕ) : Prop :=
  0 < x ∧ (∀ i, 0 < i → i < n → a i ≠ x) ∧
    x.Coprime (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < x.gcd (a i)

private theorem seed {n : ℕ} (hn : n ≤ 3) : a n = n := by
  rw [a.eq_def, dif_pos hn]

private theorem rule {n : ℕ} (hn : 3 < n) : a n = sInf {x | Eligible n x} := by
  conv_lhs => rw [a.eq_def]
  rw [dif_neg (not_le_of_gt hn)]
  congr 1
  ext x
  unfold Eligible
  constructor
  · rintro ⟨hx,hf,hc,i,hi,hin,hg⟩
    exact ⟨hx, fun j hj hjn => hf ⟨j,hjn⟩ hj, hc, i,hi,hin,hg⟩
  · rintro ⟨hx,hf,hc,i,hi,hin,hg⟩
    exact ⟨hx, fun j hj => hf j hj j.isLt, hc, ⟨i,by omega⟩,hi,hin,hg⟩

private theorem selected {n : ℕ} (hn : 3 < n) : Eligible n (a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpos : ∀ i, 0 < i → i < n → 0 < a i := by
      intro i hi hin
      by_cases h : i ≤ 3
      · simpa [seed h] using hi
      · exact (ih i hin (by omega)).1
    have hn2 : 1 < a (n-2) := by
      by_cases h : n-2 ≤ 3
      · rw [seed h]
        omega
      · have hp := hpos (n-2) (by omega) (by omega)
        have hf := (ih (n-2) (by omega) (by omega)).2.1 1 (by decide) (by omega)
        rw [seed (by decide : 1 ≤ 3)] at hf
        omega
    have hc : (a (n-2)).Coprime (a (n-1)) := by
      by_cases h : n-1 ≤ 3
      · have he : n = 4 := by omega
        subst n
        simpa only [show 4-2=2 by decide, show 4-1=3 by decide,
          seed (by decide : 2 ≤ 3), seed (by decide : 3 ≤ 3)] using (by decide : Nat.Coprime 2 3)
      · have hh := (ih (n-1) (by omega) (by omega)).2.2.1
        simpa only [show n-1-1=n-2 by omega] using hh.symm
    let M := (∑ i : Fin n, a i) + 1
    let y := a (n-2) * (1 + M * a (n-1))
    have hypos : 0 < y := by
      dsimp [y]
      positivity
    have hg : Nat.Coprime (1+M*a (n-1)) (a (n-1)) := by
      rw [Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left _
    have hlarge : M ≤ y := by
      have hm := hpos (n-1) (by omega) (by omega)
      calc
        M = M * 1 := (mul_one _).symm
        _ ≤ M * a (n-1) := Nat.mul_le_mul_left _ hm
        _ ≤ 1 + M * a (n-1) := by omega
        _ ≤ y := by
          dsimp [y]
          simpa using Nat.mul_le_mul_right (1+M*a (n-1)) (show 1 ≤ a (n-2) by omega)
    have hy : Eligible n y := by
      refine ⟨hypos, ?_, hc.mul_left hg, n-2, by omega, by omega, ?_⟩
      · intro i _ hi he
        have hl : a i ≤ ∑ j : Fin n, a j :=
          Finset.single_le_sum (f := fun j : Fin n => a j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ ⟨i,hi⟩)
        dsimp [M] at hlarge
        omega
      · have hd : a (n-2) ∣ y.gcd (a (n-2)) :=
          Nat.dvd_gcd (dvd_mul_right _ _) dvd_rfl
        exact hn2.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hypos) hd)
    rw [rule hn]
    exact Nat.sInf_mem (s := {x | Eligible n x}) ⟨y,hy⟩

private theorem minimal {n x : ℕ} (hn : 3 < n) (hx : Eligible n x) : a n ≤ x := by
  rw [rule hn]
  exact Nat.sInf_le hx

private theorem pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  by_cases h : n ≤ 3
  · simpa [seed h] using hn
  · exact (selected (by omega)).1

private theorem injective : Function.Injective a := by
  have hne (i j : ℕ) (hij : i < j) : a i ≠ a j := by
    by_cases hi : i = 0
    · subst i
      rw [seed (by decide : 0 ≤ 3)]
      exact (pos hij).ne
    by_cases hj : j ≤ 3
    · rw [seed (by omega : i ≤ 3), seed hj]
      omega
    · exact (selected (by omega : 3 < j)).2.1 i (by omega) hij
  intro i j h
  rcases lt_trichotomy i j with hh | hh | hh
  · exact (hne i j hh h).elim
  · exact hh
  · exact (hne j i hh h.symm).elim

private theorem adjacent {n : ℕ} (hn : 0 < n) : (a (n+1)).Coprime (a n) := by
  by_cases h : 3 < n+1
  · simpa using (selected h).2.2.1
  · have hn2 : n ≤ 2 := by omega
    interval_cases n <;> simp only [seed (by decide : 1 ≤ 3), seed (by decide : 2 ≤ 3),
      seed (by decide : 3 ≤ 3)] <;> decide

private theorem gcd_gt {p x y : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hpx : p ∣ x) (hpy : p ∣ y) : 1 < x.gcd y :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd hpx hpy))

private theorem not_prev_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p ∣ a (n+1)) : ¬ p ∣ a n := by
  intro h
  have h' := Nat.dvd_gcd hd h
  rw [show (a (n+1)).gcd (a n) = 1 from adjacent hn] at h'
  exact hp.not_dvd_one h'

private theorem prime_eligible {p i n : ℕ} (hp : p.Prime)
    (hi : 0 < i) (hin : i+2 ≤ n) (hd : p ∣ a i)
    (hn : ¬p ∣ a (n-1)) (hf : ∀ j, 0 < j → j < n → a j ≠ p) :
    Eligible n p :=
  ⟨hp.pos, hf, hp.coprime_iff_not_dvd.mpr hn, i, hi, hin, gcd_gt hp hp.pos dvd_rfl hd⟩

private theorem arbitrarily_large_values (B : ℕ) : ∃ N, ∀ n ≥ N, B < a n := by
  simpa [Filter.eventually_atTop] using
    injective.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop B)

private theorem fresh_predecessor {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ m, N ≤ m ∧ 0 < m ∧ ¬p ∣ a m := by
  by_cases h : p ∣ a (N+1)
  · refine ⟨N+2, by omega, by omega, ?_⟩
    intro h'
    exact not_prev_dvd hp (show 0 < N+1 by omega) h' h
  · exact ⟨N+1,by omega,by omega,h⟩

private theorem prime_factor_appears {p : ℕ} (hp : p.Prime) :
    ∃ i, 0 < i ∧ p ∣ a i := by
  by_contra! h
  obtain ⟨N,hN⟩ := arbitrarily_large_values (2*p)
  obtain ⟨m,hm,hm0,hm2⟩ := fresh_predecessor Nat.prime_two (max N 4)
  have H : Eligible (m+1) (2*p) := by
    refine ⟨Nat.mul_pos (by decide) hp.pos, ?_, ?_, 2, by decide, by omega, ?_⟩
    · intro i hi hin he
      have hd : p ∣ a i := he ▸ dvd_mul_left p 2
      exact h i hi hd
    · rw [Nat.add_sub_cancel]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hm2).mul_left
        (hp.coprime_iff_not_dvd.mpr (h m hm0))
    · rw [seed (by decide : 2 ≤ 3)]
      exact gcd_gt Nat.prime_two (Nat.mul_pos (by decide) hp.pos) (dvd_mul_right 2 p) dvd_rfl
  exact (not_lt_of_ge (minimal (by omega) H)) (hN (m+1) (by omega))

private theorem prime_appears {p : ℕ} (hp : p.Prime) : ∃ i, 0 < i ∧ a i = p := by
  obtain ⟨i,hi,hd⟩ := prime_factor_appears hp
  by_contra! h
  obtain ⟨N,hN⟩ := arbitrarily_large_values p
  obtain ⟨m,hm,hm0,hmP⟩ := fresh_predecessor hp (max (max N 4) (i+1))
  have H : Eligible (m+1) p := prime_eligible hp hi (by omega) hd (by simpa using hmP)
    (fun j hj _ => h j hj)
  exact (not_lt_of_ge (minimal (by omega) H)) (hN (m+1) (by omega))

private theorem index_gt_three {p n : ℕ} (hp : 3 < p) (hn : 0 < n)
    (h : p ∣ a n) : 3 < n := by
  by_contra! H
  rw [seed H] at h
  have := Nat.le_of_dvd hn h
  omega

private theorem factor_before_prime {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hj : 0 < j) (h : a j = p) : ∃ i, 0 < i ∧ i+2 ≤ j ∧ p ∣ a i := by
  have hj3 := index_gt_three hp3 hj (h ▸ dvd_rfl)
  obtain ⟨i,hi,hij,hg⟩ := (selected hj3).2.2.2
  rw [h] at hg
  refine ⟨i,hi,hij,?_⟩
  by_contra hn
  have he : p.Coprime (a i) := hp.coprime_iff_not_dvd.mpr hn
  exact (ne_of_gt hg) he

private theorem at_most_one {p i j t : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (ht : a t = p) (hi : 0 < i) (hj : 0 < j) (hit : i < t) (hjt : j < t)
    (hpi : p ∣ a i) (hpj : p ∣ a j) : i = j := by
  have aux (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (huv : u < v) (hvt : v < t)
      (hpu : p ∣ a u) (hpv : p ∣ a v) : False := by
    have hv3 := index_gt_three hp3 hv hpv
    have hn : ¬p ∣ a (v-1) := by
      have he : v-1+1=v := by omega
      exact not_prev_dvd hp (by omega) (he ▸ hpv)
    have huv2 : u+2 ≤ v := by
      by_contra! hh
      have he : v-1=u := by omega
      exact hn (he ▸ hpu)
    have hf : ∀ w, 0 < w → w < v → a w ≠ p := by
      intro w hw hwv he
      have eq := injective (he.trans ht.symm)
      omega
    have hm := minimal hv3 (prime_eligible hp hu huv2 hpu hn hf)
    have hle := Nat.le_of_dvd (pos hv) hpv
    have eq := injective ((Nat.le_antisymm hm hle).trans ht.symm)
    omega
  rcases lt_trichotomy i j with hh | hh | hh
  · exact (aux i j hi hj hh hjt hpi hpj).elim
  · exact hh
  · exact (aux j i hj hi hh hit hpj hpi).elim

private theorem factor_order {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hn : 0 < n) (hdq : q ∣ a n) : ∃ i, 0 < i ∧ i < n ∧ p ∣ a i := by
  by_cases hq3 : q ≤ 3
  · have hp2 := hp.two_le
    have he : p = 2 := by omega
    have he' : q = 3 := by omega
    subst p
    subst q
    refine ⟨2, by decide, ?_, by rw [seed (by decide : 2 ≤ 3)]⟩
    by_contra! H
    rw [seed (by omega : n ≤ 3)] at hdq
    have := Nat.le_of_dvd hn hdq
    omega
  by_contra! H
  have hExists : ∃ j, 0 < j ∧ q ∣ a j := ⟨n,hn,hdq⟩
  let j := Nat.find hExists
  obtain ⟨hj,hqj⟩ := Nat.find_spec hExists
  have hjn : j ≤ n := Nat.find_min' hExists ⟨hn,hdq⟩
  have hj3 := index_gt_three (by omega : 3 < q) hj hqj
  have hp_before (i : ℕ) (hi : 0 < i) (hij : i < j) : ¬p ∣ a i :=
    H i hi (by omega)
  have hq_before (i : ℕ) (hi : 0 < i) (hij : i < j) : ¬q ∣ a i := by
    intro h
    exact (Nat.find_min hExists hij) ⟨hi,h⟩
  obtain ⟨m,hm⟩ := hqj
  have hm0 : 0 < m := by
    by_contra! hh
    have he : m = 0 := by omega
    have hjpos := pos hj
    rw [hm, he, mul_zero] at hjpos
    omega
  obtain ⟨_,_,hc,i,hi,hij,hg⟩ := selected hj3
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  have hri := hd.trans (Nat.gcd_dvd_right _ _)
  have hrj := hd.trans (Nat.gcd_dvd_left _ _)
  have hrq : r ≠ q := by
    rintro rfl
    exact hq_before i hi (by omega) hri
  rw [hm] at hrj
  have hrm : r ∣ m := (hr.dvd_mul.mp hrj).resolve_left
    (fun h => hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h))
  have hpm : 0 < p*m := Nat.mul_pos hp.pos hm0
  have Hx : Eligible j (p*m) := by
    refine ⟨hpm, ?_, ?_, i, hi,hij,gcd_gt hr hpm (hrm.trans (dvd_mul_left m p)) hri⟩
    · intro u hu huj he
      have h : p ∣ a u := he ▸ dvd_mul_right p m
      exact hp_before u hu huj h
    · have hm' : m.Coprime (a (j-1)) := hc.of_dvd_left (by rw [hm]; exact dvd_mul_left m q)
      exact (hp.coprime_iff_not_dvd.mpr (hp_before (j-1) (by omega) (by omega))).mul_left hm'
  have hless := Nat.mul_lt_mul_of_pos_right hpq hm0
  rw [← hm] at hless
  exact (not_lt_of_ge (minimal hj3 Hx)) hless

private theorem prime_order {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hi : 0 < i) (hj : 0 < j) (hip : a i = p) (hjq : a j = q) : i < j := by
  by_cases hp3 : p ≤ 3
  · have he : i = p := injective (hip.trans (seed hp3).symm)
    by_contra! h
    have hseed := seed (show j ≤ 3 by omega)
    omega
  have hq3 : 3 < q := by omega
  by_contra! h
  have hji : j < i := by
    by_contra! h'
    have he : i = j := by omega
    rw [he, hjq] at hip
    omega
  obtain ⟨u,hu,huj,hqu⟩ := factor_before_prime hq hq3 hj hjq
  obtain ⟨v,hv,hvu,hpv⟩ := factor_order hp hq hpq hu hqu
  have hpnot : ¬p ∣ a (j-1) := by
    intro H
    have he := at_most_one hp (by omega) hip hv (by omega : 0 < j-1) (by omega)
      (by omega) hpv H
    omega
  have hf : ∀ w, 0 < w → w < j → a w ≠ p := by
    intro w _ hw he
    have heq := injective (he.trans hip.symm)
    omega
  have hj3 : 3 < j := by omega
  have hpelig := prime_eligible hp hv (show v+2 ≤ j by omega) hpv hpnot hf
  have hle := minimal hj3 hpelig
  omega

end OMA.A373390

open OMA.A373390

theorem OMA.solution : type_of% @OMA.S_oeis_a373390.main := by
  constructor
  · intro p hp hp3
    refine ⟨prime_appears hp, ?_⟩
    intro j hj hjp
    obtain ⟨i,hi,hij,hpi⟩ := factor_before_prime hp hp3 hj hjp
    exact ⟨i, ⟨hi,by omega,hpi⟩,
      fun k hk => at_most_one hp hp3 hjp hk.1 hi hk.2.1 (by omega) hk.2.2 hpi⟩
  · intro p q hp hq hpq
    exact ⟨fun _ _ hi hj hp' hq' => prime_order hp hq hpq hi hj hp' hq',
      fun _ hj hd => factor_order hp hq hpq hj hd⟩
