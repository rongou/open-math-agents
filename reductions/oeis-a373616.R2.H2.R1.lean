import OMAReductions.R_oeis_a373616_R2

/-!
Even 13-gonal indices give a permutation modulo each power of two.
For d the largest such power with 22d² ≤ n, the remainder is d times
an integer below 88d. Take its largest divisor u ≤ d. If the final
cofactor exceeds du, then u ≤ 9 and that cofactor must be prime.
-/

namespace OMA.R_oeis_a373616_R2_H2_R1

def H1 : Prop := ∀ n a t u q : ℕ, 10^8 < n →
    22 * (2^a)^2 ≤ n → n < 88 * (2^a)^2 → t < 2^a →
    q.Prime → 2^a*u < q → n = 2^a*u*q + t*(22*t-9) →
    u = 1 →
    ∃ k a u v : ℕ, 0 < u ∧ 0 < v ∧
    (∀ q : ℕ, q.Prime → q ∣ u → q ≤ (∑ j ∈ (2 ^ a : ℕ).divisors, j) + 1) ∧
    (∀ q : ℕ, q.Prime → q ∣ v → q ≤ (∑ j ∈ ((2 ^ a : ℕ) * u).divisors, j) + 1) ∧
    n = 2 ^ a * u * v + k * (11 * k - 9) / 2

def H2 : Prop := ∀ n a t u q : ℕ, 10^8 < n →
    22 * (2^a)^2 ≤ n → n < 88 * (2^a)^2 → t < 2^a →
    q.Prime → 2^a*u < q → n = 2^a*u*q + t*(22*t-9) →
    2 ≤ u → u ≤ 9 →
    ∃ k a u v : ℕ, 0 < u ∧ 0 < v ∧
    (∀ q : ℕ, q.Prime → q ∣ u → q ≤ (∑ j ∈ (2 ^ a : ℕ).divisors, j) + 1) ∧
    (∀ q : ℕ, q.Prime → q ∣ v → q ≤ (∑ j ∈ ((2 ^ a : ℕ) * u).divisors, j) + 1) ∧
    n = 2 ^ a * u * v + k * (11 * k - 9) / 2

section Proof

private lemma lift_even (a n : ℕ) :
    ∃ t < 2^a, t*(22*t-9) ≡ n [MOD 2^a] := by
  let d := 2^a
  have hd : 0 < d := by unfold d; positivity
  let f : Fin d → Fin d := fun i => ⟨(i.val*(22*i.val-9)) % d, Nat.mod_lt _ hd⟩
  have inj : Function.Injective f := by
    intro i j hij
    have H : i.val*(22*i.val-9) ≡ j.val*(22*j.val-9) [MOD d] := congrArg Fin.val hij
    by_cases h : i.val+j.val = 0
    · exact Fin.ext (by omega)
    let c := 22*(i.val+j.val)-9
    have hc : Odd c := by rw [← Nat.not_even_iff_odd, Nat.even_iff]; unfold c; omega
    have eq : i.val*(22*i.val-9) + j.val*c = j.val*(22*j.val-9) + i.val*c := by
      have aux (x : ℕ) : x*(22*x-9)+9*x = 22*x*x := by
        by_cases hx : x = 0
        · simp [hx]
        rw [mul_comm 9 x, ← mul_add, Nat.sub_add_cancel (by omega)]
        ring
      have hc' : c+9 = 22*(i.val+j.val) := by unfold c; omega
      nlinarith only [aux i.val, aux j.val, congrArg (fun z => i.val*z) hc',
        congrArg (fun z => j.val*z) hc']
    have hmul : j.val*c ≡ i.val*c [MOD d] := H.add_left_cancel (by rw [eq])
    have hmod : j.val ≡ i.val [MOD d] :=
      Nat.ModEq.cancel_right_of_coprime (hc.coprime_two_left.pow_left a).gcd_eq_one hmul
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hmod.symm)
  obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp inj) ⟨n%d, Nat.mod_lt _ hd⟩
  exact ⟨i.val, i.isLt, congrArg Fin.val hi⟩

private lemma big_divisor (d w : ℕ) (hd : 1024 ≤ d) (hw : 0 < w) (hb : w < 88*d) :
    ∃ u v : ℕ, w = u*v ∧ 0 < u ∧ u ≤ d ∧ 0 < v ∧
      (v ≤ d*u ∨ (u ≤ 9 ∧ v.Prime ∧ d*u < v)) := by
  let u := Nat.findGreatest (fun z => z ∣ w) d
  have hu : 1 ≤ u := Nat.le_findGreatest (by omega : 1 ≤ d) (one_dvd w)
  have hud : u ≤ d := Nat.findGreatest_le _
  have hdiv : u ∣ w := Nat.findGreatest_spec (P := fun z => z ∣ w) (by omega : 1 ≤ d) (one_dvd w)
  obtain ⟨v,hv⟩ := hdiv
  have hvp : 0 < v := Nat.pos_of_ne_zero (by intro h; simp [h] at hv; omega)
  refine ⟨u,v,hv,hu,hud,hvp,?_⟩
  by_cases h : v ≤ d*u
  · exact Or.inl h
  have hlt := Nat.lt_of_not_ge h
  have hsmall : u ≤ 9 := by
    by_contra! hu10
    nlinarith only [Nat.mul_lt_mul_of_pos_left hlt hu, hv, hb,
      Nat.mul_le_mul_left d (show 100 ≤ u*u by nlinarith), hd]
  refine Or.inr ⟨hsmall, ?_, hlt⟩
  by_contra hcomp
  have hs := Nat.minFac_sq_le_self hvp hcomp
  have hsize : u * v.minFac ≤ d := by
    have h1 : u*v.minFac^2 ≤ u*v := Nat.mul_le_mul_left u hs
    have h2 : (u*v.minFac)^2 ≤ 9*(88*d) := by
      rw [mul_pow, sq u, mul_assoc]
      exact Nat.mul_le_mul hsmall (by omega)
    nlinarith
  have hmax : u * v.minFac ≤ u := Nat.le_findGreatest hsize
    (show u*v.minFac ∣ w by rw [hv]; exact Nat.mul_dvd_mul_left u (Nat.minFac_dvd v))
  have hm := (Nat.minFac_prime (show v ≠ 1 by nlinarith)).two_le
  nlinarith

private lemma self_sum (m : ℕ) (hm : 0 < m) : m ≤ ∑ j ∈ m.divisors, j :=
  Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i)
    (Nat.mem_divisors.mpr ⟨dvd_refl m, hm.ne'⟩)

theorem main : H1 → H2 → OMA.R_oeis_a373616_R2.H2 := by
  intro one few n hn
  obtain ⟨a, hlo, hhi⟩ := exists_nat_pow_near (show 1 ≤ n/22 by omega) (show 1 < (4:ℕ) by decide)
  rw [pow_succ] at hhi
  have eq : 4^a = (2^a : ℕ)^2 := by rw [← pow_mul, mul_comm a, pow_mul]; norm_num
  rw [eq] at hlo hhi
  let d := 2^a
  have low : 22*d^2 ≤ n := by unfold d; omega
  have high : n < 88*d^2 := by unfold d; omega
  have hd : 1024 ≤ d := by nlinarith
  obtain ⟨t,ht,hm⟩ := lift_even a n
  change t < d at ht
  have hlt : t*(22*t-9) < n := by
    nlinarith [Nat.mul_le_mul_left t (Nat.sub_le (22*t) 9)]
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hm
  change n - t*(22*t-9) = d*w at hw
  have hw0 : 0 < w := by by_contra! h; simp [show w = 0 by omega] at hw; omega
  have hwb : w < 88*d := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
    nlinarith [show d*w ≤ n by omega]
  obtain ⟨u,v,hwu,hu,hud,hv,hcase⟩ := big_divisor d w hd hw0 hwb
  have hn' : n = d*u*v+t*(22*t-9) := by rw [mul_assoc, ← hwu]; omega
  rcases hcase with h | ⟨h9,hprime,hgt⟩
  · refine ⟨2*t,a,u,v,hu,hv,?_,?_,?_⟩
    · intro q _ hq
      exact (Nat.le_of_dvd hu hq).trans (hud.trans (Nat.le_succ_of_le (self_sum d (by omega))))
    · intro q _ hq
      exact (Nat.le_of_dvd hv hq).trans (h.trans (Nat.le_succ_of_le (self_sum (d*u) (by positivity))))
    · rw [show 11*(2*t) = 22*t by ring, mul_assoc 2 t, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact hn'
  · by_cases hx : u = 1
    · exact one n a t u v hn low high ht hprime hgt hn' hx
    · exact few n a t u v hn low high ht hprime hgt hn' (by omega) h9

end Proof
end OMA.R_oeis_a373616_R2_H2_R1
