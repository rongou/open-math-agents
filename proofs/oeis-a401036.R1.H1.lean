import OMAReductions.R_oeis_a401036_R1

/-!
# Almost bent powers in odd degree are coprime to the unit group order

At zero input frequency the Walsh second moment counts collisions of the
power map. Its bound excludes a kernel containing a subgroup of prime order
at least five. Neither two nor three divides the order of the unit group.

Afires（项目发起与研究协调）, @balacccpbule-ux. Proof developed with Codex.
-/

open OMA.S_oeis_a401036
open scoped Classical

namespace A401036

private theorem sign_add {N : ℕ} (u v : GaloisField 2 N) :
    sgn N (u + v) = sgn N u * sgn N v := by
  have binary : ∀ a b : ZMod 2,
      (if a + b = 0 then (1 : ℤ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
  simpa only [sgn, map_add] using
    binary (Algebra.trace (ZMod 2) _ u) (Algebra.trace (ZMod 2) _ v)

private theorem sign_one (n : ℕ) : sgn (2*n+1) 1 = -1 := by
  let F := GaloisField 2 (2*n+1)
  have h := Algebra.trace_algebraMap (R := ZMod 2) (S := F) (1 : ZMod 2)
  rw [map_one, GaloisField.finrank 2 (by omega : 2*n+1 ≠ 0)] at h
  have ht : Algebra.trace (ZMod 2) F 1 = 1 := by
    simpa [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide] using h
  change (if Algebra.trace (ZMod 2) F 1 = 0 then (1 : ℤ) else -1) = -1
  rw [ht]
  decide

private theorem orthogonal (n : ℕ) [Fintype (GaloisField 2 (2*n+1))]
    (z : GaloisField 2 (2*n+1)) :
    ∑ b : GaloisField 2 (2*n+1), sgn (2*n+1) (b*z) =
      if z = 0 then (Fintype.card (GaloisField 2 (2*n+1)) : ℤ) else 0 := by
  classical
  split_ifs with hz
  · simp [hz, sgn]
  · have h := Equiv.sum_comp (Equiv.addRight z⁻¹)
          (fun b : GaloisField 2 (2*n+1) => sgn (2*n+1) (b*z))
    change (∑ b : GaloisField 2 (2*n+1), sgn (2*n+1) ((b+z⁻¹)*z)) =
      ∑ b : GaloisField 2 (2*n+1), sgn (2*n+1) (b*z) at h
    simp only [add_mul, inv_mul_cancel₀ hz, sign_add, sign_one,
      mul_neg, mul_one, Finset.sum_neg_distrib] at h
    omega

/-- Orthogonality turns the second moment into the number of ordered collisions. -/
private theorem moment {F : Type} [Field F] [Fintype F] [CharP F 2]
    (sg : F → ℤ) (ha : ∀ u v, sg (u+v) = sg u * sg v)
    (ho : ∀ z : F, ∑ b : F, sg (b*z) = if z = 0 then (Fintype.card F : ℤ) else 0)
    (d : ℕ) : ∑ b : F, (∑ x : F, sg (b*x^d))^2 =
      (Fintype.card F : ℤ) * Nat.card {z : F × F // z.1^d = z.2^d} := by
  classical
  let w (b x y : F) := sg (b*(x^d+y^d))
  calc
    _ = ∑ b : F, ∑ x : F, ∑ y : F, w b x y := by
      simp only [w, mul_add, ha, pow_two, Finset.sum_mul, Finset.mul_sum]
      simp only [mul_comm]
    _ = ∑ x : F, ∑ y : F, ∑ b : F, w b x y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ z : F × F, if z.1^d = z.2^d then (Fintype.card F : ℤ) else 0 := by
      rw [Fintype.sum_prod_type]
      simp only [w, ho, CharTwo.add_eq_zero]
    _ = _ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
      simp [mul_comm]

/-- Multiplication by the p elements of a kernel subgroup gives distinct collisions. -/
private theorem many_collisions {F : Type} [Field F] [Fintype F] {d p : ℕ}
    (hp : p.Prime) (hd : p ∣ d) (hc : p ∣ Nat.card Fˣ) :
    Nat.card Fˣ * p ≤ Nat.card {z : F × F // z.1^d = z.2^d} := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' p hc
  let H := Subgroup.zpowers u
  have hcard : Nat.card H = p := (Nat.card_zpowers u).trans hu
  have ht (t : H) : ((t.val : Fˣ) : F)^d = 1 := by
    have hpow : t ^ d = 1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard t).trans (hcard ▸ hd))
    exact congrArg (fun s : H => ((s.val : Fˣ) : F)) hpow
  let f (a : Fˣ × H) : {z : F × F // z.1^d = z.2^d} :=
    ⟨(a.1, (a.1 : F) * (a.2.val : F)), by simp [mul_pow, ht]⟩
  have inj : Function.Injective f := by
    rintro ⟨x,t⟩ ⟨y,s⟩ he
    have hxy : x = y := Units.ext (congrArg (fun z => z.val.1) he)
    subst y
    have hts : (x : F) * (t.val : F) = (x : F) * (s.val : F) :=
      congrArg (fun z => z.val.2) he
    exact Prod.ext rfl (Subtype.ext (Units.ext (mul_left_cancel₀ x.ne_zero hts)))
  simpa only [Nat.card_prod, hcard] using Nat.card_le_card_of_injective f inj

private theorem no_small_prime (n : ℕ) {p : ℕ} (hp : p.Prime)
    (h : p ∣ 2^(2*n+1)-1) : 5 ≤ p := by
  have h2 : 2^(2*n+1) % 2 = 0 := by simp [pow_succ]
  have h3 : 2^(2*n+1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    simp
  by_contra! hlt
  have he : 1 % p = 2^(2*n+1) % p :=
    (Nat.modEq_iff_dvd' (show 1 ≤ 2^(2*n+1) from Nat.one_le_two_pow)).mpr h
  have hfour : p ≠ 4 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 4) hp
  have ht := hp.two_le
  obtain rfl | rfl : p = 2 ∨ p = 3 := by omega
  · rw [h2] at he
    exact (by decide : ¬ 1 % 2 = 0) he
  · rw [h3] at he
    exact (by decide : ¬ 1 % 3 = 2) he

theorem coprime_of_ab (n d : ℕ) (hab : IsAB (2*n+1) d) :
    d.Coprime (2^(2*n+1)-1) := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  let F := GaloisField 2 (2*n+1)
  let : Fintype F := Fintype.ofFinite F
  let q := Fintype.card F
  have hq : q = 2^(2*n+1) := by
    exact (Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 _ (by omega)))
  have hu : Nat.card Fˣ = q-1 := by rw [Nat.card_units, Nat.card_eq_fintype_card]
  let W (b : F) := ∑ x : F, sgn (2*n+1) (b*x^d)
  have W0 : W 0 = (q : ℤ) := by simp [W, q, sgn]
  have hW (b : F) (hb : b ≠ 0) : W b ^ 2 ≤ 2*(q : ℤ) := by
    have h := hab 0 b hb
    have bnd : |W b| ≤ (2 : ℤ)^(n+1) := by
      simpa [W, finsum_eq_sum_of_fintype, show (2*n+1+1)/2 = n+1 by omega] using h
    have hsq := mul_self_le_mul_self (abs_nonneg _) bnd
    have scale : ((2 : ℤ)^(n+1))^2 = 2*(q : ℤ) := by
      rw [hq, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, show (n+1)*2=2*n+1+1 by omega, pow_succ]
      ring
    nlinarith [sq_abs (W b)]
  have upper : (∑ b : F, W b^2) ≤ 3*(q : ℤ)^2 := by
    calc
      _ ≤ ∑ b : F, ((if b = 0 then (q : ℤ)^2 else 0) + 2*q) := by
        apply Finset.sum_le_sum
        intro b _
        by_cases hb : b = 0
        · simp [hb, W0]
        · simpa [hb] using hW b hb
      _ = _ := by simp [Finset.sum_add_distrib, q]; ring
  by_contra bad
  obtain ⟨p,hp,hpd,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have hp5 := no_small_prime n hp hpq
  let c := Nat.card {z : F × F // z.1^d = z.2^d}
  have low : (q-1)*p ≤ c := by
    rw [← hu]
    apply many_collisions hp hpd
    rwa [hu,hq]
  have qpos : 4 ≤ q := by
    rw [hq]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2*n+1))
  have lowNat : 5*(q-1) ≤ c :=
    (Nat.mul_le_mul_right (q-1) hp5).trans (by simpa [Nat.mul_comm] using low)
  have low' : (5:ℤ)*((q:ℤ)-1) ≤ c := by
    have h : (5:ℤ)*((q-1:ℕ):ℤ) ≤ c := by exact_mod_cast lowNat
    rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h
  have m : ∑ b : F, W b ^ 2 = (q : ℤ)*c :=
    moment (sgn (2*n+1)) sign_add (orthogonal n) d
  rw [m] at upper
  have q4 : (4 : ℤ) ≤ q := by exact_mod_cast qpos
  have cu : (c : ℤ) ≤ 3*q := by
    by_contra! h
    nlinarith [mul_pos (show (0 : ℤ) < q by omega) (sub_pos.mpr h)]
  omega

end A401036

theorem OMA.solution : OMA.R_oeis_a401036_R1.H1 := by
  intro n _ d _ _ hab
  exact A401036.coprime_of_ab n d hab
