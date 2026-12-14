import OMAReductions.R_oeis_a297574_R1
import Mathlib

/-! Small-index Lucas congruences for the step in @GunungApi's reduction.
The split-prime input is the merged proof by @7fff-zip (PR 180560).
The prime-lifting lemma adapts @GunungApi's CRT argument (PR 129632).
The finite-image bound, the unit-trace argument and the exceptional-index analysis
are proved below. -/

open Function ArithmeticFunction


namespace OMA.R_oeis_a297574_R1_H3_R1

/-- Each strict loss of image consumes a prime factor of the group order. -/
theorem periodic_after_omega (n : ℕ) {G : Type*} [AddCommGroup G] [Finite G]
    (f : G →+ G) (h : cardFactors (Nat.card G) ≤ n) (x : G) :
    f^[n] x ∈ periodicPts f := by
  induction n generalizing G with
  | zero =>
    have hc : Nat.card G = 1 := by
      have hp := Nat.card_pos (α := G)
      by_contra hn
      have := cardFactors_pos_iff_one_lt.mpr (show 1 < Nat.card G by omega)
      omega
    let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hc).1
    exact (show Injective f from fun _ _ _ => Subsingleton.elim _ _).mem_periodicPts _
  | succ k ih =>
    by_cases onto : Surjective f
    · exact (Finite.injective_iff_surjective.mpr onto).mem_periodicPts _
    have proper : f.range ≠ ⊤ := by simpa [AddMonoidHom.range_eq_top] using onto
    have d := f.range.card_addSubgroup_dvd_card
    obtain ⟨c, hc⟩ := d
    have hc0 := Nat.card_pos (α := G)
    have hc1 : 1 < c := by
      by_contra! hle
      interval_cases c
      · simp_all
      · exact proper (f.range.eq_top_of_le_card (by simpa using hc.le))
    have hr0 := Nat.card_pos (α := f.range)
    have hlen : cardFactors (Nat.card f.range) ≤ k := by
      rw [hc, cardFactors_mul (by omega) (by omega)] at h
      have := cardFactors_pos_iff_one_lt.mpr hc1
      omega
    let r : f.range →+ f.range := f.rangeRestrict.comp f.range.subtype
    have sem : Semiconj (Subtype.val : f.range → G) r f := fun _ => rfl
    have hx := sem.mapsTo_periodicPts (ih r hlen (f.rangeRestrict x))
    rw [sem.iterate_right k (f.rangeRestrict x)] at hx
    simpa [iterate_succ_apply] using hx


/-- For a unit trace, determinant nilpotence by time n already forces periodicity. -/
theorem periodic_of_unit_trace {R : Type*} [CommRing R] [Finite R]
    (a b : R) (n : ℕ) (ha : IsUnit a) (hb : b^n = 0)
    (f : (R × R) →+ (R × R)) (hf : ∀ z, f z = (z.2, a*z.2-b*z.1)) (x : R × R) :
    f^[n] x ∈ periodicPts f := by
  let g (z : R × R) := (a*z.1-z.2, b*z.1)
  have gf (z : R × R) : g (f z) = (b*z.1, b*z.2) := by
    rw [hf]
    apply Prod.ext <;> dsimp [g] <;> ring
  have comm : Function.Commute g f := by
    intro z
    rw [gf, hf]
    apply Prod.ext <;> dsimp [g] <;> ring
  have both (k : ℕ) (z : R × R) :
      (g ∘ f)^[k] z = (b^k*z.1,b^k*z.2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', ih, comp_apply, gf]
      apply Prod.ext <;> dsimp <;> ring
  let e : AddMonoid.End (R × R) := f
  let en : AddMonoid.End (R × R) := e ^ n
  let V := (show (R × R) →+ (R × R) from en).range
  have vanish (z : V) : g^[n] z.val = 0 := by
    obtain ⟨y,hy⟩ := z.property
    change f^[n] y = z.val at hy
    change g^[n] z.val = (0,0)
    simpa [comm.comp_iterate, hy, hb] using both n y
  have closed (z : V) : f z.val ∈ V := by
    obtain ⟨y,hy⟩ := z.property
    refine ⟨f y, ?_⟩
    change f^[n] (f y) = f z.val
    rw [← iterate_succ_apply,iterate_succ_apply']
    exact congrArg f hy
  let r : V → V := fun z => ⟨f z.val, closed z⟩
  have rinj : Injective r := by
    intro u v huv
    have hz : f (u-v).val = 0 := by
      change f (u.val-v.val) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val huv)
    let z := (u-v).val
    have he : z.2 = 0 := by simpa [hf,z] using congrArg Prod.fst hz
    have hbz : b*z.1 = 0 := by
      have hh := congrArg Prod.snd hz
      rw [hf] at hh
      change a*z.2-b*z.1 = 0 at hh
      simpa [he] using hh
    have git (i : ℕ) : g^[i] z = (a^i*z.1,0) := by
      induction i with
      | zero => simpa [he] using (Prod.mk.eta (p := z)).symm
      | succ i ih =>
        rw [iterate_succ_apply', ih]
        apply Prod.ext
        · dsimp [g]; ring
        · dsimp [g]; rw [mul_left_comm,hbz,mul_zero]
    have gz : a^n*z.1 = 0 := by
      have hh := vanish (u-v)
      change g^[n] z = 0 at hh
      rw [git] at hh
      exact congrArg Prod.fst hh
    have hz0 : z = 0 := Prod.ext ((ha.pow n).mul_right_inj.mp (gz.trans (mul_zero _).symm)) he
    exact sub_eq_zero.mp (Subtype.ext hz0 : u-v = 0)
  have sem : Semiconj (Subtype.val : V → R × R) r f := fun _ => rfl
  exact sem.mapsTo_periodicPts (rinj.mem_periodicPts (⟨f^[n] x, x, rfl⟩ : V))

/-- Past the image-chain bound the scalar Lucas recurrence is periodic mod q. -/
theorem period_of_companion (A B : ℤ) (w : ℕ → ℤ)
    (hw : ∀ i, w (i+2) = A*w (i+1)-B*w i) (q n : ℕ) [NeZero q]
    (hgood : 2 * cardFactors q ≤ n ∨ IsUnit (B : ZMod q) ∨
      (IsUnit (A : ZMod q) ∧ (B : ZMod q)^n = 0)) :
    ∃ T > 0, ∀ j, w (n + T*j) ≡ w n [ZMOD (q : ℤ)] := by
  let G := ZMod q × ZMod q
  let f : G →+ G :=
    { toFun := fun z => (z.2, (A : ZMod q)*z.2 - (B : ZMod q)*z.1)
      map_zero' := by apply Prod.ext <;> change _ = (0 : ZMod q) <;> simp
      map_add' := by
        intro x y
        apply Prod.ext
        · rfl
        · change _ * (x.2+y.2) - _ * (x.1+y.1) = _
          change _ = ((A : ZMod q)*x.2 - (B : ZMod q)*x.1) + ((A : ZMod q)*y.2 - (B : ZMod q)*y.1)
          ring }
  let x : G := ((w 0 : ZMod q), (w 1 : ZMod q))
  have iter (i : ℕ) : f^[i] x = ((w i : ZMod q), (w (i+1) : ZMod q)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', ih]
      change (_, _) = (_, _)
      congr 1
      rw [hw i]
      push_cast
      rfl
  have hc : Nat.card G = q ^ 2 := by simp [G, Nat.card_eq_fintype_card, pow_two]
  have hperiod : f^[n] x ∈ periodicPts f := by
    rcases hgood with hlen | hB | ⟨hA,hB⟩
    · exact periodic_after_omega n f (by rwa [hc, cardFactors_pow]) x
    · have inj : Injective f := by
        intro z y he
        have h2 : z.2 = y.2 := congrArg Prod.fst he
        have h1 := congrArg Prod.snd he
        change (A : ZMod q)*z.2 - (B : ZMod q)*z.1 = (A : ZMod q)*y.2 - (B : ZMod q)*y.1 at h1
        rw [h2] at h1
        exact Prod.ext (hB.mul_right_inj.mp (sub_right_inj.mp h1)) h2
      exact inj.mem_periodicPts _
    · exact periodic_of_unit_trace _ _ n hA hB f (fun _ => rfl) x
  obtain ⟨T,hT,h⟩ := mem_periodicPts.mp hperiod
  refine ⟨T, hT, fun j => ?_⟩
  have hfull : f^[n + T*j] x = f^[n] x := by
    rw [Nat.add_comm, iterate_add_apply]
    exact h.mul_const j
  rw [iter, iter] at hfull
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst hfull)

theorem unit_cast_of_not_dvd {p e : ℕ} (hp : p.Prime) (he : 0 < e) (a : ℤ)
    (h : ¬ (p : ℤ) ∣ a) : IsUnit (a : ZMod (p^e)) := by
  obtain hpos | hneg := Int.natAbs_eq a
  · rw [hpos] at h ⊢
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp he (a := a.natAbs)).mpr
      (fun hh => h (by exact_mod_cast hh))
  · rw [hneg] at h ⊢
    have hh : ¬ p ∣ a.natAbs := by
      intro hd
      exact h (dvd_neg.mpr (by exact_mod_cast hd))
    simpa using ((ZMod.isUnit_natCast_iff_not_dvd_pow hp he (a := a.natAbs)).mpr hh).neg

/-- Two steps add one factor p to every value when p divides both coefficients. -/
theorem nil_tail (A B : ℤ) (w : ℕ → ℤ)
    (hw : ∀ i, w (i+2) = A*w (i+1)-B*w i) (p : ℤ) (hA : p ∣ A) (hB : p ∣ B)
    (k j : ℕ) : p^k ∣ w (2*k+j) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+j = (2*k+j)+2 by omega, hw, pow_succ']
    apply dvd_sub
    · simpa [Nat.add_assoc] using mul_dvd_mul hA (ih (j+1))
    · exact mul_dvd_mul hB (ih j)

/-- Over the prime power p^e, only a transient nonzero term can escape the period argument. -/
theorem local_period (A B : ℤ) (w : ℕ → ℤ)
    (hw : ∀ i, w (i+2) = A*w (i+1)-B*w i) (p e n : ℕ) (hp : p.Prime)
    (he : 0 < e) (hen : e ≤ n) :
    (∃ T > 0, ∀ j, w (n + T*j) ≡ w n [ZMOD ((p^e : ℕ) : ℤ)]) ∨
    ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B ∧ ¬ ((p^e : ℕ) : ℤ) ∣ w n) := by
  have : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hB : (p : ℤ) ∣ B
  · by_cases hA : (p : ℤ) ∣ A
    · by_cases hw0 : ((p^e : ℕ) : ℤ) ∣ w n
      · left
        refine ⟨2*e, by omega, ?_⟩
        intro j
        cases j with
        | zero => simp
        | succ j =>
          have hind : n + 2*e*(j+1) = 2*e + (n+2*e*j) := by ring
          have hd := nil_tail A B w hw p hA hB e (n+2*e*j)
          rw [hind]
          apply Int.modEq_zero_iff_dvd.mpr _ |>.trans (Int.modEq_zero_iff_dvd.mpr hw0).symm
          exact_mod_cast hd
      · exact Or.inr ⟨hA,hB,hw0⟩
    · left
      apply period_of_companion A B w hw (p^e) n
      refine Or.inr (Or.inr ⟨unit_cast_of_not_dvd hp he A hA, ?_⟩)
      rw [← Int.cast_pow, CharP.intCast_eq_zero_iff]
      exact_mod_cast (pow_dvd_pow (p : ℤ) hen).trans (pow_dvd_pow_of_dvd hB n)
  · exact Or.inl (period_of_companion A B w hw (p^e) n
      (Or.inr (Or.inl (unit_cast_of_not_dvd hp he B hB))))

theorem small_period_or_exception (A B : ℤ) (w : ℕ → ℤ)
    (hw : ∀ i, w (i+2) = A*w (i+1)-B*w i) (n : ℕ) (hn : 0 < n) (hlt : n < 16) :
    (∃ T > 0, ∀ j, w (n + T*j) ≡ w n [ZMOD ((n^2 : ℕ) : ℤ)]) ∨
    (((n = 2 ∨ n = 4 ∨ n = 8) ∧ (2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B ∨
        n = 3 ∧ (3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B) ∧ ¬ ((n^2 : ℕ) : ℤ) ∣ w n) := by
  by_cases h2 : n = 2
  · subst n
    rcases local_period A B w hw 2 2 2 (by decide) (by decide) (by decide) with h | ⟨a,b,c⟩
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨Or.inl rfl,a,b⟩,c⟩
  by_cases h3 : n = 3
  · subst n
    rcases local_period A B w hw 3 2 3 (by decide) (by decide) (by decide) with h | ⟨a,b,c⟩
    · exact Or.inl h
    · exact Or.inr ⟨Or.inr ⟨rfl,a,b⟩,c⟩
  by_cases h4 : n = 4
  · subst n
    rcases local_period A B w hw 2 4 4 (by decide) (by decide) (by decide) with h | ⟨a,b,c⟩
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨Or.inr (Or.inl rfl),a,b⟩,c⟩
  by_cases h8 : n = 8
  · subst n
    rcases local_period A B w hw 2 6 8 (by decide) (by decide) (by decide) with h | ⟨a,b,c⟩
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨Or.inr (Or.inr rfl),a,b⟩,c⟩
  left
  by_cases h6 : n = 6
  · subst n
    obtain ⟨S,hS,hs⟩ := period_of_companion A B w hw 4 6 (Or.inl (by rw [cardFactors_apply]; decide +kernel))
    obtain ⟨T,hT,ht⟩ := period_of_companion A B w hw 9 6 (Or.inl (by rw [cardFactors_apply]; decide +kernel))
    refine ⟨S*T, Nat.mul_pos hS hT, fun j => ?_⟩
    apply (Int.modEq_and_modEq_iff_modEq_mul (m := (4 : ℤ)) (n := (9 : ℤ)) (by decide)).mp
    exact ⟨by simpa [Nat.mul_assoc] using hs (T*j), by simpa [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using ht (S*j)⟩
  have : NeZero (n^2) := ⟨pow_ne_zero _ hn.ne'⟩
  apply period_of_companion A B w hw (n^2) n
  left
  rw [cardFactors_pow,cardFactors_apply]
  interval_cases n <;> first | contradiction | decide +kernel

private theorem lift_period (w : ℕ → ℤ) (n T K : ℕ)
    (hn : 0 < n) (hT : 0 < T) (hK : 0 < K)
    (periodic : ∀ j : ℕ, w (n + T*j) ≡ w n [ZMOD ((n^2 : ℕ) : ℤ)])
    (prime_step : ∀ p : ℕ, p.Prime → p ≡ 1 [MOD K] →
      w (n * p) ≡ w n [ZMOD (p : ℤ)]) :
    Set.Infinite {m : ℕ | 0 < m ∧ w m ≡ w n [ZMOD ((m : ℤ) * n)]} := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨p, hprime, hlarge, hp⟩ :=
    Nat.exists_prime_gt_modEq_one (k := T * K) (max n b) (Nat.ne_of_gt (Nat.mul_pos hT hK))
  have hnlt : n < p := lt_of_le_of_lt (le_max_left _ _) hlarge
  have hblt : b < p := lt_of_le_of_lt (le_max_right _ _) hlarge
  have hpT : p ≡ 1 [MOD T] := hp.of_dvd (dvd_mul_right T K)
  have hpK : p ≡ 1 [MOD K] := hp.of_dvd (dvd_mul_left K T)
  have hnp : n * p ≡ n [MOD T] := by
    simpa only [Nat.mul_one] using hpT.mul_left n
  have hcop : p.Coprime (n ^ 2) :=
    ((hprime.coprime_iff_not_dvd).2 (fun hp_dvd => (not_le_of_gt hnlt) (Nat.le_of_dvd hn hp_dvd))).pow_right 2
  have hfrom_p := prime_step p hprime hpK
  have hnle : n ≤ n*p := Nat.le_mul_of_pos_right _ hprime.pos
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hnle).mp hnp.symm
  have heq : n*p = n + T*j := by omega
  have hfrom_n : w (n*p) ≡ w n [ZMOD ((n : ℤ)^2)] := by
    simpa [heq] using periodic j
  have hcop' : (p : ℤ).natAbs.Coprime (((n : ℤ) ^ 2).natAbs) := by
    simpa [Int.natAbs_pow] using hcop
  have hjoint := (Int.modEq_and_modEq_iff_modEq_mul hcop').1 ⟨hfrom_p, hfrom_n⟩
  have hmodulus : (p : ℤ) * (n : ℤ) ^ 2 = ((n * p : ℕ) : ℤ) * n := by
    push_cast
    ring
  rw [hmodulus] at hjoint
  have hpm : p ≤ n * p := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right p hn
  exact ⟨n * p, ⟨Nat.mul_pos hn hprime.pos, hjoint⟩, lt_of_lt_of_le hblt hpm⟩



namespace OMAa297574R1H2

open OMA.S_oeis_a297574

lemma u_ss (A B : ℤ) (n : ℕ) : u A B (n + 2) = A * u A B (n + 1) - B * u A B n := by
  rw [u]

lemma v_ss (A B : ℤ) (n : ℕ) : v A B (n + 2) = A * v A B (n + 1) - B * v A B n := by
  rw [v]

/-- Binet formulas for both Lucas sequences in a commutative ring. -/
lemma binet {R : Type*} [CommRing R] (A B : ℤ) (a b s : R) (hab : a + b = A)
    (hmul : a * b = B) (hs : a - b = s) (n : ℕ) :
    s * (u A B n : R) = a ^ n - b ^ n ∧ (v A B n : R) = a ^ n + b ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [u, v]; norm_num
  | one => simp [u, v, hab, hs]
  | more n h0 h1 =>
    rw [u_ss, v_ss]
    push_cast
    constructor
    · linear_combination (A : R) * h1.1 - (B : R) * h0.1 - (a ^ (n + 1) - b ^ (n + 1)) * hab
        + (a ^ n - b ^ n) * hmul
    · linear_combination (A : R) * h1.2 - (B : R) * h0.2 - (a ^ (n + 1) + b ^ (n + 1)) * hab
        + (a ^ n + b ^ n) * hmul

lemma two_ne_zero' (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := (Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h2
  exact hp this

end OMAa297574R1H2

open OMAa297574R1H2 OMA.S_oeis_a297574

private theorem split_prime : OMA.R_oeis_a297574_R1.H2 := by
  unfold OMA.R_oeis_a297574_R1.H2
  intro A B hD
  have hD0 : A ^ 2 - 4 * B ≠ 0 := sub_ne_zero.mpr hD
  have hDpos : 0 < (A ^ 2 - 4 * B).natAbs := Int.natAbs_pos.mpr hD0
  refine ⟨4 * (A ^ 2 - 4 * B).natAbs, by omega, ?_⟩
  intro p hp hpK n
  have := Fact.mk hp
  set D : ℤ := A ^ 2 - 4 * B with hDdef
  set K : ℕ := 4 * D.natAbs with hK
  have hK4 : 4 ≤ K := by omega
  have hp1 : p % K = 1 := by
    have := hpK
    unfold Nat.ModEq at this
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  have hp4 : p % 4 = 1 := by
    have h := Nat.mod_mod_of_dvd p (dvd_mul_right 4 D.natAbs)
    rw [← hK, hp1] at h
    omega
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hpK1 : K + 1 ≤ p := by
    have h := Nat.div_add_mod p K
    rw [hp1] at h
    rcases Nat.eq_zero_or_pos (p / K) with h0 | h0
    · rw [h0] at h
      have := hp.two_le
      omega
    · have : K ≤ K * (p / K) := Nat.le_mul_of_pos_right K h0
      omega
  have hJ : jacobiSym D p = 1 := by
    rw [jacobiSym.mod_right D hodd, ← hK, hp1, jacobiSym.one_right]
  have hDne : (D : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have h' := Int.natAbs_dvd_natAbs.mpr h
    simp only [Int.natAbs_natCast] at h'
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hD0) h'
    omega
  have hsq : IsSquare (D : ZMod p) :=
    (legendreSym.eq_one_iff p hDne).mp (by rw [jacobiSym.legendreSym.to_jacobiSym]; exact hJ)
  obtain ⟨s, hs⟩ := hsq
  have hp2 : p ≠ 2 := by omega
  have h2 := two_ne_zero' p hp2
  have hsne : s ≠ 0 := by
    rintro rfl
    apply hDne
    rw [hs, mul_zero]
  set a : ZMod p := ((A : ZMod p) + s) / 2 with ha
  set b : ZMod p := ((A : ZMod p) - s) / 2 with hb
  have hab : a + b = (A : ZMod p) := by
    rw [ha, hb]; field_simp; ring
  have hsub : a - b = s := by
    rw [ha, hb]; field_simp; ring
  have hmul : a * b = (B : ZMod p) := by
    have hD' : (D : ZMod p) = (A : ZMod p) ^ 2 - 4 * (B : ZMod p) := by
      rw [hDdef]; push_cast; ring
    rw [ha, hb]
    field_simp
    linear_combination hs - hD'
  obtain ⟨bu1, bv1⟩ := binet A B a b s hab hmul hsub (n * p)
  obtain ⟨bu2, bv2⟩ := binet A B a b s hab hmul hsub n
  have hpa : a ^ (n * p) = a ^ n := by rw [pow_mul, ZMod.pow_card]
  have hpb : b ^ (n * p) = b ^ n := by rw [pow_mul, ZMod.pow_card]
  constructor
  · rw [← ZMod.intCast_eq_intCast_iff]
    apply mul_left_cancel₀ hsne
    rw [bu1, bu2, hpa, hpb]
  · rw [← ZMod.intCast_eq_intCast_iff]
    rw [bv1, bv2, hpa, hpb]

open OMA.S_oeis_a297574 (u v)

/-- Exceptional U-indices. Both coefficients are divisible by the underlying prime. -/
def H1 : Prop := ∀ A B : ℤ, A^2 ≠ 4*B → ∀ n : ℕ,
    (((n = 2 ∨ n = 4) ∧ (2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B) ∨
      (n = 3 ∧ (3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B)) →
    ¬ ((n^2 : ℕ) : ℤ) ∣ u A B n →
    Set.Infinite {m : ℕ | 0 < m ∧ u A B m ≡ u A B n [ZMOD ((m : ℤ)*n)]}

/-- Exceptional V-indices. The obstruction is a transient nonzero term modulo n squared. -/
def H2 : Prop := ∀ A B : ℤ, A^2 ≠ 4*B → ∀ n : ℕ,
    (n = 4 ∨ n = 8) → (2 : ℤ) ∣ A → (2 : ℤ) ∣ B →
    ¬ ((n^2 : ℕ) : ℤ) ∣ v A B n →
    Set.Infinite {m : ℕ | 0 < m ∧ v A B m ≡ v A B n [ZMOD ((m : ℤ)*n)]}

/-- U at eight and V at two and three vanish modulo the required squares in the nilpotent cases. -/
theorem u_eight (a b : ℤ) : (64 : ℤ) ∣ u (2*a) (2*b) 8 := by
  refine ⟨2*a^7-6*a^5*b+5*a^3*b^2-a*b^3, ?_⟩
  norm_num [u]
  ring

theorem v_two (a b : ℤ) : (4 : ℤ) ∣ v (2*a) (2*b) 2 := by
  refine ⟨a^2-b, ?_⟩
  norm_num [v]
  ring

theorem v_three (a b : ℤ) : (9 : ℤ) ∣ v (3*a) (3*b) 3 := by
  refine ⟨3*a^3-3*a*b, ?_⟩
  norm_num [v]
  ring

theorem main : H1 → H2 → OMA.R_oeis_a297574_R1.H3 := by
  intro uexc vexc A B hD n hn hlt
  obtain ⟨K,hK,hsplit⟩ := split_prime A B hD
  constructor
  · rcases small_period_or_exception A B (u A B) (fun _ => rfl) n hn hlt with
      ⟨T,hT,h⟩ | ⟨hh,hne⟩
    · exact lift_period (u A B) n T K hn hT hK h (fun p hp hc => (hsplit p hp hc n).1)
    rcases hh with ⟨hcases,hA,hB⟩ | ⟨h3,hA,hB⟩
    · rcases hcases with h2 | h4 | h8
      · exact uexc A B hD n (Or.inl ⟨Or.inl h2,hA,hB⟩) hne
      · exact uexc A B hD n (Or.inl ⟨Or.inr h4,hA,hB⟩) hne
      · obtain ⟨a,rfl⟩ := hA
        obtain ⟨b,rfl⟩ := hB
        subst n
        exact (hne (u_eight a b)).elim
    · exact uexc A B hD n (Or.inr ⟨h3,hA,hB⟩) hne
  · rcases small_period_or_exception A B (v A B) (fun _ => rfl) n hn hlt with
      ⟨T,hT,h⟩ | ⟨hh,hne⟩
    · exact lift_period (v A B) n T K hn hT hK h (fun p hp hc => (hsplit p hp hc n).2)
    rcases hh with ⟨hcases,hA,hB⟩ | ⟨h3,hA,hB⟩
    · rcases hcases with h2 | h4 | h8
      · obtain ⟨a,rfl⟩ := hA
        obtain ⟨b,rfl⟩ := hB
        subst n
        exact (hne (v_two a b)).elim
      · exact vexc A B hD n (Or.inl h4) hA hB hne
      · exact vexc A B hD n (Or.inr h8) hA hB hne
    · obtain ⟨a,rfl⟩ := hA
      obtain ⟨b,rfl⟩ := hB
      subst n
      exact (hne (v_three a b)).elim

end OMA.R_oeis_a297574_R1_H3_R1
