import OMAStatements.S_mo_444229
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_444229

namespace OMA.X173w8

theorem ut_ext {m : ℕ} {g h : UpperTri m} (h1 : g.diag = h.diag) (h2 : g.entry = h.entry) :
    g = h := by
  cases g; cases h; simp only at h1 h2; subst h1 h2; rfl

theorem mul_diag {m : ℕ} (g h : UpperTri m) : (g * h).diag = g.diag * h.diag := rfl
theorem mul_entry {m : ℕ} (g h : UpperTri m) :
    (g * h).entry = (g.diag : ZMod m) * h.entry + g.entry := rfl
theorem inv_diag {m : ℕ} (g : UpperTri m) : g⁻¹.diag = g.diag⁻¹ := rfl
theorem inv_entry {m : ℕ} (g : UpperTri m) :
    g⁻¹.entry = -(((g.diag⁻¹ : (ZMod m)ˣ) : ZMod m) * g.entry) := rfl
theorem one_diag {m : ℕ} : (1 : UpperTri m).diag = 1 := rfl
theorem one_entry {m : ℕ} : (1 : UpperTri m).entry = 0 := rfl

theorem conj_diag {m : ℕ} (c g : UpperTri m) : (c * g * c⁻¹).diag = g.diag := by
  rw [mul_diag, mul_diag, inv_diag]; exact mul_inv_cancel_comm _ _

theorem conj_entry {m : ℕ} (c g : UpperTri m) :
    (c * g * c⁻¹).entry = (c.diag : ZMod m) * g.entry + c.entry * (1 - g.diag) := by
  rw [mul_entry, mul_entry, mul_diag, inv_entry]
  have h : ((c.diag : ZMod m)) * ((c.diag⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := Units.mul_inv _
  push_cast
  linear_combination (-(g.diag : ZMod m) * c.entry) * h

theorem unip_mul {m : ℕ} (b c : ZMod m) : unip m b * unip m c = unip m (b + c) := by
  apply ut_ext
  · exact mul_one _
  · rw [mul_entry]; simp [unip]; ring

theorem unip_zero {m : ℕ} : unip m 0 = 1 := rfl

theorem unip_inv {m : ℕ} (b : ZMod m) : (unip m b)⁻¹ = unip m (-b) := by
  apply ut_ext
  · exact inv_one
  · rw [inv_entry]; simp [unip]

theorem conj_unip {m : ℕ} (c : UpperTri m) (hc : c.diag = 1) (b : ZMod m) :
    c * unip m b * c⁻¹ = unip m b := by
  apply ut_ext
  · rw [conj_diag]
  · rw [conj_entry, hc]; simp [unip]

theorem unip_nsmul_mem {m : ℕ} (H : Subgroup (UpperTri m)) (b : ZMod m) (hb : unip m b ∈ H) :
    ∀ c : ℕ, unip m ((c : ZMod m) * b) ∈ H := by
  intro c
  induction c with
  | zero => rw [Nat.cast_zero, zero_mul, unip_zero]; exact H.one_mem
  | succ c ih =>
    have := H.mul_mem ih hb
    rw [unip_mul] at this
    convert this using 2; push_cast; ring

theorem unip_smul_mem {p n : ℕ} [NeZero (p ^ n)] (H : Subgroup (UpperTri (p ^ n)))
    (b : ZMod (p ^ n)) (hb : unip (p ^ n) b ∈ H) (r : ZMod (p ^ n)) :
    unip (p ^ n) (r * b) ∈ H := by
  have := unip_nsmul_mem H b hb r.val
  rwa [ZMod.natCast_zmod_val] at this

theorem L1 {m d z : ℕ} [NeZero m] (hd : d ∣ m)
    (h : ((d : ℕ) : ZMod m) ∣ ((z : ℕ) : ZMod m)) : d ∣ z := by
  obtain ⟨c, hc⟩ := h
  rw [← ZMod.natCast_zmod_val c, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] at hc
  exact (Nat.ModEq.dvd_iff hc hd).2 (dvd_mul_right _ _)

theorem L2 {p n k : ℕ} [NeZero (p ^ n)] (hk : k ≤ n) (b : ZMod (p ^ n)) :
    ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b ↔ p ^ k ∣ b.val := by
  constructor
  · intro h
    rw [← ZMod.natCast_zmod_val b] at h
    exact L1 (pow_dvd_pow p hk) h
  · rintro ⟨j, hj⟩
    rw [← ZMod.natCast_zmod_val b, hj, Nat.cast_mul]
    exact dvd_mul_right _ _

theorem exists_k {p n : ℕ} (hp : p.Prime) (H : Subgroup (UpperTri (p ^ n))) :
    ∃ k, k ≤ n ∧ ∀ b : ZMod (p ^ n), unip (p ^ n) b ∈ H ↔ ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hS : ∃ j, unip (p ^ n) ((p ^ j : ℕ) : ZMod (p ^ n)) ∈ H :=
    ⟨n, by rw [ZMod.natCast_self, unip_zero]; exact H.one_mem⟩
  classical
  refine ⟨Nat.find hS, Nat.find_min' hS (by rw [ZMod.natCast_self, unip_zero]; exact H.one_mem), ?_⟩
  intro b
  constructor
  · intro hb
    obtain ⟨j, hjn, hj⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right b.val (p ^ n))
    have hmem : unip (p ^ n) ((p ^ j : ℕ) : ZMod (p ^ n)) ∈ H := by
      have h1 := unip_smul_mem H b hb ((b.val.gcdA (p ^ n) : ℤ) : ZMod (p ^ n))
      convert h1 using 2
      have h2 := congrArg (fun z : ℤ => (z : ZMod (p ^ n))) (Nat.gcd_eq_gcd_ab b.val (p ^ n))
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_mul, add_zero] at h2
      rw [← hj, h2]; ring
    have hle := Nat.find_min' hS hmem
    rw [← ZMod.natCast_zmod_val b]
    have : p ^ Nat.find hS ∣ b.val :=
      (pow_dvd_pow p hle).trans (hj ▸ Nat.gcd_dvd_left b.val (p ^ n))
    obtain ⟨c, hc⟩ := this
    rw [hc, Nat.cast_mul]; exact dvd_mul_right _ _
  · rintro ⟨c, hc⟩
    rw [hc, mul_comm]
    exact unip_smul_mem H _ (Nat.find_spec hS) c

theorem uniq_k {p n : ℕ} (hp : p.Prime) (H : Subgroup (UpperTri (p ^ n))) (k k' : ℕ)
    (hk : k ≤ n) (hk' : k' ≤ n)
    (Q : ∀ b : ZMod (p ^ n), unip (p ^ n) b ∈ H ↔ ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b)
    (Q' : ∀ b : ZMod (p ^ n), unip (p ^ n) b ∈ H ↔ ((p ^ k' : ℕ) : ZMod (p ^ n)) ∣ b) :
    k' = k := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have h1 : p ^ k' ∣ p ^ k := L1 (pow_dvd_pow p hk') ((Q' _).1 ((Q _).2 dvd_rfl))
  have h2 : p ^ k ∣ p ^ k' := L1 (pow_dvd_pow p hk) ((Q _).1 ((Q' _).2 dvd_rfl))
  exact le_antisymm ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h1)
    ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h2)

end OMA.X173w8

namespace OMA.X173w8

theorem card_mult {p n k : ℕ} (hp : p.Prime) (hk : k ≤ n) :
    Nat.card {b : ZMod (p ^ n) // ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b} = p ^ (n - k) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hsplit : p ^ k * p ^ (n - k) = p ^ n := by rw [← pow_add]; congr 1; omega
  let f : Fin (p ^ (n - k)) → {b : ZMod (p ^ n) // ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b} :=
    fun j => ⟨((p ^ k * j : ℕ) : ZMod (p ^ n)), by rw [Nat.cast_mul]; exact dvd_mul_right _ _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have h := congrArg Subtype.val hij
      simp only [f] at h
      rw [ZMod.natCast_eq_natCast_iff'] at h
      have hi : p ^ k * (i : ℕ) < p ^ n := by
        rw [← hsplit]; exact Nat.mul_lt_mul_of_pos_left i.isLt hpk
      have hj : p ^ k * (j : ℕ) < p ^ n := by
        rw [← hsplit]; exact Nat.mul_lt_mul_of_pos_left j.isLt hpk
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hpk h)
    · rintro ⟨b, hb⟩
      obtain ⟨j, hj⟩ := (L2 hk b).1 hb
      have hjlt : j < p ^ (n - k) := by
        have := ZMod.val_lt b
        rw [hj, ← hsplit] at this
        exact Nat.lt_of_mul_lt_mul_left this
      refine ⟨⟨j, hjlt⟩, Subtype.ext ?_⟩
      simp only [f]
      rw [← hj, ZMod.natCast_zmod_val]
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem card_H {p n k : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hk : k ≤ n)
    (H : Subgroup (UpperTri (p ^ n)))
    (hs : ∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ H, diagProj (p ^ n) g = a)
    (Q : ∀ b : ZMod (p ^ n), unip (p ^ n) b ∈ H ↔ ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b) :
    Nat.card H = p ^ (2 * n - k - 1) * (p - 1) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let f : H →* (ZMod (p ^ n))ˣ := (diagProj (p ^ n)).comp H.subtype
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨g, hg, hga⟩ := hs a
    exact ⟨⟨g, hg⟩, hga⟩
  have h1 : Nat.card (H ⧸ f.ker) = p ^ (n - 1) * (p - 1) := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
  let e : {b : ZMod (p ^ n) // unip (p ^ n) b ∈ H} → f.ker :=
    fun b => ⟨⟨unip (p ^ n) b.1, b.2⟩, rfl⟩
  have he : Function.Bijective e := by
    constructor
    · intro x y hxy
      have := congrArg (fun z : f.ker => (z.1.1 : UpperTri (p ^ n)).entry) hxy
      exact Subtype.ext this
    · rintro ⟨⟨g, hg⟩, hker⟩
      have hd : g.diag = 1 := hker
      have hgu : g = unip (p ^ n) g.entry := ut_ext hd rfl
      refine ⟨⟨g.entry, hgu ▸ hg⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      exact hgu.symm
  have h2 : Nat.card f.ker = p ^ (n - k) := by
    rw [← Nat.card_eq_of_bijective e he, ← card_mult hp hk]
    exact Nat.card_congr (Equiv.subtypeEquivRight Q)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker, h1, h2]
  rw [mul_comm (p ^ (n - 1)), mul_assoc, ← pow_add, mul_comm]
  congr 2; omega

theorem part2_core {m : ℕ} (H : Subgroup (UpperTri m)) (d : ZMod m) (w : ZMod m)
    (hw : 2 * w = 1)
    (hσ : (⟨-1, 0⟩ : UpperTri m) ∈ H)
    (hs : ∀ a : (ZMod m)ˣ, ∃ g ∈ H, g.diag = a)
    (Q : ∀ b : ZMod m, unip m b ∈ H ↔ d ∣ b) :
    ∀ g : UpperTri m, g ∈ H ↔ d ∣ g.entry := by
  have fwd : ∀ g : UpperTri m, g ∈ H → d ∣ g.entry := by
    intro g hg
    have h1 : (⟨-1, 0⟩ : UpperTri m) * g * (⟨-1, 0⟩ : UpperTri m)⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem hσ hg) (H.inv_mem hσ)
    have h2 := H.mul_mem hg (H.inv_mem h1)
    have h3 : g * ((⟨-1, 0⟩ : UpperTri m) * g * (⟨-1, 0⟩ : UpperTri m)⁻¹)⁻¹ =
        unip m (2 * g.entry) := by
      apply ut_ext
      · rw [mul_diag, inv_diag, conj_diag]; exact mul_inv_cancel _
      · rw [mul_entry, inv_entry, conj_diag, conj_entry]
        have h := Units.mul_inv g.diag
        simp only [unip, Units.val_neg, Units.val_one]
        linear_combination (g.entry) * h
    rw [h3, Q] at h2
    have : g.entry = w * (2 * g.entry) := by linear_combination (-(g.entry)) * hw
    rw [this]; exact dvd_mul_of_dvd_right h2 _
  intro g
  refine ⟨fwd g, fun hd => ?_⟩
  obtain ⟨g0, hg0, hg0d⟩ := hs g.diag
  have hd0 := fwd g0 hg0
  have key : g = g0 * unip m (((g.diag⁻¹ : (ZMod m)ˣ) : ZMod m) * (g.entry - g0.entry)) := by
    apply ut_ext
    · rw [mul_diag, hg0d]; exact (mul_one _).symm
    · rw [mul_entry, hg0d]
      have h := Units.mul_inv g.diag
      simp only [unip]
      linear_combination (-(g.entry - g0.entry)) * h
  rw [key]
  exact H.mul_mem hg0 ((Q _).2 (dvd_mul_of_dvd_right (dvd_sub hd hd0) _))

end OMA.X173w8

namespace OMA.X173w8

theorem part1 : ∀ (p n : ℕ), Nat.Prime p → 1 ≤ n →
      ∀ (H : Subgroup (UpperTri (p ^ n))),
        (∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ H, diagProj (p ^ n) g = a) →
        (∃! k : ℕ, k ≤ n ∧
          ∀ b : ZMod (p ^ n),
            unip (p ^ n) b ∈ H ↔ ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b) ∧
        (∀ k : ℕ, k ≤ n →
          (∀ b : ZMod (p ^ n),
            unip (p ^ n) b ∈ H ↔ ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b) →
          Nat.card H = p ^ (2 * n - k - 1) * (p - 1)) ∧
        ((∃ b : ZMod (p ^ n), b ≠ 0 ∧ unip (p ^ n) b ∈ H) →
          p ^ n * (p - 1) ≤ Nat.card H) ∧
        (n = 1 → Nat.card H = p - 1 ∨ Nat.card H = p * (p - 1)) := by
  intro p n hp hn H hs
  obtain ⟨k, hk, Q⟩ := exists_k hp H
  refine ⟨⟨k, ⟨hk, Q⟩, fun k' hk' => uniq_k hp H k k' hk hk'.1 Q hk'.2⟩,
    fun k' hk' Q' => card_H hp hn hk' H hs Q', ?_, ?_⟩
  · rintro ⟨b, hb0, hb⟩
    rw [card_H hp hn hk H hs Q]
    have hkn : k ≠ n := by
      rintro rfl
      have := (Q b).1 hb
      rw [ZMod.natCast_self, zero_dvd_iff] at this
      exact hb0 this
    exact Nat.mul_le_mul_right (p - 1) (Nat.pow_le_pow_right hp.pos (by omega))
  · intro h1
    subst h1
    rw [card_H hp le_rfl hk H hs Q]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · right; norm_num
    · left; norm_num

theorem part2 : ∀ (p n : ℕ), Nat.Prime p → p ≠ 2 → 1 ≤ n →
      ∀ (H : Subgroup (UpperTri (p ^ n))),
        (∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ H, diagProj (p ^ n) g = a) →
        ∃! k : ℕ, k ≤ n ∧
          ∃ u : ZMod (p ^ n), ∀ g : UpperTri (p ^ n),
            unip (p ^ n) u * g * (unip (p ^ n) u)⁻¹ ∈ canonicalSubgroup p n k ↔ g ∈ H := by
  intro p n hp hp2 hn H hs
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  obtain ⟨k, hk, Q⟩ := exists_k hp H
  refine ⟨k, ⟨hk, ?_⟩, ?_⟩
  · obtain ⟨s, hsH, hsd⟩ := hs (-1)
    have hsd' : s.diag = -1 := hsd
    have hu : IsUnit ((2 : ℕ) : ZMod (p ^ n)) :=
      (ZMod.isUnit_iff_coprime 2 (p ^ n)).2
        (Nat.Coprime.pow_right n ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)))
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have hw' : (2 : ZMod (p ^ n)) * w = 1 := by exact_mod_cast hw
    refine ⟨-(s.entry * w), ?_⟩
    set c := unip (p ^ n) (-(s.entry * w)) with hc
    let H' : Subgroup (UpperTri (p ^ n)) := H.comap (MulAut.conj c⁻¹).toMonoidHom
    have memH' : ∀ g, g ∈ H' ↔ c⁻¹ * g * c⁻¹⁻¹ ∈ H := fun g => Iff.rfl
    have hcinv : c⁻¹ = unip (p ^ n) (s.entry * w) := by rw [hc, unip_inv, neg_neg]
    have hσ : (⟨-1, 0⟩ : UpperTri (p ^ n)) ∈ H' := by
      rw [memH']
      convert hsH using 1
      apply ut_ext
      · rw [conj_diag]; exact hsd'.symm
      · rw [conj_entry, hcinv]
        simp only [unip, Units.val_neg, Units.val_one]
        linear_combination (s.entry) * hw'
    have hs' : ∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ H', g.diag = a := by
      intro a
      obtain ⟨g, hg, hga⟩ := hs a
      refine ⟨c * g * c⁻¹, ?_, ?_⟩
      · rw [memH']; convert hg using 1; group
      · rw [conj_diag]; exact hga
    have Q' : ∀ b, unip (p ^ n) b ∈ H' ↔ ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b := by
      intro b
      rw [memH', conj_unip c⁻¹ (by rw [hcinv]; rfl), Q]
    have core := part2_core H' _ w hw' hσ hs' Q'
    intro g
    rw [show (c * g * c⁻¹ ∈ canonicalSubgroup p n k) ↔
      ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ (c * g * c⁻¹).entry from Iff.rfl, ← core, memH']
    have : c⁻¹ * (c * g * c⁻¹) * c⁻¹⁻¹ = g := by group
    rw [this]
  · rintro k' ⟨hk', u', hu'⟩
    apply uniq_k hp H k k' hk hk' Q
    intro b
    rw [← hu' (unip (p ^ n) b), conj_unip _ rfl]
    exact Iff.rfl

theorem part3 : ∀ (p n : ℕ), Nat.Prime p → 1 ≤ n →
      (∀ k : ℕ, k ≤ n →
        (∀ a : (ZMod (p ^ n))ˣ, ⟨a, 0⟩ ∈ canonicalSubgroup p n k) ∧
        (∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ canonicalSubgroup p n k, diagProj (p ^ n) g = a) ∧
        Nat.card (canonicalSubgroup p n k) = p ^ (2 * n - k - 1) * (p - 1)) ∧
      ((∃ b : ZMod (p ^ n), b ≠ 0 ∧ unip (p ^ n) b ∈ canonicalSubgroup p n (n - 1)) ∧
        Nat.card (canonicalSubgroup p n (n - 1)) = p ^ n * (p - 1)) := by
  intro p n hp hn
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hsurj : ∀ k, ∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ canonicalSubgroup p n k,
      diagProj (p ^ n) g = a := fun k a => ⟨⟨a, 0⟩, dvd_zero _, rfl⟩
  refine ⟨fun k hk => ⟨fun a => dvd_zero _, hsurj k,
    card_H hp hn hk _ (hsurj k) (fun b => Iff.rfl)⟩,
    ⟨⟨((p ^ (n - 1) : ℕ) : ZMod (p ^ n)), ?_, dvd_refl _⟩, ?_⟩⟩
  · intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h
    omega
  · rw [card_H hp hn (Nat.sub_le n 1) _ (hsurj _) (fun b => Iff.rfl)]
    congr 2; omega

theorem part4 : (∀ a : (ZMod (2 ^ 2))ˣ, ∃ g ∈ twistedSubgroup2, diagProj (2 ^ 2) g = a) ∧
      Nat.card twistedSubgroup2 = 2 ∧
      ∀ (k : ℕ), k ≤ 2 → ∀ (c : UpperTri (2 ^ 2)),
        ¬ (∀ g : UpperTri (2 ^ 2),
          c * g * c⁻¹ ∈ canonicalSubgroup 2 2 k ↔ g ∈ twistedSubgroup2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have ha : a = 1 ∨ a = -1 := by
      revert a; decide
    rcases ha with rfl | rfl
    · exact ⟨⟨1, 0⟩, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨⟨-1, 1⟩, Or.inr ⟨rfl, rfl⟩, rfl⟩
  · have hset : (twistedSubgroup2 : Set (UpperTri (2 ^ 2))) = {⟨1, 0⟩, ⟨-1, 1⟩} := by
      ext ⟨a, b⟩
      change (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 1) ↔ _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, UpperTri.mk.injEq]
    have hne : (⟨1, 0⟩ : UpperTri (2 ^ 2)) ≠ ⟨-1, 1⟩ := by
      intro h
      have := congrArg UpperTri.entry h
      exact absurd this (by decide)
    change Nat.card ((twistedSubgroup2 : Set (UpperTri (2 ^ 2)))) = 2
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hne]
  · intro k hk c hc
    interval_cases k
    · have hmem : c * (⟨-1, 0⟩ : UpperTri (2 ^ 2)) * c⁻¹ ∈ canonicalSubgroup 2 2 0 := by
        change ((2 ^ 0 : ℕ) : ZMod (2 ^ 2)) ∣ (c * (⟨-1, 0⟩ : UpperTri (2 ^ 2)) * c⁻¹).entry
        rw [pow_zero, Nat.cast_one]
        exact one_dvd _
      have := (hc ⟨-1, 0⟩).1 hmem
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
    · have hmem : c * (⟨-1, 0⟩ : UpperTri (2 ^ 2)) * c⁻¹ ∈ canonicalSubgroup 2 2 1 := by
        change ((2 ^ 1 : ℕ) : ZMod (2 ^ 2)) ∣ (c * (⟨-1, 0⟩ : UpperTri (2 ^ 2)) * c⁻¹).entry
        rw [conj_entry]
        refine ⟨c.entry, ?_⟩
        simp only [Units.val_neg, Units.val_one]
        push_cast
        ring
      have := (hc ⟨-1, 0⟩).1 hmem
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
    · have h := (hc ⟨-1, 1⟩).2 (Or.inr ⟨rfl, rfl⟩)
      change ((2 ^ 2 : ℕ) : ZMod (2 ^ 2)) ∣ (c * (⟨-1, 1⟩ : UpperTri (2 ^ 2)) * c⁻¹).entry at h
      rw [ZMod.natCast_self, zero_dvd_iff, conj_entry] at h
      have key : ∀ (x : (ZMod (2 ^ 2))ˣ) (y : ZMod (2 ^ 2)),
          (x : ZMod (2 ^ 2)) * 1 + y * (1 - ((-1 : (ZMod (2 ^ 2))ˣ) : ZMod (2 ^ 2))) ≠ 0 := by
        decide
      exact key _ _ h

end OMA.X173w8

theorem OMA.solution : type_of% @OMA.S_mo_444229.main :=
  ⟨OMA.X173w8.part1, OMA.X173w8.part2, OMA.X173w8.part3, OMA.X173w8.part4⟩
