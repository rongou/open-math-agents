import OMAStatements.S_mo_343558

namespace OMA_mo_343558_Proof

private def prodRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodRange n f * f n

private def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

private lemma sumInt_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    c * sumInt n f = sumInt n (fun k => c * f k) := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, Int.mul_add, ih]

private lemma sumInt_mul_right (c : Int) (n : Nat) (f : Nat → Int) :
    sumInt n f * c = sumInt n (fun k => f k * c) := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, Int.add_mul, ih]

private lemma sumInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

private lemma nat_bezout (a b : Nat) :
    ∃ u v : Int, u * Int.ofNat a + v * Int.ofNat b = Int.ofNat (Nat.gcd a b) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    cases b with
    | zero =>
      exact ⟨1, 0, by simp [Nat.gcd_zero_right]⟩
    | succ b' =>
      have hlt : a % (b' + 1) < b' + 1 := Nat.mod_lt a (Nat.succ_pos b')
      rcases ih (a % (b' + 1)) hlt (b' + 1) with ⟨u, v, huv⟩
      refine ⟨v, u - v * Int.ofNat (a / (b' + 1)), ?_⟩
      have hdiv : Int.ofNat (a % (b' + 1)) =
          Int.ofNat a - Int.ofNat (b' + 1) * Int.ofNat (a / (b' + 1)) := by
        have h1 : (b' + 1) * (a / (b' + 1)) + a % (b' + 1) = a := Nat.div_add_mod a (b' + 1)
        have h2 : Int.ofNat ((b' + 1) * (a / (b' + 1)) + a % (b' + 1)) = Int.ofNat a :=
          congrArg Int.ofNat h1
        have h3 : Int.ofNat (b' + 1) * Int.ofNat (a / (b' + 1)) + Int.ofNat (a % (b' + 1)) =
            Int.ofNat a := h2
        omega
      have hgcd : Nat.gcd a (b' + 1) = Nat.gcd (b' + 1) (a % (b' + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd, ← huv, hdiv]
      have hcalc : v * Int.ofNat a + (u - v * Int.ofNat (a / (b' + 1))) * Int.ofNat (b' + 1) =
          u * Int.ofNat (b' + 1) +
            v * (Int.ofNat a - Int.ofNat (b' + 1) * Int.ofNat (a / (b' + 1))) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
        have hcomm : Int.ofNat (a / (b' + 1)) * Int.ofNat (b' + 1) =
            Int.ofNat (b' + 1) * Int.ofNat (a / (b' + 1)) := Int.mul_comm _ _
        rw [hcomm]
        omega
      exact hcalc

private lemma prime_dvd_mul {p a b : Nat} (hp : Nat.Prime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hgd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.eq_one_or_self_of_dvd _ hgd with h1 | hp'
  · right
    rcases nat_bezout p a with ⟨u, v, huv⟩
    rw [h1] at huv
    rcases h with ⟨k, hk⟩
    have hmul : (u * Int.ofNat b + v * Int.ofNat k) * Int.ofNat p = Int.ofNat b := by
      have h1' : (u * Int.ofNat p + v * Int.ofNat a) * Int.ofNat b = Int.ofNat b := by
        rw [huv]; exact Int.one_mul _
      have hab : Int.ofNat a * Int.ofNat b = Int.ofNat p * Int.ofNat k := congrArg Int.ofNat hk
      calc (u * Int.ofNat b + v * Int.ofNat k) * Int.ofNat p
          = u * Int.ofNat p * Int.ofNat b + v * (Int.ofNat p * Int.ofNat k) := by
            rw [Int.add_mul, Int.mul_assoc u, Int.mul_comm (Int.ofNat b) (Int.ofNat p),
                ← Int.mul_assoc u, Int.mul_assoc v, Int.mul_comm (Int.ofNat k) (Int.ofNat p)]
        _ = u * Int.ofNat p * Int.ofNat b + v * (Int.ofNat a * Int.ofNat b) := by rw [hab]
        _ = (u * Int.ofNat p + v * Int.ofNat a) * Int.ofNat b := by
            rw [Int.add_mul, Int.mul_assoc v]
        _ = Int.ofNat b := h1'
    have hdvdI : Int.ofNat p ∣ Int.ofNat b := ⟨u * Int.ofNat b + v * Int.ofNat k, by
      rw [Int.mul_comm, hmul]⟩
    exact Int.ofNat_dvd.mp hdvdI
  · left
    rw [← hp']
    exact Nat.gcd_dvd_right p a

private lemma prime_dvd_pow {p a k : Nat} (hp : Nat.Prime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by have := hp.two_le; omega)
  | succ m ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

private lemma pow_inj_right {p t s : Nat} (hp : 2 ≤ p) (h : p ^ t = p ^ s) : t = s := by
  induction t generalizing s with
  | zero =>
    cases s with
    | zero => rfl
    | succ s' =>
      have hge : 2 ≤ p ^ (s' + 1) := by
        calc 2 ≤ p := hp
          _ = p ^ 1 := (Nat.pow_one p).symm
          _ ≤ p ^ (s' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [Nat.pow_zero] at h
      omega
  | succ t' ih =>
    cases s with
    | zero =>
      have hge : 2 ≤ p ^ (t' + 1) := by
        calc 2 ≤ p := hp
          _ = p ^ 1 := (Nat.pow_one p).symm
          _ ≤ p ^ (t' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [Nat.pow_zero] at h
      omega
    | succ s' =>
      rw [Nat.pow_succ, Nat.pow_succ] at h
      have h' : p ^ t' = p ^ s' := Nat.eq_of_mul_eq_mul_right (by omega) h
      exact congrArg Nat.succ (ih h')

private lemma prime_pow_unique {p q t s : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (ht : 1 ≤ t) (heq : p ^ t = q ^ s) : p = q ∧ t = s := by
  have hp_dvd_qs : p ∣ q ^ s := by
    rw [← heq]
    exact ⟨p ^ (t - 1), by
      have : t = (t - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]⟩
  have hpq_dvd : p ∣ q := prime_dvd_pow hp hp_dvd_qs
  have hpq : p = q := by
    rcases hq.eq_one_or_self_of_dvd p hpq_dvd with h1 | h2
    · exact absurd h1 (by have := hp.two_le; omega)
    · exact h2
  subst hpq
  exact ⟨rfl, pow_inj_right hp.two_le heq⟩

private lemma exists_prime_dvd (n : Nat) (hn : 2 ≤ n) : ∃ p, Nat.Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    -- Check constructively whether any d with 2 ≤ d < n divides n
    have hsearch : ∀ k, (∃ d, 2 ≤ d ∧ d < k + 2 ∧ d ∣ n) ∨ (∀ d, 2 ≤ d → d < k + 2 → ¬ (d ∣ n)) := by
      intro k
      induction k with
      | zero => right; intro d hd1 hd2; omega
      | succ m ihm =>
        rcases ihm with ⟨d, hd1, hd2, hd3⟩ | hno
        · left; exact ⟨d, hd1, by omega, hd3⟩
        · by_cases hdiv : (m + 2) ∣ n
          · left; exact ⟨m + 2, by omega, by omega, hdiv⟩
          · right
            intro d hd1 hd2
            by_cases heq : d = m + 2
            · subst heq; exact hdiv
            · exact hno d hd1 (by omega)
    rcases hsearch (n - 2) with ⟨d, hd1, hd2, hd3⟩ | hno
    · have hdlt : d < n := by omega
      rcases ih d hdlt hd1 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hd3⟩
    · refine ⟨n, ?_, Nat.dvd_refl n⟩
      rw [Nat.prime_def_lt]
      refine ⟨hn, fun m hm hmn => ?_⟩
      by_cases hm2 : 2 ≤ m
      · exact absurd hmn (hno m hm2 (by omega))
      · have hm0 : m ≠ 0 := by
          intro h0; subst h0
          rcases hmn with ⟨c, hc⟩
          simp at hc; omega
        omega

private def hasVp (p n e : Nat) : Prop :=
  p ^ e ∣ n ∧ ¬ (p ^ (e + 1) ∣ n)

private lemma exists_prime_pow_factor (p n : Nat) (hp : Nat.Prime p) (hn : 1 ≤ n) :
    ∃ a u, n = p ^ a * u ∧ ¬ (p ∣ u) ∧ 1 ≤ u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hdiv : p ∣ n
    · rcases hdiv with ⟨m, hm⟩
      have hm1 : 1 ≤ m := by
        cases m with
        | zero => simp at hm; omega
        | succ _ => omega
      have hmlt : m < n := by
        have hp2 := hp.two_le
        calc m < 2 * m := by omega
          _ ≤ p * m := Nat.mul_le_mul_right m hp2
          _ = n := hm.symm
      rcases ih m hmlt hm1 with ⟨a, u, hmu, hpu, hu1⟩
      refine ⟨a + 1, u, ?_, hpu, hu1⟩
      rw [hm, hmu, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm p (p ^ a * u),
          Nat.mul_assoc (p ^ a), Nat.mul_comm u p]
    · exact ⟨0, n, by simp, hdiv, hn⟩

private lemma exists_hasVp (p n : Nat) (hp : Nat.Prime p) (hn : 1 ≤ n) :
    ∃ e, hasVp p n e := by
  rcases exists_prime_pow_factor p n hp hn with ⟨a, u, hnu, hpu, _⟩
  refine ⟨a, ⟨u, hnu⟩, ?_⟩
  intro ⟨k, hk⟩
  rw [hnu, Nat.pow_succ, Nat.mul_assoc] at hk
  have hpos : 0 < p ^ a := Nat.pow_pos (by have := hp.two_le; omega)
  have hu : u = p * k := Nat.eq_of_mul_eq_mul_left hpos hk
  exact hpu ⟨k, hu⟩

private lemma hasVp_unique {p n e1 e2 : Nat} (h1 : hasVp p n e1) (h2 : hasVp p n e2) :
    e1 = e2 := by
  by_cases hlt : e1 < e2
  · have hle : e1 + 1 ≤ e2 := hlt
    have hdvd : p ^ (e1 + 1) ∣ p ^ e2 := Nat.pow_dvd_pow p hle
    exact absurd (Nat.dvd_trans hdvd h2.1) h1.2
  · by_cases hgt : e2 < e1
    · have hle : e2 + 1 ≤ e1 := hgt
      have hdvd : p ^ (e2 + 1) ∣ p ^ e1 := Nat.pow_dvd_pow p hle
      exact absurd (Nat.dvd_trans hdvd h1.1) h2.2
    · omega

private lemma hasVp_mul {p a b e1 e2 : Nat} (hp : Nat.Prime p)
    (h1 : hasVp p a e1) (h2 : hasVp p b e2) : hasVp p (a * b) (e1 + e2) := by
  rcases h1.1 with ⟨u, hu⟩
  rcases h2.1 with ⟨v, hv⟩
  have hpu : ¬ (p ∣ u) := fun ⟨k, hk⟩ => h1.2 ⟨k, by rw [hu, hk, Nat.pow_succ, Nat.mul_assoc]⟩
  have hpv : ¬ (p ∣ v) := fun ⟨k, hk⟩ => h2.2 ⟨k, by rw [hv, hk, Nat.pow_succ, Nat.mul_assoc]⟩
  refine ⟨⟨u * v, ?_⟩, ?_⟩
  · rw [hu, hv, Nat.pow_add]
    calc p ^ e1 * u * (p ^ e2 * v) = p ^ e1 * (u * p ^ e2) * v := by
            rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
      _ = p ^ e1 * (p ^ e2 * u) * v := by rw [Nat.mul_comm u (p ^ e2)]
      _ = p ^ e1 * p ^ e2 * (u * v) := by
            rw [← Nat.mul_assoc, Nat.mul_assoc (p ^ e1 * p ^ e2)]
  · intro ⟨k, hk⟩
    have hpos : 0 < p ^ (e1 + e2) := Nat.pow_pos (by have := hp.two_le; omega)
    have hprod : p ^ (e1 + e2) * (u * v) = p ^ (e1 + e2) * (p * k) := by
      calc p ^ (e1 + e2) * (u * v) = a * b := by
            rw [hu, hv, Nat.pow_add]
            calc p ^ e1 * p ^ e2 * (u * v) = p ^ e1 * (p ^ e2 * (u * v)) :=
                    Nat.mul_assoc _ _ _
              _ = p ^ e1 * (p ^ e2 * u * v) := by rw [Nat.mul_assoc (p ^ e2)]
              _ = p ^ e1 * (u * p ^ e2 * v) := by rw [Nat.mul_comm (p ^ e2) u]
              _ = p ^ e1 * (u * (p ^ e2 * v)) := by rw [Nat.mul_assoc u]
              _ = p ^ e1 * u * (p ^ e2 * v) := (Nat.mul_assoc _ _ _).symm
        _ = p ^ (e1 + e2 + 1) * k := hk
        _ = p ^ (e1 + e2) * (p * k) := by rw [Nat.pow_succ, Nat.mul_assoc]
    have huv : u * v = p * k := Nat.eq_of_mul_eq_mul_left hpos hprod
    rcases prime_dvd_mul hp ⟨k, huv⟩ with hdu | hdv
    · exact hpu hdu
    · exact hpv hdv

private lemma hasVp_sub_pow {p a m j e : Nat} (hp : Nat.Prime p)
    (hj1 : 1 ≤ j) (hjlt : j < p ^ a) (hm : 1 ≤ m) (he : hasVp p j e) :
    hasVp p (p ^ a * m - j) e := by
  have he_lt : e < a := by
    by_cases hge : a ≤ e
    · have hle : p ^ a ≤ p ^ e := Nat.pow_le_pow_right (by have := hp.two_le; omega) hge
      have hle2 : p ^ e ≤ j := Nat.le_of_dvd (by omega) he.1
      omega
    · omega
  have he1_le : e + 1 ≤ a := he_lt
  have hdvd_e1 : p ^ (e + 1) ∣ p ^ a * m :=
    Nat.dvd_trans (Nat.pow_dvd_pow p he1_le) (Nat.dvd_mul_right (p ^ a) m)
  have hdvd_e : p ^ e ∣ p ^ a * m :=
    Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd_e1
  have hjle : j ≤ p ^ a * m := by
    calc j ≤ p ^ a := by omega
      _ = p ^ a * 1 := (Nat.mul_one _).symm
      _ ≤ p ^ a * m := Nat.mul_le_mul_left _ hm
  refine ⟨Nat.dvd_sub hdvd_e he.1, ?_⟩
  intro hsub
  have hsum : p ^ a * m - j + j = p ^ a * m := Nat.sub_add_cancel hjle
  have hdj : p ^ (e + 1) ∣ j := by
    have h1 : p ^ (e + 1) ∣ p ^ a * m - (p ^ a * m - j) := Nat.dvd_sub hdvd_e1 hsub
    have h2 : p ^ a * m - (p ^ a * m - j) = j := by omega
    rw [h2] at h1
    exact h1
  exact he.2 hdj

private lemma prodRange_succ_eq_factorial (r : Nat) :
    prodRange r (fun j => j + 1) = Nat.factorial r := by
  induction r with
  | zero => rfl
  | succ k ih =>
    simp only [prodRange, Nat.factorial_succ, ih, Nat.mul_comm]

private lemma prodRange_desc_mul_factorial (N r : Nat) (hr : r ≤ N) :
    prodRange r (fun j => N - j) * Nat.factorial (N - r) = Nat.factorial N := by
  induction r with
  | zero =>
    simp [prodRange]
  | succ k ih =>
    simp only [prodRange]
    have hk : k ≤ N := by omega
    have hsub : N - k = (N - (k + 1)) + 1 := by omega
    calc prodRange k (fun j => N - j) * (N - k) * Nat.factorial (N - (k + 1))
        = prodRange k (fun j => N - j) * ((N - k) * Nat.factorial (N - (k + 1))) :=
          Nat.mul_assoc _ _ _
      _ = prodRange k (fun j => N - j) * Nat.factorial (N - k) := by
          conv_rhs => rw [hsub, Nat.factorial_succ]
          rw [← hsub]
      _ = Nat.factorial N := ih hk

private lemma choose_mul_km_identity (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Nat.factorial (k - 1) * Nat.choose (k * m) k =
      m * prodRange (k - 1) (fun j => k * m - (j + 1)) := by
  have hkle : k ≤ k * m := by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * m := Nat.mul_le_mul_left k hm
  have hpos : 0 < k * Nat.factorial (k * m - k) :=
    Nat.mul_pos (by omega) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hk_eq : k = (k - 1) + 1 := by omega
  have hkm_eq : k * m = (k * m - 1) + 1 := by omega
  have hsub_eq : (k * m - 1) - (k - 1) = k * m - k := by omega
  have hprod_eq : prodRange (k - 1) (fun j => k * m - (j + 1)) =
      prodRange (k - 1) (fun j => (k * m - 1) - j) := by
    have : ∀ r, prodRange r (fun j => k * m - (j + 1)) =
        prodRange r (fun j => (k * m - 1) - j) := by
      intro r; induction r with
      | zero => rfl
      | succ s ih =>
        simp only [prodRange, ih]
        have : k * m - (s + 1) = (k * m - 1) - s := by omega
        rw [this]
    exact this (k - 1)
  have hLHS : Nat.factorial (k - 1) * Nat.choose (k * m) k * (k * Nat.factorial (k * m - k)) =
      Nat.factorial (k * m) := by
    have hfac : k * Nat.factorial (k - 1) = Nat.factorial k := by
      conv_rhs => rw [hk_eq, Nat.factorial_succ]
      rw [← hk_eq]
    calc Nat.factorial (k - 1) * Nat.choose (k * m) k * (k * Nat.factorial (k * m - k))
        = Nat.choose (k * m) k * (k * Nat.factorial (k - 1)) * Nat.factorial (k * m - k) := by
          rw [Nat.mul_comm (Nat.factorial (k - 1)) (Nat.choose (k * m) k),
              Nat.mul_assoc (Nat.choose (k * m) k),
              Nat.mul_comm (Nat.factorial (k - 1)) (k * Nat.factorial (k * m - k)),
              Nat.mul_assoc k, Nat.mul_comm (Nat.factorial (k * m - k)) (Nat.factorial (k - 1)),
              ← Nat.mul_assoc k, ← Nat.mul_assoc (Nat.choose (k * m) k)]
      _ = Nat.choose (k * m) k * Nat.factorial k * Nat.factorial (k * m - k) := by rw [hfac]
      _ = Nat.factorial (k * m) := Nat.choose_mul_factorial_mul_factorial hkle
  have hRHS : m * prodRange (k - 1) (fun j => k * m - (j + 1)) * (k * Nat.factorial (k * m - k)) =
      Nat.factorial (k * m) := by
    rw [hprod_eq]
    calc m * prodRange (k - 1) (fun j => (k * m - 1) - j) * (k * Nat.factorial (k * m - k))
        = (k * m) * (prodRange (k - 1) (fun j => (k * m - 1) - j) *
            Nat.factorial ((k * m - 1) - (k - 1))) := by
          rw [hsub_eq]
          have h1 : m * prodRange (k - 1) (fun j => (k * m - 1) - j) *
              (k * Nat.factorial (k * m - k)) =
              (m * k) * (prodRange (k - 1) (fun j => (k * m - 1) - j) *
              Nat.factorial (k * m - k)) := by
            rw [Nat.mul_assoc m, Nat.mul_comm (prodRange (k - 1) (fun j => (k * m - 1) - j)),
                Nat.mul_assoc k, ← Nat.mul_assoc m,
                Nat.mul_comm (Nat.factorial (k * m - k))
                  (prodRange (k - 1) (fun j => (k * m - 1) - j))]
          rw [h1, Nat.mul_comm m k]
      _ = (k * m) * Nat.factorial (k * m - 1) := by
          rw [prodRange_desc_mul_factorial (k * m - 1) (k - 1) (by omega)]
      _ = Nat.factorial (k * m) := by
          conv_rhs => rw [hkm_eq, Nat.factorial_succ]
          rw [← hkm_eq]
  rw [hLHS, hRHS]

private lemma choose_km_hasVp {p a m e : Nat} (hp : Nat.Prime p) (hm : 1 ≤ m)
    (hem : hasVp p m e) : hasVp p (Nat.choose (p ^ a * m) (p ^ a)) e := by
  have hpa1 : 1 ≤ p ^ a := Nat.pow_pos (by have := hp.two_le; omega)
  have hprod_vp : ∀ r, r ≤ p ^ a - 1 →
      ∃ E, hasVp p (prodRange r (fun j => j + 1)) E ∧
           hasVp p (prodRange r (fun j => p ^ a * m - (j + 1))) E := by
    intro r hr
    induction r with
    | zero =>
      exact ⟨0, ⟨⟨1, by simp [prodRange]⟩, fun h => by
        simp only [prodRange, Nat.zero_add, Nat.pow_one] at h
        have := Nat.le_of_dvd (by omega) h
        have := hp.two_le; omega⟩,
        ⟨⟨1, by simp [prodRange]⟩, fun h => by
        simp only [prodRange, Nat.zero_add, Nat.pow_one] at h
        have := Nat.le_of_dvd (by omega) h
        have := hp.two_le; omega⟩⟩
    | succ s ih =>
      rcases ih (by omega) with ⟨E, hE1, hE2⟩
      rcases exists_hasVp p (s + 1) hp (by omega) with ⟨es, hes⟩
      have hes_sub : hasVp p (p ^ a * m - (s + 1)) es :=
        hasVp_sub_pow hp (by omega) (by omega) hm hes
      exact ⟨E + es, hasVp_mul hp hE1 hes, hasVp_mul hp hE2 hes_sub⟩
  rcases hprod_vp (p ^ a - 1) (Nat.le_refl _) with ⟨E, hE1, hE2⟩
  rw [prodRange_succ_eq_factorial] at hE1
  have hkle : p ^ a ≤ p ^ a * m := by
    calc p ^ a = p ^ a * 1 := (Nat.mul_one _).symm
      _ ≤ p ^ a * m := Nat.mul_le_mul_left _ hm
  have hc_pos : 1 ≤ Nat.choose (p ^ a * m) (p ^ a) := Nat.choose_pos hkle
  rcases exists_hasVp p (Nat.choose (p ^ a * m) (p ^ a)) hp hc_pos with ⟨ec, hec⟩
  have hLHS : hasVp p (Nat.factorial (p ^ a - 1) * Nat.choose (p ^ a * m) (p ^ a)) (E + ec) :=
    hasVp_mul hp hE1 hec
  have hRHS : hasVp p (m * prodRange (p ^ a - 1) (fun j => p ^ a * m - (j + 1))) (e + E) :=
    hasVp_mul hp hem hE2
  rw [choose_mul_km_identity (p ^ a) m hpa1 hm] at hLHS
  have heq : E + ec = e + E := hasVp_unique hLHS hRHS
  have hec_eq : ec = e := by omega
  rw [← hec_eq]
  exact hec

private lemma mul_choose_eq_mul_choose_pred (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
  have hpos : 0 < Nat.factorial (k - 1) * Nat.factorial (n - k) :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hk_eq : k = (k - 1) + 1 := by omega
  have hn_eq : n = (n - 1) + 1 := by omega
  have hsub : (n - 1) - (k - 1) = n - k := by omega
  have hfk : k * Nat.factorial (k - 1) = Nat.factorial k := by
    conv_rhs => rw [hk_eq, Nat.factorial_succ]
    rw [← hk_eq]
  have hfn : n * Nat.factorial (n - 1) = Nat.factorial n := by
    conv_rhs => rw [hn_eq, Nat.factorial_succ]
    rw [← hn_eq]
  calc k * Nat.choose n k * (Nat.factorial (k - 1) * Nat.factorial (n - k))
      = Nat.choose n k * (k * Nat.factorial (k - 1)) * Nat.factorial (n - k) := by
        rw [Nat.mul_comm k (Nat.choose n k), Nat.mul_assoc (Nat.choose n k),
            ← Nat.mul_assoc k (Nat.factorial (k - 1)), ← Nat.mul_assoc (Nat.choose n k)]
    _ = Nat.choose n k * Nat.factorial k * Nat.factorial (n - k) := by rw [hfk]
    _ = Nat.factorial n := Nat.choose_mul_factorial_mul_factorial hkn
    _ = n * Nat.factorial (n - 1) := hfn.symm
    _ = n * (Nat.choose (n - 1) (k - 1) * Nat.factorial (k - 1) *
          Nat.factorial ((n - 1) - (k - 1))) := by
        rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = n * Nat.choose (n - 1) (k - 1) * (Nat.factorial (k - 1) * Nat.factorial (n - k)) := by
        rw [hsub, Nat.mul_assoc (Nat.choose (n - 1) (k - 1)), ← Nat.mul_assoc n]

private lemma choose_cocycle_nat (n i j k : Nat) (hsum : i + j + k = n + 1) :
    Nat.choose (i + j) i * Nat.choose (n + 1) (i + j) =
      Nat.choose (j + k) j * Nat.choose (n + 1) i := by
  have hpos : 0 < Nat.factorial i * Nat.factorial j * Nat.factorial k :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : i + j - i = j := by omega
  have h2 : n + 1 - (i + j) = k := by omega
  have h3 : j + k - j = k := by omega
  have h4 : n + 1 - i = j + k := by omega
  have hLHS : Nat.choose (i + j) i * Nat.choose (n + 1) (i + j) *
      (Nat.factorial i * Nat.factorial j * Nat.factorial k) = Nat.factorial (n + 1) := by
    calc Nat.choose (i + j) i * Nat.choose (n + 1) (i + j) *
            (Nat.factorial i * Nat.factorial j * Nat.factorial k)
        = (Nat.choose (i + j) i * Nat.factorial i * Nat.factorial (i + j - i)) *
            Nat.choose (n + 1) (i + j) * Nat.factorial (n + 1 - (i + j)) := by
          rw [h1, h2]
          rw [Nat.mul_assoc (Nat.choose (i + j) i),
              Nat.mul_comm (Nat.choose (n + 1) (i + j))
                (Nat.factorial i * Nat.factorial j * Nat.factorial k),
              ← Nat.mul_assoc (Nat.choose (i + j) i),
              ← Nat.mul_assoc (Nat.choose (i + j) i),
              ← Nat.mul_assoc (Nat.choose (i + j) i),
              Nat.mul_assoc (Nat.choose (i + j) i * Nat.factorial i * Nat.factorial j),
              Nat.mul_comm (Nat.factorial k) (Nat.choose (n + 1) (i + j)),
              ← Nat.mul_assoc]
      _ = Nat.factorial (i + j) * Nat.choose (n + 1) (i + j) *
            Nat.factorial (n + 1 - (i + j)) := by
          rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
      _ = Nat.choose (n + 1) (i + j) * Nat.factorial (i + j) *
            Nat.factorial (n + 1 - (i + j)) := by
          rw [Nat.mul_comm (Nat.factorial (i + j))]
      _ = Nat.factorial (n + 1) := Nat.choose_mul_factorial_mul_factorial (by omega)
  have hRHS : Nat.choose (j + k) j * Nat.choose (n + 1) i *
      (Nat.factorial i * Nat.factorial j * Nat.factorial k) = Nat.factorial (n + 1) := by
    calc Nat.choose (j + k) j * Nat.choose (n + 1) i *
            (Nat.factorial i * Nat.factorial j * Nat.factorial k)
        = Nat.choose (n + 1) i * Nat.factorial i *
            (Nat.choose (j + k) j * Nat.factorial j * Nat.factorial (j + k - j)) := by
          rw [h3]
          calc Nat.choose (j + k) j * Nat.choose (n + 1) i *
                  (Nat.factorial i * Nat.factorial j * Nat.factorial k)
              = Nat.choose (n + 1) i * Nat.choose (j + k) j *
                  (Nat.factorial i * (Nat.factorial j * Nat.factorial k)) := by
                rw [Nat.mul_comm (Nat.choose (j + k) j), Nat.mul_assoc (Nat.factorial i)]
            _ = Nat.choose (n + 1) i * (Nat.choose (j + k) j *
                  (Nat.factorial i * (Nat.factorial j * Nat.factorial k))) := Nat.mul_assoc _ _ _
            _ = Nat.choose (n + 1) i * (Nat.factorial i *
                  (Nat.choose (j + k) j * (Nat.factorial j * Nat.factorial k))) := by
                rw [← Nat.mul_assoc (Nat.choose (j + k) j),
                    Nat.mul_comm (Nat.choose (j + k) j) (Nat.factorial i),
                    Nat.mul_assoc (Nat.factorial i)]
            _ = Nat.choose (n + 1) i * Nat.factorial i *
                  (Nat.choose (j + k) j * Nat.factorial j * Nat.factorial k) := by
                rw [← Nat.mul_assoc (Nat.choose (n + 1) i), ← Nat.mul_assoc (Nat.choose (j + k) j)]
      _ = Nat.choose (n + 1) i * Nat.factorial i * Nat.factorial (n + 1 - i) := by
          rw [Nat.choose_mul_factorial_mul_factorial (by omega), h4]
      _ = Nat.factorial (n + 1) := Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [hLHS, hRHS]

private lemma prime_dvd_choose_prime_pow {p t i : Nat} (hp : Nat.Prime p)
    (hi1 : 1 ≤ i) (hilt : i < p ^ t) : p ∣ Nat.choose (p ^ t) i := by
  have hid := mul_choose_eq_mul_choose_pred (p ^ t) i hi1 (by omega)
  rcases exists_prime_pow_factor p i hp hi1 with ⟨a, u, hiu, hpu, _⟩
  have ha_lt : a < t := by
    by_cases hge : t ≤ a
    · have h1 : p ^ t ≤ p ^ a := Nat.pow_le_pow_right (by have := hp.two_le; omega) hge
      have h2 : p ^ a ≤ i := by
        calc p ^ a = p ^ a * 1 := (Nat.mul_one _).symm
          _ ≤ p ^ a * u := Nat.mul_le_mul_left _ (by
              cases u with
              | zero => simp at hiu; omega
              | succ _ => omega)
          _ = i := hiu.symm
      omega
    · omega
  have hsplit : t = a + (t - a) := by omega
  have hta1 : 1 ≤ t - a := by omega
  have hpos : 0 < p ^ a := Nat.pow_pos (by have := hp.two_le; omega)
  have hmul_eq : p ^ a * (u * Nat.choose (p ^ t) i) =
      p ^ a * (p ^ (t - a) * Nat.choose (p ^ t - 1) (i - 1)) := by
    rw [← Nat.mul_assoc, ← hiu, hid, ← Nat.mul_assoc, ← Nat.pow_add, ← hsplit]
  have hcancel : u * Nat.choose (p ^ t) i = p ^ (t - a) * Nat.choose (p ^ t - 1) (i - 1) :=
    Nat.eq_of_mul_eq_mul_left hpos hmul_eq
  have hp_dvd_pow : p ∣ p ^ (t - a) := ⟨p ^ (t - a - 1), by
    have : t - a = (t - a - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]⟩
  have hp_dvd_prod : p ∣ u * Nat.choose (p ^ t) i := by
    rw [hcancel]
    exact Nat.dvd_trans hp_dvd_pow (Nat.dvd_mul_right _ _)
  rcases prime_dvd_mul hp hp_dvd_prod with h1 | h2
  · exact absurd h1 hpu
  · exact h2

private def binomGcdLoop (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.gcd (Nat.choose m (k + 1)) (binomGcdLoop m k)

private lemma binomGcdLoop_dvd (m k i : Nat) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    binomGcdLoop m k ∣ Nat.choose m i := by
  induction k with
  | zero => omega
  | succ s ih =>
    simp only [binomGcdLoop]
    by_cases heq : i = s + 1
    · subst heq; exact Nat.gcd_dvd_left _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (ih (by omega))

private lemma dvd_binomGcdLoop (m k d : Nat) (h : ∀ i, 1 ≤ i → i ≤ k → d ∣ Nat.choose m i) :
    d ∣ binomGcdLoop m k := by
  induction k with
  | zero => exact Nat.dvd_zero d
  | succ s ih =>
    simp only [binomGcdLoop]
    exact Nat.dvd_gcd (h (s + 1) (by omega) (by omega))
      (ih (fun i hi1 his => h i hi1 (by omega)))

private lemma binomGcdLoop_bezout (m k : Nat) :
    ∃ u : Nat → Int,
      sumInt k (fun j => u j * Int.ofNat (Nat.choose m (j + 1))) =
        Int.ofNat (binomGcdLoop m k) := by
  induction k with
  | zero =>
    exact ⟨fun _ => 0, by simp [sumInt, binomGcdLoop]⟩
  | succ s ih =>
    rcases ih with ⟨u, hu⟩
    rcases nat_bezout (Nat.choose m (s + 1)) (binomGcdLoop m s) with ⟨a, b, hab⟩
    refine ⟨fun j => if j = s then a else b * u j, ?_⟩
    simp only [sumInt, binomGcdLoop]
    have hcongr : sumInt s (fun j => (if j = s then a else b * u j) *
        Int.ofNat (Nat.choose m (j + 1))) =
        b * sumInt s (fun j => u j * Int.ofNat (Nat.choose m (j + 1))) := by
      rw [sumInt_mul_left]
      apply sumInt_congr
      intro j hj
      have hne : j ≠ s := by omega
      simp [hne, Int.mul_assoc]
    rw [hcongr, hu]
    simp only [ite_true]
    rw [Int.add_comm]
    exact hab

private lemma binomGcdLoop_eq_rec (m k : Nat) :
    binomGcdLoop m k = Nat.rec 0 (fun j acc => Nat.gcd (Nat.choose m (j + 1)) acc) k := by
  induction k with
  | zero => rfl
  | succ s ih => simp [binomGcdLoop, ih]

private lemma binomGcd_pos (n : Nat) (hn : 1 ≤ n) : 1 ≤ binomGcdLoop (n + 1) n := by
  have hdvd : binomGcdLoop (n + 1) n ∣ Nat.choose (n + 1) 1 :=
    binomGcdLoop_dvd (n + 1) n 1 (by omega) hn
  rw [Nat.choose_one_right] at hdvd
  cases h : binomGcdLoop (n + 1) n with
  | zero =>
    rw [h] at hdvd
    rcases hdvd with ⟨c, hc⟩
    simp at hc
  | succ _ => omega

private lemma binomGcd_prime_pow {p t : Nat} (hp : Nat.Prime p) (ht : 1 ≤ t) :
    binomGcdLoop (p ^ t) (p ^ t - 1) = p := by
  have hpt2 : 2 ≤ p ^ t := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (Nat.pow_one p).symm
      _ ≤ p ^ t := Nat.pow_le_pow_right (by have := hp.two_le; omega) ht
  have hp_dvd : p ∣ binomGcdLoop (p ^ t) (p ^ t - 1) :=
    dvd_binomGcdLoop (p ^ t) (p ^ t - 1) p (fun i hi1 hilt =>
      prime_dvd_choose_prime_pow hp hi1 (by omega))
  rcases hp_dvd with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    have hpos : 1 ≤ binomGcdLoop (p ^ t) (p ^ t - 1) := by
      have hsub : p ^ t - 1 + 1 = p ^ t := by omega
      have := binomGcd_pos (p ^ t - 1) (by omega)
      rw [hsub] at this
      exact this
    cases k with
    | zero => simp at hk; omega
    | succ _ => omega
  by_cases hk2 : 2 ≤ k
  · rcases exists_prime_dvd k hk2 with ⟨q, hq, hqk⟩
    have hq_dvd_pt : q ∣ p ^ t := by
      have h1 : q ∣ binomGcdLoop (p ^ t) (p ^ t - 1) := by
        rw [hk]; exact Nat.dvd_trans hqk (Nat.dvd_mul_left k p)
      have h2 : binomGcdLoop (p ^ t) (p ^ t - 1) ∣ Nat.choose (p ^ t) 1 :=
        binomGcdLoop_dvd (p ^ t) (p ^ t - 1) 1 (by omega) (by omega)
      rw [Nat.choose_one_right] at h2
      exact Nat.dvd_trans h1 h2
    have hqp : q = p := by
      rcases hp.eq_one_or_self_of_dvd q (prime_dvd_pow hq hq_dvd_pt) with h1 | h2
      · exact absurd h1 (by have := hq.two_le; omega)
      · exact h2
    rw [hqp] at hqk
    have hp2_dvd : p ^ 2 ∣ binomGcdLoop (p ^ t) (p ^ t - 1) := by
      rcases hqk with ⟨r, hr⟩
      exact ⟨r, by rw [hk, hr, Nat.pow_two, Nat.mul_assoc]⟩
    have hpa1 : 1 ≤ p ^ (t - 1) := Nat.pow_pos (by have := hp.two_le; omega)
    have hpa_lt : p ^ (t - 1) < p ^ t := by
      have ht_eq : t = (t - 1) + 1 := by omega
      conv_rhs => rw [ht_eq, Nat.pow_succ]
      have hp2 := hp.two_le
      calc p ^ (t - 1) = p ^ (t - 1) * 1 := (Nat.mul_one _).symm
        _ < p ^ (t - 1) * p := Nat.mul_lt_mul_of_pos_left (by omega) hpa1
    have hchoose_dvd : p ^ 2 ∣ Nat.choose (p ^ t) (p ^ (t - 1)) :=
      Nat.dvd_trans hp2_dvd (binomGcdLoop_dvd (p ^ t) (p ^ t - 1) (p ^ (t - 1)) hpa1 (by omega))
    have hvp1 : hasVp p (Nat.choose (p ^ t) (p ^ (t - 1))) 1 := by
      have ht_eq : p ^ t = p ^ (t - 1) * p := by
        have : t = (t - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.pow_succ]
      rw [ht_eq]
      exact choose_km_hasVp hp (by have := hp.two_le; omega)
        ⟨⟨1, by simp⟩, fun h => by
          rw [Nat.pow_two] at h
          have hle := Nat.le_of_dvd (by have := hp.two_le; omega) h
          have hp2 := hp.two_le
          have : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
          omega⟩
    exact absurd hchoose_dvd hvp1.2
  · have hk1 : k = 1 := by omega
    rw [hk, hk1, Nat.mul_one]

private lemma binomGcd_not_prime_pow (n : Nat) (hn : 1 ≤ n)
    (hnot : ¬ ∃ p t, Nat.Prime p ∧ 1 ≤ t ∧ n + 1 = p ^ t) :
    binomGcdLoop (n + 1) n = 1 := by
  have hpos := binomGcd_pos n hn
  by_cases hge2 : 2 ≤ binomGcdLoop (n + 1) n
  · rcases exists_prime_dvd _ hge2 with ⟨p, hp, hpg⟩
    have hp_dvd_n1 : p ∣ n + 1 := by
      have h1 := binomGcdLoop_dvd (n + 1) n 1 (by omega) hn
      rw [Nat.choose_one_right] at h1
      exact Nat.dvd_trans hpg h1
    rcases exists_prime_pow_factor p (n + 1) hp (by omega) with ⟨a, m, hnam, hpm, hm1⟩
    have ha1 : 1 ≤ a := by
      cases a with
      | zero =>
        simp only [Nat.pow_zero, Nat.one_mul] at hnam
        rw [hnam] at hp_dvd_n1
        exact absurd hp_dvd_n1 hpm
      | succ _ => omega
    have hm2 : 2 ≤ m := by
      by_cases hm_eq : m = 1
      · subst hm_eq
        simp only [Nat.mul_one] at hnam
        exact absurd ⟨p, a, hp, ha1, hnam⟩ hnot
      · omega
    have hpa1 : 1 ≤ p ^ a := Nat.pow_pos (by have := hp.two_le; omega)
    have hpa_lt : p ^ a < n + 1 := by
      rw [hnam]
      calc p ^ a = p ^ a * 1 := (Nat.mul_one _).symm
        _ < p ^ a * m := Nat.mul_lt_mul_of_pos_left (by omega) hpa1
    have hp_dvd_c : p ∣ Nat.choose (n + 1) (p ^ a) :=
      Nat.dvd_trans hpg (binomGcdLoop_dvd (n + 1) n (p ^ a) hpa1 (by omega))
    have hvp0 : hasVp p (Nat.choose (p ^ a * m) (p ^ a)) 0 :=
      choose_km_hasVp hp hm1 ⟨Nat.one_dvd m, by simpa using hpm⟩
    rw [hnam] at hp_dvd_c
    exact absurd hp_dvd_c (by simpa [hasVp] using hvp0.2)
  · omega

-- Formal power series over R = ℤ ⊕ ⨁_{k ≥ 1} ℤ·b_k with Q·Q = 0
private abbrev RType := Int × (Nat → Int)

private def zeroR : RType := (0, fun _ => 0)
private def oneR : RType := (1, fun _ => 0)
private def addR (u v : RType) : RType := (u.1 + v.1, fun k => u.2 k + v.2 k)
private def mulR (u v : RType) : RType := (u.1 * v.1, fun k => u.1 * v.2 k + v.1 * u.2 k)
private def sumR : Nat → (Nat → RType) → RType
  | 0, _ => zeroR
  | n + 1, f => addR (sumR n f) (f n)

private lemma sumR_eq_rec (n : Nat) (f : Nat → RType) :
    sumR n f = Nat.rec zeroR (fun k acc => addR acc (f k)) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumR, ih]

private lemma addR_zero_left (u : RType) : addR zeroR u = u := by
  apply Prod.ext
  · simp [addR, zeroR]
  · funext k; simp [addR, zeroR]

private lemma addR_zero_right (u : RType) : addR u zeroR = u := by
  apply Prod.ext
  · simp [addR, zeroR]
  · funext k; simp [addR, zeroR]

private lemma sumR_fst (n : Nat) (f : Nat → RType) :
    (sumR n f).1 = sumInt n (fun k => (f k).1) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumR, addR, sumInt, ih]

private lemma sumR_snd (n : Nat) (f : Nat → RType) (m : Nat) :
    (sumR n f).2 m = sumInt n (fun k => (f k).2 m) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumR, addR, sumInt, ih]

private lemma sumInt_zero (n : Nat) (f : Nat → Int) (h : ∀ k, k < n → f k = 0) :
    sumInt n f = 0 := by
  induction n with
  | zero => rfl
  | succ s ih =>
    simp only [sumInt]
    rw [ih (fun k hk => h k (by omega)), h s (by omega), Int.add_zero]

private lemma sumInt_single (n a : Nat) (f : Nat → Int) (ha : a < n)
    (h : ∀ k, k < n → k ≠ a → f k = 0) :
    sumInt n f = f a := by
  induction n with
  | zero => omega
  | succ s ih =>
    simp only [sumInt]
    by_cases haseq : a = s
    · subst haseq
      rw [sumInt_zero a f (fun k hk => h k (by omega) (by omega)), Int.zero_add]
    · rw [ih (by omega) (fun k hk hne => h k (by omega) hne),
          h s (by omega) (fun hs => haseq hs.symm), Int.add_zero]

private lemma sumInt_two (n a b : Nat) (f : Nat → Int) (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (h : ∀ k, k < n → k ≠ a → k ≠ b → f k = 0) :
    sumInt n f = f a + f b := by
  induction n with
  | zero => omega
  | succ s ih =>
    simp only [sumInt]
    by_cases has : a = s
    · subst has
      have h1 : sumInt a f = f b := sumInt_single a b f (by omega)
        (fun k hk hkb => h k (by omega) (by omega) hkb)
      rw [h1, Int.add_comm]
    · by_cases hbs : b = s
      · subst hbs
        have h1 : sumInt b f = f a := sumInt_single b a f (by omega)
          (fun k hk hka => h k (by omega) hka (by omega))
        rw [h1]
      · rw [ih (by omega) (by omega) (fun k hk hka hkb => h k (by omega) hka hkb),
            h s (by omega) (fun hs => has hs.symm) (fun hs => hbs hs.symm), Int.add_zero]

private def onePS2 (i j : Nat) : RType := if i = 0 ∧ j = 0 then oneR else zeroR

private def mulPS2 (P Q : Nat → Nat → RType) (i j : Nat) : RType :=
  sumR (i + 1) (fun p => sumR (j + 1) (fun q => mulR (P p q) (Q (i - p) (j - q))))

private def powPS2 (P : Nat → Nat → RType) : Nat → Nat → Nat → RType
  | 0 => onePS2
  | m + 1 => mulPS2 (powPS2 P m) P

private lemma powPS2_eq_rec (P : Nat → Nat → RType) (m : Nat) :
    powPS2 P m = Nat.rec onePS2 (fun _ acc => mulPS2 acc P) m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [powPS2, ih]

private lemma mulPS2_one_left (P : Nat → Nat → RType) (i j : Nat) :
    mulPS2 onePS2 P i j = P i j := by
  apply Prod.ext
  · simp only [mulPS2, sumR_fst]
    rw [sumInt_single (i + 1) 0 _ (by omega)]
    · rw [sumInt_single (j + 1) 0 _ (by omega)]
      · simp [onePS2, oneR, mulR]
      · intro q _ hq; simp [onePS2, hq, zeroR, mulR]
    · intro p _ hp
      apply sumInt_zero
      intro q _
      simp [onePS2, hp, zeroR, mulR]
  · funext k
    simp only [mulPS2, sumR_snd]
    rw [sumInt_single (i + 1) 0 _ (by omega)]
    · rw [sumInt_single (j + 1) 0 _ (by omega)]
      · simp [onePS2, oneR, mulR]
      · intro q _ hq; simp [onePS2, hq, zeroR, mulR]
    · intro p _ hp
      apply sumInt_zero
      intro q _
      simp [onePS2, hp, zeroR, mulR]

private lemma powPS2_one (P : Nat → Nat → RType) (i j : Nat) :
    powPS2 P 1 i j = P i j :=
  mulPS2_one_left P i j

private lemma powPS2_fst_single (P : Nat → Nat → RType)
    (hP : ∀ i j, (P i j).1 = if i = 1 ∧ j = 0 then 1 else 0) (m i j : Nat) :
    (powPS2 P m i j).1 = if i = m ∧ j = 0 then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    by_cases h0 : i = 0 ∧ j = 0 <;> simp [h0, powPS2, onePS2, oneR, zeroR]
  | succ k ih =>
    simp only [powPS2, mulPS2, sumR_fst]
    by_cases hcond : i = k + 1 ∧ j = 0
    · rcases hcond with ⟨hi, hj⟩
      subst hi; subst hj
      rw [sumInt_single (k + 2) k _ (by omega)]
      · rw [sumInt_single 1 0 _ (by omega)]
        · simp [mulR, ih, hP]
        · intro q hq hne; omega
      · intro p hp hne
        apply sumInt_zero
        intro q hq
        simp only [mulR, ih, hP]
        have hq0 : q = 0 := by omega
        subst hq0
        simp [hne]
    · simp only [hcond, ite_false]
      apply sumInt_zero
      intro p hp
      apply sumInt_zero
      intro q hq
      simp only [mulR, ih, hP]
      by_cases hp1 : p = k ∧ q = 0
      · rcases hp1 with ⟨hp', hq'⟩
        subst p; subst q
        have hne : ¬ (i - k = 1 ∧ j = 0) := by omega
        simp [hne]
      · simp [hp1]

private lemma powPS2_fst_sum (P : Nat → Nat → RType)
    (hP : ∀ i j, (P i j).1 = if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then 1 else 0)
    (m i j : Nat) :
    (powPS2 P m i j).1 = if i + j = m then Int.ofNat (Nat.choose m i) else 0 := by
  induction m generalizing i j with
  | zero =>
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨hi, hj⟩; subst hi; subst hj
      simp [powPS2, onePS2, oneR]
    · have hne : ¬ (i + j = 0) := by omega
      simp [powPS2, onePS2, zeroR, h0]
  | succ k ih =>
    simp only [powPS2, mulPS2, sumR_fst]
    -- Inner sum over q for a fixed p: nonzero only if (i - p = 1 ∧ j - q = 0) or (i - p = 0 ∧ j - q = 1)
    have hstep : sumInt (i + 1) (fun p => sumInt (j + 1) (fun q =>
        (mulR (powPS2 P k p q) (P (i - p) (j - q))).1)) =
        (if 1 ≤ i then (powPS2 P k (i - 1) j).1 else 0) +
        (if 1 ≤ j then (powPS2 P k i (j - 1)).1 else 0) := by
      have hinner : ∀ p, p ≤ i →
          sumInt (j + 1) (fun q => (mulR (powPS2 P k p q) (P (i - p) (j - q))).1) =
          (if p + 1 = i then (powPS2 P k p j).1 else 0) +
          (if p = i ∧ 1 ≤ j then (powPS2 P k p (j - 1)).1 else 0) := by
        intro p hpi
        by_cases hpi1 : p + 1 = i
        · have hip : i - p = 1 := by omega
          rw [sumInt_single (j + 1) j _ (by omega)]
          · have hneq : ¬ (p = i ∧ 1 ≤ j) := by omega
            simp [mulR, hP, hip, hpi1, hneq]
          · intro q hq hne
            have hjp : j - q ≠ 0 := by omega
            simp [mulR, hP, hip, hjp]
        · by_cases hpeq : p = i
          · subst hpeq
            by_cases hj1 : 1 ≤ j
            · rw [sumInt_single (j + 1) (j - 1) _ (by omega)]
              · have hjq : j - (j - 1) = 1 := by omega
                simp [mulR, hP, hj1, hjq]
              · intro q hq hne
                have hjq : j - q ≠ 1 := by omega
                simp [mulR, hP, hjq]
            · apply Eq.trans (sumInt_zero (j + 1) _ _)
              · simp [hj1]
              · intro q hq
                have hj0 : j = 0 := by omega
                subst hj0
                simp [mulR, hP]
          · apply Eq.trans (sumInt_zero (j + 1) _ _)
            · simp [hpi1, hpeq]
            · intro q hq
              have hip0 : i - p ≠ 0 := by omega
              have hip1 : i - p ≠ 1 := by omega
              simp [mulR, hP, hip0, hip1]
      rw [sumInt_congr (i + 1) _ _ (fun p hp => hinner p (by omega))]
      -- Split sum of two terms
      have hsplit : ∀ n (f g : Nat → Int), sumInt n (fun p => f p + g p) = sumInt n f + sumInt n g := by
        intro n f g
        induction n with
        | zero => simp [sumInt]
        | succ s ihs => simp only [sumInt, ihs]; omega
      rw [hsplit]
      have hT1 : sumInt (i + 1) (fun p => if p + 1 = i then (powPS2 P k p j).1 else 0) =
          if 1 ≤ i then (powPS2 P k (i - 1) j).1 else 0 := by
        by_cases hi1 : 1 ≤ i
        · rw [sumInt_single (i + 1) (i - 1) _ (by omega)]
          · have : i - 1 + 1 = i := by omega
            simp [hi1, this]
          · intro p hp hne
            have : p + 1 ≠ i := by omega
            simp [this]
        · simp only [hi1, ite_false]
          apply sumInt_zero
          intro p _
          have : p + 1 ≠ i := by omega
          simp [this]
      have hT2 : sumInt (i + 1) (fun p => if p = i ∧ 1 ≤ j then (powPS2 P k p (j - 1)).1 else 0) =
          if 1 ≤ j then (powPS2 P k i (j - 1)).1 else 0 := by
        rw [sumInt_single (i + 1) i _ (by omega)]
        · simp
        · intro p hp hne; simp [hne]
      rw [hT1, hT2]
    rw [hstep, ih, ih]
    by_cases hsum : i + j = k + 1
    · simp only [hsum, ite_true]
      cases i with
      | zero =>
        have hj1 : 1 ≤ j := by omega
        have hsum2 : 0 + (j - 1) = k := by omega
        simp [hj1, hsum2]
      | succ i' =>
        cases j with
        | zero =>
          have hsum1 : i' + 0 = k := by omega
          have hi'eq : i' = k := by omega
          subst hi'eq
          simp [hsum1, Nat.choose_self]
        | succ j' =>
          have hsum1 : i' + (j' + 1) = k := by omega
          have hsum2 : (i' + 1) + j' = k := by omega
          simp only [Nat.succ_sub_one, hsum1, hsum2, ite_true,
                     show (1 ≤ i' + 1) by omega, show (1 ≤ j' + 1) by omega]
          rw [Nat.choose_succ_succ]; rfl
    · simp only [hsum, ite_false]
      have h1 : (if 1 ≤ i then (if i - 1 + j = k then Int.ofNat (Nat.choose k (i - 1)) else 0) else 0) = 0 := by
        by_cases hi1 : 1 ≤ i
        · have hne : ¬ (i - 1 + j = k) := by omega
          simp [hi1, hne]
        · simp [hi1]
      have h2 : (if 1 ≤ j then (if i + (j - 1) = k then Int.ofNat (Nat.choose k i) else 0) else 0) = 0 := by
        by_cases hj1 : 1 ≤ j
        · have hne : ¬ (i + (j - 1) = k) := by omega
          simp [hj1, hne]
        · simp [hj1]
      rw [h1, h2, Int.add_zero]

end OMA_mo_343558_Proof

open OMA_mo_343558_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_343558.main := by
  intro binomGcd gamma C isSymCocycle zeroR' oneR' addR' mulR' sumR' basisB negBasisB
    onePS2' mulPS2' powPS2' compPS2 expCoeff logCoeff logX expX logXplusLogY hFGL hurewiczIndec
  have hbinom_eq : ∀ m, binomGcd m = binomGcdLoop m (m - 1) := fun m =>
    (binomGcdLoop_eq_rec m (m - 1)).symm
  have hgamma_eq : ∀ n, gamma n = binomGcdLoop (n + 1) n := fun n => by
    dsimp only [gamma]
    rw [hbinom_eq (n + 1)]
    rfl
  have hgamma_pos : ∀ n, 1 ≤ n → 1 ≤ gamma n := fun n hn => by
    rw [hgamma_eq n]
    exact binomGcd_pos n hn
  have hgamma_dvd_choose : ∀ n i, 1 ≤ n → 1 ≤ i → i ≤ n → gamma n ∣ Nat.choose (n + 1) i := by
    intro n i _ hi1 hin
    rw [hgamma_eq n]
    exact binomGcdLoop_dvd (n + 1) n i hi1 hin
  have hgamma_mul_C : ∀ n i, 1 ≤ n → 1 ≤ i → i ≤ n →
      Int.ofNat (gamma n) * C n i = Int.ofNat (Nat.choose (n + 1) i) := by
    intro n i hn hi1 hin
    dsimp only [C]
    change Int.ofNat (gamma n * (Nat.choose (n + 1) i / gamma n)) = _
    rw [Nat.mul_div_cancel' (hgamma_dvd_choose n i hn hi1 hin)]
  have hgamma_pp : ∀ p t, Nat.Prime p → 1 ≤ t → gamma (p ^ t - 1) = p := by
    intro p t hp ht
    have hpt1 : 1 ≤ p ^ t := Nat.pow_pos (by have := hp.two_le; omega)
    have hsub : p ^ t - 1 + 1 = p ^ t := by omega
    rw [hgamma_eq (p ^ t - 1), hsub]
    exact binomGcd_prime_pow hp ht
  have hgamma_npp : ∀ n, 1 ≤ n → (¬ ∃ p t, Nat.Prime p ∧ 1 ≤ t ∧ n + 1 = p ^ t) →
      gamma n = 1 := by
    intro n hn hnot
    rw [hgamma_eq n]
    exact binomGcd_not_prime_pow n hn hnot
  -- Unify local R/PS2 definitions with private helpers
  have hsumR_eq : sumR' = sumR := by
    funext n f
    exact (sumR_eq_rec n f).symm
  have hpowPS2_eq : powPS2' = powPS2 := by
    funext P m
    have hmul_eq : mulPS2' = mulPS2 := by
      funext A B i j
      dsimp only [mulPS2', mulPS2]
      rw [hsumR_eq]
      rfl
    dsimp only [powPS2']
    rw [hmul_eq]
    exact (powPS2_eq_rec P m).symm
  have hcomp_eq : ∀ s P i j, compPS2 s P i j =
      sumR (i + j) (fun k => mulR (s (k + 1)) (powPS2 P (k + 1) i j)) := by
    intro s P i j
    dsimp only [compPS2]
    rw [hsumR_eq, hpowPS2_eq]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Uniqueness of prime power representation
    intro p q t s hp hq ht hs heq
    have hpt1 : 1 ≤ p ^ t := Nat.pow_pos (by have := hp.two_le; omega)
    have hqs1 : 1 ≤ q ^ s := Nat.pow_pos (by have := hq.two_le; omega)
    exact prime_pow_unique hp hq ht (by omega)
  · -- (1b) Prime-power characterization of gamma
    intro p t hp ht
    have hpt1 : 1 ≤ p ^ t := Nat.pow_pos (by have := hp.two_le; omega)
    refine ⟨hgamma_pp p t hp ht, ?_, ?_, ?_⟩
    · intro i hi1 hile
      exact prime_dvd_choose_prime_pow hp hi1 (by omega)
    · have hvp1 : hasVp p (Nat.choose (p ^ t) (p ^ (t - 1))) 1 := by
        have ht_eq : p ^ t = p ^ (t - 1) * p := by
          have : t = (t - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.pow_succ]
        rw [ht_eq]
        exact choose_km_hasVp hp (by have := hp.two_le; omega)
          ⟨⟨1, by simp⟩, fun h => by
            rw [Nat.pow_two] at h
            have hle := Nat.le_of_dvd (by have := hp.two_le; omega) h
            have hp2 := hp.two_le
            have : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
            omega⟩
      exact hvp1.2
    · intro p' hp' hne hdiv
      rw [Nat.choose_one_right] at hdiv
      have hp'p : p' ∣ p := prime_dvd_pow hp' hdiv
      rcases hp.eq_one_or_self_of_dvd p' hp'p with h1 | h2
      · exact absurd h1 (by have := hp'.two_le; omega)
      · exact hne h2
  · -- (1c) Non-prime-power characterization of gamma
    exact hgamma_npp
  · -- (2) Lazard's symmetric 2-cocycle theorem
    intro n hn
    have hgne : Int.ofNat (gamma n) ≠ 0 :=
      Int.ofNat_ne_zero.mpr (by have := hgamma_pos n hn; omega)
    have hC1_pos : 0 < C n 1 := by
      have h1 := hgamma_mul_C n 1 hn (by omega) hn
      rw [Nat.choose_one_right] at h1
      have hC_nn : 0 ≤ C n 1 := Int.natCast_nonneg _
      have hne0 : C n 1 ≠ 0 := by
        intro h0
        rw [h0, Int.mul_zero] at h1
        exact Int.ofNat_ne_zero.mpr (by omega : n + 1 ≠ 0) h1.symm
      omega
    refine ⟨fun i hi1 hin => hgamma_mul_C n i hn hi1 hin, ?_, ?_⟩
    · -- C n is a symmetric 2-cocycle
      constructor
      · intro i hi1 hin
        dsimp only [C]
        rw [Nat.choose_symm (by omega)]
      · intro i j k hi1 hj1 hk1 hsum
        apply Int.eq_of_mul_eq_mul_left hgne
        have hL : Int.ofNat (gamma n) * (Int.ofNat (Nat.choose (i + j) i) * C n (i + j)) =
            Int.ofNat (Nat.choose (i + j) i * Nat.choose (n + 1) (i + j)) := by
          rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat (gamma n)), Int.mul_assoc,
              hgamma_mul_C n (i + j) hn (by omega) (by omega)]; rfl
        have hR : Int.ofNat (gamma n) * (Int.ofNat (Nat.choose (j + k) j) * C n i) =
            Int.ofNat (Nat.choose (j + k) j * Nat.choose (n + 1) i) := by
          rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat (gamma n)), Int.mul_assoc,
              hgamma_mul_C n i hn hi1 (by omega)]; rfl
        rw [hL, hR, choose_cocycle_nat n i j k hsum]
    · -- Universality: every symmetric 2-cocycle is a unique integer multiple of C n
      intro c ⟨_, hcoc⟩
      -- Key proportional identity: C n 1 * c m = C n m * c 1 for all 1 ≤ m ≤ n
      have hprop : ∀ m, 1 ≤ m → m ≤ n → C n 1 * c m = C n m * c 1 := by
        intro m hm1 hmn
        by_cases hm_eq : m = 1
        · subst hm_eq; rfl
        · have h2m : 2 ≤ m := by omega
          have heq1 := hcoc 1 (m - 1) (n + 1 - m) (by omega) (by omega) (by omega) (by omega)
          have h1m : 1 + (m - 1) = m := by omega
          have hjm : (m - 1) + (n + 1 - m) = n := by omega
          rw [h1m, hjm] at heq1
          have hcm1 : Nat.choose m 1 = m := Nat.choose_one_right m
          rw [hcm1] at heq1
          -- Multiply heq1 by (n + 1)
          have hstep : Int.ofNat m * (Int.ofNat (n + 1) * c m) =
              Int.ofNat m * (Int.ofNat (Nat.choose (n + 1) m) * c 1) := by
            have hnat := mul_choose_eq_mul_choose_pred (n + 1) m hm1 (by omega)
            have hnatI : Int.ofNat m * Int.ofNat (Nat.choose (n + 1) m) =
                Int.ofNat (n + 1) * Int.ofNat (Nat.choose n (m - 1)) := congrArg Int.ofNat hnat
            calc Int.ofNat m * (Int.ofNat (n + 1) * c m)
                = Int.ofNat (n + 1) * (Int.ofNat m * c m) := by
                  rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat m), Int.mul_assoc]
              _ = Int.ofNat (n + 1) * (Int.ofNat (Nat.choose n (m - 1)) * c 1) := by rw [heq1]
              _ = (Int.ofNat (n + 1) * Int.ofNat (Nat.choose n (m - 1))) * c 1 := by
                  rw [Int.mul_assoc]
              _ = (Int.ofNat m * Int.ofNat (Nat.choose (n + 1) m)) * c 1 := by rw [← hnatI]
              _ = Int.ofNat m * (Int.ofNat (Nat.choose (n + 1) m) * c 1) := Int.mul_assoc _ _ _
          have hprop0 : Int.ofNat (n + 1) * c m = Int.ofNat (Nat.choose (n + 1) m) * c 1 :=
            Int.eq_of_mul_eq_mul_left (Int.ofNat_ne_zero.mpr (by omega : m ≠ 0)) hstep
          apply Int.eq_of_mul_eq_mul_left hgne
          rw [← Int.mul_assoc, ← Int.mul_assoc,
              hgamma_mul_C n 1 hn (by omega) hn,
              hgamma_mul_C n m hn hm1 hmn, Nat.choose_one_right]
          exact hprop0
      -- Bézout combination for C n
      rcases binomGcdLoop_bezout (n + 1) n with ⟨u, hu⟩
      have hbezC : sumInt n (fun j => u j * C n (j + 1)) = 1 := by
        apply Int.eq_of_mul_eq_mul_left hgne
        rw [Int.mul_one, sumInt_mul_left]
        have hcongr : sumInt n (fun j => Int.ofNat (gamma n) * (u j * C n (j + 1))) =
            sumInt n (fun j => u j * Int.ofNat (Nat.choose (n + 1) (j + 1))) := by
          apply sumInt_congr
          intro j hj
          rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat (gamma n)), Int.mul_assoc,
              hgamma_mul_C n (j + 1) hn (by omega) (by omega)]
        rw [hcongr, hu, hgamma_eq n]
      let r : Int := sumInt n (fun j => u j * c (j + 1))
      have hr1 : C n 1 * r = c 1 := by
        dsimp only [r]
        rw [sumInt_mul_left]
        have hcongr : sumInt n (fun j => C n 1 * (u j * c (j + 1))) =
            sumInt n (fun j => u j * C n (j + 1) * c 1) := by
          apply sumInt_congr
          intro j hj
          rw [← Int.mul_assoc, Int.mul_comm (C n 1), Int.mul_assoc,
              hprop (j + 1) (by omega) (by omega), Int.mul_assoc]
        rw [hcongr, ← sumInt_mul_right, hbezC, Int.one_mul]
      refine ⟨r, ?_, ?_⟩
      · intro i hi1 hin
        apply Int.eq_of_mul_eq_mul_left (by omega : C n 1 ≠ 0)
        rw [hprop i hi1 hin, ← hr1, ← Int.mul_assoc, Int.mul_comm (C n i), Int.mul_assoc,
            Int.mul_comm (C n i) r]
      · intro r' hr'
        have h1 : r' * C n 1 = r * C n 1 := by
          have ha := hr' 1 (by omega) hn
          rw [← ha, ← hr1, Int.mul_comm]
        exact Int.eq_of_mul_eq_mul_right (by omega : C n 1 ≠ 0) h1
  · -- (3a) g⁻¹(g(X)) = X modulo I^2
    intro i j
    rw [hcomp_eq]
    have hlogX_fst : ∀ a b, (logX a b).1 = if a = 1 ∧ b = 0 then 1 else 0 := by
      intro a b
      dsimp only [logX, logCoeff, zeroR', oneR', negBasisB]
      by_cases hb : b = 0
      · subst hb
        by_cases ha0 : a = 0
        · subst ha0; simp
        · by_cases ha1 : a = 1
          · subst ha1; simp
          · simp [ha0, ha1]
      · simp [hb]
    have hterm_ge2 : ∀ k, 1 ≤ k →
        mulR (expCoeff (k + 1)) (powPS2 logX (k + 1) i j) =
          (0, fun m => if i = k + 1 ∧ j = 0 ∧ m = k then 1 else 0) := by
      intro k hk
      have he : expCoeff (k + 1) = (0, fun m => if m = k then 1 else 0) := by
        dsimp only [expCoeff, basisB]
        have hk0 : k ≠ 0 := by omega
        simp [hk0]
      rw [he]
      apply Prod.ext
      · simp [mulR]
      · funext m
        simp only [mulR, Int.zero_mul, Int.zero_add, powPS2_fst_single logX hlogX_fst]
        by_cases h1 : i = k + 1 ∧ j = 0
        · by_cases h2 : m = k
          · simp [h1, h2]
          · simp [h1, h2]
        · have hne : ¬ (i = k + 1 ∧ j = 0 ∧ m = k) := fun ⟨a, b, _⟩ => h1 ⟨a, b⟩
          simp [h1, hne]
    apply Prod.ext
    · rw [sumR_fst]
      by_cases h0 : i + j = 0
      · have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0
        simp [sumInt, zeroR']
      · rw [sumInt_single (i + j) 0 _ (by omega)]
        · have he1 : expCoeff 1 = oneR := by simp [expCoeff, oneR', oneR]
          rw [he1, powPS2_one]
          simp only [mulR, oneR, Int.one_mul, hlogX_fst]
          by_cases h10 : i = 1 ∧ j = 0 <;> simp [h10, oneR', zeroR']
        · intro k hk hne
          rw [hterm_ge2 k (by omega)]
    · funext m
      rw [sumR_snd]
      by_cases h0 : i + j = 0
      · have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0
        simp [sumInt, zeroR']
      · by_cases h1 : i + j = 1
        · rw [sumInt_single (i + j) 0 _ (by omega)]
          · have he1 : expCoeff 1 = oneR := by simp [expCoeff, oneR', oneR]
            rw [he1, powPS2_one]
            simp only [mulR, oneR, Int.one_mul, Int.mul_zero, Int.add_zero]
            by_cases h10 : i = 1 ∧ j = 0
            · rcases h10 with ⟨hi, hj⟩; subst hi; subst hj
              simp [logX, logCoeff, oneR']
            · have : i = 0 ∧ j = 1 := by omega
              rcases this with ⟨hi, hj⟩; subst hi; subst hj
              simp [logX, zeroR']
          · intro k hk hne; omega
        · -- i + j ≥ 2
          by_cases hj0 : j = 0
          · subst hj0
            have hi2 : 2 ≤ i := by omega
            rw [Nat.add_zero, sumInt_two i 0 (i - 1) _ (by omega) (by omega) (by omega)]
            · have he1 : expCoeff 1 = oneR := by simp [expCoeff, oneR', oneR]
              rw [he1, powPS2_one, hterm_ge2 (i - 1) (by omega)]
              have hi_sub : i - 1 + 1 = i := by omega
              simp only [mulR, oneR, Int.one_mul, Int.mul_zero, Int.add_zero, hi_sub,
                         logX, ite_true, logCoeff, negBasisB,
                         show i ≠ 0 by omega, show i ≠ 1 by omega, ite_false]
              by_cases hm : m = i - 1
              · subst hm; simp [zeroR']
              · simp [hm, zeroR']
            · intro k hk hk0 hki
              rw [hterm_ge2 k (by omega)]
              have hne : i ≠ k + 1 := by omega
              simp [hne]
          · apply Eq.trans (sumInt_zero (i + j) _ _)
            · simp [hj0, zeroR']
            · intro k hk
              cases k with
              | zero =>
                have he1 : expCoeff 1 = oneR := by simp [expCoeff, oneR', oneR]
                rw [he1, powPS2_one]
                simp [mulR, oneR, logX, hj0, zeroR']
              | succ k' =>
                rw [hterm_ge2 (k' + 1) (by omega)]
                simp [hj0]
  · -- (3b) g(g⁻¹(T)) = T modulo I^2
    intro i j
    rw [hcomp_eq]
    have hexpX_fst : ∀ a b, (expX a b).1 = if a = 1 ∧ b = 0 then 1 else 0 := by
      intro a b
      dsimp only [expX, expCoeff, zeroR', oneR', basisB]
      by_cases hb : b = 0
      · subst hb
        by_cases ha0 : a = 0
        · subst ha0; simp
        · by_cases ha1 : a = 1
          · subst ha1; simp
          · simp [ha0, ha1]
      · simp [hb]
    have hterm_ge2 : ∀ k, 1 ≤ k →
        mulR (logCoeff (k + 1)) (powPS2 expX (k + 1) i j) =
          (0, fun m => if i = k + 1 ∧ j = 0 ∧ m = k then -1 else 0) := by
      intro k hk
      have hl : logCoeff (k + 1) = (0, fun m => if m = k then -1 else 0) := by
        dsimp only [logCoeff, negBasisB]
        have hk0 : k ≠ 0 := by omega
        simp [hk0]
      rw [hl]
      apply Prod.ext
      · simp [mulR]
      · funext m
        simp only [mulR, Int.zero_mul, Int.zero_add, powPS2_fst_single expX hexpX_fst]
        by_cases h1 : i = k + 1 ∧ j = 0
        · by_cases h2 : m = k
          · simp [h1, h2]
          · simp [h1, h2]
        · have hne : ¬ (i = k + 1 ∧ j = 0 ∧ m = k) := fun ⟨a, b, _⟩ => h1 ⟨a, b⟩
          simp [h1, hne]
    apply Prod.ext
    · rw [sumR_fst]
      by_cases h0 : i + j = 0
      · have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0
        simp [sumInt, zeroR']
      · rw [sumInt_single (i + j) 0 _ (by omega)]
        · have hl1 : logCoeff 1 = oneR := by simp [logCoeff, oneR', oneR]
          rw [hl1, powPS2_one]
          simp only [mulR, oneR, Int.one_mul, hexpX_fst]
          by_cases h10 : i = 1 ∧ j = 0 <;> simp [h10, oneR', zeroR']
        · intro k hk hne
          rw [hterm_ge2 k (by omega)]
    · funext m
      rw [sumR_snd]
      by_cases h0 : i + j = 0
      · have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0
        simp [sumInt, zeroR']
      · by_cases h1 : i + j = 1
        · rw [sumInt_single (i + j) 0 _ (by omega)]
          · have hl1 : logCoeff 1 = oneR := by simp [logCoeff, oneR', oneR]
            rw [hl1, powPS2_one]
            simp only [mulR, oneR, Int.one_mul, Int.mul_zero, Int.add_zero]
            by_cases h10 : i = 1 ∧ j = 0
            · rcases h10 with ⟨hi, hj⟩; subst hi; subst hj
              simp [expX, expCoeff, oneR']
            · have : i = 0 ∧ j = 1 := by omega
              rcases this with ⟨hi, hj⟩; subst hi; subst hj
              simp [expX, zeroR']
          · intro k hk hne; omega
        · by_cases hj0 : j = 0
          · subst hj0
            have hi2 : 2 ≤ i := by omega
            rw [Nat.add_zero, sumInt_two i 0 (i - 1) _ (by omega) (by omega) (by omega)]
            · have hl1 : logCoeff 1 = oneR := by simp [logCoeff, oneR', oneR]
              rw [hl1, powPS2_one, hterm_ge2 (i - 1) (by omega)]
              have hi_sub : i - 1 + 1 = i := by omega
              simp only [mulR, oneR, Int.one_mul, Int.mul_zero, Int.add_zero, hi_sub,
                         expX, ite_true, expCoeff, basisB,
                         show i ≠ 0 by omega, show i ≠ 1 by omega, ite_false]
              by_cases hm : m = i - 1
              · subst hm; simp [zeroR']
              · simp [hm, zeroR']
            · intro k hk hk0 hki
              rw [hterm_ge2 k (by omega)]
              have hne : i ≠ k + 1 := by omega
              simp [hne]
          · apply Eq.trans (sumInt_zero (i + j) _ _)
            · simp [hj0, zeroR']
            · intro k hk
              cases k with
              | zero =>
                have hl1 : logCoeff 1 = oneR := by simp [logCoeff, oneR', oneR]
                rw [hl1, powPS2_one]
                simp [mulR, oneR, expX, hj0, zeroR']
              | succ k' =>
                rw [hterm_ge2 (k' + 1) (by omega)]
                simp [hj0]
  · -- (3c) Universal formal group law hFGL(X, Y) = g⁻¹(g(X) + g(Y)) mod I^2
    intro n i hn hi1 hin
    dsimp only [hFGL]
    rw [hcomp_eq]
    have hP_fst : ∀ a b, (logXplusLogY a b).1 =
        if (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) then 1 else 0 := by
      intro a b
      dsimp only [logXplusLogY, addR', logCoeff, zeroR', oneR', negBasisB]
      by_cases ha1 : a = 1 ∧ b = 0
      · rcases ha1 with ⟨ha, hb⟩; subst ha; subst hb; simp
      · by_cases hb1 : a = 0 ∧ b = 1
        · rcases hb1 with ⟨ha, hb⟩; subst ha; subst hb; simp
        · have hleft : (if b = 0 then (if a = 0 then (0 : Int) else if a = 1 then 1 else 0) else 0) = 0 := by
            by_cases hb0 : b = 0
            · subst hb0
              by_cases ha0 : a = 0
              · simp [ha0]
              · have ha1' : a ≠ 1 := fun h => ha1 ⟨h, rfl⟩
                simp [ha0, ha1']
            · simp [hb0]
          have hright : (if a = 0 then (if b = 0 then (0 : Int) else if b = 1 then 1 else 0) else 0) = 0 := by
            by_cases ha0 : a = 0
            · subst ha0
              by_cases hb0 : b = 0
              · simp [hb0]
              · have hb1' : b ≠ 1 := fun h => hb1 ⟨rfl, h⟩
                simp [hb0, hb1']
            · simp [ha0]
          have hor : ¬ ((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) := fun h => h.elim ha1 hb1
          simp only [hor, ite_false]
          have hL' : (if b = 0 then (if a = 0 then ((0 : Int), fun _ : Nat => (0 : Int))
              else if a = 1 then (1, fun _ => 0) else (0, fun k => if k = a - 1 then -1 else 0))
              else (0, fun _ => 0)).1 =
              (if b = 0 then (if a = 0 then (0 : Int) else if a = 1 then 1 else 0) else 0) := by
            by_cases hb0 : b = 0
            · by_cases ha0 : a = 0
              · simp [hb0, ha0]
              · by_cases ha1' : a = 1 <;> simp [hb0, ha0, ha1']
            · simp [hb0]
          have hR' : (if a = 0 then (if b = 0 then ((0 : Int), fun _ : Nat => (0 : Int))
              else if b = 1 then (1, fun _ => 0) else (0, fun k => if k = b - 1 then -1 else 0))
              else (0, fun _ => 0)).1 =
              (if a = 0 then (if b = 0 then (0 : Int) else if b = 1 then 1 else 0) else 0) := by
            by_cases ha0 : a = 0
            · by_cases hb0 : b = 0
              · simp [ha0, hb0]
              · by_cases hb1' : b = 1 <;> simp [ha0, hb0, hb1']
            · simp [ha0]
          rw [hL', hR', hleft, hright]
          rfl
    have hP_pos : logXplusLogY i (n + 1 - i) = zeroR := by
      have hi0 : i ≠ 0 := by omega
      have hj0 : n + 1 - i ≠ 0 := by omega
      dsimp only [logXplusLogY]
      simp [hi0, hj0, addR', zeroR', zeroR]
    have hsum_ij : i + (n + 1 - i) = n + 1 := by omega
    rw [hsum_ij]
    have hterm_ge2 : ∀ k, 1 ≤ k →
        mulR (expCoeff (k + 1)) (powPS2 logXplusLogY (k + 1) i (n + 1 - i)) =
          (0, fun m => if k = n ∧ m = n then Int.ofNat (Nat.choose (n + 1) i) else 0) := by
      intro k hk
      have he : expCoeff (k + 1) = (0, fun m => if m = k then 1 else 0) := by
        dsimp only [expCoeff, basisB]
        have hk0 : k ≠ 0 := by omega
        simp [hk0]
      rw [he]
      apply Prod.ext
      · simp [mulR]
      · funext m
        simp only [mulR, Int.zero_mul, Int.zero_add,
                   powPS2_fst_sum logXplusLogY hP_fst, hsum_ij]
        by_cases hkn : k = n
        · subst hkn
          by_cases hmn : m = k
          · subst hmn; simp
          · simp [hmn]
        · have hne2 : n ≠ k := fun h => hkn h.symm
          simp [hkn, hne2]
    apply Prod.ext
    · rw [sumR_fst]
      apply sumInt_zero
      intro k hk
      cases k with
      | zero =>
        have he1 : expCoeff 1 = oneR := by simp [expCoeff, oneR', oneR]
        rw [he1, powPS2_one, hP_pos]
        simp [mulR, oneR, zeroR]
      | succ k' =>
        rw [hterm_ge2 (k' + 1) (by omega)]
    · funext m
      rw [sumR_snd]
      rw [sumInt_single (n + 1) n _ (by omega)]
      · rw [hterm_ge2 n hn, hgamma_mul_C n i hn hi1 hin]
        simp
      · intro k hk hne
        cases k with
        | zero =>
          have he1 : expCoeff 1 = oneR := by simp [expCoeff, oneR', oneR]
          rw [he1, powPS2_one, hP_pos]
          simp [mulR, oneR, zeroR]
        | succ k' =>
          rw [hterm_ge2 (k' + 1) (by omega)]
          simp [hne]
  · -- (3d) Milnor-Novikov generator criterion: r = ±1 ↔ h_n(r) = ±γ_n
    intro n r hn
    dsimp only [hurewiczIndec]
    have hgne : Int.ofNat (gamma n) ≠ 0 :=
      Int.ofNat_ne_zero.mpr (by have := hgamma_pos n hn; omega)
    constructor
    · rintro (rfl | rfl)
      · left; simp
      · right; simp
    · rintro (h1 | h2)
      · left
        have : r * Int.ofNat (gamma n) = 1 * Int.ofNat (gamma n) := by rw [Int.one_mul]; exact h1
        exact Int.eq_of_mul_eq_mul_right hgne this
      · right
        have : r * Int.ofNat (gamma n) = (-1) * Int.ofNat (gamma n) := by
          rw [h2, Int.neg_one_mul]
        exact Int.eq_of_mul_eq_mul_right hgne this
  · -- (4a) Prime-power divisibility for polynomial generators
    intro p t r hp ht hr
    dsimp only [hurewiczIndec]
    rw [hgamma_pp p t hp ht]
    have hpm : r * Int.ofNat p = Int.ofNat p ∨ r * Int.ofNat p = -Int.ofNat p := by
      rcases hr with rfl | rfl
      · left; simp
      · right; simp
    refine ⟨⟨r, by rw [Int.mul_comm]⟩, ?_, ?_⟩
    · intro hdvd
      have hdvd_p : Int.ofNat (p ^ 2) ∣ Int.ofNat p := by
        rcases hpm with h1 | h2
        · rw [h1] at hdvd; exact hdvd
        · rw [h2] at hdvd; exact Int.dvd_neg.mp hdvd
      have hnat : p ^ 2 ∣ p := Int.ofNat_dvd.mp hdvd_p
      have hle := Nat.le_of_dvd (by have := hp.two_le; omega) hnat
      rw [Nat.pow_two] at hle
      have hp2 := hp.two_le
      have : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
      omega
    · intro p' hp' hne hdvd
      have hdvd_p : Int.ofNat p' ∣ Int.ofNat p := by
        rcases hpm with h1 | h2
        · rw [h1] at hdvd; exact hdvd
        · rw [h2] at hdvd; exact Int.dvd_neg.mp hdvd
      have hnat : p' ∣ p := Int.ofNat_dvd.mp hdvd_p
      rcases hp.eq_one_or_self_of_dvd p' hnat with h1 | h2
      · exact absurd h1 (by have := hp'.two_le; omega)
      · exact hne h2
  · -- (4b) Non-prime-power divisibility for polynomial generators
    intro n r hn hnot hr
    dsimp only [hurewiczIndec]
    rw [hgamma_npp n hn hnot]
    have hpm : r * Int.ofNat 1 = 1 ∨ r * Int.ofNat 1 = -1 := by
      rcases hr with rfl | rfl
      · left; simp
      · right; simp
    refine ⟨hpm, ?_⟩
    intro p hp hdvd
    have hdvd1 : Int.ofNat p ∣ Int.ofNat 1 := by
      rcases hpm with h1 | h2
      · rw [h1] at hdvd; exact hdvd
      · rw [h2] at hdvd; exact Int.dvd_neg.mp hdvd
    have hnat : p ∣ 1 := Int.ofNat_dvd.mp hdvd1
    have hle := Nat.le_of_dvd (by omega) hnat
    have := hp.two_le
    omega
