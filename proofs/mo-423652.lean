import OMAStatements.S_mo_423652

/-!
# Proof of Zhi-Wei Sun's two conjectures for primes `p ≡ 1 (mod 8)` (MO 423652)

We prove both conjectures of Zhi-Wei Sun (MathOverflow 423652, May 2022) for every prime
`p ≡ 1 (mod 8)`:
1. `P p 6 1 ≡ -2^((p-1)/4) [ZMOD p]` and `P p (-6) 1 ≡ -2^((p-1)/4) [ZMOD p]`;
2. for all `x y : ℤ` with `(p : ℤ) = x^2 + 2 * y^2` and `x % 4 = 1`,
   `P p 4 2 ≡ (if (x + 3) % 8 = 0 then 1 else -1) * 2^((p-1)/4) [ZMOD p]` and
   `P p (-4) 2 ≡ (if (x + 3) % 8 = 0 then 1 else -1) * 2^((p-1)/4) [ZMOD p]`.
-/

namespace Mo423652

open Finset

/-! ## Section 1. Representation `p = c^2 + 6 c d + d^2`, quadratic reciprocity, and Wilson -/

private lemma filter_le_part {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) (h : ℕ) :
    (s.filter (fun x => f x ≤ h) ∪ s.filter (fun x => h < f x) = s) ∧
      Disjoint (s.filter (fun x => f x ≤ h)) (s.filter (fun x => h < f x)) :=
  ⟨by ext x; simp only [mem_union, mem_filter]
      exact ⟨by rintro (h0 | h0) <;> exact h0.1,
        fun hx => (le_or_gt (f x) h).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩,
   disjoint_left.2 fun _ h1 h2 => not_lt_of_ge (mem_filter.1 h1).2 (mem_filter.1 h2).2⟩

private lemma sum_icc_shift {M : Type*} [AddCommMonoid M] (a L : ℕ) (f : ℕ → M) :
    (∑ r ∈ Icc (a + 1) (a + L), f r) = ∑ x ∈ Icc 1 L, f (a + x) :=
  sum_bij (fun r _ => r - a)
    (fun _ hr => mem_Icc.2 ⟨Nat.le_sub_of_add_le' (mem_Icc.1 hr).1,
      Nat.sub_le_iff_le_add'.2 (mem_Icc.1 hr).2⟩)
    (fun _ h₁ _ h₂ e => by
      have := congrArg (a + ·) e
      rwa [Nat.add_sub_of_le (le_of_lt (mem_Icc.1 h₁).1),
        Nat.add_sub_of_le (le_of_lt (mem_Icc.1 h₂).1)] at this)
    (fun x hx => ⟨a + x, mem_Icc.2 ⟨Nat.add_le_add_left (mem_Icc.1 hx).1 a,
      Nat.add_le_add_left (mem_Icc.1 hx).2 a⟩, Nat.add_sub_cancel_left a x⟩)
    (fun r hr => congrArg f (Nat.add_sub_of_le (le_of_lt (mem_Icc.1 hr).1)).symm)

private lemma two_pos_mul {n : ℕ} (hn : 0 < n) : 0 < 2 * n := Nat.mul_pos two_pos hn

private lemma div_lt_mul' {x y z : ℕ} (hy : 0 < y) : x / y < z ↔ x < y * z :=
  ⟨fun h => lt_of_lt_of_le
      (by rw [← Nat.div_add_mod x y]; exact Nat.add_lt_add_left (Nat.mod_lt x hy) _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left y h),
   fun h => Nat.lt_of_not_ge fun g => not_le_of_gt h
      (le_trans (Nat.mul_le_mul_left y g) (Nat.mul_div_le x y))⟩

private lemma neg_mod_invol {m r : ℕ} (hm : 0 < m) (hr : r < m) :
    (m - (m - r) % m) % m = r := by
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt hm hpos), Nat.sub_sub_self (le_of_lt hr), Nat.mod_eq_of_lt hr]

private lemma sub_mod_eq {N d t : ℕ} (hd : 0 < d) (ht : t < N) (hdv : d ∣ N) :
    (N - t) % d = (d - t % d) % d := by
  rcases hdv with ⟨k, hk⟩
  rcases Nat.eq_zero_or_pos (t % d) with h0 | _
  · rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
    rw [h0, Nat.sub_zero, Nat.mod_self, hk, hq, ← Nat.mul_sub_left_distrib, Nat.mul_mod_right]
  · have hq := Nat.div_add_mod t d
    have hlt := Nat.mod_lt t hd
    have hle : t / d + 1 ≤ k := Nat.succ_le_of_lt ((div_lt_mul' hd).2 (hk ▸ ht))
    have he : N - t = (d - t % d) + (k - (t / d + 1)) * d := by
      zify [le_of_lt ht, le_of_lt hlt, hle] at hk hq ⊢
      rw [sub_mul, add_mul, one_mul, mul_comm (t / d : ℤ) (d : ℤ)]; linarith
    rw [he, Nat.add_mul_mod_self_right]

private lemma card_icc_one (n : ℕ) : (Icc 1 n).card = n := by
  rw [Nat.card_Icc, Nat.add_sub_cancel]

private lemma mul_sub_div_ndvd {a b x : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : x < b)
    (hnd : ¬b ∣ a * x) : a * (b - x) / b = a - 1 - a * x / b ∧ a * x / b ≤ a - 1 := by
  have hrm : 0 < a * x % b := Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  have hlt : a * x % b < b := Nat.mod_lt _ hb
  have hle : a * x / b ≤ a - 1 := Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul
    (by rw [mul_comm b a]; exact Nat.mul_lt_mul_of_pos_left hx ha))
  have hq := (Nat.div_add_mod (a * x) b).symm
  have hsub1 : (a - 1 - a * x / b + a * x / b + 1) * b = a * b :=
    congrArg (· * b) (by omega)
  have he : a * (b - x) = (a - 1 - a * x / b) * b + (b - a * x % b) := by
    zify [le_of_lt hx, hle, ha, le_of_lt hlt] at hq hsub1 ⊢; linarith
  exact ⟨by rw [he, mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt (Nat.sub_lt hb hrm), add_zero],
    hle⟩

private lemma sum_icc_sub {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ x ∈ Icc 1 (n - 1), f (n - x)) = ∑ x ∈ Icc 1 (n - 1), f x :=
  have hlt : ∀ {x}, x ∈ Icc 1 (n - 1) → x < n := fun hx =>
    Nat.lt_of_le_pred (lt_of_lt_of_le one_pos (le_trans (mem_Icc.1 hx).1
      (le_trans (mem_Icc.1 hx).2 (Nat.sub_le n 1)))) (mem_Icc.1 hx).2
  have hinv : ∀ {x}, x ∈ Icc 1 (n - 1) → n - (n - x) = x := fun hx =>
    Nat.sub_sub_self (le_of_lt (hlt hx))
  have hmem : ∀ {x}, x ∈ Icc 1 (n - 1) → n - x ∈ Icc 1 (n - 1) := fun hx =>
    mem_Icc.2 ⟨Nat.sub_pos_of_lt (hlt hx), Nat.sub_le_sub_left (mem_Icc.1 hx).1 n⟩
  sum_bij (fun x _ => n - x) (fun _ hx => hmem hx)
    (fun _ h₁ _ h₂ e => by rw [← hinv h₁, ← hinv h₂, e])
    (fun x hx => ⟨n - x, hmem hx, hinv hx⟩) (fun _ _ => rfl)

private lemma zp_ne0 {p n : ℕ} (h1 : 1 ≤ n) (h2 : n < p) : (n : ZMod p) ≠ 0 := fun e =>
  not_le_of_gt h2 (Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff n p).1 e))

private lemma icc_split {a b : ℕ} (h : a ≤ b) : Icc 1 b = Icc 1 a ∪ Icc (a + 1) b := by
  ext x; simp only [mem_union, mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ => (le_or_gt x a).imp (⟨h1, ·⟩) (fun g => ⟨Nat.succ_le_of_lt g, h2⟩),
    by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); · exact ⟨h1, le_trans h2 h⟩
       · exact ⟨le_trans (Nat.le_add_left 1 a) h1, h2⟩⟩

private lemma mod2_part (s : Finset ℕ) :
    (s = s.filter (fun k => k % 2 = 0) ∪ s.filter (fun k => k % 2 = 1)) ∧
      Disjoint (s.filter (fun k => k % 2 = 0)) (s.filter (fun k => k % 2 = 1)) :=
  ⟨by ext x; simp only [mem_union, mem_filter]
      exact ⟨fun hx => (Nat.mod_two_eq_zero_or_one x).imp (⟨hx, ·⟩) (⟨hx, ·⟩),
        by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx⟩,
   disjoint_left.2 fun _ h1 h2 => by
     have := (mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2; cases this⟩

private lemma hp8_ne2 {p : ℕ} (hp8 : p % 8 = 1) : p ≠ 2 := fun e => by rw [e] at hp8; cases hp8

private lemma hp8_lt {p : ℕ} [Fact p.Prime] : (p - 1) / 2 < p :=
  lt_of_le_of_lt (Nat.div_le_self _ 2) (Nat.sub_lt (Fact.out : p.Prime).pos one_pos)

private lemma hp8_evh {p : ℕ} (hp8 : p % 8 = 1) : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩

private lemma ev_2div {d : ℕ} (hde : d % 2 = 0) :
    2 * (@Nat.cast ℤ instNatCastInt (d / 2)) = (d : ℤ) := by
  exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hde)

private lemma ev_one_lt {d : ℕ} (hd : 0 < d) (hde : d % 2 = 0) : 1 < d :=
  lt_of_le_of_ne hd fun e => by rw [← e] at hde; cases hde

private lemma lt_two_mul_self {d : ℕ} (hd : 0 < d) : d < 2 * d := by
  rw [Nat.two_mul]; exact Nat.lt_add_of_pos_left hd

private lemma lt_two_mul_of_lt {k d : ℕ} (h : k < d) : k < 2 * d :=
  lt_trans h (lt_two_mul_self (lt_of_le_of_lt (Nat.zero_le k) h))

private lemma hp8_h_ne0 {p i : ℕ} [Fact p.Prime] (h1 : 1 ≤ i) (h2 : i ≤ (p - 1) / 2) :
    (i : ZMod p) ≠ 0 := zp_ne0 h1 (lt_of_le_of_lt h2 hp8_lt)

private lemma cd_lt_p {p c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hpcd : c ^ 2 + 6 * c * d + d ^ 2 = p) :
    2 < p ∧ c < p ∧ d < p ∧ (c : ZMod p) ≠ 0 ∧ (d : ZMod p) ≠ 0 := by
  have h6 : 6 * (c * d) ≤ p := by rw [← hpcd, ← mul_assoc]; omega
  have h1 : c < p := by have := Nat.mul_le_mul_left c hd; omega
  have h2 : d < p := by have := Nat.mul_le_mul_right d hc; omega
  exact ⟨by have := Nat.mul_pos hc hd; omega, h1, h2, zp_ne0 hc h1, zp_ne0 hd h2⟩

private lemma sum_filter_ev {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ k ∈ (Icc 1 (2 * n - 1)).filter (fun k => k % 2 = 0), f k) =
      ∑ y ∈ Icc 1 (n - 1), f (2 * y) :=
  sum_bij (fun k _ => k / 2)
    (fun k hk => by simp only [mem_filter, mem_Icc] at hk ⊢; omega)
    (fun k₁ h₁ k₂ h₂ _ => by simp only [mem_filter] at h₁ h₂; omega)
    (fun y hy => ⟨2 * y, by simp only [mem_filter, mem_Icc] at hy ⊢; omega,
      Nat.mul_div_cancel_left y two_pos⟩)
    (fun k hk => congrArg f (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (mem_filter.1 hk).2)).symm)

private lemma prod_hh_lt2 {M : Type*} [CommMonoid M] (h : ℕ) (F G : ℕ × ℕ → M)
    (heq : ∀ i j, i < j → F (i, j) = G (j - i, i)) :
    (∏ ij ∈ (Icc 1 h ×ˢ Icc 1 h).filter (fun ij => ij.1 < ij.2), F ij) =
      ∏ ab ∈ (Icc 1 h ×ˢ Icc 1 h).filter (fun ab => ab.1 + ab.2 ≤ h), G ab :=
  prod_bij (fun ij _ => (ij.2 - ij.1, ij.1))
    (fun ⟨_, _⟩ h0 => by simp only [mem_filter, mem_product, mem_Icc] at h0 ⊢; omega)
    (fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ e => by
      simp only [mem_filter, Prod.mk.injEq] at h₁ h₂ e; exact Prod.ext e.2 (by omega))
    (fun ⟨a, b⟩ h0 => ⟨(b, a + b),
      by simp only [mem_filter, mem_product, mem_Icc] at h0 ⊢; omega,
      Prod.ext (Nat.add_sub_cancel_right a b) rfl⟩)
    (fun ⟨i, j⟩ h0 => heq i j (mem_filter.1 h0).2)

private lemma zp2_ne0 {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1) : (2 : ZMod p) ≠ 0 :=
  zp_ne0 (Nat.le_succ 1) (lt_of_le_of_ne (Fact.out : p.Prime).two_le (hp8_ne2 hp8).symm)

private lemma exists_sqrt2 {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1) :
    ∃ s : ZMod p, s ^ 2 = 2 ∧ s ≠ 0 := by
  rcases (ZMod.exists_sq_eq_two_iff (hp8_ne2 hp8)).2 (Or.inl hp8)
    with ⟨s, hs⟩
  exact ⟨s, by rw [sq, ← hs], fun e => zp2_ne0 hp8 (by rw [e, mul_zero] at hs; exact_mod_cast hs)⟩

private lemma icc_disj (a b : ℕ) : Disjoint (Icc 1 a) (Icc (a + 1) b) :=
  disjoint_left.2 fun _ h1 h2 => by simp only [mem_Icc] at h1 h2; exact not_lt_of_ge h1.2 h2.1

private lemma hh_tri (HH : Finset (ℕ × ℕ)) :
    (HH = HH.filter (fun p => p.1 < p.2) ∪ HH.filter (fun p => p.2 < p.1) ∪
      HH.filter (fun p => p.1 = p.2)) ∧
    Disjoint (HH.filter (fun p => p.1 < p.2) ∪ HH.filter (fun p => p.2 < p.1))
      (HH.filter (fun p => p.1 = p.2)) ∧
    Disjoint (HH.filter (fun p => p.1 < p.2)) (HH.filter (fun p => p.2 < p.1)) :=
  ⟨by ext ⟨a, b⟩; simp only [mem_union, mem_filter]
      exact ⟨fun h0 => (lt_trichotomy a b).elim (fun h => Or.inl (Or.inl ⟨h0, h⟩))
          (fun h => h.elim (fun h => Or.inr ⟨h0, h⟩) (fun h => Or.inl (Or.inr ⟨h0, h⟩))),
        by rintro ((⟨h0, _⟩ | ⟨h0, _⟩) | ⟨h0, _⟩) <;> exact h0⟩,
   disjoint_left.2 fun _ a b => by
     simp only [mem_union, mem_filter] at a b
     exact a.elim (fun h => ne_of_lt h.2 b.2) (fun h => ne_of_gt h.2 b.2),
   disjoint_left.2 fun _ a b => by simp only [mem_filter] at a b; exact not_lt_of_gt a.2 b.2⟩

private lemma hh_dichot (HH : Finset (ℕ × ℕ)) (h : ℕ) :
    HH = HH.filter (fun p => p.1 + p.2 ≤ h) ∪ HH.filter (fun p => h < p.1 + p.2) := by
  ext p; simp only [mem_union, mem_filter]
  exact ⟨fun h0 => (le_or_gt (p.1 + p.2) h).imp (⟨h0, ·⟩) (⟨h0, ·⟩),
    by rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> exact h0⟩

private lemma hh_di_disj (HH : Finset (ℕ × ℕ)) (h : ℕ) :
    Disjoint (HH.filter (fun p => p.1 + p.2 ≤ h)) (HH.filter (fun p => h < p.1 + p.2)) :=
  disjoint_left.2 fun _ a b => by simp only [mem_filter] at a b; exact not_lt_of_ge a.2 b.2

private lemma sum_icc_rev_tail (f : ℕ → ℤ) {m h : ℕ} (hm : m ≤ h) :
    (∑ r ∈ Icc 1 m, f (h + 1 - r)) = ∑ u ∈ Icc (h - m + 1) h, f u :=
  have hinv : ∀ {k}, k ≤ h → h + 1 - (h + 1 - k) = k := fun hk =>
    Nat.sub_sub_self (le_trans hk (Nat.le_succ h))
  sum_bij (fun r _ => h + 1 - r)
    (fun r hr => mem_Icc.2 ⟨Nat.le_sub_of_add_le (by
        have h0 : h - m + r ≤ h := by
          have := Nat.add_le_add_left (mem_Icc.1 hr).2 (h - m)
          rwa [Nat.sub_add_cancel hm] at this
        rw [add_right_comm _ 1 r]; exact Nat.add_le_add_right h0 1),
      Nat.le_sub_one_of_lt (Nat.sub_lt_self (mem_Icc.1 hr).1
        (le_trans (mem_Icc.1 hr).2 (le_trans hm (Nat.le_succ h))))⟩)
    (fun _ h₁ _ h₂ e => by
      rw [← hinv (le_trans (mem_Icc.1 h₁).2 hm), ← hinv (le_trans (mem_Icc.1 h₂).2 hm), e])
    (fun u hu => ⟨h + 1 - u, mem_Icc.2 ⟨Nat.sub_pos_of_lt (Nat.lt_succ_of_le (mem_Icc.1 hu).2),
      Nat.sub_le_of_le_add (by
        have := Nat.add_le_add_left (mem_Icc.1 hu).1 m
        rwa [← add_assoc, Nat.add_sub_of_le hm] at this)⟩, hinv (mem_Icc.1 hu).2⟩)
    (fun _ _ => rfl)

private lemma prod_zpow_eq_zpow_sum {ι G : Type*} [CommGroupWithZero G] {s : Finset ι}
    {a : G} (ha : a ≠ 0) (f : ι → ℤ) : (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty, zpow_zero]
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ ha]

private lemma coprime_mod_inj {c d : ℕ} (hcop : Nat.Coprime c d) :
    Set.InjOn (fun b => (d * b) % c) (Icc 1 (c - 1)) := fun b₁ h₁ b₂ h₂ he => by
  have m₁ := mem_Icc.1 h₁; have m₂ := mem_Icc.1 h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hd : c ∣ d * (b₂ - b₁) := by
      rw [mul_tsub]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left d hlt.le)).1 he
    exact absurd (Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hd)) (by omega)
  · have hd : c ∣ d * (b₁ - b₂) := by
      rw [mul_tsub]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left d hlt.le)).1 he.symm
    exact absurd (Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hd)) (by omega)

private lemma coprime_mod_sum {c d : ℕ} (hc : 0 < c) (hcop : Nat.Coprime c d) (f : ℕ → ℤ) :
    ∑ b ∈ Icc 1 (c - 1), f ((d * b) % c) = ∑ b ∈ Icc 1 (c - 1), f b := by
  have hinj := coprime_mod_inj hcop
  have hsub : (Icc 1 (c - 1)).image (fun b => (d * b) % c) ⊆ Icc 1 (c - 1) := fun x hx => by
    rcases mem_image.1 hx with ⟨b, hb, rfl⟩; rw [mem_Icc] at hb ⊢
    have h0 : (d * b) % c ≠ 0 := fun h0 =>
      absurd (Nat.le_of_dvd hb.1 (hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0))) (by omega)
    have hlt := Nat.mod_lt (d * b) hc; omega
  have himg := eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj])
  conv_rhs => rw [← himg, sum_image hinj]

private lemma qmul_add_div {q N r : ℕ} (hN : 0 < N) (hr : r < N) :
    (q * N + r) / N = q := by
  rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hr, add_zero]

private lemma two_pow_half_one {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1) :
    (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
  have heu := legendreSym.eq_pow p (2 : ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.at_two (hp.odd_of_ne_two (hp8_ne2 hp8)),
    ZMod.χ₈_nat_mod_eight, hp8, show p / 2 = (p - 1) / 2 by omega] at heu
  change ((1 : ℤ) : ZMod p) = ((2 : ℤ) : ZMod p) ^ ((p - 1) / 2) at heu
  rw [Int.cast_one, Int.cast_ofNat] at heu; exact heu.symm

private lemma two_pow_quarter_sq {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1) :
    ((2 : ZMod p) ^ ((p - 1) / 4)) ^ 2 = 1 := by
  rw [← pow_mul, show (p - 1) / 4 * 2 = (p - 1) / 2 by omega]
  exact two_pow_half_one hp hp8

private lemma two_pow_quarter_ne_zero {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1) :
    (2 : ZMod p) ^ ((p - 1) / 4) ≠ 0 :=
  pow_ne_zero _ fun h => by
    have := (Fact.out : p.Prime).two_le
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h); omega

private lemma nat_pow_half_of_jacobi {p n : ℕ} [Fact p.Prime] (hj : jacobiSym (n : ℤ) p = 1) :
    (n : ZMod p) ^ ((p - 1) / 2) = 1 := by
  have heu := legendreSym.eq_pow p (n : ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym, hj] at heu
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
  · exact pow_zero _
  · rw [show p / 2 = (p - 1) / 2 by omega, Int.cast_one, Int.cast_natCast] at heu
    exact heu.symm

private lemma jacobi_of_mod_sq {p m : ℕ} (hp8 : p % 8 = 1) (hm : 0 < m)
    (hsq : ∃ z : ℤ, Int.gcd z m = 1 ∧ (p : ℤ) ≡ z ^ 2 [ZMOD (m : ℤ)]) :
    jacobiSym (m : ℤ) p = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.mod_two_eq_zero_or_one m with hev | hodd
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      rcases hsq with ⟨z, hgz, hmz⟩
      have hgk : Int.gcd z k = 1 :=
        Nat.coprime_of_dvd' fun q _ h1 h2 => hgz ▸ Nat.dvd_gcd h1 (dvd_mul_of_dvd_right h2 2)
      have hmk : (p : ℤ) ≡ z ^ 2 [ZMOD (k : ℤ)] :=
        Int.modEq_iff_dvd.2 (dvd_of_mul_left_dvd (by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using Int.modEq_iff_dvd.1 hmz))
      rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left,
        jacobiSym.at_two (Nat.odd_iff.2 (by omega)), ZMod.χ₈_nat_mod_eight, hp8]
      exact (one_mul _).trans (ih k (by omega) (by omega) ⟨z, hgk, hmk⟩)
    · rcases hsq with ⟨z, hgz, hmz⟩
      rw [(jacobiSym.quadratic_reciprocity_one_mod_four (by omega : p % 4 = 1)
        (Nat.odd_iff.2 hodd)).symm, jacobiSym.mod_left' hmz,
        jacobiSym.sq_one' hgz]

private lemma pell_cd_rep {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ c % 2 = 1 ∧ d % 2 = 0 ∧ Nat.Coprime c d ∧
      c ^ 2 + 6 * c * d + d ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs, _⟩ := exists_sqrt2 (p := p) hp8
  let m := Nat.sqrt p
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    simpa only [ZMod.card, Fintype.card_prod, Fintype.card_fin] using Nat.lt_succ_sqrt p
  obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun ab : Fin (m + 1) × Fin (m + 1) => (ab.1.1 : ZMod p) - s * (ab.2.1 : ZMod p)) hcard
  let u : ℤ := (a₁.1 : ℤ) - (a₂.1 : ℤ)
  let v : ℤ := (b₁.1 : ℤ) - (b₂.1 : ℤ)
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; rw [not_or, not_not, not_not] at h
    have h1 : a₁.1 = a₂.1 := by dsimp only [u] at h; omega
    have h2 : b₁.1 = b₂.1 := by dsimp only [v] at h; omega
    exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
  have hdvd : (p : ℤ) ∣ 2 * v ^ 2 - u ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hu : (u : ZMod p) = s * (v : ZMod p) := by
      dsimp only [u, v]; push_cast; linear_combination heq
    push_cast; rw [hu, mul_pow, hs]; ring1
  have hm2 : (m : ℤ) ^ 2 < (p : ℤ) := by
    have : m * m < p := lt_of_le_of_ne (Nat.sqrt_le p) fun h => hp.not_isSquare ⟨m, h.symm⟩
    exact_mod_cast (show m ^ 2 < p by simpa only [sq] using this)
  have hm2n : m ^ 2 < p := by exact_mod_cast hm2
  have hu2 : u ^ 2 < (p : ℤ) := by
    rw [← Int.natAbs_sq]; exact_mod_cast lt_of_le_of_lt (Nat.pow_le_pow_left
      (by dsimp only [u]; have := a₁.2; have := a₂.2; omega) 2) hm2n
  have hv2 : v ^ 2 < (p : ℤ) := by
    rw [← Int.natAbs_sq]; exact_mod_cast lt_of_le_of_lt (Nat.pow_le_pow_left
      (by dsimp only [v]; have := b₁.2; have := b₂.2; omega) 2) hm2n
  have hne0 : 2 * v ^ 2 - u ^ 2 ≠ 0 := fun h0 => by
    have hno : ∀ B : ℕ, ∀ A : ℕ, B ≠ 0 ∨ A ≠ 0 → 2 * B ^ 2 ≠ A ^ 2 := fun B => by
      induction B using Nat.strong_induction_on with
      | h B ih =>
        intro A hBA he
        rcases Nat.prime_two.dvd_of_dvd_pow ⟨B ^ 2, he.symm⟩ with ⟨A', rfl⟩
        have he2 : B ^ 2 = 2 * A' ^ 2 := Nat.eq_of_mul_eq_mul_left two_pos
          (by rw [show 2 * (2 * A' ^ 2) = (2 * A') ^ 2 by ring1, ← he])
        rcases Nat.prime_two.dvd_of_dvd_pow ⟨A' ^ 2, he2⟩ with ⟨B', rfl⟩
        have he3 : 2 * B' ^ 2 = A' ^ 2 := Nat.eq_of_mul_eq_mul_left two_pos
          (by rw [show 2 * (2 * B' ^ 2) = (2 * B') ^ 2 by ring1, he2])
        have hBp : 0 < B' := Nat.pos_of_ne_zero fun z => by
          have hA0 : A' = 0 := sq_eq_zero_iff.1 (by rw [← he3, z, sq, mul_zero, mul_zero])
          exact hBA.elim (fun h => h (by rw [z, mul_zero])) (fun h => h (by rw [hA0, mul_zero]))
        exact ih B' (by omega) A' (Or.inl (ne_of_gt hBp)) he3
    have hna : 2 * v.natAbs ^ 2 = u.natAbs ^ 2 := by
      exact_mod_cast (show 2 * (v.natAbs : ℤ) ^ 2 = (u.natAbs : ℤ) ^ 2 by
        simp only [Int.natAbs_sq]; linarith)
    exact hno v.natAbs u.natAbs (huv.symm.imp Int.natAbs_ne_zero.2 Int.natAbs_ne_zero.2) hna
  rcases hdvd with ⟨k, hk⟩
  have hk1 : k = 1 := by
    have hk0 : k ≠ 0 := fun h => hne0 (by rw [hk, h, mul_zero])
    have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hlo : (p : ℤ) * (-1) < (p : ℤ) * k := by linarith [sq_nonneg v]
    have hhi : (p : ℤ) * k < (p : ℤ) * 2 := by linarith [sq_nonneg u]
    have hk_gt : -1 < k := lt_of_mul_lt_mul_left hlo hp0.le
    have hk_lt : k < 2 := lt_of_mul_lt_mul_left hhi hp0.le
    omega
  let A := u.natAbs; let B := v.natAbs
  have hrep : 2 * (B : ℤ) ^ 2 - (A : ℤ) ^ 2 = (p : ℤ) := by
    simp only [A, B, Int.natAbs_sq]; rw [hk1, mul_one] at hk; exact hk
  have hAp : 0 < A := Nat.pos_of_ne_zero fun h0 => by
    have : (2 : ℤ) ∣ (p : ℤ) := ⟨(B : ℤ) ^ 2,
        by rw [h0, Nat.cast_zero, zero_pow two_ne_zero, sub_zero] at hrep; exact hrep.symm⟩
    omega
  have hAB : A < B := by
    have hlt2 : (A : ℤ) ^ 2 < (B : ℤ) ^ 2 := by
      linarith [hv2, show (B : ℤ) ^ 2 = v ^ 2 from Int.natAbs_sq v]
    have hltN : A * A < B * B := by
      simpa only [sq] using (show A ^ 2 < B ^ 2 by exact_mod_cast hlt2)
    exact Nat.lt_of_not_ge fun g => not_le_of_gt hltN (Nat.mul_le_mul g g)
  have hAo : A % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one A with h | h
    · exfalso; have : ((2 * (B : ℤ) ^ 2 - (A : ℤ) ^ 2) % 2) = 0 := by
        have hA2 : (A : ℤ) = 2 * ((A / 2 : ℕ) : ℤ) := by omega
        rw [hA2, show 2 * (B : ℤ) ^ 2 - (2 * ((A / 2 : ℕ) : ℤ)) ^ 2 =
          2 * ((B : ℤ) ^ 2 - 2 * ((A / 2 : ℕ) : ℤ) ^ 2) by ring1, Int.mul_emod_right]
      omega
    · exact h
  have hBo : B % 2 = 1 := by
    have hA8 : (A : ℤ) ^ 2 % 8 = 1 := by
      set q : ℤ := (A : ℤ) / 8; set r : ℤ := (A : ℤ) % 8
      have hA : (A : ℤ) = 8 * q + r := (Int.mul_ediv_add_emod A 8).symm
      have hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
      have hsq8 : (8 * q + r) ^ 2 = 8 * (8 * q ^ 2 + 2 * q * r) + r ^ 2 := by ring1
      rw [hA, hsq8, Int.add_comm, Int.add_mul_emod_self_left]
      rcases hr with h | h | h | h <;> (rw [h]; rfl)
    rcases Nat.mod_two_eq_zero_or_one B with h | h
    · exfalso
      have hB2 : (B : ℤ) = 2 * ((B / 2 : ℕ) : ℤ) := by omega
      have : 8 * ((B / 2 : ℕ) : ℤ) ^ 2 - (A : ℤ) ^ 2 = (p : ℤ) := by rw [← hrep, hB2]; ring1
      omega
    · exact h
  let x := (B - A) / 2; let y := (B + A) / 2
  have hxy : x ^ 2 + 6 * x * y + y ^ 2 = p := by
    have h1 : 2 * (x : ℤ) = (B : ℤ) - (A : ℤ) := by omega
    have h2 : 2 * (y : ℤ) = (B : ℤ) + (A : ℤ) := by omega
    have h4 : 4 * ((x : ℤ) ^ 2 + 6 * x * y + (y : ℤ) ^ 2) = 4 * (p : ℤ) := by
      rw [← hrep, show 4 * (2 * (B : ℤ) ^ 2 - (A : ℤ) ^ 2) =
        2 * ((B : ℤ) + B) ^ 2 - ((A : ℤ) + A) ^ 2 by ring1,
        show (B : ℤ) + B = 2 * x + 2 * y by linarith,
        show (A : ℤ) + A = 2 * y - 2 * x by linarith]; ring1
    exact_mod_cast mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by omega) h4
  have hcop : Nat.Coprime x y := Nat.coprime_of_dvd' fun q hq hqx hqy => by
    exfalso; rcases hqx with ⟨x', hx'⟩; rcases hqy with ⟨y', hy'⟩
    have hq2 : q * q ∣ p := ⟨x' ^ 2 + 6 * x' * y' + y' ^ 2, by rw [← hxy, hx', hy']; ring1⟩
    have hqp : q = p := ((hp.dvd_iff_eq hq.ne_one).1 (dvd_trans (dvd_mul_left q q) hq2)).symm
    subst hqp; rcases hq2 with ⟨t, ht⟩
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h0 =>
      ne_of_gt hp.pos (by rw [h0, mul_zero] at ht; exact ht)
    exact not_le_of_gt (lt_mul_of_one_lt_right hp.pos hp.one_lt)
      (le_trans (Nat.le_mul_of_pos_right _ ht1) (le_of_eq ht.symm))
  rcases Nat.mod_two_eq_zero_or_one x with hxe | hxo
  · exact ⟨y, x, by omega, by omega, by omega, hxe, hcop.symm, by linarith⟩
  · exact ⟨x, y, by omega, by omega, hxo, by omega, hcop, hxy⟩

private lemma cd_pow_half_one {p c d : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1)
    (hc : 0 < c) (hd : 0 < d) (hcop : Nat.Coprime c d) (hpcd : c ^ 2 + 6 * c * d + d ^ 2 = p) :
    (c : ZMod p) ^ ((p - 1) / 2) = 1 ∧ (d : ZMod p) ^ ((p - 1) / 2) = 1 :=
  ⟨nat_pow_half_of_jacobi (jacobi_of_mod_sq hp8 hc ⟨(d : ℤ), by exact_mod_cast hcop.symm,
    Int.modEq_iff_dvd.2 ⟨-((c : ℤ) + 6 * (d : ℤ)), by rw [← hpcd]; push_cast; ring1⟩⟩),
   nat_pow_half_of_jacobi (jacobi_of_mod_sq hp8 hd ⟨(c : ℤ), by exact_mod_cast hcop,
    Int.modEq_iff_dvd.2 ⟨-((d : ℤ) + 6 * (c : ℤ)), by rw [← hpcd]; push_cast; ring1⟩⟩)⟩

private lemma barrucand_cohn {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1)
    {x y : ℤ} (hxy : (p : ℤ) = x ^ 2 + 2 * y ^ 2) (hx4 : x % 4 = 1) :
    (if (x + 3) % 8 = 0 then (1 : ZMod p) else -1) * (2 : ZMod p) ^ ((p - 1) / 4) = -1 := by
  have hy_pos : 0 < y.natAbs := Int.natAbs_pos.2 fun h0 => hp.not_isSquare ⟨x.natAbs, by
    exact_mod_cast (show (p : ℤ) = (x.natAbs : ℤ) * (x.natAbs : ℤ) by
      rw [← sq, Int.natAbs_sq, hxy, h0]; ring1)⟩
  have hcop : Int.gcd x y = 1 := Nat.coprime_of_dvd' fun q hq hqx hqy => by
    exfalso
    rcases Int.ofNat_dvd_left.2 hqx with ⟨a, ha⟩
    rcases Int.ofNat_dvd_left.2 hqy with ⟨b, hb⟩
    have hq2 : q * q ∣ p := Int.ofNat_dvd.1 ⟨a ^ 2 + 2 * b ^ 2, by
      push_cast; rw [hxy, ha, hb]; ring1⟩
    have hqp : q = p := ((hp.dvd_iff_eq hq.ne_one).1 (dvd_trans (dvd_mul_left q q) hq2)).symm
    subst hqp; rcases hq2 with ⟨t, ht⟩
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h0 =>
      ne_of_gt hp.pos (by rw [h0, mul_zero] at ht; exact ht)
    exact not_le_of_gt (lt_mul_of_one_lt_right hp.pos hp.one_lt)
      (le_trans (Nat.le_mul_of_pos_right _ ht1) (le_of_eq ht.symm))
  have hevh : Even ((p - 1) / 2) := hp8_evh hp8
  have hy_half : (y : ZMod p) ^ ((p - 1) / 2) = 1 := by
    have hn : (y.natAbs : ZMod p) ^ ((p - 1) / 2) = 1 :=
      nat_pow_half_of_jacobi (jacobi_of_mod_sq hp8 hy_pos ⟨x, hcop, Int.modEq_iff_dvd.2
        ⟨-2 * (y.natAbs : ℤ), by
          rw [show x ^ 2 - (p : ℤ) = -2 * (y.natAbs : ℤ) ^ 2 by rw [Int.natAbs_sq]; linarith]
          ring1⟩⟩)
    rcases Int.natAbs_eq y with h | h <;> conv_lhs => rw [h]
    · exact_mod_cast hn
    · rw [Int.cast_neg, hevh.neg_pow]; exact_mod_cast hn
  have hx_odd : Odd x.natAbs := Int.natAbs_odd.2 (Int.odd_iff.2 (by omega))
  have hjx : jacobiSym (x.natAbs : ℤ) p = if (x + 3) % 8 = 0 then -1 else 1 := by
    have hpm : (p : ℤ) ≡ 2 * y ^ 2 [ZMOD (x.natAbs : ℤ)] :=
      Int.modEq_iff_dvd.2 ⟨-(x.natAbs : ℤ), by
        rw [show (p : ℤ) = (x.natAbs : ℤ) ^ 2 + 2 * y ^ 2 by rw [Int.natAbs_sq]; linarith]; ring1⟩
    have hyc : Int.gcd y (x.natAbs : ℤ) = 1 := by
      rw [Int.gcd_comm]; unfold Int.gcd; rw [Int.natAbs_natCast]; exact hcop
    rw [(jacobiSym.quadratic_reciprocity_one_mod_four (by omega : p % 4 = 1) hx_odd).symm,
      jacobiSym.mod_left' hpm, jacobiSym.mul_left, jacobiSym.sq_one' hyc,
      mul_one, jacobiSym.at_two hx_odd, ZMod.χ₈_nat_mod_eight]
    by_cases h8 : (x + 3) % 8 = 0 <;> by_cases h0 : 0 ≤ x
    · have hm : x.natAbs % 8 = 5 := by omega
      rw [if_pos h8, hm]; rfl
    · have hm : x.natAbs % 8 = 3 := by omega
      rw [if_pos h8, hm]; rfl
    · have hm : x.natAbs % 8 = 1 := by omega
      rw [if_neg h8, hm]; rfl
    · have hm : x.natAbs % 8 = 7 := by omega
      rw [if_neg h8, hm]; rfl
  have hx_half : (x : ZMod p) ^ ((p - 1) / 2) = if (x + 3) % 8 = 0 then -1 else 1 := by
    have heu := legendreSym.eq_pow p (x.natAbs : ℤ)
    rw [jacobiSym.legendreSym.to_jacobiSym, hjx, show p / 2 = (p - 1) / 2 by omega] at heu
    have hn : (x.natAbs : ZMod p) ^ ((p - 1) / 2) = if (x + 3) % 8 = 0 then -1 else 1 := by
      rw [Int.cast_natCast] at heu
      rw [← heu]; split_ifs <;> simp only [Int.cast_neg, Int.cast_one]
    rcases Int.natAbs_eq x with h | h <;> conv_lhs => rw [h]
    · rwa [Int.cast_natCast]
    · rwa [Int.cast_neg, Int.cast_natCast, hevh.neg_pow]
  have hsqz : (x : ZMod p) ^ 2 = (-(2 : ZMod p)) * (y : ZMod p) ^ 2 := by
    have h0 : ((p : ℤ) : ZMod p) = 0 := by rw [Int.cast_natCast, ZMod.natCast_self]
    rw [hxy] at h0; push_cast at h0; linear_combination h0
  have hpow := congrArg (fun z : ZMod p => z ^ ((p - 1) / 4)) hsqz
  have hevq : Even ((p - 1) / 4) := ⟨(p - 1) / 8, by omega⟩
  rw [← pow_mul, mul_pow, ← pow_mul, show 2 * ((p - 1) / 4) = (p - 1) / 2 by omega,
    hevq.neg_pow, hx_half, hy_half, mul_one] at hpow
  rw [← hpow]; split_ifs <;> ring1

private lemma fac_eq_prod (p k : ℕ) : (k.factorial : ZMod p) = ∏ i ∈ Icc 1 k, (i : ZMod p) := by
  induction k with
  | zero => simp only [Nat.factorial_zero, Nat.cast_one,
      Icc_eq_empty_of_lt Nat.zero_lt_one, prod_empty]
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, ih, prod_Icc_succ_top (by omega), mul_comm]

private lemma fac_ne_zero {p m : ℕ} (hp : p.Prime) [Fact p.Prime] (hm : m < p) :
    (m.factorial : ZMod p) ≠ 0 := fun h =>
  absurd (hp.dvd_factorial.1 ((ZMod.natCast_eq_zero_iff _ p).1 h)) (by omega)

private lemma wilson_split {p m : ℕ} (hp : p.Prime) [Fact p.Prime] (hp2 : p ≠ 2) (hm : m ≤ p - 1) :
    (m.factorial : ZMod p) * ((p - 1 - m).factorial : ZMod p) = (-1 : ZMod p) ^ (m + 1) := by
  have hw : ((p - 1).factorial : ZMod p) = -1 := ZMod.wilsons_lemma p
  have hpart : (∏ i ∈ Icc 1 (p - 1), (i : ZMod p)) =
      (∏ i ∈ Icc 1 m, (i : ZMod p)) * ∏ i ∈ Icc (m + 1) (p - 1), (i : ZMod p) := by
    rw [← prod_union (icc_disj _ _), ← icc_split hm]
  have hrev : (∏ i ∈ Icc (m + 1) (p - 1), (i : ZMod p)) =
      (-1 : ZMod p) ^ (p - 1 - m) * ∏ j ∈ Icc 1 (p - 1 - m), (j : ZMod p) := by
    have hbij : (∏ i ∈ Icc (m + 1) (p - 1), (i : ZMod p)) =
        ∏ j ∈ Icc 1 (p - 1 - m), (-(j : ZMod p)) :=
      prod_bij (fun i _ => p - i) (fun i hi => by simp only [mem_Icc] at hi ⊢; omega)
        (fun a ha b hb _ => by simp only [mem_Icc] at ha hb; omega)
        (fun j hj => ⟨p - j, by simp only [mem_Icc] at hj ⊢; omega, by
          simp only [mem_Icc] at hj; omega⟩)
        (fun i hi => by rw [Nat.cast_sub (le_trans (mem_Icc.1 hi).2 (Nat.sub_le p 1)),
          ZMod.natCast_self, zero_sub, neg_neg])
    rw [hbij, prod_neg, card_icc_one (p - 1 - m)]
  rw [fac_eq_prod, hpart, hrev, ← fac_eq_prod, ← fac_eq_prod] at hw
  have hev : Even (p - 1) := by rcases hp.odd_of_ne_two hp2 with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have h1 : (-1 : ZMod p) ^ (p - 1 - m) * (-1 : ZMod p) ^ m = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hm]; exact hev.neg_one_pow
  calc (m.factorial : ZMod p) * ((p - 1 - m).factorial : ZMod p)
      = (-1 : ZMod p) ^ m * ((-1 : ZMod p) ^ (p - 1 - m) *
          ((m.factorial : ZMod p) * ((p - 1 - m).factorial : ZMod p))) := by
        rw [← mul_assoc, mul_comm ((-1 : ZMod p) ^ m), h1, one_mul]
    _ = (-1 : ZMod p) ^ m * (-1) := by congr 1; linear_combination hw
    _ = (-1 : ZMod p) ^ (m + 1) := by rw [pow_succ]

private lemma half_fac_sq {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1) :
    (((p - 1) / 2).factorial : ZMod p) ^ 2 = -1 := by
  have hw := wilson_split hp (hp8_ne2 hp8) (Nat.div_le_self _ 2)
  have hodd : Odd ((p - 1) / 2 + 1) := ⟨(p - 1) / 4, by omega⟩
  rw [show p - 1 - (p - 1) / 2 = (p - 1) / 2 by omega, ← sq, hodd.neg_one_pow] at hw
  exact hw

/-! ## Section 2. Squared fractional-factorial calculus and residue-class multiplication -/

private noncomputable def sfSq (p N : ℕ) (t : ℤ) : ZMod p :=
  let r := (t % (N : ℤ)).toNat
  if r = 0 ∨ 2 * r = N then 1
  else if 2 * r < N then ((r * p / N).factorial : ZMod p) ^ 2
  else ((((N - r) * p / N).factorial : ZMod p) ^ 2)⁻¹

private lemma sfSq_ne_zero {p N : ℕ} (hp : p.Prime) [Fact p.Prime] (hN : 0 < N) (t : ℤ) :
    sfSq p N t ≠ 0 := by
  unfold sfSq; dsimp only
  have hNp : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hrN : (t % (N : ℤ)).toNat < N := by
    have := Int.emod_lt_of_pos t hNp; have := Int.emod_nonneg t (ne_of_gt hNp); omega
  split_ifs with h1 h2
  · exact one_ne_zero
  · exact pow_ne_zero 2 (fac_ne_zero hp (Nat.div_lt_of_lt_mul
      (Nat.mul_lt_mul_of_pos_right hrN hp.pos)))
  · have hsub : N - (t % (N : ℤ)).toNat < N := by omega
    exact inv_ne_zero (pow_ne_zero 2 (fac_ne_zero hp (Nat.div_lt_of_lt_mul
      (Nat.mul_lt_mul_of_pos_right hsub hp.pos))))

private lemma sfSq_mod (p N : ℕ) (t : ℤ) : sfSq p N (t % (N : ℤ)) = sfSq p N t := by
  unfold sfSq; simp only [Int.emod_emod]

private lemma sfSq_zero (p N : ℕ) : sfSq p N 0 = 1 := by
  unfold sfSq; rfl

private lemma sfSq_neg {p N : ℕ} [Fact p.Prime] (hN : 0 < N) (t : ℤ) :
    sfSq p N (-t) = (sfSq p N t)⁻¹ := by
  unfold sfSq; dsimp only
  have hNp : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  set r := (t % (N : ℤ)).toNat
  have hr_eq : (r : ℤ) = t % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t (ne_of_gt hNp))
  have hrN : r < N := by have := Int.emod_lt_of_pos t hNp; omega
  by_cases hr0 : r = 0
  · have ht0 : t % (N : ℤ) = 0 := by omega
    have hn0 : (-t) % (N : ℤ) = 0 :=
        Int.emod_eq_zero_of_dvd (dvd_neg.2 (Int.dvd_of_emod_eq_zero ht0))
    simp only [hr0, hn0, Int.toNat_zero, true_or, ↓reduceIte, inv_one]
  · have hn_eq : (-t) % (N : ℤ) = (N : ℤ) - (r : ℤ) := by
      have hdecomp : -t = ((N : ℤ) - (r : ℤ)) + (-(t / (N : ℤ)) - 1) * (N : ℤ) := by
        rw [sub_mul, neg_mul, one_mul, mul_comm (t / (N : ℤ)), hr_eq]
        linarith [Int.mul_ediv_add_emod t (N : ℤ)]
      rw [hdecomp, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hnr : ((-t) % (N : ℤ)).toNat = N - r := by rw [hn_eq]; omega
    rw [hnr]
    by_cases hmid : 2 * r = N
    · simp only [hmid, show 2 * (N - r) = N by omega, or_true, ↓reduceIte, inv_one]
    · by_cases hlt : 2 * r < N
      · simp only [hr0, hmid, hlt, show N - r ≠ 0 by omega, show 2 * (N - r) ≠ N by omega,
          show ¬(2 * (N - r) < N) by omega, show N - (N - r) = r by omega, or_self, ↓reduceIte]
      · simp only [hr0, hmid, hlt, show N - r ≠ 0 by omega, show 2 * (N - r) ≠ N by omega,
          show 2 * (N - r) < N by omega, or_self,
              ↓reduceIte]; exact (inv_inv (((((N - r) * p / N).factorial : ZMod p) ^ 2))).symm

private lemma sfSq_fold {p N M t : ℕ} [Fact p.Prime] (hN : N = 2 * M) (hM : 0 < M) (ht : t < N) :
    sfSq p N (t : ℤ) =
      if t = 0 ∨ t =
          M then 1 else if t < M then sfSq p N (t : ℤ) else (sfSq p N (@Nat.cast ℤ instNatCastInt (N
              - t)))⁻¹ := by
  by_cases h0 : t = 0
  · subst h0; rw [Nat.cast_zero, sfSq_zero, if_pos (Or.inl rfl)]
  · by_cases h1 : t = M
    · subst h1; have hm : ((t : ℤ) % (N : ℤ)).toNat = t := by
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast ht)]; omega
      rw [if_pos (Or.inr rfl)]; unfold sfSq; dsimp only; rw [hm, if_pos (Or.inr hN.symm)]
    · by_cases h2 : t < M
      · simp only [h0, h1, h2, or_self, ↓reduceIte]
      · simp only [h0, h1, h2, or_self, ↓reduceIte]
        have hsub : (@Nat.cast ℤ instNatCastInt (N - t)) = (N : ℤ) - (t : ℤ) := Nat.cast_sub ht.le
        rw [hsub, ← sfSq_neg (by omega : 0 < N),
          show -((N : ℤ) - (t : ℤ)) = (t : ℤ) + (-1) * (N : ℤ) by ring1,
          ← sfSq_mod p N ((t : ℤ) + (-1) * (N : ℤ)), Int.add_mul_emod_self_right, sfSq_mod]

private lemma fac_sq_eq_sfSq {p N r : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hN : 0 < N) (hcop : Nat.Coprime p N) (hr : r ≤ N) :
    ((min (p - 1) (r * p / N)).factorial : ZMod p) ^ 2 =
      (if 2 * r = N then -1 else 1) * sfSq p N (r : ℤ) := by
  by_cases hrN : r = N
  · rw [hrN, Nat.mul_div_cancel_left p hN, min_eq_left (by omega), ZMod.wilsons_lemma p,
      if_neg (show 2 * N ≠ N by omega)]
    unfold sfSq
    simp only [Int.emod_self, Int.toNat_zero, true_or, ↓reduceIte, one_mul, even_two.neg_one_pow]
  · have hltN : r < N := lt_of_le_of_ne hr hrN
    have hdiv_le : r * p / N ≤ p - 1 :=
      Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul
        (Nat.mul_lt_mul_of_pos_right hltN hp.pos))
    rw [min_eq_right hdiv_le]
    have hmod : ((r : ℤ) % (N : ℤ)).toNat = r := by
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hltN)]; omega
    unfold sfSq; dsimp only; rw [hmod]
    by_cases hr0 : r = 0
    · rw [hr0, if_neg (show 2 * 0 ≠ N by omega)]
      simp only [zero_mul, Nat.zero_div, Nat.factorial_zero, Nat.cast_one, one_pow, true_or,
        ↓reduceIte, one_mul]
    · by_cases hmid : 2 * r = N
      · have hdiv : r * p / N = (p - 1) / 2 := by
          have hrp : r * p = (p - 1) / 2 * N + r := by
            have hp1 : p = 2 * ((p - 1) / 2) + 1 := by omega
            rw [← hmid]; conv_lhs => rw [hp1]
            ring1
          rw [hrp, qmul_add_div hN hltN]
        simp only [hmid, hdiv, half_fac_sq hp hp8, or_true, ↓reduceIte, mul_one]
      · by_cases hlt : 2 * r < N
        · simp only [hr0, hmid, hlt, or_self, ↓reduceIte, one_mul]
        · simp only [hr0, hmid, hlt, or_self, ↓reduceIte, one_mul]
          have hnd : ¬N ∣ r * p := fun hd =>
            absurd (Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_right hd)) (by omega)
          have hrm_pos : 0 < r * p % N := Nat.pos_of_ne_zero fun h => hnd (Nat.dvd_of_mod_eq_zero h)
          have hrm_lt : r * p % N < N := Nat.mod_lt _ hN
          have hcomp : (N - r) * p / N = p - 1 - r * p / N := by
            have hq : r * p = N * (r * p / N) + r * p % N := (Nat.div_add_mod (r * p) N).symm
            have h2 : (N - r) * p = (p - 1 - r * p / N) * N + (N - r * p % N) := by
              zify [le_of_lt hltN, hdiv_le, le_of_lt hrm_lt, hp.pos] at hq ⊢
              rw [sub_mul, sub_mul, sub_mul, one_mul, mul_comm _ (N : ℤ)]
              linarith
            rw [h2, qmul_add_div hN (by omega)]
          have hw := congrArg (fun z : ZMod p => z ^ 2) (wilson_split hp (hp8_ne2 hp8) hdiv_le)
          rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, ← hcomp] at hw
          exact eq_inv_of_mul_eq_one_left hw

private lemma prod_Icc_fac {p a b : ℕ} (hp : p.Prime) [Fact p.Prime] (hab : a ≤ b) (hb : b < p) :
    (∏ k ∈ Icc (a + 1) b, (k : ZMod p)) =
      (b.factorial : ZMod p) * ((a.factorial : ZMod p))⁻¹ := by
  refine (eq_mul_inv_iff_mul_eq₀ (fac_ne_zero hp (lt_of_le_of_lt hab hb))).2 ?_
  symm
  rw [mul_comm, fac_eq_prod p a, fac_eq_prod p b, ← prod_union (icc_disj _ _), ← icc_split hab]

/-- Squared product of `{n ∈ [1, p-1] : u₁ p / Q < n ≤ u₂ p / Q, n % m = a}` where `N = m * Q`,
`u₁ < u₂ ≤ Q`, and `p * astar % m = a` (`0 ≤ astar < m`). -/
private lemma ap_interval_bij {p m Q u₁ u₂ a astar : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hQ : 0 < Q) (hcop : Nat.Coprime p (m * Q))
    (_hu : u₁ < u₂) (hu₂ : u₂ ≤ Q) (ha : a < m) (_has : astar < m) (hpa : (p * astar) % m = a) :
    let N := m * Q
    let sh := (m - astar) % m
    let t₁ := u₁ + Q * sh
    let t₂ := u₂ + Q * sh
    let k₁ := t₁ * p / N
    let k₂ := min (p - 1) (t₂ * p / N)
    let S := (Icc 1 (p - 1)).filter fun n : ℕ => u₁ * p / Q < n ∧ n ≤ u₂ * p / Q ∧ n % m = a
    (∏ n ∈ S, (n : ZMod p)) = (∏ k ∈ Icc (k₁ + 1) k₂, ((m : ZMod p) * (k : ZMod p))) ∧
      S.card = (Icc (k₁ + 1) k₂).card ∧
      t₂ ≤ N ∧ t₁ < N ∧ k₁ < p ∧ k₁ ≤ k₂ ∧ m ∣ sh + astar := by
  intro N sh t₁ t₂ k₁ k₂ S
  have hN : 0 < N := Nat.mul_pos hm hQ
  have hcop_m : Nat.Coprime p m := Nat.Coprime.coprime_dvd_right (dvd_mul_right m Q) hcop
  have hsh_lt : sh < m := Nat.mod_lt _ hm
  have hsh_add : m ∣ sh + astar := by
    by_cases h0 : astar = 0
    · subst h0; simp only [sh, Nat.sub_zero, Nat.mod_self, add_zero]; exact dvd_zero m
    · have : sh = m - astar := by
        dsimp only [sh]; rw [Nat.mod_eq_of_lt (Nat.sub_lt hm (Nat.pos_of_ne_zero h0))]
      exact ⟨1, by omega⟩
  have hpsa : m ∣ p * sh + a := by
    rw [Nat.dvd_iff_mod_eq_zero] at hsh_add ⊢
    have h1 : (p * sh + p * astar) % m = 0 := by
      rw [← mul_add, Nat.mul_mod, hsh_add, mul_zero, Nat.zero_mod]
    rw [Nat.add_mod, hpa, Nat.mod_add_mod] at h1; exact h1
  have ht₂_le : t₂ ≤ N := by
    have : Q * sh ≤ Q * (m - 1) := Nat.mul_le_mul_left Q (by omega)
    have : Q * 1 + Q * (m - 1) = N := by
      rw [← mul_add, show 1 + (m - 1) = m by omega, mul_comm]
    dsimp only [t₂]; omega
  have ht₁_lt : t₁ < N := by omega
  have hk₁_lt : k₁ < p := Nat.div_lt_of_lt_mul
    (Nat.mul_lt_mul_of_pos_right ht₁_lt hp.pos)
  have hk_le : k₁ ≤ k₂ :=
    le_min (by omega) (Nat.div_le_div_right (Nat.mul_le_mul_right p (by omega)))
  have hdiv_lt : ∀ x y z : ℕ, 0 < y → (x / y < z ↔ x < y * z) := fun _ _ _ hy => div_lt_mul' hy
  have hle_div : ∀ x y z : ℕ, 0 < y → (z ≤ x / y ↔ y * z ≤ x) := fun x y z hy =>
    (Nat.le_div_iff_mul_le hy).trans ⟨fun h => by rwa [mul_comm], fun h => by rwa [mul_comm]⟩
  have hmap_ap : ∀ n ∈ S, (n + p * sh) / m ∈ Icc (k₁ + 1) k₂ := fun n hn => by
      simp only [S, mem_filter, mem_Icc] at hn
      rcases hn with ⟨⟨hn1, hn2⟩, hlo, hhi, hnm⟩
      have hdvd : m ∣ n + p * sh := by
        rcases hpsa with ⟨w, hw⟩
        exact ⟨n / m + w, by have h0 := Nat.div_add_mod n m; rw [hnm] at h0; linarith⟩
      have hmk : m * ((n + p * sh) / m) = n + p * sh := Nat.mul_div_cancel' hdvd
      rw [mem_Icc]
      have h1 : k₁ < (n + p * sh) / m := by
        rw [hdiv_lt _ _ _ hN]
        rw [hdiv_lt _ _ _ hQ] at hlo
        have : N * ((n + p * sh) / m) = Q * (n + p * sh) := by
          dsimp only [N]; rw [mul_comm m Q, mul_assoc, hmk]
        rw [this]; dsimp only [t₁]; rw [add_mul, mul_add, mul_assoc]; linarith
      have h2a : (n + p * sh) / m ≤ p - 1 := by
        have : m * ((n + p * sh) / m) < m * p := by
          rw [hmk]
          have : p * sh ≤ p * (m - 1) := Nat.mul_le_mul_left p (by omega)
          have : p + p * (m - 1) = m * p := by
            rcases m with _ | m'
            · cases hm
            · rw [Nat.add_sub_cancel]; ring1
          omega
        have : (n + p * sh) / m < p := lt_of_mul_lt_mul_left this (Nat.zero_le m)
        omega
      have h2b : (n + p * sh) / m ≤ t₂ * p / N := by
        rw [hle_div _ _ _ hN]
        rw [hle_div _ _ _ hQ] at hhi
        have : N * ((n + p * sh) / m) = Q * (n + p * sh) := by
          dsimp only [N]; rw [mul_comm m Q, mul_assoc, hmk]
        rw [this]; dsimp only [t₂]; rw [add_mul, mul_add, mul_assoc]; linarith
      exact ⟨by omega, le_min h2a h2b⟩
  have hinj_ap : ∀ n₁ ∈ S, ∀ n₂ ∈ S, (n₁ + p * sh) / m = (n₂ + p * sh) / m → n₁ = n₂ :=
      fun n₁ h₁ n₂ h₂ he => by
      simp only [S, mem_filter, mem_Icc] at h₁ h₂
      rcases hpsa with ⟨w, hw⟩
      have hd1 : m * ((n₁ + p * sh) / m) = n₁ + p * sh := Nat.mul_div_cancel'
        ⟨n₁ / m + w, by have h0 := Nat.div_add_mod n₁ m; rw [h₁.2.2.2] at h0; linarith⟩
      have hd2 : m * ((n₂ + p * sh) / m) = n₂ + p * sh := Nat.mul_div_cancel'
        ⟨n₂ / m + w, by have h0 := Nat.div_add_mod n₂ m; rw [h₂.2.2.2] at h0; linarith⟩
      rw [he] at hd1; omega
  have hsurj_ap : ∀ k ∈ Icc (k₁ + 1) k₂, ∃ n, ∃ (_ : n ∈ S), (n + p * sh) / m = k := fun k hk => by
      rw [mem_Icc] at hk
      have hk_lo : t₁ * p < N * k := (hdiv_lt _ _ _ hN).1 (by omega)
      have hk_hi1 : k ≤ p - 1 := le_trans hk.2 (min_le_left _ _)
      have hk_hi2 : N * k ≤ t₂ * p := (hle_div _ _ _ hN).1 (le_trans hk.2 (min_le_right _ _))
      have hlt_mk : p * sh < m * k := by
        have h1 : N * k = Q * (m * k) := by dsimp only [N]; ring1
        have h2 : Q * (p * sh) = Q * sh * p := by ring1
        have h3 : Q * sh * p ≤ t₁ * p := Nat.mul_le_mul_right p (Nat.le_add_left _ _)
        exact lt_of_mul_lt_mul_left (a := Q) (by omega) (Nat.zero_le Q)
      refine ⟨m * k - p * sh, ?_, ?_⟩
      · simp only [S, mem_filter, mem_Icc]
        have heq : m * k - p * sh + p * sh = m * k := Nat.sub_add_cancel (le_of_lt hlt_mk)
        have hlo : u₁ * p / Q < m * k - p * sh := by
          rw [hdiv_lt _ _ _ hQ]
          have : N * k = Q * (m * k - p * sh) + Q * p * sh := by
            calc N * k = Q * (m * k) := by dsimp only [N]; ring1
              _ = Q * (m * k - p * sh + p * sh) := by rw [heq]
              _ = Q * (m * k - p * sh) + Q * p * sh := by ring1
          dsimp only [t₁] at hk_lo; linarith
        have hhi : m * k - p * sh ≤ u₂ * p / Q := by
          rw [hle_div _ _ _ hQ]
          have : N * k = Q * (m * k - p * sh) + Q * p * sh := by
            calc N * k = Q * (m * k) := by dsimp only [N]; ring1
              _ = Q * (m * k - p * sh + p * sh) := by rw [heq]
              _ = Q * (m * k - p * sh) + Q * p * sh := by ring1
          dsimp only [t₂] at hk_hi2; linarith
        have hnp : m * k - p * sh ≤ p := le_trans hhi
          ((Nat.div_le_iff_le_mul_add_pred hQ).2 (by
            have := Nat.mul_le_mul_right p hu₂; linarith [hp.pos]))
        have hne_p : m * k - p * sh ≠ p := fun hep => by
          have hmp : m ∣ p * (sh + 1) :=
              ⟨k, by rw [hep] at heq; rw [mul_add, mul_one, add_comm, heq]⟩
          have hms : m ∣ sh + 1 := hcop_m.symm.dvd_of_dvd_mul_left hmp
          have : sh + 1 = m := le_antisymm (by omega) (Nat.le_of_dvd (by omega) hms)
          have : m * k = m * p := by rw [← heq, hep, mul_comm m p, ← this]; ring1
          have : k = p := Nat.eq_of_mul_eq_mul_left hm this
          omega
        have hmod : (m * k - p * sh) % m = a := by
          rcases hpsa with ⟨w, hw⟩
          have : (m * k - p * sh + (p * sh + a)) % m = a % m := by
            rw [show m * k - p * sh + (p * sh + a) = m * k + a by omega,
              Nat.mul_add_mod]
          rw [hw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha] at this
          exact this
        exact ⟨⟨by omega, by omega⟩, hlo, hhi, hmod⟩
      · rw [Nat.sub_add_cancel (le_of_lt hlt_mk), Nat.mul_div_cancel_left k hm]
  have hbij : (∏ n ∈ S, (n : ZMod p)) =
      (∏ k ∈ Icc (k₁ + 1) k₂, (m : ZMod p) * (k : ZMod p)) :=
    prod_bij (fun n _ => (n + p * sh) / m) (fun n hn => mem_Icc.2 (mem_Icc.1 (hmap_ap n hn)))
      hinj_ap hsurj_ap fun n hn => by
      simp only [S, mem_filter] at hn
      rcases hpsa with ⟨w, hw⟩
      have hmk : m * ((n + p * sh) / m) = n + p * sh := Nat.mul_div_cancel'
        ⟨n / m + w, by have h0 := Nat.div_add_mod n m; rw [hn.2.2.2] at h0; linarith⟩
      have := congrArg (fun x : ℕ => (x : ZMod p)) hmk
      simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
        using this.symm
  have hcard : S.card = (Icc (k₁ + 1) k₂).card :=
    card_bij (fun n _ => (n + p * sh) / m) hmap_ap hinj_ap hsurj_ap
  exact ⟨hbij, hcard, ht₂_le, ht₁_lt, hk₁_lt, hk_le, hsh_add⟩

/-- Squared product of `{n ∈ [1, p-1] : u₁ p / Q < n ≤ u₂ p / Q, n % m = a}` where `N = m * Q`,
`u₁ < u₂ ≤ Q`, and `p * astar % m = a` (`0 ≤ astar < m`). -/
private lemma ap_interval_sq {p m Q u₁ u₂ a astar : ℕ} (hp : p.Prime) [Fact p.Prime]
    (hp8 : p % 8 = 1) (hm : 0 < m) (hQ : 0 < Q) (hcop : Nat.Coprime p (m * Q))
    (hu : u₁ < u₂) (hu₂ : u₂ ≤ Q) (ha : a < m) (has : astar < m) (hpa : (p * astar) % m = a) :
    let N := m * Q
    let sh := (m - astar) % m
    let t₁ := u₁ + Q * sh
    let t₂ := u₂ + Q * sh
    let S := (Icc 1 (p - 1)).filter fun n : ℕ => u₁ * p / Q < n ∧ n ≤ u₂ * p / Q ∧ n % m = a
    (∏ n ∈ S, (n : ZMod p)) ^ 2 =
      ((m : ZMod p) ^ 2) ^ S.card *
        (if 2 * t₂ = N then -1 else 1) * (if 2 * t₁ = N then -1 else 1) *
        sfSq p N ((u₂ : ℤ) - (Q : ℤ) * (astar : ℤ)) *
        (sfSq p N ((u₁ : ℤ) - (Q : ℤ) * (astar : ℤ)))⁻¹ := by
  intro N sh t₁ t₂ S
  have hN : 0 < N := Nat.mul_pos hm hQ
  let k₁ := t₁ * p / N
  let k₂ := min (p - 1) (t₂ * p / N)
  obtain ⟨hbij, hcard, ht₂_le, ht₁_lt, hk₁_lt, hk_le, hsh_add⟩ :=
    ap_interval_bij hp hm hQ hcop hu hu₂ ha has hpa
  have hf2 := fac_sq_eq_sfSq hp hp8 hN hcop ht₂_le
  have hf1 := fac_sq_eq_sfSq hp hp8 hN hcop (le_of_lt ht₁_lt)
  rw [min_eq_right (Nat.le_sub_one_of_lt hk₁_lt)] at hf1
  have hsf_eq : ∀ u : ℕ, sfSq p N (@Nat.cast ℤ instNatCastInt (u + Q * sh)) =
      sfSq p N ((u : ℤ) - (Q : ℤ) * (astar : ℤ)) := fun u => by
    rcases hsh_add with ⟨w, hw⟩
    rw [← sfSq_mod p N (@Nat.cast ℤ instNatCastInt (u + Q * sh)),
      show (@Nat.cast ℤ instNatCastInt (u + Q * sh)) =
        ((u : ℤ) - (Q : ℤ) * (astar : ℤ)) + (w : ℤ) * (N : ℤ) by
        have hwz : (sh : ℤ) + (astar : ℤ) = (m : ℤ) * (w : ℤ) := by exact_mod_cast hw
        dsimp only [N]; push_cast; linear_combination (Q : ℤ) * hwz,
      Int.add_mul_emod_self_right, sfSq_mod]
  rw [hbij, prod_mul_distrib, prod_const, ← hcard,
    prod_Icc_fac hp hk_le (lt_of_le_of_lt (min_le_left _ _) (by omega)),
    mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, mul_pow, inv_pow, hf2, hf1,
    hsf_eq u₂, hsf_eq u₁, mul_inv]
  have hpm : ((if 2 * t₁ = N then (-1 : ZMod p) else 1))⁻¹ =
      if 2 * t₁ = N then -1 else 1 := by
    by_cases h : 2 * t₁ = N
    · rw [if_pos h, inv_neg_one]
    · rw [if_neg h, inv_one]
  rw [hpm]; ring1

/-- Squared Gauss multiplication identity in `ZMod p` for `N = 2 * m * L` and `1 ≤ a < L`. -/
private lemma gauss_mult_sq {p m L a : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hm : 0 < m) (hL : 0 < L) (hcop : Nat.Coprime p (2 * m * L)) (ha1 : 1 ≤ a) (haL : a < L) :
    (if m % 2 = 0 then (-1 : ZMod p) else 1) *
      ((m : ZMod p) ^ 2) ^ (a * p / (2 * L)) *
      (∏ r ∈ range m, sfSq p (2 * m * L) ((a : ℤ) - (2 * L : ℤ) * (r : ℤ))) *
      (sfSq p (2 * m * L) (@Nat.cast ℤ instNatCastInt (m * a)))⁻¹ = 1 := by
  let N := 2 * m * L
  have hN : 0 < N := Nat.mul_pos (two_pos_mul hm) hL
  have hNm : m * (2 * L) = N := by dsimp only [N]; ring1
  have hcop_m : Nat.Coprime p m :=
    Nat.Coprime.coprime_dvd_right ⟨2 * L, by ring1⟩ hcop
  have hpp := hp.pos
  let n₀ := a * p / (2 * L)
  have hn₀_lt : n₀ < p := Nat.div_lt_of_lt_mul
    (Nat.mul_lt_mul_of_pos_right (by omega) hp.pos)
  let Sr (r : ℕ) := (Icc 1 (p - 1)).filter fun n : ℕ => 0 < n ∧ n ≤ n₀ ∧ n % m = (p * r) % m
  have hmod_inj : ∀ r₁ ∈ range m, ∀ r₂ ∈ range m, (p * r₁) % m = (p * r₂) % m → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ he
    rw [mem_range] at hr₁ hr₂
    rcases le_total r₁ r₂ with hle | hle
    · have hd : m ∣ p * (r₂ - r₁) := by
        rw [mul_tsub]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left p hle)).1 he
      have := hcop_m.symm.dvd_of_dvd_mul_left hd
      by_cases h0 : r₂ - r₁ = 0
      · omega
      · exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    · have hd : m ∣ p * (r₁ - r₂) := by
        rw [mul_tsub]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left p hle)).1 he.symm
      have := hcop_m.symm.dvd_of_dvd_mul_left hd
      by_cases h0 : r₁ - r₂ = 0
      · omega
      · exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  have hmod_surj : ∀ u < m, ∃ r ∈ range m, (p * r) % m = u := by
    intro u hu
    have hcard : ((range m).image fun r => (p * r) % m).card = (range m).card :=
      card_image_of_injOn fun r₁ h₁ r₂ h₂ h => hmod_inj r₁ h₁ r₂ h₂ h
    have hsub : ((range m).image fun r => (p * r) % m) ⊆ range m := fun x hx => by
      rcases mem_image.1 hx with ⟨r, _, rfl⟩; exact mem_range.2 (Nat.mod_lt _ hm)
    have heq := eq_of_subset_of_card_le hsub (by rw [hcard])
    exact mem_image.1 (heq.symm ▸ mem_range.2 hu)
  have hdisj : (range m : Set ℕ).PairwiseDisjoint Sr := fun r₁ h₁ r₂ h₂ hne =>
    disjoint_left.2 fun n hn1 hn2 => hne (hmod_inj r₁ h₁ r₂ h₂
      ((mem_filter.1 hn1).2.2.2.symm.trans (mem_filter.1 hn2).2.2.2))
  have hunion : (range m).biUnion Sr = Icc 1 n₀ := by
    ext n; simp only [mem_biUnion, mem_range, Sr, mem_filter, mem_Icc]
    constructor
    · rintro ⟨_, _, ⟨h1, _⟩, _, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases hmod_surj (n % m) (Nat.mod_lt n hm) with ⟨r, hr, hpr⟩
      exact ⟨r, mem_range.1 hr, ⟨h1, by omega⟩, by omega, h2, hpr.symm⟩
  have hsum_card : ∑ r ∈ range m, (Sr r).card = n₀ := by
    rw [← card_biUnion hdisj, hunion, Nat.card_Icc, Nat.add_sub_cancel]
  have hprod_lhs : (∏ r ∈ range m, (∏ n ∈ Sr r, (n : ZMod p)) ^ 2) =
      sfSq p N (@Nat.cast ℤ instNatCastInt (m * a)) := by
    have hpp : (∏ r ∈ range m, (∏ n ∈ Sr r, (n : ZMod p)) ^ 2) = (∏ r ∈ range m, ∏ n ∈ Sr r,
        (n : ZMod p)) ^ 2 := by
      rw [Finset.prod_pow]
    rw [hpp, ← prod_biUnion hdisj, hunion, ← fac_eq_prod]
    have hma : m * a ≤ N := by
      rw [show N = m * (2 * L) by dsimp only [N]; ring1]
      exact Nat.mul_le_mul_left m (by omega)
    have hlt : 2 * (m * a) < N := by
      dsimp only [N]; rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_left haL (two_pos_mul hm)
    have hdiv : m * a * p / N = n₀ := by
      rw [show m * a * p = m * (a * p) by ring1, show N = m * (2 * L) from hNm.symm,
        Nat.mul_div_mul_left _ _ hm]
    have hf := fac_sq_eq_sfSq hp hp8 hN hcop hma
    rw [hdiv, min_eq_right (by omega), if_neg (by omega), one_mul] at hf
    exact hf
  have hstep : ∀ r ∈ range m, (∏ n ∈ Sr r, (n : ZMod p)) ^ 2 =
      ((m : ZMod p) ^ 2) ^ (Sr r).card * (if 2 * r = m then -1 else 1) *
        sfSq p N ((a : ℤ) - (2 * L : ℤ) * (r : ℤ)) *
        (sfSq p N (-((2 * L : ℤ) * (r : ℤ))))⁻¹ := by
    intro r hr; rw [mem_range] at hr
    have hap := ap_interval_sq hp hp8 hm (two_pos_mul hL) (hNm.symm ▸ hcop)
      (by omega : 0 < a) (by omega : a ≤ 2 * L) (Nat.mod_lt (p * r) hm) hr rfl
    simp only [Nat.zero_mul, Nat.zero_div, Nat.zero_add, Nat.cast_zero, zero_sub, hNm] at hap
    have ht2 : 2 * (a + 2 * L * ((m - r) % m)) ≠ N := fun h => by
      have : L ∣ a := ⟨m - 2 * ((m - r) % m), by
        have : a + 2 * L * ((m - r) % m) = m * L := by dsimp only [N] at h; linarith
        have hle : 2 * ((m - r) % m) ≤ m := le_of_mul_le_mul_right
          (by rw [show 2 * ((m - r) % m) * L = 2 * L * ((m - r) % m) by ring1]; omega) hL
        rw [Nat.mul_sub_left_distrib, mul_comm L m,
          show L * (2 * ((m - r) % m)) = 2 * L * ((m - r) % m) by ring1]; omega⟩
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have ht1 : 2 * (2 * L * ((m - r) % m)) = N ↔ 2 * r = m := by
      constructor <;> intro h
      · have h1 : 2 * ((m - r) % m) = m :=
          Nat.eq_of_mul_eq_mul_left hL (by dsimp only [N] at h; linarith)
        by_cases hr0 : r = 0
        · subst hr0; rw [Nat.sub_zero, Nat.mod_self, mul_zero] at h1; omega
        · rw [Nat.mod_eq_of_lt (Nat.sub_lt hm (Nat.pos_of_ne_zero hr0))] at h1; omega
      · rw [show m - r = r by omega, Nat.mod_eq_of_lt hr]; dsimp only [N]; rw [← h]; ring1
    rw [if_neg ht2, mul_one] at hap
    simpa only [Sr, n₀, Nat.cast_mul, Nat.cast_ofNat, ht1] using hap
  have hinv1 : (∏ r ∈ range m, sfSq p N (-((2 * L : ℤ) * (r : ℤ)))) = 1 := by
    have hsq : (∏ r ∈ range m, sfSq p N (-((2 * L : ℤ) * (r : ℤ)))) *
        (∏ r ∈ range m,
            sfSq p N (-((2 * L : ℤ) * (@Nat.cast ℤ instNatCastInt ((m - r) % m))))) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun r hr => ?_
      rw [mem_range] at hr
      by_cases hr0 : r = 0
      · subst hr0
        simp only [Nat.sub_zero, Nat.mod_self, Nat.cast_zero, mul_zero, neg_zero, sfSq_zero,
          mul_one]
      · rw [Nat.mod_eq_of_lt (Nat.sub_lt hm (Nat.pos_of_ne_zero hr0)),
            Nat.cast_sub (le_of_lt hr),
          ← sfSq_mod p N (-((2 * L : ℤ) * ((m : ℤ) - (r : ℤ)))),
          show -((2 * L : ℤ) * ((m : ℤ) - (r : ℤ))) = (2 * L : ℤ) * (r : ℤ) + (N : ℤ) * (-1) by
            dsimp only [N]; push_cast; ring1,
          Int.add_mul_emod_self_left, sfSq_mod, sfSq_neg hN, inv_mul_cancel₀ (sfSq_ne_zero hp hN _)]
    have hperm : (∏ r ∈ range m,
        sfSq p N (-((2 * L : ℤ) * (@Nat.cast ℤ instNatCastInt ((m - r) % m))))) =
        ∏ r ∈ range m, sfSq p N (-((2 * L : ℤ) * (r : ℤ))) :=
      prod_bij (fun r _ => (m - r) % m) (fun _ _ => mem_range.2 (Nat.mod_lt _ hm))
        (fun r₁ h₁ r₂ h₂ he => by
          have := congrArg (fun x => (m - x) % m) he
          rwa [neg_mod_invol hm (mem_range.1 h₁), neg_mod_invol hm (mem_range.1 h₂)] at this)
        (fun r hr => ⟨(m - r) % m, mem_range.2 (Nat.mod_lt _ hm),
          neg_mod_invol hm (mem_range.1 hr)⟩)
        (fun _ _ => rfl)
    -- Direct term-by-term pairing (avoids square root ambiguity):
    have hpair : ∀ r ∈ range m, r ≠ 0 → 2 * r ≠ m →
        sfSq p N (-((2 * L : ℤ) * (r : ℤ))) *
          sfSq p N (-((2 * L : ℤ) * (@Nat.cast ℤ instNatCastInt (m - r)))) = 1 :=
              fun r hr h0 h2 => by
      rw [mem_range] at hr
      rw [Nat.cast_sub (le_of_lt hr),
        ← sfSq_mod p N (-((2 * L : ℤ) * ((m : ℤ) - (r : ℤ)))),
        show -((2 * L : ℤ) * ((m : ℤ) - (r : ℤ))) = (2 * L : ℤ) * (r : ℤ) + (N : ℤ) * (-1) by
          dsimp only [N]; push_cast; ring1,
        Int.add_mul_emod_self_left, sfSq_mod, sfSq_neg hN, inv_mul_cancel₀ (sfSq_ne_zero hp hN _)]
    clear hsq hperm
    have hpart : (∏ r ∈ range m, sfSq p N (-((2 * L : ℤ) * (r : ℤ)))) =
        (∏ r ∈ (range m).filter (fun r => 0 < r ∧ 2 * r < m),
          (sfSq p N (-((2 * L : ℤ) * (r : ℤ))) *
            sfSq p N (-((2 * L : ℤ) * (@Nat.cast ℤ instNatCastInt (m - r)))))) *
        ∏ r ∈ (range m).filter (fun r => r = 0 ∨ 2 * r = m),
          sfSq p N (-((2 * L : ℤ) * (r : ℤ))) := by
      let A := (range m).filter fun r : ℕ => 0 < r ∧ 2 * r < m
      let B := (range m).filter fun r : ℕ => 2 * r > m
      let C := (range m).filter fun r : ℕ => r = 0 ∨ 2 * r = m
      have hB : (∏ r ∈ B, sfSq p N (-((2 * L : ℤ) * (r : ℤ)))) =
          ∏ r ∈ A, sfSq p N (-((2 * L : ℤ) * (@Nat.cast ℤ instNatCastInt (m - r)))) :=
        prod_bij (fun r _ => m - r)
          (fun r hr => by simp only [A, B, mem_filter, mem_range] at hr ⊢; omega)
          (fun r₁ h₁ r₂ h₂ _ => by simp only [B, mem_filter, mem_range] at h₁ h₂; omega)
          (fun r hr => ⟨m - r, by simp only [A, B, mem_filter, mem_range] at hr ⊢; omega,
            by simp only [A, mem_filter, mem_range] at hr; omega⟩)
          (fun r hr => by
            simp only [B, mem_filter, mem_range] at hr
            rw [show m - (m - r) = r by omega])
      rw [prod_mul_distrib, ← hB,
        ← prod_union (disjoint_left.2 fun r h1 h2 => by
          have a1 := (mem_filter.1 h1).2; have b1 := (mem_filter.1 h2).2; omega),
        ← prod_union (disjoint_left.2 fun r h1 h2 => by
          rw [mem_union] at h1
          have b := (mem_filter.1 h2).2
          rcases h1 with h1 | h1 <;> (have a := (mem_filter.1 h1).2; omega))]
      refine prod_congr (by
        ext r; constructor
        · intro hr; rw [mem_union]
          by_cases h0 : r = 0 ∨ 2 * r = m
          · exact Or.inr (mem_filter.2 ⟨hr, h0⟩)
          · left; rw [mem_union]
            by_cases hl : 2 * r < m
            · exact Or.inl (mem_filter.2 ⟨hr, by omega, hl⟩)
            · exact Or.inr (mem_filter.2 ⟨hr, by omega⟩)
        · intro hr; rw [mem_union] at hr
          rcases hr with hr | hr
          · rw [mem_union] at hr; rcases hr with hr | hr <;> exact (mem_filter.1 hr).1
          · exact (mem_filter.1 hr).1)
        fun _ _ => rfl
    rw [hpart, prod_eq_one fun r hr => by
        simp only [mem_filter] at hr; exact hpair r hr.1 (by omega) (by omega),
      one_mul]
    refine prod_eq_one fun r hr => ?_
    simp only [mem_filter, mem_range] at hr
    rcases hr.2 with rfl | hmid
    · simp only [Nat.cast_zero, mul_zero, neg_zero, sfSq_zero]
    · have hml : (2 * L : ℤ) * (r : ℤ) = (@Nat.cast ℤ instNatCastInt (m * L)) := by
        have h2r : (2 : ℤ) * (r : ℤ) = (m : ℤ) := by exact_mod_cast hmid
        rw [Nat.cast_mul]; linear_combination (L : ℤ) * h2r
      rw [sfSq_neg hN, hml]
      have hmod : ((@Nat.cast ℤ instNatCastInt (m * L)) % (N : ℤ)).toNat = m * L := by
        have hlt' : ((@Nat.cast ℤ instNatCastInt (m * L))) < (N : ℤ) := by
          exact_mod_cast (show m * L < 2 * m * L by
            rw [mul_assoc]; exact lt_two_mul_self (Nat.mul_pos hm hL))
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt', Int.toNat_natCast]
      unfold sfSq; dsimp only; rw [hmod, if_pos (Or.inr (by dsimp only [N]; ring1)), inv_one]
  have hsgn : (∏ r ∈ range m, (if 2 * r = m then (-1 : ZMod p) else 1)) =
      if m % 2 = 0 then -1 else 1 := by
    by_cases he : m % 2 = 0
    · rw [if_pos he, prod_eq_single (m / 2)]
      · rw [if_pos (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he))]
      · intro r _ hne; exact if_neg (by omega)
      · intro h; exact absurd (mem_range.2 (by omega)) h
    · rw [if_neg he]; exact prod_eq_one fun r _ => if_neg (by omega)
  rw [prod_congr rfl hstep] at hprod_lhs
  simp only [prod_mul_distrib, prod_inv_distrib] at hprod_lhs
  rw [hinv1, inv_one, mul_one, hsgn, Finset.prod_pow_eq_pow_sum, hsum_card] at hprod_lhs
  have hnz : sfSq p N (@Nat.cast ℤ instNatCastInt (m * a)) ≠ 0 := sfSq_ne_zero hp hN _
  rw [← hprod_lhs] at hnz ⊢
  have hcomm : (if m % 2 = 0 then (-1 : ZMod p) else 1) * ((m : ZMod p) ^ 2) ^ n₀ =
      ((m : ZMod p) ^ 2) ^ n₀ * (if m % 2 = 0 then (-1 : ZMod p) else 1) := mul_comm _ _
  rw [hcomm, mul_inv_cancel₀ hnz]

private lemma prod_sfSq_fold {p M : ℕ} (hp : p.Prime) [Fact p.Prime] (hM : 0 < M) (e : ℕ → ℤ) :
    (∏ t ∈ range (2 * M), (sfSq p (2 * M) (t : ℤ)) ^ (e t)) =
      ∏ t ∈ Icc 1 (M - 1), (sfSq p (2 * M) (t : ℤ)) ^ (e t - e (2 * M - t)) := by
  have hN : 0 < 2 * M := by omega
  have hpart : (∏ t ∈ range (2 * M), (sfSq p (2 * M) (t : ℤ)) ^ (e t)) =
      (∏ t ∈ Icc 1 (M - 1), (sfSq p (2 * M) (t : ℤ)) ^ (e t)) *
      (∏ t ∈ Icc (M + 1) (2 * M - 1), (sfSq p (2 * M) (t : ℤ)) ^ (e t)) *
      ((sfSq p (2 * M) 0) ^ (e 0) * (sfSq p (2 * M) (M : ℤ)) ^ (e M)) := by
    have hs0 : sfSq p (2 * M) 0 = 1 := sfSq_zero p (2 * M)
    have hsM : sfSq p (2 * M) (M : ℤ) = 1 := by
      have := sfSq_fold (p := p) (N := 2 * M) (M := M) (t := M) rfl hM (lt_two_mul_self hM)
      rwa [if_pos (Or.inr rfl)] at this
    rw [← prod_union (disjoint_left.2 fun t h1 h2 => by simp only [mem_Icc] at h1 h2; omega)]
    have hrem : ∀ t ∈ (range (2 * M)) \ (Icc 1 (M - 1) ∪ Icc (M + 1) (2 * M - 1)),
        (sfSq p (2 * M) (t : ℤ)) ^ (e t) = 1 := fun t ht => by
      simp only [mem_sdiff, mem_range, mem_union, mem_Icc] at ht
      have : t = 0 ∨ t = M := by omega
      rcases this with rfl | rfl <;> simp only [Nat.cast_zero, hs0, hsM, one_zpow]
    rw [hs0, hsM, one_zpow, one_zpow, mul_one, mul_one, ← prod_sdiff (show
      Icc 1 (M - 1) ∪ Icc (M + 1) (2 * M - 1) ⊆ range (2 * M) from fun t ht => by
        simp only [mem_union, mem_Icc, mem_range] at ht ⊢; omega),
      prod_eq_one hrem, one_mul]
  have hhi : (∏ t ∈ Icc (M + 1) (2 * M - 1), (sfSq p (2 * M) (t : ℤ)) ^ (e t)) =
      ∏ t ∈ Icc 1 (M - 1), ((sfSq p (2 * M) (t : ℤ))⁻¹) ^ (e (2 * M - t)) :=
    prod_bij (fun t _ => 2 * M - t)
      (fun t ht => by simp only [mem_Icc] at ht ⊢; omega)
      (fun t₁ h₁ t₂ h₂ _ => by simp only [mem_Icc] at h₁ h₂; omega)
      (fun t ht => ⟨2 * M - t, by simp only [mem_Icc] at ht ⊢; omega,
        by simp only [mem_Icc] at ht; omega⟩)
      (fun t ht => by
        simp only [mem_Icc] at ht
        have hf := sfSq_fold (p := p) (N := 2 * M) (M := M) (t := t) rfl hM (by omega)
        rw [if_neg (by omega), if_neg (by omega)] at hf
        rw [hf, show 2 * M - (2 * M - t) = t by omega])
  have hs0 : sfSq p (2 * M) 0 = 1 := sfSq_zero p (2 * M)
  have hsM : sfSq p (2 * M) (M : ℤ) = 1 := by
    have := sfSq_fold (p := p) (N := 2 * M) (M := M) (t := M) rfl hM (lt_two_mul_self hM)
    rwa [if_pos (Or.inr rfl)] at this
  rw [hpart, hs0, hsM, one_zpow, one_zpow, mul_one, mul_one, hhi, ← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  rw [inv_zpow, ← zpow_neg, ← zpow_add₀ (sfSq_ne_zero hp hN _), sub_eq_add_neg]

/-! ## Section 3. Parity sums, pointwise exponent matching, and the binomial square identity -/

private noncomputable def m1 (z : ℤ) : ℤ := if z % 2 = 0 then 1 else -1

private lemma m1_add (a b : ℤ) : m1 (a + b) = m1 a * m1 b := by
  unfold m1; by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;>
    simp only [ha, hb, show (a + b) % 2 = 0 ↔ (a % 2 = 0 ↔ b % 2 = 0) by omega,
      iff_self, iff_false, iff_true, not_true_eq_false, ↓reduceIte,
      mul_one, one_mul, neg_mul, neg_neg]

private lemma m1_neg (a : ℤ) : m1 (-a) = m1 a := by
  unfold m1
  by_cases h : a % 2 = 0 <;> [rw [if_pos (by omega), if_pos h]; rw [if_neg (by omega), if_neg h]]

private lemma m1_even {a : ℤ} (h : a % 2 = 0) : m1 a = 1 := if_pos h
private lemma m1_odd {a : ℤ} (h : a % 2 = 1) : m1 a = -1 := if_neg (by omega)
private lemma m1_sq (a : ℤ) : m1 a * m1 a = 1 := by unfold m1; split_ifs <;> ring1
private lemma m1_eq_of_even {a b : ℤ} (h : (a - b) % 2 = 0) : m1 a = m1 b := by
  unfold m1
  by_cases hb : b % 2 = 0
  · rw [if_pos (by omega), if_pos hb]
  · rw [if_neg (by omega), if_neg hb]
private lemma m1_even_of (a : ℤ) (h : ∃ k : ℤ, a = 2 * k) : m1 a = 1 := by
  rcases h with ⟨k, rfl⟩; exact m1_even (by omega)
private lemma m1_odd_of (a : ℤ) (h : ∃ k : ℤ, a = 2 * k + 1) : m1 a = -1 := by
  rcases h with ⟨k, rfl⟩; exact m1_odd (by omega)

private lemma m1_ediv_add_mul (x : ℤ) {d : ℤ} (hd : 0 < d) (q : ℤ) :
    m1 ((x + q * d) / d) = m1 (x / d) * m1 q := by
  rw [Int.add_mul_ediv_right _ _ (ne_of_gt hd), m1_add]

private lemma m1_ediv_neg {x d : ℤ} (hd : 0 < d) (hnd : ¬d ∣ x) :
    m1 ((-x) / d) = -m1 (x / d) := by
  have hrm : 0 < x % d := by
    have := Int.emod_nonneg x (ne_of_gt hd)
    exact lt_of_le_of_ne this fun h => hnd (Int.dvd_of_emod_eq_zero h.symm)
  have hlt : x % d < d := Int.emod_lt_of_pos x hd
  have heq : -x = (d - x % d) + (-(x / d) - 1) * d := by
    linarith [Int.mul_ediv_add_emod x d]
  rw [heq, Int.add_mul_ediv_right _ _ (ne_of_gt hd),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add,
    show -(x / d) - 1 = -(x / d) + (-1) by ring1, m1_add, m1_neg,
    show m1 (-1) = -1 by unfold m1; omega]; ring1

private lemma sum_m1_Icc (n : ℕ) : ∑ k ∈ Icc 1 n, m1 (k : ℤ) = (m1 (n : ℤ) - 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.le_add_left 1 _), ih]; unfold m1
    by_cases h : (n : ℤ) % 2 = 0
    · rw [if_pos h, if_neg (show ((n + 1 : ℕ) : ℤ) % 2 ≠ 0 by omega)]; rfl
    · rw [if_neg h, if_pos (show ((n + 1 : ℕ) : ℤ) % 2 = 0 by omega)]; rfl

private lemma m1_2n (n : ℕ) : m1 (@Nat.cast ℤ instNatCastInt (2 * n)) = 1 :=
  m1_even_of _ ⟨(n : ℤ), by push_cast; ring1⟩

private lemma m1_2n1 (n : ℕ) : m1 (@Nat.cast ℤ instNatCastInt (2 * n + 1)) = -1 :=
  m1_odd_of _ ⟨(n : ℤ), by push_cast; ring1⟩

private noncomputable def sigTilde (num den : ℕ) (x : ℕ) : ℤ :=
  let r := x % (2 * den)
  if 1 ≤ r ∧ r < den then m1 ((r : ℤ) + (@Nat.cast ℤ instNatCastInt (num * r / den)))
  else if den < r ∧ r < 2 * den then
    -m1 (((@Nat.cast ℤ instNatCastInt (2 * den - r))) +
        (@Nat.cast ℤ instNatCastInt (num * (2 * den - r) / den)))
  else 0

private noncomputable def vR (c d t : ℕ) : ℤ :=
  sigTilde c d t + sigTilde d c t -
    (if c ∣ t then sigTilde c d (t / c) else 0) -
    (if d ∣ t then sigTilde d c (t / d) else 0)

private lemma sum_half_one_sub_m1 (T : Finset ℕ) (f g : ℕ → ℤ)
    (h0 : ∑ x ∈ T, f x * (1 - m1 (g x)) = 0) :
    ∑ x ∈ T, f x * ((1 - m1 (g x)) / 2) = 0 := by
  have h2 : 2 * ∑ x ∈ T, f x * ((1 - m1 (g x)) / 2) = 0 := by
    rw [← h0, mul_sum]; refine sum_congr rfl fun x _ => ?_
    have hm : 2 * ((1 - m1 (g x)) / 2) = 1 - m1 (g x) := by unfold m1; split_ifs <;> omega
    rw [← mul_left_comm, hm]
  omega

private lemma floor_pair_two_mul {p L a : ℕ} (hp2 : p % 2 = 1) (hL : 0 < L)
    (haL : a < L) (hnd : ¬L ∣ a * p) :
    (@Nat.cast ℤ instNatCastInt (a * p / (2 * L))) +
        (@Nat.cast ℤ instNatCastInt ((L - a) * p / (2 * L))) =
      ((p - 1 : ℤ) / 2) - (1 - m1 (@Nat.cast ℤ instNatCastInt (a * p / L))) / 2 := by
  have hrm : 0 < a * p % L := Nat.pos_of_ne_zero fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)
  have hlt : a * p % L < L := Nat.mod_lt _ hL
  set q := a * p / L; set r := a * p % L
  have hap : a * p = (q / 2) * (2 * L) + (L * (q % 2) + r) := by
    have h1 := (Nat.div_add_mod (a * p) L).symm
    have h2 := (Nat.div_add_mod q 2).symm
    calc a * p = L * q + r := h1
      _ = L * (2 * (q / 2) + q % 2) + r := by
        conv_lhs => arg 1; arg 2; rw [h2]
      _ = (q / 2) * (2 * L) + (L * (q % 2) + r) := by ring1
  have hqr_lt : L * (q % 2) + r < 2 * L := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1 <;> [rw [h0]; rw [h1]] <;> omega
  have h1 : a * p / (2 * L) = q / 2 := by rw [hap, qmul_add_div (two_pos_mul hL) hqr_lt]
  have hlp : (L - a) * p = L * p - a * p := Nat.sub_mul L a p
  have hLp : L * p = ((p - 1) / 2) * (2 * L) + L := by
    have hp1 : p = 2 * ((p - 1) / 2) + 1 := by omega
    conv_lhs => arg 2; rw [hp1]
    ring1
  have hlap : a * p ≤ L * p := Nat.mul_le_mul_right p (le_of_lt haL)
  rcases Nat.mod_two_eq_zero_or_one q with hqe | hqo
  · have hap' : a * p = (q / 2) * (2 * L) + r := by
      rw [hqe, mul_zero, zero_add] at hap; exact hap
    have hle : q / 2 ≤ (p - 1) / 2 := Nat.le_of_lt_succ (lt_of_mul_lt_mul_right
      (a := 2 * L) (by rw [Nat.add_one_mul]; linarith) (Nat.zero_le _))
    have h2e : (L - a) * p = ((p - 1) / 2 - q / 2) * (2 * L) + (L - r) := by
      zify [hlap, hle, le_of_lt hlt] at hlp hap' hLp ⊢; linarith
    have h2 : (L - a) * p / (2 * L) = (p - 1) / 2 - q / 2 := by
      rw [h2e, qmul_add_div (two_pos_mul hL) (by omega)]
    rw [h1, h2, m1_even (show (q : ℤ) % 2 = 0 by omega)]
    have : ((p - 1) / 2 - q / 2 : ℕ) + q / 2 = (p - 1) / 2 := Nat.sub_add_cancel hle
    omega
  · have hap' : a * p = (q / 2) * (2 * L) + (L + r) := by
      rw [hqo, mul_one] at hap; exact hap
    have hlt_h : q / 2 < (p - 1) / 2 := lt_of_mul_lt_mul_right
      (a := 2 * L) (by omega) (Nat.zero_le _)
    have h1p : 1 ≤ (p - 1) / 2 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt_h)
    have h2o : (L - a) * p = ((p - 1) / 2 - 1 - q / 2) * (2 * L) + (2 * L - r) := by
      zify [hlap, show q / 2 ≤ (p - 1) / 2 - 1 by omega, h1p,
        show r ≤ 2 * L by omega] at hlp hap' hLp ⊢
      linarith
    have h2 : (L - a) * p / (2 * L) = (p - 1) / 2 - 1 - q / 2 := by
      rw [h2o, qmul_add_div (two_pos_mul hL) (by omega)]
    rw [h1, h2, m1_odd (show (q : ℤ) % 2 = 1 by omega)]
    have : ((p - 1) / 2 - 1 - q / 2 : ℕ) + q / 2 + 1 = (p - 1) / 2 := by omega
    omega

private lemma ec_ed_dvd {p c d : ℕ} (hc : 0 < c) (hd : 0 < d) (hco : c % 2 = 1)
    (hde : d % 2 = 0) (hcop : Nat.Coprime c d) (hpcd : c ^ 2 + 6 * c * d + d ^ 2 = p) :
    (((p - 1) / 2 : ℤ) ∣
      2 * ∑ a ∈ Icc 1 (d - 1),
        m1 ((a : ℤ) + (@Nat.cast ℤ instNatCastInt (c * a / d))) * (@Nat.cast ℤ instNatCastInt (a *
            p / (2 * d)))) ∧
    (((p - 1) / 2 : ℤ) ∣
      ∑ b ∈ Icc 1 (c - 1),
        m1 ((b : ℤ) + (@Nat.cast ℤ instNatCastInt (d * b / c))) * (@Nat.cast ℤ instNatCastInt (b *
            p / (2 * c)))) := by
  have hp_odd : p % 2 = 1 := by
    have : (c ^ 2 + 6 * c * d + d ^ 2) % 2 = 1 := by
      have hc2 : (c * c) % 2 = 1 := by rw [Nat.mul_mod, hco]
      have hd2 : (d * d) % 2 = 0 := by rw [Nat.mul_mod, hde]
      have hcd : (6 * c * d) % 2 = 0 := by rw [mul_assoc, Nat.mul_mod 6, Nat.mul_mod c, hde]; rfl
      simp only [sq]; omega
    omega
  have hpair : ∀ (L a : ℕ), 0 < L → 1 ≤ a → a < L → ¬L ∣ a * p →
      (@Nat.cast ℤ instNatCastInt (a * p / (2 * L))) +
          (@Nat.cast ℤ instNatCastInt ((L - a) * p / (2 * L))) =
        ((p - 1 : ℤ) / 2) - (1 - m1 (@Nat.cast ℤ instNatCastInt (a * p / L))) / 2 :=
    fun _ _ hL _ haL hnd => floor_pair_two_mul (by omega) hL haL hnd
  have hcop_pd : Nat.Coprime p d := by
    have hm : p % d = c ^ 2 % d := by
      rw [← hpcd, show c ^ 2 + 6 * c * d + d ^ 2 = c ^ 2 + d * (6 * c + d) by ring1,
        Nat.add_mul_mod_self_left]
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop.pow_left 2
  have hcop_pc : Nat.Coprime p c := by
    have hm : p % c = d ^ 2 % c := by
      rw [← hpcd, show c ^ 2 + 6 * c * d + d ^ 2 = d ^ 2 + c * (c + 6 * d) by ring1,
        Nat.add_mul_mod_self_left]
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]
    exact hcop.pow_right 2
  let h : ℤ := ((p - 1 : ℤ) / 2)
  have hh_eq : (@Nat.cast ℤ instNatCastInt ((p - 1) / 2)) = h := by dsimp only [h]; omega
  constructor
  · let fc (a : ℕ) : ℤ := m1 ((a : ℤ) + (@Nat.cast ℤ instNatCastInt (c * a / d)))
    let gc (a : ℕ) : ℤ := (@Nat.cast ℤ instNatCastInt (a * p / (2 * d)))
    have hfc_sym : ∀ a ∈ Icc 1 (d - 1), fc (d - a) = fc a := fun a ha => by
      rw [mem_Icc] at ha
      have hnd : ¬d ∣ c * a := fun h0 =>
        absurd (Nat.le_of_dvd ha.1 (hcop.symm.dvd_of_dvd_mul_left h0)) (by omega)
      obtain ⟨hdiv, _⟩ := mul_sub_div_ndvd hc hd (by omega) hnd
      have hdz : ((c * (d - a) / d : ℕ) : ℤ) = ((c - 1 - c * a / d : ℕ) : ℤ) :=
          congrArg Nat.cast hdiv
      dsimp only [fc]; rw [hdz]; exact m1_eq_of_even (by omega)
    let S := (Icc 1 (d - 1)).erase (d / 2)
    have hsplit : 2 * (∑ a ∈ Icc 1 (d - 1), fc a * gc a) =
        2 * fc (d / 2) * gc (d / 2) + ∑ a ∈ S, fc a * (gc a + gc (d - a)) := by
      have hmem : d / 2 ∈ Icc 1 (d - 1) := mem_Icc.2 ⟨by omega, by omega⟩
      rw [← add_sum_erase _ _ hmem, mul_add, two_mul (∑ a ∈ S, _), ← mul_assoc]
      congr 1
      conv_rhs => rw [show (∑ a ∈ S, fc a * (gc a + gc (d - a))) =
        (∑ a ∈ S, fc a * gc a) + ∑ a ∈ S, fc a * gc (d - a) by
          simp_rw [mul_add, sum_add_distrib]]
      congr 1
      refine sum_bij (fun a _ => d - a)
        (fun a ha => by simp only [S, mem_erase, mem_Icc] at ha ⊢; omega)
        (fun a₁ h₁ a₂ h₂ _ => by simp only [S, mem_erase, mem_Icc] at h₁ h₂; omega)
        (fun a ha => ⟨d - a, by simp only [S, mem_erase, mem_Icc] at ha ⊢; omega,
          by simp only [S, mem_erase, mem_Icc] at ha; omega⟩)
        (fun a ha => by
          simp only [S, mem_erase] at ha
          rw [hfc_sym a ha.2, show d - (d - a) = a by have := mem_Icc.1 ha.2; omega])
    have hmid : h ∣ 2 * fc (d / 2) * gc (d / 2) := by
      have hp4 : p % 4 = 1 := by
        obtain ⟨k, hk⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
        obtain ⟨m, hm⟩ : ∃ m, c = 2 * m + 1 := ⟨c / 2, by omega⟩
        have : c ^ 2 + 6 * c * d + d ^ 2 = 4 * (m * (m + 1) + 3 * (2 * m + 1) * k + k ^ 2) + 1 := by
          rw [hk, hm]; ring1
        omega
      have hgd : d / 2 * p / (2 * d) = (p - 1) / 4 := by
        rw [show 2 * d = d / 2 * 4 by omega, show d / 2 * p = d / 2 * p from rfl,
          Nat.mul_div_mul_left _ _ (by omega)]; omega
      have h2g : 2 * gc (d / 2) = h := by
        have hgz : ((d / 2 * p / (2 * d) : ℕ) : ℤ) = (((p - 1) / 4 : ℕ) : ℤ) :=
            congrArg Nat.cast hgd
        dsimp only [gc, h]; rw [hgz]; omega
      exact ⟨fc (d / 2), by linear_combination fc (d / 2) * h2g⟩
    have hsum_err : ∑ a ∈ S, fc a * (1 - m1 (@Nat.cast ℤ instNatCastInt (a * p / d))) = 0 := by
      have hterm : ∀ a ∈ S, fc a * m1 (@Nat.cast ℤ instNatCastInt (a * p / d)) = fc ((c * a) % d) :=
          fun a ha => by
        simp only [S, mem_erase, mem_Icc] at ha
        have hap : a * p / d = a * (6 * c + d) + c ^ 2 * a / d := by
          rw [← hpcd, show a * (c ^ 2 + 6 * c * d + d ^ 2) = c ^ 2 * a + a * (6 * c + d) * d by
            ring1, Nat.add_mul_div_right _ _ hd, add_comm]
        set q := c * a / d; set r := c * a % d
        have hca : c * a = d * q + r := (Nat.div_add_mod (c * a) d).symm
        have hc2 : c ^ 2 * a / d = c * q + c * r / d := by
          rw [show c ^ 2 * a = c * (c * a) by ring1, hca,
            show c * (d * q + r) = c * r + c * q * d by ring1,
            Nat.add_mul_div_right _ _ hd, add_comm]
        have hr_par : r % 2 = a % 2 := by
          have := congrArg (· % 2) hca; rw [Nat.add_mod, Nat.mul_mod, hco, Nat.mul_mod d,
              hde] at this
          omega
        have hcq_par : (c * q) % 2 = q % 2 := by rw [Nat.mul_mod, hco]; omega
        have hapz : ((a * p / d : ℕ) : ℤ) = ((a * (6 * c + d) + (c * q + c * r / d) : ℕ) : ℤ) :=
            congrArg Nat.cast (hap.trans (by rw [hc2]))
        dsimp only [fc]; rw [← m1_add, hapz]; push_cast; apply m1_eq_of_even
        have he1 : (a * (6 * c + d)) % 2 = 0 := by
          rw [Nat.mul_mod, show (6 * c + d) % 2 = 0 by omega, mul_zero, Nat.zero_mod]
        have hqz : ((c * a / d : ℕ) : ℤ) = (q : ℤ) := rfl
        have h1 : (((a + q + (a * (6 * c + d) + (c * q + c * r / d)) : ℕ) : ℤ) - ((r +
            c * r / d : ℕ) : ℤ)) % 2 = 0 := by
          omega
        push_cast at h1; rwa [hqz]
      have hmapS : ∀ a ∈ S, (c * a) % d ∈ S := fun a ha => by
        simp only [S, mem_erase, mem_Icc] at ha ⊢
        have h0 : (c * a) % d ≠ 0 := fun h0 =>
          absurd (Nat.le_of_dvd ha.2.1 (hcop.symm.dvd_of_dvd_mul_left
            (Nat.dvd_of_mod_eq_zero h0))) (by omega)
        have h2 : (c * a) % d ≠ d / 2 := fun h2 => by
          have hd2 : d / 2 ∣ c * a := ⟨2 * (c * a / d) + 1, by
            have hdm := Nat.div_add_mod (c * a) d
            have hd_eq : d = 2 * (d / 2) := by omega
            calc c * a = d * (c * a / d) + c * a % d := hdm.symm
              _ = (2 * (d / 2)) * (c * a / d) + d / 2 := by rw [← hd_eq, h2]
              _ = d / 2 * (2 * (c * a / d) + 1) := by ring1⟩
          have hc2 : Nat.Coprime c (d / 2) :=
            Nat.Coprime.coprime_dvd_right ⟨2, by omega⟩ hcop
          rcases hc2.symm.dvd_of_dvd_mul_left hd2 with ⟨k, hk⟩
          have hk0 : 0 < k := Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hk; omega
          have hk2 : k < 2 := by
            by_contra hge; replace hge := not_lt.1 hge
            have : d / 2 * 2 ≤ d / 2 * k := Nat.mul_le_mul_left _ hge
            omega
          have hk1 : k = 1 := by omega
          rw [hk1, mul_one] at hk; exact ha.1 hk
        have := Nat.mod_lt (c * a) hd; omega
      have hinjS : ∀ a₁ ∈ S, ∀ a₂ ∈ S, (c * a₁) % d = (c * a₂) % d → a₁ = a₂ :=
        fun a₁ h₁ a₂ h₂ he => by
          simp only [S, mem_erase, mem_Icc] at h₁ h₂
          rcases le_total a₁ a₂ with hle | hle
          · have hd1 : d ∣ c * (a₂ - a₁) := by
              rw [mul_tsub]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left c hle)).1 he
            by_cases hz : a₂ - a₁ = 0
            · omega
            · exact absurd (Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_left hd1)) (by omega)
          · have hd1 : d ∣ c * (a₁ - a₂) := by
              rw [mul_tsub]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left c hle)).1 he.symm
            by_cases hz : a₁ - a₂ = 0
            · omega
            · exact absurd (Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_left hd1)) (by omega)
      have hbij : ∑ a ∈ S, fc ((c * a) % d) = ∑ a ∈ S, fc a := by
        have himg : S.image (fun a => (c * a) % d) = S :=
          eq_of_subset_of_card_le (image_subset_iff.2 hmapS)
            (by rw [card_image_of_injOn hinjS])
        conv_rhs => rw [← himg, sum_image hinjS]
      simp_rw [mul_sub, mul_one, sum_sub_distrib]
      rw [sum_congr rfl hterm, hbij, sub_self]
    rw [hsplit]; refine dvd_add hmid ?_
    have hrew : ∑ a ∈ S, fc a * (gc a + gc (d - a)) =
        (∑ a ∈ S, fc a) * h - ∑ a ∈ S,
            fc a * ((1 - m1 (@Nat.cast ℤ instNatCastInt (a * p / d))) / 2) := by
      rw [sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun a ha => ?_
      simp only [S, mem_erase, mem_Icc] at ha
      have hnd : ¬d ∣ a * p := fun h0 =>
        absurd (Nat.le_of_dvd ha.2.1 (hcop_pd.symm.dvd_of_dvd_mul_right h0)) (by omega)
      rw [hpair d a hd ha.2.1 (by omega) hnd, mul_sub]
    have h2z : ∑ a ∈ S, fc a * ((1 - m1 (@Nat.cast ℤ instNatCastInt (a * p / d))) / 2) = 0 :=
      sum_half_one_sub_m1 S fc (fun a => @Nat.cast ℤ instNatCastInt (a * p / d)) hsum_err
    rw [hrew, h2z, sub_zero]; exact dvd_mul_left h _
  · let fd (b : ℕ) : ℤ := m1 ((b : ℤ) + (@Nat.cast ℤ instNatCastInt (d * b / c)))
    let gd (b : ℕ) : ℤ := (@Nat.cast ℤ instNatCastInt (b * p / (2 * c)))
    have hfd_sym : ∀ b ∈ Icc 1 (c - 1), fd (c - b) = fd b := fun b hb => by
      rw [mem_Icc] at hb
      have hnd : ¬c ∣ d * b := fun h0 =>
        absurd (Nat.le_of_dvd hb.1 (hcop.dvd_of_dvd_mul_left h0)) (by omega)
      obtain ⟨hdiv, _⟩ := mul_sub_div_ndvd hd hc (by omega) hnd
      have hdz : ((d * (c - b) / c : ℕ) : ℤ) = ((d - 1 - d * b / c : ℕ) : ℤ) :=
          congrArg Nat.cast hdiv
      dsimp only [fd]; rw [hdz]; exact m1_eq_of_even (by omega)
    have h2sum : 2 * (∑ b ∈ Icc 1 (c - 1), fd b * gd b) =
        ∑ b ∈ Icc 1 (c - 1), fd b * (gd b + gd (c - b)) := by
      simp_rw [mul_add, sum_add_distrib, two_mul]; congr 1
      exact (sum_icc_sub c (fun x => fd x * gd x)).symm.trans
        (sum_congr rfl fun b hb => by rw [hfd_sym b hb])
    have herr : ∑ b ∈ Icc 1 (c - 1), fd b * (1 - m1 (@Nat.cast ℤ instNatCastInt (b * p / c))) = 0 :=
        by
      have hterm : ∀ b ∈ Icc 1 (c - 1),
          fd b * m1 (@Nat.cast ℤ instNatCastInt (b * p / c)) = fd ((d * b) % c) := fun b _ => by
        have hbp : b * p / c = b * (c + 6 * d) + d ^ 2 * b / c := by
          rw [← hpcd, show b * (c ^ 2 + 6 * c * d + d ^ 2) = d ^ 2 * b + b * (c + 6 * d) * c by
            ring1, Nat.add_mul_div_right _ _ hc, add_comm]
        set q := d * b / c; set r := d * b % c
        have hdb : d * b = c * q + r := (Nat.div_add_mod (d * b) c).symm
        have hd2 : d ^ 2 * b / c = d * q + d * r / c := by
          rw [show d ^ 2 * b = d * (d * b) by ring1, hdb,
            show d * (c * q + r) = d * r + d * q * c by ring1,
            Nat.add_mul_div_right _ _ hc, add_comm]
        have hr_par : r % 2 = q % 2 := by
          have := congrArg (· % 2) hdb
          rw [Nat.add_mod, Nat.mul_mod, hde, Nat.mul_mod c, hco] at this; omega
        have hdq : (d * q) % 2 = 0 := by rw [Nat.mul_mod, hde]; omega
        have hbc : (b * (c + 6 * d)) % 2 = b % 2 := by
          rw [Nat.mul_mod, show (c + 6 * d) % 2 = 1 by omega, mul_one, Nat.mod_mod]
        have hbpz : ((b * p / c : ℕ) : ℤ) = ((b * (c + 6 * d) + (d * q + d * r / c) : ℕ) : ℤ) :=
            congrArg Nat.cast (hbp.trans (by rw [hd2]))
        have hbcz : ((b : ℤ) * ((c : ℤ) + 6 * (d : ℤ))) % 2 = (b : ℤ) % 2 := by exact_mod_cast hbc
        have hdqz : ((d : ℤ) * (q : ℤ)) % 2 = 0 := by exact_mod_cast hdq
        have hqeq : ((d * b / c : ℕ) : ℤ) = (q : ℤ) := rfl
        dsimp only [fd]; rw [← m1_add, hbpz, hqeq]; push_cast; exact m1_eq_of_even (by omega)
      have hbij : ∑ b ∈ Icc 1 (c - 1), fd ((d * b) % c) = ∑ b ∈ Icc 1 (c - 1), fd b :=
        coprime_mod_sum hc hcop fd
      simp_rw [mul_sub, mul_one, sum_sub_distrib]
      rw [sum_congr rfl hterm, hbij, sub_self]
    have h2z : ∑ b ∈ Icc 1 (c - 1),
        fd b * ((1 - m1 (@Nat.cast ℤ instNatCastInt (b * p / c))) / 2) = 0 :=
      sum_half_one_sub_m1 _ fd (fun b => @Nat.cast ℤ instNatCastInt (b * p / c)) herr
    have hsum_even : Even (∑ b ∈ Icc 1 (c - 1), fd b) := by
      have hm : (∑ b ∈ Icc 1 (c - 1), fd b) % 2 = 0 := by
        have h1 : ∀ b ∈ Icc 1 (c - 1), (fd b + 1) % 2 = 0 := fun b _ => by
          dsimp only [fd]; unfold m1; split_ifs <;> omega
        have h2 : (∑ b ∈ Icc 1 (c - 1), (fd b + 1)) % 2 = 0 :=
          Int.emod_eq_zero_of_dvd (dvd_sum fun b hb => Int.dvd_of_emod_eq_zero (h1 b hb))
        rw [sum_add_distrib, sum_const, card_icc_one (c - 1)] at h2
        simp only [nsmul_eq_mul, mul_one] at h2; omega
      exact Int.even_iff.2 hm
    rcases hsum_even with ⟨k, hk⟩
    have hrew : ∑ b ∈ Icc 1 (c - 1), fd b * (gd b + gd (c - b)) = 2 * (k * h) := by
      trans (∑ b ∈ Icc 1 (c - 1), fd b) * h -
          ∑ b ∈ Icc 1 (c - 1), fd b * ((1 - m1 (@Nat.cast ℤ instNatCastInt (b * p / c))) / 2)
      · rw [sum_mul, ← sum_sub_distrib]; refine sum_congr rfl fun b hb => ?_
        rw [mem_Icc] at hb
        have hnd : ¬c ∣ b * p := fun h0 =>
          absurd (Nat.le_of_dvd hb.1 (hcop_pc.symm.dvd_of_dvd_mul_right h0)) (by omega)
        rw [hpair c b hc hb.1 (by omega) hnd, mul_sub]
      · rw [h2z, sub_zero, hk]; ring1
    exact ⟨k, by dsimp only [h] at hrew; linarith⟩

private lemma rhs_sfSq_prod {p c d : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hc : 0 < c) (hd : 0 < d) (hco : c % 2 = 1) (hde : d % 2 = 0)
    (hcop : Nat.Coprime c d) (hpcd : c ^ 2 + 6 * c * d + d ^ 2 = p) :
    (∏ t ∈ Icc 1 (c * d - 1), (sfSq p (2 * c * d) (t : ℤ)) ^ (vR c d t)) = 1 := by
  let M := c * d
  let N := 2 * M
  have hM : 0 < M := Nat.mul_pos hc hd
  have hN : 0 < N := by omega
  have hN1 : 2 * c * d = N := by dsimp only [N, M]; ring1
  have hN2 : 2 * d * c = N := by dsimp only [N, M]; ring1
  have hcopN : Nat.Coprime p N := by
    refine hp.coprime_iff_not_dvd.2 fun hdvd => ?_
    rcases hp.dvd_mul.1 hdvd with h2 | hcd
    · have h1 := Nat.le_of_dvd two_pos h2; have hp2 := hp.two_le; omega
    · rcases hp.dvd_mul.1 hcd with hpc | hpd
      · exact not_le_of_gt (cd_lt_p hc hd hpcd).2.1 (Nat.le_of_dvd hc hpc)
      · exact not_le_of_gt (cd_lt_p hc hd hpcd).2.2.1 (Nat.le_of_dvd hd hpd)
  rcases cd_pow_half_one hp8 hc hd hcop hpcd with ⟨hch, hdh⟩
  rcases ec_ed_dvd hc hd hco hde hcop hpcd with ⟨hec_dvd, hed_dvd⟩
  have hpow_h : ∀ (z : ZMod p) (e : ℤ), z ≠ 0 → z ^ ((p - 1) / 2) = 1 →
      (@Nat.cast ℤ instNatCastInt ((p - 1) / 2)) ∣ e → z ^ e = 1 := fun z e hz h1 ⟨k, hk⟩ => by
    rw [hk, zpow_mul, zpow_natCast, h1, one_zpow]
  obtain ⟨_, _, _, hcz, hdz⟩ := cd_lt_p hc hd hpcd
  let sc (a : ℕ) : ℤ := m1 ((a : ℤ) + (@Nat.cast ℤ instNatCastInt (c * a / d)))
  let sd (b : ℕ) : ℤ := m1 ((b : ℤ) + (@Nat.cast ℤ instNatCastInt (d * b / c)))
  have hreasm : ∀ (m L : ℕ) (hm : 0 < m) (hL : 0 < L) (hNm : 2 * m * L = N) (s : ℕ → ℤ),
      (∏ a ∈ Icc 1 (L - 1),
        (∏ r ∈ range m, sfSq p N ((a : ℤ) - (2 * L : ℤ) * (r : ℤ))) ^ (s a)) =
      ∏ t ∈ range N, (sfSq p N (t : ℤ)) ^
        (if 1 ≤ t % (2 * L) ∧ t % (2 * L) < L then s (t % (2 * L)) else 0) := by
    intro m L hm hL hNm s
    have hinner : ∀ a ∈ Icc 1 (L - 1),
        (∏ r ∈ range m, sfSq p N ((a : ℤ) - (2 * L : ℤ) * (r : ℤ))) =
        ∏ k ∈ range m, sfSq p N ((@Nat.cast ℤ instNatCastInt (a + 2 * L * k))) := fun a _ =>
      prod_bij (fun r _ => (m - r) % m) (fun _ _ => mem_range.2 (Nat.mod_lt _ hm))
        (fun r₁ h₁ r₂ h₂ he => by
          have := congrArg (fun x => (m - x) % m) he
          rwa [neg_mod_invol hm (mem_range.1 h₁), neg_mod_invol hm (mem_range.1 h₂)] at this)
        (fun k hk => ⟨(m - k) % m, mem_range.2 (Nat.mod_lt _ hm),
          neg_mod_invol hm (mem_range.1 hk)⟩)
        (fun r hr => by
          rw [mem_range] at hr
          by_cases z : r = 0
          · subst z
            simp only [Nat.sub_zero, Nat.mod_self, Nat.cast_zero, mul_zero, add_zero, sub_zero]
          · rw [Nat.mod_eq_of_lt (Nat.sub_lt hm (Nat.pos_of_ne_zero z)),
                ← sfSq_mod p N ((@Nat.cast ℤ instNatCastInt (a + 2 * L * (m - r)))),
              show (@Nat.cast ℤ instNatCastInt (a + 2 * L * (m - r))) =
                ((a : ℤ) - (2 * L : ℤ) * (r : ℤ)) + (N : ℤ) * 1 by
                rw [← hNm]; push_cast [le_of_lt hr]; ring1,
              Int.add_mul_emod_self_left, sfSq_mod])
    trans ∏ a ∈ Icc 1 (L - 1), ∏ k ∈ range m,
        (sfSq p N ((@Nat.cast ℤ instNatCastInt (a + 2 * L * k)))) ^ (s a)
    · exact prod_congr rfl fun a ha => by rw [hinner a ha, prod_zpow]
    · have hpf : (∏ t ∈ range N, (sfSq p N (t : ℤ)) ^
          (if 1 ≤ t % (2 * L) ∧ t % (2 * L) < L then s (t % (2 * L)) else 0)) =
          ∏ t ∈ (range N).filter (fun t : ℕ => 1 ≤ t % (2 * L) ∧ t % (2 * L) < L),
            (sfSq p N (t : ℤ)) ^ (s (t % (2 * L))) := by
        rw [prod_filter]; exact prod_congr rfl fun _ _ => by split_ifs <;> simp only [zpow_zero]
      rw [hpf, prod_sigma']
      refine prod_bij (fun ak _ => ak.1 + 2 * L * ak.2) ?_ ?_ ?_ ?_
      · intro ⟨a, k⟩ hak
        simp only [mem_sigma, mem_Icc, mem_range] at hak
        simp only [mem_filter, mem_range]
        rw [Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (lt_two_mul_of_lt (Nat.lt_of_le_pred hL hak.1.2))]
        refine ⟨?_, hak.1.1, by omega⟩
        rw [← hNm]
        have h1 : 2 * L * k ≤ 2 * L * (m - 1) := Nat.mul_le_mul_left _ (by omega)
        have h2 : 2 * L * (m - 1) + 2 * L = 2 * m * L := by
          cases m with
          | zero => omega
          | succ m' => simp only [Nat.add_sub_cancel]; ring1
        omega
      · intro ⟨a₁, k₁⟩ h₁ ⟨a₂, k₂⟩ h₂ he
        simp only [mem_sigma, mem_Icc, mem_range] at h₁ h₂
        have ha : a₁ = a₂ := by
          have := congrArg (· % (2 * L)) he
          simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show a₁ < 2 * L by omega),
            Nat.mod_eq_of_lt (show a₂ < 2 * L by omega)] at this
          exact this
        subst ha
        have hk : k₁ = k₂ :=
            Nat.eq_of_mul_eq_mul_left (two_pos_mul hL) (Nat.add_left_cancel he)
        subst hk; rfl
      · intro t ht
        simp only [mem_filter, mem_range] at ht
        have hltL : t % (2 * L) ≤ L - 1 := by have := ht.2.2; omega
        refine ⟨⟨t % (2 * L), t / (2 * L)⟩, mem_sigma.2 ⟨mem_Icc.2 ⟨ht.2.1, hltL⟩,
          mem_range.2 (Nat.div_lt_of_lt_mul (by rw [← hNm] at ht; linarith))⟩,
          by dsimp only; linarith [Nat.div_add_mod t (2 * L)]⟩
      · intro ⟨a, k⟩ hak
        have ha2 : a < 2 * L := by have h0 : a ≤ L - 1 := (mem_Icc.1 (mem_sigma.1 hak).1).2; omega
        dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha2]
  have hsub_prod : ∀ (m L : ℕ) (hm : 0 < m) (hL : 0 < L) (hML : m * L = M) (s : ℕ → ℤ),
      (∏ a ∈ Icc 1 (L - 1), ((sfSq p N (@Nat.cast ℤ instNatCastInt (m * a)))⁻¹) ^ (s a)) =
      ∏ t ∈ Icc 1 (M - 1),
        (sfSq p N (t : ℤ)) ^ (-(if m ∣ t then s (t / m) else 0)) := by
    intro m L hm hL hML s
    simp_rw [inv_zpow, ← zpow_neg]
    have hite : ∀ t ∈ Icc 1 (M - 1),
        (sfSq p N (t : ℤ)) ^ (-(if m ∣ t then s (t / m) else 0)) =
        if m ∣ t then (sfSq p N (t : ℤ)) ^ (-s (t / m)) else 1 := fun t _ => by
      split_ifs <;> simp only [neg_zero, zpow_zero]
    rw [prod_congr rfl hite, ← prod_filter]
    refine prod_bij (fun a _ => m * a) ?_ ?_ ?_ ?_
    · intro a ha; rw [mem_Icc] at ha
      refine mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hm ha.1, ?_⟩, dvd_mul_right m a⟩
      have : m * a < m * L := Nat.mul_lt_mul_of_pos_left (by omega) hm
      omega
    · intro a₁ _ a₂ _ he; exact Nat.eq_of_mul_eq_mul_left hm he
    · intro t ht; simp only [mem_filter, mem_Icc] at ht
      rcases ht.2 with ⟨a, rfl⟩
      have haL : a < L := lt_of_mul_lt_mul_left (a := m) (by omega) (Nat.zero_le m)
      have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun z => by rw [z, mul_zero] at ht; cases ht.1.1
      exact ⟨a, mem_Icc.2 ⟨ha1, by omega⟩, rfl⟩
    · intro a _; rw [Nat.mul_div_cancel_left a hm]
  have hfold_sig : ∀ (num den : ℕ) (hden : 0 < den) (hdN : 2 * den ∣ N) (t : ℕ),
      t ∈ Icc 1 (M - 1) →
      (if 1 ≤ t % (2 * den) ∧ t % (2 * den) < den then
        m1 ((@Nat.cast ℤ instNatCastInt (t % (2 * den))) +
            (@Nat.cast ℤ instNatCastInt (num * (t % (2 * den)) / den))) else 0) -
      (if 1 ≤ (N - t) % (2 * den) ∧ (N - t) % (2 * den) < den then
        m1 ((@Nat.cast ℤ instNatCastInt ((N - t) % (2 * den))) +
          (@Nat.cast ℤ instNatCastInt (num * ((N - t) % (2 * den)) / den))) else 0) =
      sigTilde num den t := by
    intro num den hden hdv t ht
    rw [mem_Icc] at ht
    set r := t % (2 * den)
    have hnr : (N - t) % (2 * den) = (2 * den - r) % (2 * den) :=
      sub_mod_eq (two_pos_mul hden) (by dsimp only [N, M] at *; omega) hdv
    unfold sigTilde; dsimp only; rw [hnr]
    have hr_lt : r < 2 * den := Nat.mod_lt t (two_pos_mul hden)
    change (if 1 ≤ r ∧ r < den then _ else 0) - _ =
      if 1 ≤ r ∧ r < den then _ else if den < r ∧ r < 2 * den then _ else 0
    by_cases h1 : 1 ≤ r ∧ r < den
    · rw [if_pos h1, if_pos h1, Nat.mod_eq_of_lt (by omega : 2 * den - r < 2 * den),
        if_neg (by omega : ¬(1 ≤ 2 * den - r ∧ 2 * den - r < den)), sub_zero]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : den < r ∧ r < 2 * den
      · rw [if_pos h2, Nat.mod_eq_of_lt (by omega : 2 * den - r < 2 * den),
          if_pos (by omega : 1 ≤ 2 * den - r ∧ 2 * den - r < den), zero_sub]
      · rw [if_neg h2]
        rcases (by omega : r = 0 ∨ r = den) with h0 | hd'
        · rw [h0, Nat.sub_zero, Nat.mod_self, if_neg (by omega), sub_self]
        · rw [hd', show 2 * den - den = den by omega,
            Nat.mod_eq_of_lt (lt_two_mul_self hden), if_neg (by omega), sub_self]
  have hgc : (∏ t ∈ Icc 1 (M - 1), (sfSq p N (t : ℤ)) ^
      (sigTilde c d t - if c ∣ t then sc (t / c) else 0)) = 1 := by
    have h1 : (∏ a ∈ Icc 1 (d - 1),
        (((c : ZMod p) ^ 2) ^ (a * p / (2 * d)) *
          (∏ r ∈ range c, sfSq p N ((a : ℤ) - (2 * d : ℤ) * (r : ℤ))) *
          (sfSq p N (@Nat.cast ℤ instNatCastInt (c * a)))⁻¹) ^ (sc a)) = 1 :=
      prod_eq_one fun a ha => by
        rw [mem_Icc] at ha
        have hg := gauss_mult_sq hp hp8 hc hd (hN1.symm ▸ hcopN) ha.1 (by omega)
        rw [if_neg (by omega), one_mul, hN1] at hg; rw [hg, one_zpow]
    simp only [mul_zpow, prod_mul_distrib] at h1
    have hcp : (∏ a ∈ Icc 1 (d - 1), (((c : ZMod p) ^ 2) ^ (a * p / (2 * d))) ^ (sc a)) = 1 := by
      have : ∀ a ∈ Icc 1 (d - 1), (((c : ZMod p) ^ 2) ^ (a * p / (2 * d))) ^ (sc a) =
          (c : ZMod p) ^ (2 * (sc a * (@Nat.cast ℤ instNatCastInt (a * p / (2 * d))))) :=
              fun a _ => by
        rw [← zpow_natCast ((c : ZMod p) ^ 2), ← zpow_natCast (c : ZMod p) 2,
          ← zpow_mul, ← zpow_mul]; congr 1; ring1
      rw [prod_congr rfl this, prod_zpow_eq_zpow_sum hcz, ← mul_sum]
      have hec' : (@Nat.cast ℤ instNatCastInt ((p - 1) / 2)) ∣ 2 * ∑ i ∈ Icc 1 (d - 1),
          sc i * (@Nat.cast ℤ instNatCastInt (i * p / (2 * d))) := by
        have hp1 : ((p : ℤ) - 1) / 2 = (@Nat.cast ℤ instNatCastInt ((p - 1) / 2)) := by
          have := hp.two_le; omega
        rwa [hp1] at hec_dvd
      exact hpow_h _ _ hcz hch hec'
    rw [hcp, one_mul, hreasm c d hc hd hN1 sc, prod_sfSq_fold hp hM,
      hsub_prod c d hc hd rfl sc, ← prod_mul_distrib] at h1
    rw [← h1]; refine prod_congr rfl fun t ht => ?_
    rw [← zpow_add₀ (sfSq_ne_zero hp hN _), hfold_sig c d hd ⟨c, by dsimp only [N, M]; ring1⟩ t ht,
      sub_eq_add_neg]
  have hgd : (∏ t ∈ Icc 1 (M - 1), (sfSq p N (t : ℤ)) ^
      (sigTilde d c t - if d ∣ t then sd (t / d) else 0)) = 1 := by
    have h1 : (∏ b ∈ Icc 1 (c - 1),
        ((-1 : ZMod p) * ((d : ZMod p) ^ 2) ^ (b * p / (2 * c)) *
          (∏ r ∈ range d, sfSq p N ((b : ℤ) - (2 * c : ℤ) * (r : ℤ))) *
          (sfSq p N (@Nat.cast ℤ instNatCastInt (d * b)))⁻¹) ^ (sd b)) = 1 :=
      prod_eq_one fun b hb => by
        rw [mem_Icc] at hb
        have hg := gauss_mult_sq hp hp8 hd hc (hN2.symm ▸ hcopN) hb.1 (by omega)
        rw [if_pos hde, hN2] at hg; rw [hg, one_zpow]
    simp only [mul_zpow, prod_mul_distrib] at h1
    have hsgn : (∏ b ∈ Icc 1 (c - 1), (-1 : ZMod p) ^ (sd b)) = 1 := by
      have : ∀ b ∈ Icc 1 (c - 1), (-1 : ZMod p) ^ (sd b) = -1 := fun b _ => by
        dsimp only [sd]; unfold m1; split_ifs <;> simp only [zpow_one, zpow_neg, inv_neg, inv_one]
      rw [prod_congr rfl this, prod_const, card_icc_one (c - 1)]
      exact Even.neg_one_pow ⟨(c - 1) / 2, by omega⟩
    have hdp : (∏ b ∈ Icc 1 (c - 1), (((d : ZMod p) ^ 2) ^ (b * p / (2 * c))) ^ (sd b)) = 1 := by
      have : ∀ b ∈ Icc 1 (c - 1), (((d : ZMod p) ^ 2) ^ (b * p / (2 * c))) ^ (sd b) =
          (d : ZMod p) ^ (2 * (sd b * (@Nat.cast ℤ instNatCastInt (b * p / (2 * c))))) :=
              fun b _ => by
        rw [← zpow_natCast ((d : ZMod p) ^ 2), ← zpow_natCast (d : ZMod p) 2,
          ← zpow_mul, ← zpow_mul]; congr 1; ring1
      rw [prod_congr rfl this, prod_zpow_eq_zpow_sum hdz, ← mul_sum]
      have hed' : (@Nat.cast ℤ instNatCastInt ((p - 1) / 2)) ∣ ∑ i ∈ Icc 1 (c - 1),
          sd i * (@Nat.cast ℤ instNatCastInt (i * p / (2 * c))) := by
        have hp1 : ((p : ℤ) - 1) / 2 = (@Nat.cast ℤ instNatCastInt ((p - 1) / 2)) := by
          have := hp.two_le; omega
        rwa [hp1] at hed_dvd
      exact hpow_h _ _ hdz hdh (dvd_mul_of_dvd_right hed' 2)
    rw [hsgn, hdp, mul_one, one_mul, hreasm d c hd hc hN2 sd, prod_sfSq_fold hp hM,
      hsub_prod d c hd hc (mul_comm d c) sd, ← prod_mul_distrib] at h1
    rw [← h1]; refine prod_congr rfl fun t ht => ?_
    rw [← zpow_add₀ (sfSq_ne_zero hp hN _), hfold_sig d c hc ⟨d, by dsimp only [N, M]; ring1⟩ t ht,
      sub_eq_add_neg]
  have hmul : (∏ t ∈ Icc 1 (M - 1), (sfSq p N (t : ℤ)) ^ (vR c d t)) =
      (∏ t ∈ Icc 1 (M - 1), (sfSq p N (t : ℤ)) ^
        (sigTilde c d t - if c ∣ t then sc (t / c) else 0)) *
      (∏ t ∈ Icc 1 (M - 1), (sfSq p N (t : ℤ)) ^
        (sigTilde d c t - if d ∣ t then sd (t / d) else 0)) := by
    rw [← prod_mul_distrib]; refine prod_congr rfl fun t ht => ?_
    rw [mem_Icc] at ht
    rw [← zpow_add₀ (sfSq_ne_zero hp hN _)]; congr 1
    have hsc_eq : (if c ∣ t then sigTilde c d (t / c) else 0) =
        if c ∣ t then sc (t / c) else 0 := by
      split_ifs with hct
      · rcases hct with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left k hc]
        have hk : 1 ≤ k ∧ k < d := ⟨Nat.pos_of_ne_zero (fun z =>
          by rw [z, mul_zero] at ht; cases ht.1),
          lt_of_mul_lt_mul_left (a := c) (by dsimp only [M] at ht; omega) (Nat.zero_le c)⟩
        unfold sigTilde; dsimp only; rw [Nat.mod_eq_of_lt (lt_two_mul_of_lt hk.2), if_pos hk]
      · rfl
    have hsd_eq : (if d ∣ t then sigTilde d c (t / d) else 0) =
        if d ∣ t then sd (t / d) else 0 := by
      split_ifs with hdt
      · rcases hdt with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left k hd]
        have hk : 1 ≤ k ∧ k < c := ⟨Nat.pos_of_ne_zero (fun z =>
          by rw [z, mul_zero] at ht; cases ht.1),
          lt_of_mul_lt_mul_left (a := d) (by
            have hM' : d * k < c * d := by have h0 := ht.2; dsimp only [M] at h0; omega
            rwa [mul_comm c d] at hM') (Nat.zero_le d)⟩
        unfold sigTilde; dsimp only; rw [Nat.mod_eq_of_lt (lt_two_mul_of_lt hk.2), if_pos hk]
      · rfl
    unfold vR; rw [hsc_eq, hsd_eq]; ring1
  rw [hN1, hmul, hgc, hgd, mul_one]

/-- Periodic sign function and partial sums describing `ε(r)` for `p = c^2 + 6 c d + d^2`. -/
private noncomputable def tauZ (d c1 : ℕ) (x : ℤ) : ℤ := (-(c1 : ℤ) * x) % (d : ℤ)

private noncomputable def ffZ (d c1 : ℕ) (k x : ℤ) : ℤ := m1 ((k + 2 * tauZ d c1 x) / (d : ℤ))

private noncomputable def partZ (d c1 : ℕ) (k a0 a1 : ℤ) : ℤ :=
  ∑ x ∈ Icc 1 ((a1 - a0) % (d : ℤ)).toNat, ffZ d c1 k (a0 + (x : ℤ))

private noncomputable def bCut (p c k : ℕ) : ℤ := (@Nat.cast ℤ instNatCastInt (k * p / (2 * c)))

private noncomputable def pmZ (p c d c1 j : ℕ) (a : ℤ) : ℤ :=
  (∑ k ∈ range j, partZ d c1 (k : ℤ) (bCut p c k) (bCut p c (k + 1))) +
    partZ d c1 (j : ℤ) (bCut p c j) a

private noncomputable def sjaZ (p c d c1 j : ℕ) (a : ℤ) : ℤ :=
  pmZ p c d c1 j a - pmZ p c d c1 (c - 1 - j) ((@Nat.cast ℤ instNatCastInt ((p - 1) / 2)) - a)

private lemma ffZ_anti {d c1 : ℕ} (hd : 0 < d) (hde : d % 2 = 0) (hc1o : c1 % 2 = 1) (k x : ℤ) :
    ffZ d c1 k (x + (@Nat.cast ℤ instNatCastInt (d / 2))) = -ffZ d c1 k x := by
  have hdp : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.2 hd
  have hd2 : 2 * (@Nat.cast ℤ instNatCastInt (d / 2)) = (d : ℤ) := ev_2div hde
  set t := tauZ d c1 x
  have ht0 : 0 ≤ t := Int.emod_nonneg _ (ne_of_gt hdp)
  have ht1 : t < (d : ℤ) := Int.emod_lt_of_pos _ hdp
  have htau : tauZ d c1 (x + (@Nat.cast ℤ instNatCastInt (d / 2))) =
      (t + (@Nat.cast ℤ instNatCastInt (d / 2))) % (d : ℤ) := by
    unfold tauZ
    have hodd : ∃ m : ℤ, (c1 : ℤ) = 2 * m + 1 := ⟨(@Nat.cast ℤ instNatCastInt (c1 / 2)), by omega⟩
    rcases hodd with ⟨m, hm⟩
    have : -(c1 : ℤ) * (x + (@Nat.cast ℤ instNatCastInt (d / 2))) =
        -(c1 : ℤ) * x + (@Nat.cast ℤ instNatCastInt (d / 2)) + (-(m + 1)) * (d : ℤ) := by
      rw [hm]; linear_combination -(m + 1) * hd2
    rw [this, Int.add_mul_emod_self_right]; symm; exact Int.emod_add_emod (-(c1 : ℤ) * x) (d : ℤ) _
  unfold ffZ; rw [htau]
  by_cases hlt : t < (@Nat.cast ℤ instNatCastInt (d / 2))
  · rw [Int.emod_eq_of_lt (by omega) (by omega),
      show k + 2 * (t + (@Nat.cast ℤ instNatCastInt (d / 2))) =
          (k + 2 * t) + 1 * (d : ℤ) by linarith,
      m1_ediv_add_mul _ hdp 1, show m1 1 = -1 by unfold m1; omega]; ring1
  · have : (t + (@Nat.cast ℤ instNatCastInt (d / 2))) % (d : ℤ) =
        t - (@Nat.cast ℤ instNatCastInt (d / 2)) := by
      rw [show t + (@Nat.cast ℤ instNatCastInt (d / 2)) =
          (t - (@Nat.cast ℤ instNatCastInt (d / 2))) + 1 * (d : ℤ) by linarith,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this, show k + 2 * (t - (@Nat.cast ℤ instNatCastInt (d / 2))) =
        (k + 2 * t) + (-1) * (d : ℤ) by linarith,
      m1_ediv_add_mul _ hdp (-1), show m1 (-1) = -1 by unfold m1; omega]; ring1

private lemma ffZ_sum_period {d c1 : ℕ} (hd : 0 < d) (hde : d % 2 = 0) (hc1o : c1 % 2 = 1)
    (k a0 : ℤ) : ∑ x ∈ Icc 1 d, ffZ d c1 k (a0 + (x : ℤ)) = 0 := by
  have hsplit : Icc 1 d = Icc 1 (d / 2) ∪ Icc (d / 2 + 1) d := icc_split (Nat.div_le_self d 2)
  rw [hsplit, sum_union (icc_disj _ _)]
  have h2 : ∑ x ∈ Icc (d / 2 + 1) d, ffZ d c1 k (a0 + (x : ℤ)) =
      ∑ x ∈ Icc 1 (d / 2), -ffZ d c1 k (a0 + (x : ℤ)) := by
    conv_lhs => arg 1; arg 2; rw [show d = d / 2 + d / 2 from
      ((Nat.two_mul (d / 2)).symm.trans (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hde))).symm]
    exact (sum_icc_shift (d / 2) (d / 2) (fun x => ffZ d c1 k (a0 + (x : ℤ)))).trans
      (sum_congr rfl fun x _ => by
        rw [Nat.cast_add, show a0 + ((d / 2 : ℕ) + (x : ℤ)) = a0 + x + (d / 2 : ℕ) by ring1,
          ffZ_anti hd hde hc1o])
  rw [h2, sum_neg_distrib, add_neg_cancel]

private lemma sum_ffZ_Icc {d c1 : ℕ} (hd : 0 < d) (hde : d % 2 = 0) (hc1o : c1 % 2 = 1)
    (k a0 : ℤ) (L : ℕ) :
    ∑ x ∈ Icc 1 L, ffZ d c1 k (a0 + (x : ℤ)) = partZ d c1 k a0 (a0 + (L : ℤ)) := by
  have hred : ∀ n : ℕ, ∑ x ∈ Icc 1 n, ffZ d c1 k (a0 + (x : ℤ)) =
      ∑ x ∈ Icc 1 (n % d), ffZ d c1 k (a0 + (x : ℤ)) := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hlt : n < d
      · rw [Nat.mod_eq_of_lt hlt]
      · have hsplit : Icc 1 n = Icc 1 (n - d) ∪ Icc (n - d + 1) n := icc_split (Nat.sub_le n d)
        rw [hsplit, sum_union (icc_disj _ _)]
        have hper : ∑ x ∈ Icc (n - d + 1) n, ffZ d c1 k (a0 + (x : ℤ)) =
            ∑ x ∈ Icc 1 d, ffZ d c1 k ((a0 + (@Nat.cast ℤ instNatCastInt (n - d))) + (x : ℤ)) :=
          sum_bij (fun x _ => x - (n - d))
            (fun x hx => by simp only [mem_Icc] at hx ⊢; omega)
            (fun x₁ h₁ x₂ h₂ _ => by simp only [mem_Icc] at h₁ h₂; omega)
            (fun x hx => ⟨x + (n - d), by simp only [mem_Icc] at hx ⊢; omega, by omega⟩)
            (fun x hx => by
              rw [mem_Icc] at hx; congr 1; omega)
        rw [hper, ffZ_sum_period hd hde hc1o, add_zero, ih (n - d) (by omega),
          Nat.mod_eq_sub_mod (show d ≤ n by omega)]
  unfold partZ; rw [add_sub_cancel_left, hred L]
  have : ((L : ℤ) % (d : ℤ)).toNat = L % d := by rw [← Int.natCast_emod]; rfl
  rw [this]

private lemma partZ_add {d c1 : ℕ} (hd : 0 < d) (hde : d % 2 = 0) (hc1o : c1 % 2 = 1)
    (k a0 a1 a2 : ℤ) :
    partZ d c1 k a0 a1 + partZ d c1 k a1 a2 = partZ d c1 k a0 a2 := by
  have hdp : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.2 hd
  let L1 := ((a1 - a0) % (d : ℤ)).toNat
  let L2 := ((a2 - a1) % (d : ℤ)).toNat
  have hL1 : (L1 : ℤ) = (a1 - a0) % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hdp))
  have hL2 : (L2 : ℤ) = (a2 - a1) % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hdp))
  have hper_ff : ∀ x q : ℤ, ffZ d c1 k (x + q * (d : ℤ)) = ffZ d c1 k x := fun x q => by
    unfold ffZ tauZ
    rw [show -(c1 : ℤ) * (x + q * (d : ℤ)) = -(c1 : ℤ) * x + (-(c1 : ℤ) * q) * (d : ℤ) by ring1,
      Int.add_mul_emod_self_right]
  have h2 : partZ d c1 k a1 a2 = ∑ x ∈ Icc (L1 + 1) (L1 + L2), ffZ d c1 k (a0 + (x : ℤ)) := by
    unfold partZ
    refine (sum_congr rfl fun x _ => ?_).trans
      (sum_icc_shift L1 L2 (fun y => ffZ d c1 k (a0 + (y : ℤ)))).symm
    have ⟨q, hq⟩ : (d : ℤ) ∣ a1 - (a0 + (L1 : ℤ)) := by
      rw [hL1]; exact ⟨(a1 - a0) / (d : ℤ), by linarith [Int.mul_ediv_add_emod (a1 - a0) (d : ℤ)]⟩
    rw [show a1 + (x : ℤ) =
        (a0 + (@Nat.cast ℤ instNatCastInt (L1 + x))) + q * (d : ℤ) by push_cast; linarith,
      hper_ff]
  have hlhs : partZ d c1 k a0 a1 + partZ d c1 k a1 a2 =
      ∑ x ∈ Icc 1 (L1 + L2), ffZ d c1 k (a0 + (x : ℤ)) := by
    rw [h2]; unfold partZ
    rw [← sum_union (icc_disj _ _), ← icc_split (Nat.le_add_right L1 L2)]
  rw [hlhs, sum_ffZ_Icc hd hde hc1o]
  unfold partZ
  have : ((a0 + (@Nat.cast ℤ instNatCastInt (L1 + L2)) - a0) % (d : ℤ)) = (a2 - a0) % (d : ℤ) := by
    rw [add_sub_cancel_left, Nat.cast_add, hL1, hL2, ← Int.add_emod,
      show a1 - a0 + (a2 - a1) = a2 - a0 by ring1]
  rw [this]

private lemma partZ_self (d c1 : ℕ) (k a : ℤ) : partZ d c1 k a a = 0 := by
  unfold partZ; rw [sub_self, Int.zero_emod]; rfl

private lemma partZ_neg {d c1 : ℕ} (hd : 0 < d) (hde : d % 2 = 0) (hc1o : c1 % 2 = 1)
    (k a0 a1 : ℤ) : partZ d c1 k a1 a0 = -partZ d c1 k a0 a1 := by
  linarith [partZ_add hd hde hc1o k a0 a1 a0, partZ_self d c1 k a0]

private lemma partZ_mod_eq (d c1 : ℕ) (k a0 a1 b0 b1 : ℤ)
    (h0 : a0 % (d : ℤ) = b0 % (d : ℤ)) (h1 : a1 % (d : ℤ) = b1 % (d : ℤ)) :
    partZ d c1 k a0 a1 = partZ d c1 k b0 b1 := by
  unfold partZ
  have hlen : (a1 - a0) % (d : ℤ) = (b1 - b0) % (d : ℤ) := by
    rw [Int.sub_emod, h0, h1, ← Int.sub_emod]
  rw [hlen]; refine sum_congr rfl fun x _ => ?_
  unfold ffZ tauZ; congr 3
  rw [Int.mul_emod, Int.add_emod a0, h0, ← Int.add_emod, ← Int.mul_emod]

private lemma partZ_step {c d c1 : ℕ} (hd : 0 < d) (hde : d % 2 = 0)
    (hcc1 : (c * c1) % d = 1) (k : ℕ) (_hk : 1 ≤ k) (a0 a1 : ℤ) :
    partZ d c1 (@Nat.cast ℤ instNatCastInt (k - 1)) a0 a1 - partZ d c1 (k : ℤ) a0 a1 =
      if k % 2 = 0 then
        m1 ((a0 - (c : ℤ) *
            (@Nat.cast ℤ instNatCastInt (k / 2))) / (@Nat.cast ℤ instNatCastInt (d / 2))) -
          m1 ((a1 - (c : ℤ) *
              (@Nat.cast ℤ instNatCastInt (k / 2))) / (@Nat.cast ℤ instNatCastInt (d / 2)))
      else 0 := by
  have hdp : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.2 hd
  have hd2p : (0 : ℤ) < (@Nat.cast ℤ instNatCastInt (d / 2)) := by omega
  have hd2 : 2 * (@Nat.cast ℤ instNatCastInt (d / 2)) = (d : ℤ) := ev_2div hde
  have hdiff_one : ∀ x : ℤ, ffZ d c1 (@Nat.cast ℤ instNatCastInt (k - 1)) x - ffZ d c1 (k : ℤ) x =
      if k % 2 = 0 then
        m1 ((x - 1 - (c : ℤ) *
            (@Nat.cast ℤ instNatCastInt (k / 2))) / (@Nat.cast ℤ instNatCastInt (d / 2))) -
          m1 ((x - (c : ℤ) *
              (@Nat.cast ℤ instNatCastInt (k / 2))) / (@Nat.cast ℤ instNatCastInt (d / 2)))
      else 0 := fun x => by
    unfold ffZ
    set t := tauZ d c1 x
    have hsum : (@Nat.cast ℤ instNatCastInt (k - 1)) + 2 * t = ((k : ℤ) + 2 * t) - 1 := by omega
    by_cases hke : k % 2 = 0
    · rw [if_pos hke]
      let m : ℤ := (@Nat.cast ℤ instNatCastInt (k / 2))
      have hk2 : (k : ℤ) = 2 * m := by omega
      have hdv_iff : (d : ℤ) ∣ (k : ℤ) + 2 * t ↔
          (@Nat.cast ℤ instNatCastInt (d / 2)) ∣ x - (c : ℤ) * m := by
        have h1 : (d : ℤ) ∣ (k : ℤ) + 2 * t ↔ (@Nat.cast ℤ instNatCastInt (d / 2)) ∣ m + t := by
          rw [hk2, ← hd2, show 2 * m + 2 * t = 2 * (m + t) by ring1]
          exact mul_dvd_mul_iff_left (by omega : (2 : ℤ) ≠ 0)
        rw [h1]
        have hcc1z : ∃ q : ℤ, (c : ℤ) * (c1 : ℤ) = 1 + q * (d : ℤ) := by
          have := (Nat.div_add_mod (c * c1) d).symm
          rw [hcc1] at this
          exact ⟨(@Nat.cast ℤ instNatCastInt (c * c1 / d)), by
            have hz : (c : ℤ) * (c1 : ℤ) =
                (d : ℤ) * (@Nat.cast ℤ instNatCastInt (c * c1 / d)) + 1 := by
              exact_mod_cast this
            linarith⟩
        rcases hcc1z with ⟨q1, hq1⟩
        have htz : ∃ q2 : ℤ, t = -(c1 : ℤ) * x + q2 * (d : ℤ) :=
          ⟨-((-(c1 : ℤ) * x) / (d : ℤ)), by
            dsimp only [t, tauZ]; linarith [Int.mul_ediv_add_emod (-(c1 : ℤ) * x) (d : ℤ)]⟩
        rcases htz with ⟨q2, hq2⟩
        constructor
        · rintro ⟨w, hw⟩
          refine ⟨(c : ℤ) * (2 * q2 - w) - 2 * q1 * x, ?_⟩
          linear_combination -(c : ℤ) * hw + (c : ℤ) * hq2 - x * hq1 +
            (q1 * x - (c : ℤ) * q2) * hd2
        · rintro ⟨w, hw⟩
          refine ⟨2 * q2 - (c1 : ℤ) * w - 2 * q1 * m, ?_⟩
          linear_combination hq2 - (c1 : ℤ) * hw - m * hq1 + (q1 * m - q2) * hd2
      by_cases hdv : (d : ℤ) ∣ (k : ℤ) + 2 * t
      · rcases hdv with ⟨q, hq⟩
        rcases hdv_iff.1 ⟨q, hq⟩ with ⟨w, hw⟩
        have hlhs : m1 (((@Nat.cast ℤ instNatCastInt (k - 1)) + 2 * t) / (d : ℤ)) - m1 (((k : ℤ) +
            2 * t) / (d : ℤ)) =
            -2 * m1 q := by
          rw [hsum, hq, Int.mul_ediv_cancel_left q (ne_of_gt hdp),
            show (d : ℤ) * q - 1 = ((d : ℤ) - 1) + (q - 1) * (d : ℤ) by ring1,
            Int.add_mul_ediv_right _ _ (ne_of_gt hdp),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add,
            show q - 1 = q + (-1) by ring1, m1_add, show m1 (-1) = -1 by unfold m1; omega]
          ring1
        have hrhs : m1 ((x - 1 - (c : ℤ) * m) / (@Nat.cast ℤ instNatCastInt (d / 2))) -
            m1 ((x - (c : ℤ) * m) / (@Nat.cast ℤ instNatCastInt (d / 2))) = -2 * m1 w := by
          rw [show x - 1 - (c : ℤ) * m = (x - (c : ℤ) * m) - 1 by ring1, hw,
            Int.mul_ediv_cancel_left w (ne_of_gt hd2p),
            show (@Nat.cast ℤ instNatCastInt (d / 2)) * w - 1 =
              ((@Nat.cast ℤ instNatCastInt (d / 2)) - 1) +
                  (w - 1) * (@Nat.cast ℤ instNatCastInt (d / 2)) by ring1,
            Int.add_mul_ediv_right _ _ (ne_of_gt hd2p),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add,
            show w - 1 = w + (-1) by ring1, m1_add, show m1 (-1) = -1 by unfold m1; omega]
          ring1
        have hqw : m1 q = m1 w := by
          have hkm : (k : ℤ) = 2 * m := by dsimp only [m]; omega
          have hq' : m + t = (@Nat.cast ℤ instNatCastInt (d / 2)) * q := by
            have : 2 * (m + t) = 2 * ((@Nat.cast ℤ instNatCastInt (d / 2)) * q) := by
              linear_combination hq - hkm - q * hd2
            omega
          have hcc1z : ∃ q1 : ℤ, (c : ℤ) * (c1 : ℤ) = 1 + q1 * (d : ℤ) := by
            have := (Nat.div_add_mod (c * c1) d).symm; rw [hcc1] at this
            exact ⟨(@Nat.cast ℤ instNatCastInt (c * c1 / d)), by
              have hz : (c : ℤ) * (c1 : ℤ) =
                  (d : ℤ) * (@Nat.cast ℤ instNatCastInt (c * c1 / d)) + 1 := by
                exact_mod_cast this
              linarith⟩
          rcases hcc1z with ⟨q1, hq1⟩
          have htz : ∃ q2 : ℤ, t = -(c1 : ℤ) * x + q2 * (d : ℤ) :=
            ⟨-((-(c1 : ℤ) * x) / (d : ℤ)), by
              dsimp only [t, tauZ]; linarith [Int.mul_ediv_add_emod (-(c1 : ℤ) * x) (d : ℤ)]⟩
          rcases htz with ⟨q2, hq2⟩
          have hrel : (@Nat.cast ℤ instNatCastInt (d / 2)) * (q + (c1 : ℤ) * w - 2 * q2 +
              2 * q1 * m) = 0 := by
            linear_combination -hq' + hq2 - (c1 : ℤ) * hw - m * hq1 + (q1 * m - q2) * hd2
          have hrel2 := (mul_eq_zero.1 hrel).resolve_left (ne_of_gt hd2p)
          have hc1o : (c1 : ℤ) % 2 = 1 := by
            have hd_e : (q1 * (d : ℤ)) % 2 = 0 := by
              rw [Int.mul_emod, show (d : ℤ) % 2 = 0 by omega, mul_zero, Int.zero_emod]
            have h1 := congrArg (· % 2) hq1
            rw [Int.add_emod, hd_e, add_zero] at h1
            by_contra hne
            have he0 : (c1 : ℤ) % 2 = 0 := by omega
            rw [Int.mul_emod, he0, mul_zero, Int.zero_emod] at h1; omega
          apply m1_eq_of_even
          have hcw : ((c1 : ℤ) * w) % 2 = w % 2 := by
            rw [Int.mul_emod, hc1o, one_mul, Int.emod_emod]
          have hq_eq : q = 2 * (q2 - q1 * m) - (c1 : ℤ) * w := by linarith
          have hsub : (q - w) % 2 = 0 := by
            rw [show q - w = -(c1 : ℤ) * w - w + 2 * (q2 - q1 * m) by linarith,
              Int.add_mul_emod_self_left, show -(c1 : ℤ) * w - w = -((c1 : ℤ) * w + w) by ring1]
            omega
          exact hsub
        rw [hlhs, hrhs, hqw]
      · have hnd2 : ¬(@Nat.cast ℤ instNatCastInt (d / 2)) ∣ x - (c : ℤ) * m :=
            fun h => hdv (hdv_iff.2 h)
        have hsame : ∀ (A D : ℤ), 0 < D → ¬D ∣ A → (A - 1) / D = A / D := fun A D hD hnd => by
          have hr0 : 0 < A % D := lt_of_le_of_ne (Int.emod_nonneg A (ne_of_gt hD))
            fun h => hnd (Int.dvd_of_emod_eq_zero h.symm)
          have hr1 : A % D < D := Int.emod_lt_of_pos A hD
          rw [show A - 1 = (A % D - 1) + (A / D) * D by linarith [Int.mul_ediv_add_emod A D],
            Int.add_mul_ediv_right _ _ (ne_of_gt hD),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
        rw [hsum, hsame _ _ hdp hdv, sub_self,
          show x - 1 - (c : ℤ) * m = (x - (c : ℤ) * m) - 1 by ring1,
          hsame _ _ hd2p hnd2, sub_self]
    · rw [if_neg hke]
      have hnd : ¬(d : ℤ) ∣ (k : ℤ) + 2 * t := fun ⟨q, hq⟩ => by
        have hd_e : ((d : ℤ) * q) % 2 = 0 := by
          rw [Int.mul_emod, show (d : ℤ) % 2 = 0 by omega, zero_mul, Int.zero_emod]
        omega
      have hr0 : 0 < ((k : ℤ) + 2 * t) % (d : ℤ) :=
        lt_of_le_of_ne (Int.emod_nonneg _ (ne_of_gt hdp))
          fun h => hnd (Int.dvd_of_emod_eq_zero h.symm)
      have hr1 : ((k : ℤ) + 2 * t) % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hdp
      rw [hsum, show (k : ℤ) + 2 * t - 1 = (((k : ℤ) + 2 * t) % (d : ℤ) - 1) +
          (((k : ℤ) + 2 * t) / (d : ℤ)) * (d : ℤ) by
          linarith [Int.mul_ediv_add_emod ((k : ℤ) + 2 * t) (d : ℤ)],
        Int.add_mul_ediv_right _ _ (ne_of_gt hdp),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add, sub_self]
  unfold partZ; rw [← sum_sub_distrib, sum_congr rfl (fun x _ => by exact hdiff_one (a0 + (x : ℤ)))]
  by_cases hke : k % 2 = 0
  · simp only [hke, ↓reduceIte]
    set L := ((a1 - a0) % (d : ℤ)).toNat
    have htele : ∀ n : ℕ, ∑ x ∈ Icc 1 n,
        (m1 ((a0 + (x : ℤ) - 1 -
            (c : ℤ) * (@Nat.cast ℤ instNatCastInt (k / 2))) / (@Nat.cast ℤ instNatCastInt (d / 2)))
                -
          m1 ((a0 + (x : ℤ) -
              (c : ℤ) * (@Nat.cast ℤ instNatCastInt (k / 2))) / (@Nat.cast ℤ instNatCastInt (d /
                  2)))) =
        m1 ((a0 - (c : ℤ) *
            (@Nat.cast ℤ instNatCastInt (k / 2))) / (@Nat.cast ℤ instNatCastInt (d / 2))) -
          m1 ((a0 + (n : ℤ) -
              (c : ℤ) * (@Nat.cast ℤ instNatCastInt (k / 2))) / (@Nat.cast ℤ instNatCastInt (d /
                  2))) := fun n => by
      induction n with
      | zero => simp only [Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty,
          Nat.cast_zero, add_zero, sub_self]
      | succ n ih =>
        rw [sum_Icc_succ_top (Nat.le_add_left 1 _), ih,
          show a0 + (@Nat.cast ℤ instNatCastInt (n + 1)) - 1 = a0 + (n : ℤ) by omega]; ring1
    rw [htele L]
    have hL : (L : ℤ) = (a1 - a0) % (d : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hdp))
    set q := (a1 - a0) / (d : ℤ)
    have ha1 : a1 - (c : ℤ) * (@Nat.cast ℤ instNatCastInt (k / 2)) =
        (a0 + (L : ℤ) - (c : ℤ) * (@Nat.cast ℤ instNatCastInt (k / 2))) +
            (2 * q) * (@Nat.cast ℤ instNatCastInt (d / 2)) := by
      rw [hL]; linear_combination -(Int.mul_ediv_add_emod (a1 - a0) (d : ℤ)) - q * hd2
    rw [ha1, m1_ediv_add_mul _ hd2p (2 * q), m1_even_of (2 * q) ⟨q, rfl⟩, mul_one]
  · simp only [hke, ↓reduceIte, sum_const_zero]

private lemma ffZ_top_eq {c d c1 : ℕ} (hc : 0 < c) (hd : 0 < d) (hco : c % 2 = 1)
    (hde : d % 2 = 0) (hcc1 : (c * c1) % d = 1) (y : ℤ) :
    ffZ d c1 ((@Nat.cast ℤ instNatCastInt (c - 1))) y =
      ffZ d c1 0 (y - (c : ℤ) * (@Nat.cast ℤ instNatCastInt ((c - 1) / 2))) := by
  have hdp : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.2 hd
  have hd2 : 2 * (@Nat.cast ℤ instNatCastInt (d / 2)) = (d : ℤ) := ev_2div hde
  let K : ℤ := (@Nat.cast ℤ instNatCastInt ((c - 1) / 2))
  have hc1_eq : (@Nat.cast ℤ instNatCastInt (c - 1)) = 2 * K := by omega
  have hq1 : ∃ q : ℤ, (c : ℤ) * (c1 : ℤ) = 1 + q * (d : ℤ) := by
    have := (Nat.div_add_mod (c * c1) d).symm; rw [hcc1] at this
    exact ⟨(@Nat.cast ℤ instNatCastInt (c * c1 / d)), by
      have hz : (c : ℤ) * (c1 : ℤ) = (d : ℤ) * (@Nat.cast ℤ instNatCastInt (c * c1 / d)) + 1 := by
        exact_mod_cast this
      linarith⟩
  rcases hq1 with ⟨q1, hq1⟩
  have htau : tauZ d c1 (y - (c : ℤ) * K) = (tauZ d c1 y + K) % (d : ℤ) := by
    unfold tauZ
    rw [show -(c1 : ℤ) * (y - (c : ℤ) * K) = -(c1 : ℤ) * y + K + (q1 * K) * (d : ℤ) by
        linear_combination K * hq1,
      Int.add_mul_emod_self_right, Int.emod_add_emod]
  unfold ffZ; rw [hc1_eq, zero_add, htau]
  set u := tauZ d c1 y + K
  set q := u / (d : ℤ)
  have hu : 2 * u = 2 * (u % (d : ℤ)) + (2 * q) * (d : ℤ) := by
    linear_combination -2 * Int.mul_ediv_add_emod u (d : ℤ)
  rw [show 2 * K + 2 * tauZ d c1 y = 2 * u by ring1, hu,
    m1_ediv_add_mul _ hdp (2 * q), m1_even (show (2 * q) % 2 = 0 by omega), mul_one]

private lemma partZ_top_eq {c d c1 : ℕ} (hc : 0 < c) (hd : 0 < d) (hco : c % 2 = 1)
    (hde : d % 2 = 0) (hcc1 : (c * c1) % d = 1) (a0 a1 : ℤ) :
    partZ d c1 ((@Nat.cast ℤ instNatCastInt (c - 1))) a0 a1 =
      partZ d c1 0 (a0 - (c : ℤ) * (@Nat.cast ℤ instNatCastInt ((c - 1) / 2)))
        (a1 - (c : ℤ) * (@Nat.cast ℤ instNatCastInt ((c - 1) / 2))) := by
  unfold partZ
  rw [show a1 - (c : ℤ) * (@Nat.cast ℤ instNatCastInt ((c - 1) / 2)) -
      (a0 - (c : ℤ) * (@Nat.cast ℤ instNatCastInt ((c - 1) / 2))) = a1 - a0 by ring1]
  refine sum_congr rfl fun x _ => ?_
  rw [ffZ_top_eq hc hd hco hde hcc1]; congr 1; ring1

private lemma bCut_even_m1 {p c d : ℕ} (hc : 0 < c) (hd : 0 < d) (hde : d % 2 = 0)
    (hpcd : c ^ 2 + 6 * c * d + d ^ 2 = p) (m : ℕ) :
    m1 ((bCut p c (2 * m) - (c : ℤ) * (m : ℤ)) / (@Nat.cast ℤ instNatCastInt (d / 2))) =
      m1 ((@Nat.cast ℤ instNatCastInt (2 * m * d / c))) := by
  have hbc : bCut p c (2 * m) = (@Nat.cast ℤ instNatCastInt (m * p / c)) := by
    unfold bCut; congr 1
    rw [show 2 * m * p = 2 * (m * p) by ring1]; exact Nat.mul_div_mul_left (m * p) c two_pos
  have hmp : m * p / c = m * c + 6 * m * d + m * d ^ 2 / c := by
    rw [← hpcd, show m * (c ^ 2 + 6 * c * d + d ^ 2) =
      m * d ^ 2 + (m * c + 6 * m * d) * c by ring1, Nat.add_mul_div_right _ _ hc, add_comm]
  have hd2_eq : d = 2 * (d / 2) := by omega
  have hdiv : (m * d ^ 2 / c) / (d / 2) = 2 * m * d / c := by
    rw [Nat.div_div_eq_div_mul, show m * d ^ 2 = (2 * m * d) * (d / 2) by
        calc m * d ^ 2 = m * d * (2 * (d / 2)) := by rw [← hd2_eq]; ring1
          _ = (2 * m * d) * (d / 2) := by ring1,
      Nat.mul_div_mul_right _ _ (by omega)]
  have hbc2 : ((@Nat.cast ℤ instNatCastInt (m * c + 6 * m * d +
      m * d ^ 2 / c)) - (c : ℤ) * (m : ℤ)) =
      (@Nat.cast ℤ instNatCastInt (m * d ^ 2 / c)) +
          (12 * (m : ℤ)) * (@Nat.cast ℤ instNatCastInt (d / 2)) := by
    have hd2z : (d : ℤ) = 2 * (@Nat.cast ℤ instNatCastInt (d / 2)) := by omega
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; rw [hd2z]; ring1
  rw [hbc, hmp, hbc2,
    m1_ediv_add_mul _ (show (0 : ℤ) < (@Nat.cast ℤ instNatCastInt (d / 2)) by omega) (12 * (m : ℤ)),
    m1_even_of (12 * (m : ℤ)) ⟨6 * (m : ℤ), by ring1⟩, mul_one,
    ← Int.natCast_ediv, hdiv]

/-- Total parity sum `pmZ p c d c1 (c - 1) ((p - 1) / 2) = 0`, implying `|R_+| = |R_-| = (p-1)/4`.
-/
private lemma m1_lattice_rec {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (hco : c % 2 = 1)
    (hde : d % 2 = 0) (hcop : Nat.Coprime c d) :
    -1 - ∑ y ∈ Icc 1 (d - 1), m1 ((y : ℤ) + (@Nat.cast ℤ instNatCastInt (c * y / d))) =
      2 * ∑ m ∈ Icc 1 ((c - 1) / 2), m1 ((@Nat.cast ℤ instNatCastInt (2 * m * d / c))) := by
  let K := (c - 1) / 2
  have hcK : c = 2 * K + 1 := by omega
  have hrect : (∑ x ∈ Icc 1 (c - 1), ∑ y ∈ Icc 1 (d - 1), m1 (x : ℤ) * m1 (y : ℤ)) = 0 := by
    simp_rw [← mul_sum, ← sum_mul, sum_m1_Icc]
    rw [m1_even (show (@Nat.cast ℤ instNatCastInt (c - 1)) % 2 = 0 by omega),
      sub_self, Int.zero_ediv, zero_mul]
  have htri : (∑ x ∈ Icc 1 (c - 1), ∑ y ∈ Icc 1 (d - 1), m1 (x : ℤ) * m1 (y : ℤ)) =
      (∑ x ∈ Icc 1 (c - 1), m1 (x : ℤ) * ∑ y ∈ Icc 1 (d * x / c), m1 (y : ℤ)) +
      (∑ y ∈ Icc 1 (d - 1), m1 (y : ℤ) * ∑ x ∈ Icc 1 (c * y / d), m1 (x : ℤ)) := by
    let R := Icc 1 (c - 1) ×ˢ Icc 1 (d - 1)
    have hp1 : R = (R.filter fun p => c * p.2 < d * p.1) ∪
        (R.filter fun p => d * p.1 < c * p.2) := by
      ext ⟨x, y⟩; simp only [R, mem_union, mem_filter, mem_product, mem_Icc]
      refine ⟨fun h => ?_, fun h => h.elim (·.1) (·.1)⟩
      have hne : c * y ≠ d * x := fun he =>
        absurd (Nat.le_of_dvd h.1.1 (hcop.dvd_of_dvd_mul_left ⟨y, he.symm⟩)) (by omega)
      omega
    have hsp0 : (∑ x ∈ Icc 1 (c - 1), ∑ y ∈ Icc 1 (d - 1), m1 (x : ℤ) * m1 (y : ℤ)) =
        ∑ p ∈ R, m1 (p.1 : ℤ) * m1 (p.2 : ℤ) := by rw [← sum_product']
    rw [hsp0, hp1, sum_union (disjoint_left.2 fun p h1 h2 => by
      simp only [mem_filter] at h1 h2; omega)]
    congr 1
    · simp_rw [mul_sum]; rw [sum_sigma']
      refine sum_bij (fun p _ => ⟨p.1, p.2⟩)
        (fun ⟨x, y⟩ hp => by
          simp only [R, mem_filter, mem_product, mem_Icc, mem_sigma] at hp ⊢
          exact ⟨hp.1.1, hp.1.2.1, (Nat.le_div_iff_mul_le hc).2 (by linarith)⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.1 h.2)
        (fun ⟨x, y⟩ hp => ⟨(x, y), by
          simp only [mem_sigma, mem_Icc, R, mem_filter, mem_product] at hp ⊢
          have hlt : c * y ≤ d * x := by
            have := (Nat.le_div_iff_mul_le hc).1 hp.2.2; linarith
          have hne : c * y ≠ d * x := fun he =>
            absurd (Nat.le_of_dvd hp.1.1 (hcop.dvd_of_dvd_mul_left ⟨y, he.symm⟩)) (by omega)
          have hyd : y < d := lt_of_mul_lt_mul_left (a := c)
            (lt_of_le_of_lt hlt (by
              rw [mul_comm c d]; exact Nat.mul_lt_mul_of_pos_left (by omega) hd))
            (Nat.zero_le c)
          exact ⟨⟨hp.1, hp.2.1, by omega⟩, by omega⟩, rfl⟩)
        (fun _ _ => rfl)
    · simp_rw [mul_sum]; rw [sum_sigma']
      refine sum_bij (fun p _ => ⟨p.2, p.1⟩)
        (fun ⟨x, y⟩ hp => by
          simp only [R, mem_filter, mem_product, mem_Icc, mem_sigma] at hp ⊢
          exact ⟨hp.1.2, hp.1.1.1, (Nat.le_div_iff_mul_le hd).2 (by linarith)⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.2 h.1)
        (fun ⟨y, x⟩ hp => ⟨(x, y), by
          simp only [mem_sigma, mem_Icc, R, mem_filter, mem_product] at hp ⊢
          have hle : d * x ≤ c * y := by
            have := (Nat.le_div_iff_mul_le hd).1 hp.2.2; linarith
          have hne : d * x ≠ c * y := fun he =>
            absurd (Nat.le_of_dvd hp.1.1 (hcop.symm.dvd_of_dvd_mul_left ⟨x, he.symm⟩)) (by omega)
          have hxc : x < c := lt_of_mul_lt_mul_left (a := d)
            (lt_of_le_of_lt hle (by
              rw [mul_comm d c]; exact Nat.mul_lt_mul_of_pos_left (by omega) hc))
            (Nat.zero_le d)
          exact ⟨⟨⟨hp.2.1, by omega⟩, hp.1⟩, by omega⟩, rfl⟩)
        (fun _ _ => mul_comm _ _)
  have h2tri : (∑ x ∈ Icc 1 (c - 1), m1 ((x : ℤ) + (@Nat.cast ℤ instNatCastInt (d * x / c)))) +
      (∑ y ∈ Icc 1 (d - 1), m1 ((y : ℤ) + (@Nat.cast ℤ instNatCastInt (c * y / d)))) = -1 := by
    rw [hrect] at htri
    have hmul2 := congrArg (2 * ·) htri.symm
    have hsimp : ∀ (A B : ℕ), 2 * (∑ u ∈ Icc 1 A, m1 (u : ℤ) * ∑ v ∈ Icc 1 (B * u / A),
        m1 (v : ℤ)) =
        (∑ u ∈ Icc 1 A, m1 ((u : ℤ) + (@Nat.cast ℤ instNatCastInt (B * u / A)))) - ∑ u ∈ Icc 1 A,
            m1 (u : ℤ) := by
      intro A B; rw [← sum_sub_distrib, mul_sum]; refine sum_congr rfl fun u _ => ?_
      rw [sum_m1_Icc, m1_add]
      have : 2 * ((m1 ((@Nat.cast ℤ instNatCastInt (B * u / A))) - 1) / 2) =
          m1 ((@Nat.cast ℤ instNatCastInt (B * u / A))) - 1 := by
        unfold m1; split_ifs <;> omega
      linear_combination m1 (u : ℤ) * this
    have hc' : ∀ x ∈ Icc 1 (c - 1),
        2 * (m1 (x : ℤ) * ∑ y ∈ Icc 1 (d * x / c), m1 (y : ℤ)) =
          m1 ((x : ℤ) + (@Nat.cast ℤ instNatCastInt (d * x / c))) - m1 (x : ℤ) := fun x _ => by
      rw [sum_m1_Icc, m1_add]
      have : 2 * ((m1 ((@Nat.cast ℤ instNatCastInt (d * x / c))) - 1) / 2) =
          m1 ((@Nat.cast ℤ instNatCastInt (d * x / c))) - 1 := by
        unfold m1; split_ifs <;> omega
      linear_combination m1 (x : ℤ) * this
    have hd' : ∀ y ∈ Icc 1 (d - 1),
        2 * (m1 (y : ℤ) * ∑ x ∈ Icc 1 (c * y / d), m1 (x : ℤ)) =
          m1 ((y : ℤ) + (@Nat.cast ℤ instNatCastInt (c * y / d))) - m1 (y : ℤ) := fun y _ => by
      rw [sum_m1_Icc, m1_add]
      have : 2 * ((m1 ((@Nat.cast ℤ instNatCastInt (c * y / d))) - 1) / 2) =
          m1 ((@Nat.cast ℤ instNatCastInt (c * y / d))) - 1 := by
        unfold m1; split_ifs <;> omega
      linear_combination m1 (y : ℤ) * this
    clear hsimp
    rw [mul_add, mul_sum, mul_sum, sum_congr rfl hc', sum_congr rfl hd',
      sum_sub_distrib, sum_sub_distrib, sum_m1_Icc (c - 1), sum_m1_Icc (d - 1),
      m1_even (show (@Nat.cast ℤ instNatCastInt (c - 1)) % 2 = 0 by omega),
      m1_odd (show (@Nat.cast ℤ instNatCastInt (d - 1)) % 2 = 1 by omega),
      show ((1 : ℤ) - 1) / 2 = 0 from rfl, show ((-1 : ℤ) - 1) / 2 = -1 from rfl] at hmul2
    linarith
  have hdx_pair : ∑ x ∈ Icc 1 (c - 1), m1 ((x : ℤ) + (@Nat.cast ℤ instNatCastInt (d * x / c))) =
      2 * ∑ m ∈ Icc 1 K, m1 ((@Nat.cast ℤ instNatCastInt (2 * m * d / c))) := by
    have hsp : Icc 1 (c - 1) =
        ((Icc 1 (c - 1)).filter fun x : ℕ => x % 2 = 0) ∪
          ((Icc 1 (c - 1)).filter fun x : ℕ => x % 2 = 1) := by
      ext x; simp only [mem_union, mem_filter, mem_Icc]; omega
    rw [hsp, sum_union (disjoint_left.2 fun x h1 h2 => by
      simp only [mem_filter] at h1 h2; omega), two_mul]
    have he1 : ∑ x ∈ (Icc 1 (c - 1)).filter (fun x => x % 2 = 0),
        m1 ((x : ℤ) + (@Nat.cast ℤ instNatCastInt (d * x / c))) =
        ∑ m ∈ Icc 1 K, m1 ((@Nat.cast ℤ instNatCastInt (2 * m * d / c))) :=
      sum_bij (fun x _ => x / 2)
        (fun x hx => by simp only [mem_filter, mem_Icc] at hx ⊢; omega)
        (fun x₁ h₁ x₂ h₂ _ => by simp only [mem_filter] at h₁ h₂; omega)
        (fun m hm => ⟨2 * m, by simp only [mem_filter, mem_Icc] at hm ⊢; omega, by omega⟩)
        (fun x hx => by
          simp only [mem_filter] at hx
          rw [m1_add, m1_even (by omega), one_mul, show 2 * (x / 2) * d = d * x by
            have : 2 * (x / 2) = x := by omega
            rw [this, mul_comm]])
    have he2 : ∑ x ∈ (Icc 1 (c - 1)).filter (fun x => x % 2 = 1),
        m1 ((x : ℤ) + (@Nat.cast ℤ instNatCastInt (d * x / c))) =
        ∑ x ∈ (Icc 1 (c - 1)).filter (fun x => x % 2 = 0),
          m1 ((x : ℤ) + (@Nat.cast ℤ instNatCastInt (d * x / c))) :=
      sum_bij (fun x _ => c - x)
        (fun x hx => by simp only [mem_filter, mem_Icc] at hx ⊢; omega)
        (fun x₁ h₁ x₂ h₂ _ => by simp only [mem_filter, mem_Icc] at h₁ h₂; omega)
        (fun x hx => ⟨c - x, by simp only [mem_filter, mem_Icc] at hx ⊢; omega,
          by simp only [mem_filter, mem_Icc] at hx; omega⟩)
        (fun x hx => by
          simp only [mem_filter, mem_Icc] at hx
          have hnd : ¬c ∣ d * x := fun h0 =>
            absurd (Nat.le_of_dvd hx.1.1 (hcop.dvd_of_dvd_mul_left h0)) (by omega)
          obtain ⟨hdiv, _⟩ := mul_sub_div_ndvd hd hc (by omega) hnd
          rw [hdiv]; exact m1_eq_of_even (by omega))
    rw [he2, he1]
  linarith

private lemma pmZ_total_zero {p c d c1 : ℕ} (hc : 0 < c) (hd : 0 < d) (hco : c % 2 = 1)
    (hde : d % 2 = 0) (hcop : Nat.Coprime c d) (hcc1 : (c * c1) % d = 1)
    (hpcd : c ^ 2 + 6 * c * d + d ^ 2 = p) :
    pmZ p c d c1 (c - 1) (@Nat.cast ℤ instNatCastInt ((p - 1) / 2)) = 0 := by
  have hc1o : c1 % 2 = 1 := by
    have := congrArg (· % 2) ((Nat.div_add_mod (c * c1) d).symm.trans (by rw [hcc1]))
    rw [Nat.mul_mod, hco, Nat.add_mod, Nat.mul_mod d, hde] at this; omega
  let K := (c - 1) / 2
  let d2 := d / 2
  have hd_eq : d = 2 * d2 := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hde)).symm
  have hd2p : 0 < d2 := Nat.pos_of_ne_zero fun z => ne_of_gt hd (by rw [hd_eq, z, mul_zero])
  have hcK : c = 2 * K + 1 := by omega
  let hz : ℤ := (@Nat.cast ℤ instNatCastInt ((p - 1) / 2))
  have hbc0 : bCut p c 0 = 0 := by unfold bCut; simp only [zero_mul, Nat.zero_div, Nat.cast_zero]
  have habel : ∀ n : ℕ,
      (∑ k ∈ range n, partZ d c1 (k : ℤ) (bCut p c k) (bCut p c (k + 1))) +
        partZ d c1 (n : ℤ) (bCut p c n) hz =
      partZ d c1 0 0 hz - ∑ k ∈ Icc 1 n,
        (partZ d c1 (@Nat.cast ℤ instNatCastInt (k - 1)) (bCut p c k) hz -
            partZ d c1 (k : ℤ) (bCut p c k) hz) := by
    intro n; induction n with
    | zero => simp only [range_zero, Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty,
        Nat.cast_zero, hbc0, zero_add, sub_zero]
    | succ n ih =>
      rw [sum_range_succ, sum_Icc_succ_top (Nat.le_add_left 1 _), Nat.add_sub_cancel]
      linarith [ih, partZ_add hd hde hc1o (n : ℤ) (bCut p c n) (bCut p c (n + 1)) hz]
  unfold pmZ; rw [habel (c - 1)]
  let M0 := c * K + K
  have hhz_eq : hz = (M0 : ℤ) + (@Nat.cast ℤ instNatCastInt (3 * c + d2)) * (d : ℤ) := by
    have : 2 * hz = (p : ℤ) - 1 := by
      have hpo : p % 2 = 1 := by
        have hc2 : (c ^ 2) % 2 = 1 := by rw [sq, Nat.mul_mod, hco]
        have hd2' : (d ^ 2) % 2 = 0 := by rw [sq, Nat.mul_mod, hde]
        have hcd' : (6 * c * d) % 2 = 0 := by
          rw [mul_assoc, Nat.mul_mod 6, Nat.mul_mod c, hde]; rfl
        omega
      dsimp only [hz]; omega
    have : (p : ℤ) - 1 = 2 * ((M0 : ℤ) + (@Nat.cast ℤ instNatCastInt (3 * c + d2)) * (d : ℤ)) := by
      rw [← hpcd]; dsimp only [M0]
      have h1 : (c : ℤ) = 2 * (K : ℤ) + 1 := by exact_mod_cast hcK
      have h2 : (d : ℤ) = 2 * (d2 : ℤ) := by exact_mod_cast hd_eq
      push_cast; rw [h1, h2]; ring1
    linarith
  have hstep_sum : ∑ k ∈ Icc 1 (c - 1),
      (partZ d c1 (@Nat.cast ℤ instNatCastInt (k - 1)) (bCut p c k) hz -
          partZ d c1 (k : ℤ) (bCut p c k) hz) =
      (∑ m ∈ Icc 1 K, m1 ((@Nat.cast ℤ instNatCastInt (2 * m * d / c)))) -
        ∑ r ∈ range K, m1 ((@Nat.cast ℤ instNatCastInt ((c * r + K) / d2))) := by
    have hcongr : ∀ k ∈ Icc 1 (c - 1),
        partZ d c1 (@Nat.cast ℤ instNatCastInt (k - 1)) (bCut p c k) hz -
            partZ d c1 (k : ℤ) (bCut p c k) hz =
        if k % 2 = 0 then
          m1 ((@Nat.cast ℤ instNatCastInt (k * d / c))) -
            m1 ((@Nat.cast ℤ instNatCastInt ((c * (K - k / 2) + K) / d2)))
        else 0 := fun k hk => by
      rw [mem_Icc] at hk
      rw [partZ_step hd hde hcc1 k hk.1]
      split_ifs with hke
      · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
        rw [Nat.mul_div_cancel_left m (by omega : 0 < 2), bCut_even_m1 hc hd hde hpcd m]
        congr 1
        have hmK : m ≤ K := by omega
        rw [hhz_eq, show (M0 : ℤ) + (@Nat.cast ℤ instNatCastInt (3 * c +
            d2)) * (d : ℤ) - (c : ℤ) * (m : ℤ) =
            (@Nat.cast ℤ instNatCastInt (c * (K - m) + K)) +
                (2 * (@Nat.cast ℤ instNatCastInt (3 * c + d2))) * (d2 : ℤ) by
            dsimp only [M0]; push_cast [hmK]
            have h2 : (d : ℤ) = 2 * (d2 : ℤ) := by exact_mod_cast hd_eq
            rw [h2]; ring1,
          m1_ediv_add_mul _ (by exact_mod_cast hd2p) _, m1_even_of (2 * _) ⟨_, rfl⟩, mul_one,
          ← Int.natCast_ediv]
      · rfl
    rw [sum_congr rfl hcongr, ← sum_filter]
    have hbij : ∑ k ∈ (Icc 1 (c - 1)).filter (fun k => k % 2 = 0),
        (m1 ((@Nat.cast ℤ instNatCastInt (k * d / c))) - m1 ((@Nat.cast ℤ instNatCastInt ((c * (K -
            k / 2) + K) / d2)))) =
        ∑ m ∈ Icc 1 K,
          (m1 ((@Nat.cast ℤ instNatCastInt (2 * m * d / c))) -
              m1 ((@Nat.cast ℤ instNatCastInt ((c * (K - m) + K) / d2)))) :=
      sum_bij (fun k _ => k / 2)
        (fun k hk => by simp only [mem_filter, mem_Icc] at hk ⊢; omega)
        (fun k₁ h₁ k₂ h₂ _ => by simp only [mem_filter] at h₁ h₂; omega)
        (fun m hm => ⟨2 * m, by simp only [mem_filter, mem_Icc] at hm ⊢; omega, by omega⟩)
        (fun k hk => by
          simp only [mem_filter] at hk
          rw [show 2 * (k / 2) = k by omega])
    rw [hbij, sum_sub_distrib]; congr 1
    exact sum_bij (fun m _ => K - m)
      (fun m hm => by simp only [mem_Icc, mem_range] at hm ⊢; omega)
      (fun m₁ h₁ m₂ h₂ _ => by simp only [mem_Icc] at h₁ h₂; omega)
      (fun r hr => ⟨K - r, by simp only [mem_Icc, mem_range] at hr ⊢; omega,
        by simp only [mem_range] at hr; omega⟩)
      (fun _ _ => rfl)
  -- Step 1: 2 * partZ d c1 0 0 hz = ∑_{y < d2} (m1((c*(K+y)+K)/d2) - m1((c*y)/d2))
  have ht1 : 2 * partZ d c1 0 0 hz =
      ∑ y ∈ range d2,
        (m1 ((@Nat.cast ℤ instNatCastInt ((c * (K + y) +
            K) / d2))) - m1 ((@Nat.cast ℤ instNatCastInt (c * y / d2)))) := by
    have hp0 : partZ d c1 0 0 hz = ∑ x ∈ Icc 1 M0, ffZ d c1 0 (x : ℤ) := by
      have := sum_ffZ_Icc (c1 := c1) hd hde hc1o 0 0 M0
      simp only [zero_add] at this; rw [this]
      exact partZ_mod_eq d c1 0 0 hz 0 (M0 : ℤ) rfl
        (by rw [hhz_eq, Int.add_mul_emod_self_right])
    have hcnt : ∀ y < d, ((Icc 1 M0).filter fun x : ℕ => tauZ d c1 (x : ℤ) = (y : ℤ)).card =
        (M0 + (c * y) % d) / d := fun y hy => by
      have hiff : ∀ x : ℕ, tauZ d c1 (x : ℤ) = (y : ℤ) ↔ (x + (c * y) % d) % d = 0 := fun x => by
        unfold tauZ
        have hq1 : (c * c1) % d = 1 := hcc1
        constructor <;> intro h
        · have hd1 : (d : ℤ) ∣ (c1 : ℤ) * (x : ℤ) + (y : ℤ) :=
            ⟨-((-(c1 : ℤ) * (x : ℤ)) / (d : ℤ)), by
              linarith [Int.mul_ediv_add_emod (-(c1 : ℤ) * (x : ℤ)) (d : ℤ)]⟩
          have hd2' : d ∣ x + c * y := by
            rw [← Int.ofNat_dvd]; push_cast
            rcases hd1 with ⟨w, hw⟩
            have hcz : (c : ℤ) * (c1 : ℤ) =
                (d : ℤ) * (@Nat.cast ℤ instNatCastInt (c * c1 / d)) + 1 := by
              exact_mod_cast (Nat.div_add_mod (c * c1) d).symm.trans (by rw [hq1])
            exact ⟨(c : ℤ) * w - (@Nat.cast ℤ instNatCastInt (c * c1 / d)) * (x : ℤ), by
              linear_combination (c : ℤ) * hw - (x : ℤ) * hcz⟩
          rw [← Nat.dvd_iff_mod_eq_zero]
          have hsum' : d * (c * y / d) + (x + c * y % d) = x + c * y := by
            linarith [Nat.div_add_mod (c * y) d]
          rcases hd2' with ⟨u, hu⟩; rw [← hsum'] at hu
          have hle' : c * y / d ≤ u := by
            by_contra hlt
            replace hlt := not_le.1 hlt
            have : d * (u + 1) ≤ d * (c * y / d) := Nat.mul_le_mul_left d (by omega)
            rw [mul_add, mul_one, ← hu] at this
            omega
          exact ⟨u - c * y / d, by rw [Nat.mul_sub_left_distrib, ← hu, Nat.add_sub_cancel_left]⟩
        · have hd1 : d ∣ x + c * y := by
            have := Nat.dvd_of_mod_eq_zero h
            exact ⟨(x + c * y % d) / d + c * y / d, by
              linarith [Nat.mul_div_cancel' this, Nat.div_add_mod (c * y) d]⟩
          have hd2' : (d : ℤ) ∣ -(c1 : ℤ) * (x : ℤ) - (y : ℤ) := by
            rcases hd1 with ⟨w, hw⟩
            have hxz : (x : ℤ) + (c : ℤ) * (y : ℤ) = (d : ℤ) * (w : ℤ) := by exact_mod_cast hw
            have hcz : (c : ℤ) * (c1 : ℤ) =
                (d : ℤ) * (@Nat.cast ℤ instNatCastInt (c * c1 / d)) + 1 := by
              exact_mod_cast (Nat.div_add_mod (c * c1) d).symm.trans (by rw [hq1])
            exact ⟨(@Nat.cast ℤ instNatCastInt (c * c1 / d)) * (y : ℤ) - (c1 : ℤ) * (w : ℤ), by
              linear_combination -(c1 : ℤ) * hxz + (y : ℤ) * hcz⟩
          rcases hd2' with ⟨w, hw⟩
          rw [show -(c1 : ℤ) * (x : ℤ) = (y : ℤ) + w * (d : ℤ) by linarith,
            Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hy)]
      simp_rw [hiff]
      set r := (c * y) % d
      have hr : r < d := Nat.mod_lt _ hd
      rw [show (M0 + r) / d = (Icc 1 ((M0 + r) / d)).card by rw [Nat.card_Icc, Nat.add_sub_cancel]]
      refine card_bij (fun x _ => (x + r) / d) ?_ ?_ ?_
      · intro x hx; simp only [mem_filter, mem_Icc] at hx
        have hpos : 0 < (x + r) / d := Nat.div_pos (by
          have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hx.2); omega) hd
        exact mem_Icc.2 ⟨hpos, Nat.div_le_div_right (by omega)⟩
      · intro x₁ h₁ x₂ h₂ he
        simp only [mem_filter] at h₁ h₂
        have e1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h₁.2)
        have e2 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h₂.2)
        rw [he] at e1; omega
      · intro q hq; rw [mem_Icc] at hq
        have hle : r < d * q := lt_of_lt_of_le hr (Nat.le_mul_of_pos_right d hq.1)
        have hhi : d * q ≤ M0 + r := by
          have h := (Nat.le_div_iff_mul_le hd).1 hq.2; rwa [mul_comm] at h
        exact ⟨d * q - r, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩,
          by rw [Nat.sub_add_cancel (le_of_lt hle), Nat.mul_mod_right]⟩,
          by rw [Nat.sub_add_cancel (le_of_lt hle), Nat.mul_div_cancel_left q hd]⟩
    have hgrp : ∑ x ∈ Icc 1 M0, ffZ d c1 0 (x : ℤ) =
        ∑ y ∈ range d,
            m1 (@Nat.cast ℤ instNatCastInt (y / d2)) * (@Nat.cast ℤ instNatCastInt ((M0 +
                (c * y) % d) / d)) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Icc 1 M0) (t := range d)
        (g := fun x => (tauZ d c1 (x : ℤ)).toNat)
        (fun x _ => mem_range.2 (by
          unfold tauZ
          have h0 := Int.emod_nonneg (-(c1 : ℤ) * (x : ℤ)) (by omega : (d : ℤ) ≠ 0)
          have h1 := Int.emod_lt_of_pos (-(c1 : ℤ) *
              (x : ℤ)) (by exact_mod_cast hd : (0 : ℤ) < (d : ℤ))
          omega))
        (f := fun x => ffZ d c1 0 (x : ℤ))
      rw [← hfib]; refine sum_congr rfl fun y hy => ?_
      rw [mem_range] at hy
      have hfeq : (Icc 1 M0).filter (fun x : ℕ => (tauZ d c1 (x : ℤ)).toNat = y) =
          (Icc 1 M0).filter (fun x : ℕ => tauZ d c1 (x : ℤ) = (y : ℤ)) :=
        filter_congr fun x _ => by
          have h0 : 0 ≤ tauZ d c1 (x : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.2 (ne_of_gt hd))
          omega
      have hval : ∀ x ∈ (Icc 1 M0).filter (fun x : ℕ => tauZ d c1 (x : ℤ) = (y : ℤ)),
          ffZ d c1 0 (x : ℤ) = m1 (@Nat.cast ℤ instNatCastInt (y / d2)) := fun x hx => by
        unfold ffZ; rw [(mem_filter.1 hx).2, zero_add, hd_eq]
        push_cast; rw [Int.mul_ediv_mul_of_pos _ _ (by omega), ← Int.natCast_ediv]
      rw [hfeq, sum_congr rfl hval, sum_const, hcnt y hy, nsmul_eq_mul, mul_comm]
    have hpair : ∑ y ∈ range d,
        m1 (@Nat.cast ℤ instNatCastInt (y / d2)) * (@Nat.cast ℤ instNatCastInt ((M0 +
            (c * y) % d) / d)) =
        ∑ y ∈ range d2, ((@Nat.cast ℤ instNatCastInt ((M0 + (c * y) % d) / d)) -
          (@Nat.cast ℤ instNatCastInt ((M0 + (c * (y + d2)) % d) / d))) := by
      have hd22 : d = d2 + d2 := by omega
      have hsp := sum_range_add (fun y => m1 (@Nat.cast ℤ instNatCastInt (y / d2)) *
        (@Nat.cast ℤ instNatCastInt ((M0 + (c * y) % d) / d))) d2 d2
      rw [← hd22] at hsp; rw [hsp, ← sum_add_distrib]
      refine sum_congr rfl fun y hy => ?_
      rw [mem_range] at hy
      have h1 : y / d2 = 0 := Nat.div_eq_of_lt hy
      have h2 : (d2 + y) / d2 = 1 := by
        rw [add_comm, Nat.add_div_right y hd2p, h1, zero_add]
      rw [h1, h2, Nat.cast_zero, Nat.cast_one, show m1 0 = 1 from rfl, show m1 1 = -1 from rfl,
        show d2 + y = y + d2 by omega]; ring1
    rw [hp0, hgrp, hpair, mul_sum]; refine sum_congr rfl fun y _ => ?_
    set q := c * y / d2; set r := c * y % d2
    have hr : r < d2 := Nat.mod_lt _ hd2p
    have hcy : c * y = d2 * q + r := (Nat.div_add_mod (c * y) d2).symm
    have hmod1 : (c * y) % d = r + d2 * (q % 2) := by
      have : c * y = (r + d2 * (q % 2)) + (q / 2) * d := by
        set qh := q / 2; set qr := q % 2; have hq2 : q = 2 * qh + qr :=
            (Nat.div_add_mod q 2).symm; rw [hcy, hd_eq, hq2]; ring1
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by
        rcases Nat.mod_two_eq_zero_or_one q with h0 | h0 <;> (rw [h0]; omega))]
    have hmod2 : (c * (y + d2)) % d = r + d2 * ((q + 1) % 2) := by
      have hco' : c = 2 * K + 1 := hcK
      have : c * (y + d2) = (r + d2 * ((q + 1) % 2)) + (K + (q + 1) / 2) * d := by
        set qh := (q + 1) / 2; set qr := (q + 1) % 2
        have hq2 : q + 1 = 2 * qh + qr := (Nat.div_add_mod (q + 1) 2).symm
        calc c * (y + d2) = d2 * (q + 1) + r + K * (2 * d2) := by
              rw [mul_add, hcy, hco']; ring1
          _ = (r + d2 * qr) + (K + qh) * (2 * d2) := by rw [hq2]; ring1
          _ = (r + d2 * ((q + 1) % 2)) + (K + (q + 1) / 2) * d := by rw [← hd_eq]
      rw [this, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by rcases Nat.mod_two_eq_zero_or_one (q +
            1) with h0 | h0 <;> (rw [h0]; omega))]
    have hdiffA : ∀ A : ℕ,
        2 * ((@Nat.cast ℤ instNatCastInt (A / d)) - (@Nat.cast ℤ instNatCastInt ((A + d2) / d))) =
        m1 ((@Nat.cast ℤ instNatCastInt (A / d2))) - 1 := fun A => by
      set u := A / d2
      have hA1 : A / d = u / 2 := by rw [hd_eq, mul_comm 2 d2, ← Nat.div_div_eq_div_mul]
      have hA2 : (A + d2) / d = (u + 1) / 2 := by
        rw [hd_eq, mul_comm 2 d2, ← Nat.div_div_eq_div_mul, Nat.add_div_right A hd2p]
      rw [hA1, hA2]; unfold m1
      rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
        [rw [if_pos (by omega)]; rw [if_neg (by omega)]] <;> omega
    have hadd_div : (c * (K + y) + K) / d2 = q + (M0 + r) / d2 := by
      rw [show c * (K + y) + K = M0 + c * y by dsimp only [M0]; ring1, hcy,
        show M0 + (d2 * q + r) = (M0 + r) + q * d2 by ring1,
        Nat.add_mul_div_right _ _ hd2p, add_comm]
    rw [hmod1, hmod2, hadd_div, Nat.cast_add, m1_add]
    rcases Nat.mod_two_eq_zero_or_one q with hqe | hqo
    · have hq1 : (q + 1) % 2 = 1 := by omega
      rw [hqe, hq1, mul_zero, add_zero, mul_one, ← add_assoc M0 r d2, hdiffA (M0 + r),
          m1_even (show (q : ℤ) % 2 = 0 by omega), one_mul]
    · have hq1 : (q + 1) % 2 = 0 := by omega
      rw [hqo, hq1, mul_one, mul_zero, add_zero]
      have hdA := hdiffA (M0 + r)
      rw [add_assoc M0 r d2] at hdA
      rw [m1_odd (show (q : ℤ) % 2 = 1 by omega)]; linarith
  -- Step 2: anti-periodicity collapses 2 * b_sum + ∑_{y<d2} g(K+y) = ∑_{y<d2} g(y)
  have hcollapse : ∀ n : ℕ,
      2 * (∑ r ∈ range n, m1 ((@Nat.cast ℤ instNatCastInt ((c * r + K) / d2)))) +
        (∑ y ∈ range d2, m1 ((@Nat.cast ℤ instNatCastInt ((c * (n + y) + K) / d2)))) =
      ∑ y ∈ range d2, m1 ((@Nat.cast ℤ instNatCastInt ((c * y + K) / d2))) := fun n => by
    induction n with
    | zero => simp only [range_zero, sum_empty, mul_zero, zero_add]
    | succ n ih =>
      have hshift : ∑ y ∈ range d2, m1 ((@Nat.cast ℤ instNatCastInt ((c * (n + 1 + y) + K) / d2))) =
          (∑ y ∈ range d2, m1 ((@Nat.cast ℤ instNatCastInt ((c * (n + y) + K) / d2)))) -
            m1 ((@Nat.cast ℤ instNatCastInt ((c * n + K) / d2))) +
            m1 ((@Nat.cast ℤ instNatCastInt ((c * (n + d2) + K) / d2))) := by
        have h1 := sum_range_succ (fun y =>
            m1 ((@Nat.cast ℤ instNatCastInt ((c * (n + y) + K) / d2)))) d2
        have h2 := sum_range_succ' (fun y =>
            m1 ((@Nat.cast ℤ instNatCastInt ((c * (n + y) + K) / d2)))) d2
        simp only [add_zero] at h2
        have h2' : (∑ y ∈ range d2,
            m1 ((@Nat.cast ℤ instNatCastInt ((c * (n + (y + 1)) + K) / d2)))) = ∑ y ∈ range d2,
                m1 ((@Nat.cast ℤ instNatCastInt ((c * (n + 1 + y) + K) / d2))) :=
                    sum_congr rfl fun y _ => by rw [show n + (y + 1) = n + 1 + y by omega]
        rw [h2'] at h2
        linarith
      have hanti : m1 ((@Nat.cast ℤ instNatCastInt ((c * (n + d2) + K) / d2))) =
          -m1 ((@Nat.cast ℤ instNatCastInt ((c * n + K) / d2))) := by
        rw [show c * (n + d2) + K = (c * n + K) + c * d2 by ring1,
          Nat.add_mul_div_right _ _ hd2p, Nat.cast_add, m1_add,
              m1_odd (show (c : ℤ) % 2 = 1 by omega)]; ring1
      rw [sum_range_succ, hshift, hanti]; linarith
  -- Step 3: ∑_{y<d2} (m1((c*y+K)/d2) - m1((c*y)/d2)) = -1 - ∑_{k=1}^{d-1} m1(k + (c*k)/d)
  have hevod : ∑ y ∈ range d2,
      (m1 ((@Nat.cast ℤ instNatCastInt ((c * y +
          K) / d2))) - m1 ((@Nat.cast ℤ instNatCastInt (c * y / d2)))) =
      -1 - ∑ k ∈ Icc 1 (d - 1), m1 ((k : ℤ) + (@Nat.cast ℤ instNatCastInt (c * k / d))) := by
    have hsplit : Icc 1 (d - 1) =
        ((Icc 1 (d - 1)).filter fun k : ℕ => k % 2 = 0) ∪
          ((Icc 1 (d - 1)).filter fun k : ℕ => k % 2 = 1) := by
      exact (mod2_part _).1
    rw [hsplit, sum_union (mod2_part _).2]
    have hev : -1 - ∑ k ∈ (Icc 1 (d - 1)).filter (fun k => k % 2 = 0),
        m1 ((k : ℤ) + (@Nat.cast ℤ instNatCastInt (c * k / d))) =
        -∑ y ∈ range d2, m1 ((@Nat.cast ℤ instNatCastInt (c * y / d2))) := by
      have hb : ∑ k ∈ (Icc 1 (d - 1)).filter (fun k => k % 2 = 0),
          m1 ((k : ℤ) + (@Nat.cast ℤ instNatCastInt (c * k / d))) =
          ∑ y ∈ Icc 1 (d2 - 1), m1 ((@Nat.cast ℤ instNatCastInt (c * y / d2))) :=
        by
          rw [hd_eq, sum_filter_ev d2 (fun k => m1 ((k : ℤ) + ((c * k / (2 * d2) : ℕ) : ℤ)))]
          exact sum_congr rfl fun y _ => by
            rw [show c * (2 * y) = 2 * (c * y) by ring1, Nat.mul_div_mul_left _ _ two_pos,
              m1_add, m1_2n y, one_mul]
      have hr0 : ∑ y ∈ range d2, m1 ((@Nat.cast ℤ instNatCastInt (c * y / d2))) =
          1 + ∑ y ∈ Icc 1 (d2 - 1), m1 ((@Nat.cast ℤ instNatCastInt (c * y / d2))) := by
        rcases d2 with _ | m
        · omega
        · rw [sum_range_succ']; simp only [mul_zero, Nat.zero_div, Nat.cast_zero]
          rw [show m1 0 = 1 from rfl, add_comm]; congr 1
          rw [Nat.add_sub_cancel, ← Finset.Ico_add_one_right_eq_Icc,
            Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m from Nat.add_sub_cancel m 1]
          exact sum_congr rfl fun _ _ => by rw [add_comm]
      rw [hb, hr0]; ring1
    have hod : -∑ k ∈ (Icc 1 (d - 1)).filter (fun k => k % 2 = 1),
        m1 ((k : ℤ) + (@Nat.cast ℤ instNatCastInt (c * k / d))) =
        ∑ y ∈ range d2, m1 ((@Nat.cast ℤ instNatCastInt ((c * y + K) / d2))) := by
      rw [← sum_neg_distrib]
      refine sum_bij (fun k _ => (d - 1 - k) / 2)
        (fun k hk => by simp only [mem_filter, mem_Icc, mem_range] at hk ⊢; omega)
        (fun k₁ h₁ k₂ h₂ _ => by simp only [mem_filter, mem_Icc] at h₁ h₂; omega)
        (fun y hy => ⟨d - 1 - 2 * y,
          by simp only [mem_range, mem_filter, mem_Icc] at hy ⊢; omega,
          by simp only [mem_range] at hy; omega⟩)
        (fun k hk => ?_)
      simp only [mem_filter, mem_Icc] at hk
      set y := (d - 1 - k) / 2
      have hky : k = d - 1 - 2 * y := by omega
      have hdiv2 : (c * y + K) / d2 = (2 * c * y + 2 * K) / d := by
        rw [hd_eq, show 2 * c * y + 2 * K = 2 * (c * y + K) by ring1,
          Nat.mul_div_mul_left _ _ two_pos]
      have hcomp : c * k / d = c - 1 - (2 * c * y + 2 * K) / d := by
        set A := 2 * c * y + 2 * K
        have hck : c * k + (A + 1) = c * d := by
          have : k + (2 * y + 1) = d := by omega
          calc c * k + (2 * c * y + 2 * K + 1) = c * (k + (2 * y + 1)) := by
                have hc' : 2 * K + 1 = c := by omega
                calc c * k + (2 * c * y + 2 * K + 1) = c * k + 2 * c * y + (2 * K + 1) := by ring1
                  _ = c * k + 2 * c * y + c := by rw [hc']
                  _ = c * (k + (2 * y + 1)) := by ring1
            _ = c * d := by rw [this]
        have hq := (Nat.div_add_mod A d).symm
        have hrm : A % d < d := Nat.mod_lt _ hd
        have hle : A / d ≤ c - 1 :=
            Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm d c]; omega))
        have he : c * k = (c - 1 - A / d) * d + (d - 1 - A % d) := by
          have hsub1 : (c - 1 - A / d + A / d + 1) * d = c * d := by
            rw [show c - 1 - A / d + A / d + 1 = c by omega]
          zify [hle, hc, hd, show A % d ≤ d - 1 by omega] at hck hq hsub1 ⊢; linarith
        rw [he, qmul_add_div hd (by omega)]
      rw [m1_add, m1_odd (by omega), hcomp, hdiv2]
      have hle : (2 * c * y + 2 * K) / d ≤ c - 1 :=
        Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul (by
          have h1 : k + (2 * y + 1) = d := by omega
          have h2 : 2 * K + 1 = c := by omega
          have h3 : c * k + (2 * c * y + 2 * K + 1) = d * c := by
            calc c * k + (2 * c * y + 2 * K + 1) = c * k + 2 * c * y + (2 * K + 1) := by ring1
              _ = c * (k + (2 * y + 1)) := by rw [h2]; ring1
              _ = d * c := by rw [h1, mul_comm]
          omega))
      have hm : m1 ((@Nat.cast ℤ instNatCastInt (c - 1 - (2 * c * y + 2 * K) / d))) =
          m1 ((@Nat.cast ℤ instNatCastInt ((2 * c * y + 2 * K) / d))) := m1_eq_of_even (by omega)
      rw [hm]; ring1
    rw [sum_sub_distrib]; linarith
  have hlat := m1_lattice_rec hc hd hco hde hcop
  rw [hstep_sum]
  have hcol := hcollapse K
  rw [sum_sub_distrib] at ht1 hevod
  linarith

private noncomputable def jumpZ (p c d c1 t0 : ℕ) : ℤ :=
  let j := t0 % (2 * c)
  let ast := (d - (t0 / (2 * c)) % d) % d
  let a : ℤ := (@Nat.cast ℤ instNatCastInt ((c ^ 2 * ast) % d))
  (if 1 ≤ j ∧ j ≤ c then sjaZ p c d c1 (j - 1) a else 0) -
    (if j ≤ c - 1 then sjaZ p c d c1 j a else 0)

private noncomputable def vL (p c d c1 t : ℕ) : ℤ :=
  jumpZ p c d c1 t - jumpZ p c d c1 (2 * c * d - t)

private lemma sigTilde_ck_sub {c d k : ℕ} (hd : 0 < d) (hco : c % 2 = 1)
    (hk1 : 1 ≤ k) (hk2 : k < d) (hnd_t : ¬d ∣ c * k)
    (hnd_cd : ∀ a, 1 ≤ a → a < d → ¬d ∣ c * a) :
    sigTilde c d (c * k) - sigTilde c d k =
      m1 (k : ℤ) * (m1 ((@Nat.cast ℤ instNatCastInt (c ^ 2 * k / d))) -
        m1 ((@Nat.cast ℤ instNatCastInt (c * k / d)))) := by
  have hsk : sigTilde c d k = m1 ((k : ℤ) + (@Nat.cast ℤ instNatCastInt (c * k / d))) := by
    unfold sigTilde; dsimp only; rw [Nat.mod_eq_of_lt (lt_two_mul_of_lt hk2), if_pos ⟨hk1, hk2⟩]
  set r := (c * k) % (2 * d); set q := (c * k) / (2 * d)
  have hck : c * k = r + 2 * d * q := by
    have h0 := Nat.div_add_mod (c * k) (2 * d); dsimp only [r, q]; omega
  have hr_lt : r < 2 * d := Nat.mod_lt _ (two_pos_mul hd)
  have hr_ne : r ≠ 0 ∧ r ≠ d :=
    ⟨fun h0 => hnd_t ⟨2 * q, by rw [hck, h0]; ring1⟩,
     fun hd' => hnd_t ⟨2 * q + 1, by rw [hck, hd']; ring1⟩⟩
  have hr_par : m1 (r : ℤ) = m1 (k : ℤ) := by
    apply m1_eq_of_even
    have h1 := congrArg (· % 2) hck; rw [Nat.mul_mod, hco, one_mul, Nat.mod_mod, mul_assoc,
        Nat.add_mul_mod_self_left] at h1; omega
  rw [hsk, m1_add]; unfold sigTilde; dsimp only
  by_cases hr1 : r < d
  · have hq2 : c * k / d = 2 * q := by
      rw [hck, show r + 2 * d * q = r + (2 * q) * d by ring1,
        Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr1, zero_add]
    have hc2k : c ^ 2 * k / d = c * r / d + 2 * c * q := by
      rw [show c ^ 2 * k = c * (c * k) by ring1, hck,
        show c * (r + 2 * d * q) = c * r + (2 * c * q) * d by ring1,
        Nat.add_mul_div_right _ _ hd]
    rw [if_pos ⟨by omega, hr1⟩, m1_add, hr_par, hq2, hc2k, Nat.cast_add, m1_add,
      m1_even_of (@Nat.cast ℤ instNatCastInt (2 * c * q)) ⟨(c : ℤ) * (q : ℤ), by push_cast; ring1⟩,
      m1_2n (q)]; ring1
  · set rp := 2 * d - r
    have hrp : 1 ≤ rp ∧ rp < d := ⟨by omega, by omega⟩
    have hq2 : c * k / d = 2 * q + 1 := by
      rw [hck, show r + 2 * d * q = (r - d) + (2 * q + 1) * d by
          zify [show d ≤ r by omega]; ring1,
        Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), zero_add]
    have hc2k : m1 (@Nat.cast ℤ instNatCastInt (c ^ 2 * k / d)) =
        -m1 (@Nat.cast ℤ instNatCastInt (c * rp / d)) := by
      have h1 : (c : ℤ) ^ 2 * (k : ℤ) =
          -(c : ℤ) * (rp : ℤ) + (2 * (c : ℤ) * ((q : ℤ) + 1)) * (d : ℤ) := by
        have hckr : c * k + rp = 2 * d * (q + 1) := by
          dsimp only [rp]; zify [le_of_lt hr_lt] at hck ⊢; linarith
        have hz : (c : ℤ) * (k : ℤ) + (rp : ℤ) = 2 * (d : ℤ) * ((q : ℤ) + 1) := by
          exact_mod_cast hckr
        linear_combination (c : ℤ) * hz
      rw [Int.natCast_ediv, show (@Nat.cast ℤ instNatCastInt (c ^ 2 * k)) =
          (c : ℤ) ^ 2 * (k : ℤ) by push_cast; rfl, h1,
        m1_ediv_add_mul _ (Int.natCast_pos.2 hd) _,
        m1_even_of (2 * (c : ℤ) * ((q : ℤ) + 1)) ⟨(c : ℤ) * ((q : ℤ) + 1), by ring1⟩, mul_one,
        show -(c : ℤ) * (rp : ℤ) = -((c : ℤ) * (rp : ℤ)) by ring1,
        m1_ediv_neg (Int.natCast_pos.2 hd) (by exact_mod_cast hnd_cd rp hrp.1 hrp.2),
        ← Int.natCast_mul, ← Int.natCast_ediv]
    have hrp_par : m1 (rp : ℤ) = m1 (k : ℤ) := by
      rw [← hr_par]; exact m1_eq_of_even (by omega)
    rw [if_neg (by omega), if_pos ⟨by omega, hr_lt⟩, m1_add, hrp_par, hq2, hc2k,
      m1_2n1 q]
    ring1

private lemma vL_setup {p c d c2 : ℕ} (hd : 0 < d) (hco : c % 2 = 1) (hde : d % 2 = 0)
    (hcc2 : (c * c2) % (2 * d) = 1) (hpcd : c ^ 2 + 6 * c * d + d ^ 2 = p) :
    (c * (c2 % d)) % d = 1 ∧ c2 % 2 = 1 ∧ (c2 % d) % 2 = 1 ∧
      (@Nat.cast ℤ instNatCastInt ((p - 1) / 2)) =
        (@Nat.cast ℤ instNatCastInt (c * (c / 2) + c / 2)) +
        (@Nat.cast ℤ instNatCastInt (3 * c + d / 2)) * (d : ℤ) := by
  let c1 := c2 % d
  have hcc1 : (c * c1) % d = 1 := by
    have : (c * c2) % d = 1 % d := by
      have := congrArg (· % d) ((Nat.div_add_mod (c * c2) (2 * d)).symm.trans (by rw [hcc2]))
      rw [show 2 * d * (c * c2 / (2 * d)) + 1 = 1 + (2 * (c * c2 / (2 * d))) * d by ring1,
        Nat.add_mul_mod_self_right] at this
      exact this
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, this, Nat.mod_eq_of_lt (ev_one_lt hd hde)]
  have hc2o : c2 % 2 = 1 := by
    have := congrArg (· % 2) ((Nat.div_add_mod (c * c2) (2 * d)).symm.trans (by rw [hcc2]))
    rw [Nat.mul_mod, hco, show (2 * d * (c * c2 / (2 * d)) + 1) % 2 = 1 by rw [mul_assoc,
        Nat.mul_add_mod]] at this
    omega
  have hc1o : c1 % 2 = 1 := by
    dsimp only [c1]; have := Nat.div_add_mod c2 d
    have : (d * (c2 / d)) % 2 = 0 := by rw [Nat.mul_mod, hde]; omega
    omega
  have hdp : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.2 hd
  let d2 := d / 2
  have hd_eq : d = 2 * d2 := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hde)).symm
  let K := c / 2
  have hcK : c = 2 * K + 1 := by rw [← hco]; exact (Nat.div_add_mod c 2).symm
  let hz : ℤ := (@Nat.cast ℤ instNatCastInt ((p - 1) / 2))
  have hhz_eq : hz =
      (@Nat.cast ℤ instNatCastInt (c * K + K)) + (@Nat.cast ℤ instNatCastInt (3 * c +
          d2)) * (d : ℤ) := by
    have hp1 : 2 * ((p - 1) / 2) + 1 = p := by
      have : (c ^ 2 + 6 * c * d + d ^ 2) % 2 = 1 := by
        rw [hcK, hd_eq, show (2 * K + 1) ^ 2 + 6 * (2 * K + 1) * (2 * d2) + (2 * d2) ^ 2 =
          1 + 2 * (2 * K ^ 2 + 2 * K + 6 * (2 * K + 1) * d2 + 2 * d2 ^ 2) by ring1,
          Nat.add_mul_mod_self_left]
      omega
    have : (p : ℤ) - 1 =
        2 * ((@Nat.cast ℤ instNatCastInt (c * K + K)) + (@Nat.cast ℤ instNatCastInt (3 * c +
            d2)) * (d : ℤ)) := by
      rw [← hpcd]; push_cast
      have h1 : (c : ℤ) = 2 * (K : ℤ) + 1 := by exact_mod_cast hcK
      have h2 : (d : ℤ) = 2 * (d2 : ℤ) := by exact_mod_cast hd_eq
      rw [h1, h2]; ring1
    have hpz : (c : ℤ) ^ 2 + 6 * (c : ℤ) * (d : ℤ) + (d : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hpcd
    have hc' : (c : ℤ) = 2 * (K : ℤ) + 1 := by omega
    have hd' : (d : ℤ) = 2 * (d2 : ℤ) := by omega
    have h2 : 2 * hz = (p : ℤ) - 1 := by
      have hpo : p % 2 = 1 := by
        have hc2 : (c ^ 2) % 2 = 1 := by rw [sq, Nat.mul_mod, hco]
        have hd2' : (d ^ 2) % 2 = 0 := by rw [sq, Nat.mul_mod, hde]
        have hcd' : (6 * c * d) % 2 = 0 := by
          rw [mul_assoc, Nat.mul_mod 6, Nat.mul_mod c, hde]; rfl
        omega
      dsimp only [hz]; omega
    push_cast
    have ep1 : (p : ℤ) - 1 =
        4 * (K : ℤ) ^ 2 + 4 * (K : ℤ) + 12 * (c : ℤ) * (d2 : ℤ) + 4 * (d2 : ℤ) ^ 2 := by
      rw [← hpz, hc', hd']; ring1
    have ep2 : (c : ℤ) * (K : ℤ) = 2 * (K : ℤ) ^ 2 + (K : ℤ) := by rw [hc']; ring1
    have ep3 : (3 * (c : ℤ) + (d2 : ℤ)) * (d : ℤ) =
        6 * (c : ℤ) * (d2 : ℤ) + 2 * (d2 : ℤ) ^ 2 := by rw [hd']; ring1
    linarith
  exact ⟨hcc1, hc2o, hc1o, hhz_eq⟩

private lemma vL_big_sum {c d c2 k : ℕ} (hc : 0 < c) (hd : 0 < d) (_hco : c % 2 = 1)
    (_hde : d % 2 = 0) (hc2o : c2 % 2 = 1) (hcop : Nat.Coprime c d) {q2 : ℤ}
    (hq2 : (c : ℤ) * (c2 : ℤ) = 1 + q2 * (2 * (d : ℤ))) (hk1 : 1 ≤ k) (hk2 : k < d) :
    let M := c ^ 2 * k
    ∑ u ∈ Icc 1 (2 * M), m1 (((c : ℤ) * (k : ℤ) - (c2 : ℤ) * (u : ℤ)) / (d : ℤ)) =
      m1 (@Nat.cast ℤ instNatCastInt (M / d)) - m1 (@Nat.cast ℤ instNatCastInt (c * k / d)) := by
  intro M
  have hdp : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.2 hd
  have hMpos : 0 < M := Nat.mul_pos (pow_pos hc 2) hk1
  have hnd_cd : ∀ r : ℕ, 1 ≤ r → r < d → ¬d ∣ c * r := fun r hr1 hr2 h0 =>
    absurd (Nat.le_of_dvd hr1 (hcop.symm.dvd_of_dvd_mul_left h0)) (by omega)
  let g (u : ℕ) : ℤ := m1 (((c : ℤ) * (k : ℤ) - (c2 : ℤ) * (u : ℤ)) / (d : ℤ))
  have hgv : ∀ u : ℕ, g u = m1 ((-(c2 : ℤ) * ((u : ℤ) - (M : ℤ))) / (d : ℤ)) := fun u => by
    dsimp only [g, M]
    rw [show (c : ℤ) * (k : ℤ) - (c2 : ℤ) * (u : ℤ) =
        -(c2 : ℤ) * ((u : ℤ) - (@Nat.cast ℤ instNatCastInt (c ^ 2 * k))) +
          (-((c : ℤ) * (k : ℤ) * q2) * 2) * (d : ℤ) by
        push_cast; linear_combination -(c : ℤ) * (k : ℤ) * hq2,
      m1_ediv_add_mul _ hdp _,
      m1_even_of (-((c : ℤ) * (k : ℤ) * q2) * 2) ⟨-((c : ℤ) * (k : ℤ) * q2), by ring1⟩,
      mul_one]
  have hsp : ∑ u ∈ Icc 1 (2 * M), g u =
      (∑ v ∈ Icc 1 (M - 1), (g (M + v) + g (M - v))) + g M + g (2 * M) := by
    have h1 : Icc 1 (2 * M) =
        Icc 1 (M - 1) ∪ Icc (M + 1) (2 * M - 1) ∪ ({M, 2 * M} : Finset ℕ) := by
      ext u; simp only [mem_union, mem_Icc, mem_insert, mem_singleton]; omega
    rw [h1, sum_union (disjoint_left.2 fun u a b => by
        simp only [mem_union, mem_Icc, mem_insert, mem_singleton] at a b; omega),
      sum_union (disjoint_left.2 fun _ a b => by simp only [mem_Icc] at a b; omega),
      sum_pair (by omega), sum_add_distrib]
    have ha : ∑ u ∈ Icc 1 (M - 1), g u = ∑ v ∈ Icc 1 (M - 1), g (M - v) :=
      (sum_icc_sub M _).symm
    have hb : ∑ u ∈ Icc (M + 1) (2 * M - 1), g u = ∑ v ∈ Icc 1 (M - 1), g (M + v) :=
      (by rw [show 2 * M - 1 = M + (M - 1) by omega]; exact sum_icc_shift M (M - 1) _)
    rw [ha, hb]; ring1
  have hpair_v : ∀ v ∈ Icc 1 (M - 1),
      g (M + v) + g (M - v) =
          if d ∣ v then 2 * m1 ((@Nat.cast ℤ instNatCastInt (v / d))) else 0 := by
    intro v hv; rw [mem_Icc] at hv
    rw [hgv (M + v), hgv (M - v),
      show (@Nat.cast ℤ instNatCastInt (M + v)) - (M : ℤ) = (v : ℤ) by omega,
      show (@Nat.cast ℤ instNatCastInt (M - v)) - (M : ℤ) = -(v : ℤ) by omega,
      show -(c2 : ℤ) * -(v : ℤ) = (c2 : ℤ) * (v : ℤ) by ring1,
      show -(c2 : ℤ) * (v : ℤ) = -((c2 : ℤ) * (v : ℤ)) by ring1]
    by_cases hdv : d ∣ v
    · rcases hdv with ⟨m, rfl⟩
      rw [if_pos (dvd_mul_right d m), Nat.mul_div_cancel_left m hd,
        show (c2 : ℤ) * (@Nat.cast ℤ instNatCastInt (d * m)) =
            ((c2 : ℤ) * (m : ℤ)) * (d : ℤ) by push_cast; ring1,
        Int.mul_ediv_cancel _ (ne_of_gt hdp),
        show -(((c2 : ℤ) * (m : ℤ)) * (d : ℤ)) = (-((c2 : ℤ) * (m : ℤ))) * (d : ℤ) by ring1,
        Int.mul_ediv_cancel _ (ne_of_gt hdp), m1_neg]
      have : m1 ((c2 : ℤ) * (m : ℤ)) = m1 (m : ℤ) := by
        unfold m1; rw [Int.mul_emod, show (c2 : ℤ) % 2 = 1 by omega, one_mul, Int.emod_emod]
      rw [this]; ring1
    · rw [if_neg hdv]
      have hcop2 : Nat.Coprime c2 d := Nat.coprime_of_dvd' fun q _ h1 h2 => by
        rcases h1 with ⟨u1, rfl⟩; rcases h2 with ⟨u2, rfl⟩
        have hw : (1 : ℤ) = (q : ℤ) * ((c : ℤ) * (u1 : ℤ) - 2 * q2 * (u2 : ℤ)) := by
          push_cast at hq2; linear_combination -hq2
        have ha := congrArg Int.natAbs hw
        rw [Int.natAbs_mul, Int.natAbs_natCast] at ha
        exact ⟨((c : ℤ) * (u1 : ℤ) - 2 * q2 * (u2 : ℤ)).natAbs, ha⟩
      have hnd2 : ¬(d : ℤ) ∣ (c2 : ℤ) * (v : ℤ) := by
        exact_mod_cast fun h0 => hdv (hcop2.symm.dvd_of_dvd_mul_left h0)
      rw [m1_ediv_neg hdp hnd2, neg_add_cancel]
  have hsum_d : ∑ v ∈ Icc 1 (M - 1),
      (if d ∣ v then 2 * m1 ((@Nat.cast ℤ instNatCastInt (v / d))) else 0) =
      m1 ((@Nat.cast ℤ instNatCastInt (M / d))) - 1 := by
    have hndM : ¬d ∣ M := fun h0 =>
      hnd_cd k hk1 hk2 (dvd_mul_of_dvd_right ((hcop.pow_left 2).symm.dvd_of_dvd_mul_left h0) c)
    have hMd : (M - 1) / d = M / d := by
      have hr0 : 0 < M % d := Nat.pos_of_ne_zero fun h => hndM (Nat.dvd_of_mod_eq_zero h)
      rw [show M - 1 = (M % d - 1) + (M / d) * d by
        have := Nat.div_add_mod M d; rw [mul_comm] at this; omega,
        Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by have := Nat.mod_lt M hd; omega),
        zero_add]
    rw [← sum_filter]
    have hb : ∑ v ∈ (Icc 1 (M - 1)).filter (fun v =>
        d ∣ v), 2 * m1 ((@Nat.cast ℤ instNatCastInt (v / d))) =
        ∑ m ∈ Icc 1 ((M - 1) / d), 2 * m1 (m : ℤ) :=
      sum_bij (fun v _ => v / d)
        (fun v hv => by
          simp only [mem_filter, mem_Icc] at hv ⊢
          exact ⟨Nat.div_pos (Nat.le_of_dvd hv.1.1 hv.2) hd, Nat.div_le_div_right hv.1.2⟩)
        (fun v₁ h₁ v₂ h₂ he => by
          simp only [mem_filter] at h₁ h₂
          have e1 := Nat.mul_div_cancel' h₁.2; have e2 := Nat.mul_div_cancel' h₂.2
          rw [he] at e1; omega)
        (fun m hm => ⟨d * m, mem_filter.2 ⟨mem_Icc.2 ⟨by
            exact Nat.mul_pos hd (mem_Icc.1 hm).1,
            by have := (Nat.le_div_iff_mul_le hd).1 (mem_Icc.1 hm).2; linarith⟩,
          dvd_mul_right d m⟩, Nat.mul_div_cancel_left m hd⟩)
        (fun _ _ => rfl)
    rw [hb, hMd, ← mul_sum, sum_m1_Icc]
    unfold m1; split_ifs <;> omega
  have hgM : g M = 1 := by rw [hgv M, sub_self, mul_zero, Int.zero_ediv]; rfl
  have hg2M : g (2 * M) = -m1 ((@Nat.cast ℤ instNatCastInt (c * k / d))) := by
    dsimp only [g, M]
    rw [show (c : ℤ) * (k : ℤ) - (c2 : ℤ) * (@Nat.cast ℤ instNatCastInt (2 * (c ^ 2 * k))) =
        -((c : ℤ) * (k : ℤ)) + (-2 * (c : ℤ) * (k : ℤ) * q2 * 2) * (d : ℤ) by
        push_cast; linear_combination -2 * (c : ℤ) * (k : ℤ) * hq2,
      m1_ediv_add_mul _ hdp _,
      m1_even_of (-2 * (c : ℤ) * (k : ℤ) * q2 * 2) ⟨-2 * (c : ℤ) * (k : ℤ) * q2, by ring1⟩,
      mul_one,
      m1_ediv_neg hdp (by exact_mod_cast hnd_cd k hk1 hk2),
      ← Int.natCast_mul, ← Int.natCast_ediv]
  rw [hsp, sum_congr rfl hpair_v, hsum_d, hgM, hg2M]; ring1

private lemma pmZ_step {p c d c1 : ℕ} (hd : 0 < d) (hde : d % 2 = 0) (hc1o : c1 % 2 = 1)
    {k : ℕ} (hk : 1 ≤ k) (x : ℤ) :
    pmZ p c d c1 (k - 1) x - pmZ p c d c1 k x =
      partZ d c1 (@Nat.cast ℤ instNatCastInt (k - 1)) (bCut p c k) x -
        partZ d c1 (k : ℤ) (bCut p c k) x := by
  rcases k with _ | k'
  · cases hk
  · unfold pmZ; rw [Nat.add_sub_cancel, sum_range_succ]
    linarith [partZ_add hd hde hc1o (k' : ℤ) (bCut p c k') (bCut p c (k' + 1)) x]

private lemma cop_ndvd_mul {a b r : ℕ} (hcop : Nat.Coprime a b) (hr1 : 1 ≤ r) (hr2 : r < b) :
    ¬b ∣ a * r := fun h0 => not_le_of_gt hr2 (Nat.le_of_dvd hr1 (hcop.symm.dvd_of_dvd_mul_left h0))

private lemma vL_eq_vR_dvd {p c d c2 : ℕ} (hc : 0 < c) (hd : 0 < d) (hco : c % 2 = 1)
    (hde : d % 2 = 0) (hcop : Nat.Coprime c d) (hcc2 : (c * c2) % (2 * d) = 1)
    (hpcd : c ^ 2 + 6 * c * d + d ^ 2 = p) {t : ℕ} (ht1 : 1 ≤ t) (htM : t < c * d)
    (hct : c ∣ t) :
    vL p c d (c2 % d) t = vR c d t := by
  let c1 := c2 % d
  obtain ⟨hcc1, hc2o, hc1o, hhz_eq0⟩ := vL_setup hd hco hde hcc2 hpcd
  have hdp : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.2 hd
  let d2 := d / 2
  have hd_eq : d = 2 * d2 := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hde)).symm
  have hd2p : 0 < d2 := Nat.pos_of_ne_zero fun z => ne_of_gt hd (by rw [hd_eq, z, mul_zero])
  let K := c / 2
  have hcK : c = 2 * K + 1 := by
    have := Nat.div_add_mod c 2; rw [hco] at this; exact this.symm
  let hz : ℤ := @Nat.cast ℤ instNatCastInt ((p - 1) / 2)
  have hhz_eq : (@Nat.cast ℤ instNatCastInt ((p - 1) / 2)) =
      (@Nat.cast ℤ instNatCastInt (c * K + K)) +
      (@Nat.cast ℤ instNatCastInt (3 * c + d2)) * (d : ℤ) := hhz_eq0
  have hpm_tot : pmZ p c d c1 (c - 1) hz = 0 := pmZ_total_zero hc hd hco hde hcop hcc1 hpcd
  have hpm_step : ∀ (k : ℕ), 1 ≤ k → ∀ x : ℤ,
      pmZ p c d c1 (k - 1) x - pmZ p c d c1 k x =
        partZ d c1 (@Nat.cast ℤ instNatCastInt (k - 1)) (bCut p c k) x -
          partZ d c1 (k : ℤ) (bCut p c k) x := fun _ hk x => pmZ_step hd hde hc1o hk x
  have hnd_cd : ∀ r, 1 ≤ r → r < d → ¬d ∣ c * r := fun _ => cop_ndvd_mul hcop
  have hnd_dc : ∀ r, 1 ≤ r → r < c → ¬c ∣ d * r := fun _ => cop_ndvd_mul hcop.symm
  -- Helper: jumpZ for 1 ≤ j ≤ c - 1
  rcases hct with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at ht1; cases ht1
  have hk2 : k < d := lt_of_mul_lt_mul_left htM (Nat.zero_le c)
  have hnd_t : ¬d ∣ c * k := hnd_cd k hk1 hk2
  have hvr : vR c d (c * k) = sigTilde c d (c * k) - sigTilde c d k := by
    unfold vR
    have hsd0 : sigTilde d c (c * k) = 0 := by
      unfold sigTilde; dsimp only
      rcases Nat.mod_two_eq_zero_or_one k with hke | hko
      · have : (c * k) % (2 * c) = 0 := by
          rw [show c * k = 2 * c * (k / 2) by set u := k / 2; rw [show k = 2 * u by omega]; ring1,
            Nat.mul_mod_right]
        rw [this, if_neg (by omega), if_neg (by omega)]
      · have : (c * k) % (2 * c) = c := by
          have hk' : k = 2 * (k / 2) + 1 := by omega
          conv_lhs => rw [hk']
          rw [show c * (2 * (k / 2) + 1) = c + (k / 2) * (2 * c) by ring1,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, if_neg (by omega), if_neg (by omega)]
    rw [hsd0, add_zero, if_pos (dvd_mul_right c k), Nat.mul_div_cancel_left k hc,
      if_neg hnd_t, sub_zero]
  have hvr_closed := sigTilde_ck_sub hd hco hk1 hk2 hnd_t hnd_cd
  -- Evaluate sum_{u=1}^{2*c^2*k} m1((c*k - c2*u) / d) = m1((c^2*k)/d) - m1((c*k)/d)
  let M := c ^ 2 * k
  have hMpos : 0 < M := Nat.mul_pos (pow_pos hc 2) hk1
  have hcc2z : ∃ q2 : ℤ, (c : ℤ) * (c2 : ℤ) = 1 + q2 * (2 * (d : ℤ)) := by
    have := (Nat.div_add_mod (c * c2) (2 * d)).symm; rw [hcc2] at this
    exact ⟨(@Nat.cast ℤ instNatCastInt (c * c2 / (2 * d))), by
      have hz : (c : ℤ) * (c2 : ℤ) =
          2 * (d : ℤ) * (@Nat.cast ℤ instNatCastInt (c * c2 / (2 * d))) + 1 := by
        exact_mod_cast this
      linarith⟩
  rcases hcc2z with ⟨q2, hq2⟩
  have hbig_sum : ∑ u ∈ Icc 1 (2 * M), m1 (((c : ℤ) * (k : ℤ) - (c2 : ℤ) * (u : ℤ)) / (d : ℤ)) =
      m1 (@Nat.cast ℤ instNatCastInt (M / d)) - m1 (@Nat.cast ℤ instNatCastInt (c * k / d)) :=
    vL_big_sum hc hd hco hde hc2o hcop hq2 hk1 hk2
  -- Relate ffZ 0 (a0 + x) to m1((c*k - c2*u) / d)
  have hff0_m1 : ∀ y A : ℤ, (2 * (d : ℤ)) ∣ (-2 * (c2 : ℤ) * y - A) →
      ffZ d c1 0 y = m1 (A / (d : ℤ)) := fun y A ⟨w, hw⟩ => by
    unfold ffZ tauZ; rw [zero_add]
    have hcm : (-(c1 : ℤ) * y) % (d : ℤ) = (-(c2 : ℤ) * y) % (d : ℤ) := by
      dsimp only [c1]; rw [Int.natCast_emod, Int.mul_emod (-((c2 : ℤ) % (d : ℤ))) y]
      have : (-(c2 : ℤ)) % (d : ℤ) = (-((c2 : ℤ) % (d : ℤ))) % (d : ℤ) := by
        conv_lhs => rw [← Int.mul_ediv_add_emod (c2 : ℤ) (d : ℤ)]
        rw [show -((d : ℤ) * ((c2 : ℤ) / (d : ℤ)) + (c2 : ℤ) % (d : ℤ)) =
          -((c2 : ℤ) % (d : ℤ)) + (-((c2 : ℤ) / (d : ℤ))) * (d : ℤ) by ring1,
          Int.add_mul_emod_self_right]
      rw [← this, ← Int.mul_emod]
    set q := (-(c2 : ℤ) * y) / (d : ℤ)
    have heq : 2 * ((-(c2 : ℤ) * y) % (d : ℤ)) = A + (2 * (w - q)) * (d : ℤ) := by
      have hed := Int.mul_ediv_add_emod (-(c2 : ℤ) * y) (d : ℤ)
      dsimp only [q] at *; linear_combination 2 * hed + hw
    rw [hcm, heq, m1_ediv_add_mul _ hdp _, m1_even_of (2 * (w - q)) ⟨w - q, rfl⟩, mul_one]
  have hodd_sub1 : ∀ A : ℤ, A % 2 = 1 → (A - 1) / (d : ℤ) = A / (d : ℤ) := fun A hA => by
    have hnd : ¬(d : ℤ) ∣ A := fun ⟨u, hu⟩ => by
      have hde' : (d : ℤ) % 2 = 0 := by exact_mod_cast hde
      have := congrArg (· % 2) hu; rw [Int.mul_emod, hde', zero_mul] at this; omega
    have hr0 : 0 < A % (d : ℤ) := lt_of_le_of_ne (Int.emod_nonneg A (ne_of_gt hdp))
      fun h => hnd (Int.dvd_of_emod_eq_zero h.symm)
    have hr1 := Int.emod_lt_of_pos A hdp
    rw [show A - 1 = (A % (d : ℤ) - 1) + (A / (d : ℤ)) * (d : ℤ) by
        linarith [Int.mul_ediv_add_emod A (d : ℤ)],
      Int.add_mul_ediv_right _ _ (ne_of_gt hdp),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  have hsplit_2M : ∀ (a0 b0 : ℤ),
      (∀ x : ℕ, ffZ d c1 0 (a0 + (x : ℤ)) =
        m1 (((c : ℤ) * (k : ℤ) - (c2 : ℤ) * (2 * (x : ℤ))) / (d : ℤ))) →
      (∀ x : ℕ, ffZ d c1 0 (b0 + (x : ℤ)) =
        m1 (((c : ℤ) * (k : ℤ) - (c2 : ℤ) * (2 * (x : ℤ) - 1)) / (d : ℤ))) →
      partZ d c1 0 a0 (a0 + (M : ℤ)) + partZ d c1 0 b0 (b0 + (M : ℤ)) =
        ∑ u ∈ Icc 1 (2 * M), m1 (((c : ℤ) * (k : ℤ) - (c2 : ℤ) * (u : ℤ)) / (d : ℤ)) := by
    intro a0 b0 ha hb
    rw [← sum_ffZ_Icc hd hde hc1o 0 a0 M, ← sum_ffZ_Icc hd hde hc1o 0 b0 M,
      sum_congr rfl fun x _ => ha x, sum_congr rfl fun x _ => hb x]
    have hsp : Icc 1 (2 * M) =
        ((Icc 1 (2 * M)).filter fun u : ℕ => u % 2 = 0) ∪
          ((Icc 1 (2 * M)).filter fun u : ℕ => u % 2 = 1) := by
      exact (mod2_part _).1
    rw [hsp, sum_union (mod2_part _).2]
    congr 1
    · exact sum_bij (fun x _ => 2 * x)
        (fun x hx => by simp only [mem_Icc, mem_filter] at hx ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun u hu => ⟨u / 2, by simp only [mem_filter, mem_Icc] at hu ⊢; omega,
          by simp only [mem_filter] at hu; omega⟩)
        (fun _ _ => by push_cast; rfl)
    · exact sum_bij (fun x _ => 2 * x - 1)
        (fun x hx => by simp only [mem_Icc, mem_filter] at hx ⊢; omega)
        (fun x₁ h₁ x₂ h₂ _ => by simp only [mem_Icc] at h₁ h₂; omega)
        (fun u hu => ⟨(u + 1) / 2, by simp only [mem_filter, mem_Icc] at hu ⊢; omega,
          by simp only [mem_filter] at hu; omega⟩)
        (fun x hx => by
          have := (mem_Icc.1 hx).1; rw [Nat.cast_sub (by omega)]; push_cast; rfl)
  have hsja0 : ∀ x : ℤ, sjaZ p c d c1 0 x =
      partZ d c1 0 0 x - partZ d c1 0 (K : ℤ) ((K : ℤ) - x) := fun x => by
    unfold sjaZ; rw [Nat.sub_zero]; unfold pmZ
    have h0 : bCut p c 0 = 0 := by unfold bCut; simp only [zero_mul, Nat.zero_div, Nat.cast_zero]
    simp only [range_zero, sum_empty, zero_add, h0]
    have h1 : (∑ i ∈ range (c - 1), partZ d c1 (i : ℤ) (bCut p c i) (bCut p c (i + 1))) +
        partZ d c1 ((@Nat.cast ℤ instNatCastInt (c - 1))) (bCut p c (c - 1)) (hz - x) =
        partZ d c1 ((@Nat.cast ℤ instNatCastInt (c - 1))) hz (hz - x) := by
      unfold pmZ at hpm_tot
      linarith [hpm_tot,
        partZ_add hd hde hc1o ((@Nat.cast ℤ instNatCastInt (c - 1))) (bCut p c (c - 1)) hz (hz - x)]
    rw [h1, partZ_top_eq hc hd hco hde hcc1]; congr 1
    have hKc : (c - 1) / 2 = K := by omega
    rw [hKc]
    refine partZ_mod_eq d c1 0 _ _ _ _ ?_ ?_
    · dsimp only [hz]; rw [hhz_eq]
      have he : (@Nat.cast ℤ instNatCastInt (c * K + K)) +
          (@Nat.cast ℤ instNatCastInt (3 * c + d2)) * (d : ℤ) - (c : ℤ) * (K : ℤ) =
          (K : ℤ) + (@Nat.cast ℤ instNatCastInt (3 * c + d2)) * (d : ℤ) := by
        push_cast; ring1
      rw [he, Int.add_mul_emod_self_right]
    · dsimp only [hz]; rw [hhz_eq]
      have he : (@Nat.cast ℤ instNatCastInt (c * K + K)) +
          (@Nat.cast ℤ instNatCastInt (3 * c + d2)) * (d : ℤ) - x - (c : ℤ) * (K : ℤ) =
          ((K : ℤ) - x) + (@Nat.cast ℤ instNatCastInt (3 * c + d2)) * (d : ℤ) := by
        push_cast; ring1
      rw [he, Int.add_mul_emod_self_right]
  have hsjac : ∀ x : ℤ, sjaZ p c d c1 (c - 1) x = -sjaZ p c d c1 0 (hz - x) := fun x => by
    unfold sjaZ; rw [Nat.sub_self (c - 1), Nat.sub_zero,
      show hz - (hz - x) = x by ring1]; ring1
  rw [hvr, hvr_closed, ← hbig_sum]; unfold vL
  rcases Nat.mod_two_eq_zero_or_one k with hke | hko
  · set s := k / 2
    have hks : k = 2 * s := by omega
    have hs1 : 1 ≤ s ∧ s < d := ⟨by omega, by omega⟩
    have hj1 : jumpZ p c d c1 (c * k) = -sjaZ p c d c1 0 (-(c : ℤ) ^ 2 * (s : ℤ)) := by
      unfold jumpZ; dsimp only
      have hm : (c * k) % (2 * c) = 0 := by
        rw [hks, show c * (2 * s) = 2 * c * s by ring1, Nat.mul_mod_right]
      have hdv : c * k / (2 * c) = s := by
        rw [hks, show c * (2 * s) = 2 * c * s by ring1, Nat.mul_div_cancel_left _ (by omega)]
      rw [hm, hdv, if_neg (by omega), if_pos (by omega), zero_sub, Nat.mod_eq_of_lt hs1.2,
        Nat.mod_eq_of_lt (show d - s < d by omega)]; congr 1
      rw [hsja0, hsja0]
      have hmod : (@Nat.cast ℤ instNatCastInt ((c ^ 2 * (d - s)) % d)) % (d : ℤ) =
          (-(c : ℤ) ^ 2 * (s : ℤ)) % (d : ℤ) := by
        rw [Int.natCast_emod, Int.emod_emod_of_dvd _ (dvd_refl _),
          show (@Nat.cast ℤ instNatCastInt (c ^ 2 * (d - s))) =
              -(c : ℤ) ^ 2 * (s : ℤ) + (c : ℤ) ^ 2 * (d : ℤ) by
            push_cast [le_of_lt hs1.2]; ring1,
          Int.add_mul_emod_self_right]
      exact congrArg₂ Sub.sub (partZ_mod_eq d c1 0 0 _ 0 _ rfl hmod)
        (partZ_mod_eq d c1 0 (K : ℤ) _ (K : ℤ) _ rfl
          (by rw [Int.sub_emod, hmod, ← Int.sub_emod]))
    have hj2 : jumpZ p c d c1 (2 * c * d - c * k) = -sjaZ p c d c1 0 ((c : ℤ) ^ 2 * (s : ℤ)) := by
      unfold jumpZ; dsimp only
      have heq : 2 * c * d - c * k = 2 * c * (d - s) := by
        rw [hks, show c * (2 * s) = 2 * c * s by ring1, ← Nat.mul_sub_left_distrib]
      rw [heq, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega),
        if_neg (by omega), if_pos (by omega), zero_sub,
        Nat.mod_eq_of_lt (show d - s < d by omega), show d - (d - s) = s by omega,
        Nat.mod_eq_of_lt hs1.2]; congr 1
      rw [hsja0, hsja0]
      have hmod : (@Nat.cast ℤ instNatCastInt ((c ^ 2 * s) % d)) % (d : ℤ) =
          ((c : ℤ) ^ 2 * (s : ℤ)) % (d : ℤ) := by
        rw [Int.natCast_emod, Int.emod_emod_of_dvd _ (dvd_refl _)]; push_cast; rfl
      exact congrArg₂ Sub.sub (partZ_mod_eq d c1 0 0 _ 0 _ rfl hmod)
        (partZ_mod_eq d c1 0 (K : ℤ) _ (K : ℤ) _ rfl
          (by rw [Int.sub_emod, hmod, ← Int.sub_emod]))
    rw [hj1, hj2, m1_even (by omega), one_mul, hsja0, hsja0]
    have hcomb : -((partZ d c1 0 0 (-(c : ℤ) ^ 2 * (s : ℤ)) -
          partZ d c1 0 (K : ℤ) ((K : ℤ) - -(c : ℤ) ^ 2 * (s : ℤ)))) -
        -((partZ d c1 0 0 ((c : ℤ) ^ 2 * (s : ℤ)) -
          partZ d c1 0 (K : ℤ) ((K : ℤ) - (c : ℤ) ^ 2 * (s : ℤ)))) =
        partZ d c1 0 (-(c : ℤ) ^ 2 * (s : ℤ)) (-(c : ℤ) ^ 2 * (s : ℤ) + (M : ℤ)) +
          partZ d c1 0 ((K : ℤ) - (c : ℤ) ^ 2 * (s : ℤ))
            ((K : ℤ) - (c : ℤ) ^ 2 * (s : ℤ) + (M : ℤ)) := by
      have hM2 : (M : ℤ) = 2 * ((c : ℤ) ^ 2 * (s : ℤ)) := by
        dsimp only [M]; rw [hks]; push_cast; ring1
      have h1 := partZ_add (c1 := c1) hd hde hc1o 0 0 (-(c : ℤ) ^ 2 * (s : ℤ))
        ((c : ℤ) ^ 2 * (s : ℤ))
      have h2 := partZ_add (c1 := c1) hd hde hc1o 0 (K : ℤ) ((K : ℤ) - (c : ℤ) ^ 2 * (s : ℤ))
        ((K : ℤ) + (c : ℤ) ^ 2 * (s : ℤ))
      rw [show -(c : ℤ) ^ 2 * (s : ℤ) + (M : ℤ) = (c : ℤ) ^ 2 * (s : ℤ) by linarith,
        show (K : ℤ) - (c : ℤ) ^ 2 * (s : ℤ) + (M : ℤ) = (K : ℤ) + (c : ℤ) ^ 2 * (s : ℤ) by
          linarith,
        show (K : ℤ) - -(c : ℤ) ^ 2 * (s : ℤ) = (K : ℤ) + (c : ℤ) ^ 2 * (s : ℤ) by ring1]
      linarith
    rw [hcomb]; refine hsplit_2M _ _ (fun x => hff0_m1 _ _ ?_) (fun x => ?_)
    · exact ⟨(c : ℤ) * (k : ℤ) * q2, by
        have : (k : ℤ) = 2 * (s : ℤ) := by omega
        linear_combination (c : ℤ) * (k : ℤ) * hq2 - (c : ℤ) * (c2 : ℤ) * (c : ℤ) * this⟩
    · rw [← hodd_sub1 ((c : ℤ) * (k : ℤ) - (c2 : ℤ) * (2 * (x : ℤ) - 1)) (by
        have hk0 : (k : ℤ) % 2 = 0 := by omega
        have hc21 : (c2 : ℤ) % 2 = 1 := by omega
        have : ((c : ℤ) * (k : ℤ)) % 2 = 0 := by rw [Int.mul_emod, hk0, mul_zero]; rfl
        have : ((c2 : ℤ) * (2 * (x : ℤ) - 1)) % 2 = 1 := by
          rw [Int.mul_emod, hc21, one_mul, Int.emod_emod]; omega
        omega)]
      refine hff0_m1 _ _ ⟨((c : ℤ) * (k : ℤ) - 1) * q2, ?_⟩
      have hk' : (k : ℤ) = 2 * (s : ℤ) := by omega
      have hc' : (c : ℤ) = 2 * (K : ℤ) + 1 := by exact_mod_cast hcK
      linear_combination ((c : ℤ) * (k : ℤ) - 1) * hq2 - (c : ℤ) ^ 2 * (c2 : ℤ) * hk' +
        (c2 : ℤ) * hc'
  · set s := k / 2
    have hks : k = 2 * s + 1 := by omega
    have hs_lt : s < d := by omega
    have hj1 : jumpZ p c d c1 (c * k) = sjaZ p c d c1 (c - 1) (-(c : ℤ) ^ 2 * (s : ℤ)) := by
      unfold jumpZ; dsimp only
      have heq : c * k = c + s * (2 * c) := by rw [hks]; ring1
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
        Nat.add_mul_div_right _ _ (two_pos_mul hc), Nat.div_eq_of_lt (by omega), zero_add,
        if_pos ⟨hc, le_refl c⟩, if_neg (by omega), sub_zero, Nat.mod_eq_of_lt hs_lt]
      rw [hsjac, hsjac, hsja0, hsja0]
      have hmod : (@Nat.cast ℤ instNatCastInt ((c ^ 2 * ((d - s) % d)) % d)) % (d : ℤ) =
          (-(c : ℤ) ^ 2 * (s : ℤ)) % (d : ℤ) := by
        rw [Int.natCast_emod, Int.emod_emod_of_dvd _ (dvd_refl _)]
        by_cases hs0 : s = 0
        · rw [hs0]; simp only [Nat.sub_zero, Nat.mod_self, mul_zero, Nat.cast_zero, Int.zero_emod]
        · rw [Nat.mod_eq_of_lt (by omega),
            show (@Nat.cast ℤ instNatCastInt (c ^ 2 * (d - s))) =
              -(c : ℤ) ^ 2 * (s : ℤ) + (c : ℤ) ^ 2 * (d : ℤ) by
              push_cast [le_of_lt hs_lt]; ring1,
            Int.add_mul_emod_self_right]
      have hm1 : (hz - (@Nat.cast ℤ instNatCastInt ((c ^ 2 * ((d - s) % d)) % d))) % (d : ℤ) =
          (hz - -(c : ℤ) ^ 2 * (s : ℤ)) % (d : ℤ) := by
        rw [Int.sub_emod, hmod, ← Int.sub_emod]
      exact congrArg Neg.neg (congrArg₂ Sub.sub (partZ_mod_eq d c1 0 0 _ 0 _ rfl hm1)
        (partZ_mod_eq d c1 0 (K : ℤ) _ (K : ℤ) _ rfl
          (by rw [Int.sub_emod, hm1, ← Int.sub_emod])))
    have hj2 : jumpZ p c d c1 (2 * c * d - c * k) =
        sjaZ p c d c1 (c - 1) ((c : ℤ) ^ 2 * (@Nat.cast ℤ instNatCastInt (s + 1))) := by
      unfold jumpZ; dsimp only
      have hs1_le : s + 1 ≤ d := by omega
      have heq : 2 * c * d - c * k = c + (d - (s + 1)) * (2 * c) := by
        have : c * k + (c + (d - (s + 1)) * (2 * c)) = 2 * c * d := by
          rw [hks]; zify [hs1_le]; ring1
        omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
        Nat.add_mul_div_right _ _ (two_pos_mul hc), Nat.div_eq_of_lt (by omega), zero_add,
        if_pos ⟨hc, le_refl c⟩, if_neg (by omega), sub_zero,
        Nat.mod_eq_of_lt (show d - (s + 1) < d by omega),
        show d - (d - (s + 1)) = s + 1 by omega]
      rw [hsjac, hsjac, hsja0, hsja0]
      have hmod : (@Nat.cast ℤ instNatCastInt ((c ^ 2 * ((s + 1) % d)) % d)) % (d : ℤ) =
          ((c : ℤ) ^ 2 * (@Nat.cast ℤ instNatCastInt (s + 1))) % (d : ℤ) := by
        rw [Int.natCast_emod, Int.emod_emod_of_dvd _ (dvd_refl _), Nat.cast_mul,
          Int.natCast_emod, Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.mul_emod]
        push_cast; rfl
      have hm1 : (hz - (@Nat.cast ℤ instNatCastInt ((c ^ 2 * ((s + 1) % d)) % d))) % (d : ℤ) =
          (hz - (c : ℤ) ^ 2 * (@Nat.cast ℤ instNatCastInt (s + 1))) % (d : ℤ) := by
        rw [Int.sub_emod, hmod, ← Int.sub_emod]
      exact congrArg Neg.neg (congrArg₂ Sub.sub (partZ_mod_eq d c1 0 0 _ 0 _ rfl hm1)
        (partZ_mod_eq d c1 0 (K : ℤ) _ (K : ℤ) _ rfl
          (by rw [Int.sub_emod, hm1, ← Int.sub_emod])))
    rw [hj1, hj2, m1_odd (by omega), hsjac, hsjac, hsja0, hsja0]
    let a0 : ℤ := -(c : ℤ) * ((c : ℤ) * (s : ℤ) + (K : ℤ))
    let b0 : ℤ := (K : ℤ) - (c : ℤ) * ((c : ℤ) * (s : ℤ) + (K : ℤ) + 1)
    suffices h : partZ d c1 0 a0 (a0 + (M : ℤ)) + partZ d c1 0 b0 (b0 + (M : ℤ)) =
        ∑ u ∈ Icc 1 (2 * M), m1 (((c : ℤ) * (k : ℤ) - (c2 : ℤ) * (u : ℤ)) / (d : ℤ)) by
      have h1 := partZ_add (c1 := c1) hd hde hc1o 0 0
        (hz - (c : ℤ) ^ 2 * (@Nat.cast ℤ instNatCastInt (s + 1))) (hz - -(c : ℤ) ^ 2 * (s : ℤ))
      have h2 := partZ_add (c1 := c1) hd hde hc1o 0 (K : ℤ)
        ((K : ℤ) - (hz - -(c : ℤ) ^ 2 * (s : ℤ)))
        ((K : ℤ) - (hz - (c : ℤ) ^ 2 * (@Nat.cast ℤ instNatCastInt (s + 1))))
      have hc' : (c : ℤ) = 2 * (K : ℤ) + 1 := by exact_mod_cast hcK
      have hk' : (k : ℤ) = 2 * (s : ℤ) + 1 := by omega
      have hM' : (M : ℤ) = (c : ℤ) ^ 2 * (2 * (s : ℤ) + 1) := by
        dsimp only [M]; push_cast; rw [hk']
      have he1 : partZ d c1 0 (hz - (c : ℤ) ^ 2 * (@Nat.cast ℤ instNatCastInt (s + 1)))
          (hz - -(c : ℤ) ^ 2 * (s : ℤ)) = partZ d c1 0 b0 (b0 + (M : ℤ)) :=
        partZ_mod_eq d c1 0 _ _ _ _
          (by dsimp only [hz]; rw [hhz_eq,
              show (@Nat.cast ℤ instNatCastInt (c * K + K)) + (@Nat.cast ℤ instNatCastInt (3 * c +
                  d2)) * (d : ℤ) -
                (c : ℤ) ^ 2 * (@Nat.cast ℤ instNatCastInt (s + 1)) =
                    b0 + (@Nat.cast ℤ instNatCastInt (3 * c + d2)) * (d : ℤ) by
                dsimp only [b0]; push_cast; linear_combination -(c : ℤ) * hc',
              Int.add_mul_emod_self_right])
          (by dsimp only [hz]; rw [hhz_eq,
              show (@Nat.cast ℤ instNatCastInt (c * K + K)) + (@Nat.cast ℤ instNatCastInt (3 * c +
                  d2)) * (d : ℤ) -
                -(c : ℤ) ^ 2 * (s : ℤ) =
                    (b0 + (M : ℤ)) + (@Nat.cast ℤ instNatCastInt (3 * c + d2)) * (d : ℤ) by
                dsimp only [b0]; rw [hM']; push_cast; linear_combination -(c : ℤ) * hc',
              Int.add_mul_emod_self_right])
      have he2 : partZ d c1 0 ((K : ℤ) - (hz - -(c : ℤ) ^ 2 * (s : ℤ)))
          ((K : ℤ) - (hz - (c : ℤ) ^ 2 * (@Nat.cast ℤ instNatCastInt (s + 1)))) =
          partZ d c1 0 a0 (a0 + (M : ℤ)) :=
        partZ_mod_eq d c1 0 _ _ _ _
          (by dsimp only [hz]; rw [hhz_eq, show (K : ℤ) -
              ((@Nat.cast ℤ instNatCastInt (c * K + K)) +
                (@Nat.cast ℤ instNatCastInt (3 * c + d2)) * (d : ℤ) - -(c : ℤ) ^ 2 * (s : ℤ)) =
                a0 + (-(@Nat.cast ℤ instNatCastInt (3 * c + d2))) * (d : ℤ) by
                  dsimp only [a0]; push_cast; ring1,
              Int.add_mul_emod_self_right])
          (by dsimp only [hz]; rw [hhz_eq, show (K : ℤ) -
              ((@Nat.cast ℤ instNatCastInt (c * K + K)) +
                (@Nat.cast ℤ instNatCastInt (3 * c +
                    d2)) * (d : ℤ) - (c : ℤ) ^ 2 * (@Nat.cast ℤ instNatCastInt (s + 1))) =
                (a0 + (M : ℤ)) + (-(@Nat.cast ℤ instNatCastInt (3 * c + d2))) * (d : ℤ) by
                dsimp only [a0]; rw [hM']; push_cast; ring1,
              Int.add_mul_emod_self_right])
      linarith
    have hc' : (c : ℤ) = 2 * (K : ℤ) + 1 := by exact_mod_cast hcK
    have hk' : (k : ℤ) = 2 * (s : ℤ) + 1 := by omega
    refine hsplit_2M a0 b0 (fun x => ?_) (fun x => hff0_m1 _ _ ?_)
    · rw [← hodd_sub1 ((c : ℤ) * (k : ℤ) - (c2 : ℤ) * (2 * (x : ℤ))) (by
        have : ((c : ℤ) * (k : ℤ)) % 2 = 1 := by
          rw [Int.mul_emod, show (c : ℤ) % 2 = 1 by omega, show (k : ℤ) % 2 = 1 by omega]; rfl
        have : ((c2 : ℤ) * (2 * (x : ℤ))) % 2 = 0 := by
          rw [Int.mul_emod, show (2 * (x : ℤ)) % 2 = 0 by omega, mul_zero]; rfl
        omega)]
      refine hff0_m1 _ _ ⟨(2 * ((c : ℤ) * (s : ℤ) + (K : ℤ))) * q2, ?_⟩
      dsimp only [a0]
      linear_combination (2 * ((c : ℤ) * (s : ℤ) + (K : ℤ))) * hq2 - hc' - (c : ℤ) * hk'
    · refine ⟨(2 * ((c : ℤ) * (s : ℤ) + (K : ℤ) + 1) - 1) * q2, ?_⟩
      dsimp only [b0]
      linear_combination (2 * ((c : ℤ) * (s : ℤ) + (K : ℤ) + 1) - 1) * hq2 +
        ((c2 : ℤ) - 1) * hc' - (c : ℤ) * hk'

private lemma vL_jump_mid {p c d c2 : ℕ} (hc : 0 < c) (hd : 0 < d) (hco : c % 2 = 1)
    (hde : d % 2 = 0) (hcop : Nat.Coprime c d) (hcc2 : (c * c2) % (2 * d) = 1)
    (hpcd : c ^ 2 + 6 * c * d + d ^ 2 = p) :
    let c1 := c2 % d
    ∀ t0 : ℕ, 1 ≤ t0 % (2 * c) → t0 % (2 * c) ≤ c - 1 →
      jumpZ p c d c1 t0 = sigTilde d c t0 + sigTilde c d t0 -
        (if d ∣ t0 then m1 ((@Nat.cast ℤ instNatCastInt (t0 / d))) else 0) := by
  intro c1
  obtain ⟨hcc1, _, hc1o, hhz_eq⟩ := vL_setup hd hco hde hcc2 hpcd
  have hdp : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.2 hd
  let d2 := d / 2
  have hd_eq : d = 2 * d2 := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hde)).symm
  have hd2p : 0 < d2 := Nat.pos_of_ne_zero fun z => ne_of_gt hd (by rw [hd_eq, z, mul_zero])
  let K := c / 2
  have hcK : c = 2 * K + 1 := by
    have := Nat.div_add_mod c 2; rw [hco] at this; exact this.symm
  let hz : ℤ := @Nat.cast ℤ instNatCastInt ((p - 1) / 2)
  have hpm_step : ∀ (k : ℕ), 1 ≤ k → ∀ x : ℤ,
      pmZ p c d c1 (k - 1) x - pmZ p c d c1 k x =
        partZ d c1 (@Nat.cast ℤ instNatCastInt (k - 1)) (bCut p c k) x -
          partZ d c1 (k : ℤ) (bCut p c k) x := fun _ hk x => pmZ_step hd hde hc1o hk x
  have hnd_dc : ∀ r : ℕ, 1 ≤ r → r < c → ¬c ∣ d * r := fun r hr1 hr2 h0 =>
    absurd (Nat.le_of_dvd hr1 (hcop.dvd_of_dvd_mul_left h0)) (by omega)
  intro t0 hj1 hj2
  set j := t0 % (2 * c)
  set q := t0 / (2 * c)
  have ht0_eq : t0 = j + 2 * c * q := by
    have h0 := Nat.div_add_mod t0 (2 * c); dsimp only [j, q]; omega
  set ast := (d - q % d) % d
  set a : ℤ := (@Nat.cast ℤ instNatCastInt ((c ^ 2 * ast) % d))
  have h2a_mod : ∃ w : ℤ, 2 * a - (c : ℤ) * (j : ℤ) = -(c : ℤ) * (t0 : ℤ) + w * (2 * (d : ℤ)) :=
      by
    have hast : d ∣ ast + q := by
      have : d ∣ ast + q % d := by
        by_cases h0 : q % d = 0
        · simp only [ast, h0, Nat.sub_zero, Nat.mod_self, add_zero, dvd_zero]
        · have := Nat.mod_lt q hd
          rw [show ast = d - q % d by dsimp only [ast]; rw [Nat.mod_eq_of_lt (by omega)]]
          exact ⟨1, by omega⟩
      rcases this with ⟨u, hu⟩
      exact ⟨u + q / d, by linarith [Nat.div_add_mod q d]⟩
    have had : (d : ℤ) ∣ a + (c : ℤ) ^ 2 * (q : ℤ) := by
      rcases hast with ⟨u, hu⟩
      have huz : (ast : ℤ) + (q : ℤ) = (d : ℤ) * (u : ℤ) := by exact_mod_cast hu
      have ham : (d : ℤ) ∣ a - (c : ℤ) ^ 2 * (ast : ℤ) := by
        have h0 := Int.mul_ediv_add_emod ((c : ℤ) ^ 2 * (ast : ℤ)) (d : ℤ)
        have ha' : a = ((c : ℤ) ^ 2 * (ast : ℤ)) % (d : ℤ) := by
          dsimp only [a]; rw [Int.natCast_emod]; push_cast; rfl
        exact ⟨-(((c : ℤ) ^ 2 * (ast : ℤ)) / (d : ℤ)), by rw [ha']; linarith⟩
      rcases ham with ⟨v, hv⟩
      exact ⟨v + (c : ℤ) ^ 2 * (u : ℤ), by
        linear_combination hv + (c : ℤ) ^ 2 * huz⟩
    rcases had with ⟨w, hw⟩
    exact ⟨w, by rw [ht0_eq]; push_cast; linear_combination 2 * hw⟩
  rcases h2a_mod with ⟨w0, hw0⟩
  have hjmp : jumpZ p c d c1 t0 =
      m1 ((j : ℤ) + (@Nat.cast ℤ instNatCastInt (d * j / c))) -
        m1 (j : ℤ) * m1 ((-(c : ℤ) * (t0 : ℤ)) / (d : ℤ)) := by
    unfold jumpZ; dsimp only
    rw [if_pos ⟨hj1, by omega⟩, if_pos hj2]
    change sjaZ p c d c1 (j - 1) a - sjaZ p c d c1 j a = _
    unfold sjaZ
    have hcj : c - 1 - (j - 1) = c - j := by omega
    have hcj1 : c - 1 - j = c - j - 1 := by omega
    rw [hcj, hcj1, show (pmZ p c d c1 (j - 1) a - pmZ p c d c1 (c - j) (hz - a)) -
        (pmZ p c d c1 j a - pmZ p c d c1 (c - j - 1) (hz - a)) =
        (pmZ p c d c1 (j - 1) a - pmZ p c d c1 j a) +
          (pmZ p c d c1 (c - j - 1) (hz - a) - pmZ p c d c1 (c - j) (hz - a)) by ring1,
      hpm_step j hj1 a, hpm_step (c - j) (by omega) (hz - a),
      partZ_step hd hde hcc1 j hj1, partZ_step hd hde hcc1 (c - j) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one j with hje | hjo
    · have hcje : (c - j) % 2 ≠ 0 := by omega
      rw [if_pos hje, if_neg hcje, add_zero]
      obtain ⟨m, hm⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
      have h1 : m1 ((bCut p c j - (c : ℤ) * (@Nat.cast ℤ instNatCastInt (j / 2))) / (d2 : ℤ)) =
          m1 ((j : ℤ) + (@Nat.cast ℤ instNatCastInt (d * j / c))) := by
        conv_lhs => rw [hm, show 2 * m / 2 = m by omega]
        rw [bCut_even_m1 hc hd hde hpcd m, m1_add, m1_even_of (j : ℤ) ⟨(m : ℤ),
            by exact_mod_cast hm⟩, one_mul,
          show 2 * m * d = d * j by rw [← hm, mul_comm]]
      have h2 : m1 ((a - (c : ℤ) * (@Nat.cast ℤ instNatCastInt (j / 2))) / (d2 : ℤ)) =
          m1 ((-(c : ℤ) * (t0 : ℤ)) / (d : ℤ)) := by
        have : 2 * (a - (c : ℤ) * (@Nat.cast ℤ instNatCastInt (j / 2))) =
            2 * a - (c : ℤ) * (j : ℤ) := by
          have : (j : ℤ) = 2 * (@Nat.cast ℤ instNatCastInt (j / 2)) := by omega
          linear_combination (c : ℤ) * this
        rw [show (a - (c : ℤ) * (@Nat.cast ℤ instNatCastInt (j / 2))) / (d2 : ℤ) =
            (2 * (a - (c : ℤ) * (@Nat.cast ℤ instNatCastInt (j / 2)))) / (2 * (d2 : ℤ)) from
            (Int.mul_ediv_mul_of_pos _ _ (two_pos : (0 : ℤ) < 2)).symm,
          this, show 2 * (d2 : ℤ) = (d : ℤ) by omega, hw0,
          show -(c : ℤ) * (t0 : ℤ) + w0 * (2 * (d : ℤ)) =
            -(c : ℤ) * (t0 : ℤ) + (2 * w0) * (d : ℤ) by ring1,
          m1_ediv_add_mul _ hdp (2 * w0), m1_even (show (2 * w0) % 2 = 0 by omega), mul_one]
      rw [h1, h2, m1_even (show (j : ℤ) % 2 = 0 by omega), one_mul]
    · have hcje : (c - j) % 2 = 0 := by omega
      rw [if_neg (by omega), if_pos hcje, zero_add]
      let m := (c - j) / 2
      have hcm : c - j = 2 * m := by omega
      have h1 : m1 ((bCut p c (c - j) - (c : ℤ) * (m : ℤ)) / (d2 : ℤ)) =
          m1 ((j : ℤ) + (@Nat.cast ℤ instNatCastInt (d * j / c))) := by
        conv_lhs => rw [hcm]
        rw [bCut_even_m1 hc hd hde hpcd m, show 2 * m * d = d * (c - j) by rw [← hcm, mul_comm]]
        have hnd := hnd_dc j hj1 (by omega)
        obtain ⟨hdiv, _⟩ := mul_sub_div_ndvd hd hc (by omega) hnd
        rw [hdiv]; exact m1_eq_of_even (by omega)
      have h2 : m1 ((hz - a - (c : ℤ) * (m : ℤ)) / (d2 : ℤ)) =
          -m1 ((-(c : ℤ) * (t0 : ℤ)) / (d : ℤ)) := by
        have heq : 2 * (hz - a - (c : ℤ) * (m : ℤ)) =
            ((c : ℤ) * (t0 : ℤ) - 1) + (2 * (@Nat.cast ℤ instNatCastInt (3 * c +
                d2)) - 2 * w0) * (d : ℤ) := by
          have hhz' : hz = (@Nat.cast ℤ instNatCastInt (c * K + K)) +
              (@Nat.cast ℤ instNatCastInt (3 * c + d2)) * (d : ℤ) := hhz_eq
          rw [hhz']
          have h1' : (c : ℤ) = 2 * (K : ℤ) + 1 := by exact_mod_cast hcK
          have h2' : (c : ℤ) - (j : ℤ) = 2 * (m : ℤ) := by omega
          push_cast; linear_combination -hw0 - ((c : ℤ) + 1) * h1' + (c : ℤ) * h2'
        have ht0_odd : t0 % 2 = 1 := by
          have : j % 2 = 1 := by omega
          rw [ht0_eq, mul_assoc, Nat.add_mul_mod_self_left]; exact this
        have hodd_ct : ((c : ℤ) * (t0 : ℤ)) % 2 = 1 := by
          rw [← Int.natCast_mul]
          exact_mod_cast (show (c * t0) % 2 = 1 by rw [Nat.mul_mod, hco, ht0_odd])
        have hnd_ct : ¬(d : ℤ) ∣ (c : ℤ) * (t0 : ℤ) := fun ⟨u, hu⟩ => by
          have hd2z : (d : ℤ) % 2 = 0 := by omega
          have : ((d : ℤ) * u) % 2 = 0 := by rw [Int.mul_emod, hd2z, zero_mul, Int.zero_emod]
          omega
        have hsub1 : ((c : ℤ) * (t0 : ℤ) - 1) / (d : ℤ) = ((c : ℤ) * (t0 : ℤ)) / (d : ℤ) := by
          have hr0 : 0 < ((c : ℤ) * (t0 : ℤ)) % (d : ℤ) :=
            lt_of_le_of_ne (Int.emod_nonneg _ (ne_of_gt hdp))
              fun h => hnd_ct (Int.dvd_of_emod_eq_zero h.symm)
          have hr1 := Int.emod_lt_of_pos ((c : ℤ) * (t0 : ℤ)) hdp
          rw [show (c : ℤ) * (t0 : ℤ) - 1 = (((c : ℤ) * (t0 : ℤ)) % (d : ℤ) - 1) +
              (((c : ℤ) * (t0 : ℤ)) / (d : ℤ)) * (d : ℤ) by
              linarith [Int.mul_ediv_add_emod ((c : ℤ) * (t0 : ℤ)) (d : ℤ)],
            Int.add_mul_ediv_right _ _ (ne_of_gt hdp),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
        rw [show (hz - a - (c : ℤ) * (m : ℤ)) / (d2 : ℤ) =
            (2 * (hz - a - (c : ℤ) * (m : ℤ))) / (d : ℤ) by
            rw [show (d : ℤ) = 2 * (d2 : ℤ) by omega]
            exact (Int.mul_ediv_mul_of_pos _ _ (two_pos : (0 : ℤ) < 2)).symm,
          heq, m1_ediv_add_mul _ hdp _,
              m1_even_of (2 * (@Nat.cast ℤ instNatCastInt (3 * c +
                  d2)) - 2 * w0) ⟨(@Nat.cast ℤ instNatCastInt (3 * c + d2)) - w0, by ring1⟩,
                      mul_one, hsub1,
          show -(c : ℤ) * (t0 : ℤ) = -((c : ℤ) * (t0 : ℤ)) by ring1,
          m1_ediv_neg hdp hnd_ct, neg_neg]
      rw [h1, h2, m1_odd (show (j : ℤ) % 2 = 1 by omega)]; ring1
  have hsd_eq : sigTilde d c t0 = m1 ((j : ℤ) + (@Nat.cast ℤ instNatCastInt (d * j / c))) := by
    unfold sigTilde; dsimp only; rw [if_pos ⟨hj1, by omega⟩]
  have hsc_eq : -m1 (j : ℤ) * m1 ((-(c : ℤ) * (t0 : ℤ)) / (d : ℤ)) =
      sigTilde c d t0 - (if d ∣ t0 then m1 ((@Nat.cast ℤ instNatCastInt (t0 / d))) else 0) := by
    set r := t0 % (2 * d); set qd := t0 / (2 * d)
    have htr : t0 = r + 2 * d * qd := by
      have h0 := Nat.div_add_mod t0 (2 * d); dsimp only [r, qd]; omega
    have hr_lt : r < 2 * d := Nat.mod_lt _ (two_pos_mul hd)
    have hj_par : m1 (j : ℤ) = m1 (r : ℤ) := by
      have h1 : t0 % 2 = j % 2 := by rw [ht0_eq, mul_assoc, Nat.add_mul_mod_self_left]
      have h2 : t0 % 2 = r % 2 := by rw [htr, mul_assoc, Nat.add_mul_mod_self_left]
      unfold m1
      by_cases he : (j : ℤ) % 2 = 0 <;> [rw [if_pos he, if_pos (by omega)]; rw [if_neg he,
          if_neg (by omega)]]
    have hred : m1 ((-(c : ℤ) * (t0 : ℤ)) / (d : ℤ)) =
        m1 ((-(c : ℤ) * (r : ℤ)) / (d : ℤ)) := by
      rw [htr, show -(c : ℤ) * (@Nat.cast ℤ instNatCastInt (r + 2 * d * qd)) =
          -(c : ℤ) * (r : ℤ) + (-2 * (c : ℤ) * (qd : ℤ)) * (d : ℤ) by push_cast; ring1,
        m1_ediv_add_mul _ hdp _, m1_even_of (-2 * (c : ℤ) * (qd : ℤ)) ⟨-(c : ℤ) * (qd : ℤ),
            by ring1⟩, mul_one]
    rw [hj_par, hred]; unfold sigTilde; dsimp only
    by_cases hdt : d ∣ t0
    · have hrd : r = 0 ∨ r = d := by
        rcases hdt with ⟨u, hu⟩
        have hle_u : 2 * qd ≤ u := by
          by_contra hlt; replace hlt := not_le.1 hlt
          have h1 : d * (u + 1) ≤ d * (2 * qd) := Nat.mul_le_mul_left d (by omega)
          have h2 : d * (u + 1) = t0 + d := by rw [mul_add, mul_one, ← hu]
          have h3 : d * (2 * qd) = 2 * d * qd := by ring1
          omega
        have : d ∣ r :=
            ⟨u - 2 * qd, by rw [Nat.mul_sub_left_distrib, ← hu,
                show d * (2 * qd) = 2 * d * qd by ring1]; omega⟩
        rcases this with ⟨v, hv⟩
        have hv2 : v < 2 := by
          by_contra hge; replace hge := not_lt.1 hge; have := Nat.mul_le_mul_left d hge; omega
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl <;> omega
      rw [if_pos hdt]
      rcases hrd with hr0 | hrd'
      · have hdiv : t0 / d = 2 * qd := by
          rw [htr, hr0, zero_add, show 2 * d * qd = d * (2 * qd) by ring1,
            Nat.mul_div_cancel_left _ hd]
        have hr0' : t0 % (2 * d) = 0 := hr0
        have hm0 : m1 (r : ℤ) = 1 := by rw [hr0]; rfl
        have hm0' : m1 ((-(c : ℤ) * (r : ℤ)) / (d : ℤ)) = 1 := by
          rw [hr0, Nat.cast_zero, mul_zero, Int.zero_ediv]; rfl
        rw [hm0, hm0', hr0', hdiv, m1_even_of (@Nat.cast ℤ instNatCastInt (2 * qd)) ⟨(qd : ℤ),
            by push_cast; ring1⟩, if_neg (by omega), if_neg (by omega)]; rfl
      · have hdiv : t0 / d = 2 * qd + 1 := by
          rw [htr, hrd', show d + 2 * d * qd = d * (2 * qd + 1) by ring1,
            Nat.mul_div_cancel_left _ hd]
        have hcd_div : (-(c : ℤ) * (d : ℤ)) / (d : ℤ) = -(c : ℤ) :=
          Int.mul_ediv_cancel _ (ne_of_gt hdp)
        have hrd'' : t0 % (2 * d) = d := hrd'
        have hmr : m1 (r : ℤ) = 1 := by rw [hrd']; exact m1_even (by omega)
        have hmc : m1 ((-(c : ℤ) * (r : ℤ)) / (d : ℤ)) = -1 := by
          rw [hrd', hcd_div, m1_neg]; exact m1_odd (by omega)
        rw [hmr, hmc, hrd'', if_neg (by omega), if_neg (by omega), zero_sub, hdiv,
          m1_odd_of (@Nat.cast ℤ instNatCastInt (2 * qd + 1)) ⟨(qd : ℤ), by push_cast; ring1⟩]
        ring1
    · rw [if_neg hdt, sub_zero]
      have hr_ne : r ≠ 0 ∧ r ≠ d := ⟨fun h0 => hdt ⟨2 * qd, by linarith⟩,
        fun hd' => hdt ⟨2 * qd + 1, by linarith⟩⟩
      by_cases hr1 : r < d
      · have h1 : 1 ≤ r ∧ r < d := ⟨by omega, hr1⟩
        rw [if_pos h1, show -(c : ℤ) * (r : ℤ) = -((c : ℤ) * (r : ℤ)) by ring1,
          m1_ediv_neg hdp (by exact_mod_cast cop_ndvd_mul hcop h1.1 h1.2),
          ← Int.natCast_mul, ← Int.natCast_ediv, m1_add]; ring1
      · have h2 : d < r ∧ r < 2 * d := ⟨by omega, hr_lt⟩
        set rp := 2 * d - r
        have hrp : 1 ≤ rp ∧ rp < d := ⟨by omega, by omega⟩
        rw [if_neg (by omega), if_pos h2,
          show -(c : ℤ) * (r : ℤ) = (c : ℤ) * (rp : ℤ) + (-2 * (c : ℤ)) * (d : ℤ) by
            dsimp only [rp]; push_cast [le_of_lt hr_lt]; ring1,
          m1_ediv_add_mul _ hdp _, m1_even_of (-2 * (c : ℤ)) ⟨-(c : ℤ), by ring1⟩, mul_one,
          ← Int.natCast_mul, ← Int.natCast_ediv, m1_add,
          show m1 (r : ℤ) = m1 (rp : ℤ) from m1_eq_of_even (by omega)]; ring1
  rw [hjmp, hsd_eq]; linarith

private lemma vL_eq_vR {p c d c2 : ℕ} (hc : 0 < c) (hd : 0 < d) (hco : c % 2 = 1)
    (hde : d % 2 = 0) (hcop : Nat.Coprime c d) (hcc2 : (c * c2) % (2 * d) = 1)
    (hpcd : c ^ 2 + 6 * c * d + d ^ 2 = p) {t : ℕ} (ht1 : 1 ≤ t) (htM : t < c * d) :
    vL p c d (c2 % d) t = vR c d t := by
  let c1 := c2 % d
  obtain ⟨hcc1, hc2o, hc1o, hhz_eq⟩ := vL_setup hd hco hde hcc2 hpcd
  have hdp : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.2 hd
  let d2 := d / 2
  have hd_eq : d = 2 * d2 := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hde)).symm
  have hd2p : 0 < d2 := Nat.pos_of_ne_zero fun z => ne_of_gt hd (by rw [hd_eq, z, mul_zero])
  let K := c / 2
  have hcK : c = 2 * K + 1 := by
    have := Nat.div_add_mod c 2; rw [hco] at this; exact this.symm
  let hz : ℤ := @Nat.cast ℤ instNatCastInt ((p - 1) / 2)
  have hpm_tot : pmZ p c d c1 (c - 1) hz = 0 := pmZ_total_zero hc hd hco hde hcop hcc1 hpcd
  have hpm_step : ∀ (k : ℕ), 1 ≤ k → ∀ x : ℤ,
      pmZ p c d c1 (k - 1) x - pmZ p c d c1 k x =
        partZ d c1 (@Nat.cast ℤ instNatCastInt (k - 1)) (bCut p c k) x -
          partZ d c1 (k : ℤ) (bCut p c k) x := fun _ hk x => pmZ_step hd hde hc1o hk x
  have hnd_cd : ∀ r, 1 ≤ r → r < d → ¬d ∣ c * r := fun _ => cop_ndvd_mul hcop
  have hnd_dc : ∀ r, 1 ≤ r → r < c → ¬c ∣ d * r := fun _ => cop_ndvd_mul hcop.symm
  -- Helper: jumpZ for 1 ≤ j ≤ c - 1
  have hjump_mid : ∀ t0 : ℕ, 1 ≤ t0 % (2 * c) → t0 % (2 * c) ≤ c - 1 →
      jumpZ p c d c1 t0 = sigTilde d c t0 + sigTilde c d t0 -
        (if d ∣ t0 then m1 ((@Nat.cast ℤ instNatCastInt (t0 / d))) else 0) :=
    vL_jump_mid hc hd hco hde hcop hcc2 hpcd
  -- Split on j = t % (2 * c)
  set j := t % (2 * c)
  have hj_lt : j < 2 * c := Nat.mod_lt _ (two_pos_mul hc)
  by_cases hct : c ∣ t
  · exact vL_eq_vR_dvd hc hd hco hde hcop hcc2 hpcd ht1 htM hct
  · -- Case c ∤ t: either 1 ≤ j ≤ c - 1 or c + 1 ≤ j ≤ 2 * c - 1
    have hj_ne : j ≠ 0 ∧ j ≠ c := ⟨fun h0 => hct (dvd_of_mul_left_dvd (Nat.dvd_of_mod_eq_zero h0)),
      fun hc' => hct ⟨2 * (t / (2 * c)) + 1, by
        have := Nat.div_add_mod t (2 * c); rw [show t % (2 * c) = j from rfl, hc'] at this
        linarith⟩⟩
    have hjump_hi : ∀ t0 : ℕ, c < t0 % (2 * c) → jumpZ p c d c1 t0 = 0 := fun t0 h => by
      unfold jumpZ; dsimp only; rw [if_neg (by omega), if_neg (by omega), sub_zero]
    have hnt_mod : (2 * c * d - t) % (2 * c) = 2 * c - j := by
      have hq := Nat.div_add_mod t (2 * c)
      have hle : t / (2 * c) + 1 ≤ d :=
        Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul (by linarith))
      have : 2 * c * d - t = (2 * c - j) + (d - (t / (2 * c) + 1)) * (2 * c) := by
        set u := t / (2 * c)
        have htl : t ≤ 2 * c * d := le_trans (le_of_lt htM)
          (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ two_pos)
        have hqz : 2 * (c : ℤ) * (u : ℤ) + (j : ℤ) = (t : ℤ) := by exact_mod_cast hq
        have hlu : u + 1 ≤ d := hle
        zify [htl, le_of_lt hj_lt, hlu]; linear_combination hqz
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    unfold vL vR; rw [if_neg hct, sub_zero]
    by_cases hjc : j < c
    · rw [hjump_mid t (by omega) (by omega), hjump_hi (2 * c * d - t) (by rw [hnt_mod]; omega),
        sub_zero]
      have hdt_eq : (if d ∣ t then m1 ((@Nat.cast ℤ instNatCastInt (t / d))) else 0) =
          if d ∣ t then sigTilde d c (t / d) else 0 := by
        split_ifs with hdt
        · rcases hdt with ⟨b, rfl⟩
          rw [Nat.mul_div_cancel_left b hd]
          have hb : 1 ≤ b ∧ b < c :=
            ⟨Nat.pos_of_ne_zero (fun z => by rw [z, mul_zero] at ht1; cases ht1),
              lt_of_mul_lt_mul_left (by linarith) (Nat.zero_le d)⟩
          have hdb : d * b / c = 2 * (d * b / (2 * c)) := by
            have hq := (Nat.div_add_mod (d * b) (2 * c)).symm
            rw [show (d * b) % (2 * c) = j from rfl] at hq
            conv_lhs => rw [hq]
            rw [show 2 * c * (d * b / (2 * c)) + j = j + (2 * (d * b / (2 * c))) * c by ring1,
              Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hjc, zero_add]
          unfold sigTilde; dsimp only
          rw [Nat.mod_eq_of_lt (lt_two_mul_of_lt hb.2), if_pos hb, hdb, m1_add,
            m1_2n (d * b / (2 * c)),
                mul_one]
        · rfl
      rw [hdt_eq]; ring1
    · have hj_gt : c < j := by omega
      rw [hjump_hi t hj_gt, zero_sub, hjump_mid (2 * c * d - t) (by rw [hnt_mod]; omega)
        (by rw [hnt_mod]; omega)]
      have hsym_sig : ∀ (num den : ℕ) (hden : 0 < den), 2 * den ∣ 2 * c * d →
          sigTilde num den (2 * c * d - t) = -sigTilde num den t := by
        intro num den hden hdv
        set r := t % (2 * den)
        have ht2 : t < 2 * c * d := lt_trans htM
          (by rw [mul_assoc]; exact lt_two_mul_self (Nat.mul_pos hc hd))
        have hnr : (2 * c * d - t) % (2 * den) = (2 * den - r) % (2 * den) :=
          sub_mod_eq (two_pos_mul hden) ht2 hdv
        have hr_lt : r < 2 * den := Nat.mod_lt t (two_pos_mul hden)
        unfold sigTilde; dsimp only; rw [hnr]
        change _ = -(if 1 ≤ r ∧ r < den then _ else if den < r ∧ r < 2 * den then _ else 0)
        by_cases h1 : 1 ≤ r ∧ r < den
        · rw [if_pos h1, Nat.mod_eq_of_lt (by omega : 2 * den - r < 2 * den),
            if_neg (by omega), if_pos (by omega), show 2 * den - (2 * den - r) = r by omega]
        · rw [if_neg h1]
          by_cases h2 : den < r ∧ r < 2 * den
          · rw [if_pos h2, Nat.mod_eq_of_lt (by omega : 2 * den - r < 2 * den),
              if_pos (by omega), neg_neg]
          · rw [if_neg h2, neg_zero]
            rcases (by omega : r = 0 ∨ r = den) with h0 | hd'
            · rw [h0, Nat.sub_zero, Nat.mod_self, if_neg (by omega), if_neg (by omega)]
            · rw [hd', show 2 * den - den = den by omega,
                Nat.mod_eq_of_lt (lt_two_mul_self hden), if_neg (by omega), if_neg (by omega)]
      rw [hsym_sig d c hc ⟨d, by ring1⟩, hsym_sig c d hd ⟨c, by ring1⟩]
      have ht_le : t ≤ 2 * c * d := le_trans (le_of_lt htM)
        (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ two_pos)
      have hd2cd : d ∣ 2 * c * d := ⟨2 * c, by ring1⟩
      have hdt_iff : d ∣ 2 * c * d - t ↔ d ∣ t :=
        ⟨fun h => by
          exact (Nat.dvd_add_iff_right h).2 (by rwa [Nat.sub_add_cancel ht_le]),
         fun ⟨u, hu⟩ => ⟨2 * c - u, by
          rw [hu, Nat.mul_sub_left_distrib, show d * (2 * c) = 2 * c * d by ring1]⟩⟩
      have hdt_eq : (if d ∣ 2 * c * d - t then m1 ((@Nat.cast ℤ instNatCastInt ((2 * c * d -
          t) / d))) else 0) =
          -(if d ∣ t then sigTilde d c (t / d) else 0) := by
        by_cases hdt : d ∣ t
        · rw [if_pos (hdt_iff.2 hdt), if_pos hdt]
          rcases hdt with ⟨b, rfl⟩
          have hb : 1 ≤ b ∧ b < c :=
            ⟨Nat.pos_of_ne_zero (fun z => by rw [z, mul_zero] at ht1; cases ht1),
              lt_of_mul_lt_mul_left (by linarith) (Nat.zero_le d)⟩
          rw [Nat.mul_div_cancel_left b hd,
            show 2 * c * d - d * b = d * (2 * c - b) by
              rw [Nat.mul_sub_left_distrib, show d * (2 * c) = 2 * c * d by ring1],
            Nat.mul_div_cancel_left _ hd]
          have hdb : d * b / c = 2 * (d * b / (2 * c)) + 1 := by
            have hq := (Nat.div_add_mod (d * b) (2 * c)).symm
            rw [show (d * b) % (2 * c) = j from rfl] at hq
            conv_lhs => rw [hq]
            rw [show 2 * c * (d * b / (2 * c)) + j =
                (j - c) + (2 * (d * b / (2 * c)) + 1) * c by zify [le_of_lt hj_gt]; ring1,
              Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt (by omega), zero_add]
          unfold sigTilde; dsimp only
          rw [Nat.mod_eq_of_lt (lt_two_mul_of_lt hb.2), if_pos hb, hdb, m1_add,
            m1_2n1 (d * b / (2 * c)),
            show m1 ((@Nat.cast ℤ instNatCastInt (2 * c - b))) =
                m1 (b : ℤ) from m1_eq_of_even (by omega)]; ring1
        · rw [if_neg (mt hdt_iff.1 hdt), if_neg hdt, neg_zero]
      rw [hdt_eq]; ring1

/-- Master binomial square identity `Φ^2 = 1` in `ZMod p` together with `|R_+| = |R_-| = (p-1)/4`.
-/
private lemma phi_sq_reidx {p c d c1 : ℕ} [Fact p.Prime] (hc : 0 < c) (hd : 0 < d)
    (_hcc1 : (c * c1) % d = 1) :
    let N := 2 * c * d
    let e_ja (j ast : ℕ) : ℤ := sjaZ p c d c1 j (@Nat.cast ℤ instNatCastInt ((c ^ 2 * ast) % d))
    (∏ q ∈ range c ×ˢ range d,
      (sfSq p N ((@Nat.cast ℤ instNatCastInt (q.1 + 1)) - (2 * c : ℤ) * (q.2 : ℤ)) *
        (sfSq p N ((q.1 : ℤ) - (2 * c : ℤ) * (q.2 : ℤ)))⁻¹) ^ (e_ja q.1 q.2)) =
      ∏ t0 ∈ range N, (sfSq p N (t0 : ℤ)) ^ (jumpZ p c d c1 t0) := by
  intro N e_ja
  have hshift : ∀ (sh : ℕ) (hsh : sh ≤ 1),
      (∏ q ∈ range c ×ˢ range d,
        (sfSq p N ((@Nat.cast ℤ instNatCastInt (q.1 + sh)) - (2 * c : ℤ) * (q.2 : ℤ))) ^
          (if sh = 1 then e_ja q.1 q.2 else -e_ja q.1 q.2)) =
      ∏ t0 ∈ range N, (sfSq p N (t0 : ℤ)) ^
        (if sh ≤ t0 % (2 * c) ∧ t0 % (2 * c) < c + sh then
          (if sh = 1 then 1 else -1) *
            e_ja (t0 % (2 * c) - sh) ((d - (t0 / (2 * c)) % d) % d)
         else 0) := by
    intro sh hsh
    have hite : ∀ t0 ∈ range N,
        (sfSq p N (t0 : ℤ)) ^
          (if sh ≤ t0 % (2 * c) ∧ t0 % (2 * c) < c + sh then
            (if sh = 1 then 1 else -1) *
              e_ja (t0 % (2 * c) - sh) ((d - (t0 / (2 * c)) % d) % d)
           else 0) =
        if sh ≤ t0 % (2 * c) ∧ t0 % (2 * c) < c + sh then
          (sfSq p N (t0 : ℤ)) ^ ((if sh = 1 then 1 else -1) *
            e_ja (t0 % (2 * c) - sh) ((d - (t0 / (2 * c)) % d) % d))
        else 1 := fun _ _ => by split_ifs <;> simp only [zpow_zero]
    rw [prod_congr rfl hite, ← prod_filter]
    refine prod_bij (fun q _ => (q.1 + sh) + 2 * c * ((d - q.2) % d)) ?_ ?_ ?_ ?_
    · intro ⟨j, ast⟩ hq; simp only [mem_product, mem_range] at hq
      have hk : (d - ast) % d < d := Nat.mod_lt _ hd
      have hj2 : j + sh < 2 * c := by omega
      refine mem_filter.2 ⟨mem_range.2 (by
        have := Nat.mul_le_mul_left (2 * c) (Nat.succ_le_of_lt hk)
        rw [Nat.mul_succ] at this; dsimp only [N]; omega), ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj2]; omega
    · intro ⟨j₁, a₁⟩ h₁ ⟨j₂, a₂⟩ h₂ he
      simp only [mem_product, mem_range] at h₁ h₂; dsimp only at he
      have hj : j₁ = j₂ := by
        have := congrArg (· % (2 * c)) he
        simp only [Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (show j₁ + sh < 2 * c by omega),
          Nat.mod_eq_of_lt (show j₂ + sh < 2 * c by omega)] at this
        omega
      subst hj
      have hk : (d - a₁) % d = (d - a₂) % d :=
        Nat.eq_of_mul_eq_mul_left (two_pos_mul hc) (by omega)
      have ha : a₁ = a₂ := by
        have := congrArg (fun x => (d - x) % d) hk
        rwa [neg_mod_invol hd h₁.2, neg_mod_invol hd h₂.2] at this
      exact Prod.ext rfl ha
    · intro t0 ht0; simp only [mem_filter, mem_range] at ht0
      let j := t0 % (2 * c) - sh
      let k := t0 / (2 * c)
      have hk : k < d := Nat.div_lt_of_lt_mul (by dsimp only [N] at ht0; linarith)
      let ast := (d - k) % d
      refine ⟨(j, ast), mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (Nat.mod_lt _ hd)⟩, ?_⟩
      dsimp only; rw [show (d - ast) % d = k from neg_mod_invol hd hk,
        Nat.sub_add_cancel ht0.2.1, add_comm]
      exact Nat.div_add_mod t0 (2 * c)
    · intro ⟨j, ast⟩ hq; simp only [mem_product, mem_range] at hq
      have hj2 : j + sh < 2 * c := by omega
      have hk : (d - ast) % d < d := Nat.mod_lt _ hd
      have hmod : (j + sh + 2 * c * ((d - ast) % d)) % (2 * c) = j + sh := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj2]
      have hdiv : (j + sh + 2 * c * ((d - ast) % d)) / (2 * c) = (d - ast) % d := by
        rw [mul_comm (2 * c), Nat.add_mul_div_right _ _ (two_pos_mul hc),
          Nat.div_eq_of_lt hj2, zero_add]
      have hast : (d - ((d - ast) % d) % d) % d = ast := by
        rw [Nat.mod_eq_of_lt hk]; exact neg_mod_invol hd hq.2
      have hsf : sfSq p N ((@Nat.cast ℤ instNatCastInt (j + sh + 2 * c * ((d - ast) % d)))) =
          sfSq p N ((@Nat.cast ℤ instNatCastInt (j + sh)) - (2 * c : ℤ) * (ast : ℤ)) := by
        by_cases z : ast = 0
        · subst z; simp only [Nat.sub_zero, Nat.mod_self, Nat.cast_zero, mul_zero, add_zero,
            sub_zero]
        · rw [Nat.mod_eq_of_lt (Nat.sub_lt hd (Nat.pos_of_ne_zero z)),
            ← sfSq_mod p N ((@Nat.cast ℤ instNatCastInt (j + sh + 2 * c * (d - ast)))),
            show (@Nat.cast ℤ instNatCastInt (j + sh + 2 * c * (d - ast))) =
              ((@Nat.cast ℤ instNatCastInt (j + sh)) - (2 * c : ℤ) * (ast : ℤ)) + (N : ℤ) * 1 by
              dsimp only [N]; push_cast [le_of_lt hq.2]; ring1,
            Int.add_mul_emod_self_left, sfSq_mod]
      rw [hmod, hdiv, hast, Nat.add_sub_cancel, hsf]
      rcases (show sh = 0 ∨ sh = 1 by omega) with rfl | rfl <;>
        simp only [↓reduceIte, one_mul, neg_one_mul, Nat.zero_ne_one]
  have hsp : ∀ q ∈ range c ×ˢ range d,
      (sfSq p N ((@Nat.cast ℤ instNatCastInt (q.1 + 1)) - (2 * c : ℤ) * (q.2 : ℤ)) *
        (sfSq p N ((q.1 : ℤ) - (2 * c : ℤ) * (q.2 : ℤ)))⁻¹) ^ (e_ja q.1 q.2) =
      (sfSq p N ((@Nat.cast ℤ instNatCastInt (q.1 +
          1)) - (2 * c : ℤ) * (q.2 : ℤ))) ^ (e_ja q.1 q.2) *
        (sfSq p N ((@Nat.cast ℤ instNatCastInt (q.1 +
            0)) - (2 * c : ℤ) * (q.2 : ℤ))) ^ (-e_ja q.1 q.2) :=
    fun q _ => by rw [mul_zpow, inv_zpow, ← zpow_neg, add_zero]
  rw [prod_congr rfl hsp, prod_mul_distrib]
  have h1 := hshift 1 (le_refl 1); simp only [↓reduceIte, one_mul] at h1
  have h0 := hshift 0 (Nat.zero_le 1)
  simp only [Nat.zero_ne_one, ↓reduceIte, Nat.zero_le, true_and, add_zero,
    tsub_zero, neg_one_mul] at h0
  simp only [Nat.add_zero] at h0 ⊢
  rw [h1, h0, ← prod_mul_distrib]; refine prod_congr rfl fun t0 _ => ?_
  rw [← zpow_add₀ (sfSq_ne_zero Fact.out (Nat.mul_pos (two_pos_mul hc) hd) _)]; congr 1
  unfold jumpZ; dsimp only [e_ja]
  have c1' : (t0 % (2 * c) < c + 1) ↔ (t0 % (2 * c) ≤ c) := by omega
  have c2' : (t0 % (2 * c) < c) ↔ (t0 % (2 * c) ≤ c - 1) := by omega
  simp only [c1', c2']; split_ifs <;> ring1

private lemma phi_sq_sfSq {p c d c2 : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hc : 0 < c) (hd : 0 < d) (hco : c % 2 = 1) (hde : d % 2 = 0)
    (hcop : Nat.Coprime c d) (hcc2 : (c * c2) % (2 * d) = 1)
    (hpcd : c ^ 2 + 6 * c * d + d ^ 2 = p) (hcc1 : (c * (c2 % d)) % d = 1)
    (_hc1o : (c2 % d) % 2 = 1) (S : ℕ → ℤ)
    (hS_sja : ∀ m ∈ Icc 1 ((p - 1) / 2 - 1),
      S m = sjaZ p c d (c2 % d) (2 * c * m / p) (m : ℤ))
    (hsja_even : ∀ j a, Even (sjaZ p c d (c2 % d) j a))
    (hS_sum0 : ∑ m ∈ Icc 1 ((p - 1) / 2 - 1), S m = 0) :
    (∏ m ∈ Icc 1 ((p - 1) / 2 - 1), (m : ZMod p) ^ (S m)) ^ 2 = 1 := by
  let h := (p - 1) / 2
  let c1 := c2 % d
  have hh_pos : 0 < h := by have := hp.two_le; omega
  have hcp0 : c < p := by
    rw [← hpcd]; have : 6 * c * 1 ≤ 6 * c * d := Nat.mul_le_mul_left _ hd; omega
  have hdp0 : d < p := by
    rw [← hpcd]; have : 6 * (1 * d) ≤ 6 * c * d := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right d (by omega))
    omega
  have hdz : (d : ZMod p) ≠ 0 := (cd_lt_p hc hd hpcd).2.2.2.2
  -- Apply ap_interval_sq across j ∈ range c and ast ∈ range d, fold to vL, invoke vL_eq_vR!
  let N := 2 * c * d
  let M := c * d
  have hM : 0 < M := Nat.mul_pos hc hd
  have hN : 0 < N := Nat.mul_pos (two_pos_mul hc) hd
  have hN_eq : d * (2 * c) = N := by dsimp only [N]; ring1
  have hcopN : Nat.Coprime p N := hp.coprime_iff_not_dvd.2 fun hdvd => by
    rcases hp.dvd_mul.1 hdvd with h2c | hpd
    · rcases hp.dvd_mul.1 h2c with h2 | hpc
      · exact not_le_of_gt (cd_lt_p hc hd hpcd).1 (Nat.le_of_dvd two_pos h2)
      · exact not_le_of_gt (cd_lt_p hc hd hpcd).2.1 (Nat.le_of_dvd hc hpc)
    · have := Nat.le_of_dvd hd hpd; omega
  have hcop_pd : Nat.Coprime p d :=
    Nat.Coprime.coprime_dvd_right ⟨2 * c, by dsimp only [N]; ring1⟩ hcopN
  let T (j ast : ℕ) := (Icc 1 (p - 1)).filter fun m : ℕ =>
    j * p / (2 * c) < m ∧ m ≤ (j + 1) * p / (2 * c) ∧ m % d = (p * ast) % d
  have hpa_eq : ∀ ast : ℕ, (p * ast) % d = (c ^ 2 * ast) % d := fun ast => by
    rw [Nat.mul_mod, ← hpcd,
      show c ^ 2 + 6 * c * d + d ^ 2 = c ^ 2 + (6 * c + d) * d by ring1,
      Nat.add_mul_mod_self_right, ← Nat.mul_mod]
  have hsja_per : ∀ (j m : ℕ),
      sjaZ p c d c1 j (m : ℤ) = sjaZ p c d c1 j (@Nat.cast ℤ instNatCastInt (m % d)) :=
    fun j m => by
      have hm : (m : ℤ) % (d : ℤ) = (@Nat.cast ℤ instNatCastInt (m % d)) % (d : ℤ) := by
        rw [Int.natCast_emod, Int.emod_emod_of_dvd _ (dvd_refl _)]
      have e1 := partZ_mod_eq d c1 (j : ℤ) (bCut p c j) (m : ℤ) (bCut p c j)
        (@Nat.cast ℤ instNatCastInt (m % d)) rfl hm
      have e2 := partZ_mod_eq d c1 (@Nat.cast ℤ instNatCastInt (c - 1 - j))
        (bCut p c (c - 1 - j)) ((@Nat.cast ℤ instNatCastInt ((p - 1) / 2)) - (m : ℤ))
        (bCut p c (c - 1 - j))
        ((@Nat.cast ℤ instNatCastInt ((p - 1) / 2)) - (@Nat.cast ℤ instNatCastInt (m % d)))
        rfl (by rw [Int.sub_emod, hm, ← Int.sub_emod])
      unfold sjaZ pmZ; rw [e1, e2]
  have hT_sja : ∀ j ∈ range c, ∀ ast ∈ range d, ∀ m ∈ T j ast,
      m ≤ h ∧ (m < h → S m = sjaZ p c d c1 j (@Nat.cast ℤ instNatCastInt ((c ^ 2 * ast) % d))) := by
    intro j hj ast _ m hm
    rw [mem_range] at hj; simp only [T, mem_filter, mem_Icc] at hm
    have hmh : m ≤ h := le_trans hm.2.2.1 (le_trans
      (Nat.div_le_div_right (Nat.mul_le_mul_right p (Nat.add_one_le_of_lt hj)))
      (by rw [show c * p = c * (2 * h + 1) by congr 1; omega,
            show c * (2 * h + 1) = c + h * (2 * c) by ring1,
            Nat.add_mul_div_right _ _ (two_pos_mul hc),
            Nat.div_eq_of_lt (lt_two_mul_self hc), zero_add]))
    refine ⟨hmh, fun hlt => ?_⟩
    have hj_eq : 2 * c * m / p = j := by
      have hlo : j * p < 2 * c * m := (div_lt_mul' (two_pos_mul hc)).1 hm.2.1
      have hhi : 2 * c * m ≤ (j + 1) * p := by
        have := (Nat.le_div_iff_mul_le (two_pos_mul hc)).1 hm.2.2.1; linarith
      have hne : 2 * c * m ≠ (j + 1) * p := fun he => by
        rcases hp.dvd_mul.1 ⟨j + 1, by rw [he, mul_comm]⟩ with h2c | hpm
        · rcases hp.dvd_mul.1 h2c with h2 | hpc
          · exact not_le_of_gt (cd_lt_p hc hd hpcd).1 (Nat.le_of_dvd two_pos h2)
          · exact not_le_of_gt (cd_lt_p hc hd hpcd).2.1 (Nat.le_of_dvd hc hpc)
        · have := Nat.le_of_dvd hm.1.1 hpm; omega
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).2
        (lt_of_le_of_ne hhi hne))) ((Nat.le_div_iff_mul_le hp.pos).2 (le_of_lt hlo))
    rw [hS_sja m (mem_Icc.2 ⟨hm.1.1, by omega⟩), hj_eq, hsja_per, hm.2.2.2, hpa_eq]
  have hsja_h0 : sjaZ p c d c1 (c - 1) (@Nat.cast ℤ instNatCastInt (h % d)) = 0 := by
    rw [← hsja_per]; unfold sjaZ
    rw [Nat.sub_self (c - 1), sub_self, pmZ_total_zero hc hd hco hde hcop hcc1 hpcd]
    unfold pmZ bCut; simp only [range_zero, sum_empty, zero_mul, Nat.zero_div, Nat.cast_zero,
      partZ_self, add_zero, sub_self]
  let e_ja (j ast : ℕ) : ℤ := sjaZ p c d c1 j (@Nat.cast ℤ instNatCastInt ((c ^ 2 * ast) % d))
  have hast_inj : ∀ a₁ ∈ range d, ∀ a₂ ∈ range d, (p * a₁) % d = (p * a₂) % d → a₁ = a₂ := by
    intro a₁ h₁ a₂ h₂ he; rw [mem_range] at h₁ h₂
    rcases le_total a₁ a₂ with hle | hle
    · have hd1 : d ∣ p * (a₂ - a₁) := by
        rw [mul_tsub]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left p hle)).1 he
      by_cases hz : a₂ - a₁ = 0
      · omega
      · exact absurd (Nat.le_of_dvd (by omega) (hcop_pd.symm.dvd_of_dvd_mul_left hd1)) (by omega)
    · have hd1 : d ∣ p * (a₁ - a₂) := by
        rw [mul_tsub]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left p hle)).1 he.symm
      by_cases hz : a₁ - a₂ = 0
      · omega
      · exact absurd (Nat.le_of_dvd (by omega) (hcop_pd.symm.dvd_of_dvd_mul_left hd1)) (by omega)
  have hpart_T : ((range c ×ˢ range d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun q => T q.1 q.2) ∧
      (range c ×ˢ range d).biUnion (fun q => T q.1 q.2) = Icc 1 h := by
    refine ⟨fun ⟨j₁, a₁⟩ h₁ ⟨j₂, a₂⟩ h₂ hne => disjoint_left.2 fun m hm1 hm2 => hne ?_, ?_⟩
    · simp only [T, mem_filter] at hm1 hm2
      have hj : j₁ = j₂ := by
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact not_lt_of_ge (le_trans hm1.2.2.1
            (Nat.div_le_div_right (Nat.mul_le_mul_right p (Nat.add_one_le_of_lt hlt)))) hm2.2.1
        · exact not_lt_of_ge (le_trans hm2.2.2.1
            (Nat.div_le_div_right (Nat.mul_le_mul_right p (Nat.add_one_le_of_lt hgt)))) hm1.2.1
      exact Prod.ext hj (hast_inj a₁ (mem_product.1 h₁).2 a₂ (mem_product.1 h₂).2
        (hm1.2.2.2.symm.trans hm2.2.2.2))
    · ext m; simp only [mem_biUnion, mem_product, mem_range, T, mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨j, ast⟩, ⟨hj, hast⟩, hm⟩
        exact ⟨hm.1.1, (hT_sja j (mem_range.2 hj) ast (mem_range.2 hast) m
          (mem_filter.2 ⟨mem_Icc.2 hm.1, hm.2⟩)).1⟩
      · rintro ⟨hm1, hmh⟩
        have hsub : (range d).image (fun a => (p * a) % d) ⊆ range d := fun x hx => by
          rcases mem_image.1 hx with ⟨a, _, rfl⟩; exact mem_range.2 (Nat.mod_lt _ hd)
        have hsurj : (range d).image (fun a => (p * a) % d) = range d :=
          eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn fun a₁ h₁ a₂ h₂ h =>
            hast_inj a₁ h₁ a₂ h₂ h])
        rcases mem_image.1 (hsurj.symm ▸ mem_range.2 (Nat.mod_lt m hd)) with ⟨ast, hast, hpa⟩
        let j := 2 * c * m / p
        have h2mp : 2 * m < p := by omega
        have hj_lt : j < c := Nat.div_lt_of_lt_mul (by
          calc 2 * c * m = c * (2 * m) := by ring1
            _ < c * p := Nat.mul_lt_mul_of_pos_left h2mp hc
            _ = p * c := mul_comm c p)
        have hlo : j * p / (2 * c) < m := Nat.div_lt_of_lt_mul (by
          have hle0 : j * p ≤ 2 * c * m := by
            rw [mul_comm]; exact Nat.mul_div_le (2 * c * m) p
          have hne : j * p ≠ 2 * c * m := fun he => by
            rcases hp.dvd_mul.1 ⟨j, by rw [← he, mul_comm]⟩ with h2c | hpm
            · rcases hp.dvd_mul.1 h2c with h2 | hpc
              · exact not_le_of_gt (cd_lt_p hc hd hpcd).1 (Nat.le_of_dvd two_pos h2)
              · exact not_le_of_gt (cd_lt_p hc hd hpcd).2.1 (Nat.le_of_dvd hc hpc)
            · have := Nat.le_of_dvd hm1 hpm; omega
          exact lt_of_lt_of_eq (lt_of_le_of_ne hle0 hne) (by ring1))
        have hhi : m ≤ (j + 1) * p / (2 * c) := (Nat.le_div_iff_mul_le (two_pos_mul hc)).2 (by
          have h1 : p * j + 2 * c * m % p = 2 * c * m := Nat.div_add_mod (2 * c * m) p
          have h2 : 2 * c * m % p < p := Nat.mod_lt (2 * c * m) hp.pos
          have h3 : (j + 1) * p = p * j + p := by rw [add_mul, one_mul, mul_comm j p]
          have h4 : m * (2 * c) = 2 * c * m := by ring1
          omega)
        exact ⟨(j, ast), ⟨hj_lt, mem_range.1 hast⟩, ⟨hm1, by omega⟩, hlo, hhi, hpa.symm⟩
  have hSe_eq : ∀ q ∈ range c ×ˢ range d, ∀ m ∈ T q.1 q.2,
      (if m = h then 0 else S m) = e_ja q.1 q.2 := by
    intro ⟨j, ast⟩ hq m hm
    rcases mem_product.1 hq with ⟨hj, hast⟩
    by_cases hmh : m = h
    · subst hmh; rw [if_pos rfl]
      have hjc : j = c - 1 := by
        rw [mem_range] at hj; simp only [T, mem_filter] at hm
        by_contra hne
        have : (j + 1) * p / (2 * c) < h := by
          have hle : j + 1 ≤ c - 1 := by omega
          have : (j + 1) * p < 2 * c * h := by
            have : (c - 1) * p < 2 * c * h := by
              have ep : 2 * (h : ℤ) + 1 = (p : ℤ) := by omega
              have ec : (c : ℤ) < (p : ℤ) := by exact_mod_cast hcp0
              zify [hc]; linarith [congrArg ((c : ℤ) * ·) ep]
            exact lt_of_le_of_lt (Nat.mul_le_mul_right p hle) this
          exact Nat.div_lt_of_lt_mul (by linarith)
        omega
      dsimp only [e_ja]
      have hmd : h % d = p * ast % d := (mem_filter.1 hm).2.2.2
      rw [hjc, ← hpa_eq, ← hmd, hsja_h0]
    · rw [if_neg hmh]
      have h1 := hT_sja j hj ast hast m hm
      exact h1.2 (lt_of_le_of_ne h1.1 hmh)
  have hd_exp0 : ∑ q ∈ range c ×ˢ range d, ((T q.1 q.2).card : ℤ) * e_ja q.1 q.2 = 0 := by
    have : ∀ q ∈ range c ×ˢ range d, ((T q.1 q.2).card : ℤ) * e_ja q.1 q.2 =
        ∑ m ∈ T q.1 q.2, (if m = h then 0 else S m) := fun q hq => by
      rw [sum_congr rfl (hSe_eq q hq), sum_const, nsmul_eq_mul]
    rw [sum_congr rfl this, ← sum_biUnion hpart_T.1, hpart_T.2,
      show Icc 1 h = Icc 1 (h - 1 + 1) by rw [Nat.sub_add_cancel hh_pos],
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 (h - 1)),
      Nat.sub_add_cancel hh_pos, if_pos rfl, add_zero,
      sum_congr rfl (fun m hm => if_neg (by have := (mem_Icc.1 hm).2; omega)), hS_sum0]
  have hphi2_prod : (∏ m ∈ Icc 1 (h - 1), (m : ZMod p) ^ (S m)) ^ 2 =
      ∏ q ∈ range c ×ˢ range d,
        (sfSq p N ((@Nat.cast ℤ instNatCastInt (q.1 + 1)) - (2 * c : ℤ) * (q.2 : ℤ)) *
          (sfSq p N ((q.1 : ℤ) - (2 * c : ℤ) * (q.2 : ℤ)))⁻¹) ^ (e_ja q.1 q.2) := by
    have h1 : (∏ m ∈ Icc 1 (h - 1), (m : ZMod p) ^ (S m)) =
        ∏ q ∈ range c ×ˢ range d, (∏ m ∈ T q.1 q.2, (m : ZMod p)) ^ (e_ja q.1 q.2) := by
      have : ∀ q ∈ range c ×ˢ range d, (∏ m ∈ T q.1 q.2, (m : ZMod p)) ^ (e_ja q.1 q.2) =
          ∏ m ∈ T q.1 q.2, (m : ZMod p) ^ (if m = h then 0 else S m) := fun q hq => by
        have hpz : ∀ (z : ℤ), (∏ m ∈ T q.1 q.2, (m : ZMod p)) ^ z =
            ∏ m ∈ T q.1 q.2, (m : ZMod p) ^ z := fun z => by
          cases z with
          | ofNat n => simp only [Int.ofNat_eq_natCast, zpow_natCast, prod_pow]
          | negSucc n => simp only [zpow_negSucc, prod_inv_distrib, prod_pow]
        rw [hpz]; exact prod_congr rfl fun m hm => by rw [hSe_eq q hq m hm]
      rw [prod_congr rfl this, ← prod_biUnion hpart_T.1, hpart_T.2,
        show Icc 1 h = Icc 1 (h - 1 + 1) by rw [Nat.sub_add_cancel hh_pos],
        Finset.prod_Icc_succ_top (Nat.le_add_left 1 (h - 1)),
        Nat.sub_add_cancel hh_pos, if_pos rfl, zpow_zero, mul_one]
      exact prod_congr rfl fun m hm => by rw [if_neg (by have := (mem_Icc.1 hm).2; omega)]
    have hstep : ∀ q ∈ range c ×ˢ range d,
        ((∏ m ∈ T q.1 q.2, (m : ZMod p)) ^ 2) ^ (e_ja q.1 q.2) =
        (((d : ZMod p) ^ 2)) ^ (((T q.1 q.2).card : ℤ) * e_ja q.1 q.2) *
          (sfSq p N ((@Nat.cast ℤ instNatCastInt (q.1 + 1)) - (2 * c : ℤ) * (q.2 : ℤ)) *
            (sfSq p N ((q.1 : ℤ) - (2 * c : ℤ) * (q.2 : ℤ)))⁻¹) ^ (e_ja q.1 q.2) := by
      intro ⟨j, ast⟩ hq; rcases mem_product.1 hq with ⟨hj, hast⟩
      rw [mem_range] at hj hast
      have hap := ap_interval_sq hp hp8 hd (two_pos_mul hc) (hN_eq.symm ▸ hcopN)
        (Nat.lt_succ_self j) (by omega : j + 1 ≤ 2 * c) (Nat.mod_lt (p * ast) hd) hast rfl
      simp only [hN_eq] at hap
      change ((∏ m ∈ T j ast, (m : ZMod p)) ^ 2) ^ (e_ja j ast) = _
      rw [hap]
      have hev : Even (e_ja j ast) := hsja_even j _
      have hpm : ∀ b : Prop, [Decidable b] →
          ((if b then (-1 : ZMod p) else 1)) ^ (e_ja j ast) = 1 := fun b _ => by
        rcases hev with ⟨k, hk⟩; rw [hk, ← two_mul, zpow_mul]
        split_ifs <;> simp only [zpow_two, neg_mul, one_mul, neg_neg, one_zpow]
      rw [show ((d : ZMod p) ^ 2) ^ (T j ast).card *
          (if 2 * (j + 1 + 2 * c * ((d - ast) % d)) = N then (-1 : ZMod p) else 1) *
          (if 2 * (j + 2 * c * ((d - ast) % d)) = N then -1 else 1) *
          sfSq p N ((@Nat.cast ℤ instNatCastInt (j +
              1)) - (@Nat.cast ℤ instNatCastInt (2 * c)) * (ast : ℤ)) *
          (sfSq p N ((j : ℤ) - (@Nat.cast ℤ instNatCastInt (2 * c)) * (ast : ℤ)))⁻¹ =
          ((d : ZMod p) ^ 2) ^ (T j ast).card *
          (if 2 * (j + 1 + 2 * c * ((d - ast) % d)) = N then -1 else 1) *
          (if 2 * (j + 2 * c * ((d - ast) % d)) = N then -1 else 1) *
          (sfSq p N ((@Nat.cast ℤ instNatCastInt (j + 1)) - (2 * c : ℤ) * (ast : ℤ)) *
            (sfSq p N ((j : ℤ) - (2 * c : ℤ) * (ast : ℤ)))⁻¹) by push_cast; ring1,
        mul_zpow, mul_zpow, mul_zpow, hpm, hpm, mul_one, mul_one,
        ← zpow_natCast ((d : ZMod p) ^ 2), ← zpow_mul]
    have hsq : ∀ q ∈ range c ×ˢ range d,
        ((∏ m ∈ T q.1 q.2, (m : ZMod p)) ^ (e_ja q.1 q.2)) ^ 2 =
        ((∏ m ∈ T q.1 q.2, (m : ZMod p)) ^ 2) ^ (e_ja q.1 q.2) := fun q _ => by
      rw [← zpow_natCast _ 2, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_mul, mul_comm]
    rw [h1, ← prod_pow, prod_congr rfl hsq, prod_congr rfl hstep, prod_mul_distrib,
      prod_zpow_eq_zpow_sum (pow_ne_zero 2 hdz), hd_exp0, zpow_zero, one_mul]
  -- Reindex q = (j, ast) to t ∈ range N and apply prod_sfSq_fold + vL_eq_vR + rhs_sfSq_prod!
  have hreidx : (∏ q ∈ range c ×ˢ range d,
      (sfSq p N ((@Nat.cast ℤ instNatCastInt (q.1 + 1)) - (2 * c : ℤ) * (q.2 : ℤ)) *
        (sfSq p N ((q.1 : ℤ) - (2 * c : ℤ) * (q.2 : ℤ)))⁻¹) ^ (e_ja q.1 q.2)) =
      ∏ t0 ∈ range N, (sfSq p N (t0 : ℤ)) ^ (jumpZ p c d c1 t0) :=
    phi_sq_reidx hc hd hcc1
  rw [hphi2_prod, hreidx, show N = 2 * M by dsimp only [N, M]; ring1, prod_sfSq_fold hp hM]
  have heq_vr : ∀ t ∈ Icc 1 (M - 1),
      (sfSq p (2 * M) (t : ℤ)) ^ (jumpZ p c d c1 t - jumpZ p c d c1 (2 * M - t)) =
      (sfSq p (2 * c * d) (t : ℤ)) ^ (vR c d t) := fun t ht => by
    rw [mem_Icc] at ht
    have hv := vL_eq_vR hc hd hco hde hcop hcc2 hpcd ht.1 (by dsimp only [M] at ht; omega)
    rw [show 2 * M = 2 * c * d by dsimp only [M]; ring1]; congr 1
  rw [prod_congr rfl heq_vr]; exact rhs_sfSq_prod hp hp8 hc hd hco hde hcop hpcd


private lemma phi_sum_eps {p c d c1 : ℕ} (hp : p.Prime) [Fact p.Prime]
    (hc : 0 < c) (hd : 0 < d) (hde : d % 2 = 0)
    (hcc1 : (c * c1) % d = 1) (hc1o : c1 % 2 = 1) (hpcd : c ^ 2 + 6 * c * d + d ^ 2 = p)
    (hcz : (c : ZMod p) ≠ 0) (hdz : (d : ZMod p) ≠ 0) (hh_pos : 0 < (p - 1) / 2) :
    let h := (p - 1) / 2
    let uinv : ZMod p := (c : ZMod p) * ((d : ZMod p))⁻¹
    let eps (r : ℕ) : ℤ := if (uinv * (r : ZMod p)).val ≤ h then 1 else -1
    ∀ m ≤ h, ∑ r ∈ Icc 1 m, eps r = pmZ p c d c1 (2 * c * m / p) (m : ℤ) := by
  intro h uinv eps
  have h2cp : 2 * c < p := by
    have : 6 * c ≤ 6 * c * d := Nat.le_mul_of_pos_right (6 * c) hd; omega
  have heps_ff : ∀ r ∈ Icc 1 h,
      eps r = ffZ d c1 ((@Nat.cast ℤ instNatCastInt (2 * c * r / p))) (r : ℤ) := by
    intro r hr; rw [mem_Icc] at hr
    set t := (tauZ d c1 (r : ℤ)).toNat
    have ht_eq : (t : ℤ) = tauZ d c1 (r : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 (ne_of_gt hd)))
    have ht_lt : t < d := by
      have h1 := Int.emod_lt_of_pos (-(c1 : ℤ) * (r : ℤ)) (by exact_mod_cast hd : (0 : ℤ) < (d : ℤ))
      have h2 := Int.emod_nonneg (-(c1 : ℤ) * (r : ℤ)) (by omega : (d : ℤ) ≠ 0)
      dsimp only [t]; unfold tauZ; omega
    have hdvd : d ∣ c * r + p * t := by
      rw [← Int.ofNat_dvd]; push_cast; rw [ht_eq]
      have h1 : (d : ℤ) ∣ (p : ℤ) - (c : ℤ) ^ 2 :=
        ⟨6 * (c : ℤ) + (d : ℤ), by rw [← hpcd]; push_cast; ring1⟩
      have h2 : (d : ℤ) ∣ tauZ d c1 (r : ℤ) + (c1 : ℤ) * (r : ℤ) :=
        ⟨-((-(c1 : ℤ) * (r : ℤ)) / (d : ℤ)), by
          unfold tauZ; linarith [Int.mul_ediv_add_emod (-(c1 : ℤ) * (r : ℤ)) (d : ℤ)]⟩
      have h3 : (d : ℤ) ∣ (c : ℤ) * (c1 : ℤ) - 1 :=
        ⟨(@Nat.cast ℤ instNatCastInt (c * c1 / d)), by
          have hz : (c : ℤ) * (c1 : ℤ) = (d : ℤ) * (@Nat.cast ℤ instNatCastInt (c * c1 / d)) + 1 :=
              by
            exact_mod_cast (Nat.div_add_mod (c * c1) d).symm.trans (by rw [hcc1])
          linarith⟩
      rcases h1 with ⟨u1, hu1⟩; rcases h2 with ⟨u2, hu2⟩; rcases h3 with ⟨u3, hu3⟩
      exact ⟨u1 * tauZ d c1 (r : ℤ) + (c : ℤ) ^ 2 * u2 - (c : ℤ) * (r : ℤ) * u3, by
        linear_combination tauZ d c1 (r : ℤ) * hu1 + (c : ℤ) ^ 2 * hu2 -
          (c : ℤ) * (r : ℤ) * hu3⟩
    let x := (c * r + p * t) / d
    have hdx : d * x = c * r + p * t := Nat.mul_div_cancel' hdvd
    have hval : (uinv * (r : ZMod p)).val = x % p := by
      have hz : (x : ZMod p) = uinv * (r : ZMod p) := by
        apply mul_left_cancel₀ hdz
        have := congrArg (fun n : ℕ => (n : ZMod p)) hdx
        simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_mul, add_zero] at this
        rw [this]
        dsimp only [uinv]
        calc (c : ZMod p) * (r : ZMod p)
            = (c : ZMod p) * ((d : ZMod p) * (d : ZMod p)⁻¹) * (r : ZMod p) := by
                rw [mul_inv_cancel₀ hdz, mul_one]
          _ = (d : ZMod p) * ((c : ZMod p) * (d : ZMod p)⁻¹ * (r : ZMod p)) := by ring1
      rw [← hz, ZMod.val_natCast]
    have hx_ne0 : x % p ≠ 0 := by
      rw [← hval]; intro h0
      have hz : uinv * (r : ZMod p) = 0 := (ZMod.val_eq_zero _).1 h0
      have hr0 : (r : ZMod p) ≠ 0 := hp8_h_ne0 hr.1 hr.2
      exact mul_ne_zero (mul_ne_zero hcz (inv_ne_zero hdz)) hr0 hz
    have hq_iff : x % p ≤ h ↔ (2 * x / p) % 2 = 0 := by
      set q := x / p; set s := x % p
      have hxs : x = s + q * p := by
        have h0 := Nat.div_add_mod x p; dsimp only [s, q]; rw [mul_comm] at h0; omega
      have hs_lt : s < p := Nat.mod_lt x hp.pos
      by_cases hle : s ≤ h
      · have : 2 * x / p = 2 * q := by
          rw [hxs, show 2 * (s + q * p) = 2 * s + (2 * q) * p by ring1,
            Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
        simp only [hle, this, Nat.mul_mod_right]
      · have : 2 * x / p = 2 * q + 1 := by
          rw [hxs, show 2 * (s + q * p) =
              (2 * s - p) + (2 * q + 1) * p by zify [show p ≤ 2 * s by omega]; ring1,
            Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
        simp only [hle, this, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.one_mod, one_ne_zero]
    have hdiv_eq : 2 * x / p = (2 * c * r / p + 2 * t) / d := by
      have : 2 * x = (2 * c * r + 2 * t * p) / d := by
        have : d * (2 * x) = 2 * c * r + 2 * t * p := by linarith
        rw [← this, Nat.mul_div_cancel_left _ hd]
      rw [this, Nat.div_div_eq_div_mul, mul_comm d p, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ hp.pos]
    have hff : (((@Nat.cast ℤ instNatCastInt (2 * c * r / p)) + 2 * tauZ d c1 (r : ℤ)) / (d : ℤ)) =
        (@Nat.cast ℤ instNatCastInt (2 * x / p)) := by
      rw [← ht_eq, hdiv_eq]; push_cast; rfl
    dsimp only [eps]; unfold ffZ; rw [hval, hff]; unfold m1
    by_cases hle : x % p ≤ h
    · rw [if_pos hle, if_pos (by have := hq_iff.1 hle; omega)]
    · rw [if_neg hle, if_neg (by have := mt hq_iff.2 hle; omega)]
  -- Partial sum ∑_{r=1}^m eps r = pmZ p c d c1 (2*c*m/p) m for 0 ≤ m ≤ h
  have hsum_eps : ∀ m ≤ h, ∑ r ∈ Icc 1 m, eps r =
      pmZ p c d c1 (2 * c * m / p) (m : ℤ) := by
    intro m hm
    set j := 2 * c * m / p
    have hj_lt : j < c := by
      by_cases hm0 : m = 0
      · subst hm0; simp only [j, mul_zero, Nat.zero_div, hc]
      · exact Nat.div_lt_of_lt_mul (by
          rw [show 2 * c * m = c * (2 * m) by ring1, mul_comm p c]
          exact Nat.mul_lt_mul_of_pos_left (by omega) hc)
    have hbc_iff : ∀ k r : ℕ, 1 ≤ r → r ≤ h → (2 * c * r / p = k ↔
        k * p / (2 * c) < r ∧ r ≤ (k + 1) * p / (2 * c)) := fun k r hr1 hrh => by
      have h1 : k * p / (2 * c) < r ↔ k * p < 2 * c * r := div_lt_mul' (two_pos_mul hc)
      have h2 : r ≤ (k + 1) * p / (2 * c) ↔ 2 * c * r ≤ (k + 1) * p :=
        (Nat.le_div_iff_mul_le (two_pos_mul hc)).trans ⟨fun e => by linarith, fun e => by linarith⟩
      have hne : 2 * c * r ≠ k * p := fun he => by
        have hdvd : p ∣ 2 * c * r := ⟨k, by linarith⟩
        rcases hp.dvd_mul.1 hdvd with h2c | hpr
        · rcases hp.dvd_mul.1 h2c with h2 | hpc
          · exact not_le_of_gt (cd_lt_p hc hd hpcd).1 (Nat.le_of_dvd two_pos h2)
          · exact not_le_of_gt (cd_lt_p hc hd hpcd).2.1 (Nat.le_of_dvd hc hpc)
        · have := Nat.le_of_dvd hr1 hpr; omega
      have hne1 : 2 * c * r ≠ (k + 1) * p := fun he => by
        rcases hp.dvd_mul.1 ⟨k + 1, by rw [he, mul_comm]⟩ with h2c | hpr
        · rcases hp.dvd_mul.1 h2c with h2 | hpc
          · exact not_le_of_gt (cd_lt_p hc hd hpcd).1 (Nat.le_of_dvd two_pos h2)
          · exact not_le_of_gt (cd_lt_p hc hd hpcd).2.1 (Nat.le_of_dvd hc hpc)
        · have := Nat.le_of_dvd hr1 hpr; omega
      rw [h1, h2]; constructor
      · rintro rfl
        have := Nat.div_add_mod (2 * c * r) p; have := Nat.mod_lt (2 * c * r) hp.pos
        set q0 := 2 * c * r / p; set r0 := 2 * c * r % p
        have h0 : r0 < p := Nat.mod_lt _ hp.pos
        have h0p : 0 < r0 := Nat.pos_of_ne_zero fun ez => by
          rcases hp.dvd_mul.1 (Nat.dvd_of_mod_eq_zero ez) with h2c | hpr
          · have := Nat.le_of_dvd (two_pos_mul hc) h2c; omega
          · exact absurd (Nat.le_of_dvd hr1 hpr) (by omega)
        have h1 : q0 * p + r0 = 2 * c * r := by rw [mul_comm]; exact Nat.div_add_mod _ _
        have h2' : (q0 + 1) * p = q0 * p + p := by ring1
        omega
      · rintro ⟨hlo, hhi⟩
        have hlt1 : 2 * c * r < (k + 1) * p := lt_of_le_of_ne hhi hne1
        exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).2 hlt1))
          ((Nat.le_div_iff_mul_le hp.pos).2 (le_of_lt hlo))
    have hseg : ∀ (k a b : ℕ), a ≤ b →
        ∑ r ∈ Icc (a + 1) b, ffZ d c1 (k : ℤ) (r : ℤ) = partZ d c1 (k : ℤ) (a : ℤ) (b : ℤ) := by
      intro k a b hab
      have hb' : ∑ r ∈ Icc (a + 1) b, ffZ d c1 (k : ℤ) (r : ℤ) =
          ∑ x ∈ Icc 1 (b - a), ffZ d c1 (k : ℤ) ((a : ℤ) + (x : ℤ)) :=
        by
          conv_lhs => rw [show b = a + (b - a) from (Nat.add_sub_of_le hab).symm]
          exact (sum_icc_shift a (b - a) _).trans
            (sum_congr rfl fun _ _ => by rw [Nat.cast_add])
      rw [hb', sum_ffZ_Icc hd hde hc1o,
          show (a : ℤ) + (@Nat.cast ℤ instNatCastInt (b - a)) = (b : ℤ) by omega]
    have hbc_le : j * p / (2 * c) ≤ m := by
      by_cases hj0 : j = 0
      · simp only [hj0, zero_mul, Nat.zero_div, Nat.zero_le]
      · have h1 : j * p ≤ 2 * c * m := by rw [mul_comm]; exact Nat.mul_div_le (2 * c * m) p
        exact (Nat.div_le_iff_le_mul_add_pred (by omega)).2 (by omega)
    have hpart_j : ∀ n ≤ j, ∑ r ∈ Icc 1 (n * p / (2 * c)), eps r =
        ∑ k ∈ range n, partZ d c1 (k : ℤ) (bCut p c k) (bCut p c (k + 1)) := by
      intro n; induction n with
      | zero => intro _; simp only [zero_mul, Nat.zero_div,
          Icc_eq_empty_of_lt Nat.zero_lt_one, range_zero, sum_empty]
      | succ n ih =>
        intro hn
        have hle1 : n * p / (2 * c) ≤ (n + 1) * p / (2 * c) :=
          Nat.div_le_div_right (Nat.mul_le_mul_right p (by omega))
        have hle2 : (n + 1) * p / (2 * c) ≤ m :=
          le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right p hn)) hbc_le
        have hmono : n * p / (2 * c) ≤ (n + 1) * p / (2 * c) :=
          Nat.div_le_div_right (Nat.mul_le_mul_right p (Nat.le_succ n))
        have hsp := icc_split hmono
        rw [hsp, sum_union (icc_disj (n * p / (2 * c)) ((n + 1) * p / (2 * c))),
          ih (le_of_lt hn), sum_range_succ]; congr 1
        have hc' : ∀ r ∈ Icc (n * p / (2 * c) + 1) ((n + 1) * p / (2 * c)),
            eps r = ffZ d c1 (n : ℤ) (r : ℤ) := fun r hr => by
          rw [mem_Icc] at hr
          have hr1 : 1 ≤ r := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hr.1)
          have hr2 : r ≤ h := le_trans hr.2 (le_trans hle2 hm)
          rw [heps_ff r (mem_Icc.2 ⟨hr1, hr2⟩),
            (hbc_iff n r (by omega) hr2).2 ⟨Nat.lt_of_succ_le hr.1, hr.2⟩]
        rw [sum_congr rfl hc', hseg n _ _ hle1]; rfl
    have hsp := icc_split hbc_le
    rw [hsp, sum_union (icc_disj (j * p / (2 * c)) m),
      hpart_j j (le_refl j)]; unfold pmZ; congr 1
    have hc' : ∀ r ∈ Icc (j * p / (2 * c) + 1) m, eps r = ffZ d c1 (j : ℤ) (r : ℤ) := fun r hr => by
      rw [mem_Icc] at hr
      have hm_le : m ≤ (j + 1) * p / (2 * c) := (Nat.le_div_iff_mul_le (two_pos_mul hc)).2 (by
        have h1 : p * j + 2 * c * m % p = 2 * c * m := Nat.div_add_mod (2 * c * m) p
        have h2 : 2 * c * m % p < p := Nat.mod_lt (2 * c * m) hp.pos
        have h3 : (j + 1) * p = p * j + p := by ring1
        rw [mul_comm m]; omega)
      have hr1 : 1 ≤ r := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hr.1)
      have hr2 : r ≤ h := le_trans hr.2 hm
      rw [heps_ff r (mem_Icc.2 ⟨hr1, hr2⟩),
        (hbc_iff j r (by omega) hr2).2 ⟨Nat.lt_of_succ_le hr.1, le_trans hr.2 hm_le⟩]
    rw [sum_congr rfl hc', hseg j _ _ hbc_le]; rfl
  exact hsum_eps

private lemma phi_S_sja {p c d c1 : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    (hc : 0 < c) (hd : 0 < d) (hpcd : c ^ 2 + 6 * c * d + d ^ 2 = p)
    (eps : ℕ → ℤ) (htot0 : ∑ r ∈ Icc 1 ((p - 1) / 2), eps r = 0)
    (hsum_eps : ∀ m ≤ (p - 1) / 2,
      ∑ r ∈ Icc 1 m, eps r = pmZ p c d c1 (2 * c * m / p) (m : ℤ)) :
    ∀ m ∈ Icc 1 ((p - 1) / 2 - 1),
      (∑ r ∈ Icc 1 m, (eps r + eps ((p - 1) / 2 + 1 - r))) =
        sjaZ p c d c1 (2 * c * m / p) (m : ℤ) := by
  let h := (p - 1) / 2
  intro m hm; rw [mem_Icc] at hm
  have hrev : ∑ r ∈ Icc 1 m, eps (h + 1 - r) = -∑ r ∈ Icc 1 (h - m), eps r := by
    have hsp : Icc 1 h = Icc 1 (h - m) ∪ Icc (h - m + 1) h := icc_split (Nat.sub_le h m)
    have h1 := htot0; rw [hsp, sum_union (icc_disj _ _)] at h1
    have hb : ∑ r ∈ Icc 1 m, eps (h + 1 - r) = ∑ u ∈ Icc (h - m + 1) h, eps u :=
      sum_icc_rev_tail _ (by omega)
    linarith
  have hcp' : c < p := by
    rw [← hpcd]; have : 6 * c * 1 ≤ 6 * c * d := Nat.mul_le_mul_left _ hd; omega
  have hnd : ¬p ∣ 2 * c * m := fun hdvd => by
    rcases hp.dvd_mul.1 hdvd with h2c | hpm
    · rcases hp.dvd_mul.1 h2c with h2 | hpc
      · exact not_le_of_gt (cd_lt_p hc hd hpcd).1 (Nat.le_of_dvd two_pos h2)
      · exact not_le_of_gt (cd_lt_p hc hd hpcd).2.1 (Nat.le_of_dvd hc hpc)
    · have := Nat.le_of_dvd hm.1 hpm; omega
  have hrm : 0 < 2 * c * m % p := Nat.pos_of_ne_zero fun e => hnd (Nat.dvd_of_mod_eq_zero e)
  have hcp' : c < p := by
    rw [← hpcd]; have h1' : 6 * c * 1 ≤ 6 * c * d := Nat.mul_le_mul_left _ hd; omega
  have hrm_ge : c < 2 * c * m % p + p := by omega
  have hsum : 2 * c * m + 2 * c * (h - m) = c * p - c := by
    have hp' : 2 * h + 1 = p := by omega
    zify [le_trans hm.2 (Nat.sub_le h 1), show c ≤ c * p from Nat.le_mul_of_pos_right c hp.pos]
    linear_combination (c : ℤ) * (by exact_mod_cast hp' : 2 * (h : ℤ) + 1 = (p : ℤ))
  set q := 2 * c * m / p; set r := 2 * c * m % p
  have hq_le : q ≤ c - 1 :=
    Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul (by
      have h2m : 2 * m < p := by omega
      calc 2 * c * m = c * (2 * m) := by ring1
        _ < c * p := Nat.mul_lt_mul_of_pos_left h2m hc
        _ = p * c := mul_comm c p))
  have hr_lt : r < p := Nat.mod_lt _ hp.pos
  have hrc : r ≠ p - c := fun he => by
    have : p ∣ 2 * m + 1 := by
      have hdv : p ∣ c * (2 * m + 1) := ⟨q + 1, by
        have hdm : p * q + r = 2 * c * m := Nat.div_add_mod (2 * c * m) p
        have hrc' : r + c = p := by omega
        calc c * (2 * m + 1) = 2 * c * m + c := by ring1
          _ = p * q + (r + c) := by rw [← hdm]; ring1
          _ = p * (q + 1) := by rw [hrc']; ring1⟩
      exact (hp.coprime_iff_not_dvd.2 fun hpc =>
        absurd (Nat.le_of_dvd hc hpc) (by omega)).dvd_of_dvd_mul_left hdv
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  by_cases hgt : p - c < r
  · have hq1 : q + 1 ≤ c - 1 := by
      by_contra hbad
      have hqc : q = c - 1 := by omega
      have hdm : p * q + r = 2 * c * m := Nat.div_add_mod (2 * c * m) p
      have hmle : 2 * c * m ≤ 2 * c * (h - 1) := Nat.mul_le_mul_left (2 * c) hm.2
      have hgt2 : p * (c - 1) + (p - c) < 2 * c * m := by rw [← hdm, ← hqc]; omega
      have hhi2 : 2 * c * (h - 1) < p * (c - 1) + (p - c) := by
        have hp2h : p = 2 * h + 1 := by omega
        have hh1 : 1 ≤ h := by omega
        have hlhs : 2 * c * (h - 1) + 3 * c = c * p := by
          zify [hh1]; rw [show (p : ℤ) = 2 * (h : ℤ) + 1 by exact_mod_cast hp2h]; ring1
        have hrhs : p * (c - 1) + (p - c) + c = c * p := by
          have : p * (c - 1) + p = c * p := by
            cases c with | zero => omega | succ c' => simp only [Nat.add_sub_cancel]; ring1
          omega
        omega
      omega
    have he : 2 * c * (h - m) = (2 * p - c - r) + (c - 2 - q) * p := by
      have hqm : p * q + r = 2 * c * m := Nat.div_add_mod (2 * c * m) p
      have h2p : (c - 2 - q) * p + (p * q + 2 * p) = c * p := by
        have e1 : (q + 2) * p = p * q + 2 * p := by ring1
        have e2 : c - 2 - q + (q + 2) = c := by omega
        rw [← e1, ← add_mul, e2]
      have hpr : 2 * p - c - r + (c + r) = 2 * p := by omega
      have hccp : c ≤ c * p := Nat.le_mul_of_pos_right c hp.pos
      omega
    have hdv : 2 * c * (h - m) / p = c - 2 - q := by
      rw [he, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
    have hbc_eq : bCut p c (c - 1 - q) = (@Nat.cast ℤ instNatCastInt (h - m)) := by
      unfold bCut; congr 1
      have : (c - 1 - q) * p = (r - (p - c)) + (h - m) * (2 * c) := by
        have hqm : p * q + r = 2 * c * m := Nat.div_add_mod (2 * c * m) p
        zify [hc, le_of_lt hgt, le_of_lt hcp', hq_le, le_trans hm.2 (Nat.sub_le h 1),
          show c ≤ c * p from Nat.le_mul_of_pos_right c hp.pos] at hsum hqm ⊢
        linarith
      rw [this, Nat.add_mul_div_right _ _ (two_pos_mul hc),
          Nat.div_eq_of_lt (lt_two_mul_of_lt (by omega)), zero_add]
    have hpm_eq : pmZ p c d c1 (c - 2 - q) (@Nat.cast ℤ instNatCastInt (h - m)) =
        pmZ p c d c1 (c - 1 - q) (@Nat.cast ℤ instNatCastInt (h - m)) := by
      unfold pmZ
      have he1 : c - 1 - q = (c - 2 - q) + 1 := by omega
      rw [he1, sum_range_succ, ← he1, hbc_eq, partZ_self, add_zero]
    rw [sum_add_distrib, hrev, hsum_eps m (by omega), hsum_eps (h - m) (by omega),
      hdv, hpm_eq, Nat.cast_sub (le_trans hm.2 (Nat.sub_le h 1))]; rfl
  · have he : 2 * c * (h - m) = (p - c - r) + (c - 1 - q) * p := by
      have hqm : p * q + r = 2 * c * m := Nat.div_add_mod (2 * c * m) p
      zify [hc, show r ≤ p - c by omega, le_of_lt hcp', hq_le, le_trans hm.2 (Nat.sub_le h 1),
        show c ≤ c * p from Nat.le_mul_of_pos_right c hp.pos] at hsum hqm ⊢
      linarith
    have hdv : 2 * c * (h - m) / p = c - 1 - q := by
      rw [he, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
    rw [sum_add_distrib, hrev, hsum_eps m (by omega), hsum_eps (h - m) (by omega),
      hdv, Nat.cast_sub (le_trans hm.2 (Nat.sub_le h 1))]; rfl

private lemma phi_sq_eq_one {p c d : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hc : 0 < c) (hd : 0 < d) (hco : c % 2 = 1) (hde : d % 2 = 0)
    (hcop : Nat.Coprime c d) (hpcd : c ^ 2 + 6 * c * d + d ^ 2 = p) :
    let h := (p - 1) / 2
    let uinv : ZMod p := (c : ZMod p) * ((d : ZMod p))⁻¹
    let Rp := (Icc 1 h).filter fun r : ℕ => (uinv * (r : ZMod p)).val ≤ h
    let Rm := (Icc 1 h).filter fun r : ℕ => h < (uinv * (r : ZMod p)).val
    Rp.card = (p - 1) / 4 ∧ Rm.card = (p - 1) / 4 ∧
      ((∏ r ∈ Rp, ((Nat.choose (h - 1) (r - 1) : ℕ) : ZMod p)) *
        (∏ s ∈ Rm, ((Nat.choose (h - 1) (s - 1) : ℕ) : ZMod p))⁻¹) ^ 2 = 1 := by
  intro h uinv Rp Rm
  have hh_pos : 0 < h := by have := hp.two_le; omega
  obtain ⟨_, _, _, hcz, hdz⟩ := cd_lt_p hc hd hpcd
  have hcop2d : Nat.Coprime c (2 * d) :=
    (Nat.coprime_two_right.2 (Nat.odd_iff.2 hco)).mul_right hcop
  obtain ⟨c2, hcc2⟩ : ∃ c2 : ℕ, (c * c2) % (2 * d) = 1 := by
    let g := Nat.gcdA c (2 * d)
    have hbez : (c : ℤ) * g + (2 * (d : ℤ)) * Nat.gcdB c (2 * d) = 1 := by
      have := Nat.gcd_eq_gcd_ab c (2 * d); rw [hcop2d.gcd_eq_one] at this
      push_cast at this ⊢; linarith
    refine ⟨(g % (2 * (d : ℤ))).toNat, ?_⟩
    have hg0 : 0 ≤ g % (2 * (d : ℤ)) :=
      Int.emod_nonneg _ (mul_ne_zero two_ne_zero (Int.natCast_ne_zero.2 (ne_of_gt hd)))
    have he : (@Nat.cast ℤ instNatCastInt (c * (g % (2 * (d : ℤ))).toNat)) % (2 * (d : ℤ)) = 1 := by
      push_cast; rw [Int.toNat_of_nonneg hg0, Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl _),
        ← Int.mul_emod, show (c : ℤ) * g = 1 + (-Nat.gcdB c (2 * d)) * (2 * (d : ℤ)) by linarith,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    exact_mod_cast he
  let c1 := c2 % d
  have hcc1 : (c * c1) % d = 1 := by
    have := congrArg (· % d) ((Nat.div_add_mod (c * c2) (2 * d)).symm.trans (by rw [hcc2]))
    rw [show 2 * d * (c * c2 / (2 * d)) + 1 = 1 + (2 * (c * c2 / (2 * d))) * d by ring1,
      Nat.add_mul_mod_self_right] at this
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, this, Nat.mod_eq_of_lt (ev_one_lt hd hde)]
  have hc1o : c1 % 2 = 1 := by
    have := congrArg (· % 2) ((Nat.div_add_mod (c * c1) d).symm.trans (by rw [hcc1]))
    rw [Nat.mul_mod, hco, Nat.add_mod, Nat.mul_mod d, hde] at this; omega
  let eps (r : ℕ) : ℤ := if (uinv * (r : ZMod p)).val ≤ h then 1 else -1
  have hsum_eps : ∀ m ≤ h, ∑ r ∈ Icc 1 m, eps r = pmZ p c d c1 (2 * c * m / p) (m : ℤ) :=
    phi_sum_eps hp hc hd hde hcc1 hc1o hpcd hcz hdz hh_pos
  -- Deduce ∑_{r=1}^h eps r = 0 and |Rp| = |Rm| = (p - 1) / 4
  have htot0 : ∑ r ∈ Icc 1 h, eps r = 0 := by
    have hdiv : 2 * c * h / p = c - 1 := by
      have : 2 * c * h = (c - 1) * p + (p - c) := by
        have hp' : 2 * h + 1 = p := by omega
        have hcp : c ≤ p := by rw [← hpcd]; have : c ≤ c ^ 2 := Nat.le_self_pow two_ne_zero c; omega
        zify [hc, hcp]
        linear_combination (c : ℤ) * (by exact_mod_cast hp' : 2 * (h : ℤ) + 1 = (p : ℤ))
      have hcp : c < p := by
        rw [← hpcd]; have h1' : 6 * c * 1 ≤ 6 * c * d := Nat.mul_le_mul_left _ hd; omega
      rw [this, qmul_add_div hp.pos (by omega)]
    rw [hsum_eps h (le_refl h), hdiv]; exact pmZ_total_zero hc hd hco hde hcop hcc1 hpcd
  have hcards : Rp.card = (p - 1) / 4 ∧ Rm.card = (p - 1) / 4 := by
    have hun : Rp ∪ Rm = Icc 1 h := (filter_le_part (Icc 1 h) _ h).1
    have hdj : Disjoint Rp Rm := (filter_le_part (Icc 1 h) _ h).2
    have hsum_c : Rp.card + Rm.card = h := by
      rw [← card_union_of_disjoint hdj, hun, Nat.card_Icc]; omega
    have hdiff_c : (Rp.card : ℤ) - (Rm.card : ℤ) = 0 := by
      rw [← htot0, ← hun, sum_union hdj,
        sum_congr rfl (fun r hr => if_pos (mem_filter.1 hr).2 : ∀ r ∈ Rp, eps r = 1),
        sum_congr rfl (fun r hr => if_neg (not_le.2 (mem_filter.1 hr).2) : ∀ r ∈ Rm, eps r = -1)]
      simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg]; ring1
    omega
  refine ⟨hcards.1, hcards.2, ?_⟩
  -- Rewrite Φ = ∏_{m=1}^{h-1} (m : ZMod p)^(S m)
  let S (m : ℕ) : ℤ := ∑ r ∈ Icc 1 m, (eps r + eps (h + 1 - r))
  have hS_sja : ∀ m ∈ Icc 1 (h - 1), S m = sjaZ p c d c1 (2 * c * m / p) (m : ℤ) :=
    phi_S_sja hp hp8 hc hd hpcd eps htot0 hsum_eps
  have hsja_even : ∀ j a, Even (sjaZ p c d c1 j a) := fun j a => by
    have hfp : ∀ k a0 a1, (partZ d c1 k a0 a1) % 2 = ((a1 - a0) % (d : ℤ)) % 2 := fun k a0 a1 => by
      unfold partZ
      set L := ((a1 - a0) % (d : ℤ)).toNat
      have h1 : ∀ x ∈ Icc 1 L, (ffZ d c1 k (a0 + (x : ℤ)) - 1) % 2 = 0 := fun x _ => by
        unfold ffZ m1; split_ifs <;> omega
      have h2 : (∑ x ∈ Icc 1 L, (ffZ d c1 k (a0 + (x : ℤ)) - 1)) % 2 = 0 :=
        Int.emod_eq_zero_of_dvd (dvd_sum fun x hx => Int.dvd_of_emod_eq_zero (h1 x hx))
      rw [sum_sub_distrib, sum_const, card_icc_one L,
        nsmul_eq_mul, mul_one] at h2
      have hL : (L : ℤ) = (a1 - a0) % (d : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 (ne_of_gt hd)))
      omega
    have hpm_p : ∀ k x, (pmZ p c d c1 k x) % 2 = x % 2 := fun k x => by
      unfold pmZ
      have htel : ∀ n, (∑ i ∈ range n, partZ d c1 (i : ℤ) (bCut p c i) (bCut p c (i + 1))) % 2 =
          (bCut p c n) % 2 := fun n => by
        induction n with
        | zero => unfold bCut; simp only [range_zero, sum_empty, zero_mul, Nat.zero_div,
            Nat.cast_zero, Int.zero_emod]
        | succ n ih =>
          rw [sum_range_succ, Int.add_emod, ih, hfp]
          have : ∀ A : ℤ, (A % (d : ℤ)) % 2 = A % 2 := fun A =>
            Int.emod_emod_of_dvd A ⟨(@Nat.cast ℤ instNatCastInt (d / 2)), by omega⟩
          rw [this]; omega
      rw [Int.add_emod, htel k, hfp,
        Int.emod_emod_of_dvd _ ⟨(@Nat.cast ℤ instNatCastInt (d / 2)), by omega⟩]; omega
    unfold sjaZ; refine Int.even_iff.2 ?_
    rw [Int.sub_emod, hpm_p, hpm_p]
    have : (h : ℤ) % 2 = 0 := by omega
    omega
  have hS_sum0 : ∑ m ∈ Icc 1 (h - 1), S m = 0 := by
    have hanti : ∀ m ∈ Icc 1 (h - 1), S (h - m) = -S m := fun m hm => by
      rw [mem_Icc] at hm; dsimp only [S]; simp only [sum_add_distrib]
      have hsp : ∀ f : ℕ → ℤ, (∑ r ∈ Icc 1 h, f r) =
          (∑ r ∈ Icc 1 m, f r) + ∑ r ∈ Icc 1 (h - m), f (h + 1 - r) := fun f => by
        have hmh : m ≤ h := le_trans hm.2 (Nat.sub_le h 1)
        have hu : Icc 1 h = Icc 1 m ∪ Icc (m + 1) h := icc_split hmh
        rw [hu, sum_union (icc_disj _ _)]
        congr 1
        have he : h - (h - m) + 1 = m + 1 := congrArg (· + 1) (Nat.sub_sub_self hmh)
        rw [← he]; exact (sum_icc_rev_tail f (Nat.sub_le h m)).symm
      have h1 := hsp eps; rw [htot0] at h1
      have h2 := hsp (fun r => eps (h + 1 - r))
      have h3 : ∀ r ∈ Icc 1 (h - m), eps (h + 1 - (h + 1 - r)) = eps r := fun r hr => by
        rw [show h + 1 - (h + 1 - r) = r by have := mem_Icc.1 hr; omega]
      have h4 : ∑ r ∈ Icc 1 h, eps (h + 1 - r) = 0 := by
        rw [← htot0, sum_icc_rev_tail eps (le_refl h), Nat.sub_self, zero_add]
      rw [h4, sum_congr rfl h3] at h2; linarith
    have hrev : ∑ m ∈ Icc 1 (h - 1), S m = ∑ m ∈ Icc 1 (h - 1), S (h - m) :=
      (sum_icc_sub h _).symm
    have : ∑ m ∈ Icc 1 (h - 1), S m = -∑ m ∈ Icc 1 (h - 1), S m := by
      conv_lhs => rw [hrev]
      rw [sum_congr rfl hanti, sum_neg_distrib]
    omega
  have hphi_eq : (∏ r ∈ Rp, ((Nat.choose (h - 1) (r - 1) : ℕ) : ZMod p)) *
      (∏ s ∈ Rm, ((Nat.choose (h - 1) (s - 1) : ℕ) : ZMod p))⁻¹ =
      ∏ m ∈ Icc 1 (h - 1), (m : ZMod p) ^ (S m) := by
    have hmz : ∀ m ∈ Icc 1 (h - 1), (m : ZMod p) ≠ 0 := fun m hm => fun e =>
      absurd (Nat.le_of_dvd (mem_Icc.1 hm).1 ((ZMod.natCast_eq_zero_iff m p).1 e))
        (by have := (mem_Icc.1 hm).2; omega)
    have hch_eq : ∀ r ∈ Icc 1 h, ((Nat.choose (h - 1) (r - 1) : ℕ) : ZMod p) =
        ((h - 1).factorial : ZMod p) * ((r - 1).factorial : ZMod p)⁻¹ *
          ((h - r).factorial : ZMod p)⁻¹ := fun r hr => by
      rw [mem_Icc] at hr
      have hid := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ h - 1 by omega)
      rw [show h - 1 - (r - 1) = h - r by omega] at hid
      have hz := congrArg (fun n : ℕ => (n : ZMod p)) hid
      simp only [Nat.cast_mul] at hz
      have f1 := fac_ne_zero hp (show r - 1 < p by omega)
      have f2 := fac_ne_zero hp (show h - r < p by omega)
      exact (eq_mul_inv_iff_mul_eq₀ f2).2 ((eq_mul_inv_iff_mul_eq₀ f1).2 (by rw [← hz]; ring1))
    have hun : Rp ∪ Rm = Icc 1 h := (filter_le_part (Icc 1 h) _ h).1
    have hdj : Disjoint Rp Rm := (filter_le_part (Icc 1 h) _ h).2
    have hlhs : (∏ r ∈ Rp, ((Nat.choose (h - 1) (r - 1) : ℕ) : ZMod p)) *
        (∏ s ∈ Rm, ((Nat.choose (h - 1) (s - 1) : ℕ) : ZMod p))⁻¹ =
        ∏ r ∈ Icc 1 h, ((Nat.choose (h - 1) (r - 1) : ℕ) : ZMod p) ^ (eps r) := by
      rw [← hun, prod_union hdj]; congr 1
      · exact prod_congr rfl fun r hr => by
          dsimp only [eps]; rw [if_pos (mem_filter.1 hr).2, zpow_one]
      · rw [← prod_inv_distrib]; exact prod_congr rfl fun r hr => by
          dsimp only [eps]; rw [if_neg (not_le.2 (mem_filter.1 hr).2), zpow_neg_one]
    have hfac_zpow : ∀ r ∈ Icc 1 h,
        (((Nat.choose (h - 1) (r - 1) : ℕ) : ZMod p)) ^ (eps r) =
        (((h - 1).factorial : ZMod p)) ^ (eps r) *
          (∏ m ∈ Icc 1 (h - 1), (m : ZMod p) ^ (if m ≤ r - 1 then -eps r else 0)) *
          (∏ m ∈ Icc 1 (h - 1), (m : ZMod p) ^ (if m ≤ h - r then -eps r else 0)) := by
      intro r hr; rw [hch_eq r hr, mul_zpow, mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg]
      rw [mem_Icc] at hr
      have hf : ∀ k ≤ h - 1, (k.factorial : ZMod p) ^ (-eps r) =
          ∏ m ∈ Icc 1 (h - 1), (m : ZMod p) ^ (if m ≤ k then -eps r else 0) := fun k hk => by
        have hpz : ∀ (z : ℤ), (∏ i ∈ Icc 1 k, (i : ZMod p)) ^ z =
            ∏ i ∈ Icc 1 k, (i : ZMod p) ^ z := fun z => by
          cases z with
          | ofNat n => simp only [Int.ofNat_eq_natCast, zpow_natCast, prod_pow]
          | negSucc n => simp only [zpow_negSucc, prod_inv_distrib, prod_pow]
        rw [fac_eq_prod, hpz]
        have : ∀ m ∈ Icc 1 (h - 1), (m : ZMod p) ^ (if m ≤ k then -eps r else 0) =
            if m ≤ k then (m : ZMod p) ^ (-eps r) else 1 := fun _ _ =>
            by split_ifs <;> simp only [zpow_zero]
        rw [prod_congr rfl this, ← prod_filter]
        exact prod_congr (by ext m; simp only [mem_filter, mem_Icc]; omega) fun _ _ => rfl
      rw [hf (r - 1) (by omega), hf (h - r) (by omega)]
    rw [hlhs, prod_congr rfl hfac_zpow, prod_mul_distrib, prod_mul_distrib,
      prod_zpow_eq_zpow_sum (fac_ne_zero hp (lt_of_le_of_lt (Nat.sub_le h 1) hp8_lt)) eps,
      htot0, zpow_zero, one_mul,
      prod_comm (s := Icc 1 h), prod_comm (s := Icc 1 h) (t := Icc 1 (h - 1)), ← prod_mul_distrib]
    refine prod_congr rfl fun m hm => ?_
    rw [prod_zpow_eq_zpow_sum (hmz m hm), prod_zpow_eq_zpow_sum (hmz m hm),
      ← zpow_add₀ (hmz m hm)]; congr 1
    rw [mem_Icc] at hm
    have hs1 : ∑ r ∈ Icc 1 h, (if m ≤ r - 1 then -eps r else 0) = ∑ r ∈ Icc 1 m, eps r := by
      rw [← sum_filter]
      have : (Icc 1 h).filter (fun r => m ≤ r - 1) = Icc (m + 1) h := by
        ext r; simp only [mem_filter, mem_Icc]; omega
      rw [this, sum_neg_distrib]
      have hu : Icc 1 h = Icc 1 m ∪ Icc (m + 1) h := icc_split (le_trans hm.2 (Nat.sub_le h 1))
      have ht := htot0; rw [hu, sum_union (icc_disj _ _)] at ht; linarith
    have hs2 : ∑ r ∈ Icc 1 h, (if m ≤ h - r then -eps r else 0) =
        ∑ r ∈ Icc 1 m, eps (h + 1 - r) := by
      rw [← sum_filter]
      have : (Icc 1 h).filter (fun r => m ≤ h - r) = Icc 1 (h - m) := by
        ext r; simp only [mem_filter, mem_Icc]; omega
      rw [this, sum_neg_distrib]
      have hu : Icc 1 h = Icc 1 (h - m) ∪ Icc (h - m + 1) h := icc_split (Nat.sub_le h m)
      have ht := htot0; rw [hu, sum_union (icc_disj _ _)] at ht
      have hb : ∑ r ∈ Icc (h - m + 1) h, eps r = ∑ r ∈ Icc 1 m, eps (h + 1 - r) :=
        (sum_icc_rev_tail eps (le_trans hm.2 (Nat.sub_le h 1))).symm
      linarith
    rw [hs1, hs2]; dsimp only [S]; rw [sum_add_distrib]
  rw [hphi_eq]
  exact phi_sq_sfSq hp hp8 hc hd hco hde hcop hcc2 hpcd hcc1 hc1o S hS_sja hsja_even hS_sum0

/-! ## Section 4. Proof of Conjecture 1: `P p (±6) 1 ≡ -2^((p-1)/4) [ZMOD p]` -/

private noncomputable def prodQ (p : ℕ) (w : ZMod p) : ZMod p :=
  let H := Icc 1 ((p - 1) / 2)
  ∏ j ∈ H, ∏ i ∈ H, if (i : ZMod p) = w * (j : ZMod p) then 1 else (i : ZMod p) - w * (j : ZMod p)

private lemma prodP_cast (p : ℕ) (b c : ℤ) :
    (OMA.S_mo_423652.P p b c : ZMod p) =
      let H := Icc 1 ((p - 1) / 2)
      ∏ i ∈ H, ∏ j ∈ H,
        if (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
            (c : ZMod p) * (j : ZMod p) ^ 2 = 0
        then 1
        else (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
            (c : ZMod p) * (j : ZMod p) ^ 2 := by
  unfold OMA.S_mo_423652.P; push_cast
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  have hiff : ((p : ℤ) ∣ (i : ℤ) ^ 2 + b * (i : ℤ) * (j : ℤ) + c * (j : ℤ) ^ 2) ↔
      (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
        (c : ZMod p) * (j : ZMod p) ^ 2 = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
  by_cases h : (p : ℤ) ∣ (i : ℤ) ^ 2 + b * (i : ℤ) * (j : ℤ) + c * (j : ℤ) ^ 2
  · rw [if_pos h, if_pos (hiff.1 h)]
  · rw [if_neg h, if_neg (mt hiff.2 h)]

private lemma prod_H_linear {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1)
    (y : ZMod p) (hy0 : y ≠ 0) :
    let h := (p - 1) / 2
    (∏ i ∈ Icc 1 h, if (i : ZMod p) = y then 1 else (i : ZMod p) - y) =
      if y.val ≤ h then
        (-1 : ZMod p) ^ (y.val - 1) * ((y.val - 1).factorial : ZMod p) *
          ((h - y.val).factorial : ZMod p)
      else
        ((p - y.val).factorial : ZMod p)⁻¹ *
          ((p - y.val + h).factorial : ZMod p) := by
  intro h
  have hy_pos : 0 < y.val := Nat.pos_of_ne_zero fun e => hy0 ((ZMod.val_eq_zero y).1 e)
  have hy_lt : y.val < p := y.val_lt
  by_cases hle : y.val ≤ h
  · rw [if_pos hle]
    set r := y.val
    have hr_mem : r ∈ Icc 1 h := mem_Icc.2 ⟨hy_pos, hle⟩
    have hsp : (Icc 1 h).erase r = Icc 1 (r - 1) ∪ Icc (r + 1) h := by
      ext i; simp only [mem_erase, mem_union, mem_Icc]; omega
    have hne : ∀ i ∈ (Icc 1 h).erase r, (i : ZMod p) ≠ y := fun i hi e => by
      simp only [mem_erase, mem_Icc] at hi
      have := congrArg ZMod.val e
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt hi.2.2 hp8_lt)] at this
      exact hi.1 this
    rw [← mul_prod_erase _ _ hr_mem, if_pos (ZMod.natCast_zmod_val y), one_mul,
      prod_congr rfl (fun i hi => if_neg (hne i hi)), hsp,
      prod_union (disjoint_left.2 fun i a b => by simp only [mem_Icc] at a b; omega)]
    have h1 : (∏ i ∈ Icc 1 (r - 1), ((i : ZMod p) - y)) =
        (-1 : ZMod p) ^ (r - 1) * ((r - 1).factorial : ZMod p) := by
      have hb : (∏ i ∈ Icc 1 (r - 1), ((i : ZMod p) - y)) =
          ∏ k ∈ Icc 1 (r - 1), (-(k : ZMod p)) :=
        prod_bij (fun i _ => r - i) (fun i hi => by simp only [mem_Icc] at hi ⊢; omega)
          (fun i₁ h₁ i₂ h₂ _ => by simp only [mem_Icc] at h₁ h₂; omega)
          (fun k hk => ⟨r - k, by simp only [mem_Icc] at hk ⊢; omega,
            by simp only [mem_Icc] at hk; omega⟩)
          (fun i hi => by
            rw [mem_Icc] at hi
            rw [Nat.cast_sub (show i ≤ r by omega), ZMod.natCast_zmod_val y]; ring1)
      rw [hb, prod_neg, Nat.card_Icc, Nat.add_sub_cancel (r - 1) 1, fac_eq_prod]
    have h2 : (∏ i ∈ Icc (r + 1) h, ((i : ZMod p) - y)) = ((h - r).factorial : ZMod p) := by
      rw [fac_eq_prod]
      exact prod_bij (fun i _ => i - r) (fun i hi => by simp only [mem_Icc] at hi ⊢; omega)
        (fun i₁ h₁ i₂ h₂ _ => by simp only [mem_Icc] at h₁ h₂; omega)
        (fun k hk => ⟨r + k, by simp only [mem_Icc] at hk ⊢; omega, by omega⟩)
        (fun i hi => by
          rw [mem_Icc] at hi
          rw [Nat.cast_sub (show r ≤ i by omega), ZMod.natCast_zmod_val y])
    rw [h1, h2, mul_assoc]
  · rw [if_neg hle]
    set s := p - y.val
    have hs : 1 ≤ s ∧ s ≤ h := ⟨by omega, by omega⟩
    have hys : -y = (s : ZMod p) := by
      rw [Nat.cast_sub (le_of_lt hy_lt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    have hne : ∀ i ∈ Icc 1 h, (i : ZMod p) ≠ y := fun i hi e => by
      rw [mem_Icc] at hi
      have := congrArg ZMod.val e
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt hi.2 hp8_lt)] at this
      omega
    rw [prod_congr rfl (fun i hi => if_neg (hne i hi))]
    have hb : (∏ i ∈ Icc 1 h, ((i : ZMod p) - y)) = ∏ k ∈ Icc (s + 1) (s + h), (k : ZMod p) :=
      prod_bij (fun i _ => s + i) (fun i hi => by simp only [mem_Icc] at hi ⊢; omega)
        (fun _ _ _ _ e => by omega)
        (fun k hk => ⟨k - s, by simp only [mem_Icc] at hk ⊢; omega,
          by simp only [mem_Icc] at hk; omega⟩)
        (fun i _ => by rw [Nat.cast_add, ← hys]; ring1)
    rw [hb, prod_Icc_fac hp (by omega) (by omega), mul_comm]

private lemma fold_val_bij {p : ℕ} (hp : p.Prime) [Fact p.Prime] {w winv : ZMod p}
    (hww : w * winv = 1) :
    let h := (p - 1) / 2
    let Ap := (Icc 1 h).filter fun j : ℕ => (w * (j : ZMod p)).val ≤ h
    let Am := (Icc 1 h).filter fun j : ℕ => h < (w * (j : ZMod p)).val
    let Rp := (Icc 1 h).filter fun r : ℕ => (winv * (r : ZMod p)).val ≤ h
    let Rm := (Icc 1 h).filter fun s : ℕ => h < (winv * (s : ZMod p)).val
    Ap.card = Rp.card ∧ Am.card = Rm.card ∧
      (∀ (g : ℕ → ZMod p), (∏ j ∈ Ap, g (w * (j : ZMod p)).val) = ∏ r ∈ Rp, g r) ∧
      (∀ (g : ℕ → ZMod p), (∏ j ∈ Am, g (p - (w * (j : ZMod p)).val)) = ∏ s ∈ Rm, g s) := by
  intro h Ap Am Rp Rm
  have hp2 := hp.two_le
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hww
  have hwi0 : winv ≠ 0 := right_ne_zero_of_mul_eq_one hww
  have hnz : ∀ (z : ZMod p), z ≠ 0 → ∀ k ∈ Icc 1 h, 0 < (z * (k : ZMod p)).val :=
    fun z hz k hk => Nat.pos_of_ne_zero fun e =>
      mul_ne_zero hz (fun ek => absurd (Nat.le_of_dvd (mem_Icc.1 hk).1
        ((ZMod.natCast_eq_zero_iff k p).1 ek)) (by have := (mem_Icc.1 hk).2; omega))
        ((ZMod.val_eq_zero _).1 e)
  have hmap_p : ∀ j ∈ Ap, (w * (j : ZMod p)).val ∈ Rp := fun j hj => by
    rcases mem_filter.1 hj with ⟨hjH, hle⟩
    refine mem_filter.2 ⟨mem_Icc.2 ⟨hnz w hw0 j hjH, hle⟩, ?_⟩
    rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm winv w, hww, one_mul, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (mem_Icc.1 hjH).2 hp8_lt)]
    exact (mem_Icc.1 hjH).2
  have hinj_p : ∀ j₁ ∈ Ap, ∀ j₂ ∈ Ap,
      (w * (j₁ : ZMod p)).val = (w * (j₂ : ZMod p)).val → j₁ = j₂ := fun j₁ h₁ j₂ h₂ he => by
    have hz : (j₁ : ZMod p) = (j₂ : ZMod p) := mul_left_cancel₀ hw0 (ZMod.val_injective p he)
    have v1 := (mem_Icc.1 (mem_filter.1 h₁).1).2
    have v2 := (mem_Icc.1 (mem_filter.1 h₂).1).2
    have := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt v1 hp8_lt),
      Nat.mod_eq_of_lt (lt_of_le_of_lt v2 hp8_lt)] at this
  have hsurj_p : ∀ r ∈ Rp, ∃ j ∈ Ap, (w * (j : ZMod p)).val = r := fun r hr => by
    rcases mem_filter.1 hr with ⟨hrH, hle⟩
    refine ⟨(winv * (r : ZMod p)).val, mem_filter.2 ⟨mem_Icc.2 ⟨hnz winv hwi0 r hrH, hle⟩, ?_⟩, ?_⟩
    · rw [ZMod.natCast_zmod_val, ← mul_assoc, hww, one_mul, ZMod.val_natCast,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (mem_Icc.1 hrH).2 hp8_lt)]
      exact (mem_Icc.1 hrH).2
    · rw [ZMod.natCast_zmod_val, ← mul_assoc, hww, one_mul, ZMod.val_natCast,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (mem_Icc.1 hrH).2 hp8_lt)]
  have hmap_m : ∀ j ∈ Am, p - (w * (j : ZMod p)).val ∈ Rm := fun j hj => by
    rcases mem_filter.1 hj with ⟨hjH, hgt⟩
    have hlt : (w * (j : ZMod p)).val < p := (w * (j : ZMod p)).val_lt
    refine mem_filter.2 ⟨mem_Icc.2 ⟨Nat.sub_pos_of_lt hlt, by
      have := mem_Icc.1 hjH
      rcases hp.eq_two_or_odd with h2 | ho <;> (dsimp only [h] at *; omega)⟩, ?_⟩
    rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val,
      mul_neg, ← mul_assoc, mul_comm winv w, hww, one_mul]
    have hj_eq : (-(j : ZMod p)).val = p - j := by
      have : (-(j : ZMod p)) = ((p - j : ℕ) : ZMod p) := by
        rw [Nat.cast_sub (le_of_lt (lt_of_le_of_lt (mem_Icc.1 hjH).2 hp8_lt)),
          ZMod.natCast_self, zero_sub]
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := mem_Icc.1 hjH; omega)]
    rw [hj_eq]; have := mem_Icc.1 hjH; omega
  have hinj_m : ∀ j₁ ∈ Am, ∀ j₂ ∈ Am,
      p - (w * (j₁ : ZMod p)).val = p - (w * (j₂ : ZMod p)).val → j₁ = j₂ :=
    fun j₁ h₁ j₂ h₂ he => by
      have l1 := (w * (j₁ : ZMod p)).val_lt; have l2 := (w * (j₂ : ZMod p)).val_lt
      have veq : (w * (j₁ : ZMod p)).val = (w * (j₂ : ZMod p)).val := by omega
      have hz := mul_left_cancel₀ hw0 (ZMod.val_injective p veq)
      have v1 := (mem_Icc.1 (mem_filter.1 h₁).1).2
      have v2 := (mem_Icc.1 (mem_filter.1 h₂).1).2
      have := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt v1 hp8_lt),
        Nat.mod_eq_of_lt (lt_of_le_of_lt v2 hp8_lt)] at this
  have hsurj_m : ∀ s ∈ Rm, ∃ j ∈ Am, p - (w * (j : ZMod p)).val = s := fun s hs => by
    rcases mem_filter.1 hs with ⟨hsH, hgt⟩
    have hlt := (winv * (s : ZMod p)).val_lt
    let j := p - (winv * (s : ZMod p)).val
    have hwj : (w * (j : ZMod p)).val = p - s := by
      have : w * (j : ZMod p) = ((p - s : ℕ) : ZMod p) := by
        dsimp only [j]
        rw [Nat.cast_sub (le_of_lt hlt), Nat.cast_sub (by have := mem_Icc.1 hsH; omega),
          ZMod.natCast_self, zero_sub, zero_sub, ZMod.natCast_zmod_val, mul_neg, ← mul_assoc,
          hww, one_mul]
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := mem_Icc.1 hsH; omega)]
    refine ⟨j, mem_filter.2 ⟨mem_Icc.2 ⟨Nat.sub_pos_of_lt hlt, by
      have := mem_Icc.1 hsH
      rcases hp.eq_two_or_odd with h2 | ho <;> (dsimp only [j, h] at *; omega)⟩, by
      rw [hwj]; have := mem_Icc.1 hsH; omega⟩, by rw [hwj]; have := mem_Icc.1 hsH; omega⟩
  exact ⟨card_bij (fun j _ => (w * (j : ZMod p)).val) hmap_p hinj_p
      (fun b hb => by rcases hsurj_p b hb with ⟨a, ha, he⟩; exact ⟨a, ha, he⟩),
    card_bij (fun j _ => p - (w * (j : ZMod p)).val) hmap_m hinj_m
      (fun b hb => by rcases hsurj_m b hb with ⟨a, ha, he⟩; exact ⟨a, ha, he⟩),
    fun g => prod_bij (fun j _ => (w * (j : ZMod p)).val) hmap_p hinj_p
      (fun b hb => by rcases hsurj_p b hb with ⟨a, ha, he⟩; exact ⟨a, ha, he⟩) (fun _ _ => rfl),
    fun g => prod_bij (fun j _ => p - (w * (j : ZMod p)).val) hmap_m hinj_m
      (fun b hb => by rcases hsurj_m b hb with ⟨a, ha, he⟩; exact ⟨a, ha, he⟩) (fun _ _ => rfl)⟩

private lemma prodQ_swap {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1)
    {w winv : ZMod p} (hww : w * winv = 1) :
    let h := (p - 1) / 2
    let m := ((Icc 1 h).filter fun j : ℕ => (w * (j : ZMod p)).val ≤ h).card
    prodQ p winv = (-w) ^ m * prodQ p w := by
  intro h m
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hww
  have hwi0 : winv ≠ 0 := right_ne_zero_of_mul_eq_one hww
  have hevh : Even h := hp8_evh hp8
  unfold prodQ; dsimp only; rw [prod_comm (s := Icc 1 h)]
  have hcol : ∀ j ∈ Icc 1 h,
      (∏ i ∈ Icc 1 h, if (j : ZMod p) = winv * (i : ZMod p) then 1
        else (j : ZMod p) - winv * (i : ZMod p)) =
      (-winv) ^ h * (if (w * (j : ZMod p)).val ≤ h then -w else 1) *
        ∏ i ∈ Icc 1 h, if (i : ZMod p) = w * (j : ZMod p) then 1
          else (i : ZMod p) - w * (j : ZMod p) := fun j hj => by
    have hterm : ∀ i ∈ Icc 1 h,
        (if (j : ZMod p) = winv * (i : ZMod p) then (1 : ZMod p)
          else (j : ZMod p) - winv * (i : ZMod p)) =
        (-winv) * (if (i : ZMod p) = w * (j : ZMod p) then -w else 1) *
          (if (i : ZMod p) = w * (j : ZMod p) then 1
            else (i : ZMod p) - w * (j : ZMod p)) := fun i _ => by
      have hiff : (j : ZMod p) = winv * (i : ZMod p) ↔ (i : ZMod p) = w * (j : ZMod p) :=
        ⟨fun e => by rw [e, ← mul_assoc, hww, one_mul],
         fun e => by rw [e, ← mul_assoc, mul_comm winv w, hww, one_mul]⟩
      by_cases hc : (j : ZMod p) = winv * (i : ZMod p)
      · rw [if_pos hc, if_pos (hiff.1 hc), if_pos (hiff.1 hc), mul_one, neg_mul_neg, mul_comm, hww]
      · rw [if_neg hc, if_neg (mt hiff.2 hc), if_neg (mt hiff.2 hc), mul_one]
        linear_combination (j : ZMod p) * hww.symm
    have hex : (∏ i ∈ Icc 1 h, if (i : ZMod p) = w * (j : ZMod p) then -w else 1) =
        if (w * (j : ZMod p)).val ≤ h then -w else 1 := by
      have hpos : 0 < (w * (j : ZMod p)).val := Nat.pos_of_ne_zero fun e =>
        mul_ne_zero hw0 (fun ej => absurd (Nat.le_of_dvd (mem_Icc.1 hj).1
          ((ZMod.natCast_eq_zero_iff j p).1 ej))
            (not_le_of_gt (lt_of_le_of_lt (mem_Icc.1 hj).2 hp8_lt)))
          ((ZMod.val_eq_zero _).1 e)
      by_cases hle : (w * (j : ZMod p)).val ≤ h
      · rw [if_pos hle, prod_eq_single (w * (j : ZMod p)).val]
        · rw [if_pos (ZMod.natCast_zmod_val _)]
        · intro i hi hne; exact if_neg fun e => hne (by
            rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := (mem_Icc.1 hi).2; omega)])
        · intro ha; exact absurd (mem_Icc.2 ⟨hpos, hle⟩) ha
      · rw [if_neg hle]; exact prod_eq_one fun i hi => if_neg fun e => hle (by
          rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := (mem_Icc.1 hi).2; omega)]
          exact (mem_Icc.1 hi).2)
    rw [prod_congr rfl hterm, prod_mul_distrib, prod_mul_distrib, prod_const,
      card_icc_one h, hex]
  have hwih : ((-winv) ^ h) ^ h = 1 := by
    have hhh : h * h = (p - 1) * (2 * ((p - 1) / 8)) := by
      dsimp only [h]; set u := (p - 1) / 8
      rw [show (p - 1) / 2 = 4 * u by omega, show p - 1 = 8 * u by omega]; ring1
    rw [hevh.neg_pow, ← pow_mul, hhh,
      pow_mul, ZMod.pow_card_sub_one_eq_one hwi0, one_pow]
  rw [prod_congr rfl hcol, prod_mul_distrib, prod_mul_distrib, prod_const,
    card_icc_one h, hwih, one_mul, ← prod_filter,
    prod_const]

private lemma prodQ_phi {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1)
    {w winv : ZMod p} (hww : w * winv = 1)
    (hcard : ((Icc 1 ((p - 1) / 2)).filter fun r : ℕ =>
      (winv * (r : ZMod p)).val ≤ (p - 1) / 2).card = (p - 1) / 4) :
    let h := (p - 1) / 2
    let Rp := (Icc 1 h).filter fun r : ℕ => (winv * (r : ZMod p)).val ≤ h
    let Rm := (Icc 1 h).filter fun s : ℕ => h < (winv * (s : ZMod p)).val
    let phi := (∏ r ∈ Rp, ((Nat.choose (h - 1) (r - 1) : ℕ) : ZMod p)) *
      (∏ s ∈ Rm, ((Nat.choose (h - 1) (s - 1) : ℕ) : ZMod p))⁻¹
    prodQ p w * phi * (∏ s ∈ Rm, (s : ZMod p)) = 1 := by
  intro h Rp Rm phi
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hww
  have hevh : Even h := hp8_evh hp8
  rcases fold_val_bij hp hww with ⟨hcAp, hcAm, hpr_p, hpr_m⟩
  let Ap := (Icc 1 h).filter fun j : ℕ => (w * (j : ZMod p)).val ≤ h
  let Am := (Icc 1 h).filter fun j : ℕ => h < (w * (j : ZMod p)).val
  have hunA : Ap ∪ Am = Icc 1 h := (filter_le_part (Icc 1 h) _ h).1
  have hdjA : Disjoint Ap Am := (filter_le_part (Icc 1 h) _ h).2
  have hunR : Rp ∪ Rm = Icc 1 h := (filter_le_part (Icc 1 h) _ h).1
  have hdjR : Disjoint Rp Rm := (filter_le_part (Icc 1 h) _ h).2
  have hcRm : Rm.card = (p - 1) / 4 := by
    have hc1 : Rp.card = (p - 1) / 4 := hcard
    have hcu := card_union_of_disjoint hdjR; rw [hunR, Nat.card_Icc,
        hc1] at hcu; dsimp only [h] at hcu; omega
  have hch_id : ∀ k ∈ Icc 1 h,
      ((k - 1).factorial : ZMod p) * ((h - k).factorial : ZMod p) *
        ((Nat.choose (h - 1) (k - 1) : ℕ) : ZMod p) = ((h - 1).factorial : ZMod p) := by
    intro k hk; rw [mem_Icc] at hk
    have hid := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ h - 1 by omega)
    rw [show h - 1 - (k - 1) = h - k by omega] at hid
    have hz := congrArg (fun n : ℕ => (n : ZMod p)) hid
    simp only [Nat.cast_mul] at hz; linear_combination hz
  have hch_nz : ∀ k ∈ Icc 1 h, ((Nat.choose (h - 1) (k - 1) : ℕ) : ZMod p) ≠ 0 :=
    fun k hk e => fac_ne_zero hp (lt_of_le_of_lt (Nat.sub_le h 1) hp8_lt) (by
      have := hch_id k hk; rw [e, mul_zero] at this; exact this.symm)
  have hcol : ∀ j ∈ Icc 1 h,
      (∏ i ∈ Icc 1 h, if (i : ZMod p) = w * (j : ZMod p) then 1
        else (i : ZMod p) - w * (j : ZMod p)) =
      if (w * (j : ZMod p)).val ≤ h then
        (-1 : ZMod p) ^ ((w * (j : ZMod p)).val - 1) *
          (((h - 1).factorial : ZMod p)) *
          (((Nat.choose (h - 1) ((w * (j : ZMod p)).val - 1) : ℕ) : ZMod p))⁻¹
      else
        let s := p - (w * (j : ZMod p)).val
        (-1 : ZMod p) ^ (s - 1) * (((h - 1).factorial : ZMod p))⁻¹ *
          ((Nat.choose (h - 1) (s - 1) : ℕ) : ZMod p) * ((s : ZMod p))⁻¹ := by
    intro j hj
    have hy0 : w * (j : ZMod p) ≠ 0 := mul_ne_zero hw0 fun e =>
      absurd (Nat.le_of_dvd (mem_Icc.1 hj).1 ((ZMod.natCast_eq_zero_iff j p).1 e))
        (not_le_of_gt (lt_of_le_of_lt (mem_Icc.1 hj).2 hp8_lt))
    rw [prod_H_linear hp hp8 _ hy0]
    by_cases hle : (w * (j : ZMod p)).val ≤ h
    · rw [if_pos hle]
      set r := (w * (j : ZMod p)).val
      have hrH : r ∈ Icc 1 h := mem_Icc.2
        ⟨Nat.pos_of_ne_zero fun e => hy0 ((ZMod.val_eq_zero _).1 e), hle⟩
      rw [if_pos hle]
      refine (eq_mul_inv_iff_mul_eq₀ (hch_nz r hrH)).2 ?_
      linear_combination (-1 : ZMod p) ^ (r - 1) * hch_id r hrH
    · rw [if_neg hle]; dsimp only
      set s := p - (w * (j : ZMod p)).val
      have hlt := (w * (j : ZMod p)).val_lt
      have hsH : s ∈ Icc 1 h := mem_Icc.2 ⟨by omega, by omega⟩
      have hsf : (s.factorial : ZMod p) = (s : ZMod p) * ((s - 1).factorial : ZMod p) := by
        rcases s with _ | s'
        · simp only [mem_Icc, nonpos_iff_eq_zero, one_ne_zero, false_and] at hsH
        · simp only [Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
      have hws := wilson_split hp (hp8_ne2 hp8) (show s + h ≤ p - 1 by omega)
      rw [show p - 1 - (s + h) = h - s by omega] at hws
      have hsgn : (-1 : ZMod p) ^ (s + h + 1) = (-1 : ZMod p) ^ (s - 1) := by
        have hev2 : Even (h + 2) := ⟨(p - 1) / 4 + 1, by omega⟩
        rw [show s + h + 1 = (s - 1) + (h + 2) by omega, pow_add, hev2.neg_one_pow, mul_one]
      have hsh : ((s + h).factorial : ZMod p) =
          (-1 : ZMod p) ^ (s - 1) * ((h - s).factorial : ZMod p)⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ (fac_ne_zero hp
          (lt_of_le_of_lt (Nat.sub_le h s) hp8_lt))).2 (hws.trans hsgn)
      have hid : ((s - 1).factorial : ZMod p)⁻¹ * ((h - s).factorial : ZMod p)⁻¹ =
          ((h - 1).factorial : ZMod p)⁻¹ * ((Nat.choose (h - 1) (s - 1) : ℕ) : ZMod p) := by
        apply mul_left_cancel₀ (fac_ne_zero hp (lt_of_le_of_lt (Nat.sub_le h 1) hp8_lt))
        apply mul_left_cancel₀ (fac_ne_zero hp (show s - 1 < p by omega))
        apply mul_left_cancel₀ (fac_ne_zero hp (show h - s < p by omega))
        have f1 := fac_ne_zero hp (lt_of_le_of_lt (Nat.sub_le h 1) hp8_lt)
        have f2 := fac_ne_zero hp (show s - 1 < p by omega)
        have f3 := fac_ne_zero hp (show h - s < p by omega)
        calc ((h - s).factorial : ZMod p) * (((s - 1).factorial : ZMod p) *
              (((h - 1).factorial : ZMod p) *
                (((s - 1).factorial : ZMod p)⁻¹ * ((h - s).factorial : ZMod p)⁻¹)))
            = ((h - 1).factorial : ZMod p) *
                (((s - 1).factorial : ZMod p) * ((s - 1).factorial : ZMod p)⁻¹) *
                (((h - s).factorial : ZMod p) * ((h - s).factorial : ZMod p)⁻¹) := by ring1
          _ = ((h - 1).factorial : ZMod p) := by
              rw [mul_inv_cancel₀ f2, mul_inv_cancel₀ f3, mul_one, mul_one]
          _ = ((s - 1).factorial : ZMod p) * ((h - s).factorial : ZMod p) *
                ((Nat.choose (h - 1) (s - 1) : ℕ) : ZMod p) *
                (((h - 1).factorial : ZMod p) * ((h - 1).factorial : ZMod p)⁻¹) := by
              rw [hch_id s hsH, mul_inv_cancel₀ f1, mul_one]
          _ = _ := by ring1
      rw [if_neg hle, hsf, hsh, mul_inv]
      linear_combination (-1 : ZMod p) ^ (s - 1) * (s : ZMod p)⁻¹ * hid
  have hq : prodQ p w =
      (∏ r ∈ Rp, (-1 : ZMod p) ^ (r - 1) * ((h - 1).factorial : ZMod p) *
        ((Nat.choose (h - 1) (r - 1) : ℕ) : ZMod p)⁻¹) *
      (∏ s ∈ Rm, (-1 : ZMod p) ^ (s - 1) * ((h - 1).factorial : ZMod p)⁻¹ *
        ((Nat.choose (h - 1) (s - 1) : ℕ) : ZMod p) * (s : ZMod p)⁻¹) := by
    unfold prodQ; dsimp only
    rw [prod_congr rfl hcol, ← hunA, prod_union hdjA]; congr 1
    · rw [prod_congr rfl (fun j hj => if_pos (mem_filter.1 hj).2)]
      exact hpr_p (fun r => (-1 : ZMod p) ^ (r - 1) * ((h - 1).factorial : ZMod p) *
        ((Nat.choose (h - 1) (r - 1) : ℕ) : ZMod p)⁻¹)
    · rw [prod_congr rfl (fun j hj => if_neg (not_le.2 (mem_filter.1 hj).2))]
      exact hpr_m (fun s => (-1 : ZMod p) ^ (s - 1) * ((h - 1).factorial : ZMod p)⁻¹ *
        ((Nat.choose (h - 1) (s - 1) : ℕ) : ZMod p) * (s : ZMod p)⁻¹)
  have hsgn_all : (∏ r ∈ Rp, (-1 : ZMod p) ^ (r - 1)) * (∏ s ∈ Rm, (-1 : ZMod p) ^ (s - 1)) = 1 :=
      by
    rw [← prod_union hdjR, hunR, Finset.prod_pow_eq_pow_sum]
    have hev_sum : ∀ k : ℕ, Even (∑ r ∈ Icc 1 (4 * k), (r - 1)) := fun k => by
      induction k with
      | zero => simp only [mul_zero, Icc_eq_empty_of_lt Nat.zero_lt_one,
          sum_empty, Even.zero]
      | succ k ih =>
        have hsp : Icc 1 (4 * (k + 1)) = Icc 1 (4 * k) ∪
            ({4 * k + 1, 4 * k + 2, 4 * k + 3, 4 * k + 4} : Finset ℕ) := by
          ext r; simp only [mem_union, mem_Icc, mem_insert, mem_singleton]; omega
        rw [hsp, sum_union (disjoint_left.2 fun r a b => by
          simp only [mem_Icc, mem_insert, mem_singleton] at a b; omega)]
        simp only [mem_insert, mem_singleton, sum_insert, sum_singleton,
            show ¬(4 * k + 1 = 4 * k + 2 ∨ 4 * k + 1 = 4 * k + 3 ∨ 4 * k + 1 = 4 * k + 4) by omega,
                show ¬(4 * k + 2 = 4 * k + 3 ∨ 4 * k + 2 = 4 * k + 4) by omega,
                    show ¬(4 * k + 3 = 4 * k + 4) by omega, not_false_eq_true]
        rcases ih with ⟨t, ht⟩; exact ⟨t + 8 * k + 3, by omega⟩
    rw [show h = 4 * ((p - 1) / 8) by omega]
    exact (hev_sum ((p - 1) / 8)).neg_one_pow
  have hcRp : Rp.card = (p - 1) / 4 := hcard
  simp only [prod_mul_distrib, prod_const, prod_inv_distrib, hcRp, hcRm] at hq
  have hf_nz : ((h - 1).factorial : ZMod p) ^ ((p - 1) / 4) ≠ 0 :=
    pow_ne_zero _ (fac_ne_zero hp (lt_of_le_of_lt (Nat.sub_le h 1) hp8_lt))
  have hcp_nz : (∏ r ∈ Rp, ((Nat.choose (h - 1) (r - 1) : ℕ) : ZMod p)) ≠ 0 :=
    prod_ne_zero_iff.2 fun r hr => hch_nz r (mem_filter.1 hr).1
  have hcm_nz : (∏ s ∈ Rm, ((Nat.choose (h - 1) (s - 1) : ℕ) : ZMod p)) ≠ 0 :=
    prod_ne_zero_iff.2 fun s hs => hch_nz s (mem_filter.1 hs).1
  have hs_nz : (∏ s ∈ Rm, (s : ZMod p)) ≠ 0 :=
    prod_ne_zero_iff.2 fun s hs => fun e => by
      have := mem_Icc.1 (mem_filter.1 hs).1
      exact absurd (Nat.le_of_dvd this.1 ((ZMod.natCast_eq_zero_iff s p).1 e)) (by omega)
  rw [hq]; dsimp only [phi]
  calc (∏ x ∈ Rp, (-1 : ZMod p) ^ (x - 1)) * ((h - 1).factorial : ZMod p) ^ ((p - 1) / 4) *
          (∏ x ∈ Rp, ((Nat.choose (h - 1) (x - 1) : ℕ) : ZMod p))⁻¹ *
        ((∏ x ∈ Rm, (-1 : ZMod p) ^ (x - 1)) * (((h - 1).factorial : ZMod p)⁻¹) ^ ((p - 1) / 4) *
          (∏ x ∈ Rm, ((Nat.choose (h - 1) (x - 1) : ℕ) : ZMod p)) *
          (∏ x ∈ Rm, (x : ZMod p))⁻¹) *
        ((∏ r ∈ Rp, ((Nat.choose (h - 1) (r - 1) : ℕ) : ZMod p)) *
          (∏ s ∈ Rm, ((Nat.choose (h - 1) (s - 1) : ℕ) : ZMod p))⁻¹) *
        (∏ s ∈ Rm, (s : ZMod p))
      = ((∏ x ∈ Rp, (-1 : ZMod p) ^ (x - 1)) * (∏ x ∈ Rm, (-1 : ZMod p) ^ (x - 1))) *
        (((h - 1).factorial : ZMod p) ^ ((p - 1) / 4) *
          (((h - 1).factorial : ZMod p) ^ ((p - 1) / 4))⁻¹) *
        ((∏ x ∈ Rp, ((Nat.choose (h - 1) (x - 1) : ℕ) : ZMod p)) *
          (∏ x ∈ Rp, ((Nat.choose (h - 1) (x - 1) : ℕ) : ZMod p))⁻¹) *
        ((∏ x ∈ Rm, ((Nat.choose (h - 1) (x - 1) : ℕ) : ZMod p)) *
          (∏ x ∈ Rm, ((Nat.choose (h - 1) (x - 1) : ℕ) : ZMod p))⁻¹) *
        ((∏ x ∈ Rm, (x : ZMod p)) * (∏ x ∈ Rm, (x : ZMod p))⁻¹) := by
          rw [inv_pow]; ring1
    _ = 1 := by
        rw [hsgn_all, mul_inv_cancel₀ hf_nz, mul_inv_cancel₀ hcp_nz, mul_inv_cancel₀ hcm_nz,
          mul_inv_cancel₀ hs_nz]; ring1

private lemma prodP_quad_factor {p : ℕ} (hp : p.Prime) [Fact p.Prime] (b c : ℤ) {w₁ w₂ : ZMod p}
    (hsum : w₁ + w₂ = -(b : ZMod p)) (hprod : w₁ * w₂ =
        (c : ZMod p)) (hne : w₁ ≠ w₂) (hw1 : w₁ ≠ 0) (hw2 : w₂ ≠ 0) :
    let h := (p - 1) / 2
    let A₁ := (Icc 1 h).filter fun j : ℕ => (w₁ * (j : ZMod p)).val ≤ h
    let A₂ := (Icc 1 h).filter fun j : ℕ => (w₂ * (j : ZMod p)).val ≤ h
    prodQ p w₁ * prodQ p w₂ =
      (OMA.S_mo_423652.P p b c : ZMod p) *
        ((w₁ - w₂) ^ A₁.card * ∏ j ∈ A₁, (j : ZMod p)) *
        ((w₂ - w₁) ^ A₂.card * ∏ j ∈ A₂, (j : ZMod p)) := by
  intro h A₁ A₂
  have hp2 := hp.two_le
  have hjz : ∀ j ∈ Icc 1 h, (j : ZMod p) ≠ 0 := fun j hj e =>
    absurd (Nat.le_of_dvd (mem_Icc.1 hj).1 ((ZMod.natCast_eq_zero_iff j p).1 e))
      (not_le_of_gt (lt_of_le_of_lt (mem_Icc.1 hj).2 hp8_lt))
  have hcell : ∀ j ∈ Icc 1 h, ∀ i ∈ Icc 1 h,
      (if (i : ZMod p) = w₁ * (j : ZMod p) then 1 else (i : ZMod p) - w₁ * (j : ZMod p)) *
      (if (i : ZMod p) = w₂ * (j : ZMod p) then 1 else (i : ZMod p) - w₂ * (j : ZMod p)) =
      (if (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
          (c : ZMod p) * (j : ZMod p) ^ 2 = 0 then 1
        else (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
          (c : ZMod p) * (j : ZMod p) ^ 2) *
      (if (i : ZMod p) = w₁ * (j : ZMod p) then (w₁ - w₂) * (j : ZMod p) else 1) *
      (if (i : ZMod p) = w₂ * (j : ZMod p) then (w₂ - w₁) * (j : ZMod p) else 1) := by
    intro j hj i _
    have hfac : (i : ZMod p) ^ 2 + (b : ZMod p) * (i : ZMod p) * (j : ZMod p) +
        (c : ZMod p) * (j : ZMod p) ^ 2 =
        ((i : ZMod p) - w₁ * (j : ZMod p)) * ((i : ZMod p) - w₂ * (j : ZMod p)) := by
      have hb' : (b : ZMod p) = -(w₁ + w₂) := by rw [hsum, neg_neg]
      rw [← hprod, hb']; ring1
    by_cases h1 : (i : ZMod p) = w₁ * (j : ZMod p)
    · have h2 : (i : ZMod p) ≠ w₂ * (j : ZMod p) := fun e =>
        hne (mul_right_cancel₀ (hjz j hj) (h1.symm.trans e))
      have hz0 : ((i : ZMod p) - w₁ * (j : ZMod p)) * ((i : ZMod p) - w₂ * (j : ZMod p)) = 0 := by
        rw [h1, sub_self, zero_mul]
      rw [hfac, if_pos h1, if_pos h1, if_neg h2, if_neg h2, if_pos hz0, h1]; ring1
    · by_cases h2 : (i : ZMod p) = w₂ * (j : ZMod p)
      · have hz0 : ((i : ZMod p) - w₁ * (j : ZMod p)) * ((i : ZMod p) - w₂ * (j : ZMod p)) = 0 := by
          rw [h2, sub_self, mul_zero]
        rw [hfac, if_neg h1, if_neg h1, if_pos h2, if_pos h2, if_pos hz0, h2]; ring1
      · have hz0 : ((i : ZMod p) - w₁ * (j : ZMod p)) * ((i : ZMod p) - w₂ * (j : ZMod p)) ≠ 0 :=
          mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h2)
        rw [hfac, if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_neg hz0]; ring1
  have hc0 : ∀ (w d : ZMod p), w ≠ 0 → ∀ j ∈ Icc 1 h,
      (∏ i ∈ Icc 1 h, if (i : ZMod p) = w * (j : ZMod p) then d * (j : ZMod p) else 1) =
      if (w * (j : ZMod p)).val ≤ h then d * (j : ZMod p) else 1 := fun w d hw j hj => by
    have hpos : 0 < (w * (j : ZMod p)).val := Nat.pos_of_ne_zero fun e =>
      mul_ne_zero hw (hjz j hj) ((ZMod.val_eq_zero _).1 e)
    by_cases hle : (w * (j : ZMod p)).val ≤ h
    · rw [if_pos hle, prod_eq_single (w * (j : ZMod p)).val]
      · rw [if_pos (ZMod.natCast_zmod_val _)]
      · intro i hi hne'; exact if_neg fun e => hne' (by
          rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := (mem_Icc.1 hi).2; omega)])
      · intro ha; exact absurd (mem_Icc.2 ⟨hpos, hle⟩) ha
    · rw [if_neg hle]; exact prod_eq_one fun i hi => if_neg fun e => hle (by
        rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := (mem_Icc.1 hi).2; omega)]
        exact (mem_Icc.1 hi).2)
  unfold prodQ; dsimp only; rw [prodP_cast]; dsimp only
  rw [← prod_mul_distrib, prod_congr rfl fun j hj => by
      rw [← prod_mul_distrib, prod_congr rfl (hcell j hj), prod_mul_distrib, prod_mul_distrib],
    prod_mul_distrib, prod_mul_distrib, prod_comm (s := Icc 1 h)]
  rw [prod_congr rfl (hc0 w₁ (w₁ - w₂) hw1), prod_congr rfl (hc0 w₂ (w₂ - w₁) hw2),
    ← prod_filter, ← prod_filter, prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]

private lemma conj1_zmod {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1) :
    (OMA.S_mo_423652.P p 6 1 : ZMod p) = -((2 : ZMod p) ^ ((p - 1) / 4)) ∧
      (OMA.S_mo_423652.P p (-6) 1 : ZMod p) = -((2 : ZMod p) ^ ((p - 1) / 4)) := by
  obtain ⟨c, d, hc, hd, hco, hde, hcop, hpcd⟩ := pell_cd_rep hp hp8
  rcases cd_pow_half_one hp8 hc hd hcop hpcd with ⟨hch, hdh⟩
  rcases phi_sq_eq_one hp hp8 hc hd hco hde hcop hpcd with ⟨hcRp, hcRm, hphi2⟩
  let h := (p - 1) / 2
  let q := (p - 1) / 4
  have hevq : Even q := ⟨(p - 1) / 8, by omega⟩
  obtain ⟨_, _, _, hcz, hdz⟩ := cd_lt_p hc hd hpcd
  let u : ZMod p := (d : ZMod p) * (c : ZMod p)⁻¹
  let ui : ZMod p := (c : ZMod p) * (d : ZMod p)⁻¹
  have huu : u * ui = 1 := by
    dsimp only [u, ui]
    rw [show (d : ZMod p) * (c : ZMod p)⁻¹ * ((c : ZMod p) * (d : ZMod p)⁻¹) =
      ((c : ZMod p) * (c : ZMod p)⁻¹) * ((d : ZMod p) * (d : ZMod p)⁻¹) by ring1,
      mul_inv_cancel₀ hcz, mul_inv_cancel₀ hdz, one_mul]
  have hsum_u : u + ui = -6 := by
    have h0 : ((c ^ 2 + 6 * c * d + d ^ 2 : ℕ) : ZMod p) = 0 := by
      rw [hpcd, ZMod.natCast_self]
    push_cast at h0; dsimp only [u, ui]
    apply mul_left_cancel₀ (mul_ne_zero hcz hdz)
    rw [mul_add,
      show (c : ZMod p) * d * (d * (c : ZMod p)⁻¹) = (c * (c : ZMod p)⁻¹) * d ^ 2 by ring1,
      show (c : ZMod p) * d * (c * (d : ZMod p)⁻¹) = (d * (d : ZMod p)⁻¹) * c ^ 2 by ring1,
      mul_inv_cancel₀ hcz, mul_inv_cancel₀ hdz]; linear_combination h0
  have huh : u ^ h = 1 := by dsimp only [u]; rw [mul_pow, inv_pow, hch, hdh, inv_one, mul_one]
  have hdiff2 : (u - ui) ^ 2 = 32 := by
    calc (u - ui) ^ 2 = (u + ui) ^ 2 - 4 * (u * ui) := by ring1
      _ = 32 := by rw [hsum_u, huu]; ring1
  have h32q : (32 : ZMod p) ^ q = (2 : ZMod p) ^ q := by
    have h2q2 := two_pow_quarter_sq hp hp8
    rw [show (32 : ZMod p) = 2 ^ 5 by ring1, ← pow_mul, mul_comm 5 q, pow_mul]
    calc ((2 : ZMod p) ^ q) ^ 5 = (((2 : ZMod p) ^ q) ^ 2) ^ 2 * (2 : ZMod p) ^ q := by ring1
      _ = (2 : ZMod p) ^ q := by rw [h2q2]; ring1
  have hone : ∀ (b : ℤ) (w wi : ZMod p), w * wi = 1 → w + wi = -(b : ZMod p) → w ^ h = 1 →
      (w - wi) ^ 2 = 32 →
      let Rp := (Icc 1 h).filter fun r : ℕ => (wi * (r : ZMod p)).val ≤ h
      let Rm := (Icc 1 h).filter fun s : ℕ => h < (wi * (s : ZMod p)).val
      Rp.card = q →
      ((∏ r ∈ Rp, ((Nat.choose (h - 1) (r - 1) : ℕ) : ZMod p)) *
        (∏ s ∈ Rm, ((Nat.choose (h - 1) (s - 1) : ℕ) : ZMod p))⁻¹) ^ 2 = 1 →
      (OMA.S_mo_423652.P p b 1 : ZMod p) = -((2 : ZMod p) ^ q) := by
    intro b w wi hww hsw hwh hd2 Rp Rm hcq hpsq
    have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hww
    have hwi0 : wi ≠ 0 := right_ne_zero_of_mul_eq_one hww
    have hne : w ≠ wi := fun e => by
      rw [e, sub_self, zero_pow two_ne_zero] at hd2
      have : p ∣ 32 := (ZMod.natCast_eq_zero_iff 32 p).1 (by exact_mod_cast hd2.symm)
      rcases (Nat.dvd_prime_pow Nat.prime_two).1 (show p ∣ 2 ^ 5 from this) with ⟨k, _, hk⟩
      rcases k with _ | k
      · have := hp.two_le; omega
      · have := hp.eq_one_or_self_of_dvd 2 ⟨2 ^ k, by rw [hk, pow_succ']⟩; omega
    rcases fold_val_bij hp hww with ⟨hcAp, _, hpr_p, _⟩
    have hqphi := prodQ_phi hp hp8 hww hcq
    have hswap := prodQ_swap hp8 hww
    dsimp only at hswap hqphi
    rw [hcAp, hcq, hevq.neg_pow] at hswap
    have hfac := prodP_quad_factor hp b 1 hsw (by rw [hww, Int.cast_one]) hne hw0 hwi0
    dsimp only at hfac
    have hA1 : ((Icc 1 h).filter fun j : ℕ => (w * (j : ZMod p)).val ≤ h).card = q := hcAp.trans hcq
    have hprA1 : (∏ j ∈ (Icc 1 h).filter fun j : ℕ => (w * (j : ZMod p)).val ≤ h, (j : ZMod p)) =
        wi ^ q * ∏ r ∈ Rp, (r : ZMod p) := by
      have h1 := hpr_p (fun r => wi * (r : ZMod p))
      have h2 : ∀ j ∈ (Icc 1 h).filter fun j : ℕ => (w * (j : ZMod p)).val ≤ h,
          wi * (((w * (j : ZMod p)).val : ℕ) : ZMod p) = (j : ZMod p) := fun j _ => by
        rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm wi w, hww, one_mul]
      rw [prod_congr rfl h2] at h1
      rw [h1, prod_mul_distrib, prod_const, hcq]
    rw [hA1, hcq, hprA1, hswap] at hfac
    have hdiff_prod : (w - wi) ^ q * (wi - w) ^ q = (2 : ZMod p) ^ q := by
      rw [show wi - w = -(w - wi) by ring1, hevq.neg_pow, ← pow_add, ← two_mul, pow_mul, hd2, h32q]
    have hfac2 : w ^ q * prodQ p w ^ 2 =
        (OMA.S_mo_423652.P p b 1 : ZMod p) * (2 : ZMod p) ^ q * wi ^ q *
          (∏ r ∈ Rp, (r : ZMod p)) ^ 2 := by
      calc w ^ q * prodQ p w ^ 2 = prodQ p w * (w ^ q * prodQ p w) := by ring1
        _ = (OMA.S_mo_423652.P p b 1 : ZMod p) *
              ((w - wi) ^ q * (wi - w) ^ q) * wi ^ q * (∏ r ∈ Rp, (r : ZMod p)) ^ 2 := by
              rw [hfac]; ring1
        _ = _ := by rw [hdiff_prod]
    have hw2q : w ^ q * w ^ q = 1 := by rw [← pow_add, show q + q = h by omega, hwh]
    have hw_wi : w ^ q * wi ^ q = 1 := by rw [← mul_pow, hww, one_pow]
    have hrr : (∏ r ∈ Rp, (r : ZMod p)) ^ 2 * (∏ s ∈ Rm, (s : ZMod p)) ^ 2 = -1 := by
      rw [← mul_pow, ← prod_union (disjoint_left.2 fun r a b => by
          simp only [Rp, Rm, mem_filter] at a b; omega),
        show Rp ∪ Rm = Icc 1 h by ext r; simp only [Rp, Rm, mem_union, mem_filter, mem_Icc]; omega,
        ← fac_eq_prod, half_fac_sq hp hp8]
    have h1 := congrArg (· ^ 2) hqphi
    rw [mul_pow, mul_pow, one_pow, hpsq, mul_one] at h1
    have hcomb : (OMA.S_mo_423652.P p b 1 : ZMod p) * (2 : ZMod p) ^ q = -1 := by
      have := congrArg (fun z : ZMod p => w ^ q * z * (∏ s ∈ Rm, (s : ZMod p)) ^ 2) hfac2
      have hl : w ^ q * (w ^ q * prodQ p w ^ 2) * (∏ s ∈ Rm, (s : ZMod p)) ^ 2 = 1 := by
        calc w ^ q * (w ^ q * prodQ p w ^ 2) * (∏ s ∈ Rm, (s : ZMod p)) ^ 2
            = (w ^ q * w ^ q) * (prodQ p w ^ 2 * (∏ s ∈ Rm, (s : ZMod p)) ^ 2) := by ring1
          _ = 1 := by rw [hw2q, h1, one_mul]
      have hr : w ^ q * ((OMA.S_mo_423652.P p b 1 : ZMod p) * (2 : ZMod p) ^ q * wi ^ q *
            (∏ r ∈ Rp, (r : ZMod p)) ^ 2) * (∏ s ∈ Rm, (s : ZMod p)) ^ 2 =
          -((OMA.S_mo_423652.P p b 1 : ZMod p) * (2 : ZMod p) ^ q) := by
        calc _ = (OMA.S_mo_423652.P p b 1 : ZMod p) * (2 : ZMod p) ^ q * (w ^ q * wi ^ q) *
              ((∏ r ∈ Rp, (r : ZMod p)) ^ 2 * (∏ s ∈ Rm, (s : ZMod p)) ^ 2) := by ring1
          _ = _ := by rw [hw_wi, hrr]; ring1
      rw [hl, hr] at this; linear_combination this
    calc (OMA.S_mo_423652.P p b 1 : ZMod p)
        = (OMA.S_mo_423652.P p b 1 : ZMod p) * ((2 : ZMod p) ^ q) ^ 2 := by
            rw [two_pow_quarter_sq hp hp8, mul_one]
      _ = ((OMA.S_mo_423652.P p b 1 : ZMod p) * (2 : ZMod p) ^ q) * (2 : ZMod p) ^ q := by ring1
      _ = -((2 : ZMod p) ^ q) := by rw [hcomb, neg_one_mul]
  refine ⟨hone 6 u ui huu (by simpa only [Int.cast_ofNat] using hsum_u)
    huh hdiff2 hcRp hphi2, ?_⟩
  -- For b = -6, w = -u, wi = -ui: Rp(-ui) = Rm(ui) and Φ(-ui) = Φ(ui)⁻¹!
  have hneg_iff : ∀ r ∈ Icc 1 h, ((-ui) * (r : ZMod p)).val ≤ h ↔ h < (ui * (r : ZMod p)).val := by
    intro r hr
    have h0 : 0 < (ui * (r : ZMod p)).val := Nat.pos_of_ne_zero fun e =>
      mul_ne_zero (mul_ne_zero hcz (inv_ne_zero hdz))
        (fun er => absurd (Nat.le_of_dvd (mem_Icc.1 hr).1
          ((ZMod.natCast_eq_zero_iff r p).1 er)) (by have := (mem_Icc.1 hr).2; omega))
        ((ZMod.val_eq_zero _).1 e)
    have hlt := (ui * (r : ZMod p)).val_lt
    have hv : ((-ui) * (r : ZMod p)).val = p - (ui * (r : ZMod p)).val := by
      rw [neg_mul, ZMod.neg_val, if_neg (fun e => ne_of_gt h0 (by rw [e, ZMod.val_zero]))]
    rw [hv]; omega
  have hRp_eq : ((Icc 1 h).filter fun r : ℕ => ((-ui) * (r : ZMod p)).val ≤ h) =
      (Icc 1 h).filter fun s : ℕ => h < (ui * (s : ZMod p)).val :=
    filter_congr fun r hr => hneg_iff r hr
  have hRm_eq : ((Icc 1 h).filter fun s : ℕ => h < ((-ui) * (s : ZMod p)).val) =
      (Icc 1 h).filter fun r : ℕ => (ui * (r : ZMod p)).val ≤ h :=
    filter_congr fun r hr => by have := hneg_iff r hr; omega
  refine hone (-6) (-u) (-ui) (by rw [neg_mul_neg, huu])
    (by push_cast; linear_combination -hsum_u)
    (by rw [Even.neg_pow ⟨q, by omega⟩, huh])
    (by rw [show -u - -ui = -(u - ui) by ring1, neg_sq, hdiff2])
    (by rw [hRp_eq]; exact hcRm) ?_
  rw [hRp_eq, hRm_eq]
  set P1 : ZMod p := ∏ r ∈ (Icc 1 h).filter fun r : ℕ => (ui * (r : ZMod p)).val ≤ h,
    ((Nat.choose (h - 1) (r - 1) : ℕ) : ZMod p)
  set P2 : ZMod p := ∏ s ∈ (Icc 1 h).filter fun s : ℕ => h < (ui * (s : ZMod p)).val,
    ((Nat.choose (h - 1) (s - 1) : ℕ) : ZMod p)
  have hinv : P2 * P1⁻¹ = (P1 * P2⁻¹)⁻¹ := by rw [mul_inv, inv_inv, mul_comm]
  rw [hinv, inv_pow, hphi2, inv_one]

/-! ## Section 5. Proof of Conjecture 2: `P p (±4) 2 ≡ -1 [ZMOD p]` -/

private lemma prod_H_pm_inv {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1)
    {r : ℕ} (hr : r ∈ Icc 1 ((p - 1) / 2)) :
    let h := (p - 1) / 2
    (∏ b ∈ Icc 1 h, if (b : ZMod p) = (r : ZMod p) then 1 else (b : ZMod p) - (r : ZMod p)) *
    (∏ b ∈ Icc 1 h, if (b : ZMod p) = -(r : ZMod p) then 1 else (b : ZMod p) - -(r : ZMod p)) =
      (r : ZMod p)⁻¹ := by
  intro h; let q := (p - 1) / 4
  have hr1 := (mem_Icc.1 hr).1; have hr2 := (mem_Icc.1 hr).2
  have hrz : (r : ZMod p) ≠ 0 := hp8_h_ne0 hr1 hr2
  have hv1 : (r : ZMod p).val = r := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt hr2 hp8_lt)]
  have hv2 : (-(r : ZMod p)).val = p - r := by rw [ZMod.neg_val, if_neg hrz, hv1]
  rw [prod_H_linear hp hp8 _ hrz, prod_H_linear hp hp8 _ (neg_ne_zero.2 hrz),
    hv1, hv2, if_pos hr2, if_neg (by omega), show p - (p - r) = r by omega]
  have hws := wilson_split hp (hp8_ne2 hp8) (show r + h ≤ p - 1 by omega)
  rw [show p - 1 - (r + h) = h - r by omega] at hws
  have hrf : (r.factorial : ZMod p) = (r : ZMod p) * ((r - 1).factorial : ZMod p) := by
    rcases r with _ | r'
    · omega
    · simp only [Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
  have hsgn : (-1 : ZMod p) ^ (r - 1) * (-1 : ZMod p) ^ (r + h + 1) = 1 := by
    rw [← pow_add, show r - 1 + (r + h + 1) = 2 * (r + q) by omega, pow_mul, neg_one_sq, one_pow]
  rw [hrf, mul_inv]
  calc _ = (r : ZMod p)⁻¹ * (((r - 1).factorial : ZMod p) * ((r - 1).factorial : ZMod p)⁻¹) *
        ((-1 : ZMod p) ^ (r - 1) *
          (((r + h).factorial : ZMod p) * ((h - r).factorial : ZMod p))) := by ring1
    _ = (r : ZMod p)⁻¹ := by
        rw [mul_inv_cancel₀ (fac_ne_zero hp
          (lt_of_le_of_lt (le_trans (Nat.sub_le r 1) hr2) hp8_lt)), hws, hsgn, mul_one, mul_one]

private lemma prodP_neg2_neg1 {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1) :
    (OMA.S_mo_423652.P p (-2) (-1) : ZMod p) = -((2 : ZMod p) ^ ((p - 1) / 4)) := by
  let h := (p - 1) / 2
  let q := (p - 1) / 4
  obtain ⟨s, hs, hs0⟩ := exists_sqrt2 (p := p) hp8
  let eta : ZMod p := 1 + s
  let etai : ZMod p := s - 1
  have hee : eta * etai = 1 := by dsimp only [eta, etai]; linear_combination hs
  have heta0 : eta ≠ 0 := left_ne_zero_of_mul_eq_one hee
  have hetai0 : etai ≠ 0 := right_ne_zero_of_mul_eq_one hee
  -- Step 1: prodQ p eta * prodQ p (-eta) * h! = 1
  have hqq : prodQ p eta * prodQ p (-eta) * (h.factorial : ZMod p) = 1 := by
    have hpair_r : ∀ r ∈ Icc 1 h,
        (∏ i ∈ Icc 1 h, if (i : ZMod p) = (r : ZMod p) then 1 else (i : ZMod p) - (r : ZMod p)) *
        (∏ i ∈ Icc 1 h, if (i : ZMod p) = -(r : ZMod p) then 1 else (i : ZMod p) - -(r : ZMod p)) =
        (r : ZMod p)⁻¹ := fun r hr => prod_H_pm_inv hp hp8 hr
    let A := (Icc 1 h).filter fun j : ℕ => (eta * (j : ZMod p)).val ≤ h
    let B := (Icc 1 h).filter fun j : ℕ => h < (eta * (j : ZMod p)).val
    let R1 := (Icc 1 h).filter fun r : ℕ => (etai * (r : ZMod p)).val ≤ h
    let R2 := (Icc 1 h).filter fun r : ℕ => h < (etai * (r : ZMod p)).val
    rcases fold_val_bij hp hee with ⟨_, _, hprA, hprB⟩
    unfold prodQ; dsimp only; rw [← prod_mul_distrib]
    have hcol : ∀ j ∈ Icc 1 h,
        (∏ i ∈ Icc 1 h,
            if (i : ZMod p) = eta * (j : ZMod p) then 1 else (i : ZMod p) - eta * (j : ZMod p)) *
        (∏ i ∈ Icc 1 h,
            if (i : ZMod p) = -eta * (j : ZMod p) then 1 else (i : ZMod p) - -eta * (j : ZMod p)) =
        if (eta * (j : ZMod p)).val ≤ h then (((eta * (j : ZMod p)).val : ℕ) : ZMod p)⁻¹
        else (((p - (eta * (j : ZMod p)).val : ℕ) : ZMod p))⁻¹ := fun j hj => by
      have hpos : 0 < (eta * (j : ZMod p)).val := Nat.pos_of_ne_zero fun e =>
        mul_ne_zero heta0 (fun ej => absurd (Nat.le_of_dvd (mem_Icc.1 hj).1
          ((ZMod.natCast_eq_zero_iff j p).1 ej))
            (not_le_of_gt (lt_of_le_of_lt (mem_Icc.1 hj).2 hp8_lt)))
          ((ZMod.val_eq_zero _).1 e)
      have hlt := (eta * (j : ZMod p)).val_lt
      by_cases hle : (eta * (j : ZMod p)).val ≤ h
      · rw [if_pos hle, ← hpair_r _ (mem_Icc.2 ⟨hpos, hle⟩), ZMod.natCast_zmod_val, neg_mul]
      · rw [if_neg hle, ← hpair_r _ (mem_Icc.2 ⟨by omega, by omega⟩), mul_comm]
        rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val,
          neg_neg, neg_mul]
    have hunA : A ∪ B = Icc 1 h := (filter_le_part (Icc 1 h) _ h).1
    have hdjA : Disjoint A B := (filter_le_part (Icc 1 h) _ h).2
    have hunR : R1 ∪ R2 = Icc 1 h := (filter_le_part (Icc 1 h) _ h).1
    have hdjR : Disjoint R1 R2 := (filter_le_part (Icc 1 h) _ h).2
    rw [prod_congr rfl hcol, ← hunA, prod_union hdjA,
      prod_congr rfl (fun j hj => if_pos (mem_filter.1 hj).2),
      prod_congr rfl (fun j hj => if_neg (not_le.2 (mem_filter.1 hj).2)),
      hprA (fun r => (r : ZMod p)⁻¹), hprB (fun r => (r : ZMod p)⁻¹),
      ← prod_union hdjR, hunR, prod_inv_distrib, ← fac_eq_prod,
      inv_mul_cancel₀ (fac_ne_zero hp hp8_lt)]
  -- Step 2: swap -eta ↔ -etai and factor P p (-2) (-1)
  let Am := (Icc 1 h).filter fun j : ℕ => ((-eta) * (j : ZMod p)).val ≤ h
  let Ap := (Icc 1 h).filter fun j : ℕ => (eta * (j : ZMod p)).val ≤ h
  have hswap := prodQ_swap hp8 (show (-eta) * (-etai) = 1 by rw [neg_mul_neg, hee])
  dsimp only at hswap; rw [neg_neg] at hswap
  have hne : eta ≠ -etai := fun e => by
    have : (2 : ZMod p) * s = 0 := by dsimp only [eta, etai] at e; linear_combination e
    exact mul_ne_zero (zp2_ne0 hp8) hs0 this
  have hfac := prodP_quad_factor hp (-2) (-1)
    (show eta + -etai = -((-2 : ℤ) : ZMod p) by dsimp only [eta, etai]; push_cast; ring1)
    (show eta * -etai = ((-1 : ℤ) : ZMod p) by rw [mul_neg, hee, Int.cast_neg, Int.cast_one])
    hne heta0 (neg_ne_zero.2 hetai0)
  dsimp only at hfac
  rcases fold_val_bij hp (show (-eta) * (-etai) = 1 by rw [neg_mul_neg, hee])
    with ⟨hcAm, _, hprAm, _⟩
  have hprR : (∏ r ∈ (Icc 1 h).filter fun r : ℕ => ((-etai) * (r : ZMod p)).val ≤ h, (r : ZMod p)) =
      (-eta) ^ Am.card * ∏ j ∈ Am, (j : ZMod p) := by
    have h0 := hprAm (fun r => (r : ZMod p))
    rw [← h0]
    trans (∏ j ∈ Am, (-eta) * (j : ZMod p))
    · exact prod_congr rfl fun j _ => ZMod.natCast_zmod_val ((-eta) * (j : ZMod p))
    · rw [prod_mul_distrib, prod_const]
  have hAm_eq : Am = (Icc 1 h).filter fun j : ℕ => h < (eta * (j : ZMod p)).val :=
    filter_congr fun j hj => by
      have hz : eta * (j : ZMod p) ≠ 0 := mul_ne_zero heta0 fun e =>
        absurd (Nat.le_of_dvd (mem_Icc.1 hj).1 ((ZMod.natCast_eq_zero_iff j p).1 e))
          (not_le_of_gt (lt_of_le_of_lt (mem_Icc.1 hj).2 hp8_lt))
      have hpos : 0 < (eta * (j : ZMod p)).val :=
        Nat.pos_of_ne_zero fun e => hz ((ZMod.val_eq_zero _).1 e)
      have hlt := (eta * (j : ZMod p)).val_lt
      rw [neg_mul, ZMod.neg_val, if_neg hz]; omega
  have hun : Ap ∪ Am = Icc 1 h := by
    rw [hAm_eq]; ext j; simp only [Ap, mem_union, mem_filter, mem_Icc]; omega
  have hdj : Disjoint Ap Am := by
    rw [hAm_eq]; exact disjoint_left.2 fun j a b => by simp only [Ap, mem_filter] at a b; omega
  have hsum_c : Ap.card + Am.card = h := by
    rw [← card_union_of_disjoint hdj, hun, Nat.card_Icc]; omega
  have hpr_all : (∏ j ∈ Ap, (j : ZMod p)) * (∏ j ∈ Am, (j : ZMod p)) = (h.factorial : ZMod p) := by
    rw [← prod_union hdj, hun, fac_eq_prod]
  have hdiff : eta - -etai = 2 * s := by dsimp only [eta, etai]; ring1
  have h2sh : (2 * s) ^ h = (2 : ZMod p) ^ q := by
    rw [mul_pow, two_pow_half_one hp hp8, one_mul, show h = 2 * q by omega, pow_mul, hs]
  rw [← hcAm, hprR, hdiff, show -etai - eta = -(2 * s) by rw [← hdiff]; ring1, neg_pow] at hfac
  have hfac2 : prodQ p eta * (eta ^ Am.card * prodQ p (-eta)) =
      (OMA.S_mo_423652.P p (-2) (-1) : ZMod p) * (2 : ZMod p) ^ q * eta ^ Am.card *
        (h.factorial : ZMod p) := by
    rw [← hswap, hfac]
    calc _ = (OMA.S_mo_423652.P p (-2) (-1) : ZMod p) * ((2 * s) ^ Ap.card * (2 * s) ^ Am.card) *
          ((-1 : ZMod p) ^ Am.card * (-eta) ^ Am.card) *
          ((∏ j ∈ Ap, (j : ZMod p)) * (∏ j ∈ Am, (j : ZMod p))) := by ring1
      _ = _ := by
          rw [← pow_add, hsum_c, h2sh, ← mul_pow, neg_one_mul, neg_neg, hpr_all]
  have h1 : (OMA.S_mo_423652.P p (-2) (-1) : ZMod p) * (2 : ZMod p) ^ q = -1 := by
    have he2 := mul_left_cancel₀ (pow_ne_zero Am.card heta0) (by
      calc eta ^ Am.card * ((OMA.S_mo_423652.P p (-2) (-1) : ZMod p) * (2 : ZMod p) ^ q *
              (h.factorial : ZMod p) ^ 2)
          = (OMA.S_mo_423652.P p (-2) (-1) : ZMod p) * (2 : ZMod p) ^ q * eta ^ Am.card *
              (h.factorial : ZMod p) * (h.factorial : ZMod p) := by ring1
        _ = eta ^ Am.card * (prodQ p eta * prodQ p (-eta) * (h.factorial : ZMod p)) := by
            rw [← hfac2]; ring1
        _ = eta ^ Am.card * 1 := by rw [hqq])
    rw [half_fac_sq hp hp8] at he2; linear_combination -he2
  calc (OMA.S_mo_423652.P p (-2) (-1) : ZMod p)
      = ((OMA.S_mo_423652.P p (-2) (-1) : ZMod p) * (2 : ZMod p) ^ q) * (2 : ZMod p) ^ q := by
          rw [mul_assoc, ← sq, two_pow_quarter_sq hp hp8, mul_one]
    _ = -((2 : ZMod p) ^ q) := by rw [h1, neg_one_mul]

private lemma prod_hh_diag {M : Type*} [CommMonoid M] (h : ℕ) (F : ℕ × ℕ → M) (G : ℕ → M)
    (heq : ∀ i, 1 ≤ i → i ≤ h → F (i, i) = G i) :
    (∏ ij ∈ (Icc 1 h ×ˢ Icc 1 h).filter (fun ij => ij.1 = ij.2), F ij) = ∏ i ∈ Icc 1 h, G i :=
  prod_bij (fun ij _ => ij.1) (fun ij h0 => (mem_product.1 (mem_filter.1 h0).1).1)
    (fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ e => by simp only [mem_filter] at h₁ h₂; exact Prod.ext e (by omega))
    (fun i hi => ⟨(i, i), mem_filter.2 ⟨mem_product.2 ⟨hi, hi⟩, rfl⟩, rfl⟩)
    (fun ⟨i, j⟩ h0 => by
      simp only [mem_filter, mem_product, mem_Icc] at h0
      rcases h0 with ⟨⟨hi, _⟩, rfl⟩; exact heq i hi.1 hi.2)

private lemma conj2_tot {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1) :
    let h := (p - 1) / 2
    let f2 (a b : ℕ) : ZMod p :=
      if (2 : ZMod p) * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2 = 0 then 1
      else (2 : ZMod p) * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2
    let HH := Icc 1 h ×ˢ Icc 1 h
    (∏ ab ∈ HH.filter (fun ab => ab.1 < ab.2), f2 ab.1 ab.2) *
      (∏ ab ∈ HH.filter (fun ab => ab.2 < ab.1), f2 ab.1 ab.2) = 1 ∧
    (∏ ab ∈ HH.filter (fun ab => ab.1 + ab.2 ≤ h), f2 ab.1 ab.2) *
      (∏ ab ∈ HH.filter (fun ab => h < ab.1 + ab.2), f2 ab.1 ab.2) = -1 := by
  let h := (p - 1) / 2
  let q := (p - 1) / 4
  have hevh : Even h := hp8_evh hp8
  let f2 (a b : ℕ) : ZMod p :=
    if (2 : ZMod p) * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2 = 0 then 1
    else (2 : ZMod p) * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2
  let HH := Icc 1 h ×ˢ Icc 1 h
  let Tlt := ∏ ab ∈ HH.filter (fun ab => ab.1 < ab.2), f2 ab.1 ab.2
  let Tgt := ∏ ab ∈ HH.filter (fun ab => ab.2 < ab.1), f2 ab.1 ab.2
  let Sm := ∏ ab ∈ HH.filter (fun ab => ab.1 + ab.2 ≤ h), f2 ab.1 ab.2
  let Sp := ∏ ab ∈ HH.filter (fun ab => h < ab.1 + ab.2), f2 ab.1 ab.2
  -- Total product ∏_{a, b ∈ H} f2 a b = -1
  have htot : (∏ ab ∈ HH, f2 ab.1 ab.2) = -1 := by
    obtain ⟨s, hs, hs0⟩ := exists_sqrt2 (p := p) hp8
    have hsi : s * (s * (2 : ZMod p)⁻¹) = 1 := by
      have h20 : (2 : ZMod p) ≠ 0 := zp2_ne0 hp8
      rw [← mul_assoc, ← sq, hs, mul_inv_cancel₀ h20]
    have hrow_r : ∀ r ∈ Icc 1 h,
        (∏ b ∈ Icc 1 h, if (r : ZMod p) ^ 2 - (b : ZMod p) ^ 2 = 0 then 1
          else (r : ZMod p) ^ 2 - (b : ZMod p) ^ 2) =
        -((2 : ZMod p)⁻¹ * ((r : ZMod p) ^ 2)⁻¹) := fun r hr => by
      have hr1 := (mem_Icc.1 hr).1; have hr2 := (mem_Icc.1 hr).2
      have hrz : (r : ZMod p) ≠ 0 := hp8_h_ne0 hr1 hr2
      have h20 : (2 : ZMod p) ≠ 0 := zp2_ne0 hp8
      have hterm : ∀ b ∈ Icc 1 h,
          (if (r : ZMod p) ^ 2 - (b : ZMod p) ^ 2 = 0 then (1 : ZMod p)
            else (r : ZMod p) ^ 2 - (b : ZMod p) ^ 2) =
          (-1 : ZMod p) * (if b = r then -((2 : ZMod p)⁻¹ * (r : ZMod p)⁻¹) else 1) *
            (if (b : ZMod p) = (r : ZMod p) then 1 else (b : ZMod p) - (r : ZMod p)) *
            (if (b : ZMod p) = -(r : ZMod p) then 1 else (b : ZMod p) - -(r : ZMod p)) := by
        intro b hb
        have hnb : (b : ZMod p) ≠ -(r : ZMod p) := fun e => by
          have : p ∣ b + r := (ZMod.natCast_eq_zero_iff _ p).1 (by
            push_cast; linear_combination e)
          have := Nat.le_of_dvd (by omega) this; have := (mem_Icc.1 hb).2; omega
        have heq : b = r ↔ (b : ZMod p) = (r : ZMod p) :=
          ⟨fun e => e ▸ rfl, fun e => by
            have := congrArg ZMod.val e
            rwa [ZMod.val_natCast, ZMod.val_natCast,
              Nat.mod_eq_of_lt (lt_of_le_of_lt (mem_Icc.1 hb).2 hp8_lt),
              Nat.mod_eq_of_lt (lt_of_le_of_lt hr2 hp8_lt)] at this⟩
        by_cases hbr : b = r
        · subst hbr; rw [if_pos (sub_self _), if_pos rfl, if_pos rfl, if_neg hnb]
          apply mul_left_cancel₀ (mul_ne_zero h20 hrz)
          calc (2 : ZMod p) * b * 1
              = (2 * (2 : ZMod p)⁻¹) * (b * (b : ZMod p)⁻¹) * (2 * b) := by
                rw [mul_inv_cancel₀ h20, mul_inv_cancel₀ hrz, one_mul, one_mul, mul_one]
            _ = _ := by ring1
        · have hbr' : (b : ZMod p) ≠ (r : ZMod p) := mt heq.2 hbr
          have hsq' : (r : ZMod p) ^ 2 - (b : ZMod p) ^ 2 ≠ 0 := fun e => by
            have : ((r : ZMod p) - (b : ZMod p)) * ((r : ZMod p) + (b : ZMod p)) = 0 := by
              linear_combination e
            rcases mul_eq_zero.1 this with h1 | h2
            · exact hbr' (sub_eq_zero.1 h1).symm
            · exact hnb (eq_neg_of_add_eq_zero_right h2)
          rw [if_neg hsq', if_neg hbr, if_neg hbr', if_neg hnb]; ring1
      have hlin := prod_H_pm_inv hp hp8 hr
      have hsing : (∏ b ∈ Icc 1 h, if b = r then -((2 : ZMod p)⁻¹ * (r : ZMod p)⁻¹) else 1) =
          -((2 : ZMod p)⁻¹ * (r : ZMod p)⁻¹) := by
        rw [prod_eq_single r (fun b _ hne => if_neg hne) (fun ha => absurd hr ha), if_pos rfl]
      rw [prod_congr rfl hterm, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib,
        prod_const, card_icc_one h, hevh.neg_one_pow, one_mul,
        hsing, mul_assoc, hlin, sq, mul_inv]; ring1
    rcases fold_val_bij hp hsi with ⟨_, _, hprA, hprB⟩
    let A := (Icc 1 h).filter fun a : ℕ => (s * (a : ZMod p)).val ≤ h
    let B := (Icc 1 h).filter fun a : ℕ => h < (s * (a : ZMod p)).val
    let R1 := (Icc 1 h).filter fun r : ℕ => (s * (2 : ZMod p)⁻¹ * (r : ZMod p)).val ≤ h
    let R2 := (Icc 1 h).filter fun r : ℕ => h < (s * (2 : ZMod p)⁻¹ * (r : ZMod p)).val
    have hrow : ∀ a ∈ Icc 1 h, (∏ b ∈ Icc 1 h, f2 a b) =
        if (s * (a : ZMod p)).val ≤ h then
          -((2 : ZMod p)⁻¹ * ((((s * (a : ZMod p)).val : ℕ) : ZMod p) ^ 2)⁻¹)
        else -((2 : ZMod p)⁻¹ * (((p - (s * (a : ZMod p)).val : ℕ) : ZMod p) ^ 2)⁻¹) := by
      intro a ha
      have hpos : 0 < (s * (a : ZMod p)).val := Nat.pos_of_ne_zero fun e =>
        mul_ne_zero hs0 (fun ea => absurd (Nat.le_of_dvd (mem_Icc.1 ha).1
          ((ZMod.natCast_eq_zero_iff a p).1 ea)) (by have := (mem_Icc.1 ha).2; omega))
          ((ZMod.val_eq_zero _).1 e)
      have hlt := (s * (a : ZMod p)).val_lt
      by_cases hle : (s * (a : ZMod p)).val ≤ h
      · rw [if_pos hle, ← hrow_r _ (mem_Icc.2 ⟨hpos, hle⟩)]
        exact prod_congr rfl fun b _ => by
          dsimp only [f2]; rw [ZMod.natCast_zmod_val, mul_pow, hs]
      · rw [if_neg hle, ← hrow_r _ (mem_Icc.2 ⟨by omega, by omega⟩)]
        exact prod_congr rfl fun b _ => by
          dsimp only [f2]; rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub,
            ZMod.natCast_zmod_val, neg_sq, mul_pow, hs]
    have hunA : A ∪ B = Icc 1 h := (filter_le_part (Icc 1 h) _ h).1
    have hdjA : Disjoint A B := (filter_le_part (Icc 1 h) _ h).2
    have hunR : R1 ∪ R2 = Icc 1 h := (filter_le_part (Icc 1 h) _ h).1
    have hdjR : Disjoint R1 R2 := (filter_le_part (Icc 1 h) _ h).2
    rw [prod_product, prod_congr rfl hrow, ← hunA, prod_union hdjA,
      prod_congr rfl (fun a ha => if_pos (mem_filter.1 ha).2),
      prod_congr rfl (fun a ha => if_neg (not_le.2 (mem_filter.1 ha).2)),
      hprA (fun r => -((2 : ZMod p)⁻¹ * ((r : ZMod p) ^ 2)⁻¹)),
      hprB (fun r => -((2 : ZMod p)⁻¹ * ((r : ZMod p) ^ 2)⁻¹)),
      ← prod_union hdjR, hunR, prod_neg, card_icc_one h,
      hevh.neg_one_pow, one_mul, prod_mul_distrib, prod_const, card_icc_one h,
      inv_pow, two_pow_half_one hp hp8, inv_one, one_mul,
      prod_inv_distrib, prod_pow, ← fac_eq_prod, half_fac_sq hp hp8, inv_neg, inv_one]
  -- (i) Tlt * Tgt = 1 and Sm * Sp = -1
  have hTT : Tlt * Tgt = 1 := by
    have hsp : HH = HH.filter (fun ab => ab.1 < ab.2) ∪
        HH.filter (fun ab => ab.2 < ab.1) ∪ HH.filter (fun ab => ab.1 = ab.2) := (hh_tri HH).1
    have hdiag : (∏ ab ∈ HH.filter (fun ab => ab.1 = ab.2), f2 ab.1 ab.2) = -1 := by
      have hb : (∏ ab ∈ HH.filter (fun ab => ab.1 = ab.2), f2 ab.1 ab.2) =
          ∏ a ∈ Icc 1 h, (a : ZMod p) ^ 2 :=
        prod_hh_diag h _ _ (fun a ha1 ha2 => by
          dsimp only [f2]
          rw [show (2 : ZMod p) * (a : ZMod p) ^ 2 - (a : ZMod p) ^ 2 = (a : ZMod p) ^ 2 by ring1,
            if_neg (pow_ne_zero 2 (hp8_h_ne0 ha1 ha2))])
      rw [hb, prod_pow, ← fac_eq_prod, half_fac_sq hp hp8]
    have ht := htot; rw [hsp, prod_union (hh_tri HH).2.1, prod_union (hh_tri HH).2.2,
      hdiag] at ht
    change Tlt * Tgt * (-1) = -1 at ht; linear_combination -ht
  have hSS : Sm * Sp = -1 := by
    have hsp : HH = HH.filter (fun ab => ab.1 + ab.2 ≤ h) ∪
        HH.filter (fun ab => h < ab.1 + ab.2) := hh_dichot HH h
    have ht := htot; rw [hsp, prod_union (hh_di_disj HH h)] at ht; exact ht
  exact ⟨hTT, hSS⟩

private lemma prod_hh_lt1 {M : Type*} [CommMonoid M] (h : ℕ) (F G : ℕ × ℕ → M)
    (heq : ∀ i j, 1 ≤ i → j ≤ h → i < j → F (i, j) = G (j, j - i)) :
    (∏ ij ∈ (Icc 1 h ×ˢ Icc 1 h).filter (fun ij => ij.1 < ij.2), F ij) =
      ∏ ab ∈ (Icc 1 h ×ˢ Icc 1 h).filter (fun ab => ab.2 < ab.1), G ab :=
  prod_bij (fun ij _ => (ij.2, ij.2 - ij.1))
    (fun ⟨_, _⟩ h0 => by simp only [mem_filter, mem_product, mem_Icc] at h0 ⊢; omega)
    (fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ e => by
      simp only [mem_filter, Prod.mk.injEq] at h₁ h₂ e; exact Prod.ext (by omega) e.1)
    (fun ⟨a, b⟩ h0 => ⟨(a - b, a),
      by simp only [mem_filter, mem_product, mem_Icc] at h0 ⊢; omega,
      by simp only [mem_filter] at h0; exact Prod.ext rfl (by omega)⟩)
    (fun ⟨i, j⟩ h0 => by
      simp only [mem_filter, mem_product, mem_Icc] at h0; exact heq i j h0.1.1.1 h0.1.2.2 h0.2)

private lemma prod_hh_gt1 {M : Type*} [CommMonoid M] (h : ℕ) (F G : ℕ × ℕ → M)
    (heq : ∀ i j, 1 ≤ j → i ≤ h → j < i → F (i, j) = G (j, i - j)) :
    (∏ ij ∈ (Icc 1 h ×ˢ Icc 1 h).filter (fun ij => ij.2 < ij.1), F ij) =
      ∏ ab ∈ (Icc 1 h ×ˢ Icc 1 h).filter (fun ab => ab.1 + ab.2 ≤ h), G ab :=
  prod_bij (fun ij _ => (ij.2, ij.1 - ij.2))
    (fun ⟨_, _⟩ h0 => by simp only [mem_filter, mem_product, mem_Icc] at h0 ⊢; omega)
    (fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ e => by
      simp only [mem_filter, Prod.mk.injEq] at h₁ h₂ e; exact Prod.ext (by omega) e.1)
    (fun ⟨a, b⟩ h0 => ⟨(a + b, a),
      by simp only [mem_filter, mem_product, mem_Icc] at h0 ⊢; omega,
      Prod.ext rfl (Nat.add_sub_cancel_left a b)⟩)
    (fun ⟨i, j⟩ h0 => by
      simp only [mem_filter, mem_product, mem_Icc] at h0; exact heq i j h0.1.2.1 h0.1.1.2 h0.2)

private lemma conj2_diag {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1)
    (c0 : ZMod p) (hc0 : c0 = 1 ∨ c0 = -1) :
    let h := (p - 1) / 2
    let HH := Icc 1 h ×ˢ Icc 1 h
    (∏ ij ∈ HH.filter (fun ij => ij.1 = ij.2),
      if c0 * ((2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
          (ij.1 : ZMod p) ^ 2) = 0 then 1
      else c0 * ((2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
          (ij.1 : ZMod p) ^ 2)) = -1 := by
  let h := (p - 1) / 2
  have hevh : Even h := hp8_evh hp8
  let HH := Icc 1 h ×ˢ Icc 1 h
  have hdiag_f : ∀ c0 : ZMod p, (c0 = 1 ∨ c0 = -1) →
      (∏ ij ∈ HH.filter (fun ij => ij.1 = ij.2),
        if c0 * ((2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            (ij.1 : ZMod p) ^ 2) = 0 then 1
        else c0 * ((2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            (ij.1 : ZMod p) ^ 2)) = -1 := fun c0 hc0 => by
    have hb : (∏ ij ∈ HH.filter (fun ij => ij.1 = ij.2),
        if c0 * ((2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            (ij.1 : ZMod p) ^ 2) = 0 then 1
        else c0 * ((2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            (ij.1 : ZMod p) ^ 2)) =
        ∏ i ∈ Icc 1 h, (-c0) * (i : ZMod p) ^ 2 :=
      prod_hh_diag h _ _ (fun i hi1 hi2 => by
          have hi : 1 ≤ i ∧ i ≤ h := ⟨hi1, hi2⟩
          have hc0nz : c0 ≠ 0 := hc0.elim (· ▸ one_ne_zero) (· ▸ neg_ne_zero.2 one_ne_zero)
          have hiz : (i : ZMod p) ≠ 0 := hp8_h_ne0 hi.1 hi.2
          rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_sub, mul_neg,
            if_neg (neg_ne_zero.2 (mul_ne_zero hc0nz (pow_ne_zero 2 hiz))), neg_mul])
    rw [hb, prod_mul_distrib, prod_const, card_icc_one h,
      show (-c0) ^ h = 1 from hc0.elim (fun e => by rw [e]; exact hevh.neg_one_pow)
        (fun e => by rw [e, neg_neg, one_pow]), one_mul,
      prod_pow, ← fac_eq_prod, half_fac_sq hp hp8]
  exact hdiag_f c0 hc0

private lemma conj2_p21 {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1) :
    let h := (p - 1) / 2
    let f2 (a b : ℕ) : ZMod p :=
      if (2 : ZMod p) * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2 = 0 then 1
      else (2 : ZMod p) * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2
    let HH := Icc 1 h ×ˢ Icc 1 h
    (OMA.S_mo_423652.P p (-2) (-1) : ZMod p) =
      -((∏ ab ∈ HH.filter (fun ab => ab.2 < ab.1), f2 ab.1 ab.2) *
        (∏ ab ∈ HH.filter (fun ab => ab.1 + ab.2 ≤ h), f2 ab.1 ab.2)) := by
  let h := (p - 1) / 2
  let q := (p - 1) / 4
  have hevh : Even h := hp8_evh hp8
  let f2 (a b : ℕ) : ZMod p :=
    if (2 : ZMod p) * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2 = 0 then 1
    else (2 : ZMod p) * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2
  let HH := Icc 1 h ×ˢ Icc 1 h
  let Tlt := ∏ ab ∈ HH.filter (fun ab => ab.1 < ab.2), f2 ab.1 ab.2
  let Tgt := ∏ ab ∈ HH.filter (fun ab => ab.2 < ab.1), f2 ab.1 ab.2
  let Sm := ∏ ab ∈ HH.filter (fun ab => ab.1 + ab.2 ≤ h), f2 ab.1 ab.2
  let Sp := ∏ ab ∈ HH.filter (fun ab => h < ab.1 + ab.2), f2 ab.1 ab.2
  have hf2_sym : ∀ a b : ℕ, a ≤ p → b ≤ p →
      f2 (p - a) b = f2 a b ∧ f2 a (p - b) = f2 a b := fun a b ha hb => by
    constructor <;> dsimp only [f2]
    · simp only [Nat.cast_sub ha, ZMod.natCast_self, zero_sub, neg_sq]
    · simp only [Nat.cast_sub hb, ZMod.natCast_self, zero_sub, neg_sq]
  have hf2_val : ∀ (x y : ZMod p) (a b : ℕ), (a : ZMod p) ^ 2 = x ^ 2 → (b : ZMod p) ^ 2 = y ^ 2 →
      (if (2 : ZMod p) * x ^ 2 - y ^ 2 = 0 then 1 else (2 : ZMod p) * x ^ 2 - y ^ 2) = f2 a b :=
    fun _ _ _ _ hx hy => by dsimp only [f2]; rw [hx, hy]
  -- (iii) P(-2, -1) = -Tgt * Sm
  have hP21 : (OMA.S_mo_423652.P p (-2) (-1) : ZMod p) = -(Tgt * Sm) := by
    rw [prodP_cast]; dsimp only; rw [← prod_product']
    have hg : ∀ ij ∈ HH,
        (if (ij.1 : ZMod p) ^ 2 + ((-2 : ℤ) : ZMod p) * (ij.1 : ZMod p) * (ij.2 : ZMod p) +
            ((-1 : ℤ) : ZMod p) * (ij.2 : ZMod p) ^ 2 = 0 then (1 : ZMod p)
          else (ij.1 : ZMod p) ^ 2 + ((-2 : ℤ) : ZMod p) * (ij.1 : ZMod p) * (ij.2 : ZMod p) +
            ((-1 : ℤ) : ZMod p) * (ij.2 : ZMod p) ^ 2) =
        if (-1 : ZMod p) * ((2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
            ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2) = 0 then 1
        else (-1 : ZMod p) * ((2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
            ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2) := fun ⟨i, j⟩ _ => by
      have : (i : ZMod p) ^ 2 + ((-2 : ℤ) : ZMod p) * (i : ZMod p) * (j : ZMod p) +
          ((-1 : ℤ) : ZMod p) * (j : ZMod p) ^ 2 =
          (-1 : ZMod p) * ((2 : ZMod p) * (j : ZMod p) ^ 2 -
            ((i : ZMod p) - (j : ZMod p)) ^ 2) := by push_cast; ring1
      rw [this]
    -- Pull (-1) out of ALL non-zero factors at once: #{(i,j)∈HH : 2j^2=(i-j)^2} is even?
    -- Actually count zeros of 2a^2 = b^2: on Tgt + Sm + diag! Note if 2a^2 - b^2 = 0 then f2=1!
    have hsp : HH = HH.filter (fun ij => ij.1 < ij.2) ∪
        HH.filter (fun ij => ij.2 < ij.1) ∪ HH.filter (fun ij => ij.1 = ij.2) := (hh_tri HH).1
    let g2 (a b : ℕ) : ZMod p :=
      if (2 : ZMod p) * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2 = 0 then -1 else f2 a b
    have htot_neg : (∏ ij ∈ HH,
        if (-1 : ZMod p) * ((2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
            ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2) = 0 then (1 : ZMod p)
        else (-1 : ZMod p) * ((2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
            ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2)) =
        (∏ ij ∈ HH, if (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
            ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 = 0 then -1 else 1) *
        (∏ ij ∈ HH, if (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
            ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 = 0 then 1
          else (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
            ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2) := by
      have ht : ∀ ij ∈ HH,
          (if (-1 : ZMod p) * ((2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
              ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2) = 0 then (1 : ZMod p)
            else (-1 : ZMod p) * ((2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
              ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2)) =
          (-1 : ZMod p) *
            (if (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
                ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 = 0 then -1 else 1) *
            (if (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
                ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 = 0 then 1
              else (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
                ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2) := fun ij _ => by
        by_cases hz : (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
            ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 = 0
        · simp only [hz, mul_zero, ↓reduceIte, neg_mul, one_mul, neg_neg]
        · rw [if_neg (by rw [neg_one_mul, neg_eq_zero]; exact hz), if_neg hz, if_neg hz]; ring1
      rw [prod_congr rfl ht, prod_mul_distrib, prod_mul_distrib, prod_const,
        show HH.card = h * h by simp only [HH, card_product, Nat.card_Icc, Nat.add_sub_cancel],
        (hevh.mul_right h).neg_one_pow, one_mul]
    have hzeros1 : (∏ ij ∈ HH, if (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
        ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 = 0 then (-1 : ZMod p) else 1) = 1 := by
      obtain ⟨s, hs⟩ : ∃ s : ZMod p, s ^ 2 = 2 := by
        rcases exists_sqrt2 (p := p) hp8 with ⟨s, hs, _⟩; exact ⟨s, hs⟩
      have heta0 : (1 + s) ≠ 0 := fun e => by
        have : s = -1 := by linear_combination e
        rw [this, neg_one_sq] at hs
        have h10 : (1 : ZMod p) = 0 := by linear_combination hs.symm
        exact one_ne_zero h10
      have hfac_z : ∀ j ∈ Icc 1 h, ∀ i ∈ Icc 1 h,
          ((2 : ZMod p) * (j : ZMod p) ^ 2 - ((i : ZMod p) - (j : ZMod p)) ^ 2 = 0) ↔
          ((i : ZMod p) = (1 + s) * (j : ZMod p) ∨
            (i : ZMod p) = (1 - s) * (j : ZMod p)) := fun j _ i _ => by
        rw [show (2 : ZMod p) * (j : ZMod p) ^ 2 - ((i : ZMod p) - (j : ZMod p)) ^ 2 =
          -((i : ZMod p) - (1 + s) * (j : ZMod p)) * ((i : ZMod p) - (1 - s) * (j : ZMod p)) by
          linear_combination -(j : ZMod p) ^ 2 * hs, mul_eq_zero, neg_eq_zero,
          sub_eq_zero, sub_eq_zero]
      have hcnt : (HH.filter fun ij => (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
          ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 = 0).card = h := by
        have h1s : (1 + s) * (s - 1) = 1 := by linear_combination hs
        have hdj : Disjoint
            (HH.filter fun ij => (ij.1 : ZMod p) = (1 + s) * (ij.2 : ZMod p))
            (HH.filter fun ij => (ij.1 : ZMod p) = (1 - s) * (ij.2 : ZMod p)) :=
          disjoint_left.2 fun ⟨i, j⟩ a b => by
            simp only [mem_filter, HH, mem_product, mem_Icc] at a b
            have : (2 : ZMod p) * s * (j : ZMod p) = 0 := by linear_combination a.2.symm.trans b.2
            have hj0 : (j : ZMod p) ≠ 0 := hp8_h_ne0 a.1.2.1 a.1.2.2
            have hs0 : s ≠ 0 := fun e => by
              rw [e, zero_pow two_ne_zero] at hs
              have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast
                  hs.symm)); have := hp.two_le; omega
            have h20 : (2 : ZMod p) ≠ 0 := fun e => by
              have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 e); have :=
                  hp.two_le; omega
            exact mul_ne_zero (mul_ne_zero h20 hs0) hj0 this
        have hun : (HH.filter fun ij => (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 -
            ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 = 0) =
            (HH.filter fun ij => (ij.1 : ZMod p) = (1 + s) * (ij.2 : ZMod p)) ∪
            (HH.filter fun ij => (ij.1 : ZMod p) = (1 - s) * (ij.2 : ZMod p)) := by
          ext ⟨i, j⟩; simp only [mem_union, mem_filter]
          exact ⟨fun ⟨hH, hz⟩ => ((hfac_z j (mem_product.1 hH).2 i (mem_product.1 hH).1).1 hz).imp
            (⟨hH, ·⟩) (⟨hH, ·⟩),
            fun h => h.elim (fun ⟨hH, e⟩ =>
                ⟨hH, (hfac_z _ (mem_product.1 hH).2 _ (mem_product.1 hH).1).2 (Or.inl e)⟩)
              (fun ⟨hH, e⟩ =>
                  ⟨hH, (hfac_z _ (mem_product.1 hH).2 _ (mem_product.1 hH).1).2 (Or.inr e)⟩)⟩
        have hca : ∀ (w : ZMod p), w ≠ 0 →
            (HH.filter fun ij => (ij.1 : ZMod p) = w * (ij.2 : ZMod p)).card =
            ((Icc 1 h).filter fun j : ℕ => (w * (j : ZMod p)).val ≤ h).card := fun w hw =>
          card_bij (fun ij _ => ij.2)
            (fun ⟨i, j⟩ hij => by
              simp only [mem_filter, HH, mem_product, mem_Icc] at hij ⊢
              refine ⟨hij.1.2, ?_⟩
              rw [← hij.2, ZMod.val_natCast,
                Nat.mod_eq_of_lt (lt_of_le_of_lt hij.1.1.2 hp8_lt)]; exact hij.1.1.2)
            (fun ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ e => by
              dsimp only at e
              subst e; simp only [mem_filter, HH, mem_product, mem_Icc] at h₁ h₂
              have := congrArg ZMod.val (h₁.2.trans h₂.2.symm)
              rw [ZMod.val_natCast, ZMod.val_natCast,
                Nat.mod_eq_of_lt (lt_of_le_of_lt h₁.1.1.2 hp8_lt),
                Nat.mod_eq_of_lt (lt_of_le_of_lt h₂.1.1.2 hp8_lt)] at this
              exact Prod.ext this rfl)
            (fun j hj => by
              simp only [mem_filter, mem_Icc] at hj
              have hpos : 0 < (w * (j : ZMod p)).val := Nat.pos_of_ne_zero fun e =>
                mul_ne_zero hw (fun ej => absurd (Nat.le_of_dvd hj.1.1
                  ((ZMod.natCast_eq_zero_iff j p).1 ej)) (by omega)) ((ZMod.val_eq_zero _).1 e)
              exact ⟨((w * (j : ZMod p)).val, j), mem_filter.2 ⟨mem_product.2
                ⟨mem_Icc.2 ⟨hpos, hj.2⟩, mem_Icc.2 hj.1⟩, ZMod.natCast_zmod_val _⟩, rfl⟩)
        have h1ms0 : (1 - s) ≠ 0 := right_ne_zero_of_mul_eq_one (a := -(1 + s))
          (by rw [show 1 - s = -(s - 1) by ring1, neg_mul_neg, h1s])
        rcases fold_val_bij hp (show (-(1 + s)) * (1 - s) = 1 by
          rw [show 1 - s = -(s - 1) by ring1, neg_mul_neg, h1s]) with ⟨hc2, _, _, _⟩
        rw [hun, card_union_of_disjoint hdj, hca (1 + s) heta0, hca (1 - s) h1ms0, ← hc2]
        have hcomp : ((Icc 1 h).filter fun j : ℕ => (-(1 + s) * (j : ZMod p)).val ≤ h) =
            (Icc 1 h).filter fun j : ℕ => h < ((1 + s) * (j : ZMod p)).val :=
          filter_congr fun j hj => by
            have hz : (1 + s) * (j : ZMod p) ≠ 0 := mul_ne_zero heta0 fun ej =>
              absurd (Nat.le_of_dvd (mem_Icc.1 hj).1 ((ZMod.natCast_eq_zero_iff j p).1 ej))
                (not_le_of_gt (lt_of_le_of_lt (mem_Icc.1 hj).2 hp8_lt))
            have hpos : 0 < ((1 + s) * (j : ZMod p)).val :=
              Nat.pos_of_ne_zero fun e => hz ((ZMod.val_eq_zero _).1 e)
            have hlt := ((1 + s) * (j : ZMod p)).val_lt
            rw [neg_mul, ZMod.neg_val, if_neg hz]; omega
        rw [hcomp, ← card_union_of_disjoint (filter_le_part (Icc 1 h) _ h).2,
          (filter_le_part (Icc 1 h) _ h).1, card_icc_one]
      rw [← prod_filter, prod_const, hcnt, hevh.neg_one_pow]
    have hb1 : (∏ ij ∈ HH.filter (fun ij => ij.1 < ij.2),
        if (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 - ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 = 0 then 1
        else (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 - ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2) = Tgt :=
      prod_hh_lt1 h _ _ (fun i j _ _ hij => hf2_val _ _ _ _ rfl (by
        rw [Nat.cast_sub (le_of_lt hij),
          show (i : ZMod p) - (j : ZMod p) = -((j : ZMod p) - (i : ZMod p)) by ring1, neg_sq]))
    have hb2 : (∏ ij ∈ HH.filter (fun ij => ij.2 < ij.1),
        if (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 - ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 = 0 then 1
        else (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 - ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2) = Sm :=
      prod_hh_gt1 h _ _ (fun i j _ _ hij =>
        hf2_val _ _ _ _ rfl (by rw [Nat.cast_sub (le_of_lt hij)]))
    have hb3 : (∏ ij ∈ HH.filter (fun ij => ij.1 = ij.2),
        if (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 - ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 = 0 then 1
        else (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 - ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2) = -1 :=
            by
      have hb : (∏ ij ∈ HH.filter (fun ij => ij.1 = ij.2),
          if (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 - ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 = 0 then 1
          else (2 : ZMod p) * (ij.2 : ZMod p) ^ 2 - ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2) =
          ∏ i ∈ Icc 1 h, (2 : ZMod p) * (i : ZMod p) ^ 2 :=
        prod_hh_diag h _ _ (fun i hi1 hi2 => by
            have hi : 1 ≤ i ∧ i ≤ h := ⟨hi1, hi2⟩
            have h20 : (2 : ZMod p) ≠ 0 := zp2_ne0 hp8
            have hiz : (i : ZMod p) ≠ 0 := hp8_h_ne0 hi.1 hi.2
            rw [sub_self, zero_pow two_ne_zero, sub_zero,
              if_neg (mul_ne_zero h20 (pow_ne_zero 2 hiz))])
      rw [hb, prod_mul_distrib, prod_const, card_icc_one h,
        two_pow_half_one hp hp8, one_mul, prod_pow, ← fac_eq_prod, half_fac_sq hp hp8]
    rw [prod_congr rfl hg, htot_neg, hzeros1, one_mul, hsp,
      prod_union (hh_tri HH).2.1, prod_union (hh_tri HH).2.2,
      hb1, hb2, hb3]; ring1
  exact hP21

private lemma conj2_zmod {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp8 : p % 8 = 1) :
    (OMA.S_mo_423652.P p 4 2 : ZMod p) = -1 ∧ (OMA.S_mo_423652.P p (-4) 2 : ZMod p) = -1 := by
  let h := (p - 1) / 2
  let q := (p - 1) / 4
  have hevh : Even h := hp8_evh hp8
  let f2 (a b : ℕ) : ZMod p :=
    if (2 : ZMod p) * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2 = 0 then 1
    else (2 : ZMod p) * (a : ZMod p) ^ 2 - (b : ZMod p) ^ 2
  have hf2_sym : ∀ a b : ℕ, a ≤ p → b ≤ p →
      f2 (p - a) b = f2 a b ∧ f2 a (p - b) = f2 a b := fun a b ha hb => by
    constructor <;> dsimp only [f2]
    · simp only [Nat.cast_sub ha, ZMod.natCast_self, zero_sub, neg_sq]
    · simp only [Nat.cast_sub hb, ZMod.natCast_self, zero_sub, neg_sq]
  let HH := Icc 1 h ×ˢ Icc 1 h
  let Tlt := ∏ ab ∈ HH.filter (fun ab => ab.1 < ab.2), f2 ab.1 ab.2
  let Tgt := ∏ ab ∈ HH.filter (fun ab => ab.2 < ab.1), f2 ab.1 ab.2
  let Sm := ∏ ab ∈ HH.filter (fun ab => ab.1 + ab.2 ≤ h), f2 ab.1 ab.2
  let Sp := ∏ ab ∈ HH.filter (fun ab => h < ab.1 + ab.2), f2 ab.1 ab.2
  obtain ⟨hTT, hSS⟩ := conj2_tot hp hp8
  have hf2_val : ∀ (x y : ZMod p) (a b : ℕ), (a : ZMod p) ^ 2 = x ^ 2 → (b : ZMod p) ^ 2 = y ^ 2 →
      (if (2 : ZMod p) * x ^ 2 - y ^ 2 = 0 then 1 else (2 : ZMod p) * x ^ 2 - y ^ 2) = f2 a b :=
    fun _ _ _ _ hx hy => by dsimp only [f2]; rw [hx, hy]
  -- (ii) P(-6, 1) = -Tlt^2, hence Tlt^2 = 2^q
  have hP6 : (OMA.S_mo_423652.P p (-6) 1 : ZMod p) = -(Tlt ^ 2) := by
    rw [prodP_cast]; dsimp only; rw [← prod_product']
    have hg : ∀ ij ∈ HH,
        (if (ij.1 : ZMod p) ^ 2 + ((-6 : ℤ) : ZMod p) * (ij.1 : ZMod p) * (ij.2 : ZMod p) +
            ((1 : ℤ) : ZMod p) * (ij.2 : ZMod p) ^ 2 = 0 then (1 : ZMod p)
          else (ij.1 : ZMod p) ^ 2 + ((-6 : ℤ) : ZMod p) * (ij.1 : ZMod p) * (ij.2 : ZMod p) +
            ((1 : ℤ) : ZMod p) * (ij.2 : ZMod p) ^ 2) =
        if (2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2 = 0 then 1
        else (2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2 := fun ⟨i, j⟩ _ => by
      have : (i : ZMod p) ^ 2 + ((-6 : ℤ) : ZMod p) * (i : ZMod p) * (j : ZMod p) +
          ((1 : ℤ) : ZMod p) * (j : ZMod p) ^ 2 =
          (2 : ZMod p) * ((i : ZMod p) - (j : ZMod p)) ^ 2 -
            ((i : ZMod p) + (j : ZMod p)) ^ 2 := by push_cast; ring1
      rw [this]
    have hsp : HH = HH.filter (fun ij => ij.1 < ij.2) ∪
        HH.filter (fun ij => ij.2 < ij.1) ∪ HH.filter (fun ij => ij.1 = ij.2) := (hh_tri HH).1
    have hhalf : (∏ ij ∈ HH.filter (fun ij => ij.2 < ij.1),
        if (2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2 = 0 then 1
        else (2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2) = Tlt := by
      refine prod_bij (fun ij _ => (ij.1 - ij.2,
          if ij.1 + ij.2 ≤ h then ij.1 + ij.2 else p - (ij.1 + ij.2))) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hij; simp only [mem_filter, HH, mem_product, mem_Icc] at hij ⊢
        split_ifs <;> omega
      · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ he
        simp only [mem_filter, HH, mem_product, mem_Icc, Prod.mk.injEq] at h₁ h₂ he
        rcases he with ⟨e1, e2⟩
        have hp1 : p = 2 * h + 1 := by dsimp only [h]; omega
        have l1 : j₁ < i₁ := h₁.2; have l2 : j₂ < i₂ := h₂.2
        have b1 : i₁ ≤ h := h₁.1.1.2; have b2 : j₁ ≤ h := h₁.1.2.2
        have b3 : i₂ ≤ h := h₂.1.1.2; have b4 : j₂ ≤ h := h₂.1.2.2
        have e1' : i₁ + j₂ = i₂ + j₁ := by omega
        by_cases c1 : i₁ + j₁ ≤ h <;> by_cases c2 : i₂ + j₂ ≤ h <;> simp only [c1, c2,
            ↓reduceIte] at e2 <;> exact Prod.ext (by omega) (by omega)
      · intro ⟨a, b⟩ hab; simp only [mem_filter, HH, mem_product, mem_Icc] at hab
        by_cases hpab : (a + b) % 2 = 0
        · refine ⟨((b + a) / 2, (b - a) / 2), ?_, ?_⟩
          · simp only [mem_filter, HH, mem_product, mem_Icc]; omega
          · dsimp only; rw [if_pos (by omega)]; exact Prod.ext (by omega) (by omega)
        · refine ⟨((p - b + a) / 2, (p - b - a) / 2), ?_, ?_⟩
          · simp only [mem_filter, HH, mem_product, mem_Icc]; omega
          · dsimp only; rw [if_neg (by omega)]; exact Prod.ext (by omega) (by omega)
      · intro ⟨i, j⟩ hij; simp only [mem_filter, HH, mem_product, mem_Icc] at hij
        refine hf2_val _ _ _ _ (by rw [Nat.cast_sub (by omega)]) ?_
        split_ifs with hle
        · rw [Nat.cast_add]
        · rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_sq, Nat.cast_add]
    have hsym : (∏ ij ∈ HH.filter (fun ij => ij.1 < ij.2),
        if (2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2 = 0 then 1
        else (2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2) = Tlt := by
      rw [← hhalf]
      exact prod_bij (fun ij _ => (ij.2, ij.1))
        (fun ⟨i, j⟩ h =>
            by simp only [mem_filter, HH, mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ e => by simp only [Prod.mk.injEq] at e; exact Prod.ext e.2 e.1)
        (fun ⟨i, j⟩ h => ⟨(j, i), by
          simp only [mem_filter, HH, mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩)
        (fun ⟨i, j⟩ _ => by
          dsimp only
          rw [show (i : ZMod p) - (j : ZMod p) = -((j : ZMod p) - (i : ZMod p)) by ring1,
            neg_sq, add_comm])
    have hdg : (∏ ij ∈ HH.filter (fun ij => ij.1 = ij.2),
        if (2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2 = 0 then 1
        else (2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2) = -1 := by
      have hb : (∏ ij ∈ HH.filter (fun ij => ij.1 = ij.2),
          if (2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
              ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2 = 0 then 1
          else (2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
              ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2) =
          ∏ i ∈ Icc 1 h, (-(4 : ZMod p)) * (i : ZMod p) ^ 2 :=
        prod_hh_diag h _ _ (fun i hi1 hi2 => by
            have hi : 1 ≤ i ∧ i ≤ h := ⟨hi1, hi2⟩
            have h4 : (4 : ZMod p) ≠ 0 := fun e => by
              have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 4 p).1 e); omega
            have hiz : (i : ZMod p) ≠ 0 := hp8_h_ne0 hi.1 hi.2
            rw [show (2 : ZMod p) * ((i : ZMod p) - (i : ZMod p)) ^ 2 -
                ((i : ZMod p) + (i : ZMod p)) ^ 2 = -(4 : ZMod p) * (i : ZMod p) ^ 2 by ring1,
              if_neg (mul_ne_zero (neg_ne_zero.2 h4) (pow_ne_zero 2 hiz))])
      rw [hb, prod_mul_distrib, prod_const, card_icc_one h,
        hevh.neg_pow, show (4 : ZMod p) = 2 ^ 2 by ring1, ← pow_mul, mul_comm 2 h, pow_mul,
        two_pow_half_one hp hp8, one_pow, one_mul, prod_pow, ← fac_eq_prod, half_fac_sq hp hp8]
    rw [prod_congr rfl hg, hsp, prod_union (disjoint_left.2 fun _ a b => by
        simp only [mem_union, mem_filter] at a b; omega),
      prod_union (disjoint_left.2 fun _ a b => by simp only [mem_filter] at a b; omega),
      hsym, hhalf, hdg, sq]; ring1
  have hP21 : (OMA.S_mo_423652.P p (-2) (-1) : ZMod p) = -(Tgt * Sm) := conj2_p21 hp hp8
  -- (iv) P(-4, 2) = -(Tlt * Sm) and P(4, 2) = Tgt * Sp
  have hPm4 : (OMA.S_mo_423652.P p (-4) 2 : ZMod p) = -(Tlt * Sm) := by
    rw [prodP_cast]; dsimp only; rw [← prod_product']
    have hg : ∀ ij ∈ HH,
        (if (ij.1 : ZMod p) ^ 2 + ((-4 : ℤ) : ZMod p) * (ij.1 : ZMod p) * (ij.2 : ZMod p) +
            ((2 : ℤ) : ZMod p) * (ij.2 : ZMod p) ^ 2 = 0 then (1 : ZMod p)
          else (ij.1 : ZMod p) ^ 2 + ((-4 : ℤ) : ZMod p) * (ij.1 : ZMod p) * (ij.2 : ZMod p) +
            ((2 : ℤ) : ZMod p) * (ij.2 : ZMod p) ^ 2) =
        if (1 : ZMod p) * ((2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            (ij.1 : ZMod p) ^ 2) = 0 then 1
        else (1 : ZMod p) * ((2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            (ij.1 : ZMod p) ^ 2) := fun ⟨i, j⟩ _ => by
      have : (i : ZMod p) ^ 2 + ((-4 : ℤ) : ZMod p) * (i : ZMod p) * (j : ZMod p) +
          ((2 : ℤ) : ZMod p) * (j : ZMod p) ^ 2 =
          (1 : ZMod p) * ((2 : ZMod p) * ((i : ZMod p) - (j : ZMod p)) ^ 2 -
            (i : ZMod p) ^ 2) := by push_cast; ring1
      rw [this]
    have hsp : HH =
        HH.filter (fun ij => ij.1 < ij.2) ∪ HH.filter (fun ij => ij.2 < ij.1) ∪
          HH.filter (fun ij => ij.1 = ij.2) := (hh_tri HH).1
    have hb1 : (∏ ij ∈ HH.filter (fun ij => ij.2 < ij.1),
        if (1 : ZMod p) * ((2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            (ij.1 : ZMod p) ^ 2) = 0 then 1
        else (1 : ZMod p) * ((2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            (ij.1 : ZMod p) ^ 2)) = Tlt :=
      prod_bij (fun ij _ => (ij.1 - ij.2, ij.1))
        (fun ⟨i, j⟩ h => by simp only [mem_filter, HH, mem_product, mem_Icc] at h ⊢; omega)
        (fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ e => by
          simp only [mem_filter, Prod.mk.injEq] at h₁ h₂ e; exact Prod.ext e.2 (by omega))
        (fun ⟨a, b⟩ h => ⟨(b, b - a), by
          simp only [mem_filter, HH, mem_product, mem_Icc] at h ⊢; omega,
          by simp only [mem_filter] at h; exact Prod.ext (by omega) rfl⟩)
        (fun ⟨i, j⟩ h => by
          simp only [one_mul]; simp only [mem_filter] at h
          exact hf2_val _ _ _ _ (by rw [Nat.cast_sub (le_of_lt h.2)]) rfl)
    have hb2 : (∏ ij ∈ HH.filter (fun ij => ij.1 < ij.2),
        if (1 : ZMod p) * ((2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            (ij.1 : ZMod p) ^ 2) = 0 then 1
        else (1 : ZMod p) * ((2 : ZMod p) * ((ij.1 : ZMod p) - (ij.2 : ZMod p)) ^ 2 -
            (ij.1 : ZMod p) ^ 2)) = Sm :=
      prod_hh_lt2 h _ _ (fun i j hij => by
        simp only [one_mul]; exact hf2_val _ _ _ _ (by
          rw [Nat.cast_sub (le_of_lt hij),
            show (i : ZMod p) - (j : ZMod p) = -((j : ZMod p) - (i : ZMod p)) by ring1,
            neg_sq]) rfl)
    rw [prod_congr rfl hg, hsp,
      prod_union (hh_tri HH).2.1, prod_union (hh_tri HH).2.2,
      hb1, hb2, conj2_diag hp hp8 1 (Or.inl rfl)]; ring1
  have hPp4 : (OMA.S_mo_423652.P p 4 2 : ZMod p) = Tgt * Sp := by
    rw [prodP_cast]; dsimp only; rw [← prod_product']
    have hg : ∀ ij ∈ HH,
        (if (ij.1 : ZMod p) ^ 2 + ((4 : ℤ) : ZMod p) * (ij.1 : ZMod p) * (ij.2 : ZMod p) +
            ((2 : ℤ) : ZMod p) * (ij.2 : ZMod p) ^ 2 = 0 then (1 : ZMod p)
          else (ij.1 : ZMod p) ^ 2 + ((4 : ℤ) : ZMod p) * (ij.1 : ZMod p) * (ij.2 : ZMod p) +
            ((2 : ℤ) : ZMod p) * (ij.2 : ZMod p) ^ 2) =
        if (2 : ZMod p) * ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2 - (ij.1 : ZMod p) ^ 2 = 0 then 1
        else (2 : ZMod p) * ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2 - (ij.1 : ZMod p) ^ 2 :=
      fun ⟨i, j⟩ _ => by
        have : (i : ZMod p) ^ 2 + ((4 : ℤ) : ZMod p) * (i : ZMod p) * (j : ZMod p) +
            ((2 : ℤ) : ZMod p) * (j : ZMod p) ^ 2 =
            (2 : ZMod p) * ((i : ZMod p) + (j : ZMod p)) ^ 2 - (i : ZMod p) ^ 2 := by
          push_cast; ring1
        rw [this]
    have hsp : HH = HH.filter (fun ij => ij.1 + ij.2 ≤ h) ∪
        HH.filter (fun ij => h < ij.1 + ij.2) := hh_dichot HH h
    have hb1 : (∏ ij ∈ HH.filter (fun ij => ij.1 + ij.2 ≤ h),
        if (2 : ZMod p) * ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2 - (ij.1 : ZMod p) ^ 2 = 0 then 1
        else (2 : ZMod p) * ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2 - (ij.1 : ZMod p) ^ 2) = Tgt :=
      prod_bij (fun ij _ => (ij.1 + ij.2, ij.1))
        (fun ⟨i, j⟩ h => by simp only [mem_filter, HH, mem_product, mem_Icc] at h ⊢; omega)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ e => by
          simp only [Prod.mk.injEq] at e; exact Prod.ext e.2 (Nat.add_left_cancel (e.2 ▸ e.1)))
        (fun ⟨a, b⟩ h => ⟨(b, a - b), by
          simp only [mem_filter, HH, mem_product, mem_Icc] at h ⊢; omega,
          Prod.ext (Nat.add_sub_of_le (le_of_lt (mem_filter.1 h).2)) rfl⟩)
        (fun ⟨_, _⟩ _ => hf2_val _ _ _ _ (by rw [Nat.cast_add]) rfl)
    have hb2 : (∏ ij ∈ HH.filter (fun ij => h < ij.1 + ij.2),
        if (2 : ZMod p) * ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2 - (ij.1 : ZMod p) ^ 2 = 0 then 1
        else (2 : ZMod p) * ((ij.1 : ZMod p) + (ij.2 : ZMod p)) ^ 2 - (ij.1 : ZMod p) ^ 2) = Sp :=
      prod_bij (fun ij _ => (p - (ij.1 + ij.2), ij.1))
        (fun ⟨i, j⟩ h => by simp only [mem_filter, HH, mem_product, mem_Icc] at h ⊢; omega)
        (fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ e => by
          simp only [mem_filter, HH, mem_product, mem_Icc, Prod.mk.injEq] at h₁ h₂ e
          exact Prod.ext e.2 (by omega))
        (fun ⟨a, b⟩ h => ⟨(b, p - a - b), by
          simp only [mem_filter, HH, mem_product, mem_Icc] at h ⊢; omega,
          by
            simp only [mem_filter, HH, mem_product, mem_Icc] at h
            exact Prod.ext (by omega) rfl⟩)
        (fun ⟨i, j⟩ h => by
          simp only [mem_filter, HH, mem_product, mem_Icc] at h
          exact hf2_val _ _ _ _ (by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_sq, Nat.cast_add]) rfl)
    rw [prod_congr rfl hg, hsp,
      prod_union (hh_di_disj HH h), hb1, hb2]
  -- Algebraic conclusion: Tlt^2 = 2^q, Tgt * Sm = 2^q, Sm = 2^q * Tlt, P(-4,2) = -1, P(4,2) = -1!
  have hTlt2 : Tlt ^ 2 = (2 : ZMod p) ^ q := by
    have := (conj1_zmod hp hp8).2; rw [hP6] at this; exact neg_inj.1 this
  have hTS : Tgt * Sm = (2 : ZMod p) ^ q := by
    have := prodP_neg2_neg1 hp hp8; rw [hP21] at this; exact neg_inj.1 this
  have hm4 : (OMA.S_mo_423652.P p (-4) 2 : ZMod p) = -1 := by
    rw [hPm4]
    calc -(Tlt * Sm) = -(Tlt ^ 2 * (Tgt * Sm)) := by
          have : Tlt ^ 2 * (Tgt * Sm) = (Tlt * Tgt) * (Tlt * Sm) := by ring1
          rw [this, hTT, one_mul]
      _ = -1 := by rw [hTlt2, hTS, ← sq, two_pow_quarter_sq hp hp8]
  have hp4 : (OMA.S_mo_423652.P p 4 2 : ZMod p) = -1 := by
    have hprod4 : (OMA.S_mo_423652.P p 4 2 : ZMod p) * (OMA.S_mo_423652.P p (-4) 2 : ZMod p) = 1 :=
        by
      rw [hPp4, hPm4]
      calc Tgt * Sp * -(Tlt * Sm) = -((Tlt * Tgt) * (Sm * Sp)) := by ring1
        _ = 1 := by rw [hTT, hSS]; ring1
    rw [hm4] at hprod4; linear_combination -hprod4
  exact ⟨hp4, hm4⟩

end Mo423652

theorem OMA.solution : type_of% @OMA.S_mo_423652.main := by
  intro p hp hp8
  have : Fact p.Prime := ⟨hp⟩
  have hmod : ∀ a b : ℤ, (a : ZMod p) = (b : ZMod p) → a ≡ b [ZMOD (p : ℤ)] := fun a b h =>
    (ZMod.intCast_eq_intCast_iff a b p).1 h
  rcases Mo423652.conj1_zmod hp hp8 with ⟨hc1p, hc1m⟩
  rcases Mo423652.conj2_zmod hp hp8 with ⟨hc2p, hc2m⟩
  refine ⟨⟨hmod _ _ (by simpa only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat] using hc1p),
      hmod _ _ (by simpa only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat] using hc1m)⟩,
    fun x y hxy hx4 => ?_⟩
  have hbc := Mo423652.barrucand_cohn hp hp8 hxy hx4
  refine ⟨hmod _ _ ?_, hmod _ _ ?_⟩
  · rw [hc2p, ← hbc]; split_ifs <;> push_cast <;> rfl
  · rw [hc2m, ← hbc]; split_ifs <;> push_cast <;> rfl
