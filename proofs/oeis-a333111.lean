import OMAStatements.S_oeis_a333111

/-!
# A333111 is a permutation of the positive integers

The basic estimate bounds the number of gaps below the current index. It follows by
comparing a smoothed count of gaps with a sieve applied to consecutive pairs of choices.
A short interval containing many primes in an arithmetic progression then rules out
a permanently missing value.
-/

/-! ## The greedy construction and the two-step parity constraint -/

open Finset OMA.S_oeis_a333111

namespace Seq333111

noncomputable section

def used (n : ℕ) : Finset ℕ := (terms n).toFinset
def total (n : ℕ) := (terms n).sum
def holes (n y : ℕ) := Icc 1 y \ used n
def U (n y : ℕ) := #(holes n y)

theorem step (i : ℕ) : 0 < a (i + 1) ∧ a (i + 1) ∉ used i ∧
    Nat.Coprime (i + 2) (total i + a (i + 1)) := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (2 * total i + i + 3)
  have h : p - total i ∉ terms i := by
    intro h
    have : p - total i ≤ total i := List.le_sum_of_mem h
    omega
  change 0 < OMA.S_oeis_a333111.next (i + 2) (terms i) ∧ _
  simp only [used, List.mem_toFinset, total]
  exact Nat.sInf_mem (s := {b | 0 < b ∧ b ∉ terms i ∧
    Nat.Coprime (i + 2) ((terms i).sum + b)}) ⟨p - total i, by omega, h, by
      change Nat.Coprime (i + 2) (total i + _)
      rw [Nat.add_sub_of_le (show total i ≤ p by omega), Nat.coprime_comm,
        hp'.coprime_iff_not_dvd]
      exact fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega⟩

theorem least {i x : ℕ} (hx : 0 < x) (hu : x ∉ used i)
    (hc : Nat.Coprime (i + 2) (total i + x)) : a (i + 1) ≤ x := by
  simp only [used, List.mem_toFinset] at hu
  exact Nat.sInf_le (s := {b | 0 < b ∧ b ∉ terms i ∧
    Nat.Coprime (i + 2) ((terms i).sum + b)}) ⟨hx, hu, hc⟩

@[simp] theorem used_zero : used 0 = ∅ := rfl

theorem used_succ (i : ℕ) : used (i + 1) = insert (a (i + 1)) (used i) := by
  simp only [used, terms, List.toFinset_cons, a, List.headD_cons]

theorem total_succ (i : ℕ) : total (i + 1) = total i + a (i + 1) := by
  simp only [total, terms, List.sum_cons, a, List.headD_cons, Nat.add_comm]

theorem total_coprime {i : ℕ} (hi : 0 < i) : Nat.Coprime (i + 1) (total i) := by
  cases i with
  | zero => omega
  | succ i => rw [total_succ]; exact (step i).2.2

theorem parity (r : ℕ) : total (2 * r + 1) % 2 = 1 := by
  have h := total_coprime (show 0 < 2 * r + 1 by omega)
  exact Nat.odd_iff.mp (Nat.coprime_two_left.mp
    (h.of_dvd_left ⟨r + 1, by omega⟩))

theorem pair_parity {r : ℕ} (hr : 0 < r) : a (2 * r) % 2 = a (2 * r + 1) % 2 := by
  have h := parity r
  have h' := parity (r - 1)
  rw [total_succ, show 2 * r = 2 * (r - 1) + 1 + 1 by omega, total_succ] at h
  rw [show 2 * r = 2 * (r - 1) + 1 + 1 by omega]
  omega

theorem mem_used {n x : ℕ} : x ∈ used n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [used_succ, mem_insert, ih]
    constructor
    · rintro (rfl | ⟨i, hi, hi', he⟩)
      · exact ⟨_, by omega, le_rfl, rfl⟩
      · exact ⟨i, hi, by omega, he⟩
    · rintro ⟨i, hi, hi', he⟩
      rcases eq_or_lt_of_le hi' with h | h
      · left; rw [← h, he]
      · exact Or.inr ⟨i, hi, by omega, he⟩

theorem positive {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  cases i with
  | zero => omega
  | succ i => exact (step i).1

theorem used_mono : Monotone used := by
  intro i j h x hx
  obtain ⟨k, hk, hki, he⟩ := mem_used.mp hx
  exact mem_used.mpr ⟨k, hk, hki.trans h, he⟩

theorem used_pos {n x : ℕ} (h : x ∈ used n) : 0 < x := by
  obtain ⟨k, hk, -, rfl⟩ := mem_used.mp h
  exact positive hk

theorem inj_lt {i j : ℕ} (hi : 1 ≤ i) (h : i < j) : a i ≠ a j := by
  cases j with
  | zero => omega
  | succ j => exact fun he ↦ (step j).2.1 (mem_used.mpr ⟨i, hi, by omega, he⟩)

theorem injOn : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact (inj_lt hi h he).elim
  · exact h
  · exact (inj_lt hj h he.symm).elim

@[simp] theorem card_used (n : ℕ) : #(used n) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [used_succ, card_insert_of_notMem (step n).2.1, ih]

theorem sum_used (n : ℕ) : ∑ x ∈ used n, x = total n := by
  induction n with
  | zero => simp [total, terms]
  | succ n ih => rw [used_succ, sum_insert (step n).2.1, ih, total_succ, Nat.add_comm]

theorem mem_holes {n y x : ℕ} :
    x ∈ holes n y ↔ 1 ≤ x ∧ x ≤ y ∧ x ∉ used n := by
  simp [holes, and_assoc]

theorem early_le {i t x y : ℕ} (hi : i + 1 ≤ t) (hx : x ∈ holes t y)
    (hc : Nat.Coprime (i + 2) (total i + x)) : a (i + 1) ≤ y := by
  obtain ⟨hp, hxy, hu⟩ := mem_holes.mp hx
  exact (least hp (fun h ↦ hu (used_mono (show i ≤ t by omega) h)) hc).trans hxy

theorem U_le (t y : ℕ) : U t y ≤ y := by
  have := card_le_card (sdiff_subset (s := Icc 1 y) (t := used t))
  simpa [U, holes, Nat.card_Icc] using this

theorem holes_diff (t y : ℕ) : #(used t \ Icc 1 y) + y = U t y + t := by
  have h := card_sdiff_add_card (used t) (Icc 1 y)
  rw [union_comm, ← card_sdiff_add_card, card_used, Nat.card_Icc] at h
  simpa [U, holes] using h

end

end Seq333111

/-! ## A quadratic comparison function for the number of unused values -/

namespace Seq333111

noncomputable section

def barrier (b s : ℝ) : ℝ :=
  if s ≤ -b then 0 else if b ≤ s then 4 * b * s else (s + b)^2

def slope (b s : ℝ) : ℝ :=
  if s ≤ -b then 0 else if b ≤ s then 4 * b else 2 * (s + b)

theorem barrier_nonneg {b : ℝ} (hb : 0 < b) (s : ℝ) : 0 ≤ barrier b s := by
  unfold barrier
  split_ifs <;> nlinarith

theorem barrier_ge {b : ℝ} (hb : 0 < b) (s : ℝ) : 4 * b * s ≤ barrier b s := by
  unfold barrier
  split_ifs <;> nlinarith [sq_nonneg (s - b)]

theorem barrier_top {b : ℝ} (hb : 0 < b) {s t : ℝ} (h : s ≤ t) :
    barrier b t ≤ barrier b s + 4 * b * (t - s) := by
  unfold barrier
  split_ifs <;>
    nlinarith [sq_nonneg (s - b), mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ t - s by linarith)]

theorem barrier_up {b : ℝ} (hb : 0 < b) (s t : ℝ) :
    barrier b t ≤ barrier b s + slope b s * (t - s) + (t - s)^2 := by
  unfold barrier slope
  split_ifs <;> nlinarith [sq_nonneg (t - s), sq_nonneg (t - b),
    sq_nonneg (s - b), sq_nonneg (t + b)]

def score (b t y : ℕ) : ℝ :=
  4 * b * (U t y : ℝ) - barrier b ((y : ℝ) - t)

theorem large_score {b t y : ℕ} (hb : 0 < b) (hs : 3 * (b : ℝ)^2 < score b t y) :
    b < 2 * t ∧ b < 2 * y ∧ b < 2 * U t y := by
  have h₀ : (0 : ℝ) < b := by exact_mod_cast hb
  have h₁ := barrier_nonneg h₀ ((y : ℝ) - t)
  have h₂ := barrier_ge h₀ ((y : ℝ) - t)
  have h₃ : (U t y : ℝ) ≤ y := by exact_mod_cast U_le t y
  unfold score at hs
  have hu : (b : ℝ) < 2 * U t y := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h h₀.le]
  have ht : (b : ℝ) < 2 * t := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h h₀.le, mul_le_mul_of_nonneg_left h₃ h₀.le]
  exact ⟨by exact_mod_cast ht, by exact_mod_cast (show (b : ℝ) < 2 * y by linarith),
    by exact_mod_cast hu⟩

theorem score_control {b t y l h A Z : ℕ} (hb : 0 < b) (hl : 2 * l ≤ y)
    (hh : 2 * h < t) (ha : U (t - 2 * h) y = U t y + A)
    (hz : U t y = U t (y - 2 * l) + Z)
    (hprev : score b (t - 2 * h) y < score b t y)
    (hleft : score b t (y - 2 * l) ≤ score b t y) :
    A < 2 * h ∧ (b : ℝ) * A * l ≤ (b : ℝ) * Z * h + (h : ℝ) * l * (h + l) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hl' : (0 : ℝ) ≤ l := by positivity
  have hh' : (0 : ℝ) ≤ h := by positivity
  let s := (y : ℝ) - t
  unfold score at hprev hleft
  rw [ha, Nat.cast_add, Nat.cast_sub hh.le, Nat.cast_mul, Nat.cast_ofNat,
    show (y : ℝ) - (t - 2 * (h : ℝ)) = s + 2 * h by unfold s; ring] at hprev
  rw [hz, Nat.cast_add, Nat.cast_sub hl, Nat.cast_mul, Nat.cast_ofNat,
    show (y : ℝ) - 2 * l - t = s - 2 * l by unfold s; ring] at hleft
  have ht := barrier_top hb' (show s ≤ s + 2 * h by linarith)
  have h₁ := barrier_up hb' s (s + 2 * h)
  have h₂ := barrier_up hb' s (s - 2 * l)
  change 4 * (b : ℝ) * (↑(U t y) + ↑A) - _ < 4 * b * ↑(U t y) - barrier b s at hprev
  change 4 * (b : ℝ) * ↑(U t (y - 2 * l)) - _ ≤
    4 * b * (↑(U t (y - 2 * l)) + ↑Z) - barrier b s at hleft
  constructor
  · have ha' : (A : ℝ) < 2 * h := by
      apply lt_of_mul_lt_mul_left _ hb'.le
      nlinarith only [hprev, ht]
    exact_mod_cast ha'
  · have ha' : 4 * (b : ℝ) * A ≤ 2 * h * slope b s + 4 * (h : ℝ)^2 := by
      nlinarith only [hprev, h₁]
    have hz' : 2 * (l : ℝ) * slope b s ≤ 4 * b * Z + 4 * (l : ℝ)^2 := by
      nlinarith only [hleft, h₂]
    nlinarith only [mul_le_mul_of_nonneg_right ha' hl', mul_le_mul_of_nonneg_right hz' hh']

end

end Seq333111

/-! ## A first maximum bounds both recent choices and the density of unused candidates -/

open Finset OMA.S_oeis_a333111

namespace Seq333111

noncomputable section

def rows (r h : ℕ) : Finset ℕ := Ico r (r + h)
def before (r : ℕ) : ℕ := 2 * r - 1

def openRows (r h y : ℕ) : Finset ℕ := (rows r h).filter fun j ↦ a (2 * j) ≤ y
def closeRows (r h y : ℕ) : Finset ℕ := (rows r h).filter fun j ↦ a (2 * j + 1) ≤ y
def hits (r h y : ℕ) := #(openRows r h y) + #(closeRows r h y)

def band (t y l : ℕ) := holes t y \ holes t (y - 2 * l)
def part (t y l e : ℕ) := (band t y l).filter fun x ↦ x % 2 = e

@[simp] theorem card_rows (r h : ℕ) : #(rows r h) = h := by
  simp [rows, Nat.card_Ico]

theorem mem_rows {j r h : ℕ} : j ∈ rows r h ↔ r ≤ j ∧ j < r + h := mem_Ico

theorem U_succ (i y : ℕ) :
    U i y = U (i + 1) y + if a (i + 1) ≤ y then 1 else 0 := by
  have hu : holes (i + 1) y = (holes i y).erase (a (i + 1)) := by
    ext x
    simp only [mem_holes, used_succ, mem_insert, mem_erase]
    tauto
  unfold U
  rw [hu]
  split_ifs with h
  · have hm := (mem_holes (n := i)).mpr ⟨(step i).1, h, (step i).2.1⟩
    exact (card_erase_add_one hm).symm
  · have hm : a (i + 1) ∉ holes i y := fun hh ↦ h (mem_holes.mp hh).2.1
    rw [erase_eq_of_notMem hm, add_zero]

theorem U_window {r : ℕ} (hr : 0 < r) (h y : ℕ) :
    U (before r) y = U (before (r + h)) y + hits r h y := by
  unfold hits openRows closeRows rows
  rw [card_filter, card_filter]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← add_assoc r h 1, sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), ih]
    have h₁ := U_succ (before (r + h)) y
    have h₂ := U_succ (2 * (r + h)) y
    rw [show before (r + h) + 1 = 2 * (r + h) by unfold before; omega] at h₁
    rw [show before (r + h + 1) = 2 * (r + h) + 1 by unfold before; omega]
    omega

theorem U_band (t y l : ℕ) : U t y = U t (y - 2 * l) + #(band t y l) := by
  have hs : holes t (y - 2 * l) ⊆ holes t y := by
    intro x hx
    obtain ⟨hx, hy, hu⟩ := mem_holes.mp hx
    exact mem_holes.mpr ⟨hx, by omega, hu⟩
  unfold U band
  exact (add_comm _ _).trans (card_sdiff_add_card_eq_card hs) |>.symm

theorem mem_band {t y l x : ℕ} :
    x ∈ band t y l ↔ x ∈ holes t y ∧ y - 2 * l < x := by
  rw [band, mem_sdiff]
  refine and_congr_right fun hx ↦ ?_
  obtain ⟨hx', -, hu⟩ := mem_holes.mp hx
  simp [mem_holes, hx', hu]

theorem parts (t y l : ℕ) :
    #(band t y l) = #(part t y l 0) + #(part t y l 1) := by
  unfold part
  rw [show ((band t y l).filter fun x ↦ x % 2 = 1) =
      ((band t y l).filter fun x ↦ ¬ x % 2 = 0) by
        ext x; simp only [mem_filter]; exact and_congr_right fun _ ↦ by omega]
  exact (card_filter_add_card_filter_not (fun x ↦ x % 2 = 0)).symm

theorem to_window {t h : ℕ} (ht : Odd t) (hh : 2 * h < t) :
    ∃ r, 0 < r ∧ t = before (r + h) ∧ t - 2 * h = before r := by
  obtain ⟨k, hk⟩ := ht
  refine ⟨k + 1 - h, by omega, ?_, ?_⟩ <;> unfold before <;> omega

def Active (N b h l : ℕ) : Prop :=
  ∀ r y, 0 < r → before (r + h) ≤ N → y ≤ N → 2 * l ≤ y →
    b < 2 * U (before (r + h)) y → hits r h y < 2 * h →
    (b : ℝ) * #(band (before (r + h)) y l) * h + (h : ℝ) * l * (h + l) <
      (b : ℝ) * hits r h y * l

theorem backlog_odd {N b h l : ℕ} (hb : 0 < b) (hp : 0 < h) (hh : 4 * h ≤ b) (hl : 4 * l ≤ b)
    (hw : Active N b h l) {n : ℕ} (hn : n ≤ N) (ho : Odd n) : U n n ≤ b := by
  classical
  by_contra! bad
  let W := ((range (N + 1)) ×ˢ (range (N + 1))).filter fun z ↦ Odd z.1
  let f (z : ℕ × ℕ) := score b z.1 z.2
  have hw' {t y : ℕ} : (t, y) ∈ W ↔ t ≤ N ∧ y ≤ N ∧ Odd t := by
    simp [W, and_assoc]
  have hn' : (n, n) ∈ W := hw'.mpr ⟨hn, hn, ho⟩
  obtain ⟨v, hv, hmax⟩ := exists_max_image W f ⟨_, hn'⟩
  obtain ⟨⟨t,y⟩, hv', hmin⟩ := exists_min_image (W.filter fun z ↦ f z = f v)
    Prod.fst ⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩
  obtain ⟨hty, he⟩ := mem_filter.mp hv'
  obtain ⟨ht, hy, hodd⟩ := hw'.mp hty
  have hs : 3 * (b : ℝ)^2 < score b t y := by
    change 3 * (b : ℝ)^2 < f (t, y)
    rw [he]
    apply lt_of_lt_of_le _ (hmax _ hn')
    change 3 * (b : ℝ)^2 < 4 * ↑b * ↑(U n n) - barrier b ((n : ℝ) - n)
    have h₀ : (0 : ℝ) < b := by exact_mod_cast hb
    have h₁ : (b : ℝ) < U n n := by exact_mod_cast bad
    rw [sub_self, barrier, if_neg (by linarith), if_neg (by linarith)]
    nlinarith
  obtain ⟨h₁, h₂, h₃⟩ := large_score hb hs
  have hh' : 2 * h < t := by omega
  have hl' : 2 * l ≤ y := by omega
  obtain ⟨r, hr, hrt, hpr⟩ := to_window hodd hh'
  have hprev : score b (t - 2 * h) y < score b t y := by
    have hodd' : Odd (t - 2 * h) := by rw [Nat.odd_iff] at hodd ⊢; omega
    have hz := (hw' (t := t - 2 * h) (y := y)).mpr ⟨by omega, hy, hodd'⟩
    change f (t - 2 * h, y) < f (t, y)
    rw [he]
    refine lt_of_le_of_ne (hmax _ hz) fun he' ↦ ?_
    have hle : t ≤ t - 2 * h := hmin _ (mem_filter.mpr ⟨hz, he'⟩)
    omega
  have hleft : score b t (y - 2 * l) ≤ score b t y := by
    change f (t, y - 2 * l) ≤ f (t, y)
    rw [he]
    exact hmax _ (hw'.mpr ⟨ht, by omega, hodd⟩)
  have hu : U (t - 2 * h) y = U t y + hits r h y := by
    rw [hpr, hrt]
    exact U_window hr h y
  obtain ⟨hc, he'⟩ := score_control hb hl' hh' hu (U_band t y l) hprev hleft
  rw [hrt] at ht h₃ he'
  exact not_lt_of_ge he' (hw r y hr ht hy hl' h₃ hc)

end

end Seq333111

/-! ## Odd-prime conditions in the two parity classes -/

open Finset OMA.S_oeis_a333111

namespace Seq333111

noncomputable section

open scoped Classical

def oddOK (q s x : ℕ) : Prop :=
  ∀ p, Nat.Prime p → p ≠ 2 → p ∣ q → ¬ p ∣ s + x

def ready (q s : ℕ) (X : Finset ℕ) : Prop := ∃ x ∈ X, oddOK q s x

def good (r h d : ℕ) (f : ℕ → ℕ) (X Y : Finset ℕ) :=
  (rows r h).filter fun j ↦ ready (2 * j + d) (f j) X ∧ ready (2 * j + d) (f j) Y

def lane (y l e : ℕ) := (Ioc (y - 2 * l) y).filter fun x ↦ x % 2 = e

def mass (X : Finset ℕ) (l : ℕ) := (#X : ℝ) / l

def ratio (r h y : ℕ) := (#(openRows r h y) : ℝ) / h
def ratio' (r h y : ℕ) := (#(closeRows r h y) : ℝ) / h

structure Supply (N h l : ℕ) (ε : ℝ) : Prop where
  rough : ∀ r k d f X, 1 ≤ r → 3 * k ≥ h → k ≤ h → before (r + k) ≤ N →
    1 ≤ d → d ≤ 2 → X ⊆ Icc 1 N → ε * h ≤ (#X : ℝ) →
      100 * ε * h ≤ (#(good r k d f X X) : ℝ)
  full : ∀ y e X q s, 2 * l ≤ y → e < 2 → X ⊆ lane y l e →
    1 - 100 * ε ≤ mass X l → 0 < q → q ≤ N + 1 → ready q s X
  many : ∀ r d f y e e' X Y u, 0 < r → before (r + h) ≤ N → 1 ≤ d → d ≤ 2 →
    y ≤ N → 2 * l ≤ y → e < 2 → e' < 2 → X ⊆ lane y l e → Y ⊆ lane y l e' →
    ε ≤ u → u ≤ 1 - 100 * ε → u ≤ mass X l → u ≤ mass Y l →
      (u + 2 * ε) * h ≤ (#(good r h d f X Y) : ℝ)

theorem part_lane (t y l e : ℕ) : part t y l e ⊆ lane y l e := by
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  obtain ⟨hx, hl⟩ := mem_band.mp hx
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, (mem_holes.mp hx).2.1⟩, he⟩

theorem mass_range {t y l e : ℕ} (hl : 0 < l) : 0 ≤ mass (part t y l e) l ∧
    mass (part t y l e) l ≤ 1 := by
  have hc : #(part t y l e) ≤ #(range l) := by
    apply card_le_card_of_injOn (fun x ↦ (y - x) / 2)
    · intro x hx
      obtain ⟨hx, -⟩ := mem_filter.mp (part_lane _ _ _ _ hx)
      have hh := mem_Ioc.mp hx
      exact mem_range.mpr (by dsimp; omega)
    · intro x hx z hz he
      obtain ⟨hx, hx'⟩ := mem_filter.mp (part_lane _ _ _ _ hx)
      obtain ⟨hz, hz'⟩ := mem_filter.mp (part_lane _ _ _ _ hz)
      have := mem_Ioc.mp hx
      have := mem_Ioc.mp hz
      dsimp at he
      omega
  rw [card_range] at hc
  unfold mass
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hc)⟩

theorem part_mem {t y l e x : ℕ} (hx : x ∈ part t y l e) :
    x ∈ holes t y ∧ x % 2 = e :=
  ⟨(mem_band.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩

theorem coprime_of_oddOK {q s x : ℕ} (h : oddOK q s x)
    (h₂ : 2 ∣ q → (s + x) % 2 = 1) : Nat.Coprime q (s + x) := by
  by_contra! hc
  obtain ⟨p, hp, hd, hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  by_cases he : p = 2
  · subst p
    have := h₂ hd
    omega
  · exact h p hp he hd hd'

theorem early_open {j t y : ℕ} (hj : 1 ≤ j) (ht : 2 * j ≤ t)
    {X : Finset ℕ} (hX : X ⊆ holes t y) (h : ready (2 * j + 1) (total (before j)) X) :
    a (2 * j) ≤ y := by
  obtain ⟨x, hx, hc⟩ := h
  have hl : before j + 1 = 2 * j := by unfold before; omega
  have hcp := coprime_of_oddOK hc (by omega)
  rw [← show before j + 2 = 2 * j + 1 by omega] at hcp
  rw [← hl]
  exact early_le (by omega) (hX hx) hcp

theorem early_close {j t y : ℕ} (ht : 2 * j + 1 ≤ t)
    {X : Finset ℕ} (hX : ∀ x ∈ X, x ∈ holes t y ∧ x % 2 = a (2 * j + 1) % 2)
    (h : ready (2 * j + 2) (total (2 * j)) X) : a (2 * j + 1) ≤ y := by
  obtain ⟨x, hx, hc⟩ := h
  obtain ⟨hx, he⟩ := hX x hx
  have hp := parity j
  rw [total_succ] at hp
  exact early_le ht hx (coprime_of_oddOK hc (by omega))

theorem pair_open_bound {r h t j : ℕ} (hr : 0 < r) (ht : before (r + h) = t)
    (hj : j ∈ rows r h) : 1 ≤ j ∧ 2 * j + 1 ≤ t := by
  rw [mem_rows] at hj
  unfold before at ht
  omega

theorem good_open {r h t y : ℕ} {X : Finset ℕ} (hr : 0 < r) (ht : before (r + h) = t)
    (hx : X ⊆ holes t y) :
    good r h 1 (fun j ↦ total (before j)) X X ⊆ openRows r h y := by
  intro j hj
  obtain ⟨hm, he, -⟩ := mem_filter.mp hj
  obtain ⟨hp, ht'⟩ := pair_open_bound hr ht hm
  exact mem_filter.mpr ⟨hm, early_open hp (by omega) hx he⟩

theorem good_close {r h t y l e f : ℕ} (hr : 0 < r) (ht : before (r + h) = t)
    (hef : e + f = 1) :
    good r h 2 (fun j ↦ total (2 * j)) (part t y l e) (part t y l f) ⊆ closeRows r h y := by
  intro j hj
  obtain ⟨hm, he, hf⟩ := mem_filter.mp hj
  have h₁ := (pair_open_bound hr ht hm).2
  refine mem_filter.mpr ⟨hm, ?_⟩
  rcases show e = a (2*j+1) % 2 ∨ f = a (2*j+1) % 2 by omega with h | h
  · exact early_close h₁ (fun x hx ↦ h ▸ part_mem hx) he
  · exact early_close h₁ (fun x hx ↦ h ▸ part_mem hx) hf

end

end Seq333111

/-! ## Comparing the two classes on an interval of pairs -/

open Finset OMA.S_oeis_a333111

namespace Seq333111

noncomputable section

variable {N r h l y e f : ℕ} {ε : ℝ}

structure Slice (N r h l y e f : ℕ) (ε : ℝ) : Prop where
  law : Supply N h l ε
  hp : 0 < h
  hp' : 6 ≤ h
  eps : 0 < ε
  small : ε < 1 / 1000
  hr : 0 < r
  ht : before (r + h) ≤ N
  hy : y ≤ N
  hl : 2 * l ≤ y
  hef : e + f = 1
  ord : mass (part (before (r + h)) y l f) l ≤ mass (part (before (r + h)) y l e) l

namespace Slice

variable (w : Slice N r h l y e f ε)

def thick (r h y l e : ℕ) (ε : ℝ) : Prop :=
  1 - 100 * ε ≤ mass (part (before (r + h)) y l e) l

include w

theorem thick_open (he : thick r h y l e ε) {j : ℕ} (hj : j ∈ rows r h) :
    a (2 * j) ≤ y := by
  obtain ⟨hj', ht⟩ := pair_open_bound w.hr rfl hj
  have hf := w.hef
  have hn := w.ht
  have hd := w.law.full y e _ (2 * j + 1) (total (before j)) w.hl (by omega)
    (part_lane _ _ _ _) he (by omega) (by omega)
  exact early_open hj' (by omega) (fun _ hx ↦ (part_mem hx).1) hd

theorem thick_close {g : ℕ} (hg : g < 2) (he : thick r h y l g ε)
    {j : ℕ} (hj : j ∈ rows r h) (heq : g = a (2 * j + 1) % 2) : a (2 * j + 1) ≤ y := by
  obtain ⟨hj', ht⟩ := pair_open_bound w.hr rfl hj
  have hn := w.ht
  have hd := w.law.full y g _ (2 * j + 2) (total (2 * j)) w.hl hg
    (part_lane _ _ _ _) he (by omega) (by omega)
  exact early_close ht (fun _ hx ↦ heq ▸ part_mem hx) hd

theorem ratio_one (he : thick r h y l e ε) : ratio r h y = 1 := by
  have hc : openRows r h y = rows r h := filter_true_of_mem fun _ hj ↦ w.thick_open he hj
  unfold ratio
  rw [hc, card_rows, div_self (by exact_mod_cast w.hp.ne')]

theorem ratio'_one (hf : thick r h y l f ε) : ratio' r h y = 1 := by
  have hfg := w.hef
  have hc : closeRows r h y = rows r h := by
    apply filter_true_of_mem
    intro j hj
    rcases show e = a (2 * j + 1) % 2 ∨ f = a (2 * j + 1) % 2 by omega with h₁|h₁
    · exact w.thick_close (by omega : e < 2) (le_trans hf w.ord) hj h₁
    · exact w.thick_close (by omega : f < 2) hf hj h₁
  unfold ratio'
  rw [hc, card_rows, div_self (by exact_mod_cast w.hp.ne')]

theorem ratio_gain (hu : ε ≤ mass (part (before (r + h)) y l e) l)
    (he : ¬ thick r h y l e ε) :
    mass (part (before (r + h)) y l e) l + 2 * ε ≤ ratio r h y := by
  have hf := w.hef
  have hc := w.law.many r 1 (fun j ↦ total (before j)) y e e _ _ _ w.hr w.ht
    (by decide) (by decide) w.hy w.hl (by omega) (by omega) (part_lane _ _ _ _)
    (part_lane _ _ _ _) hu (le_of_not_ge he) le_rfl le_rfl
  have hi := card_le_card (good_open (r := r) (h := h) (y := y) w.hr rfl
    (X := part (before (r + h)) y l e) (fun _ hx ↦ (part_mem hx).1))
  exact (le_div_iff₀ (by exact_mod_cast w.hp : (0 : ℝ) < h)).mpr
    (hc.trans (by exact_mod_cast hi))

theorem ratio'_gain (hu : ε ≤ mass (part (before (r + h)) y l f) l)
    (he : ¬ thick r h y l f ε) :
    mass (part (before (r + h)) y l f) l + 2 * ε ≤ ratio' r h y := by
  have hf := w.hef
  have hc := w.law.many r 2 (fun j ↦ total (2 * j)) y e f _ _ _ w.hr w.ht
    (by decide) (by decide) w.hy w.hl (by omega) (by omega) (part_lane _ _ _ _)
    (part_lane _ _ _ _) hu (le_of_not_ge he) w.ord le_rfl
  have hi := card_le_card (good_close (r := r) (h := h) (y := y) (l := l) w.hr rfl hf)
  exact (le_div_iff₀ (by exact_mod_cast w.hp : (0 : ℝ) < h)).mpr
    (hc.trans (by exact_mod_cast hi))

theorem sparse_open (hu : h ≤ U (before (r + h)) y) : 100 * ε ≤ ratio r h y := by
  let X := holes (before (r + h)) y
  have hi := card_le_card (good_open (r := r) (h := h) (y := y) w.hr rfl (X := X) Subset.rfl)
  have hm : ε * h ≤ (#X : ℝ) := by
    have hc : (h : ℝ) ≤ #X := by exact_mod_cast hu
    exact (mul_le_of_le_one_left (by positivity) (by linarith [w.small])).trans hc
  have hx : X ⊆ Icc 1 N := by
    intro z hz
    obtain ⟨h₁, h₂, -⟩ := mem_holes.mp hz
    exact mem_Icc.mpr ⟨h₁, h₂.trans w.hy⟩
  have hc := w.law.rough r h 1 (fun j ↦ total (before j)) X w.hr (by omega)
    le_rfl w.ht (by decide) (by decide) hx hm
  exact (le_div_iff₀ (by exact_mod_cast w.hp : (0 : ℝ) < h)).mpr
    (hc.trans (by exact_mod_cast hi))

end Slice

end

end Seq333111

/-! ## Dealing with the case in which only one class has many unused candidates -/

open Finset OMA.S_oeis_a333111

namespace Seq333111.Slice

noncomputable section
open scoped Classical

variable {N r h l y e f : ℕ} {ε : ℝ}
variable (w : Slice N r h l y e f ε)

include w

theorem paired_gain (he : thick r h y l e ε) : 100 * ε ≤ ratio' r h y := by
  by_contra! hs
  have hp := w.hp
  have hp' := w.hp'
  have hpc : (#(closeRows r h y) : ℝ) < 100 * ε * h :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < h)).mp hs
  have hb : 4 * #(closeRows r h y) < h := by
    have : 4 * (#(closeRows r h y) : ℝ) < h := by
      nlinarith [w.small, show (0 : ℝ) < h by positivity]
    exact_mod_cast this
  let k := h / 2
  let later := rows (r + k) (h - k) \ closeRows r h y
  have hl : ∀ j ∈ later, r + k ≤ j ∧ j < r + h ∧ y < a (2 * j + 1) := by
    intro j hj
    obtain ⟨hj, hn⟩ := mem_sdiff.mp hj
    rw [mem_rows] at hj
    have hmem : j ∈ rows r h := mem_rows.mpr (by unfold k at *; omega)
    exact ⟨hj.1, by unfold k at *; omega,
      lt_of_not_ge fun hle ↦ hn (mem_filter.mpr ⟨hmem, hle⟩)⟩
  let X := later.image fun j ↦ a (2 * j)
  have hx : #X = #later := by
    apply card_image_iff.mpr
    intro i hi j hj h
    have heq : 2 * i = 2 * j := injOn
      (show 1 ≤ 2 * i by have := (hl i hi).1; have := w.hr; omega)
      (show 1 ≤ 2 * j by have := (hl j hj).1; have := w.hr; omega) h
    omega
  have hm : ε * h ≤ (#X : ℝ) := by
    have h₁ : h ≤ 4 * #X := by
      have h₂ := card_sdiff_add_card_inter (rows (r + k) (h - k)) (closeRows r h y)
      have h₃ := card_le_card (inter_subset_right (s₁ := rows (r + k) (h - k))
        (s₂ := closeRows r h y))
      rw [card_rows] at h₂
      rw [hx]
      unfold later k at *
      omega
    have h₂ : (h : ℝ) ≤ 4 * #X := by exact_mod_cast h₁
    nlinarith [w.small, show (0 : ℝ) < h by positivity]
  have hX : ∀ x ∈ X, ∃ j, r + k ≤ j ∧ j < r + h ∧ a (2 * j) = x ∧
      1 ≤ x ∧ x ≤ y ∧ x % 2 ≠ e := by
    intro x hx'
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx'
    obtain ⟨hj₁, hj₂, hj₃⟩ := hl j hj
    have hmem : j ∈ rows r h := mem_rows.mpr (by omega)
    have hjp := (pair_open_bound w.hr rfl hmem).1
    refine ⟨j, hj₁, hj₂, rfl, positive (by omega), w.thick_open he hmem, ?_⟩
    intro hq
    apply hj₃.not_ge
    have hf := w.hef
    exact w.thick_close (by omega : e < 2) he hmem (hq.symm.trans (pair_parity hjp))
  have hn : X ⊆ Icc 1 N := by
    intro x hx'
    obtain ⟨_, -, -, -, hx₁, hx₂, -⟩ := hX x hx'
    exact mem_Icc.mpr ⟨hx₁, hx₂.trans w.hy⟩
  have hearly : good r k 2 (fun j ↦ total (2 * j)) X X ⊆ closeRows r h y := by
    intro i hi
    obtain ⟨hi, hi', -⟩ := mem_filter.mp hi
    rw [mem_rows] at hi
    have him : i ∈ rows r h := mem_rows.mpr (by unfold k at *; omega)
    refine mem_filter.mpr ⟨him, ?_⟩
    by_cases hq : e = a (2 * i + 1) % 2
    · have hf := w.hef
      exact w.thick_close (by omega : e < 2) he him hq
    · apply early_close (le_refl (2 * i + 1)) _ hi'
      intro x hx'
      obtain ⟨j, hj, -, heq, hx₁, hx₂, hx₃⟩ := hX x hx'
      have hf := w.hef
      refine ⟨mem_holes.mpr ⟨hx₁, hx₂, ?_⟩, by omega⟩
      intro hu
      obtain ⟨b, hb₁, hb₂, hb₃⟩ := mem_used.mp hu
      exact inj_lt hb₁ (show b < 2 * j by omega) (hb₃.trans heq.symm)
  have ht := w.ht
  have hcon := w.law.rough r k 2 (fun j ↦ total (2 * j)) X w.hr (by unfold k; omega)
    (by unfold k; omega) (by unfold before k at *; omega) (by decide) (by decide) hn hm
  have hle : (#(good r k 2 (fun j ↦ total (2 * j)) X X) : ℝ) ≤ #(closeRows r h y) :=
    by exact_mod_cast card_le_card hearly
  linarith

theorem rates (hl : 0 < l) (hu : h ≤ U (before (r + h)) y) (hc : hits r h y < 2 * h) :
    mass (part (before (r + h)) y l e) l + mass (part (before (r + h)) y l f) l + ε ≤
      ratio r h y + ratio' r h y := by
  have hp := w.eps
  have h₁ := (mass_range (t := before (r + h)) (y := y) (e := e) hl).2
  have h₂ := (mass_range (t := before (r + h)) (y := y) (e := f) hl).2
  have h₃ := w.ord
  have hc₁ : 0 ≤ ratio' r h y := by unfold ratio'; positivity
  by_cases he : thick r h y l e ε
  · have ho := w.ratio_one he
    have hc' := w.paired_gain he
    by_cases hf : thick r h y l f ε
    · have hcl := w.ratio'_one hf
      have h₀ : (0 : ℝ) < h := by exact_mod_cast w.hp
      have hc₂ : #(openRows r h y) = h := by
        exact_mod_cast (div_eq_one_iff_eq h₀.ne').mp ho
      have hc₃ : #(closeRows r h y) = h := by
        exact_mod_cast (div_eq_one_iff_eq h₀.ne').mp hcl
      unfold hits at hc
      omega
    rcases le_or_gt ε (mass (part (before (r + h)) y l f) l) with hk|hk
    · linarith [w.ratio'_gain hk hf]
    · linarith
  · rcases le_or_gt ε (mass (part (before (r + h)) y l e) l) with hk|hk
    · have ho := w.ratio_gain hk he
      rcases le_or_gt ε (mass (part (before (r + h)) y l f) l) with ht|ht
      · have hf : ¬ thick r h y l f ε := fun h ↦ he (le_trans h h₃)
        linarith [w.ratio'_gain ht hf]
      · linarith
    · linarith [w.sparse_open hu]

end

end Seq333111.Slice

namespace Seq333111

theorem comparison {b h l A Z : ℕ} {ε : ℝ} (hb : 0 < b) (hh : 0 < h) (hl : 0 < l)
    (hε : (h : ℝ) + l < ε * b) (h₁ : (Z : ℝ) / l + ε ≤ (A : ℝ) / h) :
    (b : ℝ) * Z * h + (h : ℝ) * l * (h + l) < (b : ℝ) * A * l := by
  have hb' : (0 : ℝ) < b := by positivity
  have hl' : (0 : ℝ) < l := by positivity
  have hh' : (0 : ℝ) < h := by positivity
  have h₂ := (le_div_iff₀ hh').mp h₁
  have h₃ := mul_le_mul_of_nonneg_right h₂ hl'.le
  rw [mul_right_comm, add_mul, div_mul_cancel₀ _ hl'.ne'] at h₃
  nlinarith only [mul_le_mul_of_nonneg_right h₃ hb'.le,
    mul_lt_mul_of_pos_right hε (mul_pos hh' hl')]

theorem active_of_supply {N b h l : ℕ} {ε : ℝ} (hw : Supply N h l ε)
    (hb : 0 < b) (hh : 6 ≤ h) (hl : 0 < l) (hhb : 4 * h ≤ b)
    (hε : (h : ℝ) + l < ε * b) (hp : 0 < ε) (hs : ε < 1 / 1000) :
    Active N b h l := by
  intro r y hr ht hy hyl hu hc
  let t := before (r + h)
  have hu' : h ≤ U t y := by unfold t; omega
  obtain ⟨e, f, hef, hparts, hord⟩ :
      ∃ e f, e + f = 1 ∧ #(band t y l) = #(part t y l e) + #(part t y l f) ∧
        mass (part t y l f) l ≤ mass (part t y l e) l := by
    rcases le_total (mass (part t y l 0) l) (mass (part t y l 1) l) with ho | ho
    · exact ⟨1, 0, rfl, (parts t y l).trans (add_comm _ _), ho⟩
    · exact ⟨0, 1, rfl, parts t y l, ho⟩
  have w : Slice N r h l y e f ε := ⟨hw, by omega, hh, hp, hs, hr, ht, hy, hyl, hef, hord⟩
  apply comparison hb (by omega) hl hε
  change (#(band t y l) : ℝ) / l + ε ≤ ↑(hits r h y) / h
  rw [hparts, hits, Nat.cast_add, Nat.cast_add, add_div, add_div]
  exact w.rates hl hu' hc

theorem backlog {N b h l : ℕ} {ε : ℝ} (hw : Supply N h l ε)
    (hb : 0 < b) (hh : 6 ≤ h) (hl : 0 < l) (hhb : 4 * h ≤ b) (hlb : 4 * l ≤ b)
    (hε : (h : ℝ) + l < ε * b) (hp : 0 < ε) (hs : ε < 1 / 1000)
    {n : ℕ} (hn : n ≤ N) : U n n ≤ b + 1 := by
  have hw' := active_of_supply hw hb hh hl hhb hε hp hs
  by_cases ho : Odd n
  · exact (backlog_odd hb (by omega) hhb hlb hw' hn ho).trans (by omega)
  cases n with
  | zero => exact (U_le _ _).trans (by omega)
  | succ n =>
    have he : Odd n := by rw [Nat.odd_iff] at ho ⊢; omega
    have h₁ := backlog_odd hb (by omega) hhb hlb hw' (show n ≤ N by omega) he
    have hsub : holes (n + 1) (n + 1) ⊆ insert (n + 1) (holes n n) := by
      intro x hx
      obtain ⟨hx, hx', hu⟩ := mem_holes.mp hx
      by_cases ha : x = n + 1
      · exact mem_insert.mpr (Or.inl ha)
      · exact mem_insert.mpr (Or.inr (mem_holes.mpr ⟨hx, by omega,
          fun hm ↦ hu (used_mono (by omega : n ≤ n + 1) hm)⟩))
    exact (card_le_card hsub).trans ((card_insert_le ..).trans (Nat.add_le_add_right h₁ 1))

end Seq333111

/-! ## Counting an odd modulus along an arithmetic progression -/

open Finset
namespace Seq333111

noncomputable section


def OddPrimes (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2

theorem OddPrimes.subset {P Q : Finset ℕ} (h : OddPrimes P) (h' : Q ⊆ P) :
    OddPrimes Q := fun p hp ↦ h p (h' hp)

theorem OddPrimes.cp {P : Finset ℕ} (h : OddPrimes P) :
    Nat.Coprime 2 (∏ p ∈ P, p) := by
  apply Nat.Coprime.prod_right
  intro p hp
  exact Nat.coprime_comm.mpr ((h p hp).1.coprime_iff_not_dvd.mpr
    fun hd ↦ (h p hp).2 ((Nat.prime_dvd_prime_iff_eq (h p hp).1 Nat.prime_two).mp hd))

theorem shift_count (r k d M : ℕ) (hm : Nat.Coprime 2 M) :
    ∃ z, #{j ∈ rows r k | M ∣ 2 * j + d} + z / M = (z + k) / M := by
  obtain ⟨u, hu⟩ := Nat.coprime_two_left.mp hm
  let b := d * (u + 1) + M
  have hb : 0 < b := by unfold b; omega
  have he (j : ℕ) : M ∣ 2 * j + d ↔ M ∣ j + b := by
    have h : 2 * (j + b) = 2 * j + d + M * (d + 2) := by
      unfold b
      rw [hu]
      ring
    rw [Nat.dvd_add_iff_left (m := 2 * j + d) (Nat.dvd_mul_right M (d + 2)), ← h]
    exact ⟨hm.symm.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h _⟩
  let z := r + b - 1
  have hz : z + 1 = r + b := by unfold z; omega
  have hc : #{j ∈ rows r k | M ∣ 2 * j + d} = #{j ∈ Ioc z (z + k) | M ∣ j} := by
    apply card_bij (fun j _ ↦ j + b)
    · intro j hj
      simp only [mem_filter, mem_rows, he] at hj
      exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega), hj.2⟩
    · intro a _ c _ hac
      omega
    · intro j hj
      simp only [mem_filter, mem_Ioc] at hj
      refine ⟨j - b, mem_filter.mpr ⟨mem_rows.mpr (by omega), (he _).mpr ?_⟩, by omega⟩
      rw [Nat.sub_add_cancel (show b ≤ j by omega)]
      exact hj.2
  refine ⟨z, ?_⟩
  rw [hc, ← Nat.Ioc_filter_dvd_card_eq_div, ← Nat.Ioc_filter_dvd_card_eq_div]
  have h₁ : (Ioc z (z + k)).filter (M ∣ ·) ∪ (Ioc 0 z).filter (M ∣ ·) =
      (Ioc 0 (z + k)).filter (M ∣ ·) := by
    ext j
    simp only [mem_union, mem_filter, mem_Ioc]
    grind
  have hd : Disjoint ((Ioc z (z + k)).filter (M ∣ ·)) ((Ioc 0 z).filter (M ∣ ·)) := by
    rw [disjoint_left]
    intro j h₁ h₂
    simp only [mem_filter, mem_Ioc] at h₁ h₂
    omega
  rw [← card_union_of_disjoint hd, h₁]

theorem mul_count (r k d M : ℕ) (hm : Nat.Coprime 2 M) :
    |(#{j ∈ rows r k | M ∣ 2 * j + d} : ℝ) - k / (M : ℝ)| ≤ 1 := by
  obtain ⟨z, hz⟩ := shift_count r k d M hm
  have hp : 0 < M := by obtain ⟨u, hu⟩ := Nat.coprime_two_left.mp hm; omega
  have hpos : (0 : ℝ) < M := by positivity
  let a := #{j ∈ rows r k | M ∣ 2 * j + d}
  have hu : a * M ≤ k + M := by
    have h := congrArg (· * M) hz
    rw [add_mul] at h
    have hz' := Nat.mod_add_div z M
    have hz'' := Nat.mod_lt z hp
    have hl := Nat.div_mul_le_self (z + k) M
    rw [mul_comm M] at hz'
    unfold a
    omega
  have hl : k ≤ a * M + M := by
    have h := congrArg (· * M) hz
    rw [add_mul] at h
    have hz' := Nat.mod_add_div (z + k) M
    have hz'' := Nat.mod_lt (z + k) hp
    have hl := Nat.div_mul_le_self z M
    rw [mul_comm M] at hz'
    unfold a
    omega
  change |(a : ℝ) - k / (M : ℝ)| ≤ 1
  rw [abs_le]
  constructor
  · rw [le_sub_comm, div_le_iff₀ hpos]
    have h : (k : ℝ) ≤ (a : ℝ) * M + M := by exact_mod_cast hl
    linarith
  · rw [sub_le_comm, le_div_iff₀ hpos]
    have h : (a : ℝ) * M ≤ (k : ℝ) + M := by exact_mod_cast hu
    linarith [show (0 : ℝ) ≤ z by positivity]

end

end Seq333111

/-! ## A weighted inclusion-exclusion estimate -/

open Finset
namespace Seq333111

noncomputable section

theorem contribution {Q : Finset ℕ} (hq : OddPrimes Q) (w : ℕ → ℝ) (r k d : ℕ) :
    ∑ j ∈ rows r k, ∏ p ∈ Q, (if p ∣ 2 * j + d then w p else 0) =
    (#((rows r k).filter fun j ↦ (∏ p ∈ Q, p) ∣ 2 * j + d) : ℝ) * ∏ p ∈ Q, w p := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  have hi : (∀ p ∈ Q, p ∣ 2 * j + d) ↔ (∏ p ∈ Q, p) ∣ 2 * j + d :=
    ⟨fun h ↦ prod_primes_dvd _ (fun p hp ↦ (hq p hp).1.prime) h,
     fun h p hp ↦ (dvd_prod_of_mem (fun x ↦ x) hp).trans h⟩
  rw [prod_ite_zero]
  simp only [hi]

theorem sieve_weight {P : Finset ℕ} (hp : OddPrimes P) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, |w p| ≤ 1) (r k d : ℕ) :
    |(∑ j ∈ rows r k, ∏ p ∈ P, (1 + if p ∣ 2 * j + d then w p else 0)) -
      k * ∏ p ∈ P, (1 + w p / p)| ≤ (2 : ℝ)^#P := by
  simp only [prod_one_add]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hc : (2 : ℝ)^#P = ∑ _ ∈ P.powerset, (1 : ℝ) := by simp
  rw [hc]
  refine sum_le_sum fun Q hQ ↦ ?_
  have hs := mem_powerset.mp hQ
  have hq := hp.subset hs
  have h₁ : |∏ p ∈ Q, w p| ≤ 1 := by
    rw [Finset.abs_prod]
    exact prod_le_one (fun p _ ↦ abs_nonneg _) (fun p h ↦ hw p (hs h))
  have h₂ := mul_count r k d _ hq.cp
  rw [contribution hq w, prod_div_distrib, ← Nat.cast_prod]
  rw [show (k : ℝ) * ((∏ p ∈ Q, w p) / ↑(∏ p ∈ Q, p)) =
      ((k : ℝ) / ↑(∏ p ∈ Q, p)) * ∏ p ∈ Q, w p by ring,
      ← sub_mul, abs_mul]
  exact mul_le_one₀ h₂ (abs_nonneg _) h₁

def rho (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / (p : ℝ))
def clean (P : Finset ℕ) (an : ℕ) := ∀ p ∈ P, ¬p ∣ an
def sift (P : Finset ℕ) (r k d : ℕ) : Finset ℕ :=
  (rows r k).filter fun j ↦ ∀ p ∈ P, ¬p ∣ 2 * j + d

theorem sift_count {P : Finset ℕ} (hp : OddPrimes P) (r k d : ℕ) :
    |(#(sift P r k d) : ℝ) - k * rho P| ≤ (2 : ℝ)^#P := by
  have h := sieve_weight hp (fun _ ↦ -1) (by simp) r k d
  have h₀ (j : ℕ) :
      (∏ p ∈ P, ((1 : ℝ) + if p ∣ 2 * j + d then -1 else 0)) =
        if ∀ p ∈ P, ¬p ∣ 2 * j + d then 1 else 0 := by
    rw [← prod_const_one (s := P), ← prod_ite_zero]
    refine prod_congr rfl fun p _ ↦ ?_
    by_cases hd : p ∣ 2 * j + d <;> simp [hd]
  simpa only [h₀, sum_boole, neg_div, ← sub_eq_add_neg, rho, sift] using h

theorem sift_dvd {P : Finset ℕ} (hp : OddPrimes P) {p : ℕ}
    (hp' : Nat.Prime p) (hne : p ≠ 2) (hn : p ∉ P) (r k d : ℕ) :
    (#{j ∈ sift P r k d | p ∣ 2 * j + d} : ℝ) ≤
      k * rho P / p + 3 * (2 : ℝ)^#P := by
  have hs : OddPrimes (insert p P) := by
    intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact ⟨hp', hne⟩
    · exact hp a h
  have h₁ := (abs_le.mp (sift_count hp r k d)).2
  have h₂ := (abs_le.mp (sift_count hs r k d)).1
  rw [card_insert_of_notMem hn, pow_succ, rho, prod_insert hn] at h₂
  have he : sift (insert p P) r k d = (sift P r k d).filter fun j ↦ ¬p ∣ 2 * j + d := by
    ext j
    simp [sift, and_comm, and_left_comm]
  rw [he] at h₂
  have h₃ := congrArg (Nat.cast (R := ℝ))
    (card_filter_add_card_filter_not (s := sift P r k d) (fun j ↦ p ∣ 2 * j + d))
  rw [Nat.cast_add] at h₃
  unfold rho at *
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith

end

end Seq333111

/-! ## Elementary product and tail estimates over odd primes -/

open Finset

namespace Seq333111

noncomputable section

def smallP (m : ℕ) := (Icc 1 m).filter fun p ↦ Nat.Prime p ∧ p ≠ 2
def factors (q : ℕ) := q.primeFactors.erase 2

theorem OddPrimes.three {P : Finset ℕ} (hp : OddPrimes P) {p : ℕ} (h : p ∈ P) :
    3 ≤ p := by
  obtain ⟨h₁, h₂⟩ := hp p h
  have := h₁.two_le
  omega

theorem odd_small (m : ℕ) : OddPrimes (smallP m) := fun _ hp ↦ (mem_filter.mp hp).2

theorem odd_factors (n : ℕ) : OddPrimes (factors n) := by
  intro p hp
  obtain ⟨hn, hp'⟩ := mem_erase.mp hp
  exact ⟨(Nat.mem_primeFactors.mp hp').1, hn⟩

theorem card_small (m : ℕ) : #(smallP m) ≤ m := by
  simpa [Nat.card_Icc] using
    card_le_card (show smallP m ⊆ Icc 1 m from filter_subset _ _)

theorem mem_small {p m : ℕ} : p ∈ smallP m ↔ p ≤ m ∧ Nat.Prime p ∧ p ≠ 2 := by
  rw [smallP, mem_filter, mem_Icc]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.1.pos, h.1⟩, h.2⟩⟩

theorem mem_factors {p n : ℕ} (hn : 0 < n) :
    p ∈ factors n ↔ Nat.Prime p ∧ p ≠ 2 ∧ p ∣ n := by
  rw [factors, mem_erase, Nat.mem_primeFactors]
  exact ⟨fun h ↦ ⟨h.2.1, h.1, h.2.2.1⟩, fun h ↦ ⟨h.2.1, h.1, h.2.2, hn.ne'⟩⟩

theorem rho_bounds {P : Finset ℕ} (hp : OddPrimes P) : 0 < rho P ∧ rho P ≤ 1 := by
  have h {p : ℕ} (h : p ∈ P) : 0 < 1 - 1 / (p : ℝ) := by
    have ht : (3 : ℝ) ≤ p := by exact_mod_cast hp.three h
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  exact ⟨prod_pos (fun _ ha ↦ h ha),
    prod_le_one (fun _ ha ↦ (h ha).le) (fun p _ ↦ by simp)⟩

theorem rho_square {P : Finset ℕ} (hp : OddPrimes P) {m : ℕ}
    (hm : 0 < m) (hb : ∀ p ∈ P, p ≤ m) : 1 ≤ (m : ℝ) * rho P ^ 2 := by
  induction P using Finset.induction_on_max generalizing m with
  | empty =>
    simpa [rho] using (show (1 : ℝ) ≤ m by exact_mod_cast hm)
  | insert p Q hlt ih =>
    have hs : Q ⊆ insert p Q := subset_insert _ _
    have hp' := hp.three (mem_insert_self p Q)
    have hn : p ∉ Q := fun h ↦ (hlt p h).false
    have h₁ := ih (hp.subset hs) (m := p - 2) (by omega) (by
      intro q hq
      have hq' := hlt q hq
      have ho := Nat.odd_iff.mp ((hp p (mem_insert_self p Q)).1.odd_of_ne_two (by omega))
      have ho' := Nat.odd_iff.mp ((hp q (hs hq)).1.odd_of_ne_two (hp q (hs hq)).2)
      omega)
    rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat] at h₁
    have h₂ : (p : ℝ) ≤ m := by exact_mod_cast hb p (mem_insert_self p Q)
    have h₃ : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have h₄ : (p : ℝ) - 2 ≤ p * (1 - 1 / (p : ℝ)) ^ 2 := by
      field_simp
      nlinarith
    rw [rho, prod_insert hn, mul_pow, ← mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (h₄.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))) (sq_nonneg _))

theorem rho_lower {P : Finset ℕ} (hp : OddPrimes P) {m : ℕ}
    (hm : 1000000 ≤ m) (hb : ∀ p ∈ P, p ≤ m) : 1000 ≤ (m : ℝ) * rho P := by
  have h₁ := rho_square hp (show 0 < m by omega) hb
  have h₂ : (1000000 : ℝ) ≤ m := by exact_mod_cast hm
  have h₃ := (rho_bounds hp).1
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ m by positivity)
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by positivity) h₃.le]

theorem sum_tail {P : Finset ℕ} (hp : OddPrimes P) {k : ℕ} (hk : 0 < k)
    (hb : ∀ p ∈ P, k < p) : ∑ p ∈ P, (1 : ℝ) / (p : ℝ)^2 ≤ 1 / (2 * k : ℝ) := by
  induction P using Finset.induction_on_min generalizing k with
  | empty => simp
  | insert p Q hlt ih =>
    have hs : Q ⊆ insert p Q := subset_insert _ _
    have hp' := hp.three (mem_insert_self p Q)
    have hn : p ∉ Q := fun h ↦ (hlt p h).false
    have h₁ := ih (hp.subset hs) (k := p + 1) (by omega) (by
      intro q hq
      have hq' := hlt q hq
      have ho := Nat.odd_iff.mp ((hp p (mem_insert_self p Q)).1.odd_of_ne_two (by omega))
      have ho' := Nat.odd_iff.mp ((hp q (hs hq)).1.odd_of_ne_two (hp q (hs hq)).2)
      omega)
    have h₂ : (k : ℝ) + 1 ≤ p := by exact_mod_cast hb p (mem_insert_self p Q)
    have h₃ : (0 : ℝ) < k := by positivity
    have h₄ : (1 : ℝ) / (p : ℝ)^2 ≤ 1 / (2 * k : ℝ) - 1 / (2 * (p + 1) : ℝ) := by
      have h₅ : (0 : ℝ) < p := by linarith
      have h₆ : (1 : ℝ) / (2 * (p - 1) : ℝ) ≤ 1 / (2 * k : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      apply le_trans _ (sub_le_sub h₆ (le_refl _))
      have : (0 : ℝ) < p - 1 := by linarith
      field_simp
      nlinarith
    rw [sum_insert hn]
    rw [Nat.cast_add, Nat.cast_one] at h₁
    linarith

end

end Seq333111

/-! ## Finite numerical hypotheses for the sieve bounds -/

open Finset

namespace Seq333111

noncomputable section

def margin (m : ℕ) := 1 / (1000000 * (m : ℝ))

structure Scale (N h l m : ℕ) : Prop where
  large : 100000000 ≤ m
  factors_le : ∀ n, 0 < n → n ≤ N + 1 → ∀ P : Finset ℕ, OddPrimes P →
    (∀ p ∈ P, m < p ∧ p ∣ n) → 1000000 * #P ≤ m
  width : (m : ℝ)^16 * ((2 : ℝ)^m)^3 ≤ h
  hl : h ≤ l

namespace Scale

variable {N h l m : ℕ} (w : Scale N h l m)

include w

theorem mlarge : (100000000 : ℝ) ≤ m := by exact_mod_cast w.large
theorem mp : 0 < m := by have := w.large; omega
theorem mp' : (0 : ℝ) < m := by exact_mod_cast w.mp
theorem eps : 0 < margin m := by have := w.mp; unfold margin; positivity
theorem tiny : margin m < 1 / 1000 := by
  unfold margin
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [w.mlarge])

theorem epseq : margin m * m = 1 / 1000000 := by
  have := w.mp'
  unfold margin
  field_simp

theorem hp : (0 : ℝ) < h := by
  have := w.mp'
  exact lt_of_lt_of_le (by positivity) w.width

theorem lp : (0 : ℝ) < l :=
  w.hp.trans_le (by exact_mod_cast w.hl)

theorem width' {i j : ℕ} (hi : i ≤ 16) (hj : j ≤ 3) :
    (m : ℝ)^i * ((2 : ℝ)^m)^j ≤ h := by
  apply le_trans _ w.width
  exact mul_le_mul (pow_le_pow_right₀ (by linarith [w.mlarge]) hi)
    (pow_le_pow_right₀ (by exact one_le_pow₀ (by norm_num)) hj) (by positivity) (by positivity)

theorem thinpow : (m : ℝ)^10 * (2 : ℝ)^m ≤ h := by
  simpa using w.width' (i := 10) (j := 1) (by decide) (by decide)

theorem thinpow₂ : (m : ℝ)^10 * ((2 : ℝ)^m)^2 ≤ h :=
  w.width' (by decide) (by decide)

theorem thin {j : ℕ} (hj : j ≤ 16) : (m : ℝ)^j ≤ h := by
  simpa using w.width' hj (j := 0) (by decide)

theorem width₁ {k : ℕ} (hk : h ≤ 3 * k) :
    (m : ℝ)^8 * ((2 : ℝ)^m)^2 ≤ k := by
  have h₁ : (3 : ℝ) ≤ (m : ℝ)^2 := by nlinarith [w.mlarge]
  have h₂ : (h : ℝ) ≤ 3 * k := by exact_mod_cast hk
  have h₃ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ (m : ℝ)^8 * ((2 : ℝ)^m)^2 by positivity)
  nlinarith only [h₂, h₃, w.thinpow₂]

theorem width₂ {k : ℕ} (hk : h ≤ 3 * k) :
    (m : ℝ)^8 * (2 : ℝ)^m ≤ k := by
  apply le_trans _ (w.width₁ hk)
  gcongr
  simpa using (pow_le_pow_right₀ (show 1 ≤ (2 : ℝ)^m by exact one_le_pow₀ (by norm_num)) (show 1 ≤ 2 by decide))

theorem far {k : ℕ} (hk : h ≤ 3 * k) {P : Finset ℕ} (hp : OddPrimes P)
    (hb : ∀ p ∈ P, p ≤ m) :
    (m : ℝ)^6 * ((2 : ℝ)^m)^2 ≤ k * rho P := by
  have h₁ := rho_lower hp (show 1000000 ≤ m by have := w.large; omega) hb
  have h₂ := (rho_bounds hp).1
  have h₃ : 1 ≤ (m : ℝ)^2 * rho P := by nlinarith [w.mlarge, h₁]
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ (m : ℝ)^6 * ((2 : ℝ)^m)^2 by positivity)
  nlinarith only [h₄, mul_le_mul_of_nonneg_right (w.width₁ hk) h₂.le]

theorem factor_card {q : ℕ} (hq : 0 < q) (hq' : q ≤ N + 1) :
    #(factors q) ≤ 2 * m := by
  have hsub := sdiff_subset (s := factors q) (t := smallP m)
  have h₁ := w.factors_le q hq hq' _ ((odd_factors q).subset hsub) (by
    intro p hp
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hp
    obtain ⟨h₁, h₂, h₃⟩ := (mem_factors hq).mp ha
    exact ⟨lt_of_not_ge fun h ↦ hn (mem_small.mpr ⟨h, h₁, h₂⟩), h₃⟩)
  have h₂ := card_sdiff_add_card_inter (factors q) (smallP m)
  have h₃ := card_le_card (inter_subset_right (s₁ := factors q) (s₂ := smallP m))
  have h₄ := card_small m
  omega

end Scale

end

end Seq333111

/-! ## The cost of blocking many candidates in the same residue class -/

open Finset
namespace Seq333111

noncomputable section

def bucket (X : Finset ℕ) (p x : ℕ) := X.filter fun z ↦ x % p = z % p

def weight (X : Finset ℕ) (p : ℕ) := X.sup fun x ↦ #(bucket X p x) - 1

theorem bucket_bound (X : Finset ℕ) (p z : ℕ) :
    #{x ∈ X | p ∣ z + x} ≤ weight X p + 1 := by
  by_cases hh : (X.filter fun x ↦ p ∣ z + x).Nonempty
  · obtain ⟨x, hx⟩ := hh
    obtain ⟨hx', hd⟩ := mem_filter.mp hx
    have h₁ : X.filter (fun x ↦ p ∣ z + x) ⊆ bucket X p x := by
      intro a ha
      obtain ⟨ha', he⟩ := mem_filter.mp ha
      have hm : Nat.ModEq p (z + x) (z + a) :=
        (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr he).symm
      exact mem_filter.mpr ⟨ha', hm.add_left_cancel' z⟩
    have h₂ : #(bucket X p x) - 1 ≤ weight X p :=
      le_sup (f := fun a ↦ #(bucket X p a) - 1) hx'
    have := card_le_card h₁
    omega
  · rw [not_nonempty_iff_eq_empty.mp hh, card_empty]
    omega

theorem weight_le (X : Finset ℕ) (p : ℕ) :
    (weight X p)^2 ≤ ∑ x ∈ X, #{z ∈ X | z ≠ x ∧ x % p = z % p} := by
  rcases X.eq_empty_or_nonempty with rfl | h
  · simp [weight]
  obtain ⟨a, ha, he⟩ := exists_mem_eq_sup X h (fun x ↦ #(bucket X p x) - 1)
  have h₁ : weight X p = #(bucket X p a) - 1 := he
  have h₂ : bucket X p a ⊆ X := filter_subset _ _
  calc
    (weight X p)^2 ≤ #(bucket X p a) * weight X p := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    _ = ∑ _ ∈ bucket X p a, weight X p := by simp
    _ ≤ ∑ x ∈ bucket X p a, #{z ∈ X | z ≠ x ∧ x % p = z % p} := by
      apply sum_le_sum
      intro x hx
      have hx' := (mem_filter.mp hx).2
      have h₃ : (bucket X p a).erase x = X.filter (fun z ↦ z ≠ x ∧ x % p = z % p) := by
        ext z
        simp only [mem_erase, bucket, mem_filter, hx']
        tauto
      rw [← h₃, card_erase_of_mem hx, h₁]
    _ ≤ _ := sum_le_sum_of_subset h₂

variable {N h l m : ℕ} (w : Scale N h l m)

include w

theorem collision_primes {P : Finset ℕ} (hp : OddPrimes P) (hb : ∀ p ∈ P, m < p)
    {x z : ℕ} (hx : x ≤ N) (hz : z ≤ N) :
    1000000 * #{p ∈ P | z ≠ x ∧ x % p = z % p} ≤ m := by
  by_cases he : x = z
  · subst x
    simp
  let t := max x z - min x z
  apply w.factors_le t (by unfold t; omega) (by unfold t; omega) _
    (hp.subset (filter_subset _ _))
  intro p h
  obtain ⟨hm, -, hm'⟩ := mem_filter.mp h
  refine ⟨hb p hm, ?_⟩
  rcases le_total x z with hl | hl
  · rw [show t = z - x by unfold t; omega]
    exact (Nat.modEq_iff_dvd' hl).mp hm'
  · rw [show t = x - z by unfold t; omega]
    exact (Nat.modEq_iff_dvd' hl).mp hm'.symm

theorem weight_sum {P X : Finset ℕ} (hp : OddPrimes P) (hb : ∀ p ∈ P, m < p)
    (hx : X ⊆ Icc 1 N) :
    (1000000 : ℝ) * (∑ p ∈ P, (weight X p : ℝ)^2) ≤ (#X : ℝ)^2 * m := by
  suffices 1000000 * (∑ p ∈ P, (weight X p)^2) ≤ #X^2 * m by exact_mod_cast this
  have hle := sum_le_sum (s := P) fun p _ ↦ weight_le X p
  apply le_trans (Nat.mul_le_mul_left 1000000 hle)
  simp only [card_filter]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    right
    ext x
    rw [sum_comm]
  rw [mul_sum]
  have he : #X^2 * m = ∑ _ ∈ X, ∑ _ ∈ X, m := by simp [sq, mul_assoc]
  rw [he]
  refine sum_le_sum fun x hx' ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun z hz' ↦ ?_
  rw [← card_filter]
  exact collision_primes w hp hb (mem_Icc.mp (hx hx')).2 (mem_Icc.mp (hx hz')).2

end

end Seq333111

/-! ## Second moment of the number of rows divisible by a large prime -/

open Finset
namespace Seq333111

noncomputable section

def outside (m N : ℕ) := (smallP (N + 1)).filter (m < ·)
def rowDiv (R : Finset ℕ) (d p : ℕ) := R.filter fun j ↦ p ∣ 2 * j + d

theorem outside_odd (m N : ℕ) : OddPrimes (outside m N) :=
  (odd_small _).subset (filter_subset _ _)

theorem outside_gt {p m N : ℕ} (h : p ∈ outside m N) : m < p := (mem_filter.mp h).2

theorem factor_mem_outside {m N p q : ℕ} (hp : Nat.Prime p) (h₂ : p ≠ 2)
    (hq : 0 < q) (hb : q ≤ N + 1) (hc : ∀ p ∈ smallP m, ¬ p ∣ q)
    (hd : p ∣ q) : p ∈ outside m N := by
  refine mem_filter.mpr ⟨mem_small.mpr ⟨(Nat.le_of_dvd hq hd).trans hb, hp, h₂⟩, ?_⟩
  exact lt_of_not_ge fun h ↦ hc p (mem_small.mpr ⟨h, hp, h₂⟩) hd

theorem rowDiv_small {r k p d : ℕ} {R : Finset ℕ} (hr : R ⊆ rows r k)
    (hp : Nat.Prime p) (h₂ : p ≠ 2) (hk : k < p) : #(rowDiv R d p) ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  obtain ⟨hi, hd⟩ := mem_filter.mp hi
  obtain ⟨hj, hd'⟩ := mem_filter.mp hj
  have hm : Nat.ModEq p (2 * i + d) (2 * j + d) :=
    (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hd').symm
  have hcp : Nat.Coprime p 2 :=
    hp.coprime_iff_not_dvd.mpr fun h ↦ h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hme := Nat.ModEq.cancel_left_of_coprime hcp (hm.add_right_cancel' d)
  have h₁ := mem_rows.mp (hr hi)
  have h₂ := mem_rows.mp (hr hj)
  rcases lt_trichotomy i j with h | h | h
  · have hlt := Nat.le_of_dvd (show 0 < j - i by omega)
      ((Nat.modEq_iff_dvd' h.le).mp hme)
    omega
  · exact h
  · have hlt := Nat.le_of_dvd (show 0 < i - j by omega)
      ((Nat.modEq_iff_dvd' h.le).mp hme.symm)
    omega

theorem rowDiv_swap (P R : Finset ℕ) (d : ℕ) (w : ℕ → ℝ) :
    ∑ p ∈ P, w p * #(rowDiv R d p) =
      ∑ j ∈ R, ∑ p ∈ P with p ∣ 2 * j + d, w p := by
  simp only [sum_filter]
  rw [sum_comm (s := R)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

variable {N h l m : ℕ} (w : Scale N h l m)

include w

theorem incidence {r k d : ℕ} {R : Finset ℕ} (hr : R ⊆ rows r k)
    (ht : before (r + k) ≤ N) (hd : 1 ≤ d) (hd' : d ≤ 2) :
    ∑ p ∈ outside m N, (#(rowDiv R d p) : ℝ) ≤ (#R : ℝ) * m := by
  have he := rowDiv_swap (outside m N) R d (fun _ ↦ 1)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at he
  rw [he, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j hj ↦ ?_
  have hj' := mem_rows.mp (hr hj)
  have h₁ := w.factors_le (2 * j + d) (by omega) (by unfold before at ht; omega)
    _ ((outside_odd m N).subset (filter_subset (fun p ↦ p ∣ 2 * j + d) _)) (by
      intro p hp
      exact ⟨outside_gt (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
  exact_mod_cast (show #{p ∈ outside m N | p ∣ 2 * j + d} ≤ m by omega)

theorem row_square {r k d : ℕ} (hk : h ≤ 3 * k) (ht : before (r + k) ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ 2) :
    (m : ℝ) * ∑ p ∈ outside m N, (#(rowDiv (sift (smallP m) r k d) d p) : ℝ)^2 ≤
      10 * ((k : ℝ) * rho (smallP m))^2 := by
  let P := outside m N
  let R := sift (smallP m) r k d
  let T := (k : ℝ) * rho (smallP m)
  let F := P.filter (· ≤ k)
  let V (p : ℕ) := (#(rowDiv R d p) : ℝ)
  have h₀ := w.mp'
  have hT := w.far hk (odd_small m) (fun p hp ↦ (mem_small.mp hp).1)
  change (m : ℝ)^6 * ((2 : ℝ)^m)^2 ≤ T at hT
  have h₁ : (m : ℝ)^2 * ((2 : ℝ)^m)^2 ≤ T :=
    le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith [w.mlarge]) (by decide : 2 ≤ 6)) (by positivity)) hT
  have h₂ : (m : ℝ)^2 ≤ T :=
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ (by norm_num)))) h₁
  have htp : 0 < T := lt_of_lt_of_le (by positivity) h₂
  have hR : R ⊆ rows r k := filter_subset _ _
  have hsum := incidence w hR ht hd hd'
  have hrho := rho_lower (odd_small m) (show 1000000 ≤ m by have := w.large; omega)
    (fun _ hp ↦ (mem_small.mp hp).1)
  have hcard : (#R : ℝ) ≤ k := by exact_mod_cast ((card_le_card hR).trans_eq (card_rows r k))
  have hP := outside_odd m N
  have hfen : (∑ p ∈ F, (V p)^2) ≤
      2 * T^2 * (∑ p ∈ F, 1 / (p : ℝ)^2) + k * (18 * ((2 : ℝ)^m)^2) := by
    have hFC : #F ≤ k := by
      have hh : F ⊆ Icc 1 k := by
        intro p hp
        obtain ⟨hp, hpk⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(hP p hp).1.pos, hpk⟩
      simpa [Nat.card_Icc] using card_le_card hh
    rw [mul_sum]
    refine le_trans (b := ∑ p ∈ F, (2 * T^2 * (1 / (p : ℝ)^2) + 18 * ((2 : ℝ)^m)^2))
      (sum_le_sum fun p hp ↦ ?_) ?_
    · obtain ⟨hp, -⟩ := mem_filter.mp hp
      obtain ⟨hp', hne⟩ := hP p hp
      have hnot : p ∉ smallP m := fun h ↦ (outside_gt hp).not_ge (mem_small.mp h).1
      have hb := sift_dvd (odd_small m) hp' hne hnot r k d
      have hsmall : (2 : ℝ)^#(smallP m) ≤ 2^m :=
        pow_le_pow_right₀ (by norm_num) (card_small m)
      have h₃ : V p ≤ T / p + 3 * (2 : ℝ)^m :=
        hb.trans (add_le_add (le_refl _) (by gcongr))
      have h₄ : 0 ≤ V p := by unfold V; positivity
      have h₅ := pow_le_pow_left₀ h₄ h₃ 2
      have he : 2 * T^2 * (1 / (p : ℝ)^2) = 2 * (T / p)^2 := by rw [div_pow]; ring
      rw [he]
      nlinarith only [h₅, sq_nonneg (T / (p : ℝ) - 3 * (2 : ℝ)^m)]
    · rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      have h₃ : (#F : ℝ) ≤ k := by exact_mod_cast hFC
      gcongr
  have hb : (∑ p ∈ P \ F, (V p)^2) ≤ k * (m : ℝ) := by
    apply le_trans _ (hsum.trans (mul_le_mul_of_nonneg_right hcard h₀.le))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := P) (t := F))
      (fun p _ _ ↦ show (0 : ℝ) ≤ #(rowDiv R d p) by positivity))
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    obtain ⟨hp', hne⟩ := hP p hp
    have h₃ := rowDiv_small (d := d) hR hp' hne
      (lt_of_not_ge fun h ↦ hn (mem_filter.mpr ⟨hp, h⟩))
    have h₄ : V p ≤ 1 := by unfold V; exact_mod_cast h₃
    exact pow_le_of_le_one (by unfold V; positivity) h₄ (by decide)
  have ht' := sum_tail (hP.subset (filter_subset (· ≤ k) P)) w.mp
    (fun _ hp ↦ outside_gt (mem_filter.mp hp).1)
  have h₃ : (m : ℝ) * (∑ p ∈ F, 1 / (p : ℝ)^2) ≤ 1 / 2 := by
    apply (mul_le_mul_of_nonneg_left ht' h₀.le).trans
    field_simp
    norm_num
  have hk₁ : 1000 * (k : ℝ) ≤ m * T := by
    unfold T
    nlinarith only [mul_le_mul_of_nonneg_left hrho (show (0 : ℝ) ≤ k by positivity)]
  have h₄ : (k : ℝ) * (m : ℝ)^2 ≤ T^2 := by
    have hm' : (m : ℝ)^3 ≤ T :=
      le_trans (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (one_le_pow₀ (by norm_num))))
        ((mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by linarith [w.mlarge]) (by decide : 3 ≤ 6))
          (sq_nonneg _)).trans hT)
    nlinarith only [mul_le_mul_of_nonneg_right hk₁ (sq_nonneg (m : ℝ)),
      mul_le_mul_of_nonneg_left hm' htp.le, sq_nonneg T]
  change (m : ℝ) * (∑ p ∈ P, (V p)^2) ≤ 10 * T^2
  rw [← sum_sdiff (show F ⊆ P from filter_subset _ _)]
  nlinarith only [mul_le_mul_of_nonneg_left hb h₀.le, mul_le_mul_of_nonneg_left hfen h₀.le,
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg T), h₄,
    mul_le_mul_of_nonneg_right hk₁ (show 0 ≤ (m : ℝ) * ((2 : ℝ)^m)^2 by positivity),
    mul_le_mul_of_nonneg_left h₁ htp.le, sq_nonneg T]

end

end Seq333111

/-! ## Cauchy-Schwarz on the rows without small odd prime factors -/

open Finset

namespace Seq333111

noncomputable section

open scoped Classical

variable {N h l m : ℕ} (w : Scale N h l m)

theorem blocked_sum {X : Finset ℕ} {q s : ℕ} (hb : ¬ ready q s X)
    (hq : 0 < q) (hq' : q ≤ N + 1) (hc : ∀ p ∈ smallP m, ¬p ∣ q) :
    (#X : ℝ) ≤ (#(factors q) : ℝ) +
      ∑ p ∈ outside m N with p ∣ q, (weight X p : ℝ) := by
  let D := (outside m N).filter (· ∣ q)
  let F p := X.filter fun x ↦ p ∣ s + x
  have hx : X ⊆ D.biUnion F := by
    intro x hx
    have h : ¬oddOK q s x := fun h ↦ hb ⟨x, hx, h⟩
    simp only [oddOK, not_forall, not_not] at h
    obtain ⟨p, hp, h₂, hd, hs⟩ := h
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr
      ⟨factor_mem_outside hp h₂ hq hq' hc hd, hd⟩, mem_filter.mpr ⟨hx, hs⟩⟩
  have hD : D ⊆ factors q := by
    intro p hp
    obtain ⟨hm, hd⟩ := mem_filter.mp hp
    obtain ⟨hp', hn⟩ := outside_odd m N p hm
    exact (mem_factors hq).mpr ⟨hp', hn, hd⟩
  have h := ((card_le_card hx).trans card_biUnion_le).trans
    (sum_le_sum (s := D) fun p _ ↦ bucket_bound X p s)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, add_comm] at h
  have hh := h.trans (Nat.add_le_add_right (card_le_card hD) _)
  exact_mod_cast hh

include w

theorem large_X {X : Finset ℕ} (hx : margin m * h ≤ (#X : ℝ)) :
    1000 * (m : ℝ)^2 ≤ (#X : ℝ) := by
  have hm := w.mp'
  apply le_trans _ hx
  unfold margin
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have hmol : (1000000000 : ℝ) ≤ (m : ℝ)^2 := by nlinarith [w.mlarge]
  nlinarith only [w.thin (show 5 ≤ 16 by decide),
    mul_le_mul_of_nonneg_right hmol (show 0 ≤ (m : ℝ)^3 by positivity)]

theorem sparse_bad {r k d : ℕ} {f : ℕ → ℕ} {X : Finset ℕ} (hk : h ≤ 3 * k)
    (ht : before (r + k) ≤ N) (hd : 1 ≤ d) (hd' : d ≤ 2)
    (hX : X ⊆ Icc 1 N) (hx : margin m * h ≤ (#X : ℝ)) :
    (#{j ∈ sift (smallP m) r k d | ¬ready (2 * j + d) (f j) X} : ℝ) ≤
      (k : ℝ) * rho (smallP m) / 10 := by
  let P := outside m N
  let R := sift (smallP m) r k d
  let T := (k : ℝ) * rho (smallP m)
  let V p := (#(rowDiv R d p) : ℝ)
  let W p := (weight X p : ℝ)
  let B := R.filter fun j ↦ ¬ready (2 * j + d) (f j) X
  have hx' := large_X w hx
  have hm := w.mp'
  have hp : (0 : ℝ) < #X := by nlinarith
  have h₁ : (#B : ℝ) * (#X / 2 : ℝ) ≤ ∑ p ∈ P, W p * V p := by
    change _ ≤ ∑ p ∈ P, W p * (#(rowDiv R d p) : ℝ)
    rw [rowDiv_swap, ← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show B ⊆ R from filter_subset _ _) (fun j _ _ ↦ sum_nonneg fun p _ ↦
        show 0 ≤ W p by unfold W; positivity))
    apply sum_le_sum
    intro j hj
    obtain ⟨hj, hbad⟩ := mem_filter.mp hj
    obtain ⟨hj, hc⟩ := mem_filter.mp hj
    rw [mem_rows] at hj
    have hq : 0 < 2 * j + d := by omega
    have hq' : 2 * j + d ≤ N + 1 := by unfold before at ht; omega
    have h₀ : (#(factors (2 * j + d)) : ℝ) ≤ 2 * m := by
      exact_mod_cast w.factor_card hq hq'
    have h₂ := blocked_sum hbad hq hq' hc
    unfold W P
    nlinarith only [h₂, h₀, hx', w.mlarge, sq_nonneg ((m : ℝ) - 1)]
  have h₂ : (1000000 : ℝ) * (∑ p ∈ P, W p ^ 2) ≤ (#X : ℝ)^2 * m :=
    weight_sum w (outside_odd m N) (fun _ h ↦ outside_gt h) hX
  have h₃ : (m : ℝ) * (∑ p ∈ P, V p ^ 2) ≤ 10 * T^2 :=
    row_square w hk ht hd hd'
  have h₄ : 1000000 * (∑ p ∈ P, W p * V p)^2 ≤ (#X : ℝ)^2 * 10 * T^2 := by
    apply le_of_mul_le_mul_left _ hm
    have hf := mul_le_mul h₂ h₃ (by positivity) (by positivity)
    have hg := mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq P W V)
      (show 0 ≤ 1000000 * (m : ℝ) by positivity)
    nlinarith only [hf, hg]
  change (#B : ℝ) ≤ T / 10
  have ht₀ : 0 ≤ T := mul_nonneg (by positivity) (rho_bounds (odd_small m)).1.le
  have hh₁ := pow_le_pow_left₀ (by positivity) h₁ 2
  apply le_of_mul_le_mul_right _ hp
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hh₁, h₄, mul_nonneg (sq_nonneg (#X : ℝ)) (sq_nonneg T)]

theorem sparse_good {r k d : ℕ} (f : ℕ → ℕ) {X Y : Finset ℕ} (hk : h ≤ 3 * k)
    (ht : before (r + k) ≤ N) (hd : 1 ≤ d) (hd' : d ≤ 2)
    (hX : X ⊆ Icc 1 N) (hx : margin m * h ≤ (#X : ℝ))
    (hY : Y ⊆ Icc 1 N) (hy : margin m * h ≤ (#Y : ℝ)) :
    100 * (h : ℝ) ≤ m * (#(good r k d f X Y) : ℝ) := by
  let R := sift (smallP m) r k d
  let B (Z : Finset ℕ) := R.filter fun j ↦ ¬ready (2 * j + d) (f j) Z
  have hi : R ⊆ good r k d f X Y ∪ (B X ∪ B Y) := by
    intro j hj
    have h₀ := (mem_filter.mp hj).1
    simp only [mem_union, good, B, mem_filter]
    exact Classical.byCases
      (fun hx' ↦ Classical.byCases (fun hy' ↦ Or.inl ⟨h₀, hx', hy'⟩)
        (fun hy' ↦ Or.inr (Or.inr ⟨hj, hy'⟩)))
      (fun hx' ↦ Or.inr (Or.inl ⟨hj, hx'⟩))
  have hc : (#R : ℝ) ≤ #(good r k d f X Y) + ((#(B X) : ℝ) + #(B Y)) := by
    exact_mod_cast ((card_le_card hi).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)))
  have h₁ := sparse_bad w (f := f) hk ht hd hd' hX hx
  have h₂ := sparse_bad w (f := f) hk ht hd hd' hY hy
  have h₃ := (abs_le.mp (sift_count (odd_small m) r k d)).1
  have h₄ : (2 : ℝ)^#(smallP m) ≤ 2^m := pow_le_pow_right₀ (by norm_num) (card_small m)
  let T := (k : ℝ) * rho (smallP m)
  have h₅ : 10 * (2 : ℝ)^m ≤ T := by
    have he := w.far hk (odd_small m) (fun _ hp ↦ (mem_small.mp hp).1)
    apply le_trans _ he
    have h₆ : (10 : ℝ) ≤ (m : ℝ)^6 :=
      (show (10 : ℝ) ≤ m by linarith [w.mlarge]).trans
        (le_self_pow₀ (by linarith [w.mlarge]) (by decide))
    exact mul_le_mul h₆ (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
      (by positivity) (by positivity)
  have h₆ : T / 2 ≤ (#(good r k d f X Y) : ℝ) := by
    unfold B R at hc
    unfold T at *
    linarith
  have h₇ := rho_lower (odd_small m) (show 1000000 ≤ m by have := w.large; omega)
    (fun _ hp ↦ (mem_small.mp hp).1)
  have h₈ : (h : ℝ) ≤ 3 * k := by exact_mod_cast hk
  unfold T at h₆
  nlinarith only [mul_le_mul_of_nonneg_left h₆ w.mp'.le, h₈,
    mul_le_mul_of_nonneg_right h₇ (show (0 : ℝ) ≤ k by positivity), w.hp]

end

end Seq333111

/-! ## Counting viable candidates in a single parity class -/

open Finset

namespace Seq333111

noncomputable section

theorem card_lane (y l e : ℕ) : #(lane y l e) ≤ l := by
  apply le_trans _ (card_range l).le
  apply card_le_card_of_injOn (fun x ↦ (y - x) / 2)
  · intro x hx
    have := mem_Ioc.mp (mem_filter.mp hx).1
    exact mem_range.mpr (by dsimp; omega)
  · intro x hx z hz he
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨hz, hz'⟩ := mem_filter.mp hz
    have := mem_Ioc.mp hx
    have := mem_Ioc.mp hz
    dsimp at he
    omega

theorem lane_candidates {y l e : ℕ} (hy : 2 * l ≤ y) (he : e < 2) {q : ℕ}
    (hq : 0 < q) (s : ℕ) :
    ∃ Z, Z ⊆ lane y l e ∧ (∀ z ∈ Z, oddOK q s z) ∧
      (l : ℝ) * rho (factors q) - 2 ^ #(factors q) ≤ (#Z : ℝ) := by
  let b := y - 2 * l + 1 + (y + e + 1) % 2
  let R := sift (factors q) 0 l (s + b)
  let Z := R.image fun j ↦ 2 * j + b
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have := mem_rows.mp (mem_filter.mp hj).1
    unfold b
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega), by omega⟩
  · intro z hz p hp h₂ hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    rw [show s + (2 * j + b) = 2 * j + (s + b) by omega]
    exact (mem_filter.mp hj).2 p ((mem_factors hq).mpr ⟨hp,h₂,hd⟩)
  · have hcard : #Z = #R := by
      apply card_image_iff.mpr
      intro i hi j hj he
      dsimp at he
      omega
    rw [hcard]
    unfold R
    linarith [(abs_le.mp (sift_count (odd_factors q) 0 l (s + b))).1]

theorem dense_ready {y l e : ℕ} {X : Finset ℕ} (hl : 0 < l)
    (hy : 2 * l ≤ y) (he : e < 2) (hx : X ⊆ lane y l e)
    {q : ℕ} (hq : 0 < q) (s : ℕ)
    (hd : (l : ℝ) * (1 - mass X l) + 2 ^ #(factors q) < (l : ℝ) * rho (factors q)) :
    ready q s X := by
  obtain ⟨Z,hZ,hgood,hc⟩ := lane_candidates hy he hq s
  by_contra hn
  have hdis : Disjoint X Z := by
    rw [disjoint_left]
    exact fun x hx hz ↦ hn ⟨x,hx,hgood x hz⟩
  have h₁ := (card_le_card (union_subset hx hZ)).trans (card_lane ..)
  rw [card_union_of_disjoint hdis] at h₁
  have h₂ : (#X : ℝ) + #Z ≤ l := by exact_mod_cast h₁
  unfold mass at hd
  rw [mul_sub, mul_div_cancel₀ _ (by positivity : (l : ℝ) ≠ 0)] at hd
  linarith

theorem rho_deviation {P : Finset ℕ} (hp : OddPrimes P) :
    1 - rho P ≤ ∑ p ∈ P, 1 / (p : ℝ) := by
  induction P using Finset.induction_on with
  | empty => simp [rho]
  | @insert p Q hn ih =>
    have hh := hp.subset (subset_insert p Q)
    have h₁ := (rho_bounds hh).2
    have h₂ := ih hh
    have h₃ : 0 ≤ 1 / (p : ℝ) := by positivity
    rw [rho, prod_insert hn, sum_insert hn]
    unfold rho at *
    nlinarith [mul_le_mul_of_nonneg_left h₁ h₃]

theorem rho_split (q m : ℕ) :
    rho (factors q) = rho (factors q ∩ smallP m) * rho (factors q \ smallP m) := by
  unfold rho
  have hh : Disjoint (factors q ∩ smallP m) (factors q \ smallP m) := by
    rw [disjoint_left]
    intro p h₁ h₂
    exact (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).2
  rw [← prod_union hh, union_comm, sdiff_union_inter]

variable {N h l m : ℕ} (w : Scale N h l m)

include w

theorem rho_trunc {q : ℕ} (hq : 0 < q) (hq' : q ≤ N + 1) :
    (999 / 1000 : ℝ) * rho (factors q ∩ smallP m) ≤ rho (factors q) := by
  let P := factors q \ smallP m
  have hp : OddPrimes P := (odd_factors q).subset sdiff_subset
  have hb : ∀ p ∈ P, m < p ∧ p ∣ q := by
    intro p h
    obtain ⟨h,hn⟩ := mem_sdiff.mp h
    obtain ⟨hp,h₂,hd⟩ := (mem_factors hq).mp h
    exact ⟨lt_of_not_ge fun h ↦ hn (mem_small.mpr ⟨h,hp,h₂⟩), hd⟩
  have hc : 1000000 * (#P : ℝ) ≤ m := by exact_mod_cast w.factors_le q hq hq' P hp hb
  have hm := w.mp'
  have hs : ∑ p ∈ P, 1 / (p : ℝ) ≤ 1 / 1000 := by
    apply le_trans (b := ∑ _ ∈ P, 1 / (m : ℝ))
    · exact sum_le_sum fun p h ↦ one_div_le_one_div_of_le hm
        (by exact_mod_cast (hb p h).1.le)
    · rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hm]
      linarith
  have hr := rho_deviation hp
  have ht := (rho_bounds ((odd_factors q).subset (inter_subset_left (s₂ := smallP m)))).1
  rw [rho_split q m, mul_comm]
  exact mul_le_mul_of_nonneg_left (show 999 / 1000 ≤ rho P by linarith) ht.le

theorem rho_floor {q : ℕ} (hq : 0 < q) (hq' : q ≤ N + 1) :
    (500 : ℝ) ≤ m * rho (factors q) := by
  have hp : OddPrimes (factors q ∩ smallP m) := (odd_factors q).subset inter_subset_left
  have h₁ := rho_lower hp (show 1000000 ≤ m by have := w.large; omega)
    (fun _ hp ↦ (mem_small.mp (mem_inter.mp hp).2).1)
  nlinarith only [h₁, mul_le_mul_of_nonneg_left (rho_trunc w hq hq') w.mp'.le]

theorem scale_error {q : ℕ} (hq : 0 < q) (hq' : q ≤ N + 1) :
    (2 : ℝ) ^ #(factors q) < margin m * l := by
  have hm := w.mp'
  have h₀ := w.factor_card hq hq'
  have he : (2 : ℝ) ^ #(factors q) ≤ ((2 : ℝ)^m)^2 := by
    rw [← pow_mul, mul_comm m]
    exact pow_le_pow_right₀ (by norm_num) h₀
  have h₁ : (1000000 : ℝ) * m < (m : ℝ)^10 := by
    have h₃ : (1000000 : ℝ) < (m : ℝ)^9 :=
      (show (1000000 : ℝ) < m by linarith [w.mlarge]).trans_le
        (le_self_pow₀ (by linarith [w.mlarge]) (by decide))
    nlinarith only [mul_lt_mul_of_pos_right h₃ hm]
  apply lt_of_le_of_lt he
  unfold margin
  rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity), mul_comm]
  exact (mul_lt_mul_of_pos_right h₁ (by positivity)).trans_le
    (w.thinpow₂.trans (by exact_mod_cast w.hl))

theorem full_ready {y e q : ℕ} {X : Finset ℕ} (hy : 2 * l ≤ y) (he : e < 2)
    (hx : X ⊆ lane y l e) (hd : 1 - 100 * margin m ≤ mass X l)
    (hq : 0 < q) (hq' : q ≤ N + 1) (s : ℕ) : ready q s X := by
  have hl := w.lp
  have h₁ : 101 * margin m ≤ rho (factors q) := by
    apply le_of_mul_le_mul_left _ w.mp'
    linarith [w.epseq, rho_floor w hq hq']
  apply dense_ready (by exact_mod_cast hl) hy he hx hq s
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hl.le,
    mul_le_mul_of_nonneg_left hd hl.le, scale_error w hq hq']

end

end Seq333111

/-! ## Bounds for two sums of reciprocal prime products -/

open Finset

namespace Seq333111

noncomputable section

def wt (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

theorem sum_tail₂ {P : Finset ℕ} (hp : OddPrimes P) {k : ℕ} (hk : 2 ≤ k)
    (hb : ∀ p ∈ P, k < p) : ∑ p ∈ P, wt p / p ≤ 1 / (2 * ((k : ℝ) - 1)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  induction P using Finset.induction_on_min generalizing k with
  | empty =>
    rw [sum_empty]
    exact div_nonneg (by norm_num) (by linarith)
  | insert p Q hlt ih =>
    have hs : Q ⊆ insert p Q := subset_insert _ _
    have hp' := hp.three (mem_insert_self p Q)
    have hn : p ∉ Q := fun h ↦ (hlt p h).false
    have h₁ := ih (hp.subset hs) (k := p + 1) (by omega) (by
      intro q hq
      have hq' := hlt q hq
      have ho := Nat.odd_iff.mp ((hp p (mem_insert_self p Q)).1.odd_of_ne_two (by omega))
      have ho' := Nat.odd_iff.mp ((hp q (hs hq)).1.odd_of_ne_two (hp q (hs hq)).2)
      omega) (by exact_mod_cast (show 2 ≤ p + 1 by omega))
    have h₂ : (k : ℝ) + 1 ≤ p := by exact_mod_cast hb p (mem_insert_self p Q)
    have h₃ : wt p / p ≤ 1 / (2 * ((k : ℝ) - 1)) - 1 / (2 * (p : ℝ)) := by
      have h₅ : (0 : ℝ) < p := by linarith
      have h₆ : (1 : ℝ) / (2 * (p - 2) : ℝ) ≤ 1 / (2 * (k - 1) : ℝ) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      apply le_trans _ (sub_le_sub h₆ (le_refl _))
      have : (0 : ℝ) < p - 1 := by linarith
      have : (0 : ℝ) < p - 2 := by linarith
      unfold wt
      field_simp
      nlinarith
    rw [sum_insert hn]
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h₁
    linarith

theorem small_class {p : ℕ} (hp : Nat.Prime p) (hn : p ≠ 2) (hb : p ≤ 11) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
  interval_cases p <;> norm_num at *

theorem inv_upper {P : Finset ℕ} (hp : OddPrimes P) :
    ∑ p ∈ P, wt p / p ≤ 3 / 10 := by
  let Q := P.filter fun p ↦ 11 < p
  have hs : Q ⊆ P := filter_subset _ _
  have he : P \ Q ⊆ ({3, 5, 7, 11} : Finset ℕ) := by
    intro p h
    obtain ⟨hm,hn⟩ := mem_sdiff.mp h
    have hl : p ≤ 11 := le_of_not_gt fun h ↦ hn (mem_filter.mpr ⟨hm,h⟩)
    simpa using small_class (hp p hm).1 (hp p hm).2 hl
  have ha : (∑ p ∈ P \ Q, wt p / p) ≤
      ∑ p ∈ ({3, 5, 7, 11} : Finset ℕ), wt p / p := by
    apply sum_le_sum_of_subset_of_nonneg he
    intro p h _
    simp at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num [wt]
  have hb := sum_tail₂ (hp.subset hs) (k := 11) (by decide)
    (fun _ h ↦ (mem_filter.mp h).2)
  rw [← sum_sdiff hs]
  norm_num [wt] at ha hb ⊢
  linarith

theorem square_tail_three {P : Finset ℕ} (hp : OddPrimes P) (ht : ∀ p ∈ P, 3 < p) :
    ∑ p ∈ P, 1 / (p : ℝ)^2 ≤ 1145 / 10000 := by
  let Q := P.filter fun p ↦ 11 < p
  have hs : Q ⊆ P := filter_subset _ _
  have he : P \ Q ⊆ ({5, 7, 11} : Finset ℕ) := by
    intro p h
    obtain ⟨hm,hn⟩ := mem_sdiff.mp h
    have hl : p ≤ 11 := le_of_not_gt fun h ↦ hn (mem_filter.mpr ⟨hm,h⟩)
    have h₁ := small_class (hp p hm).1 (hp p hm).2 hl
    have h₂ := ht p hm
    simp
    omega
  have ha : (∑ p ∈ P \ Q, 1 / (p : ℝ)^2) ≤
      ∑ p ∈ ({5, 7, 11} : Finset ℕ), 1 / (p : ℝ)^2 :=
    sum_le_sum_of_subset_of_nonneg he fun _ _ _ ↦ by positivity
  have hb := sum_tail (hp.subset hs) (k := 11) (by decide)
    (fun _ h ↦ (mem_filter.mp h).2)
  rw [← sum_sdiff hs]
  norm_num at ha hb ⊢
  linarith

theorem prod_inv_bound {P : Finset ℕ} (hp : OddPrimes P) :
    ∏ p ∈ P, (1 + wt p / p) ≤ 10 / 7 := by
  have hn (p : ℕ) (h : p ∈ P) : 0 ≤ wt p / p := by
    have h₀ : (3 : ℝ) ≤ p := by exact_mod_cast hp.three h
    exact div_nonneg (div_nonneg (by norm_num) (by linarith)) (by positivity)
  have aux : (1 - ∑ p ∈ P, wt p / p) * ∏ p ∈ P, (1 + wt p / p) ≤ 1 := by
    induction P using Finset.induction_on with
    | empty => simp
    | @insert p Q h ih =>
      have hs : Q ⊆ insert p Q := subset_insert p Q
      have hu := ih (hp.subset hs) (fun q hq ↦ hn q (hs hq))
      rw [sum_insert h, prod_insert h, ← mul_assoc]
      apply le_trans _ hu
      apply mul_le_mul_of_nonneg_right
      · have ha := hn p (mem_insert_self p Q)
        have hb : 0 ≤ ∑ q ∈ Q, wt q / q := sum_nonneg fun q hq ↦ hn q (hs hq)
        nlinarith
      · exact prod_nonneg fun q hq ↦ add_nonneg zero_le_one (hn q (hs hq))
  have hu := inv_upper hp
  have hl := prod_nonneg (s := P) (fun p h ↦ add_nonneg zero_le_one (hn p h))
  nlinarith

end

end Seq333111

/-! ## The mean of the reciprocal density controls the high-density regime -/

open Finset

namespace Seq333111

noncomputable section

def cost (m q : ℕ) := 1 / rho (factors q ∩ smallP m)
def qual (m r h d : ℕ) (u : ℝ) :=
  (rows r h).filter fun j ↦ 1 - u + margin m < rho (factors (2 * j + d))

theorem cost_prod (m q : ℕ) (hq : 0 < q) : cost m q =
    ∏ p ∈ smallP m, (1 + if p ∣ q then wt p else 0) := by
  unfold cost rho
  rw [one_div, ← prod_inv_distrib]
  have h : factors q ∩ smallP m = (smallP m).filter (· ∣ q) := by
    ext p
    simp only [mem_inter, mem_filter, mem_factors hq, mem_small]
    tauto
  rw [h, prod_filter]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast (odd_small m).three hp
  have h₁ : (0 : ℝ) < p := by linarith
  have h₂ : (0 : ℝ) < p - 1 := by linarith
  split_ifs
  · unfold wt
    field_simp
    ring
  · simp

theorem cost_one (m q : ℕ) : 1 ≤ cost m q := by
  have hr := rho_bounds ((odd_factors q).subset (inter_subset_left (s₂ := smallP m)))
  exact (one_le_div hr.1).mpr hr.2

variable {N h l m : ℕ} (w : Scale N h l m)

include w

theorem cost_mean {r d : ℕ} (hd : 1 ≤ d) :
    (∑ j ∈ rows r h, (cost m (2 * j + d) - 1)) ≤ (44 / 100 : ℝ) * h := by
  have h₀ : ∀ p ∈ smallP m, |wt p| ≤ 1 := by
    intro p hp
    have h₁ : (3 : ℝ) ≤ p := by exact_mod_cast (odd_small m).three hp
    unfold wt
    rw [abs_of_pos (by exact div_pos (by norm_num) (by linarith))]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hs := (abs_le.mp (sieve_weight (odd_small m) wt h₀ r h d)).2
  have hp := prod_inv_bound (odd_small m)
  have he : (2 : ℝ)^#(smallP m) ≤ 2^m := pow_le_pow_right₀ (by norm_num) (card_small m)
  have hh : 1000 * (2 : ℝ)^m ≤ h := by
    apply le_trans _ w.thinpow
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans (show (1000 : ℝ) ≤ m by linarith [w.mlarge])
      (le_self_pow₀ (by linarith [w.mlarge]) (by decide))
  have heq (j : ℕ) := cost_prod m (2 * j + d) (by omega)
  simp_rw [heq, sum_sub_distrib, sum_const, card_rows,
    nsmul_eq_mul, mul_one]
  nlinarith only [hs, he, hh, mul_le_mul_of_nonneg_left hp w.hp.le, w.hp]

theorem qual_high {r d : ℕ} {u : ℝ} (ht : before (r + h) ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ 2) (h₁ : 1 / 2 ≤ u) (h₂ : u ≤ 1 - 100 * margin m) :
    (u + 2 * margin m) * h ≤ (#(qual m r h d u) : ℝ) := by
  let Q := qual m r h d u
  let D := rows r h \ Q
  let E := margin m
  have hp := w.eps
  have hs := w.tiny
  have ht' : 0 < 1 - u + E := by unfold E; linarith
  have hh₁ : (#D : ℝ) * (49 / 100) ≤
      (∑ j ∈ D, (cost m (2 * j + d) - 1)) * (1 - u + E) := by
    rw [← nsmul_eq_mul, ← sum_const, sum_mul]
    apply sum_le_sum
    intro j hj
    obtain ⟨hj, hn⟩ := mem_sdiff.mp hj
    have hq' : 2 * j + d ≤ N + 1 := by rw [mem_rows] at hj; unfold before at ht; omega
    have hq : 0 < 2 * j + d := by omega
    have he : rho (factors (2 * j + d)) ≤ 1 - u + E :=
      le_of_not_gt fun h ↦ hn (mem_filter.mpr ⟨hj,h⟩)
    have hb := (rho_trunc w hq hq').trans he
    have hc := (rho_bounds ((odd_factors (2 * j + d)).subset
      (inter_subset_left (s₂ := smallP m)))).1
    have hw : 999 / 1000 ≤ cost m (2 * j + d) * (1 - u + E) := by
      rw [cost, one_div, inv_mul_eq_div, le_div_iff₀ hc]
      exact hb
    unfold E at *
    linarith
  have hh₂ : (∑ j ∈ D, (cost m (2*j+d) - 1)) ≤ 44 / 100 * (h : ℝ) := by
    apply le_trans _ (cost_mean w (r := r) hd)
    exact sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := rows r h) (t := Q))
      fun j _ _ ↦ sub_nonneg.mpr (cost_one ..)
  have h₃ : (#D : ℝ) + #Q = h := by
    exact_mod_cast ((card_sdiff_add_card_eq_card
      (show Q ⊆ rows r h from filter_subset _ _)).trans (card_rows r h))
  have hu : 44 / 100 * (1 - u + E) ≤ 49 / 100 * (1 - (u + 2 * E)) := by
    unfold E
    linarith
  change (u + 2 * E) * h ≤ (#Q : ℝ)
  linarith only [hh₁, mul_le_mul_of_nonneg_right hh₂ ht'.le, h₃,
    mul_le_mul_of_nonneg_right hu w.hp.le]

end

end Seq333111

/-! ## Counting blocked rows after removing small odd divisors -/

open Finset
namespace Seq333111

noncomputable section

def middleP (m k : ℕ) := (smallP (m^3)).filter (k < ·)
def pressure (P : Finset ℕ) (q : ℕ) := ∑ p ∈ P with p ∣ q, (1 : ℝ) / p

theorem mid_odd (m k : ℕ) : OddPrimes (middleP m k) :=
  (odd_small _).subset (filter_subset _ _)

theorem pressure_nonneg (P : Finset ℕ) (q : ℕ) : 0 ≤ pressure P q :=
  sum_nonneg fun _ _ ↦ by positivity

theorem mid_pressure {m k : ℕ} (r h d : ℕ) :
    (∑ j ∈ sift (smallP k) r h d, pressure (middleP m k) (2 * j + d)) ≤
      (h * rho (smallP k)) * (∑ p ∈ middleP m k, (1 : ℝ) / (p : ℝ)^2) +
      (m : ℝ)^3 * (3 * (2 : ℝ)^k) := by
  unfold pressure
  rw [← rowDiv_swap (middleP m k) _ _ (fun p ↦ 1 / (p : ℝ)), mul_sum]
  let P := middleP m k
  let R := sift (smallP k) r h d
  apply le_trans (b := ∑ p ∈ P,
    ((h * rho (smallP k)) * (1 / (p : ℝ)^2) + 3 * (2 : ℝ)^k))
  · apply sum_le_sum
    intro p hp
    obtain ⟨hp',hn⟩ := mid_odd _ _ p hp
    have hnot : p ∉ smallP k :=
      fun h ↦ (mem_filter.mp hp).2.not_ge (mem_small.mp h).1
    have h₁ := sift_dvd (odd_small k) hp' hn hnot r h d
    have h₂ : (2 : ℝ)^#(smallP k) ≤ 2^k := pow_le_pow_right₀ (by norm_num) (card_small k)
    have h₃ : (1 : ℝ) / p ≤ 1 :=
      (div_le_one (by exact_mod_cast hp'.pos)).mpr (by exact_mod_cast hp'.pos)
    apply (mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ 1 / p)).trans
    rw [mul_add, show 1 / (p : ℝ) * (h * rho (smallP k) / p) =
      (h * rho (smallP k)) * (1 / (p : ℝ)^2) by ring]
    apply add_le_add le_rfl
    exact (mul_le_of_le_one_left (by positivity) h₃).trans (by gcongr)
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    have h₁ : #P ≤ m^3 :=
      (card_le_card (filter_subset _ _)).trans (card_small (m^3))
    have h₂ : (#P : ℝ) ≤ (m : ℝ)^3 := by exact_mod_cast h₁
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h₂ (by positivity))

variable {N h l m : ℕ} (w : Scale N h l m)

include w

theorem pressure_cover {k q : ℕ} (hq : 0 < q) (hb : q ≤ N + 1)
    (hs : ∀ p ∈ smallP k, ¬p ∣ q) :
    1 - rho (factors q) ≤ pressure (middleP m k) q + 2 / (m : ℝ)^2 := by
  let D := (factors q).filter (m^3 < ·)
  have hm := w.mp'
  have h₀ : ∑ p ∈ D, (1 : ℝ) / p ≤ 2 / (m : ℝ)^2 := by
    apply le_trans (b := ∑ _ ∈ D, 1 / (m : ℝ)^3)
    · exact sum_le_sum fun p hp ↦ one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (mem_filter.mp hp).2.le)
    · rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      have hh : #D ≤ 2 * m :=
        (card_le_card (filter_subset _ _)).trans (w.factor_card hq hb)
      have he : (#D : ℝ) ≤ 2 * m := by exact_mod_cast hh
      exact (div_le_div_of_nonneg_right he (by positivity)).trans_eq (by field_simp)
  have h₁ : factors q \ D ⊆ (middleP m k).filter (· ∣ q) := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    obtain ⟨h₁,h₂,hd⟩ := (mem_factors hq).mp hp
    have h₃ : p ≤ m^3 := le_of_not_gt fun h ↦ hn (mem_filter.mpr ⟨hp,h⟩)
    have h₄ : k < p := lt_of_not_ge fun h ↦ hs p (mem_small.mpr ⟨h,h₁,h₂⟩) hd
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_small.mpr ⟨h₃,h₁,h₂⟩,h₄⟩, hd⟩
  apply le_trans (rho_deviation (odd_factors q))
  rw [← sum_sdiff (show D ⊆ factors q from filter_subset _ _)]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg h₁ fun _ _ _ ↦ by positivity) h₀

theorem qual_pressure {r d k : ℕ} {u : ℝ} (ht : before (r + h) ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ 2) (hk : k ≤ m) (hu : 4 ≤ u * m) :
    (h * rho (smallP k)) *
      ((999 / 1000) * u - ∑ p ∈ middleP m k, (1 : ℝ) / (p : ℝ)^2) ≤
      u * (#(qual m r h d u) : ℝ) := by
  let Q := qual m r h d u
  let R := sift (smallP k) r h d
  let T := (h : ℝ) * rho (smallP k)
  let a := (9999 / 10000) * u
  let A := ∑ p ∈ middleP m k, (1 : ℝ) / (p : ℝ)^2
  let J := (2 : ℝ)^m
  have hm := w.mp'
  have hu' : 0 < u := pos_of_mul_pos_left (by linarith : 0 < u * m) hm.le
  have htp : 0 < T := mul_pos w.hp (rho_bounds (odd_small _)).1
  have he : margin m + 2 / (m : ℝ)^2 ≤ u / 10000 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm)
    have h₁ : margin m * (m : ℝ)^2 = m / 1000000 := by
      nlinarith only [congrArg (· * (m : ℝ)) w.epseq]
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    nlinarith only [h₁, w.mlarge, mul_le_mul_of_nonneg_right hu hm.le]
  have hb : (#(R \ Q) : ℝ) * a ≤ ∑ j ∈ R, pressure (middleP m k) (2 * j + d) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := R) (t := Q))
      (fun _ _ _ ↦ pressure_nonneg _ _))
    apply sum_le_sum
    intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    obtain ⟨hj,hc⟩ := mem_filter.mp hj
    have hn' : rho (factors (2 * j + d)) ≤ 1 - u + margin m :=
      le_of_not_gt fun h ↦ hn (mem_filter.mpr ⟨hj,h⟩)
    have hq : 2 * j + d ≤ N + 1 := by rw [mem_rows] at hj; unfold before at ht; omega
    unfold a
    linarith [pressure_cover w (q := 2 * j + d) (by omega) hq hc]
  have hm₁ : (m : ℝ)^6 * J ≤ T := by
    have h₁ := w.far (k := h) (by omega) (odd_small k)
      (fun p hp ↦ (mem_small.mp hp).1.trans hk)
    exact le_trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (show 1 ≤ J from one_le_pow₀ (by norm_num)) (by decide))
      (by positivity)) h₁
  have hJ : 10000 * J ≤ T := by
    have h₀ : (10000 : ℝ) ≤ (m : ℝ)^6 :=
      (show (10000 : ℝ) ≤ m by linarith [w.mlarge]).trans
        (le_self_pow₀ (by linarith [w.mlarge]) (by decide))
    exact le_trans (mul_le_mul_of_nonneg_right h₀ (by unfold J; positivity)) hm₁
  have hE : (m : ℝ)^3 * (3 * J) ≤ u * T / 10000 := by
    have h₀ : (30000 : ℝ) ≤ (m : ℝ)^2 := by nlinarith [w.mlarge]
    have h₁ := mul_le_mul_of_nonneg_right h₀
      (show 0 ≤ (m : ℝ)^4 * J by unfold J; positivity)
    apply le_of_mul_le_mul_right _ hm
    nlinarith only [h₁, hm₁, mul_le_mul_of_nonneg_right hu htp.le, htp]
  have hk₁ : (2 : ℝ)^k ≤ J := pow_le_pow_right₀ (by norm_num) hk
  have hk₂ : (2 : ℝ)^#(smallP k) ≤ J :=
    (pow_le_pow_right₀ (by norm_num) (card_small k)).trans hk₁
  have hr : T - J ≤ (#R : ℝ) := by
    unfold R T
    linarith [(abs_le.mp (sift_count (odd_small k) r h d)).1]
  have hcnt : (#R : ℝ) ≤ #(R \ Q) + (#Q : ℝ) := by
    exact_mod_cast (show #R ≤ #(R \ Q) + #Q by
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left)
  have ha : 0 ≤ a := by unfold a; positivity
  have hud : a ≤ u := by unfold a; linarith
  have h₁ : (T - J) * a ≤ T * A + u * T / 10000 + (#Q : ℝ) * u := by
    apply le_trans (mul_le_mul_of_nonneg_right (hr.trans hcnt) ha)
    rw [add_mul]
    apply add_le_add _ (mul_le_mul_of_nonneg_left hud (by positivity))
    apply le_trans hb
    apply le_trans (mid_pressure (m := m) (k := k) r h d)
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hk₁ (by norm_num : (0 : ℝ) ≤ 3))
      (by positivity : 0 ≤ (m : ℝ)^3)).trans hE)
  change T * (999 / 1000 * u - A) ≤ u * (#Q : ℝ)
  unfold a at h₁
  nlinarith only [h₁, mul_le_mul_of_nonneg_right hJ hu'.le, mul_pos hu' htp]

end

end Seq333111

/-! ## Verification of all selection bounds -/

open Finset

namespace Seq333111

noncomputable section
open scoped Classical

theorem rho_three : rho (smallP 3) = 2 / 3 := by
  have h : smallP 3 = {3} := by
    ext p
    rw [mem_small, mem_singleton]
    constructor
    · rintro ⟨hp,hp',hn⟩
      have := hp'.two_le
      omega
    · rintro rfl
      norm_num
  rw [h]
  norm_num [rho]

variable {N h l m : ℕ} (w : Scale N h l m)

include w

theorem qual_mid {r d : ℕ} {u : ℝ} (ht : before (r + h) ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ 2) (h₁ : 1 / 5 ≤ u) (h₂ : u ≤ 1 / 2) :
    (u + 2 * margin m) * h ≤ (#(qual m r h d u) : ℝ) := by
  have hq := qual_pressure w ht hd hd' (k := 3) (by have := w.large; omega)
    (u := u) (by nlinarith [w.mlarge])
  rw [rho_three] at hq
  have hr := square_tail_three (mid_odd m 3) (fun _ hp ↦ (mem_filter.mp hp).2)
  have hs : u * (u + 2 * margin m) ≤
      2 / 3 * (999 / 1000 * u - ∑ p ∈ middleP m 3, (1 : ℝ) / p^2) := by
    nlinarith [w.tiny, w.eps]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < u)
  nlinarith only [hq, mul_le_mul_of_nonneg_right hs w.hp.le]

theorem qual_low {r d : ℕ} {u : ℝ} (ht : before (r + h) ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ 2) (h₁ : 4 ≤ u * m) (h₂ : u ≤ 1 / 5) :
    (u + 2 * margin m) * h ≤ (#(qual m r h d u) : ℝ) := by
  have hu : 0 < u := pos_of_mul_pos_left (by linarith : 0 < u * m) w.mp'.le
  let k := ⌈2 / u⌉₊
  have hk₀ : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk₁ : (2 : ℝ) ≤ k * u := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  have hk₂ : (k : ℝ) * u < 2 + u := by
    have h₃ : (k : ℝ) < 2 / u + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₄ := mul_lt_mul_of_pos_right h₃ hu
    rwa [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at h₄
  have hk : k ≤ m := by
    have h₃ : (k : ℝ) ≤ m := le_of_mul_le_mul_right (by linarith) hu
    exact_mod_cast h₃
  let P := smallP k
  have hr := rho_square (odd_small k) hk₀ (fun _ hp ↦ (mem_small.mp hp).1)
  have hb := (rho_bounds (odd_small k)).1
  have h₃ : (7 / 5 : ℝ) * u ≤ rho P := by
    apply le_of_sq_le_sq _ hb.le
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < k)
    nlinarith only [hr, mul_lt_mul_of_pos_right hk₂ hu, h₂,
      mul_le_mul_of_nonneg_right h₂ hu.le]
  have hε : 100 * margin m ≤ u := by
    apply le_of_mul_le_mul_right _ w.mp'
    linarith [w.epseq]
  have hs := sum_tail (mid_odd m k) hk₀ (fun _ hp ↦ (mem_filter.mp hp).2)
  have hs₁ : 1 / (2 * (k : ℝ)) ≤ u / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp : u * (u + 2 * margin m) ≤
      rho P * (999 / 1000 * u - ∑ p ∈ middleP m k, (1 : ℝ) / p^2) := by
    have hv : 74 / 100 * u ≤ 999 / 1000 * u - ∑ p ∈ middleP m k, (1 : ℝ) / p^2 := by
      linarith
    nlinarith only [mul_le_mul h₃ hv (by positivity) hb.le,
      mul_le_mul_of_nonneg_right hε hu.le, sq_nonneg u]
  have hq := qual_pressure w ht hd hd' hk h₁
  apply le_of_mul_le_mul_left _ hu
  unfold P at hp
  nlinarith only [hq, mul_le_mul_of_nonneg_right hp w.hp.le]

theorem qual_ready {r d e y : ℕ} {X : Finset ℕ} {u : ℝ} (ht : before (r + h) ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ 2) (hy : 2 * l ≤ y) (he : e < 2)
    (hx : X ⊆ lane y l e) (hu : u ≤ mass X l) {j : ℕ} (hj : j ∈ qual m r h d u) (s : ℕ) :
    ready (2 * j + d) s X := by
  obtain ⟨hj, hv⟩ := mem_filter.mp hj
  have hq : 0 < 2 * j + d := by omega
  have hq' : 2 * j + d ≤ N + 1 := by rw [mem_rows] at hj; unfold before at ht; omega
  apply dense_ready (by exact_mod_cast w.lp) hy he hx hq s
  nlinarith only [scale_error w hq hq', mul_lt_mul_of_pos_left hv w.lp,
    mul_le_mul_of_nonneg_left hu w.lp.le]

theorem supply : Supply N h l (margin m) := by
  constructor
  · intro r k d f X _ hk _ ht hd hd' hX hx
    have h₁ := sparse_good w f hk ht hd hd' hX hx hX hx
    apply le_of_mul_le_mul_left _ w.mp'
    nlinarith only [h₁, congrArg (· * (h : ℝ)) w.epseq, w.hp]
  · intro y e X q s hy he hX hu hq hq'
    exact full_ready w hy he hX hu hq hq' s
  · intro r d f y e e' X Y u _ ht hd hd' hy' hy he he' hX hY hu hu' hx hy₁
    by_cases hsmall : u * m < 4
    · have hsub {Z : Finset ℕ} {g : ℕ} (hz : Z ⊆ lane y l g) : Z ⊆ Icc 1 N := by
        intro x hm
        have := mem_Ioc.mp (mem_filter.mp (hz hm)).1
        exact mem_Icc.mpr (by omega)
      have hmass {Z : Finset ℕ} (hz : u ≤ mass Z l) : margin m * h ≤ (#Z : ℝ) := by
        exact (mul_le_mul_of_nonneg_left (show (h : ℝ) ≤ l by exact_mod_cast w.hl)
          w.eps.le).trans ((le_div_iff₀ w.lp).mp (hu.trans hz))
      have h₁ := sparse_good w f (by omega : h ≤ 3 * h) ht hd hd'
        (hsub hX) (hmass hx) (hsub hY) (hmass hy₁)
      apply le_of_mul_le_mul_left _ w.mp'
      nlinarith only [h₁, mul_lt_mul_of_pos_right hsmall w.hp,
        congrArg (· * (h : ℝ)) w.epseq, w.hp]
    have hsub : qual m r h d u ⊆ good r h d f X Y := by
      intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).1, qual_ready w ht hd hd' hy he hX hx hj _,
        qual_ready w ht hd hd' hy he' hY hy₁ hj _⟩
    apply le_trans _ (show (#(qual m r h d u) : ℝ) ≤ #(good r h d f X Y) by
      exact_mod_cast card_le_card hsub)
    rcases le_total u (1 / 5) with h₁ | h₁
    · exact qual_low w ht hd hd' (le_of_not_gt hsmall) h₁
    rcases le_total u (1 / 2) with h₂ | h₂
    · exact qual_mid w ht hd hd' h₁ h₂
    · exact qual_high w ht hd hd' h₂ hu'

end

end Seq333111

/-! ## Uniform bounds up to a large finite horizon -/

open Filter Finset OMA.S_oeis_a333111
namespace Seq333111

noncomputable section

structure Sized (m K : ℕ) : Prop where
  big : 100000000 ≤ m
  grow : m^16 ≤ K
  pow : K = 2^m
  cutoff : ∃ a : ℕ, 2^a ≤ m ∧ 101000000 ≤ a

theorem sized_often : ∀ᶠ m in atTop, Sized m (2^m) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 16
    (show (1 : ℝ) < 2 by norm_num)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hcut : ∀ᶠ m : ℕ in atTop, ∃ a : ℕ, 2^a ≤ m ∧ 101000000 ≤ a := by
    let a : ℕ := 101000000
    filter_upwards [eventually_ge_atTop (2^a : ℕ)] with m hm
    exact ⟨a, hm, le_rfl⟩
  filter_upwards [h,hcut,eventually_ge_atTop 100000000] with m hm hc hb
  have hg : (m : ℝ)^16 ≤ 2^m :=
    (div_le_one (by positivity : (0 : ℝ) < 2^m)).mp hm.le
  exact ⟨hb, by exact_mod_cast hg, rfl, hc⟩

namespace Sized

variable {m K : ℕ} (z : Sized m K)
include z

theorem mK : m ≤ K :=
  (Nat.le_self_pow (by decide : 16 ≠ 0) m).trans z.grow

theorem bigK : 100000000 ≤ K := z.big.trans z.mK
theorem Kpos : 0 < K := by have := z.bigK; omega
theorem Kreal : (100000000 : ℝ) ≤ K := by exact_mod_cast z.bigK

theorem prime_cap {n : ℕ} (hn : 0 < n) (hn' : n ≤ K^100 + 1) (P : Finset ℕ)
    (hp : OddPrimes P) (hd : ∀ p ∈ P, m < p ∧ p ∣ n) : 1000000 * #P ≤ m := by
  obtain ⟨a, ha, ha'⟩ := z.cutoff
  have h₁ : (2 : ℕ)^(a * #P) ≤ n := by
    rw [pow_mul, ← prod_const]
    apply le_trans _ (Nat.le_of_dvd hn (prod_primes_dvd (s := P) n
      (fun p h ↦ (hp p h).1.prime) (fun p h ↦ (hd p h).2)))
    exact prod_le_prod' (fun p h ↦ ha.trans (hd p h).1.le)
  have h₂ : K^100 + 1 ≤ (2 : ℕ)^(m * 101) := by
    rw [pow_mul, ← z.pow, pow_succ]
    have hk := z.bigK
    have ht : 0 < K^100 := by have := z.Kpos; positivity
    nlinarith
  have h₃ := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (h₁.trans (hn'.trans h₂))
  have h₄ := Nat.mul_le_mul_right (#P) ha'
  omega

theorem scale : Scale (K^100) (K^8) (K^14) m := by
  refine ⟨z.big, fun _ h h' ↦ z.prime_cap h h', ?_, ?_⟩
  · have h₁ : (m : ℝ)^16 ≤ K := by exact_mod_cast z.grow
    have h₂ : (2 : ℝ)^m = K := by exact_mod_cast z.pow.symm
    rw [h₂, Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity : (0 : ℝ) ≤ K^3)).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith [z.Kreal]) (by decide))
  · exact Nat.pow_le_pow_right z.Kpos (by decide)

theorem margin_width : ((K^8 : ℕ) : ℝ) + ↑(K^14 : ℕ) < margin m * ↑(K^20 : ℕ) := by
  have hk := z.Kreal
  have hh : (m : ℝ) ≤ K := by exact_mod_cast z.mK
  have hm := z.scale.mp'
  unfold margin
  push_cast
  rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
  have h₁ : (K : ℝ)^8 ≤ (K : ℝ)^14 := pow_le_pow_right₀ (by linarith) (by decide)
  have h₂ : (K : ℝ)^16 ≤ (K : ℝ)^20 := pow_le_pow_right₀ (by linarith) (by decide)
  have h₃ : (0 : ℝ) < K := by linarith
  calc
    _ ≤ (K^14 + K^14) * (1000000 * K : ℝ) := by gcongr
    _ < (K : ℝ)^16 := by
      nlinarith only [mul_lt_mul_of_pos_right (show (2000000 : ℝ) < K by linarith)
        (show (0 : ℝ) < K^15 by positivity)]
    _ ≤ _ := h₂

theorem backlog_bound {t : ℕ} (ht : t ≤ K^100) : U t t ≤ K^20 + 1 := by
  have hk := z.bigK
  have hp := z.Kpos
  have hb : 4 * K^14 ≤ K^20 := by
    calc
      _ ≤ K * K^14 := Nat.mul_le_mul_right _ (by omega)
      _ = K^15 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
  have hb' : 4 * K^8 ≤ K^20 :=
    (Nat.mul_le_mul_left _ z.scale.hl).trans hb
  have hh : 6 ≤ K^8 := le_trans (show 6 ≤ K by omega)
    (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  exact backlog (supply z.scale) (by positivity) hh (by positivity) hb' hb
    z.margin_width z.scale.eps z.scale.tiny ht

theorem wide {q : ℕ} (hq : 0 < q) (hq' : q ≤ K^100 + 1) :
    ↑(K^20 + 1 : ℕ) < ((K^50 : ℕ) : ℝ) * rho (factors q) - 2 ^ #(factors q) := by
  have h₁ := rho_floor z.scale hq hq'
  have h₂ := z.Kreal
  have h₃ : (m : ℝ) ≤ K := by exact_mod_cast z.mK
  have h₄ : (500 : ℝ) ≤ K * rho (factors q) := h₁.trans
    (mul_le_mul_of_nonneg_right h₃ (rho_bounds (odd_factors q)).1.le)
  have h₅ : (2 : ℝ)^#(factors q) ≤ (K : ℝ)^20 := by
    have he : (K : ℝ) = 2 ^ m := by exact_mod_cast z.pow
    rw [he, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by have := z.scale.factor_card hq hq'; omega)
  push_cast
  have h₆ : (K : ℝ)^20 ≤ (K : ℝ)^49 := pow_le_pow_right₀ (by linarith) (by decide)
  have h₇ : 1 ≤ (K : ℝ)^20 := one_le_pow₀ (by linarith)
  nlinarith only [h₅,h₆,h₇,mul_le_mul_of_nonneg_left h₄
    (show (0 : ℝ) ≤ K^49 by positivity)]

theorem advance {i : ℕ} (hi : i ≤ K^100) : a i ≤ i + 2 * K^50 := by
  cases i with
  | zero => simp [a,terms]
  | succ i =>
    let e := 1 - total i % 2
    obtain ⟨Z,hs,ho,hc⟩ := lane_candidates (show 2 * K^50 ≤ i + 2 * K^50 by omega)
      (show e < 2 by unfold e; omega) (q := i + 2) (by omega) (total i)
    have hz : K^20 + 1 < #Z := by
      exact_mod_cast ((z.wide (q := i + 2) (by omega) (by omega)).trans_le hc)
    have hi' := z.backlog_bound (show i ≤ K^100 by omega)
    have hh : #(used i \ Icc 1 i) < #Z := by have := holes_diff i i; omega
    obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card hh
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (hs hx)
    obtain ⟨h₃,h₄⟩ := mem_Ioc.mp h₁
    have hu : x ∉ used i := fun h ↦ hx' (mem_sdiff.mpr
      ⟨h, fun hh ↦ by have := (mem_Icc.mp hh).2; omega⟩)
    have hcp := coprime_of_oddOK (ho x hx) (by unfold e at h₂; omega)
    exact (least (by omega) hu hcp).trans (by omega)

end Sized

end

end Seq333111

/-! ## A short interval containing many primes in an arithmetic progression -/

open Finset Filter ArithmeticFunction ArithmeticFunction.vonMangoldt

namespace Seq333111

noncomputable section

structure Cluster (K D : ℕ) (C : Finset ℕ) : Prop where
  size : 4 * K^20 < #C
  prime : ∀ p ∈ C, Nat.Prime p
  residue : ∀ p ∈ C, D ∣ p - 1
  lo : ∀ p ∈ C, K^90 ≤ p
  hi : ∀ p ∈ C, p < K^100
  near : ∀ p ∈ C, ∀ q ∈ C, p ≤ q + K^50

def layer (i : ℕ) := (2^i : ℕ)^100

theorem geom_summable (f : ℕ → ℝ) (hpos : ∀ n, 0 ≤ f n)
    (h : ∀ᶠ i in atTop, (∑ j ∈ Ico (layer i) (layer (i+1)), f j) ≤
      1 / (2 : ℝ)^(i+1)) : Summable f := by
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 h
  let A (i : ℕ) := ∑ j ∈ range (layer i), f j
  have h₁ (i : ℕ) (hi : i₀ ≤ i) : A i + 1 / (2 : ℝ)^i ≤ A i₀ + 1 / (2 : ℝ)^i₀ := by
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have hle : layer i ≤ layer (i + 1) := by unfold layer; gcongr <;> norm_num
      have h₂ : A i + ∑ j ∈ Ico (layer i) (layer (i+1)), f j = A (i+1) :=
        sum_range_add_sum_Ico f hle
      have h₃ : 1 / (2 : ℝ)^i = 2 * (1 / (2 : ℝ)^(i+1)) := by rw [pow_succ]; field_simp
      linarith [hi₀ i hi]
  apply summable_of_sum_range_le hpos (c := A i₀ + 1 / (2 : ℝ)^i₀)
  intro n
  have hle : n ≤ layer (i₀ + n) := by
    apply le_trans (show n ≤ i₀ + n by omega)
    exact Nat.lt_two_pow_self.le.trans (Nat.le_self_pow (by decide : 100 ≠ 0) _)
  have hsub : (∑ j ∈ range n, f j) ≤ A (i₀ + n) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hle) fun j _ _ ↦ hpos j
  exact hsub.trans (le_trans (le_add_of_nonneg_right (by positivity)) (h₁ _ (by omega)))

variable {D : ℕ} [NeZero D]

def APterm (D : ℕ) [NeZero D] (n : ℕ) : ℝ :=
  (if n.Prime then residueClass (1 : ZMod D) n else 0) / n

theorem APterm_nonneg (n : ℕ) : 0 ≤ APterm D n := by
  apply div_nonneg _ (by positivity : (0 : ℝ) ≤ n)
  split_ifs
  · exact residueClass_nonneg _ _
  · exact le_rfl

theorem APterm_zero {p : ℕ} (h : ¬(Nat.Prime p ∧ (p : ZMod D) = 1)) : APterm D p = 0 := by
  have hs := support_residueClass_prime_div (1 : ZMod D)
  change p ∉ {p : ℕ | Nat.Prime p ∧ (p : ZMod D) = 1} at h
  rw [← hs] at h
  exact not_ne_iff.mp h

theorem APterm_le {p K : ℕ} (hk : 0 < K) (hp : K^90 ≤ p) (hp' : p < K^100) :
    APterm D p ≤ 100 * (K : ℝ) / (K : ℝ)^90 := by
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hh : (p : ℝ) ≤ (K : ℝ)^100 := by exact_mod_cast hp'.le
  have ht : Real.log (p : ℝ) ≤ 100 * (K : ℝ) := by
    apply (Real.log_le_log (by positivity) hh).trans
    rw [Real.log_pow]
    push_cast
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by norm_num)
  apply div_le_div₀ (by positivity) _ (by positivity) (by exact_mod_cast hp)
  split_ifs
  · exact (residueClass_le _ _).trans (vonMangoldt_le_log.trans ht)
  · positivity

theorem AP_layer {i : ℕ} (hi : 10 ≤ i) (hK : Sized (i+1) (2^(i+1)))
    (hn : ¬ ∃ C, Cluster (2^(i+1)) D C) :
    ∑ n ∈ Ico (layer i) (layer (i+1)), APterm D n ≤ 1 / (2 : ℝ)^(i+1) := by
  let K := (2 : ℕ)^(i+1)
  have hp : 0 < K := hK.Kpos
  have hlo : K^90 ≤ layer i := by
    unfold K layer
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let I := Ico (layer i) (layer (i+1))
  let P := I.filter fun p ↦ Nat.Prime p ∧ (p : ZMod D) = 1
  have h₀ : ∀ p ∈ P, K^90 ≤ p ∧ p < K^100 := by
    intro p h
    obtain ⟨ha,hb⟩ := mem_Ico.mp (mem_filter.mp h).1
    exact ⟨hlo.trans ha,hb⟩
  have hemos : ∀ p ∈ P, p / K^50 ∈ range (K^50) := by
    intro p he
    rw [mem_range, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact (h₀ p he).2
  have hcard : #P ≤ 4 * K^20 * K^50 := by
    apply le_trans _ (congrArg (4 * K^20 * ·) (card_range (K^50))).le
    apply card_le_mul_card_image_of_maps_to hemos
    intro b _
    let C := P.filter (fun p ↦ p / K^50 = b)
    by_contra! h
    have sub : C ⊆ P := filter_subset _ _
    apply hn
    refine ⟨C, h, fun p hp ↦ (mem_filter.mp (sub hp)).2.1, ?_,
      fun p hp ↦ (h₀ p (sub hp)).1, fun p hp ↦ (h₀ p (sub hp)).2, ?_⟩
    · intro p hp
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp (sub hp)).2
      have he : (1 : ℕ) ≡ p [MOD D] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, h₂]
      exact (Nat.modEq_iff_dvd' h₁.pos).mp he
    · intro p hp' q hq
      have he : p / K^50 = q / K^50 := (mem_filter.mp hp').2.trans (mem_filter.mp hq).2.symm
      have h₁ := Nat.mod_add_div p (K^50)
      have h₂ := Nat.mod_add_div q (K^50)
      have h₃ := Nat.mod_lt p (show 0 < K^50 by positivity)
      rw [he] at h₁
      change p ≤ q + K^50
      calc
        p = p % K^50 + K^50 * (q / K^50) := h₁.symm
        _ ≤ K^50 + q := Nat.add_le_add h₃.le
          (le_trans (Nat.le_add_left _ _) h₂.le)
        _ = _ := add_comm _ _
  have hsum : ∑ n ∈ I, APterm D n = ∑ n ∈ P, APterm D n := by
    symm
    apply sum_subset (filter_subset _ _)
    exact fun p hp hn ↦ APterm_zero fun he ↦ hn (mem_filter.mpr ⟨hp, he⟩)
  change ∑ n ∈ I, APterm D n ≤ _
  rw [hsum]
  have h₁ : (#P : ℝ) ≤ 4 * (K : ℝ)^20 * K^50 := by exact_mod_cast hcard
  have h₂ : (100000000 : ℝ) ≤ K := hK.Kreal
  have h₃ : (0 : ℝ) < K := by positivity
  have he : (2 : ℝ)^(i+1) = K := by unfold K; norm_cast
  rw [he]
  apply le_trans (sum_le_card_nsmul P _ (100 * (K : ℝ) / K^90)
    (fun p hp' ↦ APterm_le hp (h₀ p hp').1 (h₀ p hp').2))
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 100 * (K : ℝ) / K^90)).trans
  have h₄ : (400 : ℝ) ≤ (K : ℝ)^18 :=
    (show (400 : ℝ) ≤ K by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  field_simp
  nlinarith

theorem exists_cluster (D : ℕ) [NeZero D] (A : ℕ) :
    ∃ m K C, Sized m K ∧ A < K ∧ Cluster K D C := by
  by_contra h
  apply not_summable_residueClass_prime_div (show IsUnit (1 : ZMod D) from isUnit_one)
  apply geom_summable (APterm D) APterm_nonneg
  obtain ⟨i₀,hi⟩ := eventually_atTop.1 sized_often
  filter_upwards [eventually_ge_atTop i₀, eventually_ge_atTop 10,
    eventually_ge_atTop A] with i h₀ h₁ h₂
  have hs := hi (i+1) (by omega)
  apply AP_layer h₁ hs
  rintro ⟨C, hc⟩
  exact h ⟨i+1,2^(i+1),C,hs,lt_of_le_of_lt (by omega : A ≤ i + 1) Nat.lt_two_pow_self,hc⟩

end

end Seq333111

/-! ## A permanently missing value forces all other old gaps to close at prime steps -/

open Finset OMA.S_oeis_a333111

namespace Seq333111

noncomputable section

structure Missing (b A : ℕ) : Prop where
  big : 2 ≤ b
  below : ∀ x, 1 ≤ x → x < b → x ∈ used A
  omitVal : ∀ i, b ∉ used i

theorem first : a 1 = 1 := by
  have h := least (i := 0) (x := 1) (by decide) (by simp)
    (by simp [total, terms])
  have h₁ := positive (i := 1) le_rfl
  change a 1 ≤ 1 at h
  omega

theorem initial {k : ℕ} (hk : ∀ z, 1 ≤ z → z ≤ k → ∃ n, z ∈ used n) :
    ∃ t, ∀ z, 1 ≤ z → z ≤ k → z ∈ used t := by
  induction k with
  | zero => exact ⟨0, fun z hz hz' ↦ by omega⟩
  | succ k ih =>
    obtain ⟨s,hs⟩ := ih (fun z hz hz' ↦ hk z hz (by omega))
    obtain ⟨t,ht⟩ := hk (k + 1) (by omega) le_rfl
    refine ⟨max s t, ?_⟩
    intro z h₁ h₂
    rcases eq_or_lt_of_le h₂ with rfl | h
    · exact used_mono (le_max_right ..) ht
    · exact used_mono (le_max_left ..) (hs z h₁ (by omega))

variable {b A p q m K : ℕ} {C : Finset ℕ}

theorem prime_miss (w : Missing b A) (hp : Nat.Prime p) (hA : A + 2 ≤ p) :
    p ∣ total (p - 2) + b := by
  have hpb := hp.two_le
  have hb := w.big
  by_contra hn
  have hc := hp.coprime_iff_not_dvd.mpr hn
  have he : p - 2 + 2 = p := by omega
  have hc' : Nat.Coprime (p - 2 + 2) (total (p - 2) + b) := by rw [he]; exact hc
  have hl := least (i := p - 2) (by omega : 0 < b) (w.omitVal _) hc'
  have ha := (step (p - 2)).1
  rcases eq_or_lt_of_le hl with h|h
  · exact w.omitVal (p - 2 + 1) (mem_used.mpr ⟨_, by omega, le_rfl, h⟩)
  · exact (step (p - 2)).2.1 (used_mono (by omega : A ≤ p - 2) (w.below _ ha h))

theorem prime_service (w : Missing b A) (hp : Nat.Prime p) (hA : A + 2 ≤ p)
    {x : ℕ} (hx : 1 ≤ x) (hpx : x ≤ p - 2) (hb : x ≠ b) (hu : x ∉ used (p - 2)) :
    a (p - 1) ≤ x := by
  have hg : b < x := by
    by_contra! h
    exact hu (used_mono (by omega : A ≤ p - 2) (w.below x hx (by omega)))
  have hp' := hp.two_le
  have hc : Nat.Coprime (p - 2 + 2) (total (p - 2) + x) := by
    rw [Nat.sub_add_cancel hp', hp.coprime_iff_not_dvd]
    intro hd
    have hle := prime_miss w hp hA
    have hdx : p ∣ x - b := by
      rw [← Nat.add_sub_add_left (total (p - 2)) x b]
      exact Nat.dvd_sub hd hle
    have := Nat.le_of_dvd (by omega : 0 < x - b) hdx
    omega
  rw [show p - 1 = p - 2 + 1 by omega]
  exact least hx hu hc

theorem old_covered (w : Missing b A) (z : Sized m K) (c : Cluster K (2 * b) C)
    (hp : p ∈ C) (hq : q ∈ C) (hA : A + 2 ≤ p) (hl : ∀ r ∈ C, p ≤ r)
    (hu : ∀ r ∈ C, r ≤ q) {x : ℕ} (hx : 1 ≤ x) (hb : x ≠ b) (hxp : x ≤ p - 2) :
    x ∈ used (q - 2) := by
  by_contra hn
  have hsmall : ∀ r ∈ C.erase q, p ≤ r ∧ r < q := by
    intro r hr
    obtain ⟨hne,hr⟩ := mem_erase.mp hr
    exact ⟨hl r hr,lt_of_le_of_ne (hu r hr) hne⟩
  have hf : #(C.erase q) ≤ #(holes (p - 2) (p - 2)) := by
    apply card_le_card_of_injOn (fun r ↦ a (r - 1))
    · intro r hr
      obtain ⟨hr₁,hr₂⟩ := hsmall r hr
      have h₁ := prime_service w (c.prime r (mem_erase.mp hr).2) (by omega) hx
        (by omega) hb (fun h ↦ hn (used_mono (by omega : r - 2 ≤ q - 2) h))
      have h₂ : a (r - 1) ∉ used (r - 2) := by
        rw [show r - 1 = r - 2 + 1 by omega]
        exact (step (r - 2)).2.1
      exact mem_holes.mpr ⟨positive (by omega), h₁.trans hxp,
        fun h ↦ h₂ (used_mono (by omega : p - 2 ≤ r - 2) h)⟩
    · intro r hr s hs he
      have hr' := (hsmall r hr).1
      have hs' := (hsmall s hs).1
      have h₁ : r - 1 = s - 1 := injOn
        (show 1 ≤ r - 1 by omega) (show 1 ≤ s - 1 by omega) he
      omega
  have hh := z.backlog_bound (t := p - 2) (by have := c.hi p hp; omega)
  have hc := c.size
  have hk : 0 < K^20 := by have := z.Kpos; positivity
  rw [card_erase_of_mem hq] at hf
  unfold U at hh
  omega

theorem short_bound (z : Sized m K) :
    (K^20 + 2) * (3 * K^50 + 1) < K^90 := by
  have hp := z.Kpos
  have hk := z.bigK
  have h₁ : 2 ≤ K^20 := (show 2 ≤ K by omega).trans
    (Nat.le_self_pow (by decide : 20 ≠ 0) K)
  have h₂ : 1 ≤ K^50 := Nat.one_le_pow _ K hp
  calc
    _ ≤ 2 * K^20 * (4 * K^50) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * K^70 := by ring
    _ < K * K^70 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = K^71 := by ring
    _ ≤ K^90 := Nat.pow_le_pow_right hp (by decide)

end

end Seq333111

/-! ## The excess over a triangular number is a small multiple of a prime -/

open Finset OMA.S_oeis_a333111

namespace Seq333111

noncomputable section

theorem exchange {X : Finset ℕ} {p q J B : ℕ} (hc : #X = q)
    (hlo : ∀ x ∈ range q \ X, p - 1 ≤ x) (hhi : ∀ x ∈ X, x ≤ q + 2 * J)
    (hcnt : #(range q \ X) ≤ B) (hnear : q ≤ p + J) :
    (∑ x ∈ range q, x) ≤ (∑ x ∈ X, x) ∧
    (∑ x ∈ X, x) ≤ (∑ x ∈ range q, x) + B * (3 * J + 1) := by
  let D := range q \ X
  let R := X \ range q
  have hsize : #D = #R := by
    have h₁ := card_sdiff_add_card (range q) X
    have h₂ := card_sdiff_add_card X (range q)
    rw [union_comm] at h₂
    unfold D R
    rw [card_range] at h₂
    omega
  have h₁ : #D * (p - 1) ≤ ∑ x ∈ D, x := by
    simpa using sum_le_sum (s := D) (f := fun _ ↦ p - 1) (g := id) hlo
  have h₂ : (∑ x ∈ R, x) ≤ #R * (q + 2 * J) := by
    simpa using sum_le_sum (s := R) (f := id) (g := fun _ ↦ q + 2 * J)
      (fun x hx ↦ hhi x (mem_sdiff.mp hx).1)
  have h₃ : (∑ x ∈ D, x) ≤ #D * q := by
    simpa using sum_le_sum (s := D) (f := id) (g := fun _ ↦ q)
      (fun x hx ↦ (mem_range.mp (mem_sdiff.mp hx).1).le)
  have h₄ : #R * q ≤ ∑ x ∈ R, x := by
    simpa using sum_le_sum (s := R) (f := fun _ ↦ q) (g := id)
      (fun x hx ↦ le_of_not_gt fun h ↦ (mem_sdiff.mp hx).2 (mem_range.mpr h))
  have he : (∑ x ∈ D, x) + (∑ x ∈ X, x) = (∑ x ∈ R, x) + (∑ x ∈ range q, x) := by
    unfold D R
    have h₁ := sum_union (f := fun x : ℕ ↦ x)
      (show Disjoint (range q \ X) X from sdiff_disjoint)
    have h₂ := sum_union (f := fun x : ℕ ↦ x)
      (show Disjoint (X \ range q) (range q) from sdiff_disjoint)
    rw [← h₁, ← h₂, sdiff_union_self_eq_union, sdiff_union_self_eq_union, union_comm]
  have hu : #R * (q + 2 * J) ≤ #D * (p - 1) + B * (3 * J + 1) := by
    rw [← hsize]
    apply le_trans (Nat.mul_le_mul_left (#D)
      (show q + 2 * J ≤ (p - 1) + (3 * J + 1) by omega))
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hcnt) _
  rw [hsize] at h₃
  omega

variable {b A p q m K : ℕ} {C : Finset ℕ}

theorem contradiction_cluster (w : Missing b A) (z : Sized m K) (hK : A + b + 2 < K)
    (c : Cluster K (2 * b) C) : False := by
  have hn : C.Nonempty := card_pos.mp (by have := c.size; omega)
  let p := C.min' hn
  let q := C.max' hn
  have hp : p ∈ C := min'_mem _ _
  have hq : q ∈ C := max'_mem _ _
  have hl : ∀ r ∈ C, p ≤ r := fun r hr ↦ min'_le _ r hr
  have hu : ∀ r ∈ C, r ≤ q := fun r hr ↦ le_max' _ r hr
  have h₀ : K ≤ p := (Nat.le_self_pow (by decide : 90 ≠ 0) K).trans (c.lo p hp)
  have h₁ : p ≤ q := hl q hq
  have hb := w.big
  let X := insert 0 (insert b (used (q - 2)))
  have hne : 0 ∉ insert b (used (q - 2)) := by
    intro h
    rcases mem_insert.mp h with h|h
    · omega
    · exact (used_pos h).false
  have hc : #X = q := by
    unfold X
    rw [card_insert_of_notMem hne, card_insert_of_notMem (w.omitVal _), card_used]
    omega
  have hsum : ∑ x ∈ X, x = total (q - 2) + b := by
    unfold X
    rw [sum_insert hne, sum_insert (w.omitVal _), sum_used, zero_add, add_comm]
  have hhi : ∀ x ∈ X, x ≤ q + 2 * K^50 := by
    intro x hx
    simp only [X,mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · omega
    · omega
    obtain ⟨i,hi,hi',rfl⟩ := mem_used.mp hx
    have hai := z.advance (i := i) (by have := c.hi q hq; omega)
    omega
  have hsym (x : ℕ) (hx : x ∈ range q \ X) :
      1 ≤ x ∧ x < q ∧ x ≠ b ∧ x ∉ used (q - 2) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hx
    have h₃ : x ≠ 0 := fun h ↦ h₂ (Finset.mem_insert.mpr (Or.inl h))
    have h₄ : x ∉ insert b (used (q - 2)) :=
      fun h ↦ h₂ (Finset.mem_insert.mpr (Or.inr h))
    exact ⟨by omega, Finset.mem_range.mp h₁,
      fun h ↦ h₄ (Finset.mem_insert.mpr (Or.inl h)),
      fun h ↦ h₄ (Finset.mem_insert.mpr (Or.inr h))⟩
  have hlo : ∀ x ∈ range q \ X, p - 1 ≤ x := by
    intro x hx
    obtain ⟨hx₁, -, hxb, hxu⟩ := hsym x hx
    by_contra! h
    exact hxu (old_covered w z c hp hq (by omega) hl hu hx₁ hxb (by omega))
  have hcnt : #(range q \ X) ≤ K^20 + 2 := by
    have hs : range q \ X ⊆ insert (q - 1) (holes (q - 2) (q - 2)) := by
      intro x hx
      obtain ⟨hx₁,hx₂,-,hx₃⟩ := hsym x hx
      by_cases h : x = q - 1
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert.mpr (Or.inr (mem_holes.mpr ⟨hx₁,by omega,hx₃⟩))
    have hl₁ := z.backlog_bound (t := q - 2) (by have := c.hi q hq; omega)
    exact (card_le_card hs).trans ((card_insert_le ..).trans (Nat.add_le_add_right hl₁ 1))
  obtain ⟨hle,hlt⟩ := exchange hc hlo hhi hcnt (c.near q hq p hp)
  rw [hsum] at hle hlt
  have hsmall := (short_bound z).trans_le (c.lo q hq)
  obtain ⟨k,hk⟩ := c.residue q hq
  have he : ∑ x ∈ range q, x = q * (b * k) := by
    have h := sum_range_id_mul_two q
    rw [hk] at h
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [h]
    ring
  rw [he] at hle hlt
  obtain ⟨v,hv⟩ := prime_miss w (c.prime q hq) (by omega)
  rw [hv] at hle hlt
  have hv' : v = b * k := by
    have hq' : 0 < q := by omega
    have h₁ := Nat.le_of_mul_le_mul_left hle hq'
    have h₂ : v < b * k + 1 := by
      apply Nat.lt_of_mul_lt_mul_left (a := q)
      rw [Nat.mul_add, mul_one]
      omega
    omega
  rw [hv'] at hv
  have hd₁ : b ∣ q - 2 + 1 := by
    rw [show q - 2 + 1 = q - 1 by omega, hk]
    exact dvd_mul_of_dvd_left (dvd_mul_left b 2) _
  have hd₂ : b ∣ total (q - 2) := by
    apply (Nat.dvd_add_iff_left (dvd_refl b)).mpr
    rw [hv]
    exact dvd_mul_of_dvd_right (dvd_mul_right b k) q
  have hcp := (total_coprime (show 0 < q - 2 by omega)).of_dvd_left hd₁
  have := hcp.eq_one_of_dvd hd₂
  omega

theorem eventually_used (b : ℕ) (hb : 1 ≤ b) : ∃ n, b ∈ used n := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_contra! hn
    have h₁ : 2 ≤ b := by
      by_contra! hc
      have he : b = 1 := by omega
      exact hn 1 (mem_used.mpr ⟨1,le_rfl,le_rfl,first.trans he.symm⟩)
    obtain ⟨A,ha⟩ := initial (k := b - 1) (fun z hz hz' ↦ ih z (by omega) hz)
    have w : Missing b A := ⟨h₁, fun x hx hx' ↦ ha x hx (by omega), hn⟩
    have : NeZero (2 * b) := ⟨by omega⟩
    obtain ⟨m,K,C,z,hK,hc⟩ := exists_cluster (2 * b) (A + b + 2)
    exact contradiction_cluster w z hK hc

end

end Seq333111

theorem OMA.solution : type_of% @OMA.S_oeis_a333111.main := by
  refine ⟨fun _ h ↦ Seq333111.positive h, Seq333111.injOn, ?_⟩
  intro b hb
  obtain ⟨n, hn⟩ := Seq333111.eventually_used b hb
  obtain ⟨i, hi, -, he⟩ := Seq333111.mem_used.mp hn
  exact ⟨i,hi,he⟩
