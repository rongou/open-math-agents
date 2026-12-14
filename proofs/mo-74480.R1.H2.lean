import OMAReductions.R_mo_74480_R1
import Mathlib

-- Step mo-74480.R1.H2: hypothesis H2 of reduction mo-74480.R1
-- Credit: @sobrien032
-- Found by GPT-6.3-Astra (gpt-6.3-astra, Codex CLI), Dec 11, 2026.

/- Fixed definitions from the supplied statement. -/

open OMA.S_mo_74480 PowerSeries Finset

namespace Theta74480

abbrev PS := PowerSeries (ZMod 2)

abbrev V := ℤ × ℤ × ℤ

def Counts {α : Type} (f : PS) (q : α → ℤ) (P : α → Prop) : Prop :=
  (∀ x, 0 ≤ q x) ∧ ∀ m : ℕ, ∃ s : Finset α,
    (∀ x, x ∈ s ↔ P x ∧ q x = m) ∧ coeff m f = (s.card : ZMod 2)

def roots (k m : ℕ) : Finset ℕ :=
  (Icc 1 m).filter (fun n => k * n ^ 2 = m)

noncomputable def U (k : ℕ) : PS :=
  PowerSeries.mk fun m => ((roots k m).card : ZMod 2)

noncomputable def lineSum (l : ℕ) : PS := U l + U (2 * l)

def B (d : ℕ) (x y : V) : ℤ :=
  (d : ℤ) * x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

def Q (d : ℕ) (x : V) : ℤ :=
  (d : ℤ) * x.1 ^ 2 + (x.2.1 ^ 2 + x.2.2 ^ 2)

def coset (l : ℕ) (w : V) (j : ℤ) (x : V) : Prop :=
  ∃ y : V, x = j • w + (l : ℤ) • y

def lat (l : ℕ) (w : V) (x : V) : Prop := ∃ j, coset l w j x

def base (l : ℕ) (x : V) : Prop := ∃ y : V, x = (l : ℤ) • y

noncomputable def shell (d m : ℕ) (P : V → Prop) : Finset V := by
  classical
  let s := Icc (-(m : ℤ)) (m : ℤ)
  exact (s ×ˢ (s ×ˢ s)).filter (fun x => P x ∧ Q d x = m)

def half (l : ℕ) := Icc 1 ((l - 1) / 2)

noncomputable def T (l d : ℕ) (w : V) : PS :=
  ∑ j ∈ half l, theta l (w.1 * j) ^ d * (theta l (w.2.1 * j) * theta l (w.2.2 * j))

noncomputable def N (l d : ℕ) (w : V) (m : ℕ) :=
  ∑ j ∈ half l, (shell d m (coset l w j)).card

def balanced (l : ℕ) (z : ℤ) : ℤ :=
  (z + (((l - 1) / 2 : ℕ) : ℤ)) % (l : ℤ) - (((l - 1) / 2 : ℕ) : ℤ)

def reflAx (d : ℕ) (w x : V) : V := (2 * B d w x / Q d w) • w - x

def axisOK (d : ℕ) (w : V) (P : V → Prop) : Prop :=
  (∀ n : ℤ, P (n • w)) ∧
  (∀ (n : ℤ) (x : V), P x → P (n • w - x)) ∧
  (∀ x, P x → Q d w ∣ 2 * B d w x) ∧
  (∀ (x : V) (a : ℤ), P x → a • w = (2 : ℤ) • x → ∃ n : ℤ, x = n • w)

noncomputable def plane (d m : ℕ) (w : V) (P : V → Prop) :=
  (shell d m P).filter (fun x => B d w x = 0)

def coord (l : ℕ) : V := ((l : ℤ),0,0)

def pairMap (a b : V) (t : ℤ × ℤ) := t.1 • a + t.2 • b

def basisFor (l d : ℕ) (w a b : V) : Prop :=
  Function.Injective (pairMap a b) ∧
    ∀ x, (lat l w x ∧ B d w x = 0) ↔ ∃ t, pairMap a b t = x

def rebuild (d : ℕ) (w a b p q c x : V) : V :=
  B 1 p x • a + B 1 q x • b + B d w x • c

def checks (l d : ℕ) (w a b p q c : V) : Prop :=
  B d w a = 0 ∧ B d w b = 0 ∧
  B 1 p a = l ∧ B 1 p b = 0 ∧ B 1 q a = 0 ∧ B 1 q b = l ∧
  (l : ℤ) ∣ B 1 p w ∧ (l : ℤ) ∣ B 1 q w ∧
  rebuild d w a b p q c (1,0,0) = (l : ℤ) • (1,0,0) ∧
  rebuild d w a b p q c (0,1,0) = (l : ℤ) • (0,1,0) ∧
  rebuild d w a b p q c (0,0,1) = (l : ℤ) • (0,0,1)

end Theta74480

open Theta74480

set_option maxHeartbeats 5000000 in
theorem H2_proof :
  ∀ k : ℕ, 0 < k →
    (let D := C4 23 3 3 1 2 + C3 23 1 3 6
     coeff (23 * k) (D ^ 2 + D) = coeff (23 * k) (G 23 + H 23)) ∧
    (let D := C4 31 3 3 2 3 + C3 31 2 3 7
     coeff (31 * k) (D ^ 2 + D) = coeff (31 * k) (G 31 + H 31)) ∧
    (let D := C4 47 3 3 2 5 + C3 47 2 3 9
     coeff (47 * k) (D ^ 2 + D) = coeff (47 * k) (G 47 + H 47)) := by
  intro k _
  exact ⟨congrArg (coeff (23*k)) level23.2, congrArg (coeff (31*k)) level31.2,
    congrArg (coeff (47*k)) level47.2⟩
where
  counts_read {α : Type} {f : PS} {q : α → ℤ} {P : α → Prop}
      (h : Counts f q P) (m : ℕ) (t : Finset α)
      (ht : ∀ x, x ∈ t ↔ P x ∧ q x = m) : coeff m f = (t.card : ZMod 2) := by
    obtain ⟨s, hs, he⟩ := h.2 m
    have : s = t := Finset.ext fun x => (hs x).trans (ht x).symm
    rwa [← this]

  counts_mul {α β : Type} {f g : PS} {q : α → ℤ} {r : β → ℤ}
      {P : α → Prop} {R : β → Prop} (hf : Counts f q P) (hg : Counts g r R) :
      Counts (f * g) (fun x : α × β => q x.1 + r x.2) (fun x => P x.1 ∧ R x.2) := by
    classical
    refine ⟨fun x => add_nonneg (hf.1 _) (hg.1 _), ?_⟩
    choose a ha ea using hf.2
    choose b hb eb using hg.2
    intro m
    let t := fun p : ℕ × ℕ => a p.1 ×ˢ b p.2
    refine ⟨(HasAntidiagonal.antidiagonal m).biUnion t, ?_, ?_⟩
    · rintro ⟨x,y⟩
      simp only [mem_biUnion, HasAntidiagonal.mem_antidiagonal, t, mem_product, ha, hb]
      constructor
      · rintro ⟨⟨i,j⟩, hij, ⟨hx, he⟩, hy, he'⟩
        exact ⟨⟨hx, hy⟩, by dsimp at *; omega⟩
      · rintro ⟨⟨hx,hy⟩, e⟩
        have h1 := hf.1 x
        have h2 := hg.1 y
        exact ⟨((q x).toNat, (r y).toNat), by dsimp; omega, ⟨hx, by dsimp; omega⟩,
          hy, by dsimp; omega⟩
    · have dis : (↑(HasAntidiagonal.antidiagonal m) : Set (ℕ × ℕ)).PairwiseDisjoint t := by
        intro i _ j _ hij
        apply Finset.disjoint_left.mpr
        rintro ⟨x,y⟩ hi hj
        simp only [t, mem_product, ha, hb] at hi hj
        exact hij (Prod.ext (Int.natCast_inj.mp (hi.1.2.symm.trans hj.1.2))
          (Int.natCast_inj.mp (hi.2.2.symm.trans hj.2.2)))
      rw [PowerSeries.coeff_mul, card_biUnion dis, Nat.cast_sum]
      simp only [ea, eb, t, card_product, Nat.cast_mul]

  counts_dilate {α : Type} {f : PS} {q : α → ℤ} {P : α → Prop}
      (h : Counts f q P) (k : ℕ) (hk : 0 < k) :
      Counts (PowerSeries.expand k hk.ne' f) (fun x => (k : ℤ) * q x) P := by
    refine ⟨fun x => mul_nonneg (by omega) (h.1 x), ?_⟩
    intro m
    by_cases hd : k ∣ m
    · obtain ⟨i, rfl⟩ := hd
      obtain ⟨s, hs, he⟩ := h.2 i
      refine ⟨s, fun x => ?_, ?_⟩
      · rw [hs, Nat.cast_mul, mul_right_inj' (show (k : ℤ) ≠ 0 by omega)]
      · rw [PowerSeries.coeff_expand_mul, he]
    · refine ⟨∅, fun x => ?_, ?_⟩
      · simp only [notMem_empty, false_iff, not_and]
        intro _ e
        have hq := h.1 x
        apply hd
        refine ⟨(q x).toNat, ?_⟩
        apply Int.natCast_inj.mp
        rw [Nat.cast_mul, Int.toNat_of_nonneg hq, e]
      · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hd, card_empty, Nat.cast_zero]

  square (f : PS) : f ^ 2 = PowerSeries.expand 2 (by decide) f := by
    have e := MvPowerSeries.map_frobenius_expand (R := ZMod 2) (σ := Unit) 2
      (by decide) (f := f)
    rw [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply] at e
    exact e.symm

  signed_bound {x n : ℤ} (h : x ^ 2 ≤ n) : -n ≤ x ∧ x ≤ n := by
    have h1 : 0 ≤ x * (x - 1) := by
      rcases le_or_gt x 0 with hx | hx
      · exact mul_nonneg_of_nonpos_of_nonpos hx (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ x * (x + 1) := by
      rcases le_or_gt 0 x with hx | hx
      · exact mul_nonneg hx (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    constructor <;> nlinarith

  count_theta (l : ℕ) (j : ℤ) :
      Counts (theta l j) (fun x : ℤ => x ^ 2) (fun x => x % (l : ℤ) = j % (l : ℤ)) := by
    refine ⟨fun x => sq_nonneg _, fun m => ?_⟩
    refine ⟨(Icc (-(m : ℤ)) m).filter
      (fun x => x % (l : ℤ) = j % (l : ℤ) ∧ x ^ 2 = (m : ℤ)), fun x => ?_, ?_⟩
    · rw [mem_filter, mem_Icc]
      exact and_iff_right_of_imp fun h => signed_bound h.2.le
    · rw [theta, PowerSeries.coeff_mk]

  count_theta_pow (l d : ℕ) (j : ℤ) (hd : d = 1 ∨ d = 2) :
      Counts (theta l j ^ d) (fun x : ℤ => (d : ℤ) * x ^ 2)
        (fun x => x % (l : ℤ) = j % (l : ℤ)) := by
    rcases hd with rfl | rfl
    · simpa using count_theta l j
    · rw [square]
      exact counts_dilate (count_theta l j) 2 (by decide)

  mem_roots {k m n : ℕ} (hk : 0 < k) :
      n ∈ roots k m ↔ 0 < n ∧ k * n ^ 2 = m := by
    simp only [roots, mem_filter, mem_Icc]
    have h : n ≤ k * n ^ 2 := calc
      n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
      _ ≤ k * n ^ 2 := Nat.le_mul_of_pos_left _ hk
    omega

  counts_U (k : ℕ) (hk : 0 < k) :
      Counts (U k) (fun n : ℕ => (k : ℤ) * (n : ℤ) ^ 2) (fun n => 0 < n) := by
    refine ⟨by intro n; positivity, fun m => ⟨roots k m, fun n => ?_, ?_⟩⟩
    · simp only [mem_roots hk]
      norm_cast
    · rw [U, coeff_mk]

  dilate_U (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
      PowerSeries.expand k hk.ne' (U l) = U (k * l) := by
    apply PowerSeries.ext
    intro m
    conv_rhs => rw [U, coeff_mk]
    apply counts_read (counts_dilate (counts_U l hl) k hk)
    intro n
    simp only [mem_roots (Nat.mul_pos hk hl), ← mul_assoc]
    norm_cast

  sq_U (l : ℕ) (hl : 0 < l) : U l ^ 2 = U (2 * l) := by
    rw [square, dilate_U _ _ (by decide) hl]

  const_U (l : ℕ) : constantCoeff (U l) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, U, coeff_mk]
    simp [roots]

  odd_squares : U 1 + U 4 = F := by
    apply PowerSeries.ext
    intro m
    let s := roots 1 m
    let p := fun n : ℕ => n % 2 = 1
    have ho : s.filter p =
        (range (m + 1)).filter (fun n : ℕ => n % 2 = 1 ∧ n ^ 2 = m) := by
      ext n
      simp only [s, p, roots, mem_filter, mem_Icc, mem_range, one_mul]
      omega
    have he : (roots 4 m).card = (s.filter (fun n => ¬p n)).card := by
      refine Finset.card_bij (fun n _ => 2*n) ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn, hq⟩ := (mem_roots (by decide : 0 < 4)).mp hn
        simp only [s, p, mem_filter, mem_roots (by decide : 0 < 1), one_mul]
        exact ⟨⟨by omega, by rw [← hq]; ring⟩, by omega⟩
      · intro n _ a _ h
        omega
      · intro n hn
        simp only [s, p, mem_filter, mem_roots (by decide : 0 < 1), one_mul] at hn
        have h : 2 * (n / 2) = n := by omega
        refine ⟨n / 2, (mem_roots (by decide : 0 < 4)).mpr ⟨by omega, ?_⟩, h⟩
        calc
          _ = (2 * (n / 2)) ^ 2 := by ring
          _ = m := by rw [h, hn.1.2]
    have ec : (roots 1 m).card = (s.filter p).card + (roots 4 m).card := by
      rw [he, card_filter_add_card_filter_not]
    rw [map_add, U, U, F, coeff_mk, coeff_mk, coeff_mk, ec, ho, Nat.cast_add,
      add_assoc, CharTwo.add_self_eq_zero, add_zero]

  expand_eq (l : ℕ) (hl : 0 < l) (f : PS) :
      OMA.S_mo_74480.expand l f = PowerSeries.expand l hl.ne' f := by
    apply PowerSeries.ext
    intro n
    rw [OMA.S_mo_74480.expand, coeff_mk, PowerSeries.coeff_expand]

  sq_add (f g : PS) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
    rw [square, map_add, square, square]

  add_self (f : PS) : f + f = 0 := by
    apply PowerSeries.ext
    intro n
    rw [map_add, map_zero, CharTwo.add_self_eq_zero]

  lineSum_eq (l : ℕ) (hl : 0 < l) :
      lineSum l ^ 2 + lineSum l = G l := by
    rw [lineSum, sq_add, sq_U l hl, sq_U (2 * l) (by omega), G,
      expand_eq l hl, ← odd_squares, map_add, dilate_U l 1 hl (by decide),
      dilate_U l 4 hl (by decide), mul_one, show 2 * (2 * l) = l * 4 by omega]
    calc
      _ = U l + U (l * 4) + (U (2 * l) + U (2 * l)) := by ac_rfl
      _ = _ := by rw [add_self, add_zero]

  lines_isC (l : ℕ) (hl : 0 < l) :
      IsC l (lineSum l + lineSum (l*l)) := by
    constructor
    · simp only [lineSum, map_add, const_U, zero_add]
    · have hh : H l = G (l*l) := by
        rw [H, G, G, expand_eq l hl, expand_eq l hl, expand_eq (l*l) (by positivity),
          PowerSeries.expand_mul l hl.ne' l hl.ne']
      rw [hh, ← lineSum_eq l hl, ← lineSum_eq (l*l) (by positivity), sq_add]
      ac_rfl

  B_self (d : ℕ) (v : V) : B d v v = Q d v := by
    unfold B Q
    ring

  B_symm (d : ℕ) (v w : V) : B d v w = B d w v := by
    unfold B
    ring

  B_add (d : ℕ) (u x y : V) : B d u (x + y) = B d u x + B d u y := by
    simp [B]
    ring

  B_sub (d : ℕ) (u x y : V) : B d u (x - y) = B d u x - B d u y := by
    simp [B]
    ring

  B_smul (d : ℕ) (u x : V) (n : ℤ) : B d u (n • x) = n * B d u x := by
    simp [B]
    ring

  B_neg (d : ℕ) (u x : V) : B d u (-x) = -B d u x := by
    simp [B]
    ring

  Q_smul (d : ℕ) (x : V) (n : ℤ) : Q d (n • x) = n ^ 2 * Q d x := by
    simp [Q]
    ring

  Q_neg (d : ℕ) (x : V) : Q d (-x) = Q d x := by
    simp [Q]

  Q_sub (d : ℕ) (x y : V) : Q d (x - y) = Q d x - 2 * B d x y + Q d y := by
    simp [Q, B]
    ring

  Q_pair (d : ℕ) (a b : V) (i j : ℤ) :
      Q d (i • a + j • b) = i ^ 2 * Q d a + 2*i*j * B d a b + j ^ 2 * Q d b := by
    simp [Q, B]
    ring

  coset_iff (l : ℕ) (w : V) (j : ℤ) (x : V) :
      coset l w j x ↔
        x.1 % (l : ℤ) = (w.1 * j) % (l : ℤ) ∧
        x.2.1 % (l : ℤ) = (w.2.1 * j) % (l : ℤ) ∧
        x.2.2 % (l : ℤ) = (w.2.2 * j) % (l : ℤ) := by
    have eq (a b : ℤ) : a % (l : ℤ) = (b * j) % (l : ℤ) ↔
        ∃ c : ℤ, a = j * b + (l : ℤ) * c := by
      change a ≡ b * j [ZMOD (l : ℤ)] ↔ _
      rw [Int.modEq_comm, Int.modEq_iff_dvd, mul_comm b]
      constructor
      · rintro ⟨c, hc⟩
        exact ⟨c, by omega⟩
      · rintro ⟨c, hc⟩
        exact ⟨c, by omega⟩
    rw [eq, eq, eq]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨y.1, rfl⟩, ⟨y.2.1, rfl⟩, ⟨y.2.2, rfl⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
      exact ⟨(a,b,c), Prod.ext ha (Prod.ext hb hc)⟩

  mem_shell {d m : ℕ} {P : V → Prop} {x : V} (hd : 0 < d) :
      x ∈ shell d m P ↔ P x ∧ Q d x = m := by
    classical
    simp only [shell, mem_filter, mem_product, mem_Icc]
    apply and_iff_right_of_imp
    rintro ⟨_, h⟩
    have ha := sq_nonneg x.1
    have hb := sq_nonneg x.2.1
    have hc := sq_nonneg x.2.2
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ d by omega) ha
    unfold Q at h
    exact ⟨signed_bound (by linarith), signed_bound (by linarith), signed_bound (by linarith)⟩

  count_T (l d : ℕ) (w : V) (hd : d = 1 ∨ d = 2) (m : ℕ) :
      coeff m (T l d w) = (N l d w m : ZMod 2) := by
    rw [T, N, map_sum, Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    apply counts_read (counts_mul (count_theta_pow l d (w.1 * j) hd)
      (counts_mul (count_theta l (w.2.1 * j)) (count_theta l (w.2.2 * j))))
    intro x
    rw [mem_shell (by omega : 0 < d), coset_iff]
    rfl

  T_two (l : ℕ) (w : V) :
      C4 l w.1 w.1 w.2.1 w.2.2 = T l 2 w := by
    unfold C4 T half
    simp only [pow_two, mul_assoc]

  T_one (l : ℕ) (w : V) :
      C3 l w.1 w.2.1 w.2.2 = T l 1 w := by
    unfold C3 T half
    simp only [pow_one, mul_assoc]

  count_sign (s : Finset V) (z : V → ℤ)
      (hs : ∀ x ∈ s, -x ∈ s) (hz : ∀ x ∈ s, z (-x) = -z x) :
      s.card = (s.filter (fun x => z x = 0)).card + 2 * (s.filter (fun x => 0 < z x)).card := by
    let t := s.filter (fun x => ¬ z x = 0)
    have e := card_filter_add_card_filter_not (s := s) (fun x => z x = 0)
    have f := card_filter_add_card_filter_not (s := t) (fun x => 0 < z x)
    have h1 : t.filter (fun x => 0 < z x) = s.filter (fun x => 0 < z x) := by
      ext x
      simp only [t, mem_filter, and_assoc]
      apply and_congr_right'
      omega
    have h2 : t.filter (fun x => ¬ 0 < z x) = s.filter (fun x => z x < 0) := by
      ext x
      simp only [t, mem_filter, and_assoc]
      apply and_congr_right'
      omega
    have h3 : (s.filter (fun x => 0 < z x)).card = (s.filter (fun x => z x < 0)).card := by
      refine card_nbij' Neg.neg Neg.neg ?_ ?_ (fun x _ => neg_neg x) (fun x _ => neg_neg x)
      · intro x hx
        obtain ⟨hx, hp⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hs x hx, by rw [hz x hx]; omega⟩
      · intro x hx
        obtain ⟨hx, hp⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hs x hx, by rw [hz x hx]; omega⟩
    rw [h1, h2, ← h3] at f
    rw [← e, two_mul, f]

  balanced_mod (l : ℕ) (z : ℤ) : balanced l z ≡ z [ZMOD (l : ℤ)] := by
    unfold balanced
    have h (t : ℤ) : t % (l : ℤ) ≡ t [ZMOD (l : ℤ)] := Int.emod_emod _ _
    convert (h (z + (((l - 1) / 2 : ℕ) : ℤ))).sub (Int.ModEq.refl (((l - 1) / 2 : ℕ) : ℤ)) using 1
    ring

  balanced_bound {l : ℕ} (hl : l = 2 * ((l-1)/2) + 1) (z : ℤ) :
      -(((l - 1) / 2 : ℕ) : ℤ) ≤ balanced l z ∧
      balanced l z ≤ (((l - 1) / 2 : ℕ) : ℤ) := by
    unfold balanced
    have h0 : (0 : ℤ) < l := by omega
    have ha := Int.emod_nonneg (z + (((l - 1) / 2 : ℕ) : ℤ)) h0.ne'
    have hb := Int.emod_lt_of_pos (z + (((l - 1) / 2 : ℕ) : ℤ)) h0
    omega

  balanced_unique {l : ℕ} (hl : l = 2 * ((l-1)/2) + 1) {z j : ℤ}
      (h : z ≡ j [ZMOD (l : ℤ)])
      (hj : -(((l - 1) / 2 : ℕ) : ℤ) ≤ j ∧ j ≤ (((l - 1) / 2 : ℕ) : ℤ)) :
      balanced l z = j := by
    obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp ((balanced_mod l z).trans h)
    have hb := balanced_bound hl z
    have hl' : (0 : ℤ) ≤ l := by omega
    rcases lt_trichotomy a 0 with h | rfl | h
    · have := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) hl'
      rw [mul_neg_one] at this
      omega
    · rw [mul_zero] at ha
      omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) hl'
      rw [mul_one] at this
      omega

  balanced_neg {l : ℕ} (hl : l = 2 * ((l-1)/2) + 1) (z : ℤ) :
      balanced l (-z) = -balanced l z := by
    apply balanced_unique hl (balanced_mod l z).symm.neg
    have := balanced_bound hl z
    omega

  coset_label {l : ℕ} {u w : V} (hl : l = 2 * ((l-1)/2) + 1)
      (hu : B 1 u w = 1) {j : ℤ}
      (hj : -(((l - 1) / 2 : ℕ) : ℤ) ≤ j ∧ j ≤ (((l - 1) / 2 : ℕ) : ℤ)) (x : V) :
      coset l w j x ↔ lat l w x ∧ balanced l (B 1 u x) = j := by
    have hmod (i : ℤ) (hi : coset l w i x) : B 1 u x ≡ i [ZMOD (l : ℤ)] := by
      obtain ⟨y, rfl⟩ := hi
      rw [B_add, B_smul, B_smul, hu, mul_one, Int.modEq_comm, Int.modEq_iff_dvd]
      exact ⟨B 1 u y, by ring⟩
    constructor
    · intro h
      exact ⟨⟨j, h⟩, balanced_unique hl (hmod j h) hj⟩
    · rintro ⟨⟨i, hi⟩, h⟩
      have e := (balanced_mod l (B 1 u x)).trans (hmod i hi)
      rw [h] at e
      obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp e
      obtain ⟨y, hy⟩ := hi
      refine ⟨b • w + y, ?_⟩
      rw [hy, smul_add, ← mul_smul, ← hb, sub_smul]
      abel

  lat_neg {l : ℕ} {w x : V} (h : lat l w x) : lat l w (-x) := by
    obtain ⟨j,y,rfl⟩ := h
    exact ⟨-j, -y, by rw [neg_smul, smul_neg, neg_add]⟩

  count_full {l d : ℕ} {u w : V} (hl : l = 2 * ((l-1)/2) + 1)
      (hd : 0 < d) (hu : B 1 u w = 1) (m : ℕ) :
      (shell d m (lat l w)).card = (shell d m (base l)).card + 2 * N l d w m := by
    let s := shell d m (lat l w)
    let z := fun x : V => balanced l (B 1 u x)
    have hn : ∀ x ∈ s, -x ∈ s := by
      intro x hx
      obtain ⟨h, e⟩ := (mem_shell hd).mp hx
      exact (mem_shell hd).mpr ⟨lat_neg h, (Q_neg d x).trans e⟩
    have hz : ∀ x ∈ s, z (-x) = -z x := by
      intro x _
      simp only [z, B_neg, balanced_neg hl]
    have e0 : s.filter (fun x => z x = 0) = shell d m (base l) := by
      ext x
      have h : base l x ↔ coset l w 0 x := by simp [base, coset]
      simp only [s, mem_filter, mem_shell hd, h, coset_label hl hu (by omega :
        -(((l - 1) / 2 : ℕ) : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ (((l - 1) / 2 : ℕ) : ℤ)), z]
      tauto
    have ep : (s.filter (fun x => 0 < z x)).card = N l d w m := by
      have ee : s.filter (fun x => 0 < z x) = s.filter (fun x => (z x).toNat ∈ half l) := by
        ext x
        have hb := balanced_bound hl (B 1 u x)
        simp only [mem_filter, half, mem_Icc, z]
        apply and_congr_right'
        omega
      rw [ee, ← sum_card_fiberwise_eq_card_filter s (half l) (fun x => (z x).toNat), N]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_Icc.mp hj
      have hjb : -(((l - 1) / 2 : ℕ) : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (((l - 1) / 2 : ℕ) : ℤ) := by omega
      congr 1
      ext x
      have e : (balanced l (B 1 u x)).toNat = j ↔ balanced l (B 1 u x) = (j : ℤ) := by omega
      simp only [s, mem_filter, mem_shell hd, coset_label hl hu hjb, z, e]
      tauto
    rw [count_sign s z hn hz, e0, ep]

  count_involution (s : Finset V) (r : V → V)
      (hr : ∀ x ∈ s, r x ∈ s ∧ r (r x) = x) :
      ∃ e : ℕ, s.card = (s.filter (fun x => r x = x)).card + 2*e := by
    let t := s.filter (fun x => ¬ r x = x)
    have hzero : (t.card : ZMod 2) = 0 := by
      have h : ∑ _x ∈ t, (1 : ZMod 2) = 0 := by
        refine sum_involution (fun x _ => r x) (fun x _ => CharTwo.add_self_eq_zero _) ?_ ?_ ?_
        · exact fun x hx _ => (mem_filter.mp hx).2
        · intro x hx
          obtain ⟨hs, hn⟩ := mem_filter.mp hx
          obtain ⟨hm, hi⟩ := hr x hs
          exact mem_filter.mpr ⟨hm, by rw [hi]; exact Ne.symm hn⟩
        · exact fun x hx => (hr x (mem_filter.mp hx).1).2
      simpa using h
    obtain ⟨e, he⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    refine ⟨e, ?_⟩
    rw [← he]
    exact (card_filter_add_card_filter_not (s := s) (fun x => r x = x)).symm

  count_reflection (s : Finset V) (z : V → ℤ) (r : V → V)
      (hn : ∀ x ∈ s, -x ∈ s) (hz : ∀ x ∈ s, z (-x) = -z x)
      (hr : ∀ x ∈ s, r x ∈ s ∧ z (r x) = z x ∧ r (r x) = x) :
      ∃ e : ℕ, s.card = (s.filter (fun x => z x = 0)).card +
        2 * (s.filter (fun x => 0 < z x ∧ r x = x)).card + 4*e := by
    let t := s.filter (fun x => 0 < z x)
    have h : ∀ x ∈ t, r x ∈ t ∧ r (r x) = x := by
      intro x hx
      obtain ⟨hs, hp⟩ := mem_filter.mp hx
      obtain ⟨hm, he, hi⟩ := hr x hs
      exact ⟨mem_filter.mpr ⟨hm, he.symm ▸ hp⟩, hi⟩
    obtain ⟨e, he⟩ := count_involution t r h
    have e1 : t.filter (fun x => r x = x) =
        s.filter (fun x => 0 < z x ∧ r x = x) := by
      ext x
      simp only [t, mem_filter, and_assoc]
    rw [e1] at he
    refine ⟨e, ?_⟩
    rw [count_sign s z hn hz, he]
    ring

  reflAx_props {d : ℕ} {w : V} {P : V → Prop}
      (h : axisOK d w P) (x : V) (hx : P x) :
      P (reflAx d w x) ∧ Q d (reflAx d w x) = Q d x ∧
      B d w (reflAx d w x) = B d w x ∧ reflAx d w (reflAx d w x) = x := by
    let a := 2 * B d w x / Q d w
    have ha : a * Q d w = 2 * B d w x := Int.ediv_mul_cancel (h.2.2.1 x hx)
    have he : B d w (reflAx d w x) = B d w x := by
      rw [reflAx, B_sub, B_smul, B_self, ha]
      ring
    refine ⟨h.2.1 a x hx, ?_, he, ?_⟩
    · change Q d (a • w - x) = _
      rw [Q_sub, Q_smul, B_symm d (a • w), B_smul, B_symm d x]
      linear_combination a * ha
    · unfold reflAx at he ⊢
      rw [he, sub_sub_cancel]

  reflAx_line {d : ℕ} {w : V} (hw : 0 < Q d w) (n : ℤ) :
      reflAx d w (n • w) = n • w := by
    rw [reflAx, B_smul, B_self, ← mul_assoc, Int.mul_ediv_cancel _ hw.ne',
      mul_smul, two_smul, add_sub_cancel_right]

  fixed_count {d k : ℕ} {w : V} {P : V → Prop}
      (hd : 0 < d) (hk : 0 < k) (hw : Q d w = k) (h : axisOK d w P) (m : ℕ) :
      ((shell d m P).filter (fun x => 0 < B d w x ∧ reflAx d w x = x)).card =
        (roots k m).card := by
    have hp : 0 < Q d w := by omega
    symm
    refine card_bij (fun (n : ℕ) _ => (n : ℤ) • w) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn, eq⟩ := (mem_roots hk).mp hn
      refine mem_filter.mpr ⟨(mem_shell hd).mpr ⟨h.1 _, ?_⟩, ?_, reflAx_line hp _⟩
      · rw [Q_smul, hw, mul_comm]
        exact_mod_cast eq
      · rw [B_smul, B_self]
        exact mul_pos (by omega) hp
    · intro i _ j _ hij
      have e := congrArg (B d w) hij
      rw [B_smul, B_smul, B_self] at e
      exact Int.natCast_inj.mp (mul_right_cancel₀ hp.ne' e)
    · intro x hx
      obtain ⟨hs, hpos, he⟩ := mem_filter.mp hx
      obtain ⟨hp', hq⟩ := (mem_shell hd).mp hs
      have hax : (2 * B d w x / Q d w) • w = (2 : ℤ) • x := by
        rw [two_smul, ← sub_eq_iff_eq_add]
        exact he
      obtain ⟨n,rfl⟩ := h.2.2.2 x _ hp' hax
      rw [B_smul, B_self] at hpos
      have hn := pos_of_mul_pos_left hpos hp.le
      refine ⟨n.toNat, (mem_roots hk).mpr ⟨by omega, ?_⟩, by rw [Int.toNat_of_nonneg hn.le]⟩
      rw [Q_smul, hw] at hq
      apply Int.natCast_inj.mp
      rw [Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg hn.le, mul_comm, hq]

  mem_plane {d m : ℕ} {w x : V} {P : V → Prop} (hd : 0 < d) :
      x ∈ plane d m w P ↔ (P x ∧ Q d x = m) ∧ B d w x = 0 := by
    rw [plane, mem_filter, mem_shell hd]

  axis_count {d k : ℕ} {w : V} {P : V → Prop}
      (hd : 0 < d) (hk : 0 < k) (hw : Q d w = k) (h : axisOK d w P) (m : ℕ) :
      ∃ e : ℕ, (shell d m P).card = (plane d m w P).card + 2*(roots k m).card + 4*e := by
    have hn : ∀ x ∈ shell d m P, -x ∈ shell d m P := by
      intro x hx
      obtain ⟨hx, hq⟩ := (mem_shell hd).mp hx
      exact (mem_shell hd).mpr ⟨by simpa using h.2.1 0 x hx, (Q_neg _ _).trans hq⟩
    have hr : ∀ x ∈ shell d m P, reflAx d w x ∈ shell d m P ∧
        B d w (reflAx d w x) = B d w x ∧ reflAx d w (reflAx d w x) = x := by
      intro x hx
      obtain ⟨hx, hq⟩ := (mem_shell hd).mp hx
      obtain ⟨h1, h2, h3⟩ := reflAx_props h x hx
      exact ⟨(mem_shell hd).mpr ⟨h1, h2.trans hq⟩, h3⟩
    have ht := count_reflection _ (B d w) _ hn (fun x _ => B_neg d w x) hr
    rw [fixed_count hd hk hw h m] at ht
    exact ht

  axis_lat {l d : ℕ} {w u : V} (hu : B 1 u w = 1) (hdiv : Q d w ∣ 2 * (l : ℤ)) :
      axisOK d w (lat l w) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      exact ⟨n, 0, by simp⟩
    · rintro n _ ⟨j,y,rfl⟩
      refine ⟨n-j, -y, ?_⟩
      rw [sub_smul, smul_neg]
      abel
    · rintro _ ⟨j,y,rfl⟩
      rw [B_add, B_smul, B_smul, B_self, mul_add, ← mul_assoc, ← mul_assoc]
      exact dvd_add (dvd_mul_left _ _) (hdiv.trans (dvd_mul_right _ _))
    · intro x a _ e
      have he := congrArg (B 1 u) e
      rw [B_smul, B_smul, hu, mul_one] at he
      refine ⟨B 1 u x, ?_⟩
      rw [he, mul_smul, two_smul, two_smul] at e
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e ⊢
      omega

  Q_coord (d l : ℕ) : Q d (coord l) = ((d * (l*l) : ℕ) : ℤ) := by
    simp [Q, coord, pow_two]

  axis_base (d l : ℕ) : axisOK d (coord l) (base l) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      exact ⟨(n,0,0), by simp [coord, mul_comm]⟩
    · rintro n _ ⟨y,rfl⟩
      refine ⟨(n,0,0)-y, ?_⟩
      rw [smul_sub]
      simp [coord, mul_comm]
    · rintro _ ⟨y,rfl⟩
      refine ⟨2 * y.1, ?_⟩
      simp [B, coord, Q]
      ring
    · rintro _ a ⟨y,rfl⟩ h
      refine ⟨y.1, ?_⟩
      have e : (l : ℤ) * y.2.1 = 0 ∧ (l : ℤ) * y.2.2 = 0 := by
        simp [coord, Prod.ext_iff] at h
        simpa using h.2
      simp [coord, Prod.ext_iff, e.1, e.2, mul_comm y.1]

  base_plane (l m : ℕ) :
      plane 2 m (coord l) (base l) = plane 1 m (coord l) (base l) := by
    ext x
    rw [mem_plane (by decide : 0 < 2), mem_plane (by decide : 0 < 1)]
    by_cases hx : base l x
    · obtain ⟨y,hy⟩ := hx
      have h0 (d : ℕ) (hd : 0 < d) : B d (coord l) x = 0 ↔ x.1 = 0 := by
        by_cases hl : l = 0
        · simp [B, coord, hy, hl]
        · simp [B, coord, hd.ne', hl]
      rw [h0 2 (by decide), h0 1 (by decide)]
      by_cases e : x.1 = 0 <;> simp [Q, e]
    · simp [hx]

  base_count {l d : ℕ} (hl : 0 < l) (hd : 0 < d) (m : ℕ) :
      ∃ e : ℕ, (shell d m (base l)).card = (plane d m (coord l) (base l)).card +
        2*(roots (d*(l*l)) m).card + 4*e :=
    axis_count hd (by positivity) (Q_coord d l) (axis_base d l) m

  lat_count {l d k : ℕ} {w u : V} (hl : l = 2 * ((l - 1) / 2) + 1)
      (hd : 0 < d) (hk : 0 < k) (hu : B 1 u w = 1)
      (hw : Q d w = k) (hdiv : Q d w ∣ 2 * (l : ℤ)) (m : ℕ) :
      ∃ e : ℕ, (shell d m (base l)).card + 2 * N l d w m =
        (plane d m w (lat l w)).card + 2 * (roots k m).card + 4*e := by
    rw [← count_full hl hd hu m]
    exact axis_count hd hk hw (axis_lat hu hdiv) m

  rebuild_eq {l d : ℕ} {w a b p q c : V} (h : checks l d w a b p q c)
      (x : V) : rebuild d w a b p q c x = (l : ℤ) • x := by
    obtain ⟨_, _, _, _, _, _, _, _, h1, h2, h3⟩ := h
    have ha (u v : V) : rebuild d w a b p q c (u + v) =
        rebuild d w a b p q c u + rebuild d w a b p q c v := by
      simp only [rebuild, B_add, add_smul]
      abel
    have hs (t : ℤ) (u : V) : rebuild d w a b p q c (t • u) =
        t • rebuild d w a b p q c u := by
      simp only [rebuild, B_smul, mul_smul, smul_add]
    have hx : x = x.1 • ((1,0,0) : V) + x.2.1 • ((0,1,0) : V) + x.2.2 • ((0,0,1) : V) := by
      simp
    rw [hx, ha, ha, hs, hs, hs, h1, h2, h3]
    module

  lat_lin {l : ℕ} {w a b : V} (ha : lat l w a) (hb : lat l w b) (i j : ℤ) :
      lat l w (i • a + j • b) := by
    obtain ⟨r,x,rfl⟩ := ha
    obtain ⟨s,y,rfl⟩ := hb
    refine ⟨i*r+j*s, i • x + j • y, ?_⟩
    module

  lat_dvd {l : ℕ} {w p x : V} (h : (l : ℤ) ∣ B 1 p w) (hx : lat l w x) :
      (l : ℤ) ∣ B 1 p x := by
    obtain ⟨j,y,rfl⟩ := hx
    rw [B_add, B_smul, B_smul]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)

  certify {l d : ℕ} {w a b : V} (p q c : V) (hl : 0 < l)
      (ha : lat l w a) (hb : lat l w b) (h : checks l d w a b p q c) :
      basisFor l d w a b := by
    have recov := rebuild_eq h
    obtain ⟨ea, eb, pa, pb, qa, qb, pw, qw, _⟩ := h
    have hl' : (l : ℤ) ≠ 0 := by omega
    constructor
    · intro x y hxy
      have e1 := congrArg (B 1 p) hxy
      have e2 := congrArg (B 1 q) hxy
      simp only [pairMap, B_add, B_smul, pa, pb, qa, qb, mul_zero, zero_add, add_zero] at e1 e2
      exact Prod.ext (mul_right_cancel₀ hl' e1) (mul_right_cancel₀ hl' e2)
    · intro x
      constructor
      · rintro ⟨hx,he⟩
        have h := recov x
        obtain ⟨i, hi⟩ := lat_dvd pw hx
        obtain ⟨j, hj⟩ := lat_dvd qw hx
        rw [rebuild, he, zero_smul, add_zero, hi, hj, mul_smul, mul_smul, ← smul_add] at h
        exact ⟨(i,j), (smul_right_inj hl').mp h⟩
      · rintro ⟨⟨i,j⟩, rfl⟩
        refine ⟨lat_lin ha hb i j, ?_⟩
        simp only [pairMap, B_add, B_smul, ea, eb, mul_zero, add_zero]

  plane_image {l d : ℕ} {w a b : V} (hd : 0 < d) (h : basisFor l d w a b) (m : ℕ) :
      (plane d m w (lat l w)).card =
        {t : ℤ × ℤ | Q d (pairMap a b t) = m}.ncard := by
    have he : (↑(plane d m w (lat l w)) : Set V) =
        pairMap a b '' {t : ℤ × ℤ | Q d (pairMap a b t) = m} := by
      ext x
      simp only [mem_coe, mem_plane hd, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hx, hq⟩, he⟩
        obtain ⟨t, rfl⟩ := (h.2 x).mp ⟨hx, he⟩
        exact ⟨t, hq, rfl⟩
      · rintro ⟨t, hq, rfl⟩
        obtain ⟨hx, he⟩ := (h.2 _).mpr ⟨t,rfl⟩
        exact ⟨⟨hx, hq⟩, he⟩
    rw [← Set.ncard_coe_finset, he, Set.ncard_image_of_injective _ h.1]

  match_planes {l : ℕ} {w a b v e f : V}
      (hw : basisFor l 2 w a b) (hv : basisFor l 1 v e f)
      (hgram : Q 2 a = Q 1 e ∧ B 2 a b = B 1 e f ∧ Q 2 b = Q 1 f) (m : ℕ) :
      (plane 2 m w (lat l w)).card = (plane 1 m v (lat l v)).card := by
    rw [plane_image (by decide) hw, plane_image (by decide) hv]
    simp only [pairMap, Q_pair, hgram.1, hgram.2.1, hgram.2.2]

  parity {x y r s t u a b c d e f : ℕ}
      (h1 : b + 2*x = a + 2*r + 4*c)
      (h2 : d + 2*y = a + 2*s + 4*e)
      {g h : ℕ} (h3 : b = f + 2*u + 4*g)
      (h4 : d = f + 2*t + 4*h) :
      (x : ZMod 2) + y = (r + (s : ZMod 2)) + (t + (u : ZMod 2)) := by
    simp only [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    omega

  solve_pair {l : ℕ} {w v : V} (uw uv : V)
      (hl : l = 2 * ((l - 1) / 2) + 1) (hw : Q 2 w = l)
      (hv : Q 1 v = ((2*l : ℕ) : ℤ)) (huw : B 1 uw w = 1) (huv : B 1 uv v = 1)
      (he : ∀ m, (plane 2 m w (lat l w)).card = (plane 1 m v (lat l v)).card) :
      IsC l (C4 l w.1 w.1 w.2.1 w.2.2 + C3 l v.1 v.2.1 v.2.2) := by
    have hl' : 0 < l := by omega
    have hdivw : Q 2 w ∣ 2 * (l : ℤ) := by rw [hw]; exact dvd_mul_left _ _
    have hdivv : Q 1 v ∣ 2 * (l : ℤ) := by rw [hv]; norm_cast
    have h : T l 2 w + T l 1 v = lineSum l + lineSum (l*l) := by
      apply PowerSeries.ext
      intro m
      obtain ⟨_,ha⟩ := lat_count hl (by decide) hl' huw hw hdivw m
      obtain ⟨_,hb⟩ := lat_count hl (by decide) (by omega) huv hv hdivv m
      obtain ⟨_,hc⟩ := base_count hl' (by decide : 0 < 2) m
      obtain ⟨_,hd⟩ := base_count hl' (by decide : 0 < 1) m
      rw [he m] at ha
      rw [base_plane] at hc
      rw [one_mul] at hd
      simp only [lineSum, map_add, count_T l 2 w (Or.inr rfl), count_T l 1 v (Or.inl rfl),
        U, coeff_mk]
      exact parity ha hb hc hd
    rw [T_two l w, T_one l v, h]
    exact lines_isC l hl'

  level23 : IsC 23 (C4 23 3 3 1 2 + C3 23 1 3 6) := by
    have h1 : basisFor 23 2 (3,1,2) (1,8,-7) (5,-6,-12) :=
      certify (0,2,-1) (1,-1,-1) (3,1,2) (by decide)
        ⟨8, (-1,0,-1), by decide⟩ ⟨-6, (1,0,0), by decide⟩ (by unfold checks; decide)
    have h2 : basisFor 23 1 (1,3,6) (3,9,-5) (15,-1,-2) :=
      certify (0,2,-1) (1,-2,-3) (8,1,2) (by decide)
        ⟨3, (0,0,-1), by decide⟩ ⟨-8, (1,1,2), by decide⟩ (by unfold checks; decide)
    exact solve_pair (w := (3,1,2)) (v := (1,3,6)) (0,1,0) (1,0,0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (match_planes h1 h2 (by decide))

  level31 : IsC 31 (C4 31 3 3 2 3 + C3 31 2 3 7) := by
    have h1 : basisFor 31 2 (3,2,3) (2,-9,2) (11,-3,-20) :=
      certify (1,-3,1) (1,0,-1) (3,2,3) (by decide)
        ⟨11, (-1,-1,-1), by decide⟩ ⟨14, (-1,-1,-2), by decide⟩ (by unfold checks; decide)
    have h2 : basisFor 31 1 (2,3,7) (5,-8,2) (-19,-13,11) :=
      certify (1,-4,-3) (-2,-2,-3) (-6,-9,10) (by decide)
        ⟨-13, (1,1,3), by decide⟩ ⟨6, (-1,-1,-1), by decide⟩ (by unfold checks; decide)
    exact solve_pair (w := (3,2,3)) (v := (2,3,7)) (0,-1,1) (-1,1,0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (match_planes h1 h2 (by decide))

  level47 : IsC 47 (C4 47 3 3 2 5 + C3 47 2 3 9) := by
    have h1 : basisFor 47 2 (3,2,5) (7,-11,-4) (-8,-21,18) :=
      certify (3,-2,-1) (-1,-1,1) (3,2,5) (by decide)
        ⟨18, (-1,-1,-2), by decide⟩ ⟨13, (-1,-1,-1), by decide⟩ (by unfold checks; decide)
    have h2 : basisFor 47 1 (2,3,9) (15,-1,-3) (3,28,-10) :=
      certify (2,-2,-5) (-1,0,-5) (10,15,-2) (by decide)
        ⟨-16, (1,1,3), by decide⟩ ⟨-22, (1,2,4), by decide⟩ (by unfold checks; decide)
    exact solve_pair (w := (3,2,5)) (v := (2,3,9)) (1,-1,0) (-1,1,0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (match_planes h1 h2 (by decide))

theorem OMA.solution : OMA.R_mo_74480_R1.H2 := H2_proof
