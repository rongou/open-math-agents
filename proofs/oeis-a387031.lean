import OMAStatements.S_oeis_a387031

open OMA.S_oeis_a387031

namespace OMA.A387031

abbrev V := ℤ × ℤ

def Q (v : V) : ℤ := v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2

def Prim (k : ℕ) (v : V) : Prop := Q v = (k : ℤ)^2 ∧
  ∀ p : ℕ, p.Prime → p ∣ k → (p : ℤ) ∣ v.1 → (p : ℤ) ∣ v.2 → False

lemma prim_swap {k : ℕ} {v : V} (h : Prim k v) : Prim k v.swap := by
  refine ⟨?_, fun p hp hk ha hb => h.2 p hp hk hb ha⟩
  calc
    Q v.swap = Q v := by simp [Q, Prod.swap]; ring
    _ = _ := h.1

lemma prim_rot {k : ℕ} {v : V} (h : Prim k v) : Prim k (rot v) := by
  refine ⟨?_, ?_⟩
  · calc
      Q (rot v) = Q v := by simp [Q, rot]; ring
      _ = _ := h.1
  · intro p hp hk ha hb
    change (p : ℤ) ∣ -v.2 at ha
    change (p : ℤ) ∣ v.1 + v.2 at hb
    rw [dvd_neg] at ha
    exact h.2 p hp hk (by simpa using dvd_sub hb ha) ha

lemma prim_iter {k : ℕ} {v : V} (h : Prim k v) (n : ℕ) : Prim k ((rot^[n]) v) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact prim_rot ih

lemma step_prim {k : ℕ} {v : V} (h : Step k v) : 0 < k ∧ Prim k v := by
  obtain ⟨s, ⟨hs, _, hn, hg⟩, i, hi⟩ := h
  have hk : 0 < k := by
    by_contra! h0
    have he : k = 0 := by omega
    rw [he] at hn
    have hpos : 0 < s.1 ^ 2 := pow_pos hs _
    omega
  have hbase : Prim k (castVec s) := by
    refine ⟨?_, ?_⟩
    · change ((s.1 : ℤ)^2 + (s.1 : ℤ)*(s.2 : ℤ) + (s.2 : ℤ)^2) = (k : ℤ)^2
      exact_mod_cast hn
    · intro p hp hpk ha hb
      change (p : ℤ) ∣ (s.1 : ℤ) at ha
      change (p : ℤ) ∣ (s.2 : ℤ) at hb
      have ha' : p ∣ s.1 := by exact_mod_cast ha
      have hb' : p ∣ s.2 := by exact_mod_cast hb
      have hd := Nat.dvd_gcd (Nat.dvd_gcd ha' hb') hpk
      rw [hg] at hd
      exact hp.not_dvd_one hd
  refine ⟨hk, ?_⟩
  rcases hi with hi | hi
  · rw [hi]; exact prim_iter hbase _
  · rw [hi]; exact prim_iter (prim_swap hbase) _

lemma oriented_congruent {v w : V} (h : Oriented v w) : Congruent v w :=
  ⟨v, ⟨0, Or.inl rfl⟩, h⟩

def D (v w : V) : ℤ := v.1 * w.2 - v.2 * w.1

def A (v w : V) : ℤ := (v.1 + v.2) * w.1 + v.2 * w.2

def T (v w : V) : ℤ := 2 * A v w + D v w

lemma lagrange (v w : V) : T v w ^ 2 + 3 * D v w ^ 2 = 4 * Q v * Q w := by
  unfold T A D Q
  ring

lemma reconstruct (v w : V) : Q v * w.1 = v.1 * A v w - v.2 * D v w ∧
    Q v * w.2 = v.2 * A v w + (v.1 + v.2) * D v w := by
  unfold Q A D
  constructor <;> ring

lemma rot_cases (v w : V) (h : w = v ∨ w = (-v.2, v.1 + v.2) ∨
    w = (-v.1 - v.2, v.1) ∨ w = (-v.1, -v.2) ∨
    w = (v.2, -v.1 - v.2) ∨ w = (v.1 + v.2, -v.1)) :
    ∃ j : Fin 6, w = Nat.iterate rot j.val v := by
  rcases h with h|h|h|h|h|h
  · exact ⟨0, h⟩
  all_goals subst w
  · exact ⟨1, rfl⟩
  · refine ⟨2, ?_⟩; simp [rot, Function.iterate_succ_apply']; ring
  · refine ⟨3, ?_⟩; simp [rot, Function.iterate_succ_apply']
  · refine ⟨4, ?_⟩; simp [rot, Function.iterate_succ_apply']; ring
  · refine ⟨5, ?_⟩; simp [rot, Function.iterate_succ_apply']; ring

lemma integral_ratio (v w : V) (m : ℤ) (hm : 0 < m) (hv : Q v = m) (hw : Q w = m)
    (hd : m ∣ D v w) : ∃ j : Fin 6, w = Nat.iterate rot j.val v := by
  obtain ⟨t, ht⟩ := hd
  have hT := lagrange v w
  rw [hv, hw] at hT
  have hb : - (2 * m) < D v w ∧ D v w < 2 * m := by
    constructor <;> by_contra! h
    · nlinarith [mul_nonneg (show 0 ≤ -D v w - 2*m by omega) (show 0 ≤ -D v w + 2*m by omega), sq_nonneg (T v w), sq_pos_of_pos hm]
    · nlinarith [mul_nonneg (show 0 ≤ D v w - 2*m by omega) (show 0 ≤ D v w + 2*m by omega), sq_nonneg (T v w), sq_pos_of_pos hm]
  rw [ht, show 2 * m = m * 2 by ring, show -(m * 2) = m * (-2) by ring] at hb
  have htl : -2 < t := by by_contra! h; exact (not_le_of_gt hb.1) (mul_le_mul_of_nonneg_left h hm.le)
  have htu : t < 2 := by by_contra! h; exact (not_le_of_gt hb.2) (mul_le_mul_of_nonneg_left h hm.le)
  obtain ⟨h1, h2⟩ := reconstruct v w
  rw [hv] at h1 h2
  have hunit : (A v w = m ∧ D v w = 0) ∨ (A v w = 0 ∧ D v w = m) ∨
      (A v w = -m ∧ D v w = m) ∨ (A v w = -m ∧ D v w = 0) ∨
      (A v w = 0 ∧ D v w = -m) ∨ (A v w = m ∧ D v w = -m) := by
    interval_cases t
    all_goals norm_num at ht
    all_goals rw [ht] at hT
    · have hsq : T v w ^ 2 = m ^ 2 := by nlinarith only [hT]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he|he <;> unfold T at he <;> rw [ht] at he <;> omega
    · have hsq : T v w ^ 2 = (2 * m) ^ 2 := by nlinarith only [hT]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he|he <;> unfold T at he <;> rw [ht] at he <;> omega
    · have hsq : T v w ^ 2 = m ^ 2 := by nlinarith only [hT]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he|he <;> unfold T at he <;> rw [ht] at he <;> omega
  apply rot_cases
  rcases hunit with ⟨ha, hd⟩|⟨ha, hd⟩|⟨ha, hd⟩|⟨ha, hd⟩|⟨ha, hd⟩|⟨ha, hd⟩
  all_goals rw [ha, hd] at h1 h2
  · left
    apply Prod.ext <;> apply mul_left_cancel₀ hm.ne' <;> first | linear_combination h1 | linear_combination h2
  · right; left
    apply Prod.ext <;> apply mul_left_cancel₀ hm.ne' <;> first | linear_combination h1 | linear_combination h2
  · right; right; left
    apply Prod.ext <;> apply mul_left_cancel₀ hm.ne' <;> first | linear_combination h1 | linear_combination h2
  · right; right; right; left
    apply Prod.ext <;> apply mul_left_cancel₀ hm.ne' <;> first | linear_combination h1 | linear_combination h2
  · right; right; right; right; left
    apply Prod.ext <;> apply mul_left_cancel₀ hm.ne' <;> first | linear_combination h1 | linear_combination h2
  · right; right; right; right; right
    apply Prod.ext <;> apply mul_left_cancel₀ hm.ne' <;> first | linear_combination h1 | linear_combination h2

lemma q_zero (v : V) (h : Q v = 0) : v = 0 := by
  have he : (2*v.1+v.2)^2 + 3*v.2^2 = 0 := by unfold Q at h; linear_combination 4*h
  have h2 : v.2=0 := by nlinarith [sq_nonneg (2*v.1+v.2), sq_nonneg v.2]
  rw [h2] at he
  have h1 : v.1=0 := by nlinarith
  exact Prod.ext h1 h2

lemma Q_neg (v : V) : Q (-v) = Q v := by simp [Q]

lemma T_add (v w : V) : T v w = Q (v+w) - Q v - Q w := by simp [T,A,D,Q]; ring

lemma opposite {v w : V} (h : v + w = 0) : Congruent v w := by
  apply oriented_congruent
  refine ⟨3, Or.inl ?_⟩
  have he : w = (-v.1, -v.2) := eq_neg_of_add_eq_zero_right h
  simpa [rot, Function.iterate_succ_apply'] using he

lemma triangle {v w : V} {m : ℤ} (hv : Q v = m) (hw : Q w = m) (hs : Q (v+w) = m) :
    m ∣ D v w := by
  have hT : T v w = -m := by rw [T_add, hv, hw, hs]; ring
  have hh := lagrange v w
  rw [hT, hv, hw] at hh
  have hD : D v w ^ 2 = m ^ 2 := by nlinarith only [hh]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hD with he|he <;> simp [he]

lemma chord {v w x y : V} {m : ℤ} (hv : Q v = m) (hw : Q w = m) (hx : Q x = m) (hy : Q y = m)
    (hs : v + w = x + y) : v + w = 0 ∨ v = x ∨ v = y := by
  let s := v+w
  have hs' : s = x+y := hs
  by_cases hzero : s = 0
  · exact Or.inl hzero
  have hq : Q s ≠ 0 := fun h => hzero (q_zero s h)
  have ht (a b : V) (ha : Q a = m) (hb : Q b = m) (hab : s = a+b) : T s a = Q s := by
    rw [hab]
    simp [T, A, D, Q] at *
    linear_combination ha - hb
  have ht₁ := ht v w hv hw rfl
  have ht₂ := ht x y hx hy hs'
  have ht₃ := ht y x hy hx (hs'.trans (add_comm x y))
  have hl₁ := lagrange s v
  have hl₂ := lagrange s x
  rw [ht₁, hv] at hl₁
  rw [ht₂, hx] at hl₂
  have hd : D s v ^ 2 = D s x ^ 2 := by nlinarith only [hl₁, hl₂]
  have hsum : D s y = -D s x := by rw [hs']; simp [D]; ring
  have eq_of (a b : V) (ht : T s a = T s b) (hd : D s a = D s b) : a = b := by
    have ha : A s a = A s b := by unfold T at ht; omega
    obtain ⟨h1,h2⟩ := reconstruct s a
    obtain ⟨h3,h4⟩ := reconstruct s b
    rw [ha, hd] at h1 h2
    exact Prod.ext (mul_left_cancel₀ hq (h1.trans h3.symm)) (mul_left_cancel₀ hq (h2.trans h4.symm))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with he|he
  · exact Or.inr (Or.inl (eq_of v x (ht₁.trans ht₂.symm) he))
  · exact Or.inr (Or.inr (eq_of v y (ht₁.trans ht₃.symm) (he.trans hsum.symm)))

lemma small_closed {m : ℤ} (hm : 0 < m) (l : List V) (hn : l ≠ []) (hq : ∀ v ∈ l, Q v = m)
    (hp : l.Pairwise (fun v w => ¬Congruent v w)) (hs : l.sum = 0) : 5 ≤ l.length := by
  rcases l with _ | ⟨v, l⟩
  · exact (hn rfl).elim
  have hv := hq v (by simp)
  have hvp := (List.pairwise_cons.mp hp).1
  rcases l with _ | ⟨w, l⟩
  · simp at hs
    subst v
    simp [Q] at hv
    omega
  have hw := hq w (by simp)
  have hvw := hvp w (by simp)
  rcases l with _ | ⟨x, l⟩
  · simp at hs
    exact (hvw (opposite hs)).elim
  have hx := hq x (by simp)
  rcases l with _ | ⟨y, l⟩
  · have he : v+w = -x := eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hs)
    obtain ⟨j,hj⟩ := integral_ratio v w m hm hv hw (triangle hv hw (by rw [he, Q_neg, hx]))
    exact (hvw (oriented_congruent ⟨j,Or.inl hj⟩)).elim
  rcases l with _ | ⟨z,l⟩
  · have hy := hq y (by simp)
    have he : v+w = -x + -y := by
      rw [← neg_add]
      apply eq_neg_of_add_eq_zero_left
      simpa [add_assoc] using hs
    rcases chord hv hw ((Q_neg x).trans hx) ((Q_neg y).trans hy) he with h|h|h
    · exact (hvw (opposite h)).elim
    · exact (hvp x (by simp) (opposite (by rw [h, neg_add_cancel]))).elim
    · exact (hvp y (by simp) (opposite (by rw [h, neg_add_cancel]))).elim
  · simp

abbrev ratio (p : ℕ) [Fact p.Prime] (v : V) : ZMod p := (v.1 : ZMod p) / (v.2 : ZMod p)

lemma zp_data {p k : ℕ} [hp : Fact p.Prime] (hpk : p ∣ k) {v : V}
    (hv : Prim k v) :
    let a : ZMod p := v.1
    let b : ZMod p := v.2
    a^2+a*b+b^2=0 ∧ a ≠ 0 ∧ b ≠ 0 := by
  dsimp
  have hk : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).2 hpk
  have hn := hv.1
  unfold Q at hn
  have he := congrArg (fun x : ℤ => (x : ZMod p)) hn
  push_cast at he
  rw [hk, zero_pow (by decide : 2 ≠ 0)] at he
  have aux (ha : (v.1 : ZMod p) = 0) (hb : (v.2 : ZMod p) = 0) : False :=
    hv.2 p hp.out hpk ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ha)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hb)
  refine ⟨he, ?_, ?_⟩
  · intro ha; apply aux ha
    simpa [ha] using he
  · intro hb; apply aux _ hb
    simpa [hb] using he

lemma no_three {k : ℕ} {v : V} (hv : Prim k v) (hk : 3 ∣ k) : False := by
  let inst : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨he, ha, hb⟩ := zp_data hk hv
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h : ((v.1 : ZMod 3) - (v.2 : ZMod 3)) ^ 2 = 0 := by
    linear_combination he - (v.1 : ZMod 3) * (v.2 : ZMod 3) * h3
  have hab : (3 : ℤ) ∣ v.1 - v.2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; simpa using h)
  obtain ⟨t, ht⟩ := hab
  obtain ⟨l, hl⟩ := hk
  have hh : v.1 * v.2 = 3 * ((l : ℤ)^2 - t^2) := by
    have heq := hv.1
    unfold Q at heq
    rw [hl, Nat.cast_mul, Nat.cast_ofNat] at heq
    have hsq := congrArg (fun a : ℤ => a^2) ht
    nlinarith only [heq, hsq]
  have hz := congrArg (fun a : ℤ => (a : ZMod 3)) hh
  push_cast at hz
  rw [h3, zero_mul] at hz
  exact (mul_ne_zero ha hb) hz

lemma three_ne {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h
  rcases Nat.prime_three.eq_one_or_self_of_dvd p ((ZMod.natCast_eq_zero_iff 3 p).1 h) with h|h
  · exact hp.out.ne_one h
  · exact hp3 h

lemma ratio_poly {p k : ℕ} [Fact p.Prime] (hk : p ∣ k) {v : V} (hv : Prim k v) :
    ratio p v ^ 2 + ratio p v + 1 = 0 := by
  obtain ⟨he, _, hb⟩ := zp_data hk hv
  unfold ratio
  field_simp
  linear_combination he

lemma prime_mod {p k : ℕ} {v : V} (hp : p.Prime) (hk : p ∣ k) (hv : Prim k v) :
    p ≡ 1 [MOD 6] := by
  have hp3 : p ≠ 3 := by rintro rfl; exact no_three hv hk
  let inst : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, ha, hb⟩ := zp_data hk hv
  have hxe := ratio_poly hk hv
  have hx3 : ratio p v ^ 3 = 1 := by linear_combination (ratio p v - 1) * hxe
  have hx1 : ratio p v ≠ 1 := by
    intro h; rw [h] at hxe; apply three_ne hp3; linear_combination hxe
  have hx0 : ratio p v ≠ 0 := div_ne_zero ha hb
  have ho : orderOf (ratio p v) = 3 := by
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hx3) with h|h
    · exact (hx1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hdiv := ZMod.orderOf_dvd_card_sub_one hx0
  rw [ho] at hdiv
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hdiv
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  change p % 6 = 1
  have hle := hp.two_le
  omega

lemma div_iff_ratio {p k : ℕ} [Fact p.Prime] (hk : p ∣ k) {v w : V}
    (hv : Prim k v) (hw : Prim k w) :
    (p : ℤ) ∣ D v w ↔ ratio p v = ratio p w := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ratio, ratio, div_eq_div_iff (zp_data hk hv).2.2 (zp_data hk hw).2.2, D]
  push_cast
  rw [sub_eq_zero, mul_comm (w.1 : ZMod p)]

lemma ratio_distinct {p k : ℕ} [Fact p.Prime] (hk : p ∣ k) {v : V} (hv : Prim k v) :
    ratio p v ≠ ratio p v.swap := by
  have hp3 : p ≠ 3 := by rintro rfl; exact no_three hv hk
  obtain ⟨he, ha, hb⟩ := zp_data hk hv
  intro h
  have hmul : (v.1 : ZMod p) * (v.1 : ZMod p) = (v.2 : ZMod p) * (v.2 : ZMod p) :=
    (div_eq_div_iff hb ha).1 h
  have hsq : (v.1 : ZMod p) ^ 2 = (v.2 : ZMod p) ^ 2 := by simpa [pow_two] using hmul
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
  · rw [h] at he
    exact (mul_ne_zero (three_ne hp3) (pow_ne_zero 2 hb)) (by linear_combination he)
  · rw [h] at he
    exact pow_ne_zero 2 hb (by linear_combination he)

lemma ratio_cases {p k : ℕ} [Fact p.Prime] (hk : p ∣ k) {r v : V}
    (hr : Prim k r) (hv : Prim k v) :
    ratio p v = ratio p r ∨ ratio p v = ratio p r.swap := by
  have h₁ := ratio_poly hk hr
  have h₂ := ratio_poly hk (prim_swap hr)
  have h₃ := ratio_poly hk hv
  have ha : ratio p r + ratio p r.swap + 1 = 0 :=
    (mul_eq_zero.mp (show (ratio p r - ratio p r.swap) * (ratio p r + ratio p r.swap + 1) = 0 by
      linear_combination h₁ - h₂)).resolve_left (sub_ne_zero.mpr (ratio_distinct hk hr))
  have he : (ratio p v - ratio p r) * (ratio p v - ratio p r.swap) = 0 := by
    linear_combination h₃ - h₁ + (ratio p r - ratio p v) * ha
  simpa [mul_eq_zero, sub_eq_zero] using he

def bit (r v : V) (p : ℕ) : Bool := decide ((p : ℤ) ∣ D r v)

lemma D_swap (v w : V) : D v w.swap = -D v.swap w := by simp [D, Prod.swap]

lemma bit_swap {p k : ℕ} [Fact p.Prime] (hk : p ∣ k) {r v : V}
    (hr : Prim k r) (hv : Prim k v) : bit r v.swap p = !(bit r v p) := by
  have hd : (p : ℤ) ∣ D r.swap v ↔ ratio p r.swap = ratio p v := div_iff_ratio hk (prim_swap hr) hv
  have he := div_iff_ratio hk hr hv
  rcases ratio_cases hk hr hv with h|h
  · simp [bit, D_swap, hd, he, h, Ne.symm (ratio_distinct hk hr)]
  · simp [bit, D_swap, hd, he, h, ratio_distinct hk hr]

lemma bit_match {p k : ℕ} [Fact p.Prime] (hk : p ∣ k) {r v w : V}
    (hr : Prim k r) (hv : Prim k v) (hw : Prim k w)
    (h : bit r v p = bit r w p) : (p : ℤ) ∣ D v w := by
  apply (div_iff_ratio hk hv hw).2
  simp only [bit, decide_eq_decide] at h
  rw [div_iff_ratio hk hr hv, div_iff_ratio hk hr hw] at h
  rcases ratio_cases hk hr hv with hv'|hv'
  · exact hv'.trans (h.mp hv'.symm)
  · rcases ratio_cases hk hr hw with hw'|hw'
    · exact ((ratio_distinct hk hr) ((h.mpr hw'.symm).trans hv')).elim
    · exact hv'.trans hw'.symm

lemma cross_dvd {p k e : ℕ} [hp : Fact p.Prime] (hk : p ^ e ∣ k^2) (hpk : p ∣ k)
    {v w : V} (hv : Prim k v) (hw : Prim k w)
    (h : (p : ℤ) ∣ D v w) : ((p : ℤ)^e) ∣ D v w := by
  have hn : ¬ (p : ℤ) ∣ D v.swap w := by
    intro hn
    exact ratio_distinct hpk hv (((div_iff_ratio hpk hv hw).1 h).trans ((div_iff_ratio hpk (prim_swap hv) hw).1 hn).symm)
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  apply hpz.pow_dvd_of_dvd_mul_right e hn
  have hh : D v w * D v.swap w = v.1*v.2*Q w-w.1*w.2*Q v := by simp [Q, D, Prod.swap]; ring
  rw [hh, show Q w = (k:ℤ)^2 from hw.1, show Q v = (k:ℤ)^2 from hv.1]
  have hki : (p : ℤ)^e ∣ (k:ℤ)^2 := by exact_mod_cast hk
  exact dvd_sub (dvd_mul_of_dvd_right hki _) (dvd_mul_of_dvd_right hki _)

lemma lift_match {k : ℕ} (hk : 0 < k) {r a b : V} (hr : Prim k r)
    (ha : Prim k a) (hb : Prim k b)
    (he : ∀ p ∈ k.primeFactors, bit r a p = bit r b p) : (k : ℤ)^2 ∣ D a b := by
  rw [← Nat.cast_pow, Int.natCast_dvd]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p e hp hd
  by_cases he0 : e = 0
  · simp [he0]
  have hpk : p ∣ k := hp.dvd_of_dvd_pow ((dvd_pow_self p he0).trans hd)
  have hmem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, hk.ne'⟩
  let inst : Fact p.Prime := ⟨hp⟩
  have hpc := cross_dvd hd hpk ha hb (bit_match hpk hr ha hb (he p hmem))
  rwa [← Nat.cast_pow, Int.natCast_dvd] at hpc

lemma bool_normal {a b c d : Bool} (h : (a == c) = (b == d)) :
    (c = d → a = b) ∧ (c ≠ d → a = !b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

lemma signature_congr {k : ℕ} {r v w : V} (p₀ : ℕ) (hk : 0 < k)
    (hr : Prim k r) (hv : Prim k v) (hw : Prim k w)
    (h : ∀ p ∈ k.primeFactors.erase p₀,
      (bit r v p == bit r v p₀) = (bit r w p == bit r w p₀)) : Congruent v w := by
  have hnorm (p : ℕ) (hp : p ∈ k.primeFactors) :
      (bit r v p == bit r v p₀) = (bit r w p == bit r w p₀) := by
    by_cases he : p = p₀
    · subst p; simp
    · exact h p (Finset.mem_erase.mpr ⟨he, hp⟩)
  have hm : 0 < (k : ℤ)^2 := sq_pos_of_pos (by exact_mod_cast hk)
  apply oriented_congruent
  by_cases he : bit r v p₀ = bit r w p₀
  · have hd := lift_match hk hr hv hw (fun p hp => (bool_normal (hnorm p hp)).1 he)
    obtain ⟨j,hj⟩ := integral_ratio v w _ hm hv.1 hw.1 hd
    exact ⟨j, Or.inl hj⟩
  · have hd : (k : ℤ)^2 ∣ D v w.swap := by
      apply lift_match hk hr hv (prim_swap hw)
      intro p hp
      obtain ⟨hpp, hpk, _⟩ := Nat.mem_primeFactors.mp hp
      let inst : Fact p.Prime := ⟨hpp⟩
      rw [bit_swap hpk hr hw]
      exact (bool_normal (hnorm p hp)).2 he
    rw [D_swap, dvd_neg] at hd
    obtain ⟨j,hj⟩ := integral_ratio v.swap w _ hm (prim_swap hv).1 hw.1 hd
    exact ⟨j, Or.inr hj⟩

lemma counting {k : ℕ} {r : V} {l : List V} (p₀ : ℕ) (hk : 0 < k)
    (hr : Prim k r) (hq : ∀ v ∈ l, Prim k v)
    (hp : l.Pairwise (fun v w => ¬Congruent v w)) : l.length ≤ 2 ^ (k.primeFactors.erase p₀).card := by
  classical
  let f : Fin l.length → (↥(k.primeFactors.erase p₀) → Bool) := fun i p =>
    bit r (l.get i) p == bit r (l.get i) p₀
  have hf : Function.Injective f := by
    intro i j he
    have h (a b : Fin l.length) (hab : a < b) (he' : f a = f b) : False := by
      apply (List.pairwise_iff_get.mp hp) a b hab
      apply signature_congr p₀ hk hr (hq _ (List.get_mem _ _)) (hq _ (List.get_mem _ _))
      intro p hpm
      exact congrFun he' ⟨p, hpm⟩
    rcases lt_trichotomy i j with hij|hij|hij
    · exact False.elim (h i j hij he)
    · exact hij
    · exact False.elim (h j i hij he.symm)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

lemma bound {k : ℕ} (hk : k.primeFactors.card ≤ 3) : ∃ p₀ : ℕ,
    2 ^ (k.primeFactors.erase p₀).card ≤ 4 := by
  by_cases h : k.primeFactors.Nonempty
  · obtain ⟨p, hp⟩ := h
    refine ⟨p, ?_⟩
    have hlt := Finset.card_erase_lt_of_mem hp
    calc
      2 ^ (k.primeFactors.erase p).card ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4 := rfl
  · exact ⟨0, by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩

end OMA.A387031

open OMA.A387031

theorem OMA.solution : type_of% @OMA.S_oeis_a387031.main := by
  intro k hw
  obtain ⟨l, hl, hs₁, hp, hs⟩ := hw
  obtain ⟨r, hr⟩ : ∃ r ∈ l, True := by
    cases l with
    | nil => exact (hl rfl).elim
    | cons r l => exact ⟨r, by simp, trivial⟩
  obtain ⟨hk, hprim⟩ := step_prim (hs₁ r hr.1)
  have hq : ∀ v ∈ l, Prim k v := fun v hv => (step_prim (hs₁ v hv)).2
  have hlen := small_closed (m := (k : ℤ)^2) (sq_pos_of_pos (by exact_mod_cast hk)) l hl
    (fun v hv => (hq v hv).1) hp hs
  have hcard : 4 ≤ k.primeFactors.card := by
    by_contra! h
    obtain ⟨p₀, hb⟩ := bound (by omega : k.primeFactors.card ≤ 3)
    have hc := counting p₀ hk hprim hq hp
    omega
  refine ⟨hcard, ?_⟩
  intro p h
  obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp h
  exact prime_mod h₁ h₂ hprim
