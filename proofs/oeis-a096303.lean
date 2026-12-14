import OMAStatements.S_oeis_a096303

/-!
# A096303: intersection of binary digit-addition orbits

Synchronization is established on unbounded dyadic scales, starting from
an explicit checked seed. Translation then lowers the drift back to zero.
-/

/- Statement -/
section
namespace OMA.S_oeis_a096303

def Goal : Prop := ∀ n : ℕ, 0 < n →
    ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1

end OMA.S_oeis_a096303
end

/- Basic -/
section
namespace A096303

def W (x : ℕ) : ℕ := (Nat.digits 2 x).sum
def Wz (x : ℤ) : ℤ := ↑(W x.toNat)

def T (c x : ℕ) : ℕ := x + c + W x

def G (j : ℕ) (x : ℤ) : ℤ := x + 1 + Wz x - W j

def GPath (h t : ℕ) (q : ℕ → ℤ) : Prop :=
  ∀ j, h ≤ j → j < t → 0 ≤ q j ∧ q (j+1) = q j + 1 + Wz (q j) - W j

def H (a : ℕ) : ℕ := max (2^40) (8*a)

def R (m : ℕ) : ℕ := 2^50 + 10000*m

def F (m e j : ℕ) (z : ℤ) : ℤ :=
  if 0 ≤ z then z + Wz z - m + W j else z - Wz (-z-1) + W (j-e)

def FPath (m e h t : ℕ) (z : ℕ → ℤ) : Prop :=
  ∀ j, h ≤ j → j < t → z (j+1) = F m e j (z j)

def Sync (m e : ℕ) : Prop :=
  ∃ t : ℕ, 3 ≤ t ∧ t ≤ 2^m ∧ ∃ v : ℤ,
    ∀ z : ℕ → ℤ, |z 3| ≤ ↑(R m) → FPath m e 3 t z → z t = v

def Meet (c N B : ℕ) : Prop :=
  ∃ y : ℕ, y < B ∧ ∀ x : ℕ, x < N → (c = 0 → 0 < x) → ∃ i : ℕ, (T c)^[i] x = y

end A096303
end

/- Weight -/
section
namespace A096303



theorem W_zero : W 0 = 0 := by simp [W]

theorem W_one : W 1 = 1 := by simp [W]

theorem W_div_two (x : ℕ) : W x = x % 2 + W (x / 2) := by
  by_cases h : 0 < x
  · unfold W
    rw [Nat.digits_def' (by decide : 1 < 2) h, List.sum_cons]
  · simp [show x = 0 by omega]

theorem W_pos {x : ℕ} (hx : 0 < x) : 0 < W x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x = 1
    · simp [h, W_one]
    · rw [W_div_two]
      have := ih (x / 2) (by omega) (by omega)
      omega

theorem W_succ (x : ℕ) : W (x+1) ≤ W x + 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x = 0
    · simp [h, W_one]
    · rw [W_div_two (x+1), W_div_two x]
      by_cases he : x % 2 = 0
      · rw [show (x+1)/2 = x/2 by omega]
        omega
      · rw [show (x+1)/2 = x/2+1 by omega]
        have := ih (x/2) (by omega)
        omega

theorem W_join {x : ℕ} (y k : ℕ) (h : x < 2^k) :
    W (y * 2^k + x) = W y + W x := by
  by_cases hy : 0 < y
  · have hl := (Nat.digits_length_le_iff (b := 2) (k := k) (by decide) x).mpr h
    have hd := Nat.digits_append_zeroes_append_digits (b := 2) (n := x)
      (k := k - (Nat.digits 2 x).length) (by decide) hy
    rw [Nat.add_sub_of_le hl, Nat.mul_comm, Nat.add_comm x] at hd
    unfold W
    rw [← hd]
    simp [add_comm]
  · simp [show y = 0 by omega, W_zero]

theorem W_pow (k : ℕ) : W (2^k) = 1 := by
  simpa [W_zero, W_one] using W_join (x := 0) 1 k (by positivity)

theorem W_add_pow (x k : ℕ) : W (x + 2^k) ≤ W x + 1 := by
  have h := Nat.mod_lt x (by positivity : 0 < 2^k)
  have he := Nat.div_add_mod x (2^k)
  rw [Nat.mul_comm] at he
  have hh := W_join (x / 2^k) k h
  rw [he] at hh
  have hh' := W_join (x / 2^k + 1) k h
  rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm, he] at hh'
  have := W_succ (x / 2^k)
  omega



@[simp] theorem Wz_nat (x : ℕ) : Wz (x : ℤ) = W x := by simp [Wz]

theorem Wz_nonneg (x : ℤ) : 0 ≤ Wz x := Int.natCast_nonneg _

theorem Wz_toNat (x : ℤ) : (W x.toNat : ℤ) = Wz x := rfl

theorem W_ltPow {x k : ℕ} (h : x < 2^k) : W x ≤ k := by
  induction k generalizing x with
  | zero =>
    simp at h
    rw [h, W_zero]
  | succ k ih =>
    rw [pow_succ] at h
    have h' := ih (x := x/2) (by omega)
    rw [W_div_two x]
    omega

theorem Wz_ltPow {x : ℤ} {k : ℕ} (h : x < (2^k : ℕ)) : Wz x ≤ k := by
  have hpos : 0 < (2:ℕ)^k := by positivity
  have hh := W_ltPow (x:=x.toNat) (k:=k) (by omega)
  unfold Wz
  omega

theorem W_comp {x k : ℕ} (h : x < 2^k) : W (2^k - 1 - x) + W x = k := by
  induction k generalizing x with
  | zero =>
    simp at h
    simp [h,W_zero]
  | succ k ih =>
    rw [pow_succ] at h ⊢
    have h' := ih (x := x/2) (by omega)
    rw [W_div_two (2^k * 2 - 1 - x), W_div_two x,
      show (2^k * 2 - 1 - x) / 2 = 2^k - 1 - x/2 by omega]
    omega

theorem W_add_pow_eq {x k : ℕ} (h : x < 2^k) : W (2^k+x) = 1+W x := by
  simpa [W_one] using W_join 1 k h

theorem W_pred_pow (k : ℕ) : W (2^k-1) = k := by
  simpa [W_zero] using W_comp (x:=0) (k:=k) (by positivity)

theorem W_mod_le (x k : ℕ) : W (x % 2^k) ≤ W x := by
  have h := W_join (x / 2^k) k (Nat.mod_lt x (by positivity))
  rw [Nat.mul_comm, Nat.div_add_mod] at h
  omega

theorem Wz_join {x : ℤ} (y k : ℕ) (hx : 0 ≤ x) (h : x < (2^k : ℕ)) :
    Wz (↑(y * 2^k : ℕ)+x) = W y + Wz x := by
  have h1 : x.toNat < 2^k := by omega
  have h2 : (↑(y * 2^k : ℕ) + x : ℤ).toNat = y*2^k + x.toNat := by omega
  unfold Wz
  rw [h2, W_join y k h1]
  omega

theorem Wz_comp {x : ℤ} {k : ℕ} (hx : 0 ≤ x) (h : x < (2^k : ℕ)) :
    Wz (↑(2^k:ℕ)-1-x) + Wz x = k := by
  have := W_comp (x:=x.toNat) (k:=k) (by omega)
  unfold Wz
  rw [show (↑(2^k:ℕ)-1-x : ℤ).toNat = 2^k-1-x.toNat by omega]
  omega

end A096303
end

/- Kit -/
section
namespace A096303

/-- The nonnegative path on [a,b] with ascending subtracted weights,
the first weight being W(i). -/
def Up (x : ℕ → ℤ) (a b i : ℕ) : Prop :=
  (∀ j, a ≤ j → j ≤ b → 0 ≤ x j) ∧
  ∀ j, a ≤ j → j < b → x (j+1) ≤ x j + Wz (x j) - W (i + (j-a))

/-- The corresponding descending path; the first weight is W(i). -/
def Down (x : ℕ → ℤ) (a b i : ℕ) : Prop :=
  b ≤ a + i + 1 ∧ (∀ j, a ≤ j → j ≤ b → 0 ≤ x j) ∧
  ∀ j, a ≤ j → j < b → x (j+1) ≤ x j + Wz (x j) - W (i - (j-a))

structure Walls : Prop where
  up : ∀ {x : ℕ → ℤ} {a b i d : ℕ}, a ≤ b → Up x a b i → x a ≤ d → x b ≤ H d
  down : ∀ {x : ℕ → ℤ} {a b i d : ℕ}, a ≤ b → Down x a b i → x a ≤ d → x b ≤ H d
  small : ∀ {x : ℕ → ℤ} {a b i n : ℕ}, 513 ≤ n → a ≤ b → Down x a b i →
    x a ≤ n → x b < 4 * (n:ℤ)

structure LagKit : Prop where
  nonneg : ∀ {q : ℕ → ℤ} {h t : ℕ}, GPath h t q → h ≤ 40 → (h:ℤ) ≤ q h → h ≤ t → 0 ≤ q t
  exactEnd : ∀ {q : ℕ → ℤ} {h m : ℕ}, GPath h (2^m-1) q → h ≤ 40 → (h:ℤ) ≤ q h →
    64 ≤ m → h ≤ 2^m-1 → (∀ i, h ≤ i → i ≤ 2^m-1 → q i < ↑(2^m:ℕ)) →
    q (2^m-1) = ↑(2^m:ℕ) - 1
  early : ∀ {q : ℕ → ℤ} {h m : ℕ}, GPath h (2^m) q → 4*h ≤ 2^m → 64 ≤ m →
    0 ≤ q (2^m) → 8*q (2^m) ≤ 7*↑(2^m:ℕ) ∨ 2*↑(2^m:ℕ) - 5*(m:ℤ) ≤ 2*q (2^m)

end A096303
end

/- PhaseBound -/
section
namespace A096303

theorem last_run {h t : ℕ} {p : ℕ → Prop} (hht : h ≤ t) (ht : p t) :
    ∃ l, h ≤ l ∧ l ≤ t ∧ (l = h ∨ (h < l ∧ ¬p (l-1))) ∧ (∀ j, l ≤ j → j ≤ t → p j) := by
  induction t with
  | zero =>
    exact ⟨0, hht, le_rfl, .inl (by omega), fun j _ hj => by rwa [show j = 0 by omega]⟩
  | succ t ih =>
    by_cases hz : h = t+1
    · exact ⟨t+1, hht, le_rfl, .inl hz.symm, fun j hj hj' => by rwa [show j = t+1 by omega]⟩
    by_cases hp : p t
    · obtain ⟨l, hl, hl', hli, hb⟩ := ih (by omega) hp
      refine ⟨l, hl, by omega, hli, fun j hj hj' => ?_⟩
      rcases Nat.eq_or_lt_of_le hj' with rfl | ht'
      · exact ht
      exact hb _ hj (by omega)
    · exact ⟨t+1, hht, le_rfl, .inr ⟨by omega, by simpa⟩, fun j hj hj' => by rwa [show j = t+1 by omega]⟩

theorem first_bad {h t : ℕ} {p : ℕ → Prop} (hht : h ≤ t) (ht : ¬p t) :
    ∃ l, h ≤ l ∧ l ≤ t ∧ ¬p l ∧ (∀ j, h ≤ j → j < l → p j) := by
  classical
  have ha : ∃ l, h ≤ l ∧ l ≤ t ∧ ¬p l := ⟨t, hht, le_rfl, ht⟩
  obtain ⟨hl, hl', hl''⟩ := Nat.find_spec ha
  exact ⟨_, hl, hl', hl'', fun j hj hj' => by
    by_contra hh
    exact Nat.find_min ha hj' ⟨hj, by omega, hh⟩⟩

theorem H_ge (n : ℕ) : n ≤ H n := by unfold H; omega

theorem H_mono {a b : ℕ} (h : a ≤ b) : H a ≤ H b := by unfold H; omega

theorem FPath.mono {m e h t h' t' : ℕ} {z : ℕ → ℤ} (hp : FPath m e h t z)
    (ha : h ≤ h') (hb : t' ≤ t) : FPath m e h' t' z :=
  fun j hj hj' => hp j (ha.trans hj) (hj'.trans_le hb)

theorem FPath.bound (walls : Walls) {m e h t a : ℕ} {z : ℕ → ℤ}
    (hp : FPath m e h t z) (he : e ≤ h) (hht : h ≤ t) (ht : t ≤ 2^m)
    (hm : m ≤ a) (hz : |z h| ≤ ↑a) : |z t| ≤ ↑(H a)+1 := by
  rw [abs_le] at hz ⊢
  by_cases hzt : 0 ≤ z t
  · obtain ⟨l, hl, hl', hi, hs⟩ := last_run (p := fun i => 0 ≤ z i) hht hzt
    have h0 : z l ≤ a := by
      rcases hi with rfl | ⟨hl0, hl1⟩
      · exact hz.2
      have hr := hp (l-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega), F, if_neg hl1] at hr
      have := W_ltPow (x:=l-1-e) (k:=m) (by omega)
      have := Wz_nonneg (-z (l-1)-1)
      omega
    have hh : Down z l t (2^m-1-l) := by
      refine ⟨by omega, hs, fun j hj hj' => ?_⟩
      have hr := hp j (by omega) hj'
      rw [F, if_pos (hs j hj (by omega))] at hr
      rw [show 2^m-1-l-(j-l) = 2^m-1-j by omega]
      have := W_comp (x:=j) (k:=m) (by omega)
      omega
    have := walls.down hl' hh h0
    omega
  · obtain ⟨l, hl, hl', hi, hs⟩ := last_run (p := fun i => ¬0 ≤ z i) hht hzt
    let x := fun j => -z j-1
    have h0 : x l ≤ a := by
      unfold x
      rcases hi with rfl | ⟨hl0, hl1⟩
      · omega
      have hr := hp (l-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega), F, if_pos (not_not.mp hl1)] at hr
      have := Wz_nonneg (z (l-1))
      omega
    have hh : Up x l t (l-e) := by
      refine ⟨fun j hj hj' => ?_, fun j hj hj' => ?_⟩
      · unfold x
        have := hs j hj hj'
        omega
      · have hr := hp j (by omega) hj'
        rw [F, if_neg (hs j hj (by omega))] at hr
        rw [show l-e+(j-l) = j-e by omega]
        unfold x
        omega
    have hh' := walls.up hl' hh h0
    unfold x at hh'
    omega

end A096303
end

/- Scale -/
section
namespace A096303

def L (n : ℕ) : ℕ := 2^(n/2)
def S (n : ℕ) : ℕ := 2^(n/7)

theorem pow_mono {a b : ℕ} (h : a ≤ b) : (2:ℕ)^a ≤ 2^b :=
  Nat.pow_le_pow_right (by decide) h

theorem S_big {n : ℕ} (hn : 513 ≤ n) :
    2^56 + 100000*n < S n := by
  have aux : ∀ k : ℕ, 73 ≤ k → 2^56 + 1000000*(k+1) < 2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ 2 k]; nlinarith
  have := aux (n/7) (by omega)
  unfold S
  omega

theorem S_huge {n : ℕ} (hn : 513 ≤ n) : H (R n) + 10 < S n := by
  have := S_big hn
  unfold H R
  omega

theorem H3_lt {n : ℕ} (hn : 513 ≤ n) : H (H (H n)) + 10 < S n := by
  have := S_big hn
  unfold H
  omega

theorem L_big {n : ℕ} (hn : 513 ≤ n) : 128*S n ≤ L n := by
  have h := pow_mono (a:=7+n/7) (b:=n/2) (by omega)
  rw [pow_add] at h
  exact h

theorem L_small {n : ℕ} (hn : 513 ≤ n) : 128*L n ≤ 2^n := by
  have h := pow_mono (a:=7+n/2) (b:=n) (by omega)
  rw [pow_add] at h
  exact h

theorem L_mul {n : ℕ} (hn : 513 ≤ n) : 8*((L n+10)*(n+2)) < 2^n := by
  have h := pow_mono (a:=5+n/2+n/7) (b:=n) (by omega)
  rw [pow_add, pow_add] at h
  change 32 * L n * S n ≤ 2^n at h
  have hs := S_big hn
  have hl := L_big hn
  have aux : (L n+10)*(n+2) ≤ (2*L n)*S n :=
    Nat.mul_le_mul (by omega) (by omega)
  have : 0 < L n*S n := Nat.mul_pos (by omega) (by omega)
  nlinarith

theorem Wz_disk {n : ℕ} {x : ℤ} (h : x < (S n : ℤ)) : Wz x ≤ ↑(n/7) :=
  Wz_ltPow h

theorem W_disk {n x : ℕ} (h : x < S n) : W x ≤ n/7 := W_ltPow h

theorem S_small {n : ℕ} (hn : 513 ≤ n) : 16384*S n ≤ 2^n := by
  have := L_big hn
  have := L_small hn
  omega

end A096303
end

/- Late -/
section
namespace A096303

theorem descend {x : ℕ → ℤ} {a b : ℕ} {d : ℤ} (h : a ≤ b)
    (hr : ∀ j, a ≤ j → j < b → x (j+1) ≤ x j - d) :
    x b ≤ x a - ↑(b-a)*d := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 := ih (fun j hj hj' => hr j hj (by omega))
    have h2 := hr b hab (by omega)
    rw [show b+1-a=b-a+1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    omega

theorem GPath.shrink {q : ℕ → ℤ} {h t a b : ℕ}
    (hp : GPath h t q) (ha : h ≤ a) (hb : b ≤ t) : GPath a b q :=
  fun j hj hj' => hp _ (by omega) (by omega)

theorem GPath.toUp {q : ℕ → ℤ} {h t k : ℕ} (hp : GPath h t q)
    (hh : 2^k ≤ h) (ht : t ≤ 2^(k+1)) (hqt : 0 ≤ q t) : Up q h t (h-2^k) := by
  rw [pow_succ] at ht
  refine ⟨fun j hj hj' => ?_, fun j hj hj' => ?_⟩
  · rcases Nat.eq_or_lt_of_le hj' with rfl | h'
    · exact hqt
    exact (hp j hj h').1
  · have e := (hp j hj hj').2
    have hw := W_add_pow_eq (x := j-2^k) (k:=k) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at hw
    rw [show h-2^k+(j-h)=j-2^k by omega]
    omega

/-- A whole late dyadic block would have a tail whose weight exceeds the
current height at every step. -/
theorem Up.cannot_fill {n a k : ℕ} {x : ℕ → ℤ}
    (hn : 513 ≤ n) (hk : n/2-1 ≤ k) (hu : Up x a (a+2^k) 0)
    (hh : ∀ i, a ≤ i → i ≤ a+2^k → x i < ↑(S n)) : False := by
  have hs : S n ≤ 2^k := pow_mono (by omega)
  let b := a+2^k
  let l := b-S n
  have hal : a ≤ l := by dsimp [l,b]; omega
  have hlb : l ≤ b := by dsimp [l]; omega
  have hdec : x b ≤ x l - ↑(b-l)*(1:ℤ) := by
    apply descend hlb
    intro j hj hj'
    have hle := hu.2 j (by omega) hj'
    have hx := Wz_disk (hh j (by omega) (by omega))
    have hc := W_comp (x := j-a) (k:=k) (by dsimp [b] at *; omega)
    have hw := W_disk (n:=n) (x:=2^k-1-(j-a)) (by dsimp [l,b] at *; omega)
    rw [zero_add] at hle
    omega
  have := hh l hal hlb
  have := hu.1 b (by omega) le_rfl
  rw [mul_one] at hdec
  dsimp [l,b] at *
  omega

theorem GPath.late (walls : Walls) {q : ℕ → ℤ} {h t n d : ℕ}
    (hp : GPath h t q) (hn : 513 ≤ n) (hh : L n ≤ h+1) (ht : h ≤ t)
    (hd : d ≤ 4*n) (hhq : q h ≤ ↑d) (hqt : 0 ≤ q t) : q t ≤ ↑(H (H d)) := by
  let k := h.log2
  have hL := L_big hn
  have hS := S_big hn
  have hlo : 2^k ≤ h := Nat.log2_self_le (by omega)
  have hhi : h < 2^(k+1) := Nat.lt_log2_self
  have hq : ∀ j, h ≤ j → j ≤ t → 0 ≤ q j := by
    intro j hj hj'
    rcases Nat.eq_or_lt_of_le hj' with rfl | h'
    · exact hqt
    exact (hp j hj h').1
  have stage1 : ∀ j, h ≤ j → j ≤ t → j ≤ 2^(k+1) → q j ≤ ↑(H d) :=
    fun j hj hj' he => walls.up hj ((hp.shrink le_rfl hj').toUp hlo he (hq j hj hj')) hhq
  by_cases h1 : t ≤ 2^(k+1)
  · have := stage1 t ht le_rfl h1
    have := H_ge (H d)
    omega
  let a := 2^(k+1)
  have ha : h ≤ a := hhi.le
  have hat : a ≤ t := (Nat.lt_of_not_ge h1).le
  have hqa := stage1 a ha hat le_rfl
  have stage2 : ∀ j, a ≤ j → j ≤ t → j ≤ 2^(k+1+1) → q j ≤ ↑(H (H d)) :=
    fun j hj hj' he => walls.up hj
      ((hp.shrink ha hj').toUp (k:=k+1) le_rfl he (hq j (ha.trans hj) hj')) hqa
  by_cases h2 : t ≤ 2^(k+1+1)
  · exact stage2 t hat le_rfl h2
  exfalso
  have he : a+2^(k+1) = 2^(k+1+1) := by rw [pow_succ 2 (k+1)]; unfold a; omega
  have h' : a+2^(k+1) ≤ t := by omega
  have hu := (hp.shrink ha h').toUp (k:=k+1) le_rfl he.le (hq _ (by omega) h')
  rw [show a-2^(k+1) = 0 by unfold a; omega] at hu
  have hk : n/2 ≤ k+1 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (show L n ≤ 2^(k+1) by omega)
  refine hu.cannot_fill hn (by omega) (fun i hi hi' => ?_)
  have := stage2 i hi (by omega) (by omega)
  have := H3_lt hn
  unfold H at *
  omega

end A096303
end

/- Deep -/
section
namespace A096303

theorem down_wall (walls : Walls) {x : ℕ → ℤ} {n a b d i : ℕ} (hn : 513 ≤ n)
    (ha : a ≤ b) (hi : b ≤ a+i+1) (hd : d ≤ H (H n)) (hx : x a ≤ ↑d)
    (hz : ∀ j, a ≤ j → j ≤ b → 0 ≤ x j)
    (hs : ∀ j, a ≤ j → j < b → x j < ↑(2^n:ℕ) →
      x (j+1) ≤ x j + Wz (x j) - W (i-(j-a))) :
    Down x a b i ∧ x b ≤ ↑(H d) := by
  suffices hh : Down x a b i from ⟨hh, walls.down ha hh hx⟩
  induction b, ha using Nat.le_induction with
  | base => exact ⟨hi,hz,fun j hj hj' => by omega⟩
  | succ b hab ih =>
    have hb := ih (by omega) (fun j hj hj' => hz j hj (by omega))
      (fun j hj hj' => hs j hj (by omega))
    refine ⟨hi,hz, fun j hj hj' => ?_⟩
    rcases Nat.eq_or_lt_of_le (show j ≤ b by omega) with rfl | h
    · apply hs j hj hj'
      have := walls.down hab hb hx
      have := H_mono hd
      have := H3_lt hn
      have := S_small hn
      omega
    · exact hb.2.2 j hj h

/-- A small height cannot survive descending weights beginning with n consecutive ones. -/
theorem down_no_full {x : ℕ → ℤ} {n a : ℕ} (hn : 513 ≤ n)
    (hx : x a < ↑(S n)) (hz : ∀ j, a ≤ j → j ≤ a+2^n → 0 ≤ x j)
    (hs : ∀ j, a ≤ j → j < a+2^n → x j < ↑(2^n:ℕ) →
      x (j+1) ≤ x j + Wz (x j) - W (2^n-1-(j-a))) : False := by
  have hs' := S_small hn
  have aux : ∀ j, a ≤ j → j ≤ a + S n → x j + ↑(j-a) ≤ x a := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      intro hj'
      have hi := ih (by omega)
      have h0 := hs j hj (by omega) (by omega)
      have hw := Wz_disk (n:=n) (x:=x j) (by omega)
      have hc := W_comp (x:=j-a) (k:=n) (by omega)
      have he := W_disk (n:=n) (x:=j-a) (by omega)
      omega
  have h1 := aux (a+S n) (by omega) le_rfl
  have h2 := hz (a+S n) (by omega) (by omega)
  omega

/-- Last excursion above Q, projected onto the remaining descending clocks. -/
theorem high_excursion (walls : Walls) {x : ℕ → ℤ} {n a J P : ℕ}
    (hn : 513 ≤ n) (he : P = J + 3 * 2^n) (ha : a ≤ J) (hx : x a ≤ n)
    (hz : ∀ j, a ≤ j → j ≤ J → 0 ≤ x j)
    (hs : ∀ j, a ≤ j → j < J → x j < ↑(2^n:ℕ) →
      x (j+1) ≤ x j + 1 + Wz (x j) - W (P-1-j)) : x J ≤ ↑(H n) := by
  have hnH := H_ge n
  rcases Nat.eq_or_lt_of_le ha with rfl | hlt
  · omega
  let Q := 2^n
  let i := (J-1-a)%Q
  let k := (J-1-a)/Q
  let b := a+i+1
  have hQ : 0 < Q := by unfold Q; positivity
  have hi : i < 2^n := Nat.mod_lt _ hQ
  have hv : k * Q + i = J-1-a := Nat.div_add_mod' _ _
  have hb : b + k*Q = J := by unfold b; omega
  have hab : a ≤ b := by unfold b; omega
  have hbJ : b ≤ J := by omega
  have he' : P = J + 3*Q := he
  have hh : x b ≤ ↑(H n) := by
    refine (down_wall walls (n:=n) (i:=i) hn hab le_rfl (hnH.trans (H_ge _)) hx
      (fun j hj hj' => hz j hj (by omega)) ?_).2
    intro j hj hj' hq
    have hw := hs j hj (by omega) hq
    have eq : P-1-j = (k+3)*2^n+(i-(j-a)) := by
      change P-1-j = (k+3)*Q+(i-(j-a))
      rw [Nat.add_mul]
      dsimp [b] at *
      omega
    rw [eq, W_join _ _ (by omega)] at hw
    have := W_pos (x:=k+3) (Nat.zero_lt_succ _)
    omega
  by_cases hk : k = 0
  · rw [hk, zero_mul, add_zero] at hb
    rwa [← hb]
  have hb' : b+2^n ≤ J := by
    have : Q ≤ k*Q := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk)
    change b + Q ≤ J
    omega
  exfalso
  refine down_no_full (a:=b) (x:=x) hn (by have := H3_lt hn; unfold H at *; omega)
    (fun j hj hj' => hz j (by omega) (by omega)) ?_
  intro j hj hj' hq
  have hw := hs j (by omega) (by omega) hq
  have eq : P-1-j = (k+2)*2^n+(2^n-1-(j-b)) := by
    change j < b+Q at hj'
    change P-1-j = (k+2)*Q+(Q-1-(j-b))
    rw [Nat.add_mul]
    omega
  rw [eq, W_join _ _ (by omega)] at hw
  have := W_pos (x:=k+2) (Nat.zero_lt_succ _)
  omega

end A096303
end

/- Entrance -/
section
namespace A096303

theorem Wz_add_pow_eq {x : ℤ} {k : ℕ} (hx : 0 ≤ x) (h : x < (2^k:ℕ)) :
    Wz (↑(2^k:ℕ)+x) = 1 + Wz x := by
  simpa [W_one] using Wz_join 1 k hx h

theorem init_bounds (walls : Walls) {n m J e : ℕ} {z : ℕ → ℤ}
    (hn : 513 ≤ n) (hm : m = 2^n+n) (he : e ≤ 1)
    (hJ : 2^m = J + 3*2^n) (hp : FPath m e 3 J z) (hz : |z 3| ≤ (R m : ℤ)) :
    ∀ j, 3 ≤ j → j ≤ J →
      (|z j| < 100000*↑(2^n:ℕ) ∧ Wz (z j) ≤ (n:ℤ)+17 ∧ Wz (-z j-1) ≤ (n:ℤ)+17) := by
  intro j hj hj'
  have hs := S_big hn
  have hq := S_small hn
  have hb := (hp.mono le_rfl hj').bound walls (by omega) hj (by omega) (by unfold R; omega) hz
  have hv : |z j| < 100000*↑(2^n:ℕ) := by
    unfold R H at hb
    omega
  refine ⟨hv, ?_, ?_⟩ <;>
    rw [show (n:ℤ)+17 = ↑(n+17:ℕ) by omega] <;>
    apply Wz_ltPow <;> rw [pow_add] <;> rw [abs_lt] at hv <;> omega

theorem entry_low (walls : Walls) {n m J e : ℕ} {z : ℕ → ℤ}
    (hn : 513 ≤ n) (hm : m = 2^n+n) (he : e ≤ 1)
    (hJ : 2^m = J + 3*2^n) (hp : FPath m e 3 J z) (hz : |z 3| ≤ (R m : ℤ)) :
    -(n:ℤ)-2 ≤ z J := by
  have hs := S_big hn
  have hq := S_small hn
  have h8 := pow_mono (a:=n+3) (b:=m) (by omega)
  rw [pow_add] at h8
  let a := J-2^20
  have ha : 3 < a := by dsimp [a]; omega
  have ha' : a ≤ J := by dsimp [a]; omega
  have hstep : ∀ j, a ≤ j → j < J → z j < 0 → -z (j+1) ≤ -z j - ↑(2^n/2:ℕ) := by
    intro j hj hj' hneg
    have hw := (init_bounds walls hn hm he hJ hp hz j (by omega) hj'.le).2.2
    have hpr := hp j (by omega) hj'
    rw [F, if_neg (by omega)] at hpr
    have hc := W_comp (x:=j-e) (k:=m) (by omega)
    have hb := W_ltPow (x:=2^m-1-(j-e)) (k:=n+2) (by rw [pow_add]; dsimp [a] at hj; omega)
    omega
  by_cases hd : 0 ≤ z J
  · omega
  obtain ⟨l,hl,hl',hb,hall⟩ := last_run (p:=fun j => z j < 0) ha' (lt_of_not_ge hd)
  have hu := descend (x:=fun j => -z j) (d:=↑(2^n/2:ℕ)) hl'
    (fun j hj hj' => hstep _ (by omega) hj' (hall j hj hj'.le))
  rcases hb with hla | ⟨hl1,hl2⟩
  · rw [hla] at hu
    have hb := (init_bounds walls hn hm he hJ hp hz a (by omega) ha').1
    rw [abs_lt] at hb
    rw [show J-a=2^20 by dsimp [a]; omega] at hu
    omega
  · have hpr := hp (l-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega), F, if_pos (by omega)] at hpr
    have := Wz_nonneg (z (l-1))
    have hc := W_comp (x:=l-1) (k:=m) (by omega)
    have hb := W_ltPow (x:=2^m-1-(l-1)) (k:=n+2) (by rw [pow_add]; dsimp [a] at hl; omega)
    have hprod := Int.natCast_nonneg ((J-l)*(2^n/2))
    rw [Nat.cast_mul] at hprod
    omega

theorem entry_high (walls : Walls) {n m J e : ℕ} {z : ℕ → ℤ}
    (hn : 513 ≤ n) (hm : m = 2^n+n) (he : e ≤ 1)
    (hJ : 2^m = J + 3*2^n) (hp : FPath m e 3 J z) (hz : |z 3| ≤ (R m : ℤ)) :
    z J ≤ ↑(2^n:ℕ) + ↑(H n) := by
  have hs := S_big hn
  have hq := S_small hn
  have h8 := pow_mono (a:=n+3) (b:=m) (by omega)
  rw [pow_add] at h8
  by_cases h0 : z J < ↑(2^n:ℕ)
  · omega
  obtain ⟨l,hl,hl',hb,hall⟩ := last_run (p:=fun j => ↑(2^n:ℕ) ≤ z j) (show 3 ≤ J by omega) (le_of_not_gt h0)
  have hstart : z l - ↑(2^n:ℕ) ≤ ↑n := by
    rcases hb with rfl | ⟨hl1,hl2⟩
    · have hu := descend (x:=z) (d:=↑(2^n/2:ℕ)) (show 3 ≤ 3+2^20 by decide)
        (fun j hj hj' => by
          have hw := (init_bounds walls hn hm he hJ hp hz j hj (by omega)).2.1
          have hpr := hp j hj (by omega)
          have hj0 := hall j hj (by omega)
          rw [F, if_pos (by omega)] at hpr
          have := W_ltPow (x:=j) (k:=21) (by omega)
          omega)
      have := hall (3+2^20) (by omega) (by omega)
      rw [abs_le] at hz
      unfold R at hz
      omega
    · have hpr := hp (l-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega), F] at hpr
      split at hpr
      · have hw := Wz_ltPow (x:=z (l-1)) (k:=n) (by omega)
        have := W_ltPow (x:=l-1) (k:=m) (by omega)
        omega
      · have hw := Wz_nonneg (-z (l-1)-1)
        have := W_ltPow (x:=l-1-e) (k:=m) (by omega)
        omega
  suffices hlast : z J - ↑(2^n:ℕ) ≤ ↑(H n) by omega
  refine high_excursion (x:=fun j => z j - ↑(2^n:ℕ)) walls hn hJ hl' hstart
    (fun j hj hj' => sub_nonneg.mpr (hall j hj hj')) ?_
  intro j hj hj' hx
  have h := hall j hj hj'.le
  have hpr := hp j (by omega) hj'
  rw [F, if_pos (by omega)] at hpr
  have hw := Wz_add_pow_eq (x:=z j-↑(2^n:ℕ)) (k:=n) (by omega) hx
  rw [show ↑(2^n:ℕ)+(z j-↑(2^n:ℕ))=z j by omega] at hw
  have := W_comp (x:=j) (k:=m) (by omega)
  omega

end A096303
end

/- Prep -/
section
namespace A096303

/-- The three exact alternatives for either of the penultimate two blocks.
The statement for the top spill is weakened to the bounds that will be used. -/
structure Prep (n : ℕ) (q : ℕ → ℤ) : Prop where
  mid : ∀ t, t < 2^n → 0 ≤ q t → q t < ↑(2^n:ℕ) → q (t+1) = G t (q t)
  neg : ∀ t, t < 2^n → q t < 0 → -q t-1 < ↑(2^n:ℕ) →
    -q (t+1)-1 = -q t-1+Wz (-q t-1)-W (2^n-1-t)
  neg_le : ∀ t, t < 2^n → q t < 0 → q (t+1) ≤ n
  high : ∀ t, t < 2^n → ↑(2^n:ℕ) ≤ q t → q t ≤ ↑(2^n:ℕ)+n+1 →
    -(n:ℤ) ≤ q (t+1) ∧ q (t+1) ≤ 4*n ∧ (0 < t → t ≤ 3 → -1 ≤ q (t+1))

def atBlock (n a : ℕ) (z : ℕ → ℤ) : ℕ → ℤ :=
  fun t => ↑(2^n:ℕ)-1-z (a+t)

theorem toPrep {n m h a e : ℕ} {z : ℕ → ℤ}
    (hn : 513 ≤ n) (hm : m = 2^n+n) (he : e ≤ 1) (ha : a = h*2^n)
    (hh : W h = 2^n-1) (hh' : 2^n-2 ≤ W (h-1)) (hhp : 1 ≤ h)
    (hu : a+2^n ≤ 2^m) (hp : FPath m e a (a+2^n) z) : Prep n (atBlock n a z) := by
  have hs := S_big hn
  have hq := S_small hn
  have hr : ∀ t, t < 2^n → z (a+(t+1)) = F m e (a+t) (z (a+t)) :=
    fun t ht => hp (a+t) (by omega) (by omega)
  have hw : ∀ t, t < 2^n → W (a+t) = 2^n-1+W t := by
    intro t ht
    rw [ha, W_join _ _ ht, hh]
  constructor
  · intro t ht hl hb
    have ht' := hr t ht
    unfold atBlock at *
    rw [F, if_pos (by omega), hw t ht] at ht'
    rw [G]
    have := Wz_comp (x:=z (a+t)) (k:=n) (by omega) (by omega)
    omega
  · intro t ht hl hb
    have ht' := hr t ht
    unfold atBlock at *
    rw [F, if_pos (by omega), hw t ht] at ht'
    have hc := W_comp ht
    rw [show -(↑(2^n:ℕ)-1-z (a+t))-1 = z (a+t)-↑(2^n:ℕ) by omega]
    have hz := Wz_add_pow_eq (x:=z (a+t)-↑(2^n:ℕ)) (k:=n) (by omega) (by omega)
    rw [show ↑(2^n:ℕ)+(z (a+t)-↑(2^n:ℕ)) = z (a+t) by omega] at hz
    omega
  · intro t ht hl
    have ht' := hr t ht
    unfold atBlock at *
    rw [F, if_pos (by omega), hw t ht] at ht'
    have := Wz_nonneg (z (a+t))
    omega
  · intro t ht hl hb
    have ht' := hr t ht
    unfold atBlock at *
    rw [F, if_neg (by omega)] at ht'
    have hge : 2^n-1 ≤ W (a+t-e) := by
      by_cases hte : e ≤ t
      · rw [show a+t-e = a+(t-e) by omega, hw _ (by omega)]
        omega
      have heq : a+t-e = (h-1)*2^n+(2^n-1) := by
        have hhq : (h-1)*2^n + 2^n = h*2^n := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hhp]
        omega
      rw [heq, W_join _ _ (by omega), W_pred_pow]
      omega
    have hle := W_ltPow (x:=a+t-e) (k:=m) (by omega)
    have hv := Wz_disk (x:=-z (a+t)-1) (n:=n) (by omega)
    have := Wz_nonneg (-z (a+t)-1)
    refine ⟨by omega, by omega, fun ht1 ht2 => ?_⟩
    have hw' : W (a+t-e) = 2^n-1+W (t-e) := by
      rw [show a+t-e = a+(t-e) by omega, hw _ (by omega)]
    have := W_ltPow (x:=t-e) (k:=2) (by omega)
    omega

namespace Prep

variable {n : ℕ} {q : ℕ → ℤ}

theorem range (p : Prep n q) (hn : 513 ≤ n) (hi : q 0 ≤ ↑(2^n:ℕ)+n+1)
    {t : ℕ} (ht : t ≤ 2^n) : q t ≤ ↑(2^n:ℕ)+n+1 := by
  have hs := S_big hn
  have hq := S_small hn
  induction t with
  | zero => exact hi
  | succ t ih =>
    have hb := ih (by omega)
    by_cases hlo : q t < 0
    · have := p.neg_le t ht hlo
      omega
    by_cases hup : q t < ↑(2^n:ℕ)
    · have h := p.mid t ht (by omega) hup
      rw [G] at h
      have := Wz_ltPow hup
      omega
    have := (p.high t ht (by omega) hb).2.1
    omega

theorem neg_start (p : Prep n q) (hn : 513 ≤ n) (hi : q 0 ≤ ↑(2^n:ℕ)+n+1)
    {t : ℕ} (ht : t < 2^n) (ht' : 0 ≤ q t) : -q (t+1)-1 ≤ n := by
  by_cases hup : q t < ↑(2^n:ℕ)
  · have h := p.mid t ht ht' hup
    rw [G] at h
    have := Wz_nonneg (q t)
    have := W_ltPow ht
    omega
  have := (p.high t ht (by omega) (p.range hn hi ht.le)).1
  omega

theorem neg_action (p : Prep n q)
    {a b : ℕ} (hb : b ≤ 2^n) (hz : ∀ i, a ≤ i → i ≤ b → q i < 0) :
    ∀ i, a ≤ i → i < b → -q i-1 < ↑(2^n:ℕ) →
      -q (i+1)-1 ≤ -q i-1+Wz (-q i-1)-W (2^n-1-a-(i-a)) := by
  intro i hi hi' hl
  rw [show 2^n-1-a-(i-a)=2^n-1-i by omega]
  exact (p.neg i (by omega) (hz i hi hi'.le) hl).le

theorem negative_end (p : Prep n q) (walls : Walls) (hn : 513 ≤ n)
    (hi : q 0 ≤ ↑(2^n:ℕ)+n+1) (hi' : -q 0-1 ≤ ↑(H (H n))) :
    -(4*n:ℤ)-1 ≤ q (2^n) := by
  by_cases hh : 0 ≤ q (2^n)
  · omega
  let x := fun i => -q i-1
  obtain ⟨a,ha,ha',hstart,hall⟩ := last_run (p:=fun i => q i < 0) (Nat.zero_le (2^n)) (lt_of_not_ge hh)
  have hz : ∀ i, a ≤ i → i ≤ 2^n → 0 ≤ x i := by
    intro i hi hi'
    have := hall i hi hi'
    unfold x
    omega
  rcases hstart with rfl | ⟨ha0,ha1⟩
  · exfalso
    have := H3_lt hn
    have hb : x 0 < ↑(S n) := by unfold H at *; unfold x; omega
    refine down_no_full hn hb (by simpa using hz) ?_
    simpa [x] using p.neg_action le_rfl hall
  · have hs : x a ≤ ↑n := by
      have := p.neg_start hn hi (t:=a-1) (by omega) (by omega)
      rwa [Nat.sub_add_cancel ha0] at this
    have hs' := down_wall (x:=x) (n:=n) (i:=2^n-1-a) walls hn ha'
      (by omega) ((H_ge n).trans (H_ge _)) hs hz (p.neg_action le_rfl hall)
    have h' := walls.small hn ha' hs'.1 hs
    unfold x at h'
    omega

end Prep
end A096303
end

/- PrepFirst -/
section
namespace A096303

/-- The alternatives at the start of the second block. -/
def Narrow (n : ℕ) (x : ℤ) : Prop :=
  -(4*n:ℤ)-1 ≤ x ∧ x ≤ ↑(2^n:ℕ)+n+1 ∧
    (8*x ≤ 7*↑(2^n:ℕ) ∨ 2*↑(2^n:ℕ) - 5*(n:ℤ) ≤ 2*x)

namespace Prep

variable {n : ℕ} {q : ℕ → ℤ}

theorem middle (p : Prep n q) {a b : ℕ} (hb : b ≤ 2^n)
    (hall : ∀ j, a ≤ j → j < b → 0 ≤ q j ∧ q j < ↑(2^n:ℕ)) : GPath a b q :=
  fun j hj hj' => ⟨(hall j hj hj').1,
    p.mid j (by omega) (hall j hj hj').1 (hall j hj hj').2⟩

theorem late_end (p : Prep n q) (walls : Walls) (hn : 513 ≤ n)
    {a : ℕ} (ha : L n ≤ a) (ha' : a ≤ 2^n) (hx : q a ≤ 4*(n:ℤ)) :
    q (2^n) ≤ ↑(H (H (H n))) := by
  have hs := H3_lt hn
  have hq := S_small hn
  by_contra hh
  obtain ⟨b,hb,hb',hbad,hall⟩ :=
    first_bad (p:=fun j => q j ≤ ↑(H (H (H n)))) ha' hh
  obtain ⟨l,hl,hl',hstart,hpos⟩ := last_run (p:=fun j => 0 ≤ q j) hb (by omega)
  have h0 : q l ≤ ↑(4*n:ℕ) := by
    rcases hstart with rfl | ⟨hl0,hl1⟩
    · omega
    have h := p.neg_le (l-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    omega
  have hr := p.middle (a:=l) hb' (fun j hj hj' =>
    ⟨hpos j hj hj'.le, by have := hall j (by omega) hj'; omega⟩)
  have h := hr.late walls hn (by omega) hl' le_rfl h0 (by omega)
  unfold H at h hbad
  omega

theorem spill_late (p : Prep n q) (walls : Walls) (hn : 513 ≤ n)
    (hi : q 0 ≤ ↑(2^n:ℕ)+n+1)
    {a : ℕ} (ha : L n ≤ a) (ha' : a < 2^n) (hx : ¬(0 ≤ q a ∧ q a < ↑(2^n:ℕ))) :
    q (2^n) ≤ ↑(H (H (H n))) := by
  by_cases hl : q a < 0
  · exact p.late_end walls hn ha ha'.le (by omega)
  have hu := (p.high a ha' (by omega) (p.range hn hi ha'.le)).2.1
  exact p.late_end walls hn (by omega) ha' hu

theorem first (p : Prep n q) (walls : Walls) (lag : LagKit) (hn : 513 ≤ n)
    (hi : q 0 ≤ ↑(2^n:ℕ)+n+1) (hi' : -q 0-1 ≤ ↑(H (H n))) :
    Narrow n (q (2^n)) := by
  refine ⟨p.negative_end walls hn hi hi', p.range hn hi le_rfl, ?_⟩
  have hq := S_small hn
  by_cases hpos : 0 ≤ q (2^n)
  · by_cases h : ∀ j, L n ≤ j → j < 2^n → 0 ≤ q j ∧ q j < ↑(2^n:ℕ)
    · have hb := L_small hn
      exact lag.early (p.middle le_rfl h) (by omega) (by omega) hpos
    · push Not at h
      obtain ⟨j,hj,hj',hx⟩ := h
      have := p.spill_late walls hn hi hj hj' (by omega)
      have := H3_lt hn
      have := S_small hn
      exact .inl (by omega)
  · exact .inl (by omega)

end Prep
end A096303
end

/- Cert -/
section
namespace A096303.Verify

def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => Nat.add (Nat.mod x 2) (count k (Nat.div x 2))

theorem count_ok {k x : ℕ} (h : x < 2^k) : count k x = W x := by
  induction k generalizing x with
  | zero => simp [count,show x = 0 by simpa using h,W_zero]
  | succ k ih =>
    rw [pow_succ] at h
    rw [count, W_div_two x]
    exact congrArg (Nat.add (x%2)) (ih (x:=x/2) (by omega))

def all (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => all f i && f i

theorem all_at {f : ℕ → Bool} {n k : ℕ} (h : all f n = true) (hk : k < n) :
    f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | h'
    · exact h.2
    exact ih h.1 h'

end A096303.Verify
end

/- SmallEntry -/
section
namespace A096303.Conclude
open Verify

private def smallTest : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | r+1, t, x =>
    if t ≤ x then decide (t ≤ 40 ∧ x ≤ 40)
    else if t ≤ 39 then
      let u := x+1+count 6 x
      let v := count 6 t
      if u < v then decide (v ≤ u+2 ∧ t+1 ≤ 39)
      else smallTest r (t+1) (u-v)
    else false

private theorem smallTest_ok :
    all (fun h => all (smallTest 41 h) h) 6 = true := by decide +kernel

private theorem smallTest_sound {r t x h m : ℕ} {q : ℕ → ℤ}
    (hm : 513 ≤ m) (ht : h ≤ t) (hx : q t = x)
    (run : ∀ i : ℕ, h ≤ i → i ≤ 39 → 0 ≤ q i → q i < ↑(2^m:ℕ) → q (i+1) = G i (q i))
    (ok : smallTest r t x = true) :
    (∃ i : ℕ, h ≤ i ∧ i ≤ 40 ∧ (i:ℤ) ≤ q i ∧ 8*q i ≤ 7*↑(2^m:ℕ)) ∨
    (∃ i : ℕ, h ≤ i ∧ i ≤ 39 ∧ -2 ≤ q i ∧ q i < 0) := by
  have hQ := S_small hm
  have hS := S_big hm
  induction r generalizing t x with
  | zero => simp [smallTest] at ok
  | succ r ih =>
    rw [smallTest] at ok
    split at ok
    · rw [decide_eq_true_eq] at ok
      exact .inl ⟨t, ht, ok.1, by omega, by omega⟩
    split at ok
    · have he := run t ht (by omega) (by omega) (by omega)
      rw [hx, G, Wz_nat] at he
      dsimp only at ok
      rw [count_ok (x:=x) (k:=6) (by omega), count_ok (x:=t) (k:=6) (by omega)] at ok
      split at ok
      · rw [decide_eq_true_eq] at ok
        exact .inr ⟨t+1, by omega, ok.2, by omega, by omega⟩
      exact ih (by omega) (by omega) ok
    · contradiction

theorem small_entry {q : ℕ → ℤ} {h m : ℕ} (hm : 513 ≤ m) (hh : h ≤ 5)
    (h0 : 0 ≤ q h) (h1 : 8*q h ≤ 7*↑(2^m:ℕ))
    (run : ∀ t : ℕ, h ≤ t → t ≤ 39 → 0 ≤ q t → q t < ↑(2^m:ℕ) → q (t+1) = G t (q t)) :
    (∃ t : ℕ, h ≤ t ∧ t ≤ 40 ∧ (t:ℤ) ≤ q t ∧ 8*q t ≤ 7*↑(2^m:ℕ)) ∨
    (∃ t : ℕ, h ≤ t ∧ t ≤ 39 ∧ -2 ≤ q t ∧ q t < 0) := by
  by_cases ht : (h:ℤ) ≤ q h
  · exact .inl ⟨h, le_rfl, by omega, ht, h1⟩
  have oh : all (smallTest 41 h) h = true := all_at (f:=fun j => all (smallTest 41 j) j) (n:=6) smallTest_ok (k:=h) (by omega)
  have ok := all_at oh (k:=(q h).toNat) (by omega)
  exact smallTest_sound hm le_rfl (by omega) run ok

end A096303.Conclude
end

/- Start -/
section
namespace A096303.Prep

variable {n : ℕ} {q : ℕ → ℤ}

theorem early_from_negative (p : Prep n q) (hn : 513 ≤ n) {i : ℕ} (hi : i ≤ 4)
    (hneg : q i < 0) (hneg' : -(4*n:ℤ)-1 ≤ q i)
    (hphase : i=0 ∨ (i=1 ∧ -(n:ℤ) ≤ q i) ∨ -1 ≤ q i) :
    ∃ t : ℕ, t ≤ 5 ∧ 0 ≤ q t ∧ q t ≤ n := by
  have hs := S_big hn
  have hq := S_small hn
  have hex : ∃ j, i ≤ j ∧ j ≤ 5 ∧ ¬ q j < 0 := by
    by_contra hg
    push Not at hg
    have hstep : ∀ j, i ≤ j → j ≤ 5 →
        q i ≤ q j ∧ 6*(q j-q i) ≥ ↑(j-i)*(5*(n:ℤ)+1) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        intro hj'
        obtain ⟨hmono,hrate⟩ := ih (by omega)
        have hr := p.neg j (by omega) (hg j hj (by omega)) (by omega)
        have hw := Wz_disk (n:=n) (x:=-q j-1) (by omega)
        have hc := W_comp (x:=j) (k:=n) (by omega)
        have hb := W_ltPow (x:=j) (k:=3) (by omega)
        rw [show j+1-i = j-i+1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        constructor <;> omega
    have h1 := (hstep 5 (by omega) le_rfl).2
    have h2 := hg 5 (by omega) le_rfl
    rcases hphase with rfl | ⟨rfl,h⟩ | h
    · norm_num at h1
      omega
    · norm_num at h1
      omega
    · have h3 : (0:ℤ) < ↑(5-i:ℕ)*(5*(n:ℤ)+1) :=
        mul_pos (by omega) (by omega)
      omega
  obtain ⟨j,hj,hj',hj0⟩ := hex
  obtain ⟨l,hl,hl',hl0,hall⟩ := first_bad (p:=fun t => q t < 0) hj hj0
  have hil : i < l := by
    by_contra h
    rw [show l=i by omega] at hl0
    contradiction
  have hup := p.neg_le (l-1) (by omega) (hall _ (by omega) (by omega))
  rw [Nat.sub_add_cancel (by omega)] at hup
  exact ⟨l, by omega, by omega, hup⟩

theorem early_to_top (p : Prep n q) (hn : 513 ≤ n)
    (hhigh : 2*↑(2^n:ℕ) - 5*(n:ℤ) ≤ 2*q 0) :
    ∃ i : ℕ, i ≤ 3 ∧ ↑(2^n:ℕ) ≤ q i := by
  have hs := S_big hn
  have hq := S_small hn
  by_contra hg
  push Not at hg
  have hstep : ∀ j, j ≤ 3 →
      q 0 ≤ q j ∧ 6*(q j-q 0) ≥ (j:ℤ)*(5*(n:ℤ)+1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj'
      obtain ⟨hmono,hrate⟩ := ih (by omega)
      have hu := hg j (by omega)
      have hr := p.mid j (by omega) (by omega) hu
      rw [G] at hr
      have hw := Wz_disk (n:=n) (x:=↑(2^n:ℕ)-1-q j) (by omega)
      have hc := Wz_comp (x:=q j) (k:=n) (by omega) hu
      have hb := W_ltPow (x:=j) (k:=2) (by omega)
      rw [Nat.cast_succ, add_mul, one_mul]
      constructor <;> omega
  have h1 := (hstep 3 le_rfl).2
  have h2 := hg 3 le_rfl
  norm_num at h1
  omega

theorem entry (p : Prep n q) (hn : 513 ≤ n) (hi : Narrow n (q 0)) :
    ∃ t : ℕ, t ≤ 5 ∧ 0 ≤ q t ∧ 8*q t ≤ 7*↑(2^n:ℕ) := by
  obtain ⟨hl,hu,hmid|hhigh⟩ := hi
  · by_cases h0 : 0 ≤ q 0
    · exact ⟨0, by decide, h0, hmid⟩
    have := S_big hn
    have := S_small hn
    obtain ⟨t,ht,ht',ht''⟩ := p.early_from_negative hn (i:=0) (by decide) (by omega) hl (.inl rfl)
    exact ⟨t,ht,ht',by omega⟩
  · have := S_big hn
    have := S_small hn
    obtain ⟨i,hi,hi'⟩ := p.early_to_top hn hhigh
    obtain ⟨h1,h2,h3⟩ := p.high i (by omega) hi' (p.range hn hu (by omega))
    by_cases h0 : 0 ≤ q (i+1)
    · exact ⟨i+1,by omega,h0,by omega⟩
    obtain ⟨t,ht,ht',ht''⟩ := p.early_from_negative hn (i:=i+1) (by omega) (by omega) (by omega)
      (by by_cases hh : i=0; · omega
          have := h3 (by omega) hi
          omega)
    exact ⟨t,ht,ht',by omega⟩

theorem start (p : Prep n q) (hn : 513 ≤ n) (hi : Narrow n (q 0)) :
    ∃ t : ℕ, t ≤ 40 ∧ (t:ℤ) ≤ q t ∧ 8*q t ≤ 7*↑(2^n:ℕ) := by
  obtain ⟨i,hi,hl,hu⟩ := p.entry hn hi
  have := S_big hn
  have := S_small hn
  rcases Conclude.small_entry hn hi hl hu (fun t _ ht => p.mid t (by omega)) with
    ⟨t,_,ht,h1,h2⟩ | ⟨t,_,ht,h1,h2⟩
  · exact ⟨t,ht,h1,h2⟩
  have hr := p.neg t (by omega) h2 (by omega)
  have hw := Wz_disk (n:=n) (x:=-q t-1) (by omega)
  have hc := W_comp (x:=t) (k:=n) (by omega)
  have hb := W_ltPow (x:=t) (k:=6) (by omega)
  have hu' := p.neg_le t (by omega) h2
  exact ⟨t+1,by omega,by omega,by omega⟩

end A096303.Prep
end

/- PrepSecond -/
section
namespace A096303.Prep

variable {n : ℕ} {q : ℕ → ℤ}

theorem reach_time (p : Prep n q) (hn : 513 ≤ n)
    {h i : ℕ} (hi : i ≤ 2^n) (hhi : h ≤ i)
    (hh : 8*q h ≤ 7 * ↑(2^n:ℕ))
    (hp : ∀ j, h ≤ j → j < i → 0 ≤ q j ∧ q j < ↑(2^n:ℕ))
    (ht : ↑(2^n:ℕ) ≤ q i) : L n ≤ i := by
  have hu := descend (x:=q) (d:=-↑(n+1:ℕ)) hhi
    (fun j hj hj' => by
      obtain ⟨hl,hr⟩ := hp j hj hj'
      have hmid := p.mid j (by omega) hl hr
      rw [G] at hmid
      have := Wz_ltPow hr
      omega)
  rw [mul_neg, ← Nat.cast_mul] at hu
  by_contra hbad
  have : (i-h)*(n+1) ≤ (L n+10)*(n+2) := Nat.mul_le_mul (by omega) (by omega)
  have := L_mul hn
  omega

theorem second (p : Prep n q) (walls : Walls) (lag : LagKit) (hn : 513 ≤ n)
    (hi : Narrow n (q 0)) :
    q (2^n) = ↑(2^n:ℕ) ∨ |q (2^n)| ≤ ↑(H (H (H n)))+1 := by
  obtain ⟨h,hh,hl,hu⟩ := p.start hn hi
  have hs := S_big hn
  have hq := S_small hn
  by_cases hall : ∀ j, h ≤ j → j < 2^n → 0 ≤ q j ∧ q j < ↑(2^n:ℕ)
  · have hr := p.middle le_rfl hall
    have ht : h ≤ 2^n-1 := by omega
    have hd := lag.exactEnd (m:=n) (hr.shrink le_rfl (by omega))
      hh hl (by omega) ht (fun j hj hj' => (hall j hj (by omega)).2)
    have step := (hr (2^n-1) ht (by omega)).2
    rw [Nat.sub_add_cancel (by omega), hd, W_pred_pow,
      show (↑(2^n:ℕ)-1:ℤ) = ↑(2^n-1:ℕ) by omega, Wz_nat, W_pred_pow] at step
    exact .inl (by omega)
  · push Not at hall
    obtain ⟨j,hj,hj',hj0⟩ := hall
    obtain ⟨i,hi0,hi1,hbad,hgood⟩ := first_bad
      (p:=fun j => 0 ≤ q j ∧ q j < ↑(2^n:ℕ)) hj (by omega)
    have hi2 : i < 2^n := by omega
    have hnneg := lag.nonneg (p.middle hi2.le hgood) hh hl hi0
    have hl' := p.reach_time hn hi2.le hi0 hu hgood (by omega)
    have hu' := p.spill_late walls hn hi.2.1 hl' hi2 hbad
    have hd := p.negative_end walls hn hi.2.1 (by
      have := hi.1
      unfold H
      omega)
    refine .inr ?_
    rw [abs_le]
    unfold H at *
    omega

end A096303.Prep
end

/- LastBlock -/
section
namespace A096303

namespace FinalBlock

variable {D n m e h a : ℕ}

theorem sim_step (hn : n = D+1) (hm : m = 2^n+n)
    (hh : h = 2^(2^n:ℕ)-1) (ha : a = h*2^n)
    {j : ℕ} (hjt : j < 2^D)
    {x : ℤ} (hx : |x| < ↑(2^n:ℕ)) :
    F m e (a+j) (↑(2^n:ℕ)+x) - ↑(2^n:ℕ) = F D 0 j x := by
  have hq := pow_mono (a:=D) (b:=n) (by omega)
  have hw := W_join (x:=j) h n (by omega)
  rw [←ha,show W h = 2^n by rw [hh,W_pred_pow]] at hw
  rw [abs_lt] at hx
  rw [F,if_pos (by omega : (0:ℤ) ≤ ↑(2^n:ℕ)+x),F]
  split
  · have := Wz_add_pow_eq (x:=x) (k:=n) (by omega) (by omega)
    omega
  · have h1 := Wz_comp (x:=-x-1) (k:=n) (by omega) (by omega)
    rw [show (↑(2^n:ℕ)-1-(-x-1):ℤ)=↑(2^n:ℕ)+x by omega] at h1
    rw [Nat.sub_zero]
    omega

theorem speed (hn : n = D+1) {j : ℕ} (hjt : j < 2^D)
    {x : ℤ} (hx : |x| < ↑(2^n:ℕ)) :
    |F D 0 j x| ≤ |x| + (n:ℤ)+n := by
  have hw := W_ltPow hjt
  rw [abs_lt] at hx
  have ha := Wz_ltPow (x:=x) (k:=n) (by omega)
  have hb := Wz_ltPow (x:=-x-1) (k:=n) (by omega)
  have hc := Wz_nonneg (-x-1)
  have hd := Wz_nonneg x
  have hxa : -|x| ≤ x ∧ x ≤ |x| := abs_le.mp le_rfl
  rw [F,abs_le]
  rw [Nat.sub_zero]
  split <;>omega

theorem exceptional (hn : 513 ≤ n) (hm : m = 2^n+n)
    (he : e ≤ 1) (hu : a+2^n = 2^m) :
    |F m e a (-1)-↑(2^n:ℕ)| ≤ (n:ℤ)+2 := by
  have hs := S_big hn
  have ht := S_small hn
  have hq := pow_mono (a:=n+1) (b:=m) (by omega)
  rw [pow_succ] at hq
  have hw := W_comp (x:=a-e) (k:=m) (by omega)
  have h1 := W_ltPow (x:=2^m-1-(a-e)) (k:=n+1) (by rw [pow_succ];omega)
  rw [F, if_neg (by decide : ¬ (0:ℤ) ≤ -1),
    show -(-1:ℤ)-1=(↑(0:ℕ):ℤ) by decide,Wz_nat,W_zero,abs_le]
  omega

end FinalBlock

theorem last_block (walls : Walls) {D n m e h a : ℕ} (hD : 512 ≤ D)
    (hn : n = D+1) (hm : m = 2^n+n) (he : e ≤ 1) (hh : h = 2^(2^n:ℕ)-1)
    (ha : a = h*2^n) (hu : a+2^n = 2^m) (sync : Sync D 0) :
    ∃ t : ℕ, 3 ≤ t ∧ t ≤ 2^D ∧ ∃ v : ℤ, ∀ z : ℕ → ℤ,
      (z a = -1 ∨ |z a-↑(2^n:ℕ)| ≤ ↑(H (H (H n)))+2) →
      FPath m e a (a+t) z → z (a+t) = v := by
  obtain ⟨t,ht,ht',v,hv⟩ := sync
  refine ⟨t,ht,ht',↑(2^n:ℕ)+v,?_⟩
  intro z z0 hp
  let x := fun j => z (a+j)-↑(2^n:ℕ)
  have hs : 513 ≤ n := by omega
  have hsize := S_small hs
  have hdist := S_huge hs
  have hcap : H (H (H n)) + 2 + 6*n ≤ R D := by unfold H R;omega
  have hfar : H (R D)+1 < 2^n := by
    have : R D ≤ R n := by unfold R;omega
    have := H_mono this
    omega
  have hinit : R D < 2^n := by have := H_ge (R D);omega
  have step (j : ℕ) (hj : j < t) (hx : |x j| < ↑(2^n:ℕ)) :
      x (j+1) = F D 0 j (x j) := by
    have h1 := FinalBlock.sim_step (e:=e) hn hm hh ha (j:=j) (by omega) hx
    rw [show (↑(2^n:ℕ)+x j:ℤ)=z (a+j) by dsimp only [x];omega] at h1
    dsimp only [x]
    rw [←Nat.add_assoc,hp (a+j) (by omega) (by omega)]
    exact h1
  have bound (j : ℕ) (hj : j ≤ 3) (h1 : 1 ≤ j) :
      |x j| ≤ ↑(H (H (H n)))+2 + ↑(j*(2*n):ℕ) := by
    induction j,h1 using Nat.le_induction with
    | base =>
      rcases z0 with h|h
      · have hc := FinalBlock.exceptional hs hm he hu
        dsimp only [x]
        rw [hp a le_rfl (by omega), h]
        omega
      · have h0 : |x 0| ≤ ↑(H (H (H n)))+2 := by simpa [x] using h
        rw [show (1:ℕ)=0+1 by rfl,step 0 (by omega) (by omega)]
        have := FinalBlock.speed (j:=0) (x:=x 0) hn (by omega) (by omega)
        omega
    | succ j hj' ih =>
      have h2 := ih (by omega)
      have h3 := Nat.mul_le_mul_right (2*n) (show j ≤ 3 by omega)
      have hx : |x j| < ↑(2^n:ℕ) := by omega
      rw [step j (by omega) hx,Nat.succ_mul]
      have := FinalBlock.speed (j:=j) hn (by omega) hx
      omega
  have h3 : |x 3| ≤ ↑(R D) := by have := bound 3 le_rfl (by omega);omega
  have trail (j : ℕ) (hj : 3 ≤ j) (hjt : j ≤ t) : FPath D 0 3 j x := by
    induction j,hj using Nat.le_induction with
    | base => intro i h1 h2;omega
    | succ j hj ih =>
      have h := ih (by omega)
      intro i hi hij
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl|hlt
      · have hh := h.bound walls (by omega) hj (by omega) (by unfold R;omega) h3
        exact step i (by omega) (by omega)
      · exact h i hi hlt
  have hxt := hv x h3 (trail t ht le_rfl)
  dsimp only [x] at hxt
  omega

end A096303
end

/- Recursive -/
section
namespace A096303

private theorem last_weights {k B : ℕ} (hB : B = 2^k) (hb : 4 ≤ B) :
    W (B-3) = k-1 ∧ W (B-2) = k-1 ∧
    k-2 ≤ W (B-3-1) ∧ k-2 ≤ W (B-2-1) := by
  have h1 := W_comp (x:=1) (k:=k) (by omega)
  have h2 := W_comp (x:=2) (k:=k) (by omega)
  have h3 := W_comp (x:=3) (k:=k) (by omega)
  rw [← hB, W_one, show B-1-1=B-2 by omega] at h1
  rw [← hB, show W 2=1 by simpa using W_pow 1, show B-1-2=B-3 by omega] at h2
  rw [← hB, show W 3=2 by decide, show B-1-3=B-4 by omega] at h3
  rw [show B-3-1=B-4 by omega, show B-2-1=B-3 by omega]
  omega

private theorem clock_scale {n m B : ℕ} (hm : m = 2^n+n) (hb : B=2^(2^n:ℕ)) (hB : 4 ≤ B) :
    2^m = (B-3)*2^n + 3*2^n ∧
    (B-3)*2^n + 2^n = (B-2)*2^n ∧
    (B-2)*2^n + 2^n = (B-1)*2^n ∧
    (B-1)*2^n + 2^n = 2^m := by
  have h : 2^m = B*2^n := by rw [hm,pow_add,←hb]
  rw [h, ← Nat.add_mul, show B-3+3=B by omega]
  refine ⟨rfl, ?_, ?_, ?_⟩ <;>
    rw [← Nat.succ_mul] <;> congr 1 <;> omega

theorem recursive_at (walls : Walls) (lag : LagKit) {D n m e : ℕ} (hD : 512 ≤ D)
    (hn : n = D+1) (hm : m = 2^n+n) (sync : Sync D 0) (he : e ≤ 1) : Sync m e := by
  have hn' : 513 ≤ n := by omega
  have hq := S_small hn'
  have hs := S_big hn'
  let B := 2^(2^n:ℕ)
  let a := (B-3)*2^n
  let b := (B-2)*2^n
  let c := (B-1)*2^n
  have hB : 4 ≤ B := pow_mono (a:=2) (b:=2^n) (by omega)
  obtain ⟨w1,w2,w3,w4⟩ := last_weights (k:=2^n) rfl hB
  have clocks : 2^m = a+3*2^n ∧ a+2^n=b ∧ b+2^n=c ∧ c+2^n=2^m :=
    clock_scale hm rfl hB
  obtain ⟨ha,hb,hc,hd⟩ := clocks
  have ha' : 3 ≤ a := by
    have h := pow_mono (a:=n+3) (b:=m) (by omega)
    rw [pow_add] at h
    omega
  obtain ⟨t,ht,ht',v,hv⟩ := last_block walls (a:=c) hD hn hm he rfl rfl hd sync
  have htd : t ≤ 2^n := ht'.trans (pow_mono (by omega))
  refine ⟨c+t,by omega,by omega,v,?_⟩
  intro z hz hp
  have hi := hp.mono le_rfl (show a ≤ c+t by omega)
  have hlow := entry_low walls hn' hm he ha hi hz
  have hupp := entry_high walls hn' hm he ha hi hz
  have hp1 := toPrep (a:=a) (h:=B-3) hn' hm he rfl w1 w3 (by omega)
    (by omega) (hp.mono ha' (by omega))
  have hp2 := toPrep (a:=b) (h:=B-2) hn' hm he rfl w2 w4 (by omega)
    (by omega) (hp.mono (by omega) (by omega))
  have hmid := hp1.first walls lag hn' (by unfold atBlock; rw [add_zero]; omega)
    (by unfold atBlock; rw [add_zero]; have := H_ge (H n); omega)
  have eq : atBlock n a z (2^n) = atBlock n b z 0 := by
    unfold atBlock
    rw [hb,add_zero]
  rw [eq] at hmid
  have hlast := hp2.second walls lag hn' hmid
  apply hv z _ (hp.mono (by omega) le_rfl)
  unfold atBlock at hlast
  rw [hc] at hlast
  rcases hlast with hh | hh
  · exact .inl (by omega)
  rw [abs_le] at hh
  exact .inr (by rw [abs_le]; omega)

theorem recursive (walls : Walls) (lag : LagKit) :
    ∀ D : ℕ, 512 ≤ D → Sync D 0 → ∀ e : ℕ, e ≤ 1 → Sync (2^(D+1)+(D+1)) e :=
  fun _ hD hs _ he => recursive_at walls lag hD rfl rfl hs he

end A096303
end

/- Drift -/
section
namespace A096303.Conclude

def Hits (c x y : ℕ) : Prop := ∃ i : ℕ, (T c)^[i] x = y

theorem here (c x : ℕ) : Hits c x x := ⟨0,rfl⟩

theorem Hits.next {c x y : ℕ} (h : Hits c x y) : Hits c x (T c y) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i+1, Function.iterate_succ_apply' _ _ _⟩

theorem Hits.trans {c x y z : ℕ} (h₁ : Hits c x y) (h₂ : Hits c y z) : Hits c x z := by
  obtain ⟨i,rfl⟩ := h₁
  obtain ⟨j,rfl⟩ := h₂
  exact ⟨j+i, Function.iterate_add_apply _ _ _ _⟩

theorem crossing {c x B : ℕ} (hb : x < B) (hp : c = 0 → 0 < x) :
    ∃ a, Hits c x a ∧ a < B ∧ B ≤ T c a := by
  suffices aux : ∀ r t : ℕ, Hits c x t → x ≤ t → t < B → B ≤ t+r →
      ∃ a, Hits c x a ∧ a < B ∧ B ≤ T c a from aux B x (here _ _) le_rfl hb (by omega)
  intro r
  induction r with
  | zero => intro t _ _ _ _; omega
  | succ r ih =>
    intro t ht hx hh hr
    by_cases h : B ≤ T c t
    · exact ⟨t,ht,hh,h⟩
    · have lt : t < T c t := by
        unfold T
        by_cases h0 : c = 0
        · have := W_pos (x:=t) (by have := hp h0;omega)
          omega
        · omega
      exact ih _ ht.next (by omega) (by omega) (by omega)

theorem Hits.lift {d k x y : ℕ} (h : Hits d x y) (hd : 1 ≤ d) (hy : y < 2^k) :
    Hits (d-1) (2^k+x) (2^k+y) := by
  obtain ⟨i,rfl⟩ := h
  induction i with
  | zero => exact here _ _
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at hy ⊢
    have hx : (T d)^[i] x < 2^k := by
      change (T d)^[i] x + d + W ((T d)^[i] x) < 2^k at hy
      omega
    have he : 2^k + T d ((T d)^[i] x) = T (d-1) (2^k+(T d)^[i] x) := by
      let z := (T d)^[i] x
      change 2^k + (z + d + W z) = 2^k + z + (d-1) + W (2^k+z)
      rw [W_add_pow_eq hx]; unfold z; omega
    rw [he];exact (ih hx).next

theorem smaller {d k : ℕ} (hd : 1 ≤ d) (h : Meet d (k+d) (2^k)) :
    Meet (d-1) (2^k) (2^(k+1)) := by
  obtain ⟨y,hy,hh⟩ := h
  refine ⟨2^k+y,by rw [pow_succ];omega,?_⟩
  intro x hx hx'
  obtain ⟨a,ha,ha',hB⟩ := crossing (c:=d-1) hx hx'
  have hk := W_ltPow ha'
  have he : T (d-1) a - 2^k < k+d := by unfold T;omega
  have hv : Hits d (T (d-1) a - 2^k) y := hh _ he (by omega)
  have hz := hv.lift hd hy
  rw [Nat.add_sub_of_le hB] at hz
  exact ha.next.trans hz

theorem pow_lower {k : ℕ} (hk : 3 ≤ k) : 2*k < 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ];omega

theorem lower {d k : ℕ} (hd : 0 < d) (hk : 3 ≤ k) (hdk : d ≤ k)
    (h : Meet d (k+d) (2^k)) : ∃ B, Meet 0 (2^k) B := by
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    have hm : Meet d (2^k) (2^(k+1)) := smaller hd h
    by_cases he : d = 0
    · exact ⟨_, by simpa [he] using hm⟩
    · obtain ⟨y,hy,Hm⟩ := hm
      have mn : Meet d (k+1+d) (2^(k+1)) :=
        ⟨y,hy,fun x hx => Hm x (by have := pow_lower hk;omega)⟩
      obtain ⟨B,z,hz,hz'⟩ := ih (by omega) (by omega) (by omega) mn
      exact ⟨B,z,hz,fun x hx => hz' x (lt_of_lt_of_le hx (pow_mono (by omega)))⟩

def drift (m : ℕ) := 2^m - m - 2
def Square (m : ℕ) := 2^m * 2^m
def Physical : Prop := ∀ m : ℕ, 513 ≤ m → Sync m 1 →
    Meet (drift m) (Square m) (5*Square m)

theorem largeness {m : ℕ} (hm : 513 ≤ m) : 2*m+3 ≤ drift m := by
  have := S_big hm
  have := S_small hm
  unfold drift; omega

theorem reduce_square {m : ℕ} (hm : 513 ≤ m)
    (h : Meet (drift m) (Square m) (5*Square m)) :
    ∃ B, Meet 0 (2^(drift m)) B := by
  obtain ⟨y,hy,hY⟩ := h
  have hlarge := largeness hm
  apply lower (d:=drift m) (by omega) (by omega) le_rfl
  have hpow : 2 < 2^m := by have := Nat.lt_two_pow_self (n:=m);omega
  have h1 : drift m + drift m ≤ Square m := by
    have := Nat.mul_le_mul_right (2^m) (show 2 ≤ 2^m by omega)
    unfold Square drift;omega
  have h2 : 5*Square m ≤ 2^(drift m) := by
    apply le_trans _ (pow_mono hlarge)
    unfold Square
    rw [show 2*m+3 = m+m+3 by omega,pow_add,pow_add]
    omega
  exact ⟨y,lt_of_lt_of_le hy h2, fun x hx => hY x (lt_of_lt_of_le hx h1)⟩

def Recursion : Prop :=
  ∀ D : ℕ, 512 ≤ D → Sync D 0 → ∀ e : ℕ, e ≤ 1 → Sync (2^(D+1)+(D+1)) e

theorem via_physical (ph : Physical) (seed : Sync 512 0) (recursive : Recursion) :
    OMA.S_oeis_a096303.Goal := by
  have big : ∀ n : ℕ, ∃ D : ℕ, 512 ≤ D ∧ n ≤ D ∧ Sync D 0 := by
    intro n
    induction n with
    | zero => exact ⟨512,le_rfl,by omega,seed⟩
    | succ n ih =>
      obtain ⟨D,hD,hD',s⟩ := ih
      have pos : 0 < (2:ℕ)^D := by positivity
      exact ⟨_,by omega,by omega,recursive D hD s 0 (by decide)⟩
  intro n hn
  obtain ⟨D,hD,hD',s⟩ := big n
  let m := 2^(D+1)+(D+1)
  have pos : 0 < (2:ℕ)^D := by positivity
  have hm : 513 ≤ m := by unfold m; omega
  have sm : Sync m 1 := recursive D hD s 1 le_rfl
  obtain ⟨B,y,_,hh⟩ := reduce_square hm (ph m hm sm)
  have hmax : n < 2^(drift m) := by
    have := largeness hm
    have hm' : n ≤ m := by unfold m; omega
    have := Nat.lt_two_pow_self (n:=drift m)
    omega
  obtain ⟨i,hi⟩ := hh n hmax (fun _=>hn)
  obtain ⟨j,hj⟩ := hh 1 (by omega) (by omega)
  have e : OMA.S_oeis_a096303.step = T 0 := by
    funext x; simp [T,W,OMA.S_oeis_a096303.step]
  exact ⟨i,j,by rw [e,hi,hj]⟩

end A096303.Conclude
end

/- Clock -/
section
namespace A096303.Conclude

/-- Boundary of row j in block b, using integer coordinates. -/
def tick (m b j : ℕ) : ℤ := ↑((b*2^m+j)*2^m : ℕ)

theorem tick_succ (m b j : ℕ) : tick m b (j+1) = tick m b j + ↑(2^m:ℕ) := by
  unfold tick
  rw [← Nat.add_assoc, Nat.add_mul, one_mul, Int.natCast_add]

theorem tick_end (m b : ℕ) : tick m b (2^m) = tick m (b+1) 0 := by
  unfold tick
  rw [Nat.add_mul b 1, one_mul, add_zero]

theorem tick_start (m b : ℕ) : tick m b 0 = ↑(b*Square m:ℕ) := by
  unfold tick Square
  rw [add_zero,mul_assoc]

def Seen (m b x j : ℕ) (z : ℤ) : Prop :=
  ∃ y : ℕ, Hits (drift m) x y ∧ (y : ℤ) = tick m b j + z

structure Clock (m b x h : ℕ) (z : ℕ → ℤ) : Prop where
  seen : ∀ j, h ≤ j → Seen m b x j (z j)
  step : ∀ j, h ≤ j → z (j+1) = z j - m - 2 + Wz (tick m b j + z j)

variable {m b x h t j : ℕ} {z : ℕ → ℤ} {v : ℤ}

theorem Seen.track (s : Seen m b x h v) (hm : 513 ≤ m) :
    ∃ z, Clock m b x h z ∧ z h = v := by
  obtain ⟨y,hy,eq⟩ := s
  let w := fun j : ℕ => (T (drift m))^[j-h] y
  refine ⟨fun j => ↑(w j)-tick m b j, ⟨?_,?_⟩,?_⟩
  · intro j _
    exact ⟨w j,hy.trans ⟨j-h,rfl⟩, by omega⟩
  · intro j hj
    have h₁ : w (j+1) = T (drift m) (w j) := by
      unfold w
      rw [show j+1-h=j-h+1 by omega,Function.iterate_succ_apply']
    have h₂ : Wz (tick m b j + (↑(w j)-tick m b j)) = ↑(W (w j)) := by
      simp [Wz]
    change ↑(w (j+1)) - tick m b (j+1) =
      (↑(w j) - tick m b j) - m - 2 + Wz (tick m b j + (↑(w j)-tick m b j))
    rw [h₁,h₂,tick_succ]
    have e : m+2 ≤ 2^m := by have := S_big hm;have := S_small hm; omega
    rw [T]
    unfold drift;omega
  · have hw : w h = y := by simp [w]
    change ↑(w h)-tick m b h=v
    omega

theorem Seen.bump (s : Seen m b x (2^m) v) : Seen m (b+1) x 0 v := by
  unfold Seen at *
  rwa [tick_end] at s

theorem splitW (b : ℕ) (hj : j < 2^m) (hv : 0 ≤ v) (hv' : v < ↑(2^m:ℕ)) :
    Wz (tick m b j + v) = ↑(W b) + W j + Wz v := by
  unfold tick
  rw [Wz_join _ _ hv hv',W_join _ _ hj, Int.natCast_add]

theorem Clock.plus (c : Clock m b x h z) (hj : h ≤ j) (hj' : j < 2^m)
    (hz : 0 ≤ z j) (hP : z j < ↑(2^m:ℕ)) :
    z (j+1) = z j - m - 2 + W b + W j + Wz (z j) := by
  rw [c.step _ hj,splitW b hj' hz hP]; omega

theorem Clock.minus (c : Clock m b x h z) (hj : h ≤ j) (hj0 : 1 ≤ j)
    (hj' : j ≤ 2^m) (hz : z j < 0) (hP : -↑(2^m:ℕ) ≤ z j) :
    z (j+1) = z j - 2 + W b + W (j-1) - Wz (-z j-1) := by
  have hi := tick_succ m b (j-1)
  rw [Nat.sub_add_cancel hj0] at hi
  have eq : tick m b j + z j = tick m b (j-1) + (↑(2^m:ℕ) - 1 - (-z j-1)) := by omega
  have he := Wz_comp (x:=-z j-1) (k:=m) (by omega) (by omega)
  rw [c.step _ hj,eq,splitW b (by omega) (by omega) (by omega)]
  omega

theorem Clock.before (c : Clock m (b+1) x 0 z) (hb : W b = 1)
    (hz : z 0 < 0) (hP : -↑(2^m:ℕ) ≤ z 0) :
    z 1 = z 0 + m - 1 - Wz (-z 0-1) := by
  have hp : 1 ≤ 2^m := Nat.two_pow_pos m
  have hi := tick_succ m b (2^m-1)
  rw [Nat.sub_add_cancel hp,tick_end] at hi
  have eq : tick m (b+1) 0 + z 0 = tick m b (2^m-1) + (↑(2^m:ℕ) - 1 - (-z 0-1)) := by omega
  have he := Wz_comp (x:=-z 0-1) (k:=m) (by omega) (by omega)
  have hc := c.step 0 le_rfl
  rw [eq,splitW b (by omega) (by omega) (by omega),hb,W_pred_pow] at hc
  simpa using (show z (0+1) = z 0 + m - 1 - Wz (-z 0-1) by omega)

def back (z : ℕ → ℤ) (j : ℕ) : ℤ := -z (j+1)-1

theorem Clock.grow (c : Clock m b x h z) (hb : W b = 1)
    (hj : h ≤ j+1) (hj' : j < 2^m) (hl : 0 ≤ back z j) (hr : back z j < ↑(2^m:ℕ)) :
    back z (j+1) = G j (back z j) := by
  unfold back at *
  have e := c.minus hj (by omega) (by omega) (by omega) (by omega)
  rw [hb,Nat.add_sub_cancel] at e
  unfold G;omega

theorem two : W 2 = 1 := by simpa using W_pow 1
theorem three : W 3 = 2 := by rw [W_div_two]; norm_num [W_one]

theorem Clock.rowhit (c : Clock m b x h z) (hj : h ≤ j+1) :
    Seen m b x j (↑(2^m:ℕ)-1-back z j) := by
  obtain ⟨a,ha,he⟩ := c.seen _ hj
  rw [tick_succ] at he
  exact ⟨a,ha,by unfold back; omega⟩

theorem Lines {m : ℕ} (hm : 513 ≤ m) :
    (m:ℕ) * 100 < S m ∧ H (H m)+1 < S m ∧ 128*L m ≤ 2^m ∧
      128*S m ≤ L m ∧ 16384*S m ≤ 2^m := by
  have hz := S_big hm
  have hc := H3_lt hm
  have hg := H_ge (H (H m))
  exact ⟨by omega,by omega,L_small hm,L_big hm,S_small hm⟩

end A096303.Conclude
end

/- ClockLate -/
section
namespace A096303.Conclude

variable {m b x h t j : ℕ} {z : ℕ → ℤ} {v : ℤ}

def Strip (m : ℕ) (v : ℤ) : Prop := -↑(H (H m)) - 1 ≤ v ∧ v < 4*(m:ℤ)

theorem Clock.late (c : Clock m b x h z) (w : Walls) (hm : 513 ≤ m)
    (hb : W b = 1) (hh : L m ≤ h) (ht : h ≤ t) (ht' : t ≤ 2^m)
    (init : -↑m-1 ≤ z h ∧ z h ≤ ↑m) : Strip m (z t) := by
  obtain ⟨hm1,hm2,hL,hL',hS⟩ := Lines hm
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have inrange : ∀ i, h ≤ i → i < t → -↑(2^m:ℕ) ≤ z i ∧ z i < ↑(2^m:ℕ) := by
      intro i hi hi'
      have hi'' := ih i hi' hi (by omega)
      unfold Strip at hi'';omega
    unfold Strip
    by_cases hz : 0 ≤ z t
    · obtain ⟨l,hl,hl',hs,he⟩ := last_run (p:=fun i=>0 ≤ z i) ht hz
      have hs' : z l ≤ m := by
        rcases hs with rfl|⟨hs₁,hs₂⟩
        · exact init.2
        have hstep := c.minus (j:=l-1) (by omega) (by omega) (by omega)
          (by simpa using hs₂) (inrange (l-1) (by omega) (by omega)).1
        rw [Nat.sub_add_cancel (show 1 ≤ l by omega),hb] at hstep
        have := W_ltPow (x:=l-1-1) (k:=m) (by omega)
        have := Wz_nonneg (-z (l-1)-1)
        omega
      have path : Down z l t (2^m-1-l) := by
        refine ⟨by omega,he,?_⟩
        intro i hi hi'
        have hstep := c.plus (j:=i) (by omega) (by omega) (he i hi (by omega))
          (inrange i (by omega) hi').2
        have := W_comp (x:=i) (k:=m) (by omega)
        rw [show 2^m-1-l-(i-l)=2^m-1-i by omega]
        omega
      exact ⟨by omega,w.small hm hl' path hs'⟩
    · obtain ⟨l,hl,hl',hs,he⟩ := last_run (p:=fun i=>z i < 0) ht (lt_of_not_ge hz)
      have hs' : back z (l-1) ≤ ↑m := by
        unfold back
        rw [Nat.sub_add_cancel (by omega : 1 ≤ l)]
        rcases hs with rfl|⟨hs₁,hs₂⟩
        · omega
        have hstep := c.plus (j:=l-1) (by omega) (by omega) (by simpa using hs₂)
          (inrange (l-1) (by omega) (by omega)).2
        rw [Nat.sub_add_cancel (show 1 ≤ l by omega),hb] at hstep
        have := Wz_nonneg (z (l-1));omega
      have path : GPath (l-1) (t-1) (back z) := by
        intro i hi hi'
        have hi₀ : 0 ≤ back z i := by
          have := he (i+1) (by omega) (by omega);unfold back;omega
        have hi₁ : back z i < ↑(2^m:ℕ) := by
          have := inrange (i+1) (by omega) (by omega);unfold back;omega
        exact ⟨hi₀,c.grow hb (by omega) (by omega) hi₀ hi₁⟩
      have eq : back z (t-1) = -z t-1 := by unfold back; rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
      have hh' := path.late w hm (by omega) (by omega) (by omega) hs' (by omega)
      omega

theorem after_late (w : Walls) (hm : 513 ≤ m) (hb : W b = 1)
    (s : Seen m b x j v) (hj : L m ≤ j) (hj' : j ≤ 2^m)
    (hl : -↑m-1 ≤ v) (hr : v ≤ ↑m) : ∃ a, Seen m (b+1) x 0 a ∧ Strip m a := by
  obtain ⟨z,c,rfl⟩ := s.track hm
  exact ⟨_,(c.seen _ hj').bump,c.late w hm hb hj hj' le_rfl ⟨hl,hr⟩⟩

end A096303.Conclude
end

/- FirstBlock -/
section
namespace A096303.Conclude

variable {m b x h a j : ℕ} {z : ℕ → ℤ}

def Inside (m : ℕ) (q : ℤ) : Prop := 0 ≤ q ∧ q < ↑(2^m:ℕ)

theorem Clock.runOrExit (c : Clock m b x h z) (hb : W b = 1) (ha : h ≤ a+1)
    (start : Inside m (back z a)) :
    (GPath a (2^m) (back z) ∧ ∀ i, a ≤ i → i ≤ 2^m → Inside m (back z i)) ∨
    ∃ j, a ≤ j ∧ j < 2^m ∧ GPath a (j+1) (back z) ∧
      Inside m (back z j) ∧ ¬Inside m (back z (j+1)) ∧
      ∀ i, a ≤ i → i ≤ j → Inside m (back z i) := by
  classical
  by_cases hv : ∀ i, a ≤ i → i ≤ 2^m → Inside m (back z i)
  · refine .inl ⟨?_,hv⟩
    intro i hi hP
    obtain ⟨hl,hr⟩ := hv _ hi (by omega)
    exact ⟨hl,c.grow hb (by omega) hP hl hr⟩
  · push Not at hv
    obtain ⟨i,hi,hP,hn⟩ := hv
    obtain ⟨u,hu,hu',fail,before⟩ := first_bad (p:=fun j => Inside m (back z j)) hi hn
    have neu : a ≠ u := by intro e; apply fail; rwa [← e]
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, u=j+1 := ⟨u-1,by omega⟩
    refine .inr ⟨j,by omega,by omega,?_,before j (by omega) (by omega),fail,
        fun i hi hi' => before i hi (by omega)⟩
    intro v hv hv'
    obtain ⟨hl,hr⟩ := before v hv hv'
    exact ⟨hl,c.grow hb (by omega) (by omega) hl hr⟩

def Gap (m : ℕ) (v : ℤ) : Prop :=
  Strip m v ∨ (8*(v+1) ≥ ↑(2^m:ℕ) ∧ v < ↑(2^m:ℕ))

theorem Clock.first_scan (c : Clock m 1 x (L m+1) z) (walls : Walls)
    (lag : LagKit) (hm : 513 ≤ m) (hs : Inside m (back z (L m))) :
    ∃ v, Seen m 2 x 0 v ∧ Gap m v := by
  obtain ⟨hm1,hm2,hL,hL',hS⟩ := Lines hm
  rcases c.runOrExit W_one (by omega) hs with ⟨path,hpos⟩|⟨j,hj,hp,path,inside,bad,_⟩
  · obtain ⟨hl,hr⟩ := hpos _ (by omega) le_rfl
    refine ⟨_,(c.rowhit (j:=2^m) (by omega)).bump,?_⟩
    rcases lag.early path (by omega) (by omega) hl with h1|h2
    · exact .inr ⟨by omega,by omega⟩
    · exact .inl (by unfold Strip;omega)
  · obtain ⟨hl,hr⟩ := inside
    have eq := (path j hj (by omega)).2
    have hq := Wz_ltPow (k:=m) hr
    have hi := W_ltPow hp
    have hw := Wz_nonneg (back z j)
    have endgame : ∀ {i : ℕ} {v : ℤ}, L m ≤ i → i ≤ 2^m → Seen m 1 x i v →
        -↑m-1 ≤ v → v ≤ ↑m → ∃ a, Seen m 2 x 0 a ∧ Gap m a := by
      intro i v hi hi' hv hvl hvr
      obtain ⟨y,hy,hY⟩ := after_late walls hm W_one hv hi hi' hvl hvr
      exact ⟨y,hy,.inl hY⟩
    by_cases neg : back z (j+1) < 0
    · by_cases last : j+1=2^m
      · apply endgame (by omega) (by omega) (c.seen (j+1) (by omega))
        · have : z (j+1) = -back z j-1 := by unfold back;omega
          omega
        · have : z (j+1) = -back z j-1 := by unfold back;omega
          omega
      · have : z (j+1+1) = -back z (j+1)-1 := by unfold back;omega
        exact endgame (by omega) (by omega) (c.seen (j+1+1) (by omega)) (by omega) (by omega)
    · unfold Inside at bad
      exact endgame (by omega) (by omega) (c.rowhit (j:=j+1) (by omega)) (by omega) (by omega)

theorem Seen.retime {j:ℕ} {v:ℤ} (s : Seen m b x j v) :
    Seen m b x (j+1) (v-↑(2^m:ℕ)) := by
  obtain ⟨a,ha,eq⟩ := s
  exact ⟨a,ha,by rw [tick_succ];omega⟩

theorem first_block (walls : Walls) (lag : LagKit) (hm : 513 ≤ m)
    (hx : x < Square m) : ∃ v, Seen m 2 x 0 v ∧ Gap m v := by
  obtain ⟨hm1,hm2,hL,hL',hS⟩ := Lines hm
  let B := (1*2^m+L m)*2^m
  have hB : x < B := by
    have hb : Square m ≤ B := by
      unfold Square B
      exact Nat.mul_le_mul_right _ (by omega)
    exact lt_of_lt_of_le hx hb
  have hB' : B ≤ 2^(m+m+1) := by
    unfold B
    rw [pow_succ,pow_add]
    calc
      _ ≤ (2*2^m)*2^m := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hp := largeness hm
  obtain ⟨u,hu,hu',hu''⟩ := crossing (c:=drift m) hB (by omega)
  have hw := W_ltPow (lt_of_lt_of_le hu' hB')
  let y := T (drift m) u
  let r := (y:ℤ)-↑B
  have yr : 0 ≤ r ∧ r < ↑(2^m:ℕ)+(m:ℤ) := by
    change B ≤ y at hu''
    have hy : y < B+2^m+m := by unfold y T drift;omega
    unfold r;omega
  have s : Seen m 1 x (L m) r :=
    ⟨y,hu.next,by change (y:ℤ) = (B:ℤ)+((y:ℤ)-B);omega⟩
  by_cases big : ↑(2^m:ℕ) ≤ r
  · obtain ⟨w,hw,hs⟩ := after_late walls hm W_one s.retime (by omega)
      (by omega) (by omega) (by omega)
    exact ⟨w,hw,.inl hs⟩
  · obtain ⟨z,c,eq⟩ := s.retime.track hm
    exact c.first_scan walls lag hm (by unfold Inside back;omega)

end A096303.Conclude
end

/- Regular -/
section
namespace A096303.Conclude

variable {m x h a j : ℕ} {z : ℕ → ℤ}

theorem slow_cross {q : ℕ → ℤ} (hm : 513 ≤ m) (h : a ≤ j)
    (hp : GPath a (j+1) q) (inb : ∀ i, a ≤ i → i ≤ j → q i < ↑(2^m:ℕ))
    (start : 8*q a ≤ 7*↑(2^m:ℕ)) (last : ↑(2^m:ℕ) ≤ q (j+1)) :
    L m ≤ j+1 := by
  by_contra! early
  have rise := descend (x:=q) (a:=a) (b:=j+1) (d:=-↑(m+2:ℕ)) (by omega) (by
    intro i hi hi'
    have eq := (hp i hi hi').2
    have hw := Wz_ltPow (inb i hi (by omega))
    omega)
  have bound := Nat.mul_le_mul_right (m+2) (show j+1-a ≤ L m+10 by omega)
  have hL := L_mul hm
  rw [mul_neg,←Int.natCast_mul] at rise
  omega

theorem Clock.regular (c : Clock m 2 x h z) (walls : Walls) (lag : LagKit)
    (hm : 513 ≤ m) (ha : h ≤ a+1) (ha' : a ≤ 40)
    (start : (a:ℤ) ≤ back z a) (cheap : 8*back z a ≤ 7*↑(2^m:ℕ)) :
    ∃ v, Seen m 3 x 0 v ∧ Strip m v := by
  obtain ⟨hm1,hm2,hL,hL',hS⟩ := Lines hm
  rcases c.runOrExit two ha (a:=a) (by unfold Inside;omega) with
    ⟨path,hpos⟩ | ⟨j,hj,hj',path,inside,bad,prior⟩
  · have he := lag.exactEnd (q:=back z) (m:=m) (path.shrink le_rfl (by omega))
      ha' start (by omega) (by omega) (fun i hi hi' => (hpos i hi (by omega)).2)
    have eq := (path (2^m-1) (by omega) (by omega)).2
    have hw : Wz (back z (2^m-1)) = ↑m := by
      have hc := Wz_comp (x:=0) (k:=m) le_rfl (by omega)
      have hr : Wz 0 = 0 := by simp [Wz,W_zero]
      rw [he];simpa [hr] using hc
    rw [Nat.sub_add_cancel (show 1 ≤ 2^m by omega),W_pred_pow,hw] at eq
    have hv := (hpos _ (by omega) le_rfl).2
    omega
  · have hq := lag.nonneg path ha' start (by omega)
    have hb : ↑(2^m:ℕ) ≤ back z (j+1) := by unfold Inside at bad;omega
    have hbe : ∀ i, a ≤ i → i ≤ j → back z i < ↑(2^m:ℕ) := by
      intro i hi hi'
      exact (prior i hi (by omega)).2
    have hs := slow_cross hm hj path hbe cheap hb
    have eq := (path j hj (by omega)).2
    have hw := Wz_ltPow inside.2
    have := inside.2
    exact after_late walls hm two (c.rowhit (j:=j+1) (by omega)) hs
      (by omega) (by omega) (by omega)

theorem Clock.initial (c : Clock m 2 x h z) (walls : Walls) (lag : LagKit)
    (hm : 513 ≤ m) (ha : h ≤ a+1) (ha' : a ≤ 5)
    (start : 0 ≤ back z a) (cheap : 8*back z a ≤ 7*↑(2^m:ℕ)) :
    ∃ v, Seen m 3 x 0 v ∧ Strip m v := by
  obtain ⟨hm1,hm2,hL,hL',hS⟩ := Lines hm
  rcases small_entry hm ha' start cheap (fun t ht ht' hl hr =>
      c.grow two (by omega) (by omega) hl hr) with
    ⟨t,ht,ht',hl,hr⟩ | ⟨t,ht,ht',hl,hr⟩
  · exact c.regular walls lag hm (by omega) ht' hl hr
  · have tiny : 0 ≤ z (t+1) ∧ z (t+1) ≤ 1 := by unfold back at hl hr;omega
    have eq := c.plus (j:=t+1) (by omega) (by omega) tiny.1 (by omega)
    rw [two] at eq
    have h1 := W_ltPow (x:=t+1) (k:=6) (by omega)
    have h2 := Wz_ltPow (x:=z (t+1)) (k:=1) (by omega)
    have h3 := Wz_nonneg (z (t+1))
    exact c.regular (a:=t+1) walls lag hm (by omega) (by omega)
      (by unfold back;omega) (by unfold back;omega)

theorem Clock.becomes_negative (c : Clock m 2 x h z) (hm : 513 ≤ m)
    (h0 : h ≤ a) (ha : a ≤ 1) (hl : 0 ≤ z a) (hr : z a < 4*(m:ℤ)) :
    ∃ i, a ≤ i ∧ i ≤ 5 ∧ 0 ≤ back z i ∧ back z i ≤ ↑m := by
  obtain ⟨hm1,hm2,hL,hL',hS⟩ := Lines hm
  let d : ℤ := ↑m-↑(m/7:ℕ)-3
  have hd : 4*(m:ℤ) < 5*d := by unfold d;omega
  have hp : ∀ i, a ≤ i → i < a+5 → 0 ≤ z i → z i < 4*(m:ℤ) →
      -↑m-1 ≤ z (i+1) ∧ z (i+1) ≤ z i-d := by
    intro i hi hi' hzl hzr
    have hw := W_ltPow (x:=i) (k:=3) (by omega)
    have hv := Wz_disk (n:=m) (x:=z i) (by omega)
    have hq := Wz_nonneg (z i)
    have he := c.plus (j:=i) (by omega) (by omega) hzl (by omega)
    rw [two] at he
    unfold d;omega
  have bound : ∀ t, a ≤ t → t ≤ a+5 → (∀ i, a ≤ i → i < t → 0 ≤ z i) →
      z t < 4*(m:ℤ) := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => exact fun _ _ => hr
    | succ i hi ih =>
      intro hi' s
      have hh := ih (by omega) (fun j hj hj' => s j hj (by omega))
      have hh' := hp i hi hi' (s i hi (by omega)) hh
      omega
  have fail : ¬ ∀ i, a ≤ i → i ≤ a+5 → 0 ≤ z i := by
    intro good
    have he := descend (x:=z) (a:=a) (b:=a+5) (d:=d) (by omega) (by
      intro j hj hj'
      exact (hp j hj hj' (good _ hj (by omega))
        (bound j hj (by omega) (fun i hi hi' => good _ hi (by omega)))).2)
    rw [Nat.add_sub_cancel_left] at he
    have := good (a+5) (by omega) le_rfl
    norm_num at he;omega
  push Not at fail
  obtain ⟨j,hj,hj',hj''⟩ := fail
  obtain ⟨u,hu,hu',hbad,good⟩ := first_bad (p:=fun i => 0 ≤ z i) hj (by omega)
  have neq : a ≠ u := by intro e;apply hbad;rwa [←e]
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, u=i+1 := ⟨u-1,by omega⟩
  have hb := bound i (by omega) (by omega) (fun k hk hk' => good k hk (by omega))
  have he := hp i (by omega) (by omega) (good i (by omega) (by omega)) hb
  exact ⟨i,by omega,by omega,by unfold back;omega,by unfold back;omega⟩

end A096303.Conclude
end

/- BlockThree -/
section
namespace A096303.Conclude
variable {m x t : ℕ} {z : ℕ → ℤ}

theorem Clock.phase (c : Clock m 3 x 0 z) (walls : Walls) (hm : 513 ≤ m)
    (start : Strip m (z 0)) (ht : 1 ≤ t) (ht' : t ≤ 2^m) :
    FPath m 1 1 t z ∧ |z t| ≤ ↑(R m) ∧ z t < ↑(2^m:ℕ) := by
  obtain ⟨hm1,hm2,hL,hL',hS⟩ := Lines hm
  let a := H (H m)+2
  have ha : m ≤ a := by unfold a H;omega
  have ha' : H a+1 ≤ R m := by unfold a H R; omega
  have hp : R m < 2^m := by have := S_big hm; unfold R;omega
  have h₁ : |z 1| ≤ ↑a := by
    rw [abs_le];unfold Strip at start
    by_cases hz : 0 ≤ z 0
    · have he := c.plus (j:=0) le_rfl (by omega) hz (by omega)
      rw [three,W_zero,Nat.zero_add] at he
      have hw := Wz_ltPow (x:=z 0) (k:=m) (by omega)
      have := Wz_nonneg (z 0)
      have : 4*m ≤ a := by unfold a H;omega
      omega
    · have he := c.before (b:=2) two (by omega) (by omega)
      have hw := Wz_ltPow (x:=-z 0-1) (k:=m) (by omega)
      have := Wz_nonneg (-z 0-1)
      unfold a;omega
  have bound : ∀ i : ℕ, 1 ≤ i → i ≤ 2^m → FPath m 1 1 i z → |z i| ≤ ↑(R m) := by
    intro i hi hi' path
    have := path.bound walls le_rfl hi hi' ha h₁;omega
  have path : FPath m 1 1 t z := by
    induction t,ht using Nat.le_induction with
    | base => intro i _ _;omega
    | succ j hj ih =>
      have pre := ih (by omega)
      have hh := bound j hj (by omega) pre
      rw [abs_le] at hh
      intro i hi hj'
      by_cases he : i=j
      · subst i;unfold F;split
        · rename_i hz
          have he := c.plus (j:=j) (by omega) (by omega) hz (by omega)
          rw [three] at he;omega
        · have he := c.minus (j:=j) (by omega) hj (by omega) (by omega) (by omega)
          rw [three] at he;omega
      · exact pre i hi (by omega)
  have htR := bound t ht ht' path
  exact ⟨path,htR,by rw [abs_le] at htR;omega⟩

theorem converge (walls : Walls) (hm : 513 ≤ m) (sync : Sync m 1)
    (entry : ∀ x, x < Square m → ∃ z, Seen m 3 x 0 z ∧ Strip m z) :
    Meet (drift m) (Square m) (5*Square m) := by
  obtain ⟨t,ht,ht',v,hv⟩ := sync
  have all : ∀ x, x < Square m → Seen m 3 x t v ∧ v < ↑(2^m:ℕ) := by
    intro x hx
    obtain ⟨a,seen,ha⟩ := entry x hx
    obtain ⟨z,c,rfl⟩ := seen.track hm
    obtain ⟨path,_,hP⟩ := c.phase walls hm ha (show 1 ≤ t by omega) ht'
    have h3 := (c.phase walls hm ha (t:=3) (by decide) (by omega)).2.1
    rw [← hv z h3 (path.mono (by omega) le_rfl)]
    exact ⟨c.seen _ (by omega),hP⟩
  have hp : 0 < Square m := by unfold Square; positivity
  obtain ⟨⟨y,_,eq⟩,lt⟩ := all 0 hp
  have right : tick m 3 t ≤ ↑(4*Square m:ℕ) := by
    rw [←tick_start,←tick_end m 3]
    unfold tick
    exact Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (by omega))
  have side : 2^m ≤ Square m := by
    unfold Square
    exact Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨y,by omega,?_⟩
  intro x hx _
  obtain ⟨a,hit,he⟩ := (all x hx).1
  rwa [show y = a by omega]

end A096303.Conclude
end

/- Physical -/
section
namespace A096303.Conclude

variable {m x : ℕ}

theorem second_block (walls : Walls) (lag : LagKit) (hm : 513 ≤ m) (hx : x < Square m) :
    ∃ v, Seen m 3 x 0 v ∧ Strip m v := by
  obtain ⟨hm1,hm2,hL,hL',hS⟩ := Lines hm
  obtain ⟨v,at₀,s⟩ := first_block walls lag hm hx
  rcases s with strip | ⟨hl,hr⟩
  · obtain ⟨z,c,rfl⟩ := at₀.track hm
    unfold Strip at strip
    have from_positive : ∀ a : ℕ, a ≤ 1 → 0 ≤ z a → z a < 4*(m:ℤ) →
        ∃ v, Seen m 3 x 0 v ∧ Strip m v := by
      intro a ha hzl hzr
      obtain ⟨i,hi,hi',hl,hr⟩ := c.becomes_negative hm (by omega) ha hzl hzr
      exact c.initial walls lag hm (by omega) hi' hl (by omega)
    by_cases hz : 0 ≤ z 0
    · exact from_positive 0 (by decide) hz strip.2
    · have he := c.before (b:=1) W_one (by omega) (by omega)
      have hw := Wz_ltPow (x:=-z 0-1) (k:=m) (by omega)
      have hw' := Wz_nonneg (-z 0-1)
      by_cases hz' : 0 ≤ z 1
      · exact from_positive 1 le_rfl hz' (by omega)
      · exact c.initial (a:=0) walls lag hm (by decide) (by decide)
          (by unfold back;simp only [Nat.zero_add];omega) (by unfold back;simp only [Nat.zero_add];omega)
  · obtain ⟨z,c,hz⟩ := at₀.retime.track hm
    exact c.initial (a:=0) walls lag hm (by decide) (by decide)
      (by unfold back;omega) (by unfold back;omega)

theorem physical (walls : Walls) (lag : LagKit) : Physical :=
  fun _ hm hs => converge walls hm hs (fun _ hx => second_block walls lag hm hx)

theorem main (walls : Walls) (lag : LagKit) (seed : Sync 512 0)
    (recursive : ∀ D : ℕ, 512 ≤ D → Sync D 0 → ∀ e : ℕ, e ≤ 1 →
      Sync (2^(D+1)+(D+1)) e) : OMA.S_oeis_a096303.Goal :=
  via_physical (physical walls lag) seed recursive

end A096303.Conclude
end

/- WallKit -/
section
namespace A096303

def Envelope (n d h e : ℕ) (w : ℕ → ℕ) : Prop :=
  ∃ v : ℕ → ℕ, v n ≤ v 0 ∧ (∀ j, j ≤ n → d ≤ v j ∧ v j ≤ h) ∧
    ∀ j x, j < n → x ≤ v j → x + W x + e ≤ v (j+1) + w j

structure WallCalc : Prop where
  up : Envelope 4096 256 530 0 W
  d16 : Envelope 256 16 24 0 (fun j => W (255-j))
  d256 : Envelope 256 256 301 0 (fun j => W (255-j))
  tail : ∃ v : ℕ → ℕ, (∀ j, j ≤ 256 → 301 ≤ v j ∧ v j < 1024) ∧
    ∀ j x, j < 256 → x ≤ v j → x + W x + 1 ≤ v (j+1) + W (255-j)

end A096303
end

/- LagBase -/
section
namespace A096303.Lag

def Cliff (u m : ℕ) : Prop := ∃ d : ℕ, u = (2*d+1)*2^m

variable {u v m k : ℕ}

theorem Cliff.pow (m : ℕ) : Cliff (2^m) m := ⟨0, by simp⟩

theorem Cliff.min (hu : Cliff u m) : 2^m ≤ u := by
  obtain ⟨d,rfl⟩ := hu
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem Cliff.dv (hu : Cliff u m) {k : ℕ} (hk : k ≤ m) : 2^k ∣ u := by
  obtain ⟨d,rfl⟩ := hu
  exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hk) _

theorem Cliff.eq (hu : Cliff u m) (hv : Cliff u k) : m = k := by
  suffices ∀ {a b : ℕ}, Cliff u a → Cliff u b → a ≤ b by
    have hl := this hu hv
    have := this hv hu
    omega
  intro a b h1 h2
  by_contra! h
  have h' := h1.dv (show b+1 ≤ a by omega)
  obtain ⟨d,rfl⟩ := h2
  obtain ⟨j,hj⟩ := h'
  rw [pow_succ, Nat.mul_assoc, Nat.mul_comm (2^b)] at hj
  have := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^b) hj
  omega

theorem gap {a b d : ℕ} (ha : d ∣ a) (hb : d ∣ b) (hlt : a < b) : a+d ≤ b := by
  have := Nat.le_of_dvd (by omega : 0 < b-a) (Nat.dvd_sub hb ha)
  omega

theorem cliff_between (x y : ℕ) (hlt : x < y) :
    ∃ u m, Cliff u m ∧ x < u ∧ u ≤ y ∧ u ≤ x + 2^m ∧ y < u + 2^m := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases h : x/2 < y/2
    · obtain ⟨u,m,⟨d,hd⟩,h1,h2,h3,h4⟩ := ih (y/2) (by omega) (x/2) h
      refine ⟨u*2,m+1,⟨d,by rw [hd,pow_succ,Nat.mul_assoc]⟩, ?_⟩
      rw [pow_succ]
      omega
    · exact ⟨y,0,⟨x/2,by simp; omega⟩,hlt,le_rfl,by simp; omega,by simp⟩

def w (m : ℕ) (x : ℤ) : ℤ :=
  if 0 ≤ x then 1 + Wz x else (m:ℤ) - Wz (-x-1)

theorem Cliff.weight (hu : Cliff u m) {x : ℤ}
    (lo : -↑(2^m:ℕ) ≤ x) (hi : x < ↑(2^m:ℕ)) :
    Wz (u+x) = Wz u - 1 + w m x := by
  obtain ⟨d,rfl⟩ := hu
  have hh : W (2*d+1) = W (2*d) + 1 := by
    rw [W_div_two (2*d+1),W_div_two (2*d)]
    rw [show (2*d+1)/2 = d by omega, show 2*d/2 = d by omega]
    omega
  have hw : W ((2*d+1)*2^m) = W (2*d+1) := by
    simpa [W_zero] using (W_join (x:=0) (2*d+1) m (by positivity))
  unfold w
  rw [Wz_nat,hw]
  split
  · rw [Wz_join _ _ (by assumption) hi]
    omega
  · have hc := Wz_comp (x:=-x-1) (k:=m) (by omega) (by omega)
    rw [show (↑((2*d+1)*2^m:ℕ)+x:ℤ) = ↑(2*d*2^m:ℕ)+(↑(2^m:ℕ)-1-(-x-1)) by
      rw [Nat.add_mul, Nat.one_mul]
      omega, Wz_join _ _ (by omega) (by omega)]
    omega

theorem Cliff.step (hu : Cliff u m) {x : ℤ} {t : ℕ}
    (xa : (u:ℤ) - ↑(2^m:ℕ) ≤ x) (xb : x < (u:ℤ) + ↑(2^m:ℕ))
    (ta : u ≤ t + 2^m) (tb : t < u + 2^m) :
    x + 1 + Wz x - W t - u = (x-u) + 1 + w m (x-u) - w m (t-u) := by
  have a := hu.weight (x:=x-u) (by omega) (by omega)
  have b := hu.weight (x:=(t:ℤ)-u) (by omega) (by omega)
  rw [show (u:ℤ)+(x-u)=x by omega] at a
  rw [show (u:ℤ)+((t:ℤ)-u)=t by omega, Wz_nat] at b
  omega

theorem w_range {x : ℤ} (ha : -↑(2^m:ℕ) ≤ x) (hb : x < ↑(2^m:ℕ)) :
    0 ≤ w m x ∧ w m x ≤ (m:ℤ)+1 := by
  unfold w
  split
  · have := Wz_nonneg x
    have := Wz_ltPow hb
    omega
  · have := Wz_nonneg (-x-1)
    have := Wz_ltPow (k:=m) (x:=-x-1) (by omega)
    omega

theorem cross (t : ℕ) (x : ℤ) (hx : (t:ℤ) < x) :
    ∃ u m, Cliff u m ∧ t < u ∧ (u:ℤ) ≤ x ∧
      x + 1 + Wz x - W t = x + 2 - m + Wz (x-u) + W (u-t-1) := by
  obtain ⟨u,m,hu,h1,h2,h3,h4⟩ := cliff_between t x.toNat (by omega)
  have st := hu.step (x:=x) (t:=t) (by omega) (by omega) h3 (by omega)
  simp only [w,if_pos (show 0 ≤ x-u by omega),if_neg (show ¬ 0 ≤ (t:ℤ)-u by omega)] at st
  rw [show -((t:ℤ)-u)-1 = ↑(u-t-1:ℕ) by omega, Wz_nat] at st
  exact ⟨u,m,hu,h1,by omega,by omega⟩

theorem last {p : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (ha : p a) (hb : ¬ p b) :
    ∃ j, a ≤ j ∧ j < b ∧ p j ∧ ∀ i, j < i → i ≤ b → ¬p i := by
  classical
  let j := Nat.findGreatest p b
  have h1 : a ≤ j := Nat.le_findGreatest hab ha
  have h2 : p j := Nat.findGreatest_spec hab ha
  have h3 : j ≤ b := Nat.findGreatest_le b
  exact ⟨j,h1,lt_of_le_of_ne h3 (by intro e; exact hb (e ▸ h2)),h2,
    fun i hi hil hip => (not_lt.mpr (Nat.le_findGreatest hil hip)) hi⟩

def Anchor (q : ℕ → ℤ) (h t : ℕ) : Prop :=
  0 ≤ q t ∧ ∃ u m, Cliff u m ∧ 3 ≤ m ∧ (t:ℤ)-q t ≤ 3*m ∧
    (m < 64 → u ≤ t+m ∧ t ≤ u+5) ∧
    (64 ≤ m → u ≤ t+m+4 ∧ t ≤ u+40 ∧ (∃ j, h ≤ j ∧ j ≤ t ∧ (u:ℤ) ≤ q j) ∧
       (u=t → 2*((t:ℤ)-q t) ≤ 5*m))

end A096303.Lag
end

/- LagKit -/
section
namespace A096303.Lag

structure Bounds : Prop where
  gen : ∀ {x : ℕ → ℤ} {a b i d : ℕ}, a ≤ b → Down x a b i → x a ≤ d → x b ≤ H d
  b16 : ∀ {x : ℕ → ℤ} {a b i : ℕ}, a ≤ b → Down x a b i → x a ≤ 16 → x b ≤ 24
  b256 : ∀ {x : ℕ → ℤ} {a b i : ℕ}, a ≤ b → Down x a b i → x a ≤ 256 → x b ≤ 301

def Tail : Prop :=
  ∀ {q:ℕ→ℤ} {V M k:ℕ}, Cliff V M → k ≤ M → 9 ≤ k → GPath (V-2^k) V q →
    (∀ i, V-2^k ≤ i → i ≤ V → (V:ℤ)-↑(2^M:ℕ) ≤ q i ∧ q i < i) →
      ↑(2^k:ℕ) ≤4*((V:ℤ)-q V)

structure Calc : Prop where
  small : ∀ {q:ℕ→ℤ} {u m j t : ℕ}, Cliff u m → 3 ≤ m → m < 64 →
    GPath j t q → j < t → j < u → (u:ℤ) ≤ q j → q j < (j:ℤ)+m →
    (m = 6 → j+1 = u → q j ≠ (u:ℤ)) → (∀ i, j < i → i ≤ t → q i < i) →
    0 ≤ q t ∧ (t:ℤ)-q t ≤ 3*m ∧ t ≤ u+5
  tiny : ∀ {q:ℕ→ℤ} {u m s t : ℕ}, Cliff u m → 64 ≤ m →
    GPath s t q → s ≤ t → u < s → s ≤ u+3 → (u:ℤ) ≤ q s →
    (∀ i, s ≤ i → i ≤ t → q i < i) →
    0 ≤ q t ∧ (t:ℤ)-q t ≤ 3*m ∧ t ≤ u+40
  pre : ∀ {q:ℕ→ℤ} {v : ℕ}, Cliff v 6 → GPath (v-8) (v-1) q → q (v-1) = v →
    ∃ i, 2 ≤ i ∧ i ≤ 8 ∧ (q (v-i) < (v:ℤ)-64 ∨ (v:ℤ)+64 ≤ q (v-i)) ∧
      (v:ℤ) ≤ q (v-i+1) ∧ q (v-i+1) ≤ (v:ℤ)+5 ∧ q (v-i+1) ≤ (v:ℤ)+2+W (64+i-1)

theorem cut {h t a b : ℕ} {q:ℕ→ℤ} (hp : GPath h t q) (ha : h ≤ a) (hb : b ≤ t) :
    GPath a b q := fun j hj hj' => hp j (by omega) (by omega)

end A096303.Lag
end

/- LagBound -/
section
namespace A096303.Lag

theorem near_pow (n : ℕ) (hn : 1 < n) :
    ∃ p:ℕ, n ≤ 2^p ∧ 2^p < 2*n := by
  have ex : ∃ p : ℕ, n ≤ 2^p := ⟨n,le_of_lt (Nat.lt_two_pow_self)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  generalize e : Nat.find ex = p
  cases p with
  | zero => simp; omega
  | succ p =>
    have := Nat.find_min ex (show p < Nat.find ex by omega)
    rw [pow_succ]
    omega

theorem pow_lin {a b n k : ℕ}
    (hx : a ≤ 2^k) (h : a*k+b ≤ 2^k) (he : k ≤ n) :
    a*n+b ≤ 2^n := by
  induction n,he using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    rw [pow_succ,Nat.mul_succ]
    omega

theorem bigpow {m : ℕ} (hm : 64 ≤ m) : 3*m+5 ≤ 2^m :=
  pow_lin (by decide) (by decide) hm

theorem pow8 {m : ℕ} (hm : 64 ≤ m) : 3*m+5 ≤ 2^(m/8) := by
  have := pow_lin (a:=24) (b:=26) (by decide) (by decide) (show 8 ≤ m/8 by omega)
  omega

theorem down_bound (bs : Bounds) {x : ℕ → ℤ} {a b i p m : ℕ}
    (hm : 64 ≤ m) (hPm : m+4 ≤ 2^p) (hP : 2^p < 2*(m+4)) (hab : a ≤ b)
    (hx : Down x a b i) (h0 : x a ≤ ↑p) :
    2*(↑(2^p:ℕ)+1+x b) ≤ 5*(m:ℤ) ∧ x b < ↑(2^p:ℕ) := by
  by_cases h : p ≤ 16
  · have := bs.b16 hab hx (by omega)
    omega
  by_cases h' : p ≤ 256
  · have := bs.b256 hab hx (by omega)
    have : 131072 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 17 ≤ p by omega)
    omega
  have ha := bs.gen hab hx h0
  unfold H at ha
  have := pow_lin (a:=64) (b:=2^43+256) (by decide) (by decide) (show 250 ≤ p by omega)
  omega

theorem before (bs : Bounds) {q : ℕ → ℤ} {m u s t : ℕ}
    (hu : Cliff u m) (hm : 64 ≤ m)
    (hp : GPath s t q) (hs : s ≤ t) (ht : t ≤ u)
    (hlo : u ≤ s+m+4) (hq : (u:ℤ)-q s ≤ (m:ℤ)+4) (h0 : q s < u)
    (hl : ∀ j, s < j → j ≤ t → q j < j) :
    2*((u:ℤ)-q t) ≤ 5*m := by
  obtain ⟨p,hpm,hp2⟩ := near_pow (m+4) (by omega)
  have bp := bigpow hm
  have hneg (j : ℕ) (hj : s ≤ j) (hjt : j ≤ t) : q j < u := by
    by_cases e : j = s
    · exact e.symm ▸ h0
    · have := hl j (by omega) hjt
      omega
  have step (j : ℕ) (hj : s ≤ j) (hj' : j < t) (hb : 2*((u:ℤ)-q j) ≤ 5*m) :
      (u:ℤ)-q (j+1) = u-q j-1+Wz (u-q j-1)-W (u-j-1) := by
    have hn := hneg j hj (by omega)
    have hh := hu.step (x:=q j) (t:=j) (by omega) (by omega) (by omega) (by omega)
    rw [← (hp j hj hj').2] at hh
    simp only [w,if_neg (show ¬ 0 ≤ q j-u by omega),
      if_neg (show ¬ 0 ≤ (j:ℤ)-u by omega)] at hh
    rw [show -(q j-u)-1=u-q j-1 by omega,show -((j:ℤ)-u)-1=↑(u-j-1:ℕ) by omega,
      Wz_nat] at hh
    omega
  suffices ∀ i, i ≤ t → s ≤ i → 2*((u:ℤ)-q i) ≤ 5*m ∧ (u:ℤ)-q i ≤ 2*↑(2^p:ℕ) from (this t le_rfl hs).1
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hsi
    by_cases good : (u:ℤ)-q i ≤ ↑(2^p:ℕ)
    · omega
    obtain ⟨j,hj,hji,hmj,larger⟩ :=
      last (p:=fun j => (u:ℤ)-q j ≤ ↑(2^p:ℕ)) hsi (by omega) good
    let x := fun k => (u:ℤ)-q k-↑(2^p:ℕ)-1
    have hfirst : x (j+1) ≤ p := by
      have ha := step j hj (by omega) (by omega)
      have hw := Wz_ltPow (x:=u-q j-1) (k:=p) (by omega)
      dsimp only [x]
      omega
    have hd : Down x (j+1) i (u-(j+1)-1) := by
      refine ⟨by omega,?_,?_⟩
      · intro k hk hki
        have := larger k (by omega) hki
        dsimp only [x]; omega
      · intro k hk hki
        have hki' := ih k hki (by omega) (by omega)
        have hn := larger k (by omega) (by omega)
        have hstep := step k (by omega) (by omega) hki'.1
        have hx : 0 ≤ x k := by dsimp only [x]; omega
        have hx' : x k < ↑(2^p:ℕ) := by dsimp only [x]; omega
        have hwt := Wz_join 1 p hx hx'
        rw [Nat.one_mul,W_one,show (↑(2^p:ℕ)+x k:ℤ) = u-q k-1 by dsimp only [x];omega] at hwt
        rw [show u-(j+1)-1-(k-(j+1)) = u-k-1 by omega]
        unfold x at hwt ⊢
        omega
    have hb := down_bound bs hm hpm hp2 (by omega) hd hfirst
    dsimp only [x] at hb
    omega

end A096303.Lag
end

/- WallEnv -/
section
namespace A096303.Wall

variable {x : ℕ → ℤ} {a b i n d h e : ℕ} {w : ℕ → ℕ}

theorem env_run (he : Envelope n d h e w)
    (k : ℕ → ℕ) (hk : ∀ j, a ≤ j → j ≤ b → k j < n)
    (hs : ∀ j, a ≤ j → j < b → k (j+1) = k j + 1 ∨ (k (j+1) = 0 ∧ k j + 1 = n))
    (hab : a ≤ b) (hx : ∀ j, a ≤ j → j ≤ b → 0 ≤ x j) (h0 : x a ≤ ↑d)
    (hp : ∀ j, a ≤ j → j < b →
      x (j+1) + ↑(w (k j)) ≤ x j + Wz (x j) + ↑e) : x b ≤ ↑h := by
  obtain ⟨v,hv,hr,ht⟩ := he
  have aux (j : ℕ) (hj : a ≤ j) (hj' : j ≤ b) : x j ≤ ↑(v (k j)) := by
    induction j, hj using Nat.le_induction with
    | base =>
      have := (hr (k a) (by have := hk a le_rfl hj'; omega)).1
      omega
    | succ j hj ih =>
      have h1 := ih (by omega)
      have h2 := hx j hj (by omega)
      have h3 := hp j hj (by omega)
      have h4 := ht (k j) (x j).toNat (hk j hj (by omega)) (by omega)
      unfold Wz at h3
      rcases hs j hj (by omega) with h5 | ⟨h5, h6⟩
      · rw [h5]; omega
      · rw [h5]
        rw [h6] at h4
        omega
  have := aux b hab le_rfl
  have := (hr _ (hk b hab le_rfl).le).2
  omega

theorem W_high {k t : ℕ} (ht : 2^k ≤ t) : 1 + W (t % 2^k) ≤ W t := by
  have h := W_join (t / 2^k) k (Nat.mod_lt t (by positivity))
  rw [Nat.mul_comm,Nat.div_add_mod] at h
  have hh := W_pos (Nat.div_pos ht (by positivity))
  omega

theorem env_up (hc : WallCalc) (hi : 4096 ≤ i)
    (hab : a ≤ b) (hx : ∀ j, a ≤ j → j ≤ b → 0 ≤ x j) (h0 : x a ≤ 256)
    (hp : ∀ j, a ≤ j → j < b →
      x (j+1) ≤ x j + Wz (x j) + 1 - W (i+(j-a))) : x b ≤ 530 := by
  refine env_run hc.up (fun j => (i+(j-a))%4096) ?_ ?_ hab hx h0 ?_
  · intros; omega
  · intros; omega
  · intro j hj hj'
    have := hp j hj hj'
    have hwt := W_high (k:=12) (t:=i+(j-a)) (by omega)
    rw [show (2:ℕ)^12=4096 by decide] at hwt
    omega

theorem env_down (he : Envelope 256 d h 0 (fun j => W (255-j)))
    (hab : a ≤ b) (hlim : b ≤ a+i+1)
    (hx : ∀ j, a ≤ j → j ≤ b → 0 ≤ x j) (h0 : x a ≤ ↑d)
    (hp : ∀ j, a ≤ j → j < b →
      x (j+1) ≤ x j + Wz (x j) - W ((i-(j-a))%256)) : x b ≤ ↑h := by
  refine env_run he (fun j => (255-i%256+(j-a))%256) ?_ ?_ hab hx h0 ?_
  · intros; omega
  · intros; omega
  · intro j hj hj'
    have := hp j hj hj'
    simp only [show 255-(255-i%256+(j-a))%256=(i-(j-a))%256 by omega]
    omega

theorem down_small (he : Envelope 256 d h 0 (fun j => W (255-j)))
    (hab : a ≤ b) (hp : Down x a b i) (h0 : x a ≤ ↑d) : x b ≤ ↑h := by
  refine env_down he hab hp.1 hp.2.1 h0 ?_
  intro j hj hj'
  have := hp.2.2 j hj hj'
  have hwt := W_mod_le (i-(j-a)) 8
  rw [show (2:ℕ)^8=256 by decide] at hwt
  omega

theorem env_final (hc : WallCalc) (hi : i < 256)
    (hab : a ≤ b) (hlim : b ≤ a+i+1)
    (hx : ∀ j, a ≤ j → j ≤ b → 0 ≤ x j) (h0 : x a ≤ 301)
    (hp : ∀ j, a ≤ j → j < b →
      x (j+1) ≤ x j + Wz (x j) + 1 - W (i-(j-a))) : x b < 1024 := by
  obtain ⟨v,hr,ht⟩ := hc.tail
  have aux (j : ℕ) (hj : a ≤ j) (hj' : j ≤ b) :
      x j ≤ ↑(v (255-i+(j-a))) := by
    induction j, hj using Nat.le_induction with
    | base =>
      have := (hr (255-i+(a-a)) (by omega)).1
      omega
    | succ j hj ih =>
      have h1 := ih (by omega)
      have h2 := hx j hj (by omega)
      have h3 := hp j hj (by omega)
      have h4 := ht (255-i+(j-a)) (x j).toNat (by omega) (by omega)
      rw [show 255-(255-i+(j-a))=i-(j-a) by omega,
        show 255-i+(j-a)+1=255-i+(j+1-a) by omega] at h4
      unfold Wz at h3
      omega
  have := aux b hab le_rfl
  have := (hr (255-i+(b-a)) (by omega)).2
  omega

end A096303.Wall
end

/- WallUp -/
section
namespace A096303.Wall

variable {x : ℕ → ℤ} {a b i m : ℕ}

theorem env_flat (hc : WallCalc) (hab : a ≤ b) (hp : Up x a b i)
    (h0 : x a ≤ 256) : x b ≤ 530 := by
  refine env_run hc.up (fun j => (i+(j-a))%4096) ?_ ?_ hab hp.1 h0 ?_
  · intros; omega
  · intros; omega
  · intro j hj hj'
    have := hp.2 j hj hj'
    have hwt := W_mod_le (i+(j-a)) 12
    rw [show (2:ℕ)^12=4096 by decide] at hwt
    omega

theorem up_block {l : ℕ} (hi : 2^l ≤ i) (hb : b-a + i%2^l ≤ 2^l)
    (hx : ∀ j, a ≤ j → j ≤ b → 0 ≤ x j)
    (hp : ∀ j, a ≤ j → j < b →
      x (j+1) ≤ x j + Wz (x j) + 1 - W (i+(j-a))) : Up x a b (i%2^l) := by
  refine ⟨hx,?_⟩
  intro j hj hj'
  have h1 := hp j hj hj'
  have h2 := W_pos (Nat.div_pos hi (by positivity))
  have h3 := W_join (x:=i%2^l+(j-a)) (i/2^l) l (by omega)
  rw [Nat.mul_comm,←Nat.add_assoc,Nat.div_add_mod] at h3
  omega

theorem drain_full {l k : ℕ} (hl : 2*k < l)
    (hb : b = a+2^l) (hp : Up x a b 0)
    (hs : ∀ j, a ≤ j → j ≤ b → x j < ↑(2^k:ℕ)) : False := by
  have hkl := pow_mono (a:=k) (b:=l) (by omega)
  let t := b-2^k
  have hta : a ≤ t := by dsimp only [t];omega
  have htb : t ≤ b := Nat.sub_le _ _
  have aux (j : ℕ) (hj : t ≤ j) (hj' : j ≤ b) : x j+↑(j-t:ℕ) ≤ x t := by
    induction j,hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have h1 := ih (by omega)
      have h2 := hp.2 j (by omega) (by omega)
      rw [Nat.zero_add] at h2
      have h3 := Wz_ltPow (hs j (by omega) (by omega))
      have h4 := W_ltPow (x:=b-1-j) (k:=k) (by dsimp only [t] at hj;omega)
      have h5 := W_comp (x:=b-1-j) (k:=l) (by omega)
      rw [show 2^l-1-(b-1-j)=j-a by omega] at h5
      omega
  have := aux b htb le_rfl
  have := hp.1 b (by omega) le_rfl
  have := hs t hta htb
  dsimp only [t] at *
  omega

def UWall (m : ℕ) : Prop :=
  ∀ {x : ℕ → ℤ} {a b i : ℕ}, a ≤ b → Up x a b i →
     x a ≤ ↑(2^(m-2):ℕ) → x b < ↑(2^m:ℕ)

theorem up_long (hm : 256 < m)
    (ih : ∀ k, k < m → 40 ≤ k → UWall k)
    (hi : 2^(2*(m/4+2)+1) ≤ i)
    (hab : a ≤ b) (hx : ∀ j, a ≤ j → j ≤ b → 0 ≤ x j)
    (h0 : x a ≤ ↑m)
    (hp : ∀ j, a ≤ j → j < b →
      x (j+1) ≤ x j + Wz (x j) + 1 - W (i+(j-a))) :
    x b < ↑(2^(m/4+2):ℕ) := by
  let k := m/4
  let l := 2*(k+2)+1
  change 2^l ≤ i at hi
  have hk : 64 ≤ k := by dsimp only [k]; omega
  have hm0 : m ≤ 2^(k-2) := by
    have h := Lag.pow_lin (a:=4) (b:=12) (by decide) (by decide) (show 8 ≤ k-2 by omega)
    dsimp only [k] at *
    omega
  let t := min b (a+(2^l-i%2^l))
  have hr := Nat.mod_lt i (by positivity : 0 < 2^l)
  have hta : a ≤ t := by dsimp only [t]; omega
  have htb : t ≤ b := min_le_left _ _
  have ht : x t < ↑(2^k:ℕ) := by
    refine ih k (by dsimp only [k];omega) (by omega) hta (i:=i%2^l) ?_ (by omega)
    exact up_block hi (by dsimp only [t];omega) (fun j hj hj' => hx j hj (by omega))
      (fun j hj hj' => hp j hj (by omega))
  change x b < ↑(2^(k+2):ℕ)
  by_cases end1 : t=b
  · have := pow_mono (a:=k) (b:=k+2) (by omega)
    rw [←end1]
    omega
  let w := i+(t-a)
  have hw : w%2^l = 0 := by
    have hd := Nat.div_add_mod i (2^l)
    rw [show w = 2^l * (i/2^l+1) by
      rw [Nat.mul_succ];dsimp only [w,t] at *;omega]
    simp
  let u := min b (t+2^l)
  have hut : t ≤ u := by dsimp only [u]; omega
  have hub : u ≤ b := min_le_left _ _
  have hpu : Up x t u 0 := by
    rw [←hw]
    refine up_block (by dsimp only [w];omega) (by rw [hw];dsimp only [u];omega)
      (fun j hj hj' => hx j (by omega) (by omega)) ?_
    intro j hj hj'
    rw [show w+(j-t)=i+(j-a) by dsimp only [w];omega]
    exact hp j (by omega) (by omega)
  have bound (j : ℕ) (hj : t ≤ j) (hj' : j ≤ u) : x j < ↑(2^(k+2):ℕ) := by
    refine ih (k+2) (by dsimp only [k];omega) (by omega) hj (i:=0) ?_ (by simpa using ht.le)
    exact ⟨fun j hj hj0 => hpu.1 j hj (by omega),fun j hj hj0 => hpu.2 j hj (by omega)⟩
  by_cases end2 : b=u
  · exact bound b htb end2.le
  exfalso
  exact drain_full (k:=k+2) (l:=l) (by dsimp only [l];omega)
    (by dsimp only [u] at *;omega) hpu bound


theorem up_gap (hm : 40 ≤ m) {t : ℕ} (hg : 2^(m-2) ≤ t*m) :
    4096 ≤ t ∧ 2^(2*(m/4+2)+1) ≤ t := by
  let l := 2*(m/4+2)+1
  have hp := pow_mono (a:=12) (b:=l) (by dsimp only [l];omega)
  have hs := Lag.pow_lin (a:=4) (b:=4) (by decide) (by decide) (show 10 ≤ m/4 by omega)
  have he := pow_mono (a:=l+m/4) (b:=m-2) (by dsimp only [l];omega)
  rw [pow_add] at he
  have h1 := Nat.mul_le_mul_left (2^l) (show m ≤ 2^(m/4) by omega)
  have h2 : 2^l ≤ t := Nat.le_of_mul_le_mul_right (by omega) (by omega : 0 < m)
  change 4096 ≤ t ∧ 2^l ≤ t
  omega

theorem up_pow (hc : WallCalc) (m : ℕ) (hm : 40 ≤ m) : UWall m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x a b i hab hp h0
    have hpow : 2^m = 2^(m-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    have hpow' : 2^(m-1) = 2^(m-2)*2 := by
      rw [←pow_succ,show m-2+1=m-1 by omega]
    have ppos : 0 < (2:ℕ)^(m-2) := by positivity
    by_contra bad
    obtain ⟨t,hta,htb,ht,pre⟩ :=
      first_bad (p:=fun j => x j < ↑(2^m:ℕ)) hab bad
    obtain ⟨l,hla,hlt,hl,high⟩ :=
      last_run (p:=fun j => ↑(2^(m-1):ℕ) ≤ x j) hta (by omega)
    have hla' : a < l := by
      have := high l le_rfl hlt
      by_contra! h
      rw [show l=a by omega] at this
      omega
    have hprev : x (l-1) < ↑(2^(m-1):ℕ) := by rcases hl with h|h <;>omega
    have slow (j : ℕ) (hj : a ≤ j) (hj' : j ≤ t) :
        x j ≤ x a + ↑((j-a)*m:ℕ) := by
      induction j,hj using Nat.le_induction with
      | base => simp
      | succ j hj ih0 =>
        have h1 := ih0 (by omega)
        have h2 := hp.2 j hj (by omega)
        have h3 := Wz_ltPow (pre j hj (by omega))
        rw [show j+1-a=(j-a)+1 by omega,Nat.succ_mul]
        omega
    have hgh := high l le_rfl hlt
    have hsl := slow l hla hlt
    obtain ⟨hi,hi'⟩ := up_gap (t:=l-a) hm (by omega)
    let z := fun j => x j-↑(2^(m-1):ℕ)
    have zlo : ∀ j, l ≤ j → j ≤ t → 0 ≤ z j := by
      intro j hj h'
      have := high j hj h'
      dsimp only [z]
      omega
    have start : z l ≤ ↑m := by
      have h := hp.2 (l-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h
      have := Wz_ltPow hprev
      dsimp only [z]
      omega
    have step : ∀ j, l ≤ j → j < t →
        z (j+1) ≤ z j + Wz (z j) + 1 - W (i+(l-a)+(j-l)) := by
      intro j hj hj'
      have h := hp.2 j (by omega) (by omega)
      have h1 := pre j (by omega) hj'
      have h2 : z j < ↑(2^(m-1):ℕ) := by dsimp only [z];omega
      have hw := Wz_join 1 (m-1) (zlo j hj (by omega)) h2
      rw [Nat.one_mul,W_one,show (↑(2^(m-1):ℕ)+z j:ℤ) = x j by dsimp only [z];omega] at hw
      rw [show i+(l-a)+(j-l)=i+(j-a) by omega]
      dsimp only [z] at hw ⊢
      omega
    have hz : z t < ↑(2^(m-1):ℕ) := by
      by_cases small : m ≤ 256
      · have := env_up hc (i:=i+(l-a)) (by omega) hlt zlo (by omega) step
        have := pow_mono (a:=10) (b:=m-1) (by omega)
        omega
      · have := up_long (m:=m) (by omega) ih (i:=i+(l-a)) (by omega) hlt zlo start step
        have := pow_mono (a:=m/4+2) (b:=m-1) (by omega)
        omega
    dsimp only [z] at hz
    omega

theorem big_up (hc : WallCalc) (hm : 256 < m)
    (hi : 2^(2*(m/4+2)+1) ≤ i)
    (hab : a ≤ b) (hx : ∀ j, a ≤ j → j ≤ b → 0 ≤ x j)
    (h0 : x a ≤ ↑m)
    (hp : ∀ j, a ≤ j → j < b →
      x (j+1) ≤ x j + Wz (x j) + 1 - W (i+(j-a))) :
    x b < ↑(2^(m/4+2):ℕ) :=
  up_long hm (fun k _ hk => up_pow hc k hk) hi hab hx h0 hp

theorem up_general (hc : WallCalc)
    (hab : a ≤ b) (hp : Up x a b i) (h0 : x a ≤ ↑m) : x b ≤ ↑(H m) := by
  by_cases h : m ≤ 2^38
  · have h1 := up_pow hc 40 (by decide) hab hp (by omega)
    unfold H
    omega
  obtain ⟨k,hk,hk'⟩ := Lag.near_pow m (by omega)
  have hkm : 40 ≤ k+2 := by
    by_contra! hh
    have := pow_mono (a:=k) (b:=38) (by omega)
    omega
  have h1 := up_pow hc (k+2) hkm hab hp (by simpa using (show x a ≤ ↑(2^k:ℕ) by omega))
  rw [pow_add] at h1
  unfold H
  omega

end A096303.Wall
end

/- Seed -/
section
namespace A096303
namespace SeedCalc
open Verify

def mask : ℕ → ℕ
  | 0 => 0x1
  | 1 => 0x10000000000000000000000000000000100000000000000010000000100010116
  | 2 => 0x1000000000000000100000001000101160000000000000001000000010001011600000001000101160001011601161668
  | 3 => 0x10000000100010116000000010001011600010116011616680000000100010116000101160116166800010116011616680116166816686880
  | 4 => 0x1000101160001011601161668000101160116166801161668166868800001011601161668011616681668688001161668166868801668688068808000
  | 5 => 0x10116011616680116166816686880011616681668688016686880688080000116166816686880166868806880800016686880688080006880800080000000
  | 6 => 0x1161668166868801668688068808000166868806880800068808000800000001668688068808000688080008000000068808000800000008000000000000000
  | 7 => 0x16686880688080006880800080000000688080008000000080000000000000006880800080000000800000000000000080000000000000000000000000000000
  | 8 => 0x68808000800000008000000000000000800000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

set_option maxRecDepth 10000 in
theorem mask_ok {i : ℕ} (h : i < 512) : (mask (W i)).testBit i = true := by
  have hc : Verify.all (fun n => (mask (Verify.count 9 n)).testBit n) 512 = true := by
    decide +kernel
  rw [← Verify.count_ok (k:=9) (x:=i) h]
  exact all_at (f:=fun n => (mask (Verify.count 9 n)).testBit n) hc h

def spread (X : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => Nat.lor (spread X i) (Nat.shiftLeft (Nat.land X (mask i)) i)

def nxt (s X : ℕ) : ℕ :=
  (spread X 10 ||| (spread (X >>> 512) 10 <<< 9)) <<< (243 + Verify.count 11 s)

def states : ℕ → ℕ
  | 0 => 2^1024-1
  | s+1 => nxt s (states s)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem done : states 1645 = 2^277 := by decide +kernel

theorem shift {i k X : ℕ} (h : X.testBit i = true) :
    (X <<< k).testBit (i+k) = true := by
  simp [Nat.testBit_shiftLeft,h]

theorem spread_hit {i X k : ℕ} (hi : i < 512) (h : X.testBit i = true) (hw : W i < k) :
    (spread X k).testBit (i + W i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (spread X k ||| ((X &&& mask k) <<< k)).testBit _ = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases h' : W i < k
    · exact .inl (ih h')
    right
    rw [show k=W i by omega]
    apply shift
    rw [Nat.testBit_and,h,mask_ok hi]
    rfl

theorem advance {s : ℕ} {x : ℤ} (hs : s < 1645)
    (hlo : -512 ≤ x) (hhi : x < 512)
    (hx : (states s).testBit (x+512).toNat = true)
    {j : ℕ} (hj : W j = 252 + W s) :
    let y := F 512 0 j x; -512 ≤ y ∧ y < 512 ∧ (states (s+1)).testBit (y+512).toNat = true := by
  have hw := W_ltPow (x:=s) (k:=11) (by omega)
  dsimp only
  rw [states,nxt,Verify.count_ok (k:=11) (x:=s) (by omega)]
  by_cases hp : 0 ≤ x
  · have hi : x.toNat < 512 := by omega
    have hc := W_ltPow (x:=x.toNat) (k:=9) hi
    have hz : (states s >>> 512).testBit x.toNat = true := by
      rw [Nat.testBit_shiftRight,show 512+x.toNat=(x+512).toNat by omega]
      exact hx
    rw [F,if_pos hp,hj,Wz]
    refine ⟨by omega,by omega,?_⟩
    rw [show (x+↑(W x.toNat)-(512:ℕ)+↑(252+W s)+512).toNat =
      x.toNat + W x.toNat + 9 + (243 + W s) by omega]
    apply shift
    rw [Nat.testBit_or,Bool.or_eq_true]
    exact .inr (shift (spread_hit hi hz (by omega)))
  · let i := (x+512).toNat
    have hi : i < 512 := by unfold i; omega
    have hc := W_ltPow (x:=i) (k:=9) hi
    have hw' : Wz (-x-1) + W i = 9 := by
      have hh := W_comp (x:=i) (k:=9) hi
      rw [Wz,show (-x-1).toNat=2^9-1-i by unfold i; omega]
      exact_mod_cast hh
    rw [F,if_neg hp,Nat.sub_zero,hj]
    refine ⟨by unfold i at *;omega,by unfold i at *;omega,?_⟩
    rw [show (x-Wz (-x-1)+↑(252+W s)+512).toNat =
      i+W i+(243 + W s) by unfold i at *; omega]
    apply shift
    rw [Nat.testBit_or,Bool.or_eq_true]
    exact .inl (spread_hit hi hx (by omega))

def start : ℕ := (2^252-2)*2^52
def finish : ℕ := (2^252-1)*2^52

theorem end_le : finish + 1645 ≤ 2^512 := by decide +kernel
theorem start_le : 3 ≤ start := by decide
theorem width : finish = start + 2^52 := by decide

set_option maxRecDepth 5000 in
theorem mass {j : ℕ} (hj : start ≤ j) (hd : j < finish) :
    251 ≤ W j ∧ W j ≤ 303 := by
  have hl : j-start < 2^52 := by have := width; omega
  have hx := W_ltPow hl
  have he := W_join (2^252-2) 52 hl
  rw [show (2^252-2)*2^52 + (j-start) = j from Nat.add_sub_of_le hj] at he
  have h := W_comp (x:=1) (k:=252) (by decide)
  rw [W_one] at h
  rw [Nat.sub_sub,show (1:ℕ)+1=2 by rfl] at h
  omega

set_option maxRecDepth 5000 in
theorem enter (walls : Walls) {z : ℕ → ℤ}
    (hz : |z 3| ≤ ↑(R 512)) (hp : FPath 512 0 3 (finish+1645) z) : |z finish| ≤ 400 := by
  have h₀ := start_le
  have h₁ := width
  have h₂ := end_le
  have hlim : H (R 512) + 1 < 2^54 := by decide
  have hm : 512 ≤ R 512 := by decide
  have hi (j : ℕ) (hj : start ≤ j) (he : j ≤ finish) :
      |z j| ≤ 400 ∨ |z j| + 10*((j:ℤ)-start) ≤ ↑(H (R 512)) + 1 := by
    induction j,hj using Nat.le_induction with
    | base =>
      right
      simpa using FPath.bound walls (hp.mono (h':=3) (t':=start) le_rfl (by omega))
        (by omega) h₀ (by omega) hm hz
    | succ j hj ih =>
      have h := ih (by omega)
      have hb : |z j| < ↑(2^54:ℕ) := by omega
      rw [abs_lt] at hb
      have ha := Wz_ltPow (x:=z j) (k:=54) (by omega)
      have hc := Wz_ltPow (x:=-z j-1) (k:=54) (by omega)
      have hna := Wz_nonneg (z j)
      have hnc := Wz_nonneg (-z j-1)
      obtain ⟨hl,hh⟩ := mass hj (by omega)
      rw [hp j (by omega) (by omega),F,Nat.sub_zero]
      rw [abs_le, ← le_sub_iff_add_le, abs_le]
      rw [abs_le, ← le_sub_iff_add_le, abs_le] at h
      split <;> omega
  have hh : H (R 512)+1 < 10*2^52 := by decide
  have := hi finish (by omega) le_rfl
  omega

theorem only_one {i n X : ℕ} (h : X = 2^n) (hx : X.testBit i = true) : n = i := by
  rwa [h,Nat.testBit_two_pow,decide_eq_true_eq] at hx

set_option maxRecDepth 5000 in
theorem sync (walls : Walls) {z : ℕ → ℤ}
    (hz : |z 3| ≤ ↑(R 512)) (hp : FPath 512 0 3 (finish+1645) z) :
    z (finish+1645) = -235 := by
  have h₀ := start_le
  have h₁ := width
  have hi (s : ℕ) (hs : s ≤ 1645) : -512 ≤ z (finish+s) ∧ z (finish+s) < 512 ∧
      (states s).testBit (z (finish+s)+512).toNat = true := by
    induction s with
    | zero =>
      have h := enter walls hz hp
      rw [abs_le] at h
      rw [Nat.add_zero,states,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      omega
    | succ s ih =>
      obtain ⟨ha,hb,hc⟩ := ih (by omega)
      have hw : W (finish+s) = 252 + W s := by
        unfold finish
        rw [W_join (2^252-1) 52 (by omega : s < 2^52), W_pred_pow]
      rw [← Nat.add_assoc, hp (finish+s) (by omega) (by omega)]
      exact advance (by omega : s < 1645) ha hb hc hw
  obtain ⟨ha,hb,hc⟩ := hi 1645 le_rfl
  have eq := only_one done hc
  omega

end SeedCalc

set_option maxRecDepth 5000 in
theorem seed (walls : Walls) : Sync 512 0 := by
  have := SeedCalc.start_le
  have := SeedCalc.width
  exact ⟨SeedCalc.finish + 1645,by omega,SeedCalc.end_le,-235,fun _ hz hp =>
    SeedCalc.sync walls hz hp⟩

end A096303
end

/- WallCalc -/
section
namespace A096303
namespace Caps

/-- Nibble j stores the excess of max (x+W(x)), x ≤ j, over j.
Only the two upper-bound checks below are needed. -/
def packed : ℕ := 0x3345443433343456789a998988898878778988787778776767898878777877676678776766676656678988787778776766787767666766565678776766676656556766565556554567898878777877676678776766676656567877676667665655676656555655455678776766676656556766565556554545676656555655454456554544454445678988787778776766787767666766565678776766676656556766565556554556787767666766565567665655565545456766565556554544565545444544345678776766676656556766565556554545676656555655454456554544454434456766565556554544565545444544343456554544454434334544343334334567898878777877676678776766676656567877676667665655676656555655455678776766676656556766565556554545676656555655454456554544454434567877676667665655676656555655454567665655565545445655454445443445676656555655454456554544454434345655454445443433454434333433345678776766676656556766565556554545676656555655454456554544454434456766565556554544565545444544343456554544454434334544343334332345676656555655454456554544454434345655454445443433454434333433233456554544454434334544343334332323454434333433232234332322232212110

def peak (j : ℕ) : ℕ := Nat.add j (Nat.land 15 (Nat.shiftRight packed (Nat.mul 4 j)))

def peakTest (i : ℕ) : Bool :=
  Nat.ble (Nat.add i (Verify.count 11 i)) (peak i) &&
  Nat.ble (peak (Nat.sub i 1)) (peak i)

set_option maxRecDepth 15000 in
theorem peaks : Verify.all peakTest 1043 = true := by decide +kernel

theorem peak_at {i : ℕ} (h : i ≤ 1042) :
    i + W i ≤ peak i ∧ peak (i-1) ≤ peak i := by
  have hi := Verify.all_at peaks (Nat.lt_succ_of_le h)
  rw [peakTest,Bool.and_eq_true, Nat.ble_eq,Nat.ble_eq,
    Verify.count_ok (k:=11) (x:=i) (by omega)] at hi
  exact hi

theorem peak_max {x c : ℕ} (hc : c ≤ 1042) (hx : x ≤ c) : x + W x ≤ peak c := by
  induction c, hx using Nat.le_induction with
  | base => exact (peak_at hc).1
  | succ c _ ih => exact (ih (by omega)).trans (peak_at hc).2

def env (d e c : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => c
  | i+1 =>
    let x := peak (env d e c f i) + e - f i
    if Nat.ble x d then d else x

def test (n d h e c last : ℕ) (f : ℕ → ℕ) : Bool :=
  Nat.ble d c && Nat.ble h 1042 && Nat.ble (env d e c f n) last &&
  Verify.all (fun i => Nat.ble (env d e c f i) h) (Nat.succ n)

theorem run {n d h e c last : ℕ} {f w : ℕ → ℕ}
    (hf : ∀ i < n, f i = w i) (ht : test n d h e c last f = true) :
    ∃ v : ℕ → ℕ, v 0 = c ∧ v n ≤ last ∧ (∀ j, j ≤ n → d ≤ v j ∧ v j ≤ h) ∧
    ∀ j x, j < n → x ≤ v j → x + W x + e ≤ v (j+1) + w j := by
  simp only [test,Bool.and_eq_true,Nat.ble_eq] at ht
  obtain ⟨⟨⟨hc,hh⟩,hn⟩,hi⟩ := ht
  have hub (j : ℕ) (hj : j ≤ n) : env d e c f j ≤ h :=
    Nat.le_of_ble_eq_true (Verify.all_at (f:=fun i => Nat.ble (env d e c f i) h) hi
      (Nat.lt_succ_of_le hj))
  refine ⟨env d e c f,rfl,hn,fun j hj => ⟨?_,hub j hj⟩,fun j x hj hx => ?_⟩
  · cases j with
    | zero => exact hc
    | succ j =>
      rw [env]
      simp only [Nat.ble_eq]
      split <;> omega
  · have hu := peak_max ((hub j hj.le).trans hh) hx
    rw [env,hf j hj]
    simp only [Nat.ble_eq]
    split <;> omega

theorem period {n d h e c : ℕ} {f w : ℕ → ℕ}
    (hf : ∀ i < n, f i = w i) (ht : test n d h e c c f = true) :
    Envelope n d h e w := by
  obtain ⟨v,hv,hl,hi,hs⟩ := run hf ht
  exact ⟨v,by omega,hi,hs⟩

def desc (i : ℕ) : ℕ := Verify.count 8 (Nat.sub 255 i)

theorem desc_ok (i : ℕ) (_ : i < 256) : desc i = W (255-i) :=
  Verify.count_ok (x:=255-i) (k:=8) (by omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem up : Envelope 4096 256 530 0 W := by
  refine period (c:=256) (f:=Verify.count 12) (fun i hi => Verify.count_ok hi) ?_
  decide +kernel

end Caps

theorem wallCalc : WallCalc := by
  refine ⟨Caps.up,?_,?_,?_⟩
  · exact Caps.period (c:=24) Caps.desc_ok (by decide +kernel)
  · exact Caps.period (c:=301) Caps.desc_ok (by decide +kernel)
  · obtain ⟨v,_,_,h,h'⟩ := Caps.run (d:=301) (h:=761) (e:=1) (c:=301) (last:=761)
      Caps.desc_ok (by decide +kernel)
    exact ⟨v,fun j hj => ⟨(h j hj).1,by have := (h j hj).2; omega⟩,h'⟩

end A096303
end

/- TailKit -/
section
namespace A096303.Lag

def LowerBound (k : ℕ) : Prop :=
  ∀ b : ℕ → ℤ, (∀ j : ℕ, j ≤ 2^k → (j:ℤ) < b j) →
    (∀ j : ℕ, j < 2^k → b j = b (j+1) - 1 + Wz (b (j+1) - 1) - W j) →
    ↑(2^k:ℕ) ≤ 4 * b 0

def LateBound (m : ℕ) : Prop :=
  ∀ (q : ℕ → ℤ) (j : ℕ), j ≤ 2^m → 2^m ≤ 8*m*j →
    GPath j (2^m) q → 0 ≤ q (2^m) → q j < m → 2 * q (2^m) ≤ ↑(2^m:ℕ)

structure TailCalc : Prop where
  seed9 : LowerBound 9
  seed10 : LowerBound 10
  finite : ∀ m, 10 ≤ m → m ≤ 15 → LateBound m
  u9 : Envelope 512 32 68 0 W

end A096303.Lag
end

/- TailCalc -/
section
namespace A096303.Lag
namespace Backward

/-- Invert x ↦ x + W(x) on the low nine bits by bit-parallel filtering. -/
def collect (X : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (collect X i) ||| ((X >>> i) &&& SeedCalc.mask i)

theorem hit {X x k : ℕ} (hx : x < 512) (hw : W x < k)
    (h : X.testBit (x + W x) = true) : (collect X k).testBit x = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [collect,Nat.testBit_or,Bool.or_eq_true]
    by_cases hg : W x < k
    · exact .inl (ih hg)
    right
    rw [show k = W x by omega,Nat.testBit_and,Nat.testBit_shiftRight,
      Nat.add_comm (W x) x,h,SeedCalc.mask_ok hx]
    rfl

def cut (n X : ℕ) : ℕ := (X >>> n) <<< n

theorem cut_hit {n i X : ℕ} (hn : n ≤ i) (hx : X.testBit i = true) :
    (cut n X).testBit i = true := by
  rw [cut,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.add_sub_of_le hn,
    decide_eq_true hn,hx]
  rfl

def bits (k : ℕ) : ℕ → ℕ
  | 0 => 2^(2^(k-2))-1
  | s+1 => (cut (s+1) (collect ((bits k s) <<< Verify.count 8 s) 10)) <<< 1

def check (k n : ℕ) : Bool :=
  Nat.beq (bits k n) 0 &&
  Verify.all (fun s => Nat.ble (bits k s) (2^256 - 1)) n

theorem lower {k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ 256) (hb : n ≤ 2^k)
    (hc : check k n = true) : LowerBound k := by
  intro b hp hs
  by_contra! h
  rw [check,Bool.and_eq_true,Nat.beq_eq] at hc
  have hi (s : ℕ) (ht : s ≤ n) : (bits k s).testBit (b s).toNat = true := by
    induction s with
    | zero =>
      rw [bits,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      have hh := hp 0 (by omega)
      have he : (2:ℕ)^k = 4*2^(k-2) := by
        rw [show (4:ℕ) = 2^2 by decide,← pow_add,Nat.add_sub_of_le hk]
      omega
    | succ s ih =>
      have hr := ih (by omega)
      have hv := hp s (by omega)
      have hv' := hp (s+1) (by omega)
      have hsub := hs s (by omega)
      have hlim : bits k s ≤ 2^256-1 :=
        Nat.le_of_ble_eq_true (Verify.all_at
          (f:=fun t => Nat.ble (bits k t) (2^256-1)) hc.2 (show s < n by omega))
      have hsm : (b s).toNat < 256 := by
        by_contra! hge
        have hh : bits k s < 2^((b s).toNat) :=
          lt_of_lt_of_le (by omega : bits k s < 2^256)
            (Nat.pow_le_pow_right (by decide) hge)
        rw [Nat.testBit_lt_two_pow hh] at hr
        contradiction
      let x := (b (s+1)-1).toNat
      have hws := W_ltPow (x:=s) (k:=8) (by omega)
      have he : x + W x = (b s).toNat + W s := by
        unfold x
        unfold Wz at hsub
        omega
      have h1 : x < 512 := by omega
      have h2 := W_ltPow (x:=x) (k:=9) h1
      rw [bits,Verify.count_ok (x:=s) (k:=8) (by omega),
        show (b (s+1)).toNat=x+1 by unfold x; omega]
      apply SeedCalc.shift
      apply cut_hit (by unfold x; omega)
      apply hit h1 (by omega)
      rw [he]
      exact SeedCalc.shift hr
  have hbad := hi n le_rfl
  rw [hc.1] at hbad
  simp at hbad

set_option maxRecDepth 10000 in
theorem seed9 : LowerBound 9 :=
  lower (n:=112) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
theorem seed10 : LowerBound 10 :=
  lower (n:=240) (by decide) (by decide) (by decide) (by decide +kernel)

end Backward

namespace LateCert

theorem transfer {q : ℕ → ℤ} {j t a d h top : ℕ} (ha : a ≤ j) (hj : j ≤ t)
    (hp : GPath j t q) (hq : q j ≤ ↑d)
    (hc : Caps.test (t-a) d h 1 d top (fun i => Verify.count 14 (a+i)) = true)
    (ht : t ≤ 2^14) : q t ≤ ↑top := by
  obtain ⟨v,_,hv,hl,hs⟩ := Caps.run (w:=fun i => W (a+i))
    (fun i hi => Verify.count_ok (k:=14) (x:=a+i) (by omega)) hc
  have aux (k : ℕ) (hjk : j ≤ k) (hkt : k ≤ t) : q k ≤ ↑(v (k-a)) := by
    induction k,hjk using Nat.le_induction with
    | base =>
      have := (hl (j-a) (by omega)).1
      omega
    | succ k hjk ih =>
      have h1 := ih (by omega)
      obtain ⟨h2,h3⟩ := hp k hjk (by omega)
      have h4 := hs (k-a) (q k).toNat (by omega) (by omega)
      rw [Nat.add_sub_of_le (ha.trans hjk),show k-a+1=k+1-a by omega] at h4
      unfold Wz at h3
      omega
  have := aux t hj le_rfl
  omega

theorem finish {m a h top : ℕ}
    (ha : ∀ j, 2^m ≤ 8*m*j → a ≤ j)
    (hm : 1 ≤ m) (ht : 2^m ≤ 2^14) (he : 2*top ≤ 2^m)
    (hc : Caps.test (2^m-a) (m-1) h 1 (m-1) top (fun i => Verify.count 14 (a+i)) = true) :
    LateBound m := by
  intro q j hj h hp _ hq
  have hh := transfer (ha j h) hj hp (by omega : q j ≤ ↑(m-1:ℕ)) hc ht
  omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem late10 : LateBound 10 :=
  finish (a:=13) (h:=530) (top:=511) (by intros; omega)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem late11 : LateBound 11 :=
  finish (a:=24) (h:=530) (top:=510) (by intros; omega)
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem late12 : LateBound 12 :=
  finish (a:=43) (h:=1042) (top:=1022) (by intros; omega)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem env7 : Envelope 128 16 36 0 W :=
  Caps.period (c:=16) (f:=Verify.count 7) (fun i hi => Verify.count_ok hi) (by decide +kernel)

theorem lateBig {m : ℕ} (hm : 13 ≤ m) (hm' : m ≤ 15) : LateBound m := by
  intro q j hj h hp ht hq
  have hB : 8192 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  let a := max 128 j
  have ha : a ≤ 2^m := by unfold a; omega
  have hj' : j ≤ a := le_max_right _ _
  have h0 : q a ≤ 16 := by
    by_cases he : 128 ≤ j
    · rw [show a=j from max_eq_right he]; omega
    have ha' : a=128 := max_eq_left (by omega)
    have hjm : 79 ≤ j := by
      have hm3 : m = 13 ∨ m = 14 ∨ m = 15 := by omega
      rcases hm3 with rfl|rfl|rfl <;> omega
    rw [ha']
    exact transfer (a:=79) (t:=128) (d:=14) (h:=36) (top:=16) hjm (by omega)
      (fun i hi hi' => hp i hi (by omega)) (by omega) (by decide +kernel) (by decide)
  have hn (i : ℕ) (hi : a ≤ i) (hi' : i ≤ 2^m) : 0 ≤ q i := by
    rcases hi'.eq_or_lt with rfl|hl
    · exact ht
    exact (hp i (hj'.trans hi) hl).1
  have hh := Wall.env_run (x:=q) env7 (fun i => i%128)
    (by intros;omega) (by intros;omega) ha hn h0 (by
      intro i hi hi'
      have hs := (hp i (hj'.trans hi) hi').2
      have hw := Wall.W_high (t:=i) (k:=7) (by unfold a at hi;omega)
      rw [show (2:ℕ)^7=128 by decide] at hw
      omega)
  omega

theorem finite (m : ℕ) (hm : 10 ≤ m) (hm' : m ≤ 15) : LateBound m := by
  by_cases h : m < 13
  · have ht : m=10 ∨ m=11 ∨ m=12 := by omega
    rcases ht with rfl|rfl|rfl
    · exact late10
    · exact late11
    · exact late12
  exact lateBig (by omega) hm'

set_option maxRecDepth 15000 in
theorem env9 : Envelope 512 32 68 0 W :=
  Caps.period (c:=32) (f:=Verify.count 9) (fun i hi => Verify.count_ok hi) (by decide +kernel)

end LateCert

theorem tailCalc : TailCalc :=
  ⟨Backward.seed9,Backward.seed10,LateCert.finite,LateCert.env9⟩

end A096303.Lag
end

/- LagLarge -/
section
namespace A096303.Lag

theorem gain {q : ℕ → ℤ} {m u i t : ℕ}
    (hu : Cliff u m) (hm : 64 ≤ m) (hp : GPath u t q)
    (h1 : u ≤ i) (h2 : i ≤ u + 2) (h3 : i < t)
    (hq : 2*((u:ℤ)-q i) ≤ 5*m) (hn : q i < u) :
    5*(m:ℤ) ≤ 6*(q (i+1)-q i) := by
  have hb := bigpow hm
  have h8 := pow8 hm
  have hs := hu.step (x:=q i) (t:=i) (by omega) (by omega) (by omega) (by omega)
  rw [← (hp i h1 h3).2] at hs
  simp only [w, if_neg (show ¬0 ≤ q i - u by omega), if_pos (show 0 ≤ (i:ℤ)-u by omega)] at hs
  have hw := Wz_ltPow (x:=-(q i-u)-1) (k:=m/8) (by omega)
  have hw' := Wz_ltPow (x:=(i:ℤ)-u) (k:=2) (by omega)
  omega

theorem after (cs : Calc) {q : ℕ → ℤ} {m u t : ℕ}
    (hu : Cliff u m) (hm : 64 ≤ m) (hp : GPath u t q)
    (hut : u < t) (hq : 2*((u:ℤ)-q u) ≤ 5*m)
    (hl : ∀ i, u ≤ i → i ≤ t → q i < i) :
    0 ≤ q t ∧ (t:ℤ)-q t ≤ 3*m ∧ t ≤ u+40 := by
  by_contra no
  have neg (i : ℕ) (hi : u ≤ i) (hi' : i ≤ u+3) (hit : i ≤ t) : q i < u := by
    by_contra! h
    have : u < i := by have := hl i hi hit; omega
    exact no (cs.tiny hu hm (cut hp hi le_rfl) hit this hi' h
      (fun j hj hj' => hl j (by omega) hj'))
  have hb := hu.min
  have hb' := bigpow hm
  have h1 := gain hu hm hp (i:=u) le_rfl (by omega) hut hq
    (neg _ le_rfl (by omega) (by omega))
  have e1 : u+1 < t := by
    by_contra h
    rw [show t=u+1 by omega] at no
    omega
  have h2 := gain hu hm hp (i:=u+1) (by omega) (by omega) e1 (by omega)
    (neg _ (by omega) (by omega) (by omega))
  rw [show u+1+1=u+2 by rfl] at h2
  have e2 : u+2 < t := by
    by_contra h
    rw [show t=u+2 by omega] at no
    omega
  have h3 := gain hu hm hp (i:=u+2) (by omega) (by omega) e2 (by omega)
    (neg _ (by omega) (by omega) (by omega))
  rw [show u+2+1=u+3 by rfl] at h3
  have hn := neg (u+3) (by omega) (by omega) (by omega)
  omega

theorem large (bs : Bounds) (cs : Calc) {q : ℕ → ℤ} {m u h s t : ℕ}
    (hu : Cliff u m) (hm : 64 ≤ m) (hp : GPath h t q)
    (hh : h ≤ s) (hs : s ≤ t) (hsu : s ≤ u)
    (hlo : u ≤ s+m+4) (hq : (u:ℤ)-q s ≤ (m:ℤ)+4) (h0 : q s < u)
    (hl : ∀ j, s < j → j ≤ t → q j < j)
    (seen : ∃ j, h ≤ j ∧ j ≤ t ∧ (u:ℤ) ≤ q j) :
    Anchor q h t := by
  have bef (a : ℕ) (ha : s ≤ a) (ha' : a ≤ t) (hau : a ≤ u) :=
    before bs hu hm (cut hp hh ha') ha hau hlo hq h0
      (fun j hj hj' => hl j hj (by omega))
  by_cases ht : t ≤ u
  · have h1 := bef t hs le_rfl ht
    have h2 := hu.min
    have h3 := bigpow hm
    exact ⟨by omega,u,m,hu,by omega,by omega,by omega,fun _ =>
      ⟨by omega,by omega,seen,by intro he; omega⟩⟩
  · have ab := bef u hsu (by omega) le_rfl
    have hln (i : ℕ) (hi : u ≤ i) (hi' : i ≤ t) : q i < i := by
      by_cases e : i=s
      · subst i; omega
      exact hl i (by omega) hi'
    obtain ⟨an,ag,at'⟩ := after cs hu hm (cut hp (by omega) le_rfl) (by omega) ab hln
    exact ⟨an,u,m,hu,by omega,ag,by omega,fun _ => ⟨by omega,at',seen,by omega⟩⟩

end A096303.Lag
end

/- LagExc -/
section
namespace A096303.Lag

theorem right {v i u m : ℕ} (hv : Cliff v 6) (hu : Cliff u m)
    (hm : 7 ≤ m) (hi : i ≤ 8) (h : v-i ≤ u+40) : v+64 ≤ u := by
  have h1 : 64 ∣ v := hv.dv le_rfl
  have h2 : 64 ∣ u := hu.dv (show 6 ≤ m by omega)
  rcases lt_trichotomy v u with hl|he|hl
  · exact gap h1 h2 hl
  · subst u; have := hv.eq hu; omega
  · have := gap h2 h1 hl; omega

def Witness (q : ℕ → ℤ) (h t v : ℕ) : Prop :=
  ∃ u m, Cliff u m ∧ 64 ≤ m ∧ v+64 ≤ u ∧ u ≤ v+m+3 ∧
   ∃ j, h ≤ j ∧ j ≤ t ∧ (u:ℤ) ≤ q j

theorem above {q : ℕ → ℤ} {h t v i : ℕ} (hv : Cliff v 6)
    (hi : 2 ≤ i) (hi' : i ≤ 8) (hl : h ≤ v-i) (ht : v-i < t) (hp : GPath h t q)
    (hx : (v:ℤ)+64 ≤ q (v-i)) (hs : q (v-i+1) ≤ (v:ℤ)+5)
    (hs' : q (v-i+1) ≤ (v:ℤ)+2+W (64+i-1)) :
    Witness q h t v := by
  obtain ⟨u,m,hu,ht',hq,eq⟩ := cross (v-i) (q (v-i)) (by omega)
  rw [← (hp _ hl ht).2] at eq
  have h0 := Wz_nonneg (q (v-i)-u)
  have hg := right hv hu (by omega) hi' (by omega)
  have hm : 64 ≤ m := by
    by_cases e : u=v+64
    · have hb := hv.min
      rw [show u-(v-i)-1 = 64+i-1 by omega] at eq
      omega
    have hv64 : 64 ∣ v+64 := dvd_add (hv.dv (show 6 ≤ 6 by omega)) (dvd_refl 64)
    have hu64 : 64 ∣ u := hu.dv (show 6 ≤ m by omega)
    have := gap hv64 hu64 (by omega)
    omega
  exact ⟨u,m,hu,hm,hg,by omega,v-i,hl,by omega,hq⟩

theorem below {q : ℕ → ℤ} {h t v i : ℕ} (hv : Cliff v 6)
    (hi : 2 ≤ i) (hi' : i ≤ 8) (ht : v-i < t)
    (hx : q (v-i) < (v:ℤ)-64) (han : Anchor q h (v-i)) :
    Witness q h t v := by
  obtain ⟨_,u,m,hu,_,lag,sm,bg⟩ := han
  have hnear : v-i ≤ u+40 := by
    by_cases hm : 64 ≤ m
    · exact (bg hm).2.1
    · have := (sm (by omega)).2; omega
  have hright := right hv hu (by omega) hi' hnear
  have hb := hv.min
  have hm : 64 ≤ m := by
    by_contra! e
    have := (sm e).1
    omega
  have hd : u ≤ v+m+3 := by
    have := (bg hm).1; omega
  obtain ⟨j,hj,hj',hq⟩ := (bg hm).2.2.1
  exact ⟨u,m,hu,hm,hright,hd,j,hj,le_trans hj' ht.le,hq⟩

theorem descent (bs : Bounds) (cs : Calc) {q : ℕ → ℤ} {h t j : ℕ}
    (hp : GPath h t q) (hh : h ≤ j) (hj : j < t)
    (hstart : h ≤ 40 ∨ h+8 ≤ j+1)
    (hq : (j:ℤ) ≤ q j) (hl : ∀ i, j < i → i ≤ t → q i < i)
    (bad : ¬Anchor q h t) :
    ∃ i, 2 ≤ i ∧ i ≤ 8 ∧ h ≤ j+1-i ∧ q (j+1-i) < (↑(j+1:ℕ):ℤ)-64 ∧
      (↑(j+1:ℕ):ℤ) ≤ q (j+1-i+1) ∧ ¬Anchor q h (j+1-i) := by
  have lose := hl (j+1) (by omega) hj
  have st := (hp j hh hj).2
  have hq' : (j:ℤ) < q j := by
    by_contra! nh
    rw [show q j=(j:ℤ) by omega,Wz_nat] at st
    omega
  obtain ⟨u,m,hu,hj',hx,eq⟩ := cross j _ hq'
  rw [← st] at eq
  have hn := Wz_nonneg (q j-u)
  have hm : 3 ≤ m := by omega
  by_cases hb : 64 ≤ m
  · exact False.elim (bad (large bs cs hu hb hp (s:=j+1) (by omega) hj hj'
       (by omega) (by omega) (by omega) (fun i h1 h2 => hl i (by omega) h2)
       ⟨j,hh,hj.le,hx⟩))
  by_cases reg : (m = 6 → j+1=u → q j ≠ (u:ℤ))
  · obtain ⟨h1,h2,h3⟩ := cs.small hu hm (by omega) (cut hp hh le_rfl) hj hj'
      hx (by omega) reg hl
    exact False.elim (bad ⟨h1,u,m,hu,hm,h2,fun _ => ⟨by omega,h3⟩,by omega⟩)
  push Not at reg
  obtain ⟨rfl,rfl,hqeq⟩ := reg
  have hu64 := hu.min
  have h8 : h+8 ≤ j+1 := by omega
  obtain ⟨i,hi,hi',hcase,h1,h2,h3⟩ :=
    cs.pre hu (cut hp (by omega) (by omega)) (by rw [Nat.add_sub_cancel]; exact hqeq)
  have now : ¬Witness q h t (j+1) := by
    rintro ⟨w,n,hw,hn',hlo,hhi,seen⟩
    exact bad (large bs cs hw hn' hp hh hj.le (by omega) (by omega)
      (by omega) (by omega) hl seen)
  rcases hcase with lo|up
  · exact ⟨i,hi,hi',by omega,lo,h1,fun a => now (below hu hi hi' (by omega) lo a)⟩
  · exact False.elim (now (above hu hi hi' (by omega) (by omega) hp up h2 h3))

end A096303.Lag
end

/- LagRun -/
section
namespace A096303.Lag

def NoJump : Prop :=
  ∀ {q:ℕ→ℤ} {m h i v:ℕ}, 64 ≤ m → 4*h ≤ 2^m → 3*v ≥ 2^m → v ≤ 2^m →
    2 ≤ i → i ≤ 8 → h ≤ v-i → GPath h v q → (∀ j, h ≤ j → j ≤ v-i → 3*(j+1) ≥ 2^m → q j < j) →
    q (v-i) < (v:ℤ)-64 → (v:ℤ) ≤ q (v-i+1) → False

theorem enforce (bs : Bounds) (cs : Calc) {q:ℕ→ℤ} {h t a : ℕ} (hp : GPath h t q)
    (hb : ∀ j, h ≤ j → j < t → a ≤ 3*(j+1) → h ≤ 40 ∨ h+8 ≤ j+1)
    (exclude : ∀ v i, a ≤ 3*v → v ≤ t → 2 ≤ i → i ≤ 8 → h ≤ v-i →
      (∀ j,h ≤ j → j ≤ v-i → a ≤ 3*(j+1) → q j < j) →
      q (v-i) < (v:ℤ)-64 → (v:ℤ) ≤ q (v-i+1) → False) :
    ∀ b, b ≤ t → (∃ k, h ≤ k ∧ k < b ∧ a ≤ 3*(k+1) ∧ (k:ℤ) ≤ q k) →
      q b < b → Anchor q h b := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rintro hbt ⟨k,hk,hkb,hak,hq⟩ hlag
    obtain ⟨j,hkj,hjb,hqj,tail⟩ :=
      last (p:=fun j => (j:ℤ) ≤ q j) hkb.le hq (not_le.mpr hlag)
    by_contra bad
    obtain ⟨i,hi,hi',hh,hx,hy,hbad⟩ := descent bs cs (cut hp le_rfl hbt)
      (le_trans hk hkj) hjb (hb j (by omega) (by omega) (by omega)) hqj
      (fun z hz hz' => lt_of_not_ge (tail z hz hz')) bad
    refine exclude (j+1) i (by omega) (by omega) hi hi' hh ?_ hx hy
    intro l h1 h2 h3
    by_contra! h4
    have hne : l ≠ j+1-i := by
      intro e
      subst l
      omega
    exact hbad (ih (j+1-i) (by omega) (by omega) ⟨l,h1,by omega,h3,h4⟩ (by omega))

theorem fixed (bs : Bounds) (cs : Calc) {q:ℕ→ℤ} {h t : ℕ} (hp : GPath h t q)
    (hh : h ≤ 40) (hq : (h:ℤ) ≤ q h) (ht : h ≤ t) (hl : q t < t) :
    Anchor q h t := by
  have hlt : h < t := by
    by_contra! e; rw [show h=t by omega] at hq; omega
  apply enforce bs cs (a:=0) hp (fun _ _ _ _ => .inl hh) _
    t le_rfl ⟨h,le_rfl,hlt,Nat.zero_le _,hq⟩ hl
  intro v i _ _ _ _ hv no _ _
  have := no h le_rfl hv (Nat.zero_le _)
  omega

theorem terminal {q:ℕ→ℤ} {h t m : ℕ} (hm : 64 ≤ m)
    (ht : t ≤ 2^m) (ht' : 2^m ≤ t+1) (an : Anchor q h t) :
    (∃ j, h ≤ j ∧ j ≤ t ∧ ↑(2^m:ℕ) ≤ q j) ∧
    (2^m=t → 2*((t:ℤ)-q t) ≤ 5*m) := by
  obtain ⟨_,u,r,hu,hr,_,s,b⟩ := an
  have a : r < 64 ∨ 64 ≤ r := le_or_gt 64 r |>.symm
  have e : u=2^m := by
    rcases lt_trichotomy u (2^m) with lt|eq|gt
    · have hrm : r ≤ m := by
        by_contra! e
        have := Nat.pow_le_pow_right (by decide : 0 < 2) e.le
        have := hu.min
        omega
      have hgap := gap (hu.dv le_rfl) (pow_dvd_pow 2 hrm) lt
      rcases a with ha|ha
      · have hb := (s ha).2
        have : 8 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
        omega
      · have hb := (b ha).2.1
        have := bigpow ha
        omega
    · exact eq
    · by_cases hrm : r ≤ m
      · have hgap := gap (pow_dvd_pow 2 hrm) (hu.dv le_rfl) gt
        rcases a with ha|ha
        · have hb := (s ha).1
          have := Nat.lt_two_pow_self (n:=r)
          omega
        · have hb := (b ha).1
          have := bigpow ha
          omega
      · have hb := (b (by omega)).1
        have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ r by omega)
        rw [pow_succ] at he
        have := bigpow (show 64 ≤ r by omega)
        have := hu.min
        omega
  subst u
  have he := hu.eq (Cliff.pow m)
  subst r
  exact (b hm).2.2

variable (bs : Bounds) (cs : Calc)

include bs cs in
theorem nonneg {q:ℕ→ℤ} {h t : ℕ} (hp : GPath h t q)
    (hh : h ≤ 40) (hq : (h:ℤ) ≤ q h) (ht : h ≤ t) : 0 ≤ q t := by
  by_cases ht' : q t < t
  · exact (fixed bs cs hp hh hq ht ht').1
  · omega

include bs cs in
theorem exactEnd {q:ℕ→ℤ} {h m : ℕ} (hp : GPath h (2^m-1) q)
    (hh : h ≤ 40) (hq : (h:ℤ) ≤ q h) (hm : 64 ≤ m) (ht : h ≤ 2^m-1)
    (hu : ∀ i, h ≤ i → i ≤ 2^m-1 → q i < ↑(2^m:ℕ)) :
    q (2^m-1) = ↑(2^m:ℕ) - 1 := by
  have he := hu _ ht le_rfl
  by_contra bad
  have bp := bigpow hm
  have a := fixed bs cs hp hh hq ht (by omega)
  obtain ⟨j,hj,hj',hqj⟩ := (terminal hm (by omega) (by omega) a).1
  exact (not_lt.mpr hqj) (hu j hj hj')

include bs cs in
theorem early (tail : Tail) (nj : NoJump) {q:ℕ→ℤ} {h m : ℕ} (hp : GPath h (2^m) q)
    (hh : 4*h ≤ 2^m) (hm : 64 ≤ m) (h0 : 0 ≤ q (2^m)) :
    8*q (2^m) ≤ 7*↑(2^m:ℕ) ∨ 2*↑(2^m:ℕ) - 5*(m:ℤ) ≤ 2*q (2^m) := by
  have hP := bigpow hm
  by_cases good : ↑(2^m:ℕ) ≤ q (2^m)
  · right; omega
  have hg : q (2^m) < ↑(2^m:ℕ) := lt_of_not_ge good
  by_cases e : ∃ k, h ≤ k ∧ k < 2^m ∧ 2^m ≤ 3*(k+1) ∧ (k:ℤ) ≤ q k
  · have a : Anchor q h (2^m) := by
      apply enforce bs cs (a:=2^m) hp (by intros; omega) _ _ le_rfl e hg
      intro v i h1 h2 h3 h4 h5
      exact nj hm hh h1 h2 h3 h4 h5 (cut hp le_rfl h2)
    have := (terminal hm le_rfl (by omega) a).2 rfl
    right; omega
  left
  have he : (2:ℕ)^m = 2^(m-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have ht := tail (Cliff.pow m) (k:=m-1) (by omega) (by omega)
    (cut hp (by omega) le_rfl) (by
      intro i hi hi'
      by_cases eq : i = 2^m
      · subst i; omega
      have := (hp i (by omega) (by omega)).1
      refine ⟨by omega,?_⟩
      by_contra! he'
      exact e ⟨i,by omega,by omega,by omega,he'⟩)
  omega

theorem kit (bs : Bounds) (tail : Tail) (cs : Calc) (nj : NoJump) : LagKit :=
  ⟨nonneg bs cs,exactEnd bs cs,early bs cs tail nj⟩

end A096303.Lag
end

/- LagTable -/
section
namespace A096303.Lag

open Verify

def pc (x : ℕ) := Nat.mod (Nat.shiftRight
  0x76656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
  (Nat.mul 4 x)) 16

def peak (x : ℕ) := Nat.mod (Nat.shiftRight
  0x848381817f7e7d7d7b7a787876757575737270706e6d6c6c6a69676765656565636260605e5d5c5c5a5957575554545452514f4f4d4c4b4b4948464645454545434240403e3d3c3c3a3937373534343432312f2f2d2c2b2b292826262424242422211f1f1d1c1b1b191816161413131311100e0e0c0b0a0a0807050503020000
  (Nat.mul 8 x)) 256

def wt (m y : ℕ) :=
  if Nat.ble 128 y then Nat.add 1 (pc (Nat.sub y 128)) else Nat.sub m (pc (Nat.sub 127 y))

def trail (m cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, j, y => Nat.ble (Nat.add 128 j) y
  | k+1, j, y =>
    Nat.ble (Nat.add 128 j) y ||
    (Nat.blt j cap && Nat.ble 16 y && Nat.ble 128 (Nat.add y (Nat.mul 2 m)) &&
     Nat.ble (Nat.add 128 j) (Nat.add y (Nat.mul 3 m)) &&
     let z := Nat.sub (Nat.add y (wt m y)) (pc j)
     if Nat.beq 64 m && Nat.blt y 128 then Nat.ble (Nat.add 129 j) z
     else trail m cap k (Nat.add j 1) z)

def pad (m k : ℕ) := if Nat.beq m 6 && Nat.beq k 0 then 3 else Nat.sub m 2

def grow (m k b : ℕ) :=
  Nat.sub (Nat.max (pad m k) (peak b)) (pc k)

def roll (m : ℕ) : ℕ → ℕ → Bool
  | 0,b => Nat.ble b (Nat.mul 2 m) && all (fun i => trail m 5 5 0 (Nat.sub 127 i)) b
  | k+1,b => Nat.ble b (Nat.mul 2 m) && roll m k (grow m k b)

def fan (k y : ℕ) :=
  match k with
  | 1 => Nat.beq y 128
  | 2 => Nat.beq y 130
  | 3 | 4 => Nat.beq y 131 || Nat.beq y 132
  | 5 | 6 | 7 => Nat.beq y 133
  | _ => false

def preTest (k z : ℕ) :=
  let y := Nat.add z 64
  let t := Nat.sub 127 k
  let v := Nat.sub (Nat.add (Nat.add y 1) (wt 6 y)) (wt 6 t)
  !(fan k v) || fan (Nat.add k 1) y

section
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem pc_table : all (fun i => Nat.beq (pc i) (count 7 i)) 128 = true := by rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem peak_table : all (fun i =>
    Nat.ble (Nat.add i (pc i)) (peak (Nat.add i 1)) &&
    Nat.ble (peak i) (peak (Nat.add i 1))) 127 = true := by rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem pre_table : all (fun k => all (preTest (Nat.add k 1)) 128) 7 = true := by rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem fan_table : all (fun k => all (fun y =>
    !(fan k y) || (Nat.ble 128 y && Nat.ble y 133 && Nat.ble y (Nat.add 130 (pc (Nat.add 64 k))))) 192) 8 = true := by rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem tiny_table : all (fun j => all (fun i =>
    trail 64 40 40 (Nat.add j 1) (Nat.add i 128)) (Nat.add j 1)) 3 = true := by rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem roll_table : all (fun m => roll (Nat.add 3 m) (Nat.add 3 m) 0) 61 = true := by rfl

end
end A096303.Lag
end

/- LagPre -/
section
namespace A096303.Lag

open Verify

set_option maxRecDepth 4096 in
theorem pc_ok {x : ℕ} (hx : x < 128) : pc x = W x := by
  have h := all_at pc_table hx
  rw [Nat.beq_eq,count_ok (by omega)] at h
  exact h

set_option maxRecDepth 4096 in
theorem peak_ok {x b : ℕ} (hx : x < b) (hb : b < 128) : x + W x ≤ peak b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have h : (Nat.ble (b+pc b) (peak (b+1)) && Nat.ble (peak b) (peak (b+1))) = true :=
      all_at peak_table (show b < 127 by omega)
    rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq,pc_ok (by omega)] at h
    by_cases e : x=b
    · subst x; exact h.1
    · exact (ih (by omega) (by omega)).trans h.2

set_option maxRecDepth 4096 in
theorem wt_spec {m y : ℕ} (hy : y < 256) (hl : 128 ≤ y+2^m) :
    (wt m y : ℤ) = w m ((y:ℤ)-128) := by
  unfold wt w
  simp only [Nat.ble_eq,Nat.sub_eq,Nat.add_eq]
  by_cases he : 128 ≤ y
  · rw [if_pos he,if_pos (by omega : (0:ℤ) ≤ y-128), show (y:ℤ)-128=↑(y-128:ℕ) by omega,
      Wz_nat,pc_ok (show y-128 < 128 by omega)]
    omega
  · rw [if_neg he,if_neg (by omega : ¬ (0:ℤ) ≤ y-128),
      show -((y:ℤ)-128)-1=↑(127-y:ℕ) by omega,Wz_nat,pc_ok (show 127-y < 128 by omega)]
    have := W_ltPow (x:=127-y) (k:=m) (by omega)
    omega

set_option maxRecDepth 4096 in
theorem pre_calc {q:ℕ→ℤ} {v : ℕ} (hv : Cliff v 6)
    (hp : GPath (v-8) (v-1) q) (hq : q (v-1) = v) :
    ∃ i, 2 ≤ i ∧ i ≤ 8 ∧ (q (v-i) < (v:ℤ)-64 ∨ (v:ℤ)+64 ≤ q (v-i)) ∧
      (v:ℤ) ≤ q (v-i+1) ∧ q (v-i+1) ≤ (v:ℤ)+5 ∧ q (v-i+1) ≤ (v:ℤ)+2+W (64+i-1) := by
  by_contra no
  have hmin := hv.min
  have go (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 8) :
      ∃ y : ℕ, y < 192 ∧ fan k y = true ∧ q (v-k) = (v:ℤ)+y-128 := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨128,by decide,by rfl,by omega⟩
    | succ k hk ih =>
      obtain ⟨y,hy,fy,eq⟩ := ih (by omega)
      have ok0 := all_at fan_table (show k < 8 by omega)
      have ok := all_at ok0 hy
      simp only [Nat.add_eq,fy,Bool.not_true,Bool.false_or,Bool.and_eq_true,Nat.ble_eq,
        pc_ok (show 64+k < 128 by omega)] at ok
      let s := v-(k+1)
      have sk : s+1 = v-k := by dsimp only [s]; omega
      have qlo : (v:ℤ)-64 ≤ q s ∧ q s < (v:ℤ)+64 := by
        by_contra! e
        have eo : q s < (v:ℤ)-64 ∨ (v:ℤ)+64 ≤ q s := by omega
        apply no
        refine ⟨k+1,by omega,hk',eo,?_⟩
        change (v:ℤ) ≤ q (s+1) ∧ q (s+1) ≤ (v:ℤ)+5 ∧ q (s+1) ≤ (v:ℤ)+2+W (64+(k+1)-1)
        rw [sk,show 64+(k+1)-1=64+k by omega]
        omega
      let z := (q s-v+128).toNat
      have hz : (z:ℤ)=q s-v+128 := by dsimp only [z]; omega
      have hz' : z < 192 := by omega
      have hre0 := all_at pre_table (show k-1 < 7 by omega)
      have hre := all_at hre0 (show z-64 < 128 by omega)
      change preTest (k-1+1) (z-64) = true at hre
      rw [show k-1+1=k by omega] at hre
      unfold preTest at hre
      simp only [Nat.add_eq,Nat.sub_eq] at hre
      rw [show z-64+64=z by omega] at hre
      have b := hv.step (x:=q s) (t:=s) (by omega) (by omega)
        (by dsimp only [s];omega) (by dsimp only [s];omega)
      rw [← (hp s (by omega) (by omega)).2,sk,eq,
        show q s-v=(z:ℤ)-128 by omega,
        show (s:ℤ)-v=↑(127-k:ℕ)-128 by omega,
        ← wt_spec (by omega) (by omega),← wt_spec (by omega) (by omega)] at b
      have hvy : z+1+wt 6 z-wt 6 (127-k)=y := by omega
      rw [hvy,fy] at hre
      exact ⟨z,hz',by simpa only [Bool.not_true,Bool.false_or] using hre, by
        change q s=(v:ℤ)+z-128
        omega⟩
  obtain ⟨y,_,hy,_⟩ := go 8 (by decide) le_rfl
  exact Bool.false_ne_true hy

end A096303.Lag
end

/- LagTrail -/
section
namespace A096303.Lag

open Verify

theorem trail_spec {q : ℕ → ℤ} {u m t r cap k j y : ℕ} (hu : Cliff u m)
    (hr : 3 ≤ r) (hrm : r ≤ m) (hr' : r=m ∨ r=64)
    (hc : cap ≤ 40) (hcap : cap ≤ 2^r)
    (hp : GPath (u+j) t q) (hs : u+j ≤ t)
    (hl : ∀ i, u+j ≤ i → i ≤ t → q i < i)
    (hy : q (u+j) = (u:ℤ)+y-128) (ok : trail r cap k j y = true) :
    0 ≤ q t ∧ (t:ℤ)-q t ≤ 3*m ∧ t ≤ u+cap := by
  induction k generalizing j y with
  | zero =>
    have := hl _ le_rfl hs
    rw [trail,Nat.ble_eq,Nat.add_eq] at ok
    omega
  | succ k ih =>
    have hlag := hl _ le_rfl hs
    rw [trail] at ok
    simp only [Nat.add_eq,Nat.sub_eq,Nat.mul_eq,Bool.or_eq_true,
      Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at ok
    rcases ok with e|⟨⟨⟨⟨hj,hy16⟩,hylo⟩,gap⟩,ok'⟩
    · omega
    have hpow : 2*r ≤ 2^r := pow_lin (a:=2) (b:=0) (by decide) (by decide) hr
    have hp2 := Nat.pow_le_pow_right (by decide : 0 < 2) hrm
    by_cases et : u+j=t
    · rw [← et]
      have := hu.min
      omega
    have st := hu.step (x:=q (u+j)) (t:=u+j) (by omega) (by omega) (by omega) (by omega)
    rw [← (hp _ le_rfl (by omega)).2,show u+j+1=u+(j+1) by omega,
      show (↑(u+j:ℕ):ℤ)-u=j by omega, show q (u+j)-u=(y:ℤ)-128 by omega,
      show w m (j:ℤ)=1+↑(W j) by rw [w,if_pos (by omega),Wz_nat]] at st
    have hx := wt_spec (y:=y) (m:=r) (by omega) (by omega)
    have hw := pc_ok (x:=j) (by omega)
    have hw6 := W_ltPow (x:=j) (k:=6) (by omega)
    split at ok'
    · rename_i hb
      rw [Nat.ble_eq] at ok'
      have hl' := hl (u+(j+1)) (by omega) (by omega)
      rw [w,if_neg (by omega)] at st hx
      omega
    · rename_i hb
      have hw' : w m ((y:ℤ)-128) = w r ((y:ℤ)-128) := by
        by_cases e : r=m
        · rw [e]
        rw [w,w,if_pos (by omega),if_pos (by omega)]
      rw [hw'] at st
      exact ih (cut hp (by omega) le_rfl) (by omega)
        (fun i hi hi' => hl i (by omega) hi') (by omega) ok'

theorem tiny_calc {q:ℕ→ℤ} {u m s t : ℕ} (hu : Cliff u m) (hm : 64 ≤ m)
    (hp : GPath s t q) (hs : s ≤ t) (hsu : u < s) (hs' : s ≤ u+3) (hq : (u:ℤ) ≤ q s)
    (hl : ∀ i, s ≤ i → i ≤ t → q i < i) :
    0 ≤ q t ∧ (t:ℤ)-q t ≤ 3*m ∧ t ≤ u+40 := by
  have h := hl s le_rfl hs
  let j := s-u-1
  let y := (q s-u).toNat
  have ok0 := all_at tiny_table (show j < 3 by dsimp only [j]; omega)
  have ok := all_at ok0 (show y < Nat.add j 1 by rw [Nat.add_eq]; dsimp only [y,j]; omega)
  simp only [Nat.add_eq] at ok
  have he : u+(j+1)=s := by dsimp only [j]; omega
  apply trail_spec hu (by decide) hm (.inr rfl) le_rfl (by decide)
    (he.symm ▸ hp) (by omega) (by rw [he]; exact hl) _ ok
  rw [he]; dsimp only [y]; omega

end A096303.Lag
end

/- LagCalc -/
section
namespace A096303.Lag

open Verify

theorem roll_bound {m a b : ℕ} (h : roll m a b = true) : b ≤ 2*m := by
  cases a <;> rw [roll,Bool.and_eq_true] at h <;> exact Nat.le_of_ble_eq_true h.1

theorem roll_next {m a b : ℕ} (h : roll m (a+1) b = true) : roll m a (grow m a b) = true := by
  rw [roll,Bool.and_eq_true] at h
  exact h.2

theorem roll_at {m a : ℕ} (hm : 3 ≤ m) (hm' : m < 64) (ha : a ≤ m) :
    ∃ b, roll m a b = true := by
  have hx := all_at roll_table (show m-3 < 61 by omega)
  rw [Nat.add_eq,show 3+(m-3)=m by omega] at hx
  suffices ∀ n, n ≤ m → ∃ b, roll m (m-n) b = true from
    by simpa only [show m-(m-a)=a by omega] using this (m-a) (by omega)
  intro n
  induction n with
  | zero => exact fun _ => ⟨0,hx⟩
  | succ n ih =>
    intro hn
    obtain ⟨b,hb⟩ := ih (by omega)
    rw [show m-n=m-(n+1)+1 by omega] at hb
    exact ⟨_,roll_next hb⟩

theorem setup {q : ℕ → ℤ} {u m j t : ℕ}
    (hu : Cliff u m) (hm : 3 ≤ m) (hm' : m < 64)
    (hp : GPath j t q) (hj : j < t) (hju : j < u)
    (hx : (u:ℤ) ≤ q j) (hq : q j < (j:ℤ)+m)
    (hn : m = 6 → j+1 = u → q j ≠ (u:ℤ)) :
    ∃ b, roll m (u-(j+1)) b = true ∧ (u:ℤ)-q (j+1) ≤ b := by
  have hb : 2*m ≤ 2^m := pow_lin (a:=2) (b:=0) (by decide) (by decide) hm
  obtain ⟨b,ok⟩ := roll_at hm hm' (show u-j ≤ m by omega)
  rw [show u-j=u-(j+1)+1 by omega] at ok
  refine ⟨_,roll_next ok,?_⟩
  have eq := hu.step (x:=q j) (t:=j) (by omega) (by omega) (by omega) (by omega)
  rw [← (hp j le_rfl hj).2, w, if_pos (by omega : 0 ≤ q j-u), w,
    if_neg (by omega : ¬0 ≤ (j:ℤ)-u),
    show -((j:ℤ)-u)-1=↑(u-(j+1):ℕ) by omega,Wz_nat] at eq
  have hh := Wz_nonneg (q j-u)
  unfold grow pad
  simp only [Nat.sub_eq,Nat.beq_eq,Bool.and_eq_true,Nat.max_eq_max,
    pc_ok (show u-(j+1) < 128 by omega)]
  split
  · rename_i h1
    have := hn h1.1 (by omega)
    omega
  · omega

theorem advance {q : ℕ → ℤ} {u m i t b : ℕ}
    (hu : Cliff u m) (hm : 3 ≤ m) (hm' : m < 64)
    (hp : GPath i t q) (hi : i < t) (hiu : i < u) (hl : q i < i)
    (ok : roll m (u-i) b = true) (hlo : (u:ℤ)-q i ≤ b) :
    ∃ b', roll m (u-(i+1)) b' = true ∧ (u:ℤ)-q (i+1) ≤ b' := by
  have hb : 2*m ≤ 2^m := pow_lin (a:=2) (b:=0) (by decide) (by decide) hm
  have hb' := roll_bound ok
  rw [show u-i=u-(i+1)+1 by omega] at ok
  refine ⟨_,roll_next ok,?_⟩
  have eq := hu.step (x:=q i) (t:=i) (by omega) (by omega) (by omega) (by omega)
  rw [← (hp i le_rfl hi).2, w, if_neg (by omega : ¬0 ≤ q i-u), w,
    if_neg (by omega : ¬0 ≤ (i:ℤ)-u),
    show -((i:ℤ)-u)-1=↑(u-(i+1):ℕ) by omega,Wz_nat] at eq
  have he := peak_ok (x:=(-(q i-u)-1).toNat) (b:=b) (by omega) (by omega)
  unfold grow
  simp only [Nat.sub_eq,Nat.max_eq_max,pc_ok (show u-(i+1) < 128 by omega)]
  unfold Wz at eq
  omega

theorem small_calc {q:ℕ→ℤ} {u m j t : ℕ} (hu : Cliff u m) (hm : 3 ≤ m) (hm' : m < 64)
    (hp : GPath j t q) (hj : j < t) (hju : j < u) (hx : (u:ℤ) ≤ q j)
    (hq : q j < (j:ℤ)+m) (hn : m = 6 → j+1 = u → q j ≠ (u:ℤ))
    (hl : ∀ i, j < i → i ≤ t → q i < i) :
    0 ≤ q t ∧ (t:ℤ)-q t ≤ 3*m ∧ t ≤ u+5 := by
  have hb : 2*m ≤ 2^m := pow_lin (a:=2) (b:=0) (by decide) (by decide) hm
  have track (i : ℕ) (hi : j+1 ≤ i) (hi' : i ≤ t) (hiu : i ≤ u) :
      ∃ b, roll m (u-i) b = true ∧ (u:ℤ)-q i ≤ b := by
    induction i, hi using Nat.le_induction with
    | base => exact setup hu hm hm' hp hj hju hx hq hn
    | succ i hi ih =>
      obtain ⟨b,ok,hlo⟩ := ih (by omega) (by omega)
      exact advance hu hm hm' (cut hp (by omega) le_rfl) hi' hiu (hl i hi (by omega)) ok hlo
  by_cases ht : t ≤ u
  · obtain ⟨b,ok,hlo⟩ := track t hj le_rfl ht
    have := roll_bound ok
    have := hu.min
    omega
  obtain ⟨b,ok,hlo⟩ := track u hju (by omega) le_rfl
  have hv := roll_bound ok
  have hg := hl u hju (by omega)
  rw [Nat.sub_self,roll,Bool.and_eq_true] at ok
  let d := ((u:ℤ)-q u-1).toNat
  have hd : (d:ℤ)=(u:ℤ)-q u-1 := by dsimp only [d];omega
  have tr := all_at ok.2 (show d < b by omega)
  apply trail_spec hu hm le_rfl (.inl rfl) (by decide) (by omega)
      (cut hp (by omega) le_rfl) (by omega) (fun i hi hi' => hl i (by omega) hi') _ tr
  rw [Nat.add_zero,Nat.sub_eq]
  omega

theorem calcLag : Calc := ⟨small_calc,tiny_calc,pre_calc⟩

end A096303.Lag
end

/- EarlyJump -/
section
namespace A096303.Lag


set_option maxHeartbeats 1800000 in
private theorem jump_pow {m : ℕ} (hm : 56 ≤ m) :
    256*m^3 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ (2:ℕ) m]
    have h2 : 6*m ≤ m^2 := by nlinarith
    have h3 : 56*m^2 ≤ m^3 := by nlinarith [Nat.mul_le_mul_right (m^2) hm]
    nlinarith

set_option maxHeartbeats 1800000 in
private theorem jump_poly {m : ℕ} (hm : 56 ≤ m) :
    let B := 2*m+(32*m^2+2*m)*(m+1)+1
    2*B+32*m^2+100*m^2 ≤ 2^m ∧ 2*m+56 ≤ B := by
  dsimp only
  have h3 : 56*m^2 ≤ m^3 := by nlinarith [Nat.mul_le_mul_right (m^2) hm]
  have h2 : 56*m ≤ m^2 := by nlinarith
  constructor <;> nlinarith [jump_pow hm]

set_option maxHeartbeats 1800000 in
private theorem jump_step {q:ℕ→ℤ} {h t v V M : ℕ} (hu : Cliff V M)
    (hp : GPath h v q) (ht : h ≤ t) (ht' : t < v)
    (h1 : V ≤ t + 2^M) (h2 : t < V + 2^M)
    (h3 : (V:ℤ) - ↑(2^M:ℕ) ≤ q t) (h4 : q t < (V:ℤ) + ↑(2^M:ℕ)) :
    (t:ℤ) - q t ≤ ↑(t+1:ℕ) - q (t+1) + (M:ℤ) + 1 := by
  have hs := hu.step (x:=q t) (t:=t) h3 h4 h1 h2
  have ha := w_range (m:=M) (x:=q t-V) (by omega) (by omega)
  have hb := w_range (m:=M) (x:=(t:ℤ)-V) (by omega) (by omega)
  rw [← (hp t ht ht').2] at hs
  omega

set_option maxHeartbeats 1800000 in
private theorem jump_chain {q:ℕ→ℤ} {h a t v V M : ℕ} (hu : Cliff V M)
    (hp : GPath h v q) (hh : h ≤ a) (ha : a ≤ t) (ht : t ≤ v)
    (h1 : V ≤ a + 2^M) (h2 : t < V + 2^M)
    (hx : ∀ j, a ≤ j → j ≤ t → (V:ℤ) - ↑(2^M:ℕ) ≤ q j ∧ q j < j) :
    (a:ℤ)-q a ≤ (t:ℤ)-q t + ↑((t-a)*(M+1):ℕ) := by
  induction t,ha using Nat.le_induction with
  | base => simp
  | succ t hat ih =>
    have hi := ih (by omega) (by omega) (fun j h1 h2 => hx j h1 (by omega))
    have hq := hx t hat (by omega)
    have hs := jump_step hu hp (t:=t) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    rw [show t+1-a = t-a+1 by omega,Nat.succ_mul]
    omega

set_option maxHeartbeats 1800000 in
private theorem jump_cliff {q:ℕ→ℤ} {h j v:ℕ} (hp : GPath h v q) (hj : h ≤ j)
    (hv : j < v) (hl : q j < j) :
    ∃ V M, Cliff V M ∧ q j < V ∧ V ≤ j ∧
      (j:ℤ)-q j ≤ ↑(j+1:ℕ)-q (j+1) + (M:ℤ)+1 := by
  have h0 := (hp j hj hv).1
  obtain ⟨V,M,hu,lo,hi,dx,dy⟩ := cliff_between (q j).toNat j (by omega)
  exact ⟨V,M,hu,by omega,hi,jump_step hu hp hj hv (by omega) dy (by omega) (by omega)⟩

set_option maxHeartbeats 1800000 in
private theorem jump_gap {m V M : ℕ} (hu : Cliff V M) (hM : 56 ≤ M)
    (hh : V ≤ 2^m) (h : 2^m ≤ 3*V + 3*(16*M^2 + 2*M)) :
    2^m + 2^M ≤ 3*V := by
  have hl := hu.min
  have hm : M ≤ m := by
    by_contra! hc
    have hp : 0 < (2:ℕ)^m := by positivity
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ M by omega)
    rw [pow_succ (2:ℕ) m] at this
    omega
  have d1 := (Cliff.pow m).dv hm
  have d2 : 2^M ∣ 3*V := dvd_mul_of_dvd_right (hu.dv le_rfl) _
  rcases lt_trichotomy (2^m) (3*V) with l|e|g
  · exact gap d1 d2 l
  · have md : ∀ n : ℕ, (2:ℕ)^n%3=1 ∨ (2:ℕ)^n%3=2 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ (2:ℕ) n,Nat.mul_mod]
        rcases ih with h|h <;> rw [h] <;> decide
    have := md m
    omega
  · have hp := jump_poly hM
    have h2 : M ≤ M^2 := by nlinarith
    have := gap d2 d1 g
    omega

set_option maxHeartbeats 1800000 in
private theorem jump_rec (tail:Tail) {q:ℕ→ℤ} {m h i v:ℕ}
    (hh:4*h ≤ 2^m) (hv:3*v ≥ 2^m) (hv':v ≤ 2^m) (_hi:2 ≤ i) (hp:GPath h v q)
    (hl:∀ j,h ≤ j→j ≤ v-i→3*(j+1) ≥ 2^m→q j < j)
    (t : ℕ) (ht : t ≤ v-i) (ht' : t < v)
    {V M:ℕ} (hu : Cliff V M) (hM : 56 ≤ M) (h1 : q t < V) (h2 : V ≤ t)
    (h3 : (t:ℤ)-q t ≤ 2*M) (h4 : v ≤ t + 16*M^2) : False := by
  induction t using Nat.strong_induction_on generalizing V M with
  | h t ih =>
    have hmx : M ≤ M^2 := by nlinarith only [hM]
    have hpp := jump_poly hM
    dsimp only at hpp
    have htV : t ≤ V + 2*M := by omega
    have hg := jump_gap hu hM (m:=m) (by omega) (by omega)
    obtain ⟨k,hk,hk'⟩ := near_pow (16*M^2) (by omega)
    have hkm : k ≤ M := by
      by_contra! no
      have := Nat.pow_le_pow_right (by decide : 0 < 2) no.le
      omega
    have hk9 : 9 ≤ k := by
      by_contra! no
      have : 2^k ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 8 by omega)
      omega
    let s := V - 2^k
    have hs : 2^m ≤ 3*s := by dsimp only [s]; omega
    have hsv : s ≤ V := Nat.sub_le _ _
    have hvs : V ≤ s+32*M^2 := by dsimp only [s]; omega
    have hh' : h ≤ s := by omega
    have hlow (j:ℕ) (hj:s ≤ j) (hjt:j ≤ t) : q j < j :=
      hl j (by omega) (by omega) (by omega)
    by_cases he : ∀ j, s ≤ j → j ≤ t → (V:ℤ)-↑(2^M:ℕ) ≤ q j
    · have htq := tail hu hkm hk9 (q:=q) (cut hp hh' (by omega))
        (fun j hj hj' => ⟨he j hj (by omega),hlow j hj (by omega)⟩)
      have ch := jump_chain hu hp (a:=V) (t:=t) (by omega) h2 (by omega)
        (by omega) (by omega) (fun j hj hj' =>
          ⟨he j (by omega) hj',hlow j (by omega) hj'⟩)
      have hb : (t-V)*(M+1) ≤ 2*M^2+2*M := by
        have := Nat.mul_le_mul_right (M+1) (show t-V ≤ 2*M by omega)
        nlinarith only [this]
      have hmq : 56*M ≤ M^2 := by nlinarith only [hM]
      omega
    push Not at he
    obtain ⟨j,hj,hjt,hbad⟩ := he
    obtain ⟨r,hjr,hrt,hr,stay⟩ := last
      (p:=fun r => q r < (V:ℤ)-↑(2^M:ℕ)) hjt hbad (by omega)
    have hsr : s ≤ r := by omega
    have ch := jump_chain hu hp (a:=r+1) (t:=t) (by omega) hrt (by omega)
      (by omega) (by omega) (fun j hj hj' =>
        ⟨le_of_not_gt (stay j hj hj'),hlow j (by omega) hj'⟩)
    have hb := Nat.mul_le_mul_right (M+1) (show t-(r+1) ≤ 32*M^2+2*M by omega)
    obtain ⟨V',M',hu',h1',h2',jump⟩ :=
      jump_cliff hp (j:=r) (by omega) (by omega) (hlow r hsr (by omega))
    have big : 2*M < M' := by omega
    have hbig : 4*M^2 ≤ M'^2 := by nlinarith only [Nat.mul_le_mul big.le big.le]
    exact ih r hrt (by omega) (by omega) hu' (by omega) h1' h2' (by omega) (by omega)

set_option maxHeartbeats 1800000 in
theorem no_jump (tail : Tail) : NoJump := by
  intro q m h i v hm hh hv hv' hi hi' hs hp hl hq hq'
  have hb := bigpow hm
  obtain ⟨V,M,hu,h1,h2,jump⟩ := jump_cliff hp hs (by omega) (by omega)
  have hM : 56 ≤ M := by omega
  have hmx : M ≤ M^2 := by nlinarith only [hM]
  exact jump_rec tail hh hv hv' hi hp hl (v-i) le_rfl (by omega) hu hM h1 h2
    (by omega) (by omega)

end A096303.Lag
end

/- WallDown -/
section
namespace A096303.Wall

variable {x : ℕ → ℤ} {a b i m : ℕ}

theorem down_short (hc : WallCalc)
    (hab : a ≤ b) (hlim : b ≤ a+i+1)
    (hx : ∀ j, a ≤ j → j ≤ b → 0 ≤ x j) (h0 : x a ≤ 256)
    (hp : ∀ j, a ≤ j → j < b →
      x (j+1) ≤ x j + Wz (x j) + 1 - W (i-(j-a))) : x b < 1024 := by
  let u := min b (a+(i+1-256))
  have hua : a ≤ u := by dsimp only [u]; omega
  have hub : u ≤ b := min_le_left _ _
  have hu : x u ≤ 301 := by
    refine env_down hc.d256 hua (i:=i) (by omega)
      (fun j hj hj' => hx j hj (by omega)) h0 ?_
    intro j hj hj'
    have := hp j hj (by omega)
    have hw := W_high (k:=8) (t:=i-(j-a)) (by dsimp only [u] at hj'; omega)
    rw [show (2:ℕ)^8=256 by decide] at hw
    omega
  by_cases hh : u = b
  · rw [hh] at hu; omega
  have hlow : i-(u-a) < 256 := by dsimp only [u] at *;omega
  refine env_final hc hlow hub (by omega) (fun j hj hj' => hx j (by omega) hj') hu ?_
  intro j hj hj'
  rw [show i-(u-a)-(j-u)=i-(j-a) by omega]
  exact hp j (by omega) hj'

theorem down_drain {k l : ℕ}
    (hk : 2*k+1 < l) (hab : a ≤ b)
    (hr : (i+1) % 2^l = 0)
    (_hlim : b ≤ a+i+1)
    (hx : ∀ j, a ≤ j → j ≤ b → 0 ≤ x j)
    (h0 : x a < ↑(2^k:ℕ))
    (hp : ∀ j, a ≤ j → j < b →
      x (j+1) ≤ x j + Wz (x j) + 1 - W (i-(j-a))) :
    x b < ↑(2^k:ℕ) := by
  have hkl := pow_mono (a:=k) (b:=l) (by omega)
  have aux (j : ℕ) (hj : a ≤ j) (hj' : j ≤ b) : x j+↑(j-a:ℕ) ≤ x a := by
    induction j,hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have h1 := ih (by omega)
      have h2 := hx j hj (by omega)
      have h3 := hp j hj (by omega)
      have h4 := Wz_ltPow (x:=x j) (k:=k) (by omega)
      have h5 := W_ltPow (x:=j-a) (k:=k) (by omega)
      have h6 := W_comp (x:=j-a) (k:=l) (by omega)
      have h7 := W_mod_le (i-(j-a)) l
      have he : (i-(j-a)) % 2^l = 2^l-1-(j-a) := by
        have hd := Nat.div_add_mod (i+1) (2^l)
        rw [hr] at hd
        have hdiv : 1 ≤ (i+1)/2^l := by
          by_contra h
          rw [Nat.eq_zero_of_not_pos h, Nat.mul_zero] at hd
          omega
        let c := (i+1)/2^l - 1
        have hy : 2^l * (c+1) = i+1 := by
          rw [show c+1=(i+1)/2^l by dsimp only [c];omega]
          omega
        rw [Nat.mul_succ] at hy
        rw [show i-(j-a)=2^l-1-(j-a)+2^l*c by omega, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [he] at h7
      omega
  have := aux b hab le_rfl
  omega

def DWall (m : ℕ) : Prop :=
  ∀ {x : ℕ → ℤ} {a b i : ℕ}, a ≤ b → Down x a b i →
     x a < ↑(2^m:ℕ) → x b < ↑(2^(m+1):ℕ)

theorem down_lift (hc : WallCalc) (hm : 10 ≤ m)
    (ih : ∀ k, k < m → 10 ≤ k → DWall k)
    (hab : a ≤ b) (hlim : b ≤ a+i+1)
    (hx : ∀ j, a ≤ j → j ≤ b → 0 ≤ x j)
    (hown : ∀ j, a ≤ j → j < b → x j < ↑(2^m:ℕ))
    (h0 : x a ≤ ↑m)
    (hp : ∀ j, a ≤ j → j < b →
      x (j+1) ≤ x j + Wz (x j) + 1 - W (i-(j-a))) :
    x b < ↑(2^m:ℕ) := by
  by_cases small : m ≤ 256
  · have hh := down_short hc hab hlim hx (by omega) hp
    have hpow := pow_mono hm
    omega
  let k := m/4
  let l := m-k
  have hk : 64 ≤ k := by dsimp only [k]; omega
  have hkl : 2*(k+1)+1 < l := by dsimp only [l,k];omega
  have hm' := Lag.pow_lin (a:=8) (b:=10) (by decide) (by decide) hk
  have hm0 : m+2 < 2^k := by dsimp only [k] at *; omega
  have hmk := pow_mono (a:=k+1) (b:=m) (by dsimp only [k];omega)
  by_cases hi : i < 2^l
  · have aux (j : ℕ) (hj : a ≤ j) (hj' : j ≤ b) :
        x j ≤ ↑m + ↑((j-a)*(m+1):ℕ) := by
      induction j,hj using Nat.le_induction with
      | base => simpa using h0
      | succ j hj ih =>
        have h1 := ih (by omega)
        have h2 := hp j hj (by omega)
        have h3 := Wz_ltPow (hown j hj (by omega))
        rw [show j+1-a = (j-a)+1 by omega, Nat.succ_mul]
        omega
    have h1 := aux b hab le_rfl
    have hpow : 2^m = 2^l*2^k := by rw [←pow_add,show l+k=m by dsimp only [l,k];omega]
    have h2 := Nat.mul_le_mul_right (m+1) (show b-a ≤ 2^l by omega)
    have h3 := Nat.mul_le_mul_left (2^l) hm0
    have h4 := pow_mono (a:=k) (b:=l) (by omega)
    rw [Nat.mul_succ,Nat.mul_succ] at h3
    omega
  let r := i % 2^l
  let u := min b (a+r+1)
  have hr : r < 2^l := Nat.mod_lt _ (by positivity)
  have hua : a ≤ u := by dsimp only [u]; omega
  have hub : u ≤ b := min_le_left _ _
  have hu : x u < ↑(2^(k+1):ℕ) := by
    refine ih k (by dsimp only [k];omega) (by omega) hua (i:=r) ?_ (by omega)
    refine ⟨min_le_right _ _,fun j hj hj' => hx j hj (by omega),?_⟩
    intro j hj hj'
    have h1 := hp j hj (by omega)
    have hd := Nat.div_add_mod i (2^l)
    change 2^l * (i/2^l)+r=i at hd
    have h2 := W_pos (Nat.div_pos (le_of_not_gt hi) (by positivity))
    have h3 := W_join (i/2^l) l (x:=r-(j-a)) (by omega)
    rw [Nat.mul_comm, show 2^l*(i/2^l)+(r-(j-a))=i-(j-a) by
      dsimp only [u] at hj';omega] at h3
    omega
  by_cases hh : u=b
  · rw [←hh];omega
  have hu' : u=a+r+1 := by dsimp only [u] at *;omega
  have hh' : (i-(u-a)+1) % 2^l = 0 := by
    have hd := Nat.div_add_mod i (2^l)
    change 2^l * (i/2^l)+r=i at hd
    rw [show i-(u-a)+1=2^l * (i/2^l) by omega]
    simp
  have hh'' : x b < ↑(2^(k+1):ℕ) := by
    refine down_drain hkl hub hh' (by omega) (fun j hj hj' => hx j (by omega) hj') hu ?_
    intro j hj hj'
    rw [show i-(u-a)-(j-u)=i-(j-a) by omega]
    exact hp j (by omega) hj'
  omega


theorem down_pow (hc : WallCalc) (m : ℕ) (hm : 10 ≤ m) : DWall m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x a b i hab hp h0
    rw [pow_succ]
    by_contra bad
    obtain ⟨t,hta,htb,ht,pre⟩ :=
      first_bad (p:=fun j => x j < ↑(2^m*2:ℕ)) hab bad
    obtain ⟨l,hla,hlt,hl,high⟩ :=
      last_run (p:=fun j => ↑(2^m:ℕ) ≤ x j) hta (by omega)
    have hla' : a < l := by
      have := high l le_rfl hlt
      by_contra! h
      rw [show l=a by omega] at this
      omega
    have hprev : x (l-1) < ↑(2^m:ℕ) := by rcases hl with h|h <;>omega
    let z := fun j => x j-↑(2^m:ℕ)
    have zlo : ∀ j, l ≤ j → j ≤ t → 0 ≤ z j := by
      intro j hj h'
      have := high j hj h'
      dsimp only [z]
      omega
    have zhi : ∀ j, l ≤ j → j < t → z j < ↑(2^m:ℕ) := by
      intro j hj h'
      have := pre j (by omega) h'
      dsimp only [z]
      omega
    have start : z l ≤ ↑m := by
      have h := hp.2.2 (l-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h
      have := Wz_ltPow hprev
      dsimp only [z]
      omega
    have hlim := hp.1
    have hz : z t < ↑(2^m:ℕ) := by
      refine down_lift hc hm ih hlt (i:=i-(l-a)) (by omega) zlo zhi start ?_
      intro j hj hj'
      have h := hp.2.2 j (by omega) (by omega)
      have hw := Wz_join 1 m (zlo j hj (by omega)) (zhi j hj hj')
      rw [Nat.one_mul,W_one,show (↑(2^m:ℕ)+z j:ℤ) = x j by dsimp only [z];omega] at hw
      rw [show i-(l-a)-(j-l)=i-(j-a) by omega]
      dsimp only [z] at hw ⊢
      omega
    dsimp only [z] at hz
    omega

theorem down_general (hc : WallCalc)
    (hab : a ≤ b) (hp : Down x a b i) (h0 : x a ≤ ↑m) :
    x b < ↑(max 2048 (4*m):ℕ) := by
  by_cases h : m < 1024
  · have h1 := down_pow hc 10 (by decide) hab hp (by omega)
    omega
  obtain ⟨k,hk,hk'⟩ := Lag.near_pow (m+1) (by omega)
  have hkm : 10 ≤ k := by
    by_contra! hh
    have := pow_mono hh.le
    omega
  have h1 := down_pow hc k hkm hab hp (by omega)
  rw [pow_succ] at h1
  have he : 2^k = 2^(k-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  omega

theorem as_bounds (hc : WallCalc) : Lag.Bounds := by
  refine ⟨?_,?_,?_⟩
  · intro x a b i d hab hp h0
    have := down_general hc hab hp h0
    unfold H
    omega
  · intro x a b i hab hp h0
    exact down_small hc.d16 hab hp h0
  · intro x a b i hab hp h0
    exact down_small hc.d256 hab hp h0

end A096303.Wall
end

/- WallProof -/
section
namespace A096303

theorem asWalls (hc : WallCalc) : Walls := by
  refine ⟨?_,(Wall.as_bounds hc).gen,?_⟩
  · intro x a b i d hab hp h0
    exact Wall.up_general hc hab hp h0
  · intro x a b i n hn hab hp h0
    have := Wall.down_general hc hab hp h0
    omega

end A096303
end

/- Walls -/
section
namespace A096303

theorem walls : Walls := asWalls wallCalc

theorem Lag.bounds : Lag.Bounds := Wall.as_bounds wallCalc

end A096303
end

/- Tail -/
section
namespace A096303.Lag


set_option maxHeartbeats 1400000 in
private theorem tail_start {b : ℕ → ℤ} {k r : ℕ} (hr : r < 2^k)
    (hx : ↑(2^k:ℕ) < b (r+1))
    (hb : b r = b (r+1) - 1 + Wz (b (r+1) - 1) - W r) :
    ↑(2^k:ℕ) - b r < (k:ℤ) := by
  have hk : 0 < (2:ℕ)^k := by positivity
  have hw := W_pos (x:=(b (r+1)-1).toNat) (by omega)
  have hw' := W_ltPow hr
  unfold Wz at hb
  omega

set_option maxHeartbeats 1400000 in
private theorem tail_back {b : ℕ → ℤ} {k s r : ℕ}
    (hr : r ≤ 2^k) (hs : s ≤ r)
    (hu : ∀ i : ℕ, s ≤ i → i ≤ r → (i:ℤ) < b i ∧ b i ≤ ↑(2^k:ℕ))
    (hp : ∀ i : ℕ, s ≤ i → i < r → b i = b (i+1) - 1 + Wz (b (i+1)-1) - W i) :
    GPath (2^k-r) (2^k-s) (fun j => ↑(2^k:ℕ) - b (2^k-j)) := by
  intro j hj hj'
  let a := 2^k-(j+1)
  have ha : 2^k-j = a+1 := by dsimp only [a]; omega
  have ha' : s ≤ a := by dsimp only [a]; omega
  have h1 := hu (a+1) (by omega) (by omega)
  have h2 := hp a ha' (by omega)
  have h3 := Wz_comp (k:=k) (x:=↑(2^k:ℕ) - b (a+1)) (by omega) (by omega)
  rw [show (↑(2^k:ℕ) - 1 - (↑(2^k:ℕ) - b (a+1))) = b (a+1) - 1 by omega] at h3
  have h4 := W_comp (k:=k) (x:=j) (by omega)
  rw [show 2^k-1-j=a by dsimp only [a]; omega] at h4
  dsimp only
  rw [ha]
  change 0 ≤ _ ∧ ↑(2^k:ℕ) - b a = _
  constructor <;> omega

set_option maxHeartbeats 1400000 in
private theorem tail_rise {b : ℕ → ℤ} {m r : ℕ}
    (hr : r ≤ 2^m)
    (hu : ∀ i : ℕ, i ≤ 2^m → (i:ℤ) < b i)
    (hp : ∀ i : ℕ, i < 2^m → b i = b (i+1) - 1 + Wz (b (i+1)-1) - W i) :
    b (2^m) ≤ b r + ↑((2^m-r)*m:ℕ) := by
  suffices ∀ j, r ≤ j → j ≤ 2^m → b j ≤ b r + ↑((j-r)*m:ℕ) from this _ hr le_rfl
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := hp j ht
    have h3 := hu (j+1) ht
    have hw := W_pos (x:=(b (j+1)-1).toNat) (by omega)
    have hw' := W_ltPow (k:=m) (x:=j) ht
    unfold Wz at h2
    rw [show j+1-r = j-r+1 by omega, Nat.succ_mul]
    omega

set_option maxHeartbeats 1400000 in
private theorem tail_large {q : ℕ → ℤ} {m j : ℕ}
    (hm : 256 < m) (hj : j ≤ 2^m) (hlo : 2^(2*(m/4+2)+1) ≤ j)
    (hp : GPath j (2^m) q) (hq : 0 ≤ q (2^m)) (hstart : q j ≤ m) :
    2 * q (2^m) ≤ ↑(2^m:ℕ) := by
  have ha := Wall.big_up wallCalc hm (x:=q) (a:=j) (i:=j) hlo hj
    (by intro l hl hl'; by_cases e : l=2^m; · exact e.symm ▸ hq
        exact (hp l hl (by omega)).1) hstart
    (by intro l hl hl'
        rw [Nat.add_sub_of_le hl]
        have := (hp l hl hl').2
        omega)
  have hb := pow_mono (a:=m/4+2+1) (b:=m) (by omega)
  rw [pow_succ (2:ℕ) (m/4+2)] at hb
  omega

set_option maxHeartbeats 1400000 in
private theorem tail_late {m : ℕ} (hm : 10 ≤ m) : LateBound m := by
  by_cases h : m ≤ 15
  · exact tailCalc.finite m hm h
  intro q j hj hlo hp hq hstart
  have hn (l : ℕ) (hl : j ≤ l) (hl' : l ≤ 2^m) : 0 ≤ q l := by
    by_cases he : l = 2^m
    · exact he.symm ▸ hq
    exact (hp l hl (by omega)).1
  have hs (l : ℕ) (hl : j ≤ l) (hl' : l < 2^m) :
      q (l+1) ≤ q l + Wz (q l) + 1 - W (j+(l-j)) := by
    rw [Nat.add_sub_of_le hl]
    have := (hp l hl hl').2
    omega
  by_cases h32 : m ≤ 32
  · have h16 := pow_lin (a:=4096) (b:=0) (by decide) (by decide) (show 16 ≤ m by omega)
    have hj' : 512 ≤ j := by
      refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 8*m)
      nlinarith only [hlo,h16]
    have ha : q (2^m) ≤ ↑(68:ℕ) := by
      refine Wall.env_run tailCalc.u9 (fun i => i%512) (by intros; omega)
        (by intros; omega) hj hn (by omega) ?_
      intro i hi hi'
      have h1 := (hp i hi hi').2
      have h2 := Wall.W_high (k:=9) (t:=i) (by omega)
      rw [show (2:ℕ)^9=512 by decide] at h2
      omega
    omega
  by_cases h256 : m ≤ 256
  · have h33 := pow_lin (a:=32768) (b:=0) (by decide) (by decide) (show 33 ≤ m by omega)
    have hj' : 4096 ≤ j := by
      refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 8*m)
      nlinarith only [hlo,h33]
    have ha := Wall.env_up wallCalc hj' hj hn (by omega) hs
    omega
  apply tail_large (by omega) hj _ hp hq hstart.le
  let l := 2*(m/4+2)+1
  have ha := pow_lin (a:=32) (b:=24) (by decide) (by decide) (show 16 ≤ m/4 by omega)
  have hb := pow_mono (a:=l+m/4) (b:=m) (by dsimp only [l]; omega)
  rw [pow_add] at hb
  have hc := Nat.mul_le_mul_left (2^l) (show 8*m ≤ 2^(m/4) by omega)
  refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 8*m)
  change 8*m*2^l ≤ _
  rw [Nat.mul_comm (8*m) (2^l)]
  exact hc.trans (hb.trans hlo)

set_option maxHeartbeats 1400000 in
private theorem midpoint_barrier {q : ℕ → ℤ} {m j : ℕ} (hm : 10 ≤ m)
    (hj : j ≤ 2^m) (hlo : 2^(m-1) ≤ j) (hp : GPath j (2^m) q)
    (hq : 0 ≤ q (2^m)) (hstart : q j ≤ m) :
    8 * q (2^m) ≤ 7 * ↑(2^m:ℕ) := by
  by_cases h : m ≤ 256
  · have hu : Up q j (2^m) (j-2^(m-1)) := by
      refine ⟨?_,?_⟩
      · intro i hi hi'
        by_cases he : i=2^m
        · exact he.symm ▸ hq
        exact (hp i hi (by omega)).1
      · intro i hi hi'
        have h1 := (hp i hi hi').2
        have h2 : (2:ℕ)^(m-1)*2 = 2^m := by
          rw [←pow_succ,Nat.sub_add_cancel (by omega)]
        have h3 := W_add_pow_eq (x:=j-2^(m-1)+(i-j)) (k:=m-1) (by omega)
        rw [show 2^(m-1)+(j-2^(m-1)+(i-j))=i by omega] at h3
        omega
    have hv := Wall.env_flat wallCalc hj hu (by omega)
    have hmin := pow_mono hm
    omega
  have hlg := pow_mono (a:=2*(m/4+2)+1) (b:=m-1) (by omega)
  have := tail_large (by omega) hj (hlg.trans hlo) hp hq hstart
  omega

set_option maxHeartbeats 1400000 in
private theorem midpoint {m : ℕ} (hm : 10 ≤ m)
    (ih : LowerBound (m-1)) (b : ℕ → ℤ)
    (hu : ∀ i : ℕ, i ≤ 2^(m+1) → (i:ℤ) < b i)
    (hp : ∀ i : ℕ, i < 2^(m+1) → b i = b (i+1) - 1 + Wz (b (i+1)-1) - W i) :
    9*↑(2^m:ℕ) ≤ 8*b (2^m) := by
  have hs : (2:ℕ)^(m-1)*2 = 2^m := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have hs' : (2:ℕ)^(m+1) = 2^m*2 := pow_succ _ _
  by_cases hl : ∀ j:ℕ, 2^m ≤ j → j ≤ 2^m + 2^(m-1) → b j ≤ ↑(2^(m+1):ℕ)
  · let c := fun i => b (2^m+i) - ↑(2^m:ℕ)
    have h0 : ↑(2^(m-1):ℕ) ≤ 4 * c 0 := by
      apply ih
      · intro j hj
        have := hu (2^m+j) (by omega)
        dsimp only [c]; omega
      · intro j hj
        have h1 := hp (2^m+j) (by omega)
        have h2 := hu (2^m+j+1) (by omega)
        have h3 := hl (2^m+j+1) (by omega) (by omega)
        have h4 := Wz_join 1 m (x:=b (2^m+j+1)-↑(2^m:ℕ)-1) (by omega) (by omega)
        rw [Nat.one_mul,W_one,
          show (↑(2^m:ℕ)+(b (2^m+j+1)-↑(2^m:ℕ)-1) : ℤ)=b (2^m+j+1)-1 by omega] at h4
        have h5 := W_add_pow_eq (x:=j) (k:=m) (by omega)
        dsimp only [c]
        rw [← Nat.add_assoc]
        omega
    simp only [c,Nat.add_zero] at h0
    omega
  push Not at hl
  obtain ⟨a,ha,ha',ha''⟩ := hl
  obtain ⟨u,hu0,hua,hub,pre⟩ := first_bad
    (p:=fun j => b j ≤ ↑(2^(m+1):ℕ)) ha (by omega)
  by_cases h : u=2^m
  · rw [h] at hub
    omega
  let r := u-1
  have hr : r+1=u := by dsimp only [r]; omega
  let Q : ℕ := 2^(m+1)
  let q := fun j => (Q:ℤ) - b (Q-j)
  have hQr : r < 2^(m+1) := by omega
  have hsta := tail_start hQr (b:=b) (by rw [hr]; omega) (hp r hQr)
  have hg : GPath (Q-r) (2^m) q := by
    have hg' := tail_back hQr.le (b:=b) (s:=2^m) (by omega)
      (fun j hj hj' => ⟨hu j (by omega),pre j hj (by omega)⟩)
      (fun j _ hj' => hp j (by omega))
    rw [show 2^(m+1)-2^m=2^m by omega] at hg'
    exact hg'
  have hq : q (2^m) = ↑(2^(m+1):ℕ)-b (2^m) := by
    dsimp only [q,Q]
    rw [show 2^(m+1)-2^m=2^m by omega]
  have hq0 := pre (2^m) le_rfl (by omega)
  have hqr : q (Q-r) ≤ m := by
    dsimp only [q,Q]
    rw [Nat.sub_sub_self hQr.le]
    omega
  have hb := midpoint_barrier hm (j:=Q-r) (by dsimp only [Q];omega)
    (by dsimp only [Q];omega) hg (by omega) hqr
  omega

set_option maxHeartbeats 1400000 in
private theorem lower_all (k : ℕ) (hk : 9 ≤ k) : LowerBound k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases e : k=9
    · subst k; exact tailCalc.seed9
    by_cases e' : k=10
    · subst k; exact tailCalc.seed10
    cases k with
    | zero => omega
    | succ m =>
      have hm : 10 ≤ m := by omega
      intro b hu hp
      have hmid := midpoint hm (ih (m-1) (by omega) (by omega)) b hu hp
      have h2 : (2:ℕ)^(m+1)=2^m*2 := pow_succ _ _
      have h0 : 0 < (2:ℕ)^m := by positivity
      obtain ⟨u,hu0,hu1,hub,pre⟩ := first_bad
        (p:=fun j => b j ≤ ↑(2^m:ℕ)) (Nat.zero_le (2^m)) (by omega)
      by_cases hz : u=0
      · subst u; omega
      let r := u-1
      have hr : r+1=u := by dsimp only [r]; omega
      have hrB : r < 2^m := by omega
      have hsta := tail_start hrB (b:=b) (by rw [hr]; omega) (hp r (by omega))
      have hrise := tail_rise hrB.le (b:=b) (fun i hi => hu i (by omega))
        (fun i hi => hp i (by omega))
      have hr0 := pre r (by omega) (by omega)
      have hlo : 2^m ≤ 8*m*(2^m-r) := by
        rw [show 8*m*(2^m-r) = 8*((2^m-r)*m) by ring]
        omega
      let q := fun j => ↑(2^m:ℕ) - b (2^m-j)
      have hq : GPath (2^m-r) (2^m) q :=
        tail_back hrB.le (b:=b) (s:=0) (by omega)
          (fun j hj hj' => ⟨hu j (by omega),pre j hj (by omega)⟩)
          (fun j _ hj' => hp j (by omega))
      have h1 := pre 0 le_rfl (by omega)
      have hb := tail_late hm q (2^m-r) (by omega) hlo hq
        (by simp only [q,Nat.sub_self]; omega)
        (by simp only [q,Nat.sub_sub_self hrB.le]; omega)
      simp only [q,Nat.sub_self] at hb
      omega

set_option maxHeartbeats 1400000 in
theorem tail : Tail := by
  intro q V M k hu hkm hk hp hl
  have hmin := hu.min
  have hkb := pow_mono hkm
  let b := fun a => (V:ℤ) - q (V-a)
  have hb : ↑(2^k:ℕ) ≤ 4 * b 0 := by
    refine lower_all k hk b ?_ ?_
    · intro j hj
      have := hl (V-j) (by omega) (by omega)
      dsimp only [b]
      omega
    · intro j hj
      let i := V-(j+1)
      have hi : V-2^k ≤ i := by dsimp only [i];omega
      have hi' : i < V := by dsimp only [i];omega
      have hi'' : i+1=V-j := by dsimp only [i];omega
      have hx := hl i hi hi'.le
      have hs := hu.step (x:=q i) (t:=i) (by omega) (by omega)
        (by omega) (by omega)
      rw [← (hp i hi hi').2] at hs
      simp only [w,if_neg (show ¬0 ≤ q i-V by omega),
        if_neg (show ¬0 ≤ (i:ℤ)-V by omega)] at hs
      rw [hi'', show -(q i-V)-1=(V:ℤ)-q i-1 by omega,
         show -((i:ℤ)-V)-1=(j:ℤ) by dsimp only [i];omega, Wz_nat] at hs
      change (V:ℤ)-q (V-j) = (V:ℤ)-q i-1 + Wz (V-q i-1) - W j
      omega
  simpa only [b,Nat.sub_zero] using hb

end A096303.Lag

namespace A096303

theorem lag : LagKit := Lag.kit Lag.bounds Lag.tail Lag.calcLag (Lag.no_jump Lag.tail)

end A096303
end

/- Solution -/
section
/-!
The original target is unconditional and concerns intersection, not
equal-time synchronization. The dyadic translation and drift descent have
precursors in lefttosolve2/open-math-agents PRs #221366 (Aeronix-Liu) and
#256829 (kumagi). We prove them here together with an unbounded supply
of synchronous drift windows. The key induction is `A096303.recursive`:
a synchronizing window at parameter D and phase 0 gives two synchronizing
windows at parameter 2^(D+1)+(D+1), one for each phase.
-/

namespace A096303

theorem goal : OMA.S_oeis_a096303.Goal :=
  Conclude.main walls lag (seed walls) (recursive walls lag)

end A096303
end

theorem OMA.solution : type_of% @OMA.S_oeis_a096303.main :=
  A096303.goal
