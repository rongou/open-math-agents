import OMAStatements.S_oeis_a399521

namespace OMA.R_oeis_a399521_R1
open OMA.S_oeis_a399521

private theorem delete_common (x y : ℕ) :
    (x - (x &&& y)) &&& y = 0 ∧ x &&& (y - (x &&& y)) = 0 ∧
      (x - (x &&& y)) &&& (y - (x &&& y)) = 0 := by
  induction x using Nat.binaryRec generalizing y with
  | zero => simp
  | bit a x ih =>
    induction y using Nat.binaryRec with
    | zero => simp
    | bit b y _ =>
      have h := ih y
      have hx : x &&& y ≤ x := Nat.and_le_left
      have hy : x &&& y ≤ y := Nat.and_le_right
      have sub_bit (c e : Bool) (u v : ℕ) (hle : v ≤ u) (he : e = true → c = true) :
          Nat.bit c u - Nat.bit e v = Nat.bit (c && !e) (u-v) := by
        cases c <;> cases e <;> simp_all [Nat.bit] <;> omega
      simp only [Nat.land_bit]
      rw [sub_bit a (a && b) x (x &&& y) hx (by simp_all),
          sub_bit b (a && b) y (x &&& y) hy (by simp_all)]
      simp only [Nat.land_bit, h.1, h.2.1, h.2.2]
      cases a <;> cases b <;> decide

private theorem bit_pair (x d i : ℕ) (u : ℕ) (hu : Odd u) (hd : d = 2^i*u) :
    (x+d).testBit i = !(x.testBit i) := by
  obtain ⟨v,hv⟩ := hu
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  rw [hd, Nat.add_mul_div_left _ _ (by positivity : 0 < 2^i)]
  by_cases h : (x / 2^i) % 2 = 1
  · have he : (x / 2^i + u) % 2 ≠ 1 := by omega
    simp [h,he]
  · have he : (x / 2^i + u) % 2 = 1 := by omega
    simp [h,he]

private theorem no_square (x y d : ℕ) (hd : 0 < d) :
    ¬ (x &&& y = 0 ∧ (x+d) &&& y = 0 ∧ x &&& (y+d) = 0 ∧ (x+d) &&& (y+d) = 0) := by
  obtain ⟨i,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hd)
  intro ⟨h1,h2,h3,h4⟩
  have bit_zero {z w : ℕ} (h : z &&& w = 0) : (z.testBit i && w.testBit i) = false := by
    simpa using congrArg (fun t : ℕ => t.testBit i) h
  have b1 := bit_zero h1
  have b2 := bit_zero h2
  have b3 := bit_zero h3
  have b4 := bit_zero h4
  rw [bit_pair x d i u hu he] at b2 b4
  rw [bit_pair y d i u hu he] at b3 b4
  cases x.testBit i <;> cases y.testBit i <;> simp_all

private theorem zero_iff_no_square (x y : ℕ) :
    T x y = 0 ↔ ¬ ∃ d : Fin (min x y),
      T (x - (d.val+1)) y = 0 ∧ T x (y - (d.val+1)) = 0 ∧
        T (x - (d.val+1)) (y - (d.val+1)) = 0 := by
  classical
  let S := {c : ℕ | ¬ ∃ d : Fin (min x y), T (x-(d.val+1)) y = c ∧
     T x (y-(d.val+1)) = c ∧ T (x-(d.val+1)) (y-(d.val+1)) = c}
  have ht : T x y = sInf S := by rw [T]
  have hS : S.Nonempty := by
    let c := (Finset.univ : Finset (Fin (min x y))).sup (fun d => T (x-(d.val+1)) y) + 1
    refine ⟨c, ?_⟩
    rintro ⟨d,hd,-,-⟩
    have hh := Finset.le_sup (s := (Finset.univ : Finset (Fin (min x y))))
      (f := fun d => T (x-(d.val+1)) y) (Finset.mem_univ d)
    dsimp [c] at hd
    omega
  rw [ht]
  change sInf S = 0 ↔ 0 ∈ S
  exact ⟨fun h => h ▸ Nat.sInf_mem hS, fun h => Nat.eq_zero_of_le_zero (Nat.sInf_le h)⟩

theorem zero_iff (x y : ℕ) : T x y = 0 ↔ x &&& y = 0 := by
  induction x,y using T.induct with
  | case1 x y ih1 ih2 ih3 =>
    rw [zero_iff_no_square]
    constructor
    · intro h
      by_contra hn
      let d : Fin (min x y) := ⟨(x &&& y)-1, by
        have h1 : x &&& y ≤ x := Nat.and_le_left
        have h2 : x &&& y ≤ y := Nat.and_le_right
        omega⟩
      have he : d.val+1 = x &&& y := by dsimp [d]; omega
      have hs := delete_common x y
      apply h
      refine ⟨d, ?_, ?_, ?_⟩
      all_goals first | apply (ih1 d).mpr | apply (ih2 d).mpr | apply (ih3 d).mpr
      all_goals rw [he]; tauto
    · intro h
      rintro ⟨d,h1,h2,h3⟩
      have hd := d.isLt
      have hx : x-(d.val+1)+(d.val+1) = x := by omega
      have hy : y-(d.val+1)+(d.val+1) = y := by omega
      apply no_square (x-(d.val+1)) (y-(d.val+1)) (d.val+1) (by omega)
      rw [hx,hy]
      exact ⟨(ih3 d).mp h3,(ih2 d).mp h2,(ih1 d).mp h1,h⟩


/-- A side of valuation r cannot exclude a positive color through lower row 2^r. -/
theorem lower_power_obstruction (x d r u : ℕ) (hu : Odd u) (hd : d = 2^r*u) :
    T x (2^r) = 0 ∨ T (x+d) (2^r) = 0 := by
  rw [zero_iff,zero_iff,Nat.and_two_pow,Nat.and_two_pow,bit_pair x d r u hu hd]
  cases x.testBit r <;> simp

private theorem mask_mod (x n : ℕ) :
    x &&& n = (x % (2^(n.log2+1))) &&& n := by
  have hn : n < (2^(n.log2+1)) := Nat.lt_log2_self
  have h := Nat.and_mod_two_pow (a := x) (b := n) (n := n.log2+1)
  change (x &&& n) % (2^(n.log2+1)) = (x % (2^(n.log2+1))) &&& (n % (2^(n.log2+1))) at h
  rwa [Nat.mod_eq_of_lt (Nat.and_lt_two_pow x hn), Nat.mod_eq_of_lt hn] at h

/-- All eventual periods of the indicator that a cell has color zero, with the
    zero period included. -/
theorem zero_period_iff (n p : ℕ) (hn : 0 < n) :
    (∃ N : ℕ, ∀ x ≥ N, T (x+p) n = 0 ↔ T x n = 0) ↔ (2^(n.log2+1)) ∣ p := by
  simp only [zero_iff]
  constructor
  · rintro ⟨N,H⟩
    by_cases hp : p = 0
    · simp [hp]
    obtain ⟨i,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd hp
    by_cases hi : n.log2+1 ≤ i
    · rw [he]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hi) u
    have hi' : i ≤ n.log2 := by omega
    let x := (N+1)*(2^(n.log2+1))
    have hx : N ≤ x := by
      have hb : 0 < (2^(n.log2+1)) := by positivity
      dsimp [x]
      nlinarith
    have h0 : x &&& n = 0 := by rw [mask_mod]; simp [x]
    have hall (j : ℕ) : (x+j*p) &&& n = 0 := by
      induction j with
      | zero => simpa using h0
      | succ j ih =>
        rw [Nat.succ_mul, ←Nat.add_assoc]
        exact (H _ (by omega)).mpr ih
    let j := 2^(n.log2-i)
    have hj : j*p = 2^n.log2*u := by
      rw [he, ← Nat.mul_assoc, show j * 2^i = 2^n.log2 by
        dsimp [j]; rw [←pow_add, Nat.sub_add_cancel hi']]
    have hf {w : ℕ} (hw : w &&& n = 0) : w.testBit n.log2 = false := by
      simpa [Nat.testBit_log2 (Nat.ne_of_gt hn)] using congrArg (fun v : ℕ => v.testBit n.log2) hw
    have ht := bit_pair x (j*p) n.log2 u hu hj
    rw [hf h0,hf (hall j)] at ht
    contradiction
  · rintro ⟨k,rfl⟩
    refine ⟨0,fun x _ => ?_⟩
    rw [mask_mod (x+(2^(n.log2+1))*k),mask_mod x]
    rw [Nat.add_mul_mod_self_left]

theorem binaryPeriod_dvd_a (n : ℕ) (hn : 0 < n) : (2^(n.log2+1)) ∣ a n := by
  unfold a
  let S := {p : ℕ | 1 ≤ p ∧ ∃ N : ℕ, ∀ x ≥ N, T (x+p) n = T x n}
  change (2^(n.log2+1)) ∣ sInf S
  by_cases h : S.Nonempty
  · obtain ⟨_,N,H⟩ := Nat.sInf_mem h
    apply (zero_period_iff n _ hn).mp
    exact ⟨N,fun x hx => by rw [H x hx]⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h]; simp


private theorem split_period (n : ℕ) (hn : 0 < n) :
    a n = (2^(n.log2+1)) * (a n / (2^(n.log2+1))) := (Nat.mul_div_cancel' (binaryPeriod_dvd_a n hn)).symm

private theorem log_step (n : ℕ) (hn : 0 < n) :
    (n+1).log2 = n.log2 ∨ (n+1).log2 = n.log2+1 := by
  have h1 : n.log2 ≤ (n+1).log2 := (Nat.le_log2 (by omega)).mpr
    (Nat.le_succ_of_le (Nat.log2_self_le (by omega)))
  have h2 : (n+1).log2 < n.log2+1+1 := by
    apply (Nat.log2_lt (by omega)).mpr
    rw [pow_succ]
    have hlt : n < 2^(n.log2+1) := Nat.lt_log2_self
    omega
  omega

private theorem row_mex (x n : ℕ) (hx : n ≤ x) :
    T x n = sInf {c : ℕ | ¬ ∃ d : Fin n, T (x-(d.val+1)) n = c ∧
      T x (n-(d.val+1)) = c ∧ T (x-(d.val+1)) (n-(d.val+1)) = c} := by
  conv_lhs => rw [T]
  rw [Nat.min_eq_right hx]

/-- A run of n matching colors synchronizes row n once the earlier rows match. -/
theorem synchronize (n p S : ℕ) (hs : n ≤ S)
    (hl : ∀ x ≥ S, ∀ y < n, T (x+p) y = T x y)
    (hi : ∀ x ≥ S, x < S+n → T (x+p) n = T x n) :
    ∀ x ≥ S, T (x+p) n = T x n := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases hb : x < S+n
    · exact hi x hx hb
    rw [row_mex (x+p) n (by omega),row_mex x n (by omega)]
    have shift (d : Fin n) : x+p-(d.val+1) = x-(d.val+1)+p := by
      have := d.isLt; omega
    have E (d : Fin n) : T (x-(d.val+1)+p) n = T (x-(d.val+1)) n := by
      have := d.isLt; apply ih <;> omega
    have F (d : Fin n) : T (x+p) (n-(d.val+1)) = T x (n-(d.val+1)) := by
      have := d.isLt; apply hl <;> omega
    have G (d : Fin n) : T (x-(d.val+1)+p) (n-(d.val+1)) =
        T (x-(d.val+1)) (n-(d.val+1)) := by
      have := d.isLt; apply hl <;> omega
    simp only [shift,E,F,G]

private theorem aligned_zero (r k j : ℕ) (hj : j < 2^r) :
    T (2^(r+1)*k+j) (2^r) = 0 := by
  rw [zero_iff,Nat.and_two_pow,Nat.testBit_two_pow_mul_add k (by
    rw [pow_succ]; omega : j < 2^(r+1)) r]
  simp [Nat.testBit_lt_two_pow hj]

/-- At a power-of-two index, a common eventual period of all preceding rows
    passes to the next row whenever the zero indicator also has that period. -/
theorem power_row_inherits (r p : ℕ) (hp : 2^(r+1) ∣ p)
    (hl : ∃ N : ℕ, ∀ x ≥ N, ∀ y < 2^r, T (x+p) y = T x y) :
    ∃ N : ℕ, ∀ x ≥ N, T (x+p) (2^r) = T x (2^r) := by
  obtain ⟨N,hl⟩ := hl
  obtain ⟨k,hk⟩ := hp
  let K := N+2^r+1
  let S := 2^(r+1)*K
  have hK : K ≤ S := by
    dsimp [S]; exact Nat.le_mul_of_pos_left K (by positivity)
  have hN : N ≤ S := (Nat.le_trans (Nat.le_add_right N (2^r)) (Nat.le_succ _)).trans hK
  have hS : 2^r ≤ S := (Nat.le_trans (Nat.le_add_left (2^r) N) (Nat.le_succ _)).trans hK
  refine ⟨S,synchronize _ _ _ hS (fun x hx => hl x (hN.trans hx)) ?_⟩
  intro x hx hb
  let j := x-S
  have hj : j < 2^r := by dsimp [j]; omega
  have he : x = 2^(r+1)*K+j := by change x = S+(x-S); omega
  have he' : x+p = 2^(r+1)*(K+k)+j := by rw [he,hk]; ring
  rw [he',aligned_zero r (K+k) j hj,he,aligned_zero r K j hj]

/-- A least eventual period divides every positive eventual period of its row. -/
theorem least_period_dvd (n q : ℕ) (hq : 0 < q)
    (h : ∃ N : ℕ, ∀ x ≥ N, T (x+q) n = T x n) : a n ∣ q := by
  let S := {p : ℕ | 1 ≤ p ∧ ∃ N : ℕ, ∀ x ≥ N, T (x+p) n = T x n}
  have hq' : q ∈ S := ⟨hq,h⟩
  let p := a n
  have hp' : p ∈ S := Nat.sInf_mem ⟨q,hq'⟩
  obtain ⟨hp,B,hB⟩ := hp'
  obtain ⟨A,hA⟩ := h
  have hmul (x : ℕ) (hx : B ≤ x) (k : ℕ) : T (x+k*p) n = T x n := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ←Nat.add_assoc,hB _ (by omega),ih]
  have hr : q % p = 0 := by
    by_contra hh
    have hper : q % p ∈ S := by
      refine ⟨by omega,max A B,fun x hx => ?_⟩
      have eq := hmul (x+q%p) (by omega) (q/p)
      have he : x + q%p + q/p*p = x+q := by
        rw [Nat.add_assoc,Nat.mul_comm (q/p),Nat.mod_add_div]
      rw [he,hA _ (by omega)] at eq
      exact eq.symm
    have hle : p ≤ q % p := Nat.sInf_le hper
    have hlt := Nat.mod_lt q hp
    omega
  exact Nat.dvd_of_mod_eq_zero hr

theorem power_row_divides (r p : ℕ) (hpos : 0 < p) (hp : 2^(r+1) ∣ p)
    (hl : ∃ N : ℕ, ∀ x ≥ N, ∀ y < 2^r, T (x+p) y = T x y) :
    a (2^r) ∣ p := least_period_dvd _ _ hpos (power_row_inherits _ _ hp hl)

/-- In a dyadic block only the part of the period left after removing the
    mandatory binary factor can obstruct divisibility. -/
def H1 : Prop := ∀ n : ℕ, 64 ≤ n → (n+1).log2 = n.log2 → (a n / (2^(n.log2+1))) ≠ 1 →
  (a n / (2^(n.log2+1))) ∣ (a (n+1) / (2^((n+1).log2+1)))

/-- When the row index crosses a power of two, the forced factor doubles. -/
def H2 : Prop := ∀ n : ℕ, 64 ≤ n → (n+1).log2 = n.log2+1 → (a n / (2^(n.log2+1))) ≠ 1 →
  (a n / (2^(n.log2+1))) ∣ 2*(a (n+1) / (2^((n+1).log2+1)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399521.main := by
  intro h1 h2 n hn
  rw [split_period n (by omega), split_period (n+1) (by omega)]
  rcases log_step n (by omega) with h | h
  · have he : (2^((n+1).log2+1)) = (2^(n.log2+1)) := by simp [h]
    rw [he]
    apply Nat.mul_dvd_mul_left
    by_cases hr : (a n / (2^(n.log2+1))) = 1
    · simp [hr]
    · simpa only [he] using h1 n hn h hr
  · have he : (2^((n+1).log2+1)) = (2^(n.log2+1)) * 2 := by
      rw [h,pow_succ _ (n.log2+1)]
    rw [he,Nat.mul_assoc]
    apply Nat.mul_dvd_mul_left
    by_cases hr : (a n / (2^(n.log2+1))) = 1
    · simp [hr]
    · simpa only [he] using h2 n hn h hr

end OMA.R_oeis_a399521_R1
