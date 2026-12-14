import OMAReductions.R_oeis_a289194_R3_H2_R1

/-!
Periodic square-band packets and annulus bridges for A289194.
Existing even-path scaling helpers are adapted from the merged parent
reduction, with the path relation written inline. Cancelling an odd
scale uses an odd multiple that is a binary repunit.
-/

namespace OMA.R_oeis_a289194_R3_H2_R1_H1_R1

open OMA.S_oeis_a289194

private theorem good_or {a b : ℕ} (ha : NoIsolatedOne a) (hb : NoIsolatedOne b) :
    NoIsolatedOne (a ||| b) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  rcases hi with h | h
  · rcases ha _ h with n | ⟨pos, n⟩
    · exact Or.inl (by simp [Nat.testBit_or, n])
    · exact Or.inr ⟨pos, by simp [Nat.testBit_or, n]⟩
  · rcases hb _ h with n | ⟨pos, n⟩
    · exact Or.inl (by simp [Nat.testBit_or, n])
    · exact Or.inr ⟨pos, by simp [Nat.testBit_or, n]⟩

private theorem good_shift {a : ℕ} (k : ℕ) (ha : NoIsolatedOne a) :
    NoIsolatedOne (2 ^ k * a) := by
  intro i hi
  rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at hi
  rcases ha _ hi.2 with n | ⟨pos,n⟩
  · left
    rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by rwa [show i + 1 - k = i - k + 1 by omega]⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by rwa [show i - 1 - k = i - k - 1 by omega]⟩

private theorem good_concat {a b k : ℕ} (ha : NoIsolatedOne a) (hb : NoIsolatedOne b)
    (below : b < 2 ^ k) : NoIsolatedOne (2 ^ k * a + b) := by
  rw [Nat.two_pow_add_eq_or_of_lt below]
  exact good_or (good_shift k ha) hb

private theorem good_spaced {a k : ℕ} (ha : NoIsolatedOne a) (lt : a < 2 ^ k) (t : ℕ) :
    NoIsolatedOne (a * (Nat.rec (motive := fun _ => ℕ) 0 (fun _ z : ℕ => 2^k*z+1) t)) := by
  induction t with
  | zero => simp [NoIsolatedOne]
  | succ t ih =>
    change NoIsolatedOne (a * (2^k * (Nat.rec (motive := fun _ => ℕ) 0 (fun _ z : ℕ => 2^k*z+1) t) + 1))
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    exact good_concat ih ha lt

private theorem spaced_mod {m k : ℕ} (h : 2 ^ k ≡ 1 [MOD m]) (t : ℕ) :
    (Nat.rec (motive := fun _ => ℕ) 0 (fun _ z : ℕ => 2^k*z+1) t) ≡ t [MOD m] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (2^k * (Nat.rec (motive := fun _ => ℕ) 0 (fun _ z : ℕ => 2^k*z+1) t) + 1) ≡ t+1 [MOD m]
    simpa only [one_mul] using (h.mul ih).add_right 1

private theorem odd_spaced {k : ℕ} (pos : 0 < k) (t : ℕ) :
    Odd ((Nat.rec (motive := fun _ => ℕ) 0 (fun _ z : ℕ => 2^k*z+1) (t+1))) := by
  change Odd (2^k * (Nat.rec (motive := fun _ => ℕ) 0 (fun _ z : ℕ => 2^k*z+1) t) + 1)
  have two : 2 ∣ (2 : ℕ) ^ k := dvd_pow_self 2 (Nat.ne_of_gt pos)
  obtain ⟨s,hs⟩ := two
  exact ⟨s * (Nat.rec (motive := fun _ => ℕ) 0 (fun _ z : ℕ => 2^k*z+1) t), by rw [hs]; ac_rfl⟩

private theorem common_scaler {m a b : ℕ} (odd : Odd m)
    (ha : NoIsolatedOne a) (hb : NoIsolatedOne b) :
    ∃ R : ℕ, Odd R ∧ m ∣ R ∧ NoIsolatedOne (a * R) ∧ NoIsolatedOne (b * R) := by
  let k := (max a b + 1) * m.totient
  have pos := Nat.totient_pos.mpr odd.pos
  have hk : max a b + 1 ≤ k := Nat.le_mul_of_pos_right _ pos
  have mod : 2 ^ k ≡ 1 [MOD m] := by
    have e : (2 : ℕ) ^ m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient odd.coprime_two_left
    simpa only [k, pow_mul', one_pow] using e.pow (max a b + 1)
  have haK : a < 2 ^ k := by
    have : a < k := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le (Nat.lt_succ_self _) hk)
    exact this.trans Nat.lt_two_pow_self
  have hbK : b < 2 ^ k := by
    have : b < k := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le (Nat.lt_succ_self _) hk)
    exact this.trans Nat.lt_two_pow_self
  have hR : Odd ((Nat.rec (motive := fun _ => ℕ) 0 (fun _ z : ℕ => 2^k*z+1) m)) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero odd.pos.ne'
    exact odd_spaced (by omega) t
  refine ⟨(Nat.rec (motive := fun _ => ℕ) 0 (fun _ z : ℕ => 2^k*z+1) m),hR,?_,good_spaced ha haK m,good_spaced hb hbK m⟩
  have h := spaced_mod mod m
  rw [Nat.ModEq, Nat.mod_self] at h
  exact Nat.dvd_of_mod_eq_zero h

private theorem edge_symm {u v : ℕ} (e : (fun x y : ℕ => Odd x ∧ Odd y ∧ NoIsolatedOne (x*y)) u v) : (fun x y : ℕ => Odd x ∧ Odd y ∧ NoIsolatedOne (x*y)) v u :=
  ⟨e.2.1, e.1, by simpa only [Nat.mul_comm] using e.2.2⟩

private theorem via_scale {u v t : ℕ} (odd : Odd t) (h : (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) u v) :
    (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) (t*u) (t*v) := by
  obtain ⟨w, hu, hv⟩ := h
  obtain ⟨R, oddR, ⟨s, hs⟩, ga, gb⟩ := common_scaler odd hu.2.2 hv.2.2
  have oddS : Odd s := (Nat.odd_mul.mp (hs ▸ oddR)).2
  refine ⟨w*s, ⟨odd.mul hu.1, hu.2.1.mul oddS, ?_⟩,
    ⟨hv.1.mul oddS, odd.mul hv.2.1, ?_⟩⟩
  · rw [hs] at ga
    simpa only [mul_assoc, mul_comm, mul_left_comm] using ga
  · rw [hs] at gb
    simpa only [mul_assoc, mul_comm, mul_left_comm] using gb

private theorem even_scale {u v t : ℕ} (odd : Odd t) (h : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) u v) :
    Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) (t*u) (t*v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.tail (via_scale odd h)

private theorem good_repunit {k : ℕ} (hk : 2 ≤ k) : NoIsolatedOne (2^k-1) := by
  intro i hi
  simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hi ⊢
  by_cases h : i+1 < k
  · exact Or.inl h
  · exact Or.inr ⟨by omega, by omega⟩

private theorem good_bitwise {m : ℕ}
    (h : m &&& ((m <<< 1) ||| (m >>> 1)) = m) : NoIsolatedOne m := by
  intro i hi
  have check := congrArg (fun w : ℕ => w.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_or, hi, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at check
  rw [Nat.add_comm] at check
  exact check.symm

private theorem good_three : NoIsolatedOne 3 := by
  simpa only [show (2 : ℕ)^2-1=3 by decide] using good_repunit (by decide : 2≤2)

private theorem good_twentyseven : NoIsolatedOne 27 := good_bitwise (by decide +kernel)

private theorem nine_even_one : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) 9 1 := by
  refine Relation.ReflTransGen.single ⟨3,⟨by decide,by decide,?_⟩,⟨by decide,by decide,?_⟩⟩
  · exact good_twentyseven
  · exact good_three


private theorem even_symm {u v : ℕ} (h : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) u v) : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih =>
    obtain ⟨w, ha, hb⟩ := step
    exact ih.head ⟨w, edge_symm hb, edge_symm ha⟩

private theorem even_cancel {w u v : ℕ} (ow : Odd w) (ou : Odd u) (ov : Odd v)
    (h : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) (w*u) (w*v)) : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) u v := by
  let k := 2*w.totient
  have tpos : 0 < w.totient := Nat.totient_pos.mpr ow.pos
  have k2 : 2 ≤ k := by dsimp [k]; omega
  have mod : 2^k ≡ 1 [MOD w] := by
    have e : (2 : ℕ)^w.totient ≡ 1 [MOD w] := Nat.ModEq.pow_totient ow.coprime_two_left
    simpa only [k, pow_mul', one_pow] using e.pow 2
  obtain ⟨z,hz⟩ : w ∣ 2^k-1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp mod.symm
  have oddm : Odd ((2:ℕ)^k-1) := by
    have d : 2 ∣ (2:ℕ)^k := dvd_pow_self 2 (by omega : k ≠ 0)
    have hp : (1:ℕ) ≤ 2^k := Nat.one_le_pow _ _ (by decide)
    obtain ⟨t, ht⟩ := d
    rw [ht] at hp
    rw [Nat.odd_iff,ht]
    omega
  have oz : Odd z := (Nat.odd_mul.mp (hz ▸ oddm)).2
  have g : NoIsolatedOne (w*z) := hz ▸ good_repunit k2
  have e3 : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) (w*z) 3 :=
    Relation.ReflTransGen.single ⟨1,
      ⟨ow.mul oz, by decide, by simpa only [Nat.mul_one] using g⟩,
      ⟨by decide, by decide, good_three⟩⟩
  have t1 : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) (3*(w*z)) 1 :=
    (even_scale (by decide : Odd 3) e3).trans nine_even_one
  have uh : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) ((3*(w*z))*u) u := by
    simpa only [Nat.mul_comm, Nat.mul_one] using even_scale ou t1
  have vh : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) ((3*(w*z))*v) v := by
    simpa only [Nat.mul_comm, Nat.mul_one] using even_scale ov t1
  have middle : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) ((3*(w*z))*u) ((3*(w*z))*v) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      even_scale ((by decide : Odd 3).mul oz) h
  exact (even_symm uh).trans (middle.trans vh)

private theorem packet_word_eq (m : ℕ) : 21*((64^m-1)/21) + 1 = (64:ℕ)^m := by
  have h : ∃ z : ℕ, 21*z+1 = (64:ℕ)^m := by
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨z,hz⟩ := ih
      exact ⟨64*z+3, by rw [pow_succ,← hz]; ring⟩
  obtain ⟨z,hz⟩ := h
  rw [← hz]
  omega

private theorem odd_of_mod8 {u : ℕ} (h : u%8=1) : Odd u := by
  rw [Nat.odd_iff]
  omega

private theorem of_witness {u b : ℕ} (ou : Odd u) (ob : Odd b)
    (gb : NoIsolatedOne b) (g : NoIsolatedOne (u*b)) : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) u 1 :=
  Relation.ReflTransGen.single ⟨b, ⟨ou,ob,g⟩,
    ⟨ob,by decide,by simpa only [Nat.mul_one] using gb⟩⟩

private theorem scale_into_annulus {u S : ℕ} (hu : 9 ≤ u) (big : 8*u*(u+8) < S) :
    ∃ w : ℕ, w%8=1 ∧ S ≤ w*u ∧ w*(u+8) < 2*S := by
  let q := S/u
  -- Take the least 1 mod 8 above q, not above the next multiple of eight.
  let w' := 8*(q/8)+1 + (if q%8=0 then 0 else 8)
  have wmod : w'%8=1 := by dsimp [w']; split <;> omega
  have wb : q+1 ≤ w' ∧ w' ≤ q+8 := by dsimp [w']; split <;> omega
  have hpos : 0 < u := by omega
  have low : S ≤ w'*u :=
    ((Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self q)).le.trans
      (Nat.mul_le_mul_right u wb.1)
  have high : w'*u ≤ S+8*u := calc
    _ ≤ (q+8)*u := Nat.mul_le_mul_right u wb.2
    _ = q*u+8*u := Nat.add_mul q 8 u
    _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self S u) _
  have one : 1 ≤ u-8 := by omega
  have H := Nat.mul_le_mul_right S one
  have sub : u-8+8=u := by omega
  have mul_sub : (u-8)*S+8*S=u*S := by rw [← Nat.add_mul,sub]
  have lhs := Nat.mul_le_mul_left (u+8) high
  have rhs : (u+8)*(w'*u) < u*(2*S) := by
    nlinarith only [H,mul_sub,big,lhs]
  have eq : (u+8)*(w'*u) = u*(w'*(u+8)) := by ring
  rw [eq] at rhs
  exact ⟨w',wmod,low,Nat.lt_of_mul_lt_mul_left rhs⟩

private theorem compare_annulus (S : ℕ)
    (step : ∀ u : ℕ, u%8=1 → S ≤ u → u+8 < 2*S → Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) u (u+8))
    {a b : ℕ} (ma : a%8=1) (mb : b%8=1) (sa : S ≤ a) (ab : a ≤ b) (bs : b < 2*S) :
    Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) a b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases h : a=b
    · subst b; exact Relation.ReflTransGen.refl
    let c := b-8
    have cb : c+8=b := by omega
    have mc : c%8=1 := by omega
    have h₁ := ih c (by omega) mc (by omega) (by omega)
    have h₂ := step c mc (by omega) (by omega)
    rw [cb] at h₂
    exact h₁.trans h₂

private theorem one_mod_eight
    (adj : ∀ u : ℕ, 9 ≤ u → u%8=1 → Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) u (u+8))
    {u : ℕ} (hu : u%8=1) : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) u 1 := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rcases (show u=1 ∨ u=9 ∨ 17≤u by omega) with rfl|rfl|hu17
    · exact Relation.ReflTransGen.refl
    · exact nine_even_one
    let c := u-8
    have cb : c+8=u := by omega
    have mc : c%8=1 := by omega
    have e := adj c (by omega) mc
    rw [cb] at e
    exact (even_symm e).trans (ih c (by omega) mc)

private theorem five_even_one : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) 5 1 :=
  of_witness (by decide : Odd 5) (by decide : Odd 3) good_three (good_bitwise (by decide +kernel))

/-- The periodic affine packets have an odd common neighbor with 1 at
    every base-64 scale. The displayed equality specifies the all-3 word z. -/
def H1 : Prop :=
  ∀ m z a : ℕ, 21*z+1 = 64^m →
    NoIsolatedOne (z+16*a) → NoIsolatedOne (16*z+131*a) →
    z+16*a < 64^m → 16*z+131*a < 64^m →
    let S := (64 : ℕ)^(m+2)
    let t := 88*64^(m+1)+1+21*(64*a)
    ∃ b : ℕ, Odd b ∧ NoIsolatedOne b ∧ NoIsolatedOne ((S*S+t)*b)

/-- At arbitrarily large scales, bridge adjacent residue-1 vertices in
    [S,2*S). A common scaler brings both into the positive square band.
    For each endpoint one can give a certified packet or another odd
    common neighbor. Offsets not used by any bridge need not be covered. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ m ≥ K,
    let S := (64 : ℕ)^(m+2)
    let z := (64^m-1)/21
    let covered := fun t : ℕ =>
      (∃ a : ℕ, t = 88*64^(m+1)+1+21*(64*a) ∧
        NoIsolatedOne (z+16*a) ∧ NoIsolatedOne (16*z+131*a) ∧
        z+16*a < 64^m ∧ 16*z+131*a < 64^m) ∨
      (∃ b : ℕ, Odd b ∧ NoIsolatedOne b ∧ NoIsolatedOne ((S*S+t)*b))
    ∀ u : ℕ, u%8=1 → S ≤ u → u+8 < 2*S →
      ∃ w t₁ t₂ : ℕ, w%8=1 ∧ w*u = S*S+t₁ ∧ w*(u+8) = S*S+t₂ ∧
        t₁ ≤ 32*S ∧ t₂ ≤ 32*S ∧ covered t₁ ∧ covered t₂

theorem main : H1 → H2 → OMA.R_oeis_a289194_R3_H2_R1.H1 := by
  intro h₁ h₂
  have adj (u : ℕ) (u9 : 9 ≤ u) (u8 : u%8=1) : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) u (u+8) := by
    obtain ⟨m, hm, hband⟩ := h₂ (8*u*(u+8))
    let S := (64:ℕ)^(m+2)
    have mS : m < S := by
      have q : 2^(m+2) ≤ (64:ℕ)^(m+2) := Nat.pow_le_pow_left (by decide) _
      exact (lt_of_le_of_lt (by omega : m ≤ m+2) Nat.lt_two_pow_self).trans_le q
    have inside (v : ℕ) (v8 : v%8=1) (sv : S ≤ v) (vs : v+8 < 2*S) : Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) v (v+8) := by
      obtain ⟨w,t₁,t₂,w8,ht₁,ht₂,_,_,hp₁,hp₂⟩ := hband v v8 sv vs
      have get (t : ℕ) (ht :
          (∃ a : ℕ, t = 88*64^(m+1)+1+21*(64*a) ∧
            NoIsolatedOne ((64^m-1)/21+16*a) ∧ NoIsolatedOne (16*((64^m-1)/21)+131*a) ∧
            (64^m-1)/21+16*a < 64^m ∧ 16*((64^m-1)/21)+131*a < 64^m) ∨
          (∃ b : ℕ, Odd b ∧ NoIsolatedOne b ∧ NoIsolatedOne ((S*S+t)*b))) :
          ∃ b : ℕ, Odd b ∧ NoIsolatedOne b ∧ NoIsolatedOne ((S*S+t)*b) := by
        rcases ht with ⟨a,rfl,g₁,g₂,l₁,l₂⟩ | b
        · exact h₁ m ((64^m-1)/21) a (packet_word_eq m) g₁ g₂ l₁ l₂
        · exact b
      obtain ⟨b,ob,gb,g₁⟩ := get t₁ hp₁
      obtain ⟨c,oc,gc,g₂⟩ := get t₂ hp₂
      have ow := odd_of_mod8 w8
      have ov := odd_of_mod8 v8
      have op := odd_of_mod8 (show (v+8)%8=1 by omega)
      rw [← ht₁] at g₁
      rw [← ht₂] at g₂
      exact even_cancel ow ov op ((of_witness (ow.mul ov) ob gb g₁).trans
        (even_symm (of_witness (ow.mul op) oc gc g₂)))
    obtain ⟨w,w8,low,high⟩ := scale_into_annulus u9 (lt_of_le_of_lt hm mS)
    have eq₁ : (w*u)%8=1 := by rw [Nat.mul_mod,w8,u8]
    have eq₂ : (w*(u+8))%8=1 := by rw [Nat.mul_mod,w8,show (u+8)%8=1 by omega]
    exact even_cancel (odd_of_mod8 w8) (odd_of_mod8 u8) (odd_of_mod8 (by omega))
      (compare_annulus S inside eq₁ eq₂ low (Nat.mul_le_mul_left _ (by omega)) high)
  intro p _ hp
  have hp8 : p%8=1 ∨ p%8=5 := by omega
  rcases hp8 with r | r
  · exact one_mod_eight adj r
  · have r5 : (5*p)%8=1 := by rw [Nat.mul_mod,r]
    have op : Odd p := by rw [Nat.odd_iff]; omega
    have e := (one_mod_eight adj r5).trans (even_symm five_even_one)
    have goal := even_cancel (by decide : Odd 5) op (by decide : Odd 1)
      (show Relation.ReflTransGen (fun x y : ℕ => ∃ w, (Odd x ∧ Odd w ∧ NoIsolatedOne (x*w)) ∧
      (Odd w ∧ Odd y ∧ NoIsolatedOne (w*y))) (5*p) (5*1) from e)
    exact goal

end OMA.R_oeis_a289194_R3_H2_R1_H1_R1
