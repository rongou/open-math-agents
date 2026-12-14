import OMAReductions.R_oeis_a289194_R3_H2_R1_H1_R1

namespace PeriodicPackets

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

private theorem mask_good {x : ℕ}
    (h : x &&& ((x <<< 1) ||| (x >>> 1))=x) : NoIsolatedOne x := by
  intro i hi
  have p := congrArg (·.testBit i) h
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_or,
    hi,Bool.true_and,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at p
  rw [Nat.add_comm] at p
  exact p.symm

private def threes : ℕ → ℕ
  | 0 => 0
  | k+1 => 3+64*threes k

private theorem threes_eq (k : ℕ) : 21*threes k+1=64^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [threes,pow_succ]; omega

private theorem good_threes_shift (k : ℕ) : NoIsolatedOne (16*threes k) := by
  induction k with
  | zero => exact mask_good (by decide)
  | succ k ih =>
    have h : 16*threes (k+1)=64*(16*threes k)+48 := by rw [threes]; ring
    rw [h]
    exact good_concat (k:=6) ih (mask_good (by decide)) (by decide)

private theorem product_split {Q z v : ℕ} (E : 21*z+1=Q) :
    let S := 64*Q
    let Z := 64*z+3
    (88*Q+1+21*v)*(16*Z+7) =
      S*S+S*(Z+9+16*v)+(24*Q+16*z+7+131*v) := by
  subst Q
  dsimp only
  ring

private theorem periodic_affine_packet {m a : ℕ}
    (hh : NoIsolatedOne (threes m+16*a)) (hl : NoIsolatedOne (16*threes m+131*a))
    (hb : threes m+16*a<64^m) (lb : 16*threes m+131*a<64^m) :
    let S := 64^(m+2)
    let t := 88*64^(m+1)+1+21*(64*a)
    4*S < 3*t ∧ 2*t < 3*S ∧ t%8=1 ∧
      ∃ w<S, Odd w ∧ NoIsolatedOne w ∧ NoIsolatedOne ((S*S+t)*w) := by
  let P := 64^m
  let Q := 64^(m+1)
  let S := 64^(m+2)
  let z := threes (m+1)
  let Z := threes (m+2)
  let v := 64*a
  let t := 88*Q+1+21*v
  let w := 16*Z+7
  let H := Z+9+16*v
  let L := 24*Q+16*z+7+131*v
  have pQ : Q=64*P := by dsimp [Q,P]; rw [pow_succ,mul_comm]
  have qS : S=64*Q := by
    dsimp [S,Q]
    rw [show m+2=(m+1)+1 by omega,pow_succ,mul_comm]
  have EQ : 21*z+1=Q := threes_eq _
  have ES : 21*Z+1=S := threes_eq _
  have Ez : 21*threes m+1=P := threes_eq _
  have zZ : Z=64*z+3 := by change 3+64*z=64*z+3; omega
  have zpr : z=threes m+3*P := by omega
  have zlo : z=3+64*threes m := rfl
  have p0 : 0<P := by dsimp [P]; positivity
  change threes m+16*a<P at hb
  change 16*threes m+131*a<P at lb
  have tmod : t%8=1 := by dsimp [t,v]; omega
  have tl : 4*S<3*t := by dsimp [t,v]; omega
  have tu : 2*t<3*S := by dsimp [t,v]; omega
  have wb : w<S := by dsimp [w]; omega
  have wo : Odd w := by rw [Nat.odd_iff]; dsimp [w]; omega
  have wG : NoIsolatedOne w := by
    have e : w=64*(16*z)+55 := by dsimp only [w]; rw [zZ]; ring
    rw [e]
    exact good_concat (k:=6) (good_threes_shift _) (mask_good (by decide)) (by decide)
  have w1G : NoIsolatedOne (w+1) := by
    have e : w+1=64*(16*z)+56 := by dsimp only [w]; rw [zZ]; ring
    rw [e]
    exact good_concat (k:=6) (good_threes_shift _) (mask_good (by decide)) (by decide)
  have eH : H=64*(P*3+(threes m+16*a))+12 := by dsimp only [H,v]; rw [zZ,zpr]; ring
  have eL : L=64*(P*24+(16*threes m+131*a))+55 := by dsimp only [L,v]; rw [zlo,pQ]; ring
  have powP : P=2^(6*m) := by dsimp [P]; rw [pow_mul]; rfl
  have HG : NoIsolatedOne H := by
    rw [eH,powP]
    exact good_concat (k:=6) (good_concat (mask_good (by decide)) hh (powP ▸ hb))
      (mask_good (by decide)) (by decide)
  have LG : NoIsolatedOne L := by
    rw [eL,powP]
    exact good_concat (k:=6) (good_concat (mask_good (by decide)) hl (powP ▸ lb))
      (mask_good (by decide)) (by decide)
  have hB : H<S := by rw [eH]; omega
  have lB : L<S := by rw [eL]; omega
  have ht : t*w=S*S+S*H+L := by
    dsimp only [t,w,H,L]
    rw [qS,zZ]
    exact product_split EQ
  have E : (S*S+t)*w=S*S*(w+1)+(S*H+L) := by
    calc
      _ = S*S*w+t*w := by ring
      _ = _ := by rw [ht]; ring
  have powS : S=2^(6*(m+2)) := by dsimp [S]; rw [pow_mul]; rfl
  have bG : NoIsolatedOne (S*H+L) := by rw [powS]; exact good_concat HG LG (powS ▸ lB)
  have bB : S*H+L<S*S := by
    have h := Nat.mul_le_mul_left S (show H+1≤S by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  have sP : S*S=2^(2*(6*(m+2))) := by
    rw [powS, ← pow_add, show 6*(m+2)+6*(m+2)=2*(6*(m+2)) by omega]
  refine ⟨tl,tu,tmod,w,wb,wo,wG,?_⟩
  change NoIsolatedOne ((S*S+t)*w)
  rw [E,sP]
  exact good_concat w1G bG (sP ▸ bB)

end PeriodicPackets

theorem OMA.solution : OMA.R_oeis_a289194_R3_H2_R1_H1_R1.H1 := by
  intro m z a ez gh gl bh bl
  have e : z = PeriodicPackets.threes m := by
    have := PeriodicPackets.threes_eq m
    omega
  subst z
  obtain ⟨_,_,_,w,_,ow,gw,gu⟩ := PeriodicPackets.periodic_affine_packet gh gl bh bl
  exact ⟨w,ow,gw,gu⟩
