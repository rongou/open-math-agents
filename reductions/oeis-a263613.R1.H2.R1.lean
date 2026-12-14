import OMAReductions.R_oeis_a263613_R1

-- Reduction oeis-a263613.R1.H2.R1 of step oeis-a263613.R1.H2
-- Credit: @i-qedaudit

namespace OMA.R_oeis_a263613_R1_H2_R1

open OMA.S_oeis_a263613

/-- Read the low digits in the opposite order to obtain the leading block of a palindrome. -/
private def topBlock (w : List ℕ) : ℕ := Nat.ofDigits 4 w.reverse

private def cubeBlock (w : List ℕ) : ℕ :=
  topBlock (Nat.digitsAppend 4 w.length ((Nat.ofDigits 4 w)^3 % 4^w.length))

/-- Necessary interval overlap for a cube with one extra digit beyond the raw convolution. -/
private def viable (w : List ℕ) : Bool :=
  let k := w.length
  let p := topBlock w
  let q := cubeBlock w
  let scale := 4^(2*k-1)
  decide (4^(k-1) ≤ q ∧ p^3 < (q+1)*scale ∧ q*scale < (p+1)^3)

private def extensions (w : List ℕ) : List (List ℕ) :=
  (List.range 4).map fun d => w ++ [d]

private def rows : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => ((rows k).flatMap extensions).filter viable

private def finished (w : List ℕ) : Bool :=
  let n := Nat.ofDigits 4 w
  decide (0 < w.length ∧ topBlock w = n ∧
    (Nat.digits 4 (n^3)).length + 1 = 3*w.length ∧
    (Nat.digits 4 (n^3)).reverse = Nat.digits 4 (n^3))

private lemma topBlock_take {n : ℕ} (hp : IsBase4Palindrome n) (k : ℕ) :
    topBlock ((Nat.digits 4 n).take k) = n / 4^((Nat.digits 4 n).length-k) := by
  unfold topBlock
  rw [List.reverse_take, hp, Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 4)]

private lemma cubeBlock_take {r k : ℕ} (hp : IsBase4Palindrome (r^3))
    (hr : k ≤ (Nat.digits 4 r).length) (hc : k ≤ (Nat.digits 4 (r^3)).length) :
    cubeBlock ((Nat.digits 4 r).take k) = r^3 / 4^((Nat.digits 4 (r^3)).length-k) := by
  let l := (Nat.digits 4 (r^3)).take k
  have hval : (Nat.ofDigits 4 ((Nat.digits 4 r).take k))^3 % 4^k = Nat.ofDigits 4 l := by
    rw [← Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2 ≤ 4), ← Nat.pow_mod]
    exact Nat.self_mod_pow_eq_ofDigits_take k (r^3) (by decide)
  have him : Nat.digitsAppend 4 k (Nat.ofDigits 4 l) = l :=
    (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 4) k).1
      ⟨List.length_take_of_le hc, fun x hx => Nat.digits_lt_base (by decide : 1 < 4)
          (List.mem_of_mem_take hx)⟩
  rw [cubeBlock, List.length_take_of_le hr, hval, him]
  exact topBlock_take hp k

private lemma block_bounds (r D E s : ℕ) (hD : 0 < D) (hE : 0 < E) (heq : E = s*D^3) :
    (r / D)^3 < (r^3/E+1)*s ∧ (r^3/E)*s < (r/D+1)^3 := by
  have a := Nat.pow_le_pow_left (Nat.div_mul_le_self r D) 3
  have b : r^3 < ((r/D+1)*D)^3 := Nat.pow_lt_pow_left
    (by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ r hD) (by decide)
  have c := Nat.div_mul_le_self (r^3) E
  have d : r^3 < (r^3/E+1)*E := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (r^3) hE
  have hpos : 0 < D^3 := by positivity
  rw [mul_pow] at a b
  constructor
  · apply (Nat.mul_lt_mul_right hpos).mp
    simpa only [Nat.mul_assoc, ← heq] using a.trans_lt d
  · apply (Nat.mul_lt_mul_right hpos).mp
    simpa only [Nat.mul_assoc, ← heq] using c.trans_lt b

private lemma viable_take {r k : ℕ} (pr : IsBase4Palindrome r) (pc : IsBase4Palindrome (r^3))
    (len : (Nat.digits 4 (r^3)).length+1 = 3*(Nat.digits 4 r).length)
    (hk : 0 < k) (hr : k ≤ (Nat.digits 4 r).length) :
    viable ((Nat.digits 4 r).take k) = true := by
  let L := (Nat.digits 4 r).length
  let C := (Nat.digits 4 (r^3)).length
  change C+1 = 3*L at len
  change k ≤ L at hr
  have hc : k ≤ C := by omega
  have eqscale : 4^(C-k) = 4^(2*k-1)*(4^(L-k))^3 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have pair := block_bounds r (4^(L-k)) (4^(C-k)) (4^(2*k-1))
    (by positivity) (by positivity) eqscale
  have lb : 4^(C-1) ≤ r^3 := (Nat.lt_digits_length_iff (by decide : 1<4) (r^3)).mp
    (show C-1 < C by omega)
  have qpos : 4^(k-1) ≤ r^3/4^(C-k) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [← pow_add, show k-1+(C-k)=C-1 by omega]
    exact lb
  unfold viable
  rw [List.length_take_of_le hr, topBlock_take pr, cubeBlock_take pc hr hc]
  exact decide_eq_true ⟨qpos, pair⟩

private lemma live {r : ℕ} (pr : IsBase4Palindrome r) (pc : IsBase4Palindrome (r^3))
    (len : (Nat.digits 4 (r^3)).length+1 = 3*(Nat.digits 4 r).length)
    (k : ℕ) (hk : k ≤ (Nat.digits 4 r).length) : (Nat.digits 4 r).take k ∈ rows k := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    have hkl : k < (Nat.digits 4 r).length := hk
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, ih (by omega), ?_⟩,
      viable_take pr pc len (by omega) hk⟩
    rw [List.take_succ_eq_append_getElem hkl]
    apply List.mem_map.mpr
    refine ⟨_, List.mem_range.mpr (Nat.digits_lt_base (by decide : 1<4) (List.getElem_mem hkl)), rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem empty24 : rows 24 = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem noEnds : ∀ i : Fin 24, (rows i.val).any finished = false := by decide +kernel

private theorem no_middle_length {r : ℕ} (pr : IsBase4Palindrome r) (pc : IsBase4Palindrome (r^3)) :
    (Nat.digits 4 (r^3)).length+1 ≠ 3*(Nat.digits 4 r).length := by
  intro len
  let w := Nat.digits 4 r
  by_cases long : 24 ≤ w.length
  · have h := live pr pc len 24 long
    rw [empty24] at h
    exact List.not_mem_nil h
  have h := live pr pc len w.length (by rfl)
  change w.take w.length ∈ rows w.length at h
  rw [List.take_of_length_le (by rfl)] at h
  have noend := List.any_eq_false.mp (noEnds ⟨w.length,by omega⟩) w h
  have wpos : 0 < w.length := by dsimp [w]; omega
  have e : Nat.ofDigits 4 w = r := Nat.ofDigits_digits 4 r
  have t : topBlock w = r := by unfold topBlock; rw [show w.reverse=w from pr,e]
  apply noend
  simp only [finished, e, t, decide_eq_true_eq]
  exact ⟨wpos,True.intro,len,pc⟩


private lemma leading_digit {n : ℕ} (hp : IsBase4Palindrome n) :
    n / 4^((Nat.digits 4 n).length-1) = n % 4 := by
  have rem : n % 4 = Nat.ofDigits 4 ((Nat.digits 4 n).take 1) := by
    simpa using Nat.self_mod_pow_eq_ofDigits_take (p := 4) 1 n (by decide)
  rw [← topBlock_take hp 1, rem]
  unfold topBlock
  cases Nat.digits 4 n <;> simp

private lemma length_bounds {r : ℕ} (hr : 0 < r) :
    (Nat.digits 4 (r^3)).length ≤ 3*(Nat.digits 4 r).length ∧
      3*(Nat.digits 4 r).length ≤ (Nat.digits 4 (r^3)).length+2 := by
  let L := (Nat.digits 4 r).length
  let C := (Nat.digits 4 (r^3)).length
  have hL : 0 < L := by
    change 0 < (Nat.digits 4 r).length
    rw [Nat.lt_digits_length_iff (by decide : 1<4)]
    simpa only [pow_zero] using (show 1 ≤ r by omega)
  have lower : 4^(L-1) ≤ r :=
    (Nat.lt_digits_length_iff (by decide : 1<4) r).mp (show L-1 < L by omega)
  have upper : r < 4^L := (Nat.digits_length_le_iff (by decide : 1<4) r).mp le_rfl
  have lo := Nat.pow_le_pow_left lower 3
  have hi := Nat.pow_lt_pow_left upper (by decide : 3 ≠ 0)
  rw [← pow_mul] at lo hi
  have h₁ : C ≤ L*3 := (Nat.digits_length_le_iff (by decide : 1<4) (r^3)).mpr hi
  have h₂ : (L-1)*3 < C := (Nat.lt_digits_length_iff (by decide : 1<4) (r^3)).mpr lo
  change C ≤ 3*L ∧ 3*L ≤ C+2
  omega

private lemma long_ends_three {r : ℕ} (hr : 4 ≤ r) (pr : IsBase4Palindrome r)
    (pc : IsBase4Palindrome (r^3))
    (len : (Nat.digits 4 (r^3)).length = 3*(Nat.digits 4 r).length) : r % 4 = 3 := by
  let L := (Nat.digits 4 r).length
  let C := (Nat.digits 4 (r^3)).length
  change C = 3*L at len
  have hL : 1 < L := (Nat.lt_digits_length_iff (by decide : 1<4) r).mpr (by simpa using hr)
  have p : 4^(C-1) ≤ r^3 := (Nat.lt_digits_length_iff (by decide : 1<4) (r^3)).mp
    (show C-1 < C by omega)
  have uq : 1 ≤ r^3 / 4^(C-1) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using p)
  rw [show r^3 / 4^(C-1) = r^3 % 4 from leading_digit pc, Nat.pow_mod] at uq
  have bound := Nat.mod_lt r (by decide : 0 < 4)
  by_contra hn
  have one : r % 4 = 1 := by
    interval_cases h : r%4 <;> simp_all
  have lo := leading_digit pr
  change r/4^(L-1) = r%4 at lo
  have lt : r < 2*4^(L-1) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  have cube := Nat.pow_lt_pow_left lt (by decide : 3 ≠ 0)
  rw [mul_pow, ← pow_mul] at cube
  rw [show C-1=(L-1)*3+2 by omega,pow_add] at p
  norm_num at p cube
  omega

/-- Classify a root when its cube has the same digit length as its uncarried convolution. -/
def H1 : Prop :=
  ∀ r : ℕ, 4 ≤ r → IsBase4Palindrome r → IsBase4Palindrome (r^3) →
    (Nat.digits 4 (r^3)).length + 2 = 3 * (Nat.digits 4 r).length →
    ∃ k : ℕ, r = 4^(k+1)+1

/-- Exclude a multi-digit palindromic root beginning and ending with digit three. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → r % 4 = 3 → IsBase4Palindrome r → ¬ IsBase4Palindrome (r^3)

theorem main : H1 → H2 → OMA.R_oeis_a263613_R1.H2 := by
  intro short long r pr pc
  by_cases hr : 4 ≤ r
  · have bounds := length_bounds (show 0 < r by omega)
    have middle := no_middle_length pr pc
    by_cases upper : (Nat.digits 4 (r^3)).length = 3*(Nat.digits 4 r).length
    · exact (long r hr (long_ends_three hr pr pc upper) pr pc).elim
    · exact Or.inr (Or.inr (short r hr pr pc (by omega)))
  · have small : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases small with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact (show ¬IsBase4Palindrome (2^3) by unfold IsBase4Palindrome; decide) pc |>.elim
    · exact (show ¬IsBase4Palindrome (3^3) by unfold IsBase4Palindrome; decide) pc |>.elim

end OMA.R_oeis_a263613_R1_H2_R1
