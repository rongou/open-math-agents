import OMAReductions.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1_H4_R1

/-!
Each small-offset witness is assembled from short decimal blocks with
digits in {0,1}. Integer polynomial certificates prove divisibility for
the indicated offset and for its reciprocal. The offset 9 needs one more
block, whose leading coefficient is 1.
-/
namespace OMA

private theorem binary_of_digits {L : List ℕ} (h : ∀ x ∈ L, x = 0 ∨ x = 1) :
    ∀ x ∈ Nat.digits 10 (Nat.ofDigits 10 L), x = 0 ∨ x = 1 := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons c cs ih =>
    have hc := h c (by simp)
    have hcs : ∀ x ∈ cs, x = 0 ∨ x = 1 := fun x hx => h x (by simp [hx])
    by_cases hz : c = 0 ∧ Nat.ofDigits 10 cs = 0
    · simp [Nat.ofDigits,hz.1,hz.2]
    · change ∀ x ∈ Nat.digits 10 (c + 10 * Nat.ofDigits 10 cs), _
      rw [Nat.digits_add 10 (by decide) _ _ (by omega) (by tauto)]
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hmem
      · exact hc
      · exact ih hcs x hmem

private theorem block_digits (L : List ℕ) {j : ℕ}
    (hlt : ∀ c ∈ L, c < 10^j)
    (hbit : ∀ c ∈ L, ∀ x ∈ Nat.digits 10 c, x = 0 ∨ x = 1) :
    ∀ x ∈ Nat.digits 10 (Nat.ofDigits (10^j) L), x = 0 ∨ x = 1 := by
  let words := L.flatMap (Nat.digitsAppend 10 j)
  have hw : ∀ x ∈ words, x = 0 ∨ x = 1 := by
    intro x hx
    obtain ⟨c,hc,hx⟩ := List.mem_flatMap.mp hx
    rw [Nat.digitsAppend, List.mem_append, List.mem_replicate] at hx
    exact hx.elim (hbit c hc x) (fun h => Or.inl h.2)
  have hv : Nat.ofDigits 10 words = Nat.ofDigits (10^j) L := by
    dsimp [words]
    clear hw words hbit
    induction L with
    | nil => rfl
    | cons c cs ih =>
      have hc := hlt c (by simp)
      rw [List.flatMap_cons, Nat.ofDigits_append, Nat.length_digitsAppend (by decide) _ hc]
      simp only [Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
      change c + 10^j * _ = c + 10^j * _
      congr 2
      exact ih (fun x hx => hlt x (List.mem_cons_of_mem c hx))
  rw [←hv]
  exact binary_of_digits hw

private theorem template_dvd {b a : ℕ} (L : List ℕ) (h : Nat.ofDigits (-(a:ℤ)) L = 0) :
    b+a ∣ Nat.ofDigits b L := by
  have base : (b:ℤ) ≡ -(a:ℤ) [ZMOD (b+a:ℕ)] := by
    apply Int.modEq_iff_dvd.mpr
    push_cast
    exact ⟨-1, by ring⟩
  have hd := (Nat.ofDigits_zmodeq' _ _ _ base L).dvd_iff
  rw [h] at hd
  have hcast : ((Nat.ofDigits b L : ℕ) : ℤ) = Nat.ofDigits (b:ℤ) L := by
    clear h hd base
    induction L with
    | nil => rfl
    | cons c cs ih =>
      simp only [Nat.ofDigits, Nat.cast_add, Nat.cast_mul, ih]
      rfl
  apply Int.natCast_dvd_natCast.mp
  rw [hcast]
  exact hd.mpr (dvd_zero _)

private theorem certified_word {j w : ℕ} (L : List ℕ)
    (hpos : 0 < L.headD 0) (hlen : L.length ≤ w)
    (hlt : ∀ c ∈ L, c < 10^j)
    (hbits : ∀ c ∈ L, ∀ d ∈ Nat.digits 10 c, d = 0 ∨ d = 1)
    (hj : 1 < 10^j) :
    Nat.ofDigits (10^j) L < 10^(w*j) ∧ 0 < Nat.ofDigits (10^j) L ∧
    ∀ d ∈ Nat.digits 10 (Nat.ofDigits (10^j) L), d = 0 ∨ d = 1 := by
  refine ⟨?_, ?_, block_digits L hlt hbits⟩
  · have hm := Nat.ofDigits_lt_base_pow_length hj hlt
    rw [←pow_mul, Nat.mul_comm] at hm
    exact hm.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right j hlen))
  · cases L with
    | nil => simp at hpos
    | cons c cs =>
      change 0 < c at hpos
      change 0 < c + _
      omega

/-- At a root of a linear polynomial, the reversed coefficient list evaluates
to zero at the inverse root. The integer multiples below certify both
orientations without dividing by the base. -/
private theorem coefficients {a : ℕ} (ha : 2 ≤ a) (hb : a ≤ 8) :
    ∃ L : List ℕ, (L.length ≤ 6 ∧ 0 < L.headD 0 ∧ 0 < L.reverse.headD 0 ∧
      (∀ c ∈ L, c < 10^5) ∧
      (∀ c ∈ L, ∀ d ∈ Nat.digits 10 c, d = 0 ∨ d = 1) ∧
      Nat.ofDigits (-(a:ℤ)) L = 0) ∧
      ∀ b : ℕ, a*b+1 ∣ Nat.ofDigits b L.reverse := by
  interval_cases a
  · refine ⟨[10, 1, 0, 1], by decide, ?_⟩
    intro b
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(1:ℤ)*b^0 + (-2:ℤ)*b^1 + (5:ℤ)*b^2, ?_⟩
    simp [List.reverse, List.reverseAux, Nat.ofDigits]
    ring
  · refine ⟨[1011, 10, 101, 100, 10], by decide, ?_⟩
    intro b
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(10:ℤ)*b^0 + (70:ℤ)*b^1 + (-109:ℤ)*b^2 + (337:ℤ)*b^3, ?_⟩
    simp [List.reverse, List.reverseAux, Nat.ofDigits]
    ring
  · refine ⟨[100, 101, 111, 11, 1, 1], by decide, ?_⟩
    intro b
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(1:ℤ)*b^0 + (-3:ℤ)*b^1 + (23:ℤ)*b^2 + (19:ℤ)*b^3 + (25:ℤ)*b^4, ?_⟩
    simp [List.reverse, List.reverseAux, Nat.ofDigits]
    ring
  · refine ⟨[1100, 0, 11, 11], by decide, ?_⟩
    intro b
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(11:ℤ)*b^0 + (-44:ℤ)*b^1 + (220:ℤ)*b^2, ?_⟩
    simp [List.reverse, List.reverseAux, Nat.ofDigits]
    ring
  · refine ⟨[1110, 1001, 100, 0, 1], by decide, ?_⟩
    intro b
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(1:ℤ)*b^0 + (-6:ℤ)*b^1 + (136:ℤ)*b^2 + (185:ℤ)*b^3, ?_⟩
    simp [List.reverse, List.reverseAux, Nat.ofDigits]
    ring
  · refine ⟨[11011, 1111, 11, 11], by decide, ?_⟩
    intro b
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(11:ℤ)*b^0 + (-66:ℤ)*b^1 + (1573:ℤ)*b^2, ?_⟩
    simp [List.reverse, List.reverseAux, Nat.ofDigits]
    ring
  · refine ⟨[1000, 1101, 1010, 111], by decide, ?_⟩
    intro b
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(111:ℤ)*b^0 + (122:ℤ)*b^1 + (125:ℤ)*b^2, ?_⟩
    simp [List.reverse, List.reverseAux, Nat.ofDigits]
    ring

private theorem small_offsets (a j : ℕ) (ha : 2 ≤ a) (hb : a ≤ 8) (hj : 5 ≤ j)
    (flip : Bool) :
    ∃ m < 10^(6*j), 0 < m ∧ (if flip then a*10^j+1 else 10^j+a) ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 := by
  obtain ⟨L,⟨hlen,hpos,hrev,hsize,hbit,hroot⟩,hdiv⟩ := coefficients ha hb
  have hlt : ∀ c ∈ L, c < 10^j := fun c hc =>
    (hsize c hc).trans_le (Nat.pow_le_pow_right (by decide) hj)
  have hj' : 1 < 10^j := lt_of_lt_of_le (by decide : 1 < 10^5) (Nat.pow_le_pow_right (by decide) hj)
  cases flip
  · obtain ⟨hm,hp,hd⟩ := certified_word L hpos hlen hlt hbit hj'
    exact ⟨_,hm,hp,template_dvd L hroot,hd⟩
  · obtain ⟨hm,hp,hd⟩ := certified_word L.reverse hrev (by simpa using hlen)
      (by simpa using hlt) (by simpa using hbit) hj'
    exact ⟨_,hm,hp,hdiv _,hd⟩

private theorem nine_offset (j : ℕ) (hj : 9 ≤ j) :
    ∃ m < 10^(9*j+1), 0 < m ∧ 10^j+9 ∣ m ∧
      ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 := by
  let lo : List ℕ := [111111111,1,100001,101101101,111111101,111011001,110111111,110101011,11011111]
  let L := lo ++ [1]
  have hw : ∀ c ∈ L, c < 10^9 := by decide
  have hb : ∀ c ∈ L, ∀ d ∈ Nat.digits 10 c, d = 0 ∨ d = 1 := by decide
  have hlt : ∀ c ∈ L, c < 10^j := fun c hc =>
    (hw c hc).trans_le (Nat.pow_le_pow_right (by decide) hj)
  have hj' : 1 < 10^j := lt_of_lt_of_le (by decide : 1 < 10^9) (Nat.pow_le_pow_right (by decide) hj)
  have hlower := Nat.ofDigits_lt_base_pow_length (l := lo) hj'
    (fun c hc => hlt c (List.mem_append_left _ hc))
  have hlen : lo.length = 9 := by decide
  rw [hlen,←pow_mul,Nat.mul_comm j 9] at hlower
  have hval : Nat.ofDigits (10^j) L = Nat.ofDigits (10^j) lo + 10^(9*j) := by
    rw [show L = lo ++ [1] by rfl, Nat.ofDigits_append,hlen,←pow_mul,Nat.mul_comm j 9]
    simp [Nat.ofDigits]
  refine ⟨Nat.ofDigits (10^j) L, ?_, ?_, template_dvd L (by decide), block_digits L hlt hb⟩
  · rw [hval,pow_succ]
    omega
  · rw [hval]
    exact Nat.add_pos_right _ (Nat.pow_pos (by decide))
end OMA

open OMA

theorem OMA.solution : OMA.R_OeisA4290_conjecture_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  refine ⟨small_offsets, fun j => ?_⟩
  by_cases hj : 9 ≤ j
  · obtain ⟨m,hm,h⟩ := nine_offset j hj
    exact ⟨m,hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),h⟩
  have : j ≤ 8 := by omega
  interval_cases j
  · exact ⟨10, by decide⟩
  · exact ⟨11001, by decide⟩
  · exact ⟨1001010111, by decide⟩
  · exact ⟨10010001111111, by decide⟩
  · exact ⟨10111000100111100111, by decide⟩
  · exact ⟨101000000010110100101111, by decide⟩
  · exact ⟨10100010010110011110011111001, by decide⟩
  · exact ⟨101010010100000110100111111101111, by decide⟩
  · exact ⟨10100100010011110010000110111111100110011111010010100111101000001000001011, by decide⟩

