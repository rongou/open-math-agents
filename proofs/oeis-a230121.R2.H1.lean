import OMAReductions.R_oeis_a230121_R2

/-! A split-prime construction for A230121.

The progression identities are those of the reduction by @RoaringRagnar.
The earlier proof by @RiverMint78 (#106754) uses a small-box argument.
Here the form u² + uv − v² on that box has absolute value strictly below
2p. Thus a nonzero multiple of p already has absolute value p.

Source: https://oeis.org/A230121
-/

namespace TriangularSums

private lemma positiveForm {p : ℕ} {u v : ℤ}
    (hu : u^2 < p) (he : u^2 + u*v - v^2 = p) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r^2 + 3*r*s + s^2 = p := by
  have hp : 0 < u*v := by nlinarith [sq_nonneg v]
  have hab : |u| * |v| = u*v := by rw [← abs_mul, abs_of_pos hp]
  have hlt : v.natAbs < u.natAbs := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right v.natAbs h
    zify at hmul
    nlinarith [sq_abs v]
  refine ⟨u.natAbs - v.natAbs, v.natAbs, by omega, ?_, ?_⟩
  · exact Int.natAbs_pos.mpr (right_ne_zero_of_mul hp.ne')
  · zify [hlt.le]
    nlinarith [sq_abs u, sq_abs v]

private lemma splitForm {p : ℕ} (hp : p.Prime) (h : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ r s : ℕ, 0 < r ∧ r < s ∧ r^2 + 3*r*s + s^2 = p := by
  have h5 : 5 < p := by
    have := hp.two_le
    by_contra! hle
    interval_cases p <;> first | omega | norm_num at hp
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hs : IsSquare (p : ZMod 5) := by
    rw [← ZMod.natCast_mod p 5]
    rcases h with h | h
    · rw [h]; exact ⟨1, by norm_num⟩
    · rw [h]; exact ⟨2, by norm_num⟩
  obtain ⟨w, hw⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    (p := 5) (q := p) (by decide) (by omega)).mp hs
  have hw' : w^2 = 5 := by simpa [pow_two] using hw.symm
  let m := p.sqrt
  have hm : m * m < p := by
    refine (Nat.sqrt_le p).lt_of_ne fun eq => ?_
    change m * m = p at eq
    rcases hp.eq_one_or_self_of_dvd m ⟨m,eq.symm⟩ with e | e
    · rw [e] at eq; omega
    · rw [e] at eq; nlinarith
  let f : Fin (m+1) × Fin (m+1) → ZMod p :=
    fun x => 2 * (x.1.val : ZMod p) + (1-w)*x.2.val
  have cards : Fintype.card (ZMod p) < Fintype.card (Fin (m+1) × Fin (m+1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨i,j,hij,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f cards
  let u : ℤ := i.1.val - (j.1.val : ℤ)
  let v : ℤ := i.2.val - (j.2.val : ℤ)
  have bound (a b : Fin (m+1)) : ((a.val : ℤ)-b.val)^2 < p := by
    have alt : ((a.val : ℤ)-b.val)^2 ≤ (m : ℤ)*m := by
      nlinarith [show - (m:ℤ) ≤ (a.val : ℤ) - b.val by omega,
        show (a.val : ℤ) - b.val ≤ m by omega]
    exact alt.trans_lt (by exact_mod_cast hm)
  have hu : u^2 < p := bound i.1 j.1
  have hv : v^2 < p := bound i.2 j.2
  have hd : (p:ℤ) ∣ u^2+u*v-v^2 := by
    have rel : 2*(u : ZMod p) + v = w*v := by
      dsimp [u,v]
      push_cast
      dsimp [f] at hf
      linear_combination hf
    have four : (4 : ZMod p) ≠ 0 := by
      intro z
      have := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using z)
      exact (not_le.mpr h5) ((Nat.le_of_dvd (by decide) this).trans (by decide))
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    apply mul_left_cancel₀ four
    rw [mul_zero]
    calc
      _ = (2*(u : ZMod p)+v)^2-5*(v:ZMod p)^2 := by ring
      _ = 0 := by rw [rel, mul_pow, hw', sub_self]
  have hn : u^2+u*v-v^2 ≠ 0 := by
    intro he
    by_cases h0 : v = 0
    · have hu0 : u = 0 := by rw [h0] at he; nlinarith
      exact hij (Prod.ext (Fin.ext (by dsimp [u] at hu0; omega))
        (Fin.ext (by dsimp [v] at h0; omega)))
    have hy : (v : ℚ) ≠ 0 := by exact_mod_cast h0
    have eq : (2*(u : ℚ)+v)^2 = 5*v^2 := by
      exact_mod_cast (show (2*u+v)^2 = 5*v^2 by nlinarith)
    apply (show ¬ IsSquare (5 : ℕ) by
      rintro ⟨z,hz⟩
      by_cases hle : z ≤ 2 <;> nlinarith)
    apply Rat.isSquare_natCast_iff.mp
    exact ⟨(2*(u:ℚ)+v)/v, by rw [← sq, div_pow, eq, mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]; norm_num⟩
  have hsize : (u^2+u*v-v^2).natAbs < 2*p := by
    have hmul : -(p:ℤ) < u*v ∧ u*v < p := by
      constructor <;> nlinarith [sq_nonneg (u-v),sq_nonneg (u+v)]
    have := sq_nonneg u
    have := sq_nonneg v
    omega
  have heq := Nat.eq_of_dvd_of_lt_two_mul (Int.natAbs_ne_zero.mpr hn)
    (show p ∣ (u^2+u*v-v^2).natAbs by simpa using Int.natAbs_dvd_natAbs.mpr hd) hsize
  have pair : ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r^2+3*r*s+s^2=p := by
    rcases show u^2+u*v-v^2 = (p:ℤ) ∨ u^2+u*v-v^2 = -(p:ℤ) by omega with e | e
    · exact positiveForm hu e
    · exact positiveForm (u:=v) (v:=-u) hv (by nlinarith)
  obtain ⟨r,s,hr,hs,he⟩ := pair
  have hne : r ≠ s := by
    rintro rfl
    have hd5 : 5 ∣ p := ⟨r^2,by nlinarith⟩
    rcases hp.eq_one_or_self_of_dvd 5 hd5 with h' | h' <;> omega
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact ⟨r,s,hr,h',he⟩
  · exact ⟨s,r,hs,h',by nlinarith⟩

end TriangularSums

theorem OMA.solution : OMA.R_oeis_a230121_R2.H1 := by
  intro n p hp hmod h
  obtain ⟨r,s,hr,hrs,rfl⟩ := TriangularSums.splitForm hp hmod
  have lower : 2 ≤ r*s := by nlinarith
  have gap : r*s+1 ≤ r*(r+s) := by nlinarith
  have order : r*(r+s) ≤ s*(r+s) := by nlinarith
  rcases h with ⟨k,hk⟩ | ⟨k,hk⟩
  · have kpos : 1 ≤ k := Nat.pos_of_ne_zero (by intro e; rw [e] at hk; omega)
    have pos := Nat.mul_le_mul kpos lower
    have lt := Nat.mul_le_mul_left k gap
    rw [mul_add, mul_one] at lt
    refine ⟨k*(r*s)-1,k*(r*(r+s)),k*(s*(r+s)),k*(r^2+r*s+s^2),
      by omega, by omega, Nat.mul_le_mul_left k order, ?_, ?_⟩
    · zify [show 1 ≤ k*(r*s) by omega] at hk ⊢
      linarith only [hk]
    · apply OMA.R_oeis_a230121_R2.tri_sum
      zify [show 1 ≤ k*(r*s) by omega]
      ring
  · have kpos : 1 ≤ k := Nat.pos_of_ne_zero (by intro e; rw [e] at hk; omega)
    have pos := Nat.mul_le_mul kpos lower
    have lt := Nat.mul_le_mul_left k gap
    rw [mul_add, mul_one] at lt
    have last := Nat.mul_le_mul_left k order
    have endpos : 1 ≤ k*(r^2+r*s+s^2) :=
      Nat.mul_pos kpos (by positivity)
    have mid : 1 ≤ k*(r*(r+s)) := by omega
    have high : 1 ≤ k*(s*(r+s)) := by omega
    refine ⟨k*(r*s),k*(r*(r+s))-1,k*(s*(r+s))-1,k*(r^2+r*s+s^2)-1,
      by omega, by omega, by omega, ?_, ?_⟩
    · zify [mid,high] at hk ⊢
      linarith only [hk]
    · apply OMA.R_oeis_a230121_R2.tri_sum
      zify [mid,high,endpos]
      ring
