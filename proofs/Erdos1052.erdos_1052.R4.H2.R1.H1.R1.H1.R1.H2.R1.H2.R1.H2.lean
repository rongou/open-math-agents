import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-! Descent on the first coordinate of a negative Pell solution. -/

private lemma pellDiv (D u v : ℤ) (hu : 0 < u) (hv : 0 < v)
    (h : u^2 + 1 = D*v^2)
    (hmin : ∀ x y : ℤ, 0 ≤ x → x^2 + 1 = D*y^2 → u ≤ x)
    (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : x^2 + 1 = D*y^2) : u ∣ x := by
  generalize hn : x.natAbs = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    have hux := hmin x y hx e
    rcases eq_or_lt_of_le hux with rfl | hlt
    · exact dvd_refl _
    have hd : 0 < D := by
      by_contra! hz
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg v)]
    have hcross : u*y < v*x := by
      by_contra! bad
      have hb := mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr bad)
        (show 0 ≤ u*y+v*x by positivity))
      nlinarith [show D*(u*y)^2-D*(v*x)^2 = u^2-x^2 by
                   linear_combination x^2*h - u^2*e,
                 mul_pos (sub_pos.mpr hlt) (show 0 < x+u by omega)]
    let k := D*v*y-u*x
    have hk : 0 < k := by
      by_contra! bad
      have hb := mul_nonneg (neg_nonneg.mpr bad) (show 0 ≤ D*v*y+u*x by positivity)
      dsimp [k] at hb
      have hh : (D*v*y)^2-(u*x)^2 = u^2+x^2+1 := by
        linear_combination -(D*y^2)*h - (u^2+1)*e
      nlinarith [sq_nonneg x, sq_nonneg u]
    have hsmall : u*k < x := by
      dsimp [k]
      have hb := mul_pos (mul_pos hd hv) (sub_pos.mpr hcross)
      nlinarith [show D*v^2*x = (u^2+1)*x by rw [← h]]
    let z := x-2*u*k
    let w := (2*u^2+1)*y-2*u*v*x
    have ez : z^2+1 = D*w^2 := by
      dsimp [z,w,k]
      linear_combination (4*D*u^2*y^2-4*u^2*x^2)*(-h) + e
    have zsmall : z.natAbs < n := by
      rw [← hn, ← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg hx,
        abs_lt]
      dsimp [z]
      constructor <;> nlinarith [mul_pos hu hk]
    have hz := ih _ zsmall |z| |w| (abs_nonneg _) (abs_nonneg _)
      (by simpa [sq_abs] using ez) (Int.natAbs_abs z)
    have hz' : u ∣ z := (dvd_abs u z).mp hz
    have ht : u ∣ 2*u*k := ⟨2*k, by ring⟩
    exact (by simpa [z] using dvd_add hz' ht)

private lemma pellPrime (D : ℕ) (hd : 2 < D) (p q a b : ℕ)
    (hp : p.Prime) (hq : q.Prime) (ep : p^2+1=D*a^2) (eqn : q^2+1=D*b^2) : p=q := by
  classical
  let P := fun x : ℕ => ∃ y : ℕ, x^2+1=D*y^2
  have ex : ∃ x, P x := ⟨p,a,ep⟩
  let u := Nat.find ex
  obtain ⟨v, hv⟩ := Nat.find_spec ex
  change u^2+1=D*v^2 at hv
  have vv : 0 < v := by by_contra! h; interval_cases v <;> simp at hv
  have uu : 1 < u := by
    have := Nat.mul_le_mul_left D (show 1 ≤ v^2 by exact Nat.succ_le_of_lt (by positivity))
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    nlinarith
  have divides (x y : ℕ) (he : x^2+1=D*y^2) : u ∣ x := by
    apply Int.natCast_dvd_natCast.mp
    apply pellDiv (D:ℤ) u v (by exact_mod_cast (by omega : 0 < u))
      (by exact_mod_cast vv) (by exact_mod_cast hv) _ x y (by positivity) (by positivity)
      (by exact_mod_cast he)
    intro t s ht hs
    have hs' : P t.natAbs := by
      refine ⟨s.natAbs, ?_⟩
      exact_mod_cast (show (t.natAbs:ℤ)^2+1=(D:ℤ)*(s.natAbs:ℤ)^2 by simpa using hs)
    have hle : u ≤ t.natAbs := Nat.find_min' ex hs'
    exact_mod_cast (show (u:ℤ) ≤ t by simpa [abs_of_nonneg ht] using
      (show (u:ℤ) ≤ (t.natAbs:ℤ) by exact_mod_cast hle))
  exact ((hp.eq_one_or_self_of_dvd u (divides p a ep)).resolve_left (by omega)).symm.trans
    ((hq.eq_one_or_self_of_dvd u (divides q b eqn)).resolve_left (by omega))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  refine ⟨4, fun m hm S hS => ?_⟩
  have hm0 : 0 < m := by by_contra! h; interval_cases m; simp at hm
  choose a ha using fun q (hq : q ∈ S) => (hS q hq).2
  let f := fun q : S => let n := a q q.property; if n < 2 then n else 2+n%2
  have hf : Function.Injective f := by
    intro p q he
    have ep := ha p p.property
    have eqn := ha q q.property
    let i := a p p.property
    let j := a q q.property
    change (p:ℕ)^2+1=m*5^i at ep
    change (q:ℕ)^2+1=m*5^j at eqn
    change (if i < 2 then i else 2+i%2) = (if j < 2 then j else 2+j%2) at he
    apply Subtype.ext
    by_cases hi : i < 2
    · have hij : i=j := by split_ifs at he <;> omega
      rw [hij] at ep
      nlinarith
    · have hj : 2 ≤ j := by split_ifs at he <;> omega
      have hij : i%2=j%2 := by split_ifs at he <;> omega
      have expand (n : ℕ) (hn : 2 ≤ n) :
          m*5^n=(m*25*5^(n%2))*(5^(n/2-1))^2 := by
        conv_lhs => rw [show n = 2+n%2+(n/2-1)*2 by omega]
        rw [pow_add, pow_add, pow_mul]
        ring
      rw [expand i (by omega)] at ep
      rw [expand j hj, ← hij] at eqn
      exact pellPrime _ (by have := Nat.mul_le_mul_left (m*25) (show 1 ≤ 5^(i%2) by exact Nat.succ_le_of_lt (by positivity)); omega)
        _ _ _ _ (hS _ p.property).1 (hS _ q.property).1 ep eqn
  let g : S → Fin 4 := fun q => ⟨f q, by dsimp [f]; split <;> omega⟩
  simpa using Fintype.card_le_of_injective g (fun _ _ h => hf (congrArg Fin.val h))
