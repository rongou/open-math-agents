import OMAReductions.R_oeis_a113191_R2

open OMA.S_oeis_a113191

private theorem luc_zrec (p n : ℕ) :
    (lucas (n + 2) : ZMod p) = lucas n + (lucas (n + 1) : ZMod p) := by
  exact Nat.cast_add (lucas n) (lucas (n + 1))

-- The Lucas product identity from ordinarybob's reduction, now with
-- the lower index m fixed and the two inductions shifted by 2 and 1.
private theorem luc_zprod (p m n : ℕ) :
    (lucas (m + 2*n) : ZMod p) + (-1 : ZMod p)^n * lucas m =
      (lucas (m+n) : ZMod p) * lucas n := by
  induction n using Nat.twoStepInduction generalizing m with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, pow_zero, one_mul, show lucas 0 = 2 from rfl,
      Nat.cast_ofNat]
    ring
  | one =>
    rw [Nat.mul_one, pow_one, show lucas 1 = 1 from rfl, Nat.cast_one, luc_zrec p m]
    ring
  | more n ih jh =>
    have a := ih (m + 2)
    have b := jh (m + 1)
    rw [show m + 2 + 2*n = (m + 2*n) + 2 by omega,
      show m + 2 + n = m + (n + 2) by omega, luc_zrec p m] at a
    rw [show m + 1 + 2*(n+1) = ((m + 2*n) + 2) + 1 by omega,
      show m + 1 + (n+1) = m + (n + 2) by omega, pow_succ] at b
    rw [show m + 2*(n+2) = ((m + 2*n) + 2) + 2 by omega,
      luc_zrec p ((m + 2*n) + 2), luc_zrec p n, pow_succ, pow_succ]
    linear_combination a + b

private theorem luc_zmultiple (p n : ℕ) (h : p ∣ lucas n) (t : ℕ) :
    (lucas (2*n*t) : ZMod p) = (-((-1 : ZMod p)^n))^t * 2 := by
  induction t with
  | zero => simp [show lucas 0 = 2 from rfl]
  | succ t ih =>
    have a := luc_zprod p (2*n*t) n
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr h, mul_zero, ih] at a
    rw [Nat.mul_succ, pow_succ]
    linear_combination a

private theorem luc_common (u v : ℕ) (hu : u%2=0) (hv : v%2=1) (p : ℕ) (hp : p.Prime)
    (du : p ∣ lucas u) (dv : p ∣ lucas v) : p = 2 := by
  have a := luc_zmultiple p u du v
  have b := luc_zmultiple p v dv u
  have eu : Even u := Nat.even_iff.mpr hu
  have ov : Odd v := Nat.odd_iff.mpr hv
  rw [eu.neg_one_pow, ov.neg_one_pow] at a
  rw [ov.neg_one_pow, neg_neg, one_pow, one_mul,
    show 2*v*u = 2*u*v by ring] at b
  have four : p ∣ 4 := by
    apply (ZMod.natCast_eq_zero_iff 4 p).mp
    push_cast
    linear_combination a - b
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from four))

open OMA.S_oeis_a113191

private theorem luc_seven (n : ℕ) : lucas n % 7 = lucas (n % 16) % 7 := by
  have shift (k : ℕ) : lucas (k + 16) % 7 = lucas k % 7 := by
    induction k using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k a b =>
      rw [show k + 2 + 16 = (k + 16) + 2 by omega]
      change (lucas (k + 16) + lucas (k + 16 + 1)) % 7 = (lucas k + lucas (k+1)) % 7
      rw [Nat.add_mod, a, show k + 16 + 1 = k + 1 + 16 by omega, b, ← Nat.add_mod]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 16
    · rw [Nat.mod_eq_of_lt h]
    obtain ⟨k,rfl⟩ : ∃ k, n = k + 16 := ⟨n-16, by omega⟩
    rw [shift, ih k (by omega), Nat.add_mod_right]

private theorem luc_odd_no (s y : ℕ) (hs : s%6=3) : lucas (s+s) ≠ 2*y^3 := by
  have table : ∀ i : Fin 16, i.val % 4 = 2 →
      lucas i.val % 7 = 3 ∨ lucas i.val % 7 = 4 := by decide
  have vals := table ⟨(s+s)%16, Nat.mod_lt _ (by decide)⟩
    (show (s+s)%16%4 = 2 by omega)
  have cubes : ∀ j : Fin 7, 2*j.val^3 % 7 ≠ 3 ∧ 2*j.val^3 % 7 ≠ 4 := by decide
  have obstruction : 2*y^3 % 7 ≠ 3 ∧ 2*y^3 % 7 ≠ 4 := by
    have h : 2*y^3 % 7 = 2*(y%7)^3 % 7 := by
      rw [Nat.mul_mod, Nat.pow_mod, ← Nat.mul_mod]
    rw [h]
    exact cubes ⟨y%7, Nat.mod_lt _ (by decide)⟩
  intro e
  have h := luc_seven (s+s)
  rw [e] at h
  rcases vals with h' | h'
  · exact obstruction.1 (h.trans h')
  · exact obstruction.2 (h.trans h')

private theorem luc_double (n : ℕ) :
    (lucas (n+n) : ℤ) + 2*(-1:ℤ)^n = (lucas n : ℤ)^2 ∧
    (lucas (n+n+1) : ℤ) + (-1:ℤ)^n = (lucas n : ℤ)*lucas (n+1) ∧
    (lucas (n+n+2) : ℤ) - 2*(-1:ℤ)^n = (lucas (n+1) : ℤ)^2 := by
  have recL (k : ℕ) : (lucas (k+2) : ℤ) = lucas k + (lucas (k+1) : ℤ) := by
    exact_mod_cast (show lucas (k+2) = lucas k + lucas (k+1) from rfl)
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    rw [show n.succ + n.succ = n+n+2 by omega, pow_succ]
    change _ ∧ _ = (lucas (n+1) : ℤ)*lucas (n+2) ∧ _ = (lucas (n+2) : ℤ)^2
    rw [recL n]
    refine ⟨by linarith only [c], ?_, ?_⟩
    · rw [recL (n+n+1)]
      linear_combination b + c
    · rw [recL (n+n+2), recL (n+n+1)]
      linear_combination a + 2*b + c + recL (n+n)

private theorem luc_even_form (s : ℕ) (hs : s%6=0) (pos : 0<s) :
    ∃ x : ℕ, 1<x ∧ Odd x ∧ lucas (s+s)+2 = 4*x^2 := by
  have mod8 := OMA.R_oeis_a113191_R2.lucas_mod_eight s
  have hmod : lucas s % 4 = 2 := by
    rcases (show s%12 = 0 ∨ s%12 = 6 by omega) with h | h
    · rw [h, show lucas 0 = 2 by decide] at mod8
      omega
    · rw [h, show lucas 6 = 18 by decide] at mod8
      omega
  have bound (k : ℕ) : k ≤ lucas k := by
    induction k using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k a b =>
      change k+2 ≤ lucas k + lucas (k+1)
      by_cases h : k=0
      · subst k; decide
      omega
  have eq := (luc_double s).1
  have sign : (-1:ℤ)^s = 1 := by
    obtain ⟨k,hk⟩ : ∃ k, s = 2*k := ⟨s/2, by omega⟩
    rw [hk,pow_mul]; norm_num
  rw [sign,mul_one] at eq
  have dup : lucas (s+s) + 2 = lucas s ^ 2 := by exact_mod_cast eq
  refine ⟨lucas s / 2, by have := bound s; omega, ⟨lucas s / 4, by omega⟩, ?_⟩
  rw [dup]
  have h : lucas s = 2*(lucas s/2) := by omega
  calc
    _ = (2*(lucas s/2))^2 := congrArg (fun x : ℕ => x^2) h
    _ = _ := by ring

private theorem odd_cube_obstruction (x y : ℕ) (hx : 1 < x) (ho : Odd x) : 2*x^2 ≠ y^3+1 := by
  intro h
  have hy : 1 < y := by
    by_contra! hle
    have hsmall := Nat.pow_le_pow_left hle 3
    nlinarith
  have hmod : y % 4 = 1 := by
    have he : (2*x^2)%4 = (y^3+1)%4 := congrArg (fun z : ℕ => z%4) h
    rw [Nat.mul_mod, Nat.pow_mod x, Nat.add_mod, Nat.pow_mod y] at he
    have test : ∀ a b : Fin 4, a.val%2=1 → (2%4*(a.val^2%4))%4 = (b.val^3%4+1%4)%4 → b.val = 1 := by decide
    obtain ⟨r,hr⟩ := ho
    exact test ⟨x%4,by omega⟩ ⟨y%4,by omega⟩ (by simp only; omega) he
  let u := y^2 + 1 - y
  let v := (y+1)/2
  have hu : u + y = y^2 + 1 := Nat.sub_add_cancel (by nlinarith)
  have hv : 2*v = y+1 := by unfold v; omega
  have hu4 : u % 4 = 1 := by
    have he : (u+y)%4 = (y^2+1)%4 := congrArg (fun z : ℕ => z%4) hu
    rw [Nat.add_mod, Nat.add_mod (y^2), Nat.pow_mod, hmod] at he
    norm_num at he
    omega
  have hprod : u*v = x^2 := by
    nlinarith [congrArg (fun z : ℕ => u*z) hv, congrArg (fun z : ℕ => z*y) hu]
  let g := gcd u v
  obtain ⟨a,b,ha,hb,hab⟩ := extract_gcd u v
  change u = g*a at ha
  change v = g*b at hb
  have hg : g ∣ 3 := by
    have hd : g ∣ y+1 := by rw [← hv,hb]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have eq : 3 + (y+1)*y = u + 2*(y+1) := by nlinarith
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd y)).mpr
    rw [eq]
    exact dvd_add ⟨a,ha⟩ (dvd_mul_of_dvd_right hd _)
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hg (by decide)
  have hsq : g^2*(a*b) = x^2 := by rw [← hprod,ha,hb]; ring
  obtain ⟨z,hz⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show g^2 ∣ x^2 from ⟨a*b,hsq.symm⟩)
  rw [hz,mul_pow] at hsq
  have habsq := Nat.eq_of_mul_eq_mul_left (pow_pos hgpos 2) hsq
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow hab habsq
  rw [ht] at ha
  rcases (Nat.dvd_prime Nat.prime_three).mp hg with hg1 | hg3
  · rw [hg1,one_mul] at ha
    by_cases hty : t < y
    · have htle : t ≤ y-1 := by omega
      have := Nat.pow_le_pow_left htle 2
      nlinarith [Nat.sub_add_cancel (show 1 ≤ y by omega),
        congrArg (fun z : ℕ => z^2) (Nat.sub_add_cancel (show 1 ≤ y by omega))]
    · have := Nat.pow_le_pow_left (le_of_not_gt hty) 2
      nlinarith
  · rw [ha,hg3,Nat.mul_mod,Nat.pow_mod] at hu4
    have ht' : t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 := by omega
    rcases ht' with ht'|ht'|ht'|ht' <;> norm_num [ht'] at hu4

open OMA.S_oeis_a113191 OMA.R_oeis_a113191_R2

theorem OMA.solution : OMA.R_oeis_a113191_R2.H3 := by
  intro u v a hu hv hvu _ _ heq
  have residues (n : ℕ) : (n % 6 = 0 → lucas n % 8 = 2) ∧
      (n % 6 = 3 → lucas n % 8 = 4) := by
    have check : ∀ i : Fin 12, (i.val % 6 = 0 → lucas i.val % 8 = 2) ∧
        (i.val % 6 = 3 → lucas i.val % 8 = 4) := by decide
    rw [lucas_mod_eight]
    have hh := check ⟨n % 12, by omega⟩
    simp only at hh
    omega
  have hu8 := (residues u).1 hu
  have hv8 := (residues v).2 hv
  let b := lucas u / 2
  let c := lucas v / 4
  have eu : lucas u = 2*b := by unfold b; omega
  have ev : lucas v = 4*c := by unfold c; omega
  have hc : b.Coprime c := by
    apply Nat.coprime_of_dvd
    intro p hp hb hd
    have h := luc_common u v (by omega) (by omega) p hp
      (eu.symm ▸ dvd_mul_of_dvd_right hb 2) (ev.symm ▸ dvd_mul_of_dvd_right hd 4)
    subst p
    omega
  rw [eu, ev] at heq
  have he : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow
    (show 2 ∣ a^3 by rw [← heq]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  obtain ⟨d, rfl⟩ := he
  have hbc : b*c = d^3 := by
    apply Nat.mul_left_cancel (show 0 < 8 by decide)
    ring_nf at heq ⊢
    exact heq
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) hbc
  let s := u / 2
  have su : s+s=u := by unfold s; omega
  have eq : lucas (s+s) = 2*y^3 := by rw [su, eu, hy]
  rcases show s%6=3 ∨ s%6=0 by omega with h|h
  · exact luc_odd_no s y h eq
  obtain ⟨x,hx,ho,hh⟩ := luc_even_form s h (by omega)
  exact odd_cube_obstruction x y hx ho (by omega)
