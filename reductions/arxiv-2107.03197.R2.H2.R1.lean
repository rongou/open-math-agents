import OMAReductions.R_arxiv_2107_03197_R2

/-! Minimal even-middle descent for perfect triangles. -/

namespace OMA.R_arxiv_2107_03197_R2_H2_R1

-- The median-dual identities are adapted from the merged parent reduction, #241520.
private lemma nat_root {z : ℤ} (h : IsSquare (z : ℚ)) : ∃ n : ℕ, (n : ℤ) ^ 2 = z := by
  obtain ⟨r, hr⟩ := (Rat.isSquare_intCast_iff.mp h).exists_sq
  exact ⟨r.natAbs, by rw [hr]; simp⟩

private lemma square_le_to_le {x y : ℕ} (h : (x : ℤ) ^ 2 ≤ (y : ℤ) ^ 2) : x ≤ y := by
  by_contra! hlt
  have hdiff : (0 : ℤ) < (x : ℤ) - y := by exact sub_pos.mpr (by exact_mod_cast hlt)
  have hsum : (0 : ℤ) < (x : ℤ) + y := by
    have hx : (0 : ℤ) < x := by exact_mod_cast (Nat.zero_lt_of_lt hlt)
    positivity
  nlinarith [mul_pos hdiff hsum]

private lemma dual_geometry {a b c u v w : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (ht : c < a + b)
    (hh : IsSquare (((((a : ℤ) + (b : ℤ) + (c : ℤ)) * (-(a : ℤ) + (b : ℤ) + (c : ℤ)) * ((a : ℤ) - (b : ℤ) + (c : ℤ)) * ((a : ℤ) + (b : ℤ) - (c : ℤ))) : ℤ) : ℚ))
    (hu : (u : ℤ) ^ 2 = (2 * (b : ℤ) ^ 2 + 2 * (c : ℤ) ^ 2 - (a : ℤ) ^ 2))
    (hv : (v : ℤ) ^ 2 = (2 * (a : ℤ) ^ 2 + 2 * (c : ℤ) ^ 2 - (b : ℤ) ^ 2))
    (hw : (w : ℤ) ^ 2 = (2 * (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 - (c : ℤ) ^ 2)) :
    0 < w ∧ w ≤ v ∧ v ≤ u ∧ u < w + v ∧
    IsSquare (((((w : ℤ) + (v : ℤ) + (u : ℤ)) * (-(w : ℤ) + (v : ℤ) + (u : ℤ)) * ((w : ℤ) - (v : ℤ) + (u : ℤ)) * ((w : ℤ) + (v : ℤ) - (u : ℤ))) : ℤ) : ℚ) ∧
    IsSquare (((2 * (v : ℤ) ^ 2 + 2 * (u : ℤ) ^ 2 - (w : ℤ) ^ 2) : ℤ) : ℚ) ∧
    IsSquare (((2 * (w : ℤ) ^ 2 + 2 * (u : ℤ) ^ 2 - (v : ℤ) ^ 2) : ℤ) : ℚ) ∧
    IsSquare (((2 * (w : ℤ) ^ 2 + 2 * (v : ℤ) ^ 2 - (u : ℤ) ^ 2) : ℤ) : ℚ) := by
  have az : (0 : ℤ) < a := by exact_mod_cast ha
  have abz : (a : ℤ) ≤ b := by exact_mod_cast hab
  have bcz : (b : ℤ) ≤ c := by exact_mod_cast hbc
  have tz : (c : ℤ) < a + b := by exact_mod_cast ht
  have hsq_ab : (a : ℤ)^2 ≤ (b : ℤ)^2 := by
    gcongr
  have hsq_bc : (b : ℤ)^2 ≤ (c : ℤ)^2 := by
    gcongr
  have hWV : w ≤ v := square_le_to_le (by linarith only [hv, hw, hsq_bc])
  have hVU : v ≤ u := square_le_to_le (by linarith only [hu, hv, hsq_ab])
  have wpos : 0 < w := by
    have hl : (0 : ℤ) < (a : ℤ) + b - c := by omega
    have hr : (0 : ℤ) < (a : ℤ) + b + c := by omega
    by_contra! hn
    have hz : w = 0 := by omega
    rw [hz] at hw
    push_cast at hw
    nlinarith [mul_pos hl hr, sq_nonneg ((a : ℤ) - b)]
  have herr : (((w : ℤ) + (v : ℤ) + (u : ℤ)) * (-(w : ℤ) + (v : ℤ) + (u : ℤ)) * ((w : ℤ) - (v : ℤ) + (u : ℤ)) * ((w : ℤ) + (v : ℤ) - (u : ℤ))) = 9 * (((a : ℤ) + (b : ℤ) + (c : ℤ)) * (-(a : ℤ) + (b : ℤ) + (c : ℤ)) * ((a : ℤ) - (b : ℤ) + (c : ℤ)) * ((a : ℤ) + (b : ℤ) - (c : ℤ))) := by
    calc
      _ = (2 * (((w : ℤ)^2) * ((v : ℤ)^2) + ((w : ℤ)^2) * ((u : ℤ)^2) + ((v : ℤ)^2) * ((u : ℤ)^2)) - ((w : ℤ)^2) ^ 2 - ((v : ℤ)^2) ^ 2 - ((u : ℤ)^2) ^ 2) := by ring
      _ = _ := by rw [hw, hv, hu]; ring
  have hpos : 0 < (((a : ℤ) + (b : ℤ) + (c : ℤ)) * (-(a : ℤ) + (b : ℤ) + (c : ℤ)) * ((a : ℤ) - (b : ℤ) + (c : ℤ)) * ((a : ℤ) + (b : ℤ) - (c : ℤ))) := by
    have h1 : (0 : ℤ) < (a : ℤ) + b + c := by omega
    have h2 : (0 : ℤ) < -(a : ℤ) + b + c := by omega
    have h3 : (0 : ℤ) < (a : ℤ) - b + c := by omega
    have h4 : (0 : ℤ) < (a : ℤ) + b - c := by omega
    exact mul_pos (mul_pos (mul_pos h1 h2) h3) h4
  have ut : u < w + v := by
    have hwz : (0 : ℤ) < w := by exact_mod_cast wpos
    have hWZ : (w : ℤ) ≤ v := by exact_mod_cast hWV
    have hVZ : (v : ℤ) ≤ u := by exact_mod_cast hVU
    have h1 : (0 : ℤ) < (w : ℤ) + v + u := by omega
    have h2 : (0 : ℤ) < -(w : ℤ) + v + u := by omega
    have h3 : (0 : ℤ) < (w : ℤ) - v + u := by omega
    have hp : 0 < (((w : ℤ) + (v : ℤ) + (u : ℤ)) * (-(w : ℤ) + (v : ℤ) + (u : ℤ)) * ((w : ℤ) - (v : ℤ) + (u : ℤ)) * ((w : ℤ) + (v : ℤ) - (u : ℤ))) := by rw [herr]; positivity
    have hlast := pos_of_mul_pos_right hp (mul_nonneg (mul_nonneg h1.le h2.le) h3.le)
    omega
  refine ⟨wpos, hWV, hVU, ut, ?_, ?_, ?_, ?_⟩
  · rw [herr, Int.cast_mul]
    exact IsSquare.mul ⟨3, by norm_num⟩ hh
  · have eq : (2 * (v : ℤ) ^ 2 + 2 * (u : ℤ) ^ 2 - (w : ℤ) ^ 2) = (3 * (c : ℤ)) ^ 2 := by
      rw [hu, hv, hw]; ring
    rw [eq, Int.cast_pow]
    exact ⟨_, by ring⟩
  · have eq : (2 * (w : ℤ) ^ 2 + 2 * (u : ℤ) ^ 2 - (v : ℤ) ^ 2) = (3 * (b : ℤ)) ^ 2 := by
      rw [hu, hv, hw]; ring
    rw [eq, Int.cast_pow]
    exact ⟨_, by ring⟩
  · have eq : (2 * (w : ℤ) ^ 2 + 2 * (v : ℤ) ^ 2 - (u : ℤ) ^ 2) = (3 * (a : ℤ)) ^ 2 := by
      rw [hu, hv, hw]; ring
    rw [eq, Int.cast_pow]
    exact ⟨_, by ring⟩

private lemma square_of_scaled_square {x g : ℚ} (hg : g ≠ 0)
    (h : IsSquare (g ^ 2 * x)) : IsSquare x := by
  obtain ⟨r, hr⟩ := h.exists_sq
  apply (isSquare_iff_exists_sq x).2
  refine ⟨r / g, ?_⟩
  calc
    x = (g ^ 2 * x) / (g ^ 2) := by field_simp
    _ = (r / g) ^ 2 := by rw [hr, div_pow]

/-- The even side and half-sum and half-difference of the odd sides supply
integer coordinates for the short-side median. -/
private theorem even_median_coordinates {A B C : ℕ} (hA : Even A) (hB : Odd B) (hC : Odd C)
    (hBC : B ≤ C) (hm : IsSquare ((2*(B:ℤ)^2+2*(C:ℤ)^2-(A:ℤ)^2 : ℤ) : ℚ)) :
    ∃ h s d u : ℕ, A = 2*h ∧ B+d = s ∧ C = s+d ∧
      (u : ℤ)^2 + (h : ℤ)^2 = (s : ℤ)^2 + (d : ℤ)^2 := by
  obtain ⟨h, hh⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨c, hc⟩ := hC
  let s := b+c+1
  let d := c-b
  have hcb : b ≤ c := by omega
  have heA : A = 2*h := by omega
  have heB : B+d = s := by dsimp [s,d]; omega
  have heC : C = s+d := by dsimp [s,d]; omega
  have heB' : (B:ℤ) = (s:ℤ)-(d:ℤ) := by
    have ht : (B:ℤ)+(d:ℤ)=(s:ℤ) := by exact_mod_cast heB
    omega
  have heC' : (C:ℤ) = (s:ℤ)+(d:ℤ) := by exact_mod_cast heC
  obtain ⟨v, hv⟩ := nat_root hm
  have hv4 : (v:ℤ)^2 = 4*((s:ℤ)^2+(d:ℤ)^2-(h:ℤ)^2) := by
    rw [hv, heB', heC', heA]
    push_cast
    ring
  have hvEven : Even v := by
    rcases Nat.even_or_odd v with h | ⟨t, ht⟩
    · exact h
    · rw [ht] at hv4
      push_cast at hv4
      ring_nf at hv4
      omega
  obtain ⟨u, hu⟩ := hvEven
  refine ⟨h,s,d,u,heA,heB,heC,?_⟩
  rw [hu] at hv4
  push_cast at hv4
  nlinarith only [hv4]

private lemma median_parity {a b c u : ℕ}
    (h : (u:ℤ)^2 = 2*(b:ℤ)^2+2*(c:ℤ)^2-(a:ℤ)^2) :
    u % 2 = a % 2 := by
  have h2 : ∀ a b c u : ZMod 2, u^2 = 2*b^2+2*c^2-a^2 → u = a := by decide
  have hz := congrArg (fun x : ℤ ↦ (x:ZMod 2)) h
  push_cast at hz
  exact (ZMod.natCast_eq_natCast_iff' u a 2).mp (h2 _ _ _ _ hz)

private lemma median_three_dvd {a b c u : ℕ}
    (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b) (hc : ¬ 3 ∣ c)
    (h : (u:ℤ)^2 = 2*(b:ℤ)^2+2*(c:ℤ)^2-(a:ℤ)^2) : 3 ∣ u := by
  have h3 : ∀ a b c u : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    u^2 = 2*b^2+2*c^2-a^2 → u = 0 := by decide
  have za : (a:ZMod 3) ≠ 0 := fun h ↦ ha ((ZMod.natCast_eq_zero_iff a 3).mp h)
  have zb : (b:ZMod 3) ≠ 0 := fun h ↦ hb ((ZMod.natCast_eq_zero_iff b 3).mp h)
  have zc : (c:ZMod 3) ≠ 0 := fun h ↦ hc ((ZMod.natCast_eq_zero_iff c 3).mp h)
  have hz := congrArg (fun x : ℤ ↦ (x:ZMod 3)) h
  push_cast at hz
  exact (ZMod.natCast_eq_zero_iff u 3).mp (h3 _ _ _ _ za zb zc hz)

private lemma three_dvd_remaining {a b c u : ℕ} (hb : 3 ∣ b) (hc : 3 ∣ c)
    (h : (u:ℤ)^2 = 2*(b:ℤ)^2+2*(c:ℤ)^2-(a:ℤ)^2) : 3 ∣ a := by
  have h3 : ∀ a u : ZMod 3, u^2 = -a^2 → a = 0 := by decide
  have zb : (b:ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff b 3).mpr hb
  have zc : (c:ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff c 3).mpr hc
  have hz := congrArg (fun x : ℤ ↦ (x:ZMod 3)) h
  push_cast at hz
  simp [zb,zc] at hz
  exact (ZMod.natCast_eq_zero_iff a 3).mp (h3 _ _ hz)

/-- The middle doubled median is less than three times its side. -/
lemma middle_double_lt_triple {a b c v : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (htri : c < a+b)
    (hv : (v:ℤ)^2 = 2*(a:ℤ)^2+2*(c:ℤ)^2-(b:ℤ)^2) : v < 3*b := by
  have ha' : (a:ℤ) ≤ b := by exact_mod_cast hab
  have hc' : (c:ℤ) < 2*b := by exact_mod_cast (show c < 2*b by omega)
  have ha2 := pow_le_pow_left₀ (show (0:ℤ) ≤ a by positivity) ha' 2
  have hc2 := pow_lt_pow_left₀ hc' (show (0:ℤ) ≤ c by positivity) two_ne_zero
  have hh : (v:ℤ)^2 < (3*(b:ℤ))^2 := by nlinarith only [hv,ha2,hc2]
  by_contra! h
  have h' : 3*(b:ℤ) ≤ v := by exact_mod_cast h
  exact (not_le_of_gt hh) (pow_le_pow_left₀ (by positivity) h' 2)

/-- The two positive factors of the middle-side median equation are
s−u and s+u. The smaller factor is strictly less than h/2. -/
theorem middle_median_factor_bounds {h s d u : ℕ} (hh : 0 < h) (hd : d < h)
    (hs : 2*h ≤ s+d)
    (hm : (u:ℤ)^2+(h:ℤ)^2=(s:ℤ)^2+(d:ℤ)^2) :
    ∃ j k : ℕ, 0 < j ∧ 2*j < h ∧ j < k ∧
      j+k = 2*s ∧ j*k = h^2-d^2 := by
  have hds : (d:ℤ) < h := by exact_mod_cast hd
  have hD : 0 < (h:ℤ)^2-(d:ℤ)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hds) (show 0 < (h:ℤ)+(d:ℤ) by positivity)]
  have hus : u < s := by
    by_contra! hsus
    have hI : (s:ℤ) ≤ u := by exact_mod_cast hsus
    have hsq := pow_le_pow_left₀ (show (0:ℤ) ≤ s by positivity) hI 2
    omega
  have hhI : (h:ℤ) ≤ u := by
    have hsI : 2*(h:ℤ) ≤ (s:ℤ)+(d:ℤ) := by exact_mod_cast hs
    have hsum := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(h:ℤ)) hsI 2
    have hsq : (h:ℤ)^2 ≤ (u:ℤ)^2 := by
      nlinarith only [hm,hsum,sq_nonneg ((s:ℤ)-(d:ℤ))]
    exact_mod_cast square_le_to_le hsq
  let j := s-u
  let k := s+u
  have hprod : (j:ℤ)*(k:ℤ) = (h:ℤ)^2-(d:ℤ)^2 := by
    dsimp [j,k]
    rw [Nat.cast_sub hus.le]
    nlinarith only [hm]
  have hj : 0 < j := Nat.sub_pos_of_lt hus
  have hbig : 2*j < h := by
    by_contra! hhj
    have hz : (h:ℤ) ≤ 2*j := by exact_mod_cast hhj
    have hk : 2*(h:ℤ) < k := by
      change 2*(h:ℤ) < ((s+u:ℕ):ℤ)
      push_cast
      have hSI : (h:ℤ) < s := by exact_mod_cast (show h < s by omega)
      have huI : (h:ℤ) ≤ u := hhI
      omega
    have hp := mul_pos (show (0:ℤ) < j by exact_mod_cast hj) (sub_pos.mpr hk)
    have hm' := mul_nonneg (sub_nonneg.mpr hz) (show (0:ℤ) ≤ h by positivity)
    nlinarith only [hp, hm', hprod, sq_nonneg (d:ℤ)]
  refine ⟨j,k,hj,hbig,by dsimp [j,k]; omega, by dsimp [j,k]; omega,?_⟩
  have hd2 : d^2 ≤ h^2 := Nat.pow_le_pow_left hd.le 2
  exact_mod_cast (show (j:ℤ)*(k:ℤ) = ((h^2-d^2:ℕ):ℤ) by
    rw [Nat.cast_sub hd2]
    push_cast
    exact hprod)

/-- The factor-pair case with three dividing the even middle side. -/
def H1 : Prop :=
  ¬ ∃ h s d j k : ℕ, 0 < h ∧ 0 < d ∧ d < h ∧ d ≤ s ∧
    s-d ≤ 2*h ∧ 2*h ≤ s+d ∧ Odd (s+d) ∧
    Nat.gcd (s-d) (Nat.gcd (2*h) (s+d)) = 1 ∧
    0 < j ∧ 2*j < h ∧ j < k ∧ j+k = 2*s ∧ j*k = h^2-d^2 ∧
    3 ∣ 2*h ∧ ¬ 3 ∣ s-d ∧ ¬ 3 ∣ s+d ∧
    IsSquare ((((h:ℤ)^2-(d:ℤ)^2)*((s:ℤ)^2-(h:ℤ)^2) : ℤ) : ℚ) ∧
    IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2+6*(s:ℤ)*(d:ℤ) : ℤ) : ℚ) ∧
    IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2-6*(s:ℤ)*(d:ℤ) : ℤ) : ℚ)

/-- The factor-pair case with three dividing one of the odd sides. -/
def H2 : Prop :=
  ¬ ∃ h s d j k : ℕ, 0 < h ∧ 0 < d ∧ d < h ∧ d ≤ s ∧
    s-d ≤ 2*h ∧ 2*h ≤ s+d ∧ Odd (s+d) ∧
    Nat.gcd (s-d) (Nat.gcd (2*h) (s+d)) = 1 ∧
    0 < j ∧ 2*j < h ∧ j < k ∧ j+k = 2*s ∧ j*k = h^2-d^2 ∧
    (¬ 3 ∣ 2*h) ∧ ((3 ∣ s-d ∧ ¬ 3 ∣ s+d) ∨ (¬ 3 ∣ s-d ∧ 3 ∣ s+d)) ∧
    IsSquare ((((h:ℤ)^2-(d:ℤ)^2)*((s:ℤ)^2-(h:ℤ)^2) : ℤ) : ℚ) ∧
    IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2+6*(s:ℤ)*(d:ℤ) : ℤ) : ℚ) ∧
    IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2-6*(s:ℤ)*(d:ℤ) : ℤ) : ℚ)

theorem main : H1 → H2 → OMA.R_arxiv_2107_03197_R2.H2 := by
  classical
  intro hmiddle hodd hcounter
  let W (a b c : ℕ) : Prop :=
    0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < a+b ∧ a%2=1 ∧ b%2=0 ∧ c%2=1 ∧
    IsSquare (((a+b+c : ℤ)*(-a+b+c)*(a-b+c)*(a+b-c) : ℤ):ℚ) ∧
    IsSquare ((2*(b:ℤ)^2+2*(c:ℤ)^2-(a:ℤ)^2 : ℤ):ℚ) ∧
    IsSquare ((2*(a:ℤ)^2+2*(c:ℤ)^2-(b:ℤ)^2 : ℤ):ℚ) ∧
    IsSquare ((2*(a:ℤ)^2+2*(b:ℤ)^2-(c:ℤ)^2 : ℤ):ℚ)
  have hex : ∃ b : ℕ, ∃ a c : ℕ, W a b c := by
    obtain ⟨a,b,c,ha,hab,hbc,htri,_,hoa,heb,hoc,harea,hma,hmb,hmc⟩ := hcounter
    exact ⟨b,a,c,ha,hab,hbc,htri,Nat.odd_iff.mp hoa,Nat.even_iff.mp heb,
      Nat.odd_iff.mp hoc,harea,hma,hmb,hmc⟩
  let b := Nat.find hex
  have hspec : ∃ a c : ℕ, W a b c := Nat.find_spec hex
  obtain ⟨a,c,ha,hab,hbc,htri,hpa,hpb,hpc,harea,hma,hmb,hmc⟩ := hspec
  have hb : 0 < b := ha.trans_le hab
  have divided {x y z g : ℕ} (hg : 0 < g) (hodd : g % 2 = 1)
      (hx : g ∣ x) (hy : g ∣ y) (hz : g ∣ z) (hw : W x y z) :
      W (x/g) (y/g) (z/g) := by
    obtain ⟨hxpos,hxy,hyz,ht,hx2,hy2,hz2,hA,hX,hY,hZ⟩ := hw
    let X := x/g
    let Y := y/g
    let Z := z/g
    change W X Y Z
    have fx : g*X=x := Nat.mul_div_cancel' hx
    have fy : g*Y=y := Nat.mul_div_cancel' hy
    have fz : g*Z=z := Nat.mul_div_cancel' hz
    have parity (j J : ℕ) (h : g*J=j) : J%2=j%2 := by
      simpa [Nat.mul_mod,hodd] using congrArg (fun n : ℕ ↦ n%2) h
    have hgt : (g:ℚ) ≠ 0 := by positivity
    have hfx : (x:ℚ)=(g:ℚ)*X := by exact_mod_cast fx.symm
    have hfy : (y:ℚ)=(g:ℚ)*Y := by exact_mod_cast fy.symm
    have hfz : (z:ℚ)=(g:ℚ)*Z := by exact_mod_cast fz.symm
    have hT : Z < X+Y := by
      rw [← fx,← fy,← fz,← mul_add] at ht
      exact Nat.lt_of_mul_lt_mul_left ht
    refine ⟨Nat.div_pos (Nat.le_of_dvd hxpos hx) hg,
      Nat.div_le_div_right hxy,Nat.div_le_div_right hyz,hT,
      (parity x X fx).trans hx2,(parity y Y fy).trans hy2,(parity z Z fz).trans hz2,?_,?_,?_,?_⟩
    · apply square_of_scaled_square (pow_ne_zero 2 hgt)
      convert hA using 1
      push_cast
      rw [hfx,hfy,hfz]
      ring
    · apply square_of_scaled_square hgt
      convert hX using 1
      push_cast
      rw [hfx,hfy,hfz]
      ring
    · apply square_of_scaled_square hgt
      convert hY using 1
      push_cast
      rw [hfx,hfy,hfz]
      ring
    · apply square_of_scaled_square hgt
      convert hZ using 1
      push_cast
      rw [hfx,hfy,hfz]
      ring
  have hmin {x y z : ℕ} (hw : W x y z) : b ≤ y :=
    Nat.find_min' hex ⟨x,z,hw⟩
  have hw : W a b c := ⟨ha,hab,hbc,htri,hpa,hpb,hpc,harea,hma,hmb,hmc⟩
  have hgcd : Nat.gcd a (Nat.gcd b c)=1 := by
    let g := Nat.gcd a (Nat.gcd b c)
    have hga : g ∣ a := Nat.gcd_dvd_left _ _
    have hgb : g ∣ b := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    have hgc : g ∣ c := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
    have hgp : 0<g := Nat.gcd_pos_of_pos_left _ ha
    change g=1
    by_contra! h
    have hg1 : 1<g := by omega
    have hgodd : g % 2=1 := by
      by_contra! hnp
      have hg2 : g % 2=0 := by omega
      have h2g : 2 ∣ g := Nat.dvd_of_mod_eq_zero hg2
      have h2a := Nat.mod_eq_zero_of_dvd (h2g.trans hga)
      omega
    exact (Nat.not_le_of_gt (Nat.div_lt_self hb hg1)) (hmin (divided hgp hgodd hga hgb hgc hw))
  obtain ⟨U,hU⟩ := nat_root hma
  obtain ⟨V,hV⟩ := nat_root hmb
  obtain ⟨Z,hZ⟩ := nat_root hmc
  have hsome : 3∣a ∨ 3∣b ∨ 3∣c := by
    by_contra! h
    obtain ⟨hnA,hnB,hnC⟩ := h
    have hdU := median_three_dvd hnA hnB hnC hU
    have hdV := median_three_dvd hnB hnA hnC hV
    have hdZ := median_three_dvd hnC hnA hnB hZ
    obtain ⟨hz,hzv,hvu,ht,hh,h1,h2,h3⟩ := dual_geometry ha hab hbc htri harea hU hV hZ
    have hdual : W Z V U := ⟨hz,hzv,hvu,ht,
      (median_parity hZ).trans hpc,(median_parity hV).trans hpb,
      (median_parity hU).trans hpa,hh,h1,h2,h3⟩
    have hsmall := middle_double_lt_triple ha hab htri hV
    have hle := hmin (divided (by decide : 0 < 3) (by decide : 3%2=1) hdZ hdV hdU hdual)
    omega
  have noAll (ha3 : 3∣a) (hb3 : 3∣b) (hc3 : 3∣c) : False := by
    have H := Nat.dvd_gcd ha3 (Nat.dvd_gcd hb3 hc3)
    rw [hgcd] at H
    exact (by decide : ¬ (3:ℕ)∣1) H
  have noAB (ha3 : 3∣a) (hb3 : 3∣b) : False :=
    noAll ha3 hb3 (three_dvd_remaining ha3 hb3 hZ)
  have noAC (ha3 : 3∣a) (hc3 : 3∣c) : False :=
    noAll ha3 (three_dvd_remaining ha3 hc3 hV) hc3
  have noBC (hb3 : 3∣b) (hc3 : 3∣c) : False :=
    noAll (three_dvd_remaining hb3 hc3 hU) hb3 hc3
  obtain ⟨h,s,d,u,he,hAs,hCs,hms⟩ := even_median_coordinates
    (Nat.even_iff.mpr hpb) (Nat.odd_iff.mpr hpa) (Nat.odd_iff.mpr hpc) (hab.trans hbc) hmb
  have hh : 0<h := by omega
  have hd : d<h := by omega
  have hd0 : 0<d := by omega
  have hds : d ≤ s := by omega
  have heA : a=s-d := by omega
  have hs₁ : s-d ≤ 2*h := by omega
  have hs₂ : 2*h ≤ s+d := by omega
  have ho : Odd (s+d) := Nat.odd_iff.mpr (hCs ▸ hpc)
  have hg : Nat.gcd (s-d) (Nat.gcd (2*h) (s+d))=1 := by
    simpa only [heA,he,hCs] using hgcd
  obtain ⟨j,k,hj,hjh,hjk,hplus,hprod⟩ := middle_median_factor_bounds hh hd hs₂ hms
  have haI : (a:ℤ)=(s:ℤ)-(d:ℤ) := by
    have hx : (a:ℤ)+(d:ℤ)=s := by exact_mod_cast hAs
    omega
  have hcI : (c:ℤ)=(s:ℤ)+(d:ℤ) := by exact_mod_cast hCs
  have hmA : IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2+6*(s:ℤ)*(d:ℤ) : ℤ):ℚ) := by
    have h : 2*(b:ℤ)^2+2*(c:ℤ)^2-(a:ℤ)^2 =
        8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2+6*(s:ℤ)*(d:ℤ) := by
      rw [he,haI,hcI]
      push_cast
      ring
    simpa only [h] using hma
  have hmC : IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2-6*(s:ℤ)*(d:ℤ) : ℤ):ℚ) := by
    have h : 2*(a:ℤ)^2+2*(b:ℤ)^2-(c:ℤ)^2 =
        8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2-6*(s:ℤ)*(d:ℤ) := by
      rw [he,haI,hcI]
      push_cast
      ring
    simpa only [h] using hmc
  have hAreaEq : (a+b+c:ℤ)*(-a+b+c)*(a-b+c)*(a+b-c) =
      16*(((h:ℤ)^2-(d:ℤ)^2)*((s:ℤ)^2-(h:ℤ)^2)) := by
    rw [he,haI,hcI]
    push_cast
    ring
  rw [hAreaEq] at harea
  obtain ⟨R,hR⟩ := harea
  have hsq : IsSquare ((((h:ℤ)^2-(d:ℤ)^2)*((s:ℤ)^2-(h:ℤ)^2):ℤ):ℚ) := by
    refine ⟨R/4,?_⟩
    push_cast at hR ⊢
    nlinarith only [hR]
  by_cases hb3 : 3∣b
  · exact hmiddle ⟨h,s,d,j,k,hh,hd0,hd,hds,hs₁,hs₂,ho,hg,hj,hjh,hjk,hplus,hprod,
      by simpa only [he] using hb3,
      by simpa only [heA] using (fun ha3 ↦ noAB ha3 hb3),
      by simpa only [hCs] using (fun hc3 ↦ noBC hb3 hc3),hsq,hmA,hmC⟩
  · have oneOdd : (3∣s-d ∧ ¬3∣s+d) ∨ (¬3∣s-d ∧ 3∣s+d) := by
      rcases hsome with ha3 | hb3' | hc3
      · exact Or.inl ⟨heA ▸ ha3,fun hc3 ↦ noAC ha3 (hCs.symm ▸ hc3)⟩
      · exact (hb3 hb3').elim
      · exact Or.inr ⟨fun ha3 ↦ noAC (heA.symm ▸ ha3) hc3,hCs ▸ hc3⟩
    exact hodd ⟨h,s,d,j,k,hh,hd0,hd,hds,hs₁,hs₂,ho,hg,hj,hjh,hjk,hplus,hprod,
      by simpa only [he] using hb3,oneOdd,hsq,hmA,hmC⟩

end OMA.R_arxiv_2107_03197_R2_H2_R1
