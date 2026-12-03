import OMAStatements.S_oeis_a273488

namespace OMA.R_oeis_a273488_R2

private theorem lift_slice (N z r u : ℤ)
    (hunit : ((u ^ 2 - 5 * (N-u)^2) ^ 2) ≡ 1 [ZMOD 3])
    (hbase : u^3 + 5*(N-u)^3 + 24*z^3 ≡ r [ZMOD 9]) :
    ∀ a : ℕ, ∃ x : ℤ, x ≡ u [ZMOD 3] ∧
      x^3 + 5*(N-x)^3 + 24*z^3 ≡ r [ZMOD (3^(a+2))] := by
  intro a
  induction a with
  | zero => exact ⟨u, Int.ModEq.refl u, hbase⟩
  | succ a ih =>
    obtain ⟨x,hx,hxmod⟩ := ih
    let c := x^2 - 5*(N-x)^2
    obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp hxmod
    have hc : c^2 ≡ 1 [ZMOD 3] := by
      have h := ((hx.pow 2).sub ((Int.ModEq.refl 5).mul (((Int.ModEq.refl N).sub hx).pow 2))).pow 2
      exact h.trans hunit
    obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp hc.symm
    let d := (3:ℤ)^a
    let j := q*c
    let s := 3*d*j
    have hstep : (3:ℤ) ∣ s := ⟨d*j, by dsimp [s]; ring⟩
    have hxs : x+s ≡ x [ZMOD 3] := by simpa using hstep.modEq_zero_int.add_left x
    refine ⟨x+s, hxs.trans hx, Int.modEq_iff_dvd.mpr ?_⟩
    refine ⟨-q*b - d*j^2*(x+5*(N-x)) + d^2*j^3*4, ?_⟩
    rw [show (a+1+2 : ℕ) = a+3 by omega, pow_add] 
    change r - ((x+s)^3 + 5*(N-(x+s))^3 + 24*z^3) =
      d * 3^3 * (-q*b - d*j^2*(x+5*(N-x)) + d^2*j^3*4)
    calc
      _ = r - (x^3+5*(N-x)^3+24*z^3) - (3*s*c + 3*s^2*(x+5*(N-x)) - 4*s^3) := by
        dsimp [c]
        ring
      _ = _ := by
        rw [hq, pow_add]
        have hcq : c*j = q*(1+3*b) := by
          dsimp [j]
          linear_combination q*hb
        simp only [s]
        rw [show 3 * (3*d*j) * c = 9*d*(c*j) by ring, hcq]
        change d*3^2*q - _ = _
        ring

private theorem central_cubes (n : ℕ) (hn : 2187 ≤ n) (k : ℕ) :
    ∃ t : ℕ, n+1 ≤ t^3 ∧ t^3+2 ≤ 2*n ∧ t % 3 = k % 3 := by
  have he : ∃ t : ℕ, n+1 ≤ t^3 := ⟨n+1, le_self_pow₀ (by omega) (by decide)⟩
  let t := Nat.find he
  have ht : n+1 ≤ t^3 := Nat.find_spec he
  have h13 : 13 ≤ t := by
    by_contra! h
    have : t^3 ≤ 12^3 := Nat.pow_le_pow_left (by omega) _
    omega
  have hm : (t-1)^3 < n+1 := Nat.lt_of_not_ge (Nat.find_min he (by omega : t-1<t))
  have hb : (t+2)^3+2 ≤ 2*(t-1)^3 := by
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le h13
    rw [hw, show 13+w-1 = 12+w by omega]
    nlinarith only [Nat.zero_le (w^3), Nat.zero_le (w^2), Nat.zero_le w]
  let j := (k%3+3-t%3)%3
  have hj : j ≤ 2 := by dsimp [j]; omega
  have hmod : (t+j)%3 = k%3 := by dsimp [j]; omega
  exact ⟨t+j, ht.trans (Nat.pow_le_pow_left (by omega) _),
    (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega : t+j ≤ t+2) 3) 2).trans (hb.trans (by omega)), hmod⟩

private theorem base_table (r : Fin 9) : ∃ u v w : Fin 3,
    u.val ≠ 0 ∧ v.val ≠ 0 ∧
    (u.val^3+5*v.val^3+24*w.val^3)%9 = r.val := by revert r; decide

private theorem power_large (a : ℕ) (ha : 7 ≤ a) (r : ℕ) (hr : r < 3^a) :
    ∃ x y z : ℕ, x < 3^a ∧ y < 3^a ∧ z < 3^a ∧
      (∃ t : ℕ, x+y+z=t^3) ∧
      (x^3+5*y^3+24*z^3) % (3^a) = r := by
  let n := 3^a
  have hn : 2187 ≤ n := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) ha
  have hn3 : 3 ∣ n := dvd_pow_self _ (by omega)
  have hn9 : 9 ∣ n := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
    rw [show n = 3^(2+j) by simp [n,hj], pow_add]
    exact dvd_mul_right _ _
  obtain ⟨u,v,w,hu,hv,hr9⟩ := base_table ⟨r%9, by omega⟩
  let k := u.val+v.val+w.val
  obtain ⟨t,htlo,hthi,htr⟩ := central_cubes n hn k
  let N := if (u.val+v.val)%3 = 0 then n else
    if (u.val+v.val)%3 = 1 then n+1 else n-1
  have hNlo : n-1 ≤ N := by dsimp [N]; split <;> first | omega | split <;> omega
  have hNhi : N ≤ n+1 := by dsimp [N]; split <;> first | omega | split <;> omega
  have hNmod : N % 3 = (u.val+v.val)%3 := by
    have hzero : n%3=0 := Nat.mod_eq_zero_of_dvd hn3
    dsimp [N]
    split
    · omega
    · split <;> omega
  let z := t^3-N
  have htz : N+z = t^3 := by dsimp [z]; omega
  have hzlt : z < n := by omega
  have ht3 : t^3 % 3 = t%3 := by
    have h : ∀ j : Fin 3, j.val^3%3=j.val := by decide
    simpa [← Nat.pow_mod] using h ⟨t%3, by omega⟩
  have hzmod : z%3=w.val := by omega
  have hNu' : (N : ℤ) - u.val ≡ (v.val : ℤ) [ZMOD 3] := by
    have h : (N : ℤ) ≡ (u.val:ℤ)+v.val [ZMOD 3] := by
      exact_mod_cast (show N ≡ u.val+v.val [MOD 3] from hNmod)
    simpa using h.sub_right (u.val : ℤ)
  have hzu : (z : ℤ) ≡ (w.val : ℤ) [ZMOD 3] := by
    exact_mod_cast (show z ≡ w.val [MOD 3] from by simpa [Nat.ModEq, Nat.mod_eq_of_lt w.isLt] using hzmod)
  have hunit : (((u.val : ℤ)^2 - 5*((N:ℤ)-u.val)^2)^2) ≡ 1 [ZMOD 3] := by
    refine (((Int.ModEq.refl ((u.val:ℤ)^2)).sub ((Int.ModEq.refl 5).mul (hNu'.pow 2))).pow 2).trans ?_
    have table : ∀ i j : Fin 3, i.val ≠ 0 → j.val ≠ 0 →
        (((i.val:ℤ)^2 - 5*(j.val:ℤ)^2)^2) ≡ 1 [ZMOD 3] := by decide
    exact table u v hu hv
  have cube9 (x y : ℤ) (h : x ≡ y [ZMOD 3]) : x^3 ≡ y^3 [ZMOD 9] := by
    obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp h
    have : y = x + 3*j := by omega
    rw [this]
    refine Int.modEq_iff_dvd.mpr ⟨j*x^2+3*j^2*x+3*j^3, ?_⟩
    ring
  have hbase : (u.val : ℤ)^3+5*((N : ℤ)-u.val)^3+24*(z:ℤ)^3 ≡ (r:ℤ) [ZMOD 9] := by
    have e := ((Int.ModEq.refl ((u.val:ℤ)^3)).add ((Int.ModEq.refl 5).mul (cube9 _ _ hNu'))).add
      ((Int.ModEq.refl 24).mul (cube9 _ _ hzu))
    exact e.trans (by exact_mod_cast (show _ ≡ r [MOD 9] from hr9))
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
  obtain ⟨X,hXu,hX⟩ := lift_slice (N:ℤ) z r u.val hunit hbase j
  have hXn : X^3+5*((N:ℤ)-X)^3+24*(z:ℤ)^3 ≡ (r:ℤ) [ZMOD (n:ℤ)] := by
    simpa [n,hj,Nat.add_comm] using hX
  let x := (X % (n : ℤ)).toNat
  have hxcast : (x:ℤ) = X % (n:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hxlt : x < n := by
    exact_mod_cast (hxcast ▸ Int.emod_lt_of_pos X (by positivity))
  have hxX : (x:ℤ) ≡ X [ZMOD (n:ℤ)] := by
    show (x:ℤ) % (n:ℤ) = X % (n:ℤ)
    rw [hxcast, Int.emod_emod]
  have hxmod : x%3=u.val := by
    have hd : (3:ℤ) ∣ (n:ℤ) := by exact_mod_cast hn3
    have h := (hxX.of_dvd hd).trans hXu
    exact Eq.trans (show x % 3 = u.val % 3 by exact_mod_cast h) (Nat.mod_eq_of_lt u.isLt)
  have hvB := v.isLt
  have huB := u.isLt
  have hxy : x ≤ N ∧ N-x < n := by
    by_cases h0 : (u.val+v.val)%3 = 0
    · simp only [N,h0,if_true]; omega
    · by_cases h1 : (u.val+v.val)%3 = 1
      · simp [N,h1]; omega
      · simp only [N,h0,h1,if_false]; omega
  let y := N-x
  have hycast : (y:ℤ) = (N:ℤ)-x := by exact Int.ofNat_sub hxy.1
  have hsum : x+y+z=t^3 := by dsimp [y]; omega
  have h := (((hxX.pow 3).add ((Int.ModEq.refl 5).mul
    (((Int.ModEq.refl (N:ℤ)).sub hxX).pow 3))).add (Int.ModEq.refl (24*(z:ℤ)^3))).trans hXn
  rw [← hycast] at h
  have hm : x^3+5*y^3+24*z^3 ≡ r [MOD n] := by exact_mod_cast h
  exact ⟨x,y,z,hxlt,hxy.2,hzlt,⟨t,hsum⟩,Eq.trans hm (Nat.mod_eq_of_lt hr)⟩

set_option maxRecDepth 4000 in
private theorem bound0_0 (r : ℕ) (hl : 0 ≤ r) (hh : r < 1) :
    ∃ x y z : ℕ, x < 1 ∧ y < 1 ∧ z < 1 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%1=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (0, 0, 0, 0)]
  have hcheck : ∀ j : Fin 1,
      let (x,y,z,t) := witness[j.val]!
      x < 1 ∧ y < 1 ∧ z < 1 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%1=0+j.val := by decide
  let j : Fin 1 := ⟨r - 0, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


private theorem small0 (r : ℕ) (hr : r < 1) :
    ∃ x y z : ℕ, x < 1 ∧ y < 1 ∧ z < 1 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%1=r := by
  exact bound0_0 r (by omega) (by omega)

set_option maxRecDepth 4000 in
private theorem bound1_0 (r : ℕ) (hl : 0 ≤ r) (hh : r < 3) :
    ∃ x y z : ℕ, x < 3 ∧ y < 3 ∧ z < 3 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%3=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (0, 0, 0, 0), (1, 0, 0, 1), (0, 1, 0, 1)]
  have hcheck : ∀ j : Fin 3,
      let (x,y,z,t) := witness[j.val]!
      x < 3 ∧ y < 3 ∧ z < 3 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%3=0+j.val := by decide
  let j : Fin 3 := ⟨r - 0, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


private theorem small1 (r : ℕ) (hr : r < 3) :
    ∃ x y z : ℕ, x < 3 ∧ y < 3 ∧ z < 3 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%3=r := by
  exact bound1_0 r (by omega) (by omega)

set_option maxRecDepth 4000 in
private theorem bound2_0 (r : ℕ) (hl : 0 ≤ r) (hh : r < 9) :
    ∃ x y z : ℕ, x < 9 ∧ y < 9 ∧ z < 9 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%9=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (0, 0, 0, 0), (1, 0, 0, 1), (0, 1, 7, 2), (0, 0, 8, 2), (0, 2, 6, 2),
    (0, 1, 0, 1), (0, 0, 1, 1), (1, 0, 7, 2), (1, 2, 5, 2)]
  have hcheck : ∀ j : Fin 9,
      let (x,y,z,t) := witness[j.val]!
      x < 9 ∧ y < 9 ∧ z < 9 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%9=0+j.val := by decide
  let j : Fin 9 := ⟨r - 0, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


private theorem small2 (r : ℕ) (hr : r < 9) :
    ∃ x y z : ℕ, x < 9 ∧ y < 9 ∧ z < 9 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%9=r := by
  exact bound2_0 r (by omega) (by omega)

set_option maxRecDepth 4000 in
private theorem bound3_0 (r : ℕ) (hl : 0 ≤ r) (hh : r < 27) :
    ∃ x y z : ℕ, x < 27 ∧ y < 27 ∧ z < 27 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%27=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (0, 0, 0, 0), (1, 0, 0, 1), (0, 1, 7, 2), (0, 0, 8, 2), (0, 5, 3, 2),
    (0, 1, 0, 1), (1, 1, 6, 2), (2, 4, 2, 2), (1, 5, 2, 2), (2, 5, 1, 2),
    (0, 2, 25, 3), (0, 7, 1, 2), (1, 7, 19, 3), (0, 2, 6, 2), (1, 2, 24, 3),
    (1, 7, 0, 2), (2, 1, 5, 2), (1, 2, 5, 2), (2, 2, 4, 2), (0, 8, 19, 3),
    (0, 4, 4, 2), (1, 4, 22, 3), (0, 8, 0, 2), (1, 8, 18, 3), (0, 0, 1, 1),
    (1, 0, 7, 2), (4, 2, 2, 2)]
  have hcheck : ∀ j : Fin 27,
      let (x,y,z,t) := witness[j.val]!
      x < 27 ∧ y < 27 ∧ z < 27 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%27=0+j.val := by decide
  let j : Fin 27 := ⟨r - 0, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


private theorem small3 (r : ℕ) (hr : r < 27) :
    ∃ x y z : ℕ, x < 27 ∧ y < 27 ∧ z < 27 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%27=r := by
  exact bound3_0 r (by omega) (by omega)

set_option maxRecDepth 4000 in
private theorem bound4_0 (r : ℕ) (hl : 0 ≤ r) (hh : r < 45) :
    ∃ x y z : ℕ, x < 81 ∧ y < 81 ∧ z < 81 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%81=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (0, 0, 0, 0), (1, 0, 0, 1), (6, 1, 1, 2), (6, 0, 2, 2), (3, 5, 0, 2),
    (0, 1, 0, 1), (1, 1, 6, 2), (0, 23, 41, 4), (1, 5, 2, 2), (2, 5, 1, 2),
    (0, 2, 25, 3), (1, 2, 61, 4), (1, 16, 10, 3), (6, 2, 0, 2), (1, 11, 15, 3),
    (1, 7, 0, 2), (2, 1, 5, 2), (5, 3, 0, 2), (1, 16, 47, 4), (0, 26, 1, 3),
    (1, 26, 37, 4), (1, 22, 4, 3), (2, 7, 18, 3), (1, 17, 9, 3), (0, 0, 1, 1),
    (0, 26, 38, 4), (8, 0, 0, 2), (5, 2, 1, 2), (0, 14, 13, 3), (3, 1, 4, 2),
    (3, 0, 5, 2), (2, 22, 3, 3), (1, 14, 12, 3), (2, 8, 17, 3), (2, 4, 2, 2),
    (2, 6, 0, 2), (1, 10, 53, 4), (0, 20, 7, 3), (0, 7, 1, 2), (1, 7, 19, 3),
    (0, 2, 6, 2), (1, 2, 24, 3), (2, 23, 2, 3), (7, 0, 1, 2), (1, 2, 5, 2)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 81 ∧ y < 81 ∧ z < 81 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%81=0+j.val := by decide
  let j : Fin 45 := ⟨r - 0, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound4_45 (r : ℕ) (hl : 45 ≤ r) (hh : r < 81) :
    ∃ x y z : ℕ, x < 81 ∧ y < 81 ∧ z < 81 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%81=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (2, 2, 4, 2), (0, 17, 10, 3), (3, 4, 1, 2), (1, 13, 13, 3), (0, 8, 0, 2),
    (1, 8, 18, 3), (2, 2, 23, 3), (1, 0, 7, 2), (4, 2, 2, 2), (0, 3, 24, 3),
    (0, 5, 22, 3), (0, 1, 7, 2), (0, 0, 8, 2), (0, 5, 3, 2), (1, 5, 21, 3),
    (4, 4, 0, 2), (4, 0, 4, 2), (2, 3, 3, 2), (1, 1, 62, 4), (0, 11, 16, 3),
    (1, 11, 52, 4), (1, 25, 1, 3), (3, 2, 3, 2), (1, 20, 6, 3), (4, 1, 3, 2),
    (0, 11, 53, 4), (0, 25, 2, 3), (1, 25, 38, 4), (0, 8, 19, 3), (0, 4, 4, 2),
    (1, 4, 22, 3), (2, 16, 9, 3), (1, 26, 0, 3), (1, 4, 3, 2), (5, 1, 2, 2),
    (0, 4, 23, 3)]
  have hcheck : ∀ j : Fin 36,
      let (x,y,z,t) := witness[j.val]!
      x < 81 ∧ y < 81 ∧ z < 81 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%81=45+j.val := by decide
  let j : Fin 36 := ⟨r - 45, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


private theorem small4 (r : ℕ) (hr : r < 81) :
    ∃ x y z : ℕ, x < 81 ∧ y < 81 ∧ z < 81 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%81=r := by
  by_cases h0 : r < 45
  · exact bound4_0 r (by omega) h0
  exact bound4_45 r (by omega) (by omega)

set_option maxRecDepth 4000 in
private theorem bound5_0 (r : ℕ) (hl : 0 ≤ r) (hh : r < 45) :
    ∃ x y z : ℕ, x < 243 ∧ y < 243 ∧ z < 243 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%243=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (0, 0, 0, 0), (1, 0, 0, 1), (6, 1, 1, 2), (1, 19, 7, 3), (2, 4, 21, 3),
    (0, 1, 0, 1), (23, 2, 2, 3), (0, 50, 14, 4), (6, 1, 20, 3), (1, 46, 17, 4),
    (3, 20, 4, 3), (1, 2, 61, 4), (1, 16, 10, 3), (6, 2, 0, 2), (16, 8, 3, 3),
    (1, 7, 0, 2), (0, 56, 8, 4), (5, 3, 0, 2), (1, 43, 20, 4), (3, 17, 7, 3),
    (1, 53, 10, 4), (5, 5, 54, 4), (2, 7, 18, 3), (1, 17, 9, 3), (0, 0, 1, 1),
    (0, 26, 38, 4), (8, 0, 0, 2), (0, 6, 21, 3), (3, 5, 19, 3), (1, 14, 49, 4),
    (1, 10, 16, 3), (5, 16, 6, 3), (1, 14, 12, 3), (17, 5, 5, 3), (2, 4, 2, 2),
    (9, 10, 8, 3), (1, 37, 26, 4), (24, 2, 1, 3), (0, 7, 1, 2), (22, 1, 4, 3),
    (22, 0, 5, 3), (5, 0, 22, 3), (2, 23, 2, 3), (3, 11, 50, 4), (5, 0, 3, 2)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 243 ∧ y < 243 ∧ z < 243 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%243=0+j.val := by decide
  let j : Fin 45 := ⟨r - 0, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound5_45 (r : ℕ) (hl : 45 ≤ r) (hh : r < 90) :
    ∃ x y z : ℕ, x < 243 ∧ y < 243 ∧ z < 243 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%243=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (1, 61, 2, 4), (3, 8, 16, 3), (1, 44, 19, 4), (1, 13, 13, 3), (5, 1, 21, 3),
    (7, 14, 6, 3), (11, 11, 5, 3), (0, 17, 47, 4), (4, 2, 2, 2), (4, 7, 53, 4),
    (0, 5, 22, 3), (1, 59, 4, 4), (0, 6, 2, 2), (0, 5, 3, 2), (1, 5, 21, 3),
    (1, 64, 60, 5), (0, 59, 5, 4), (2, 3, 3, 2), (1, 28, 35, 4), (9, 11, 7, 3),
    (1, 38, 25, 4), (7, 4, 16, 3), (4, 9, 14, 3), (14, 0, 13, 3), (20, 5, 2, 3),
    (0, 11, 53, 4), (0, 25, 2, 3), (4, 28, 32, 4), (6, 17, 4, 3), (1, 35, 28, 4),
    (8, 8, 48, 4), (2, 16, 9, 3), (4, 11, 12, 3), (5, 5, 17, 3), (5, 1, 2, 2),
    (9, 4, 14, 3), (3, 3, 21, 3), (3, 14, 10, 3), (1, 23, 40, 4), (13, 13, 1, 3),
    (10, 0, 17, 3), (10, 5, 12, 3), (1, 1, 6, 2), (0, 23, 41, 4), (1, 5, 2, 2)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 243 ∧ y < 243 ∧ z < 243 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%243=45+j.val := by decide
  let j : Fin 45 := ⟨r - 45, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound5_90 (r : ℕ) (hl : 90 ≤ r) (hh : r < 135) :
    ∃ x y z : ℕ, x < 243 ∧ y < 243 ∧ z < 243 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%243=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (1, 19, 44, 4), (0, 2, 25, 3), (1, 56, 7, 4), (19, 7, 1, 3), (2, 1, 24, 3),
    (22, 5, 0, 3), (1, 61, 63, 5), (2, 1, 5, 2), (3, 7, 17, 3), (1, 16, 47, 4),
    (6, 8, 13, 3), (1, 26, 37, 4), (1, 22, 4, 3), (0, 71, 54, 5), (26, 0, 1, 3),
    (7, 1, 0, 2), (3, 17, 44, 4), (0, 22, 5, 3), (3, 0, 24, 3), (0, 14, 13, 3),
    (3, 1, 4, 2), (3, 0, 5, 2), (11, 4, 12, 3), (19, 5, 3, 3), (14, 11, 2, 3),
    (3, 5, 56, 4), (2, 6, 0, 2), (1, 10, 53, 4), (0, 20, 7, 3), (7, 17, 40, 4),
    (1, 7, 19, 3), (0, 2, 6, 2), (1, 2, 24, 3), (8, 2, 17, 3), (7, 0, 1, 2),
    (1, 2, 5, 2), (2, 2, 4, 2), (12, 8, 7, 3), (3, 4, 1, 2), (16, 10, 1, 3),
    (0, 8, 0, 2), (1, 8, 18, 3), (5, 14, 8, 3), (1, 6, 1, 2), (3, 4, 20, 3)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 243 ∧ y < 243 ∧ z < 243 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%243=90+j.val := by decide
  let j : Fin 45 := ⟨r - 90, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound5_135 (r : ℕ) (hl : 135 ≤ r) (hh : r < 180) :
    ∃ x y z : ℕ, x < 243 ∧ y < 243 ∧ z < 243 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%243=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (3, 6, 18, 3), (3, 23, 1, 3), (1, 32, 31, 4), (0, 0, 8, 2), (1, 6, 20, 3),
    (2, 9, 16, 3), (4, 4, 0, 2), (4, 0, 4, 2), (3, 19, 5, 3), (1, 1, 62, 4),
    (6, 20, 1, 3), (1, 11, 52, 4), (1, 25, 1, 3), (4, 18, 5, 3), (4, 23, 0, 3),
    (1, 70, 54, 5), (3, 2, 59, 4), (1, 74, 50, 5), (1, 52, 11, 4), (18, 8, 1, 3),
    (0, 4, 4, 2), (7, 19, 1, 3), (8, 13, 6, 3), (1, 26, 0, 3), (11, 2, 14, 3),
    (0, 62, 2, 4), (6, 13, 8, 3), (6, 6, 15, 3), (0, 23, 4, 3), (4, 35, 25, 4),
    (6, 0, 2, 2), (3, 5, 0, 2), (4, 17, 6, 3), (2, 17, 8, 3), (3, 14, 47, 4),
    (0, 19, 8, 3), (2, 5, 1, 2), (9, 2, 16, 3), (1, 29, 34, 4), (4, 19, 4, 3),
    (5, 13, 9, 3), (1, 11, 15, 3), (2, 5, 20, 3), (0, 2, 62, 4), (0, 16, 11, 3)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 243 ∧ y < 243 ∧ z < 243 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%243=135+j.val := by decide
  let j : Fin 45 := ⟨r - 135, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound5_180 (r : ℕ) (hl : 180 ≤ r) (hh : r < 225) :
    ∃ x y z : ℕ, x < 243 ∧ y < 243 ∧ z < 243 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%243=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (7, 49, 8, 4), (0, 26, 1, 3), (4, 2, 58, 4), (7, 10, 10, 3), (5, 10, 12, 3),
    (16, 5, 6, 3), (0, 0, 64, 4), (0, 53, 11, 4), (3, 13, 11, 3), (5, 2, 1, 2),
    (9, 14, 4, 3), (1, 41, 22, 4), (2, 44, 18, 4), (2, 22, 3, 3), (7, 11, 9, 3),
    (2, 8, 17, 3), (0, 41, 23, 4), (0, 10, 17, 3), (4, 22, 38, 4), (12, 11, 4, 3),
    (1, 47, 16, 4), (4, 10, 13, 3), (5, 4, 18, 3), (4, 5, 18, 3), (1, 79, 45, 5),
    (0, 20, 44, 4), (18, 7, 2, 3), (1, 7, 56, 4), (0, 17, 10, 3), (4, 20, 40, 4),
    (4, 7, 16, 3), (7, 6, 14, 3), (8, 9, 10, 3), (2, 2, 23, 3), (1, 0, 7, 2),
    (12, 4, 11, 3), (0, 3, 24, 3), (18, 5, 4, 3), (0, 1, 7, 2), (0, 3, 5, 2),
    (1, 0, 26, 3), (2, 6, 19, 3), (5, 20, 2, 3), (4, 3, 1, 2), (0, 1, 26, 3)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 243 ∧ y < 243 ∧ z < 243 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%243=180+j.val := by decide
  let j : Fin 45 := ⟨r - 180, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound5_225 (r : ℕ) (hl : 225 ≤ r) (hh : r < 243) :
    ∃ x y z : ℕ, x < 243 ∧ y < 243 ∧ z < 243 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%243=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (1, 55, 8, 4), (0, 11, 16, 3), (2, 3, 59, 4), (4, 1, 22, 3), (3, 2, 3, 2),
    (1, 20, 6, 3), (4, 1, 3, 2), (0, 38, 26, 4), (3, 16, 8, 3), (1, 25, 38, 4),
    (0, 8, 19, 3), (1, 62, 1, 4), (1, 4, 22, 3), (14, 1, 12, 3), (17, 0, 10, 3),
    (1, 4, 3, 2), (0, 35, 29, 4), (0, 4, 23, 3)]
  have hcheck : ∀ j : Fin 18,
      let (x,y,z,t) := witness[j.val]!
      x < 243 ∧ y < 243 ∧ z < 243 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%243=225+j.val := by decide
  let j : Fin 18 := ⟨r - 225, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


private theorem small5 (r : ℕ) (hr : r < 243) :
    ∃ x y z : ℕ, x < 243 ∧ y < 243 ∧ z < 243 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%243=r := by
  by_cases h0 : r < 45
  · exact bound5_0 r (by omega) h0
  by_cases h45 : r < 90
  · exact bound5_45 r (by omega) h45
  by_cases h90 : r < 135
  · exact bound5_90 r (by omega) h90
  by_cases h135 : r < 180
  · exact bound5_135 r (by omega) h135
  by_cases h180 : r < 225
  · exact bound5_180 r (by omega) h180
  exact bound5_225 r (by omega) (by omega)

set_option maxRecDepth 4000 in
private theorem bound6_0 (r : ℕ) (hl : 0 ≤ r) (hh : r < 45) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (0, 0, 0, 0), (1, 0, 0, 1), (7, 56, 1, 4), (14, 38, 12, 4), (0, 104, 21, 5),
    (0, 1, 0, 1), (23, 2, 2, 3), (18, 23, 23, 4), (1, 86, 38, 5), (22, 22, 20, 4),
    (3, 20, 4, 3), (10, 11, 43, 4), (1, 16, 10, 3), (13, 3, 11, 3), (16, 8, 3, 3),
    (5, 8, 14, 3), (6, 38, 20, 4), (1, 65, 59, 5), (4, 46, 14, 4), (3, 17, 7, 3),
    (1, 53, 10, 4), (5, 5, 54, 4), (12, 26, 87, 5), (4, 2, 21, 3), (0, 0, 1, 1),
    (0, 26, 38, 4), (1, 8, 116, 5), (0, 15, 12, 3), (1, 15, 48, 4), (1, 14, 49, 4),
    (20, 35, 9, 4), (6, 59, 60, 5), (0, 19, 45, 4), (4, 40, 81, 5), (0, 14, 50, 4),
    (1, 50, 74, 5), (1, 37, 26, 4), (24, 2, 1, 3), (7, 44, 13, 4), (8, 38, 18, 4),
    (22, 3, 2, 3), (7, 17, 3, 3), (4, 118, 3, 5), (6, 56, 2, 4), (5, 0, 3, 2)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=0+j.val := by decide
  let j : Fin 45 := ⟨r - 0, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_45 (r : ℕ) (hl : 45 ≤ r) (hh : r < 90) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (1, 61, 2, 4), (7, 6, 51, 4), (1, 44, 19, 4), (11, 11, 42, 4), (5, 1, 21, 3),
    (10, 17, 0, 3), (11, 11, 5, 3), (9, 44, 11, 4), (1, 80, 44, 5), (7, 1, 56, 4),
    (8, 1, 55, 4), (7, 11, 46, 4), (4, 13, 10, 3), (1, 24, 2, 3), (2, 15, 10, 3),
    (1, 64, 60, 5), (9, 5, 50, 4), (2, 3, 3, 2), (1, 28, 35, 4), (11, 37, 16, 4),
    (2, 6, 56, 4), (17, 38, 9, 4), (4, 15, 8, 3), (14, 0, 13, 3), (20, 5, 2, 3),
    (3, 29, 32, 4), (15, 7, 5, 3), (28, 25, 11, 4), (6, 17, 4, 3), (7, 50, 7, 4),
    (8, 8, 48, 4), (2, 16, 9, 3), (4, 11, 12, 3), (3, 9, 52, 4), (0, 8, 56, 4),
    (1, 71, 53, 5), (3, 3, 21, 3), (2, 31, 31, 4), (17, 12, 35, 4), (13, 13, 1, 3),
    (10, 0, 17, 3), (10, 5, 12, 3), (1, 1, 6, 2), (3, 41, 20, 4), (1, 5, 2, 2)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=45+j.val := by decide
  let j : Fin 45 := ⟨r - 45, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_90 (r : ℕ) (hl : 90 ≤ r) (hh : r < 135) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (4, 4, 56, 4), (13, 0, 51, 4), (4, 23, 37, 4), (14, 44, 6, 4), (2, 1, 24, 3),
    (3, 16, 45, 4), (4, 73, 48, 5), (2, 1, 5, 2), (3, 7, 17, 3), (1, 16, 47, 4),
    (6, 8, 13, 3), (1, 26, 37, 4), (1, 22, 4, 3), (12, 80, 33, 5), (26, 0, 1, 3),
    (20, 2, 5, 3), (3, 17, 44, 4), (0, 22, 5, 3), (3, 0, 24, 3), (0, 14, 13, 3),
    (3, 1, 4, 2), (3, 0, 5, 2), (11, 4, 12, 3), (19, 5, 3, 3), (14, 11, 2, 3),
    (24, 23, 17, 4), (2, 15, 108, 5), (1, 10, 53, 4), (0, 20, 7, 3), (7, 17, 40, 4),
    (1, 7, 19, 3), (0, 2, 6, 2), (1, 2, 24, 3), (1, 25, 99, 5), (21, 38, 5, 4),
    (1, 2, 5, 2), (2, 2, 4, 2), (12, 8, 7, 3), (1, 17, 46, 4), (2, 2, 60, 4),
    (2, 25, 0, 3), (0, 13, 51, 4), (6, 30, 28, 4), (9, 17, 38, 4), (9, 13, 5, 3)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=90+j.val := by decide
  let j : Fin 45 := ⟨r - 90, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_135 (r : ℕ) (hl : 135 ≤ r) (hh : r < 180) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (3, 15, 9, 3), (9, 5, 13, 3), (4, 44, 16, 4), (5, 11, 48, 4), (1, 12, 14, 3),
    (2, 12, 13, 3), (11, 8, 8, 3), (4, 0, 4, 2), (3, 19, 5, 3), (1, 1, 62, 4),
    (6, 20, 1, 3), (1, 11, 52, 4), (1, 25, 1, 3), (4, 18, 5, 3), (0, 43, 21, 4),
    (4, 109, 12, 5), (6, 47, 11, 4), (4, 95, 26, 5), (1, 52, 11, 4), (5, 19, 40, 4),
    (13, 47, 4, 4), (2, 47, 15, 4), (16, 6, 5, 3), (17, 3, 7, 3), (11, 2, 14, 3),
    (24, 17, 23, 4), (6, 13, 8, 3), (15, 6, 6, 3), (12, 14, 1, 3), (17, 6, 41, 4),
    (10, 1, 16, 3), (10, 9, 8, 3), (11, 6, 10, 3), (1, 55, 69, 5), (9, 23, 32, 4),
    (3, 10, 14, 3), (31, 4, 29, 4), (4, 15, 45, 4), (1, 29, 34, 4), (4, 19, 4, 3),
    (5, 13, 9, 3), (1, 11, 15, 3), (2, 5, 20, 3), (0, 2, 62, 4), (10, 101, 14, 5)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=135+j.val := by decide
  let j : Fin 45 := ⟨r - 135, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_180 (r : ℕ) (hl : 180 ≤ r) (hh : r < 225) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (7, 49, 8, 4), (15, 8, 4, 3), (10, 35, 19, 4), (7, 10, 10, 3), (8, 4, 15, 3),
    (3, 31, 30, 4), (0, 0, 64, 4), (24, 8, 32, 4), (4, 65, 56, 5), (5, 2, 1, 2),
    (2, 49, 13, 4), (1, 41, 22, 4), (2, 44, 18, 4), (19, 0, 8, 3), (20, 0, 7, 3),
    (2, 8, 17, 3), (0, 41, 23, 4), (1, 77, 47, 5), (43, 16, 5, 4), (8, 7, 49, 4),
    (20, 33, 11, 4), (4, 10, 13, 3), (3, 38, 84, 5), (5, 18, 4, 3), (7, 103, 15, 5),
    (0, 20, 44, 4), (1, 110, 14, 5), (16, 22, 26, 4), (2, 34, 28, 4), (5, 30, 29, 4),
    (4, 7, 16, 3), (7, 6, 14, 3), (12, 22, 30, 4), (6, 18, 40, 4), (1, 0, 7, 2),
    (1, 26, 98, 5), (0, 3, 24, 3), (1, 3, 60, 4), (0, 1, 7, 2), (0, 3, 5, 2),
    (20, 4, 3, 3), (2, 6, 19, 3), (5, 20, 2, 3), (4, 3, 1, 2), (10, 104, 11, 5)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=180+j.val := by decide
  let j : Fin 45 := ⟨r - 180, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_225 (r : ℕ) (hl : 225 ≤ r) (hh : r < 270) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (31, 13, 20, 4), (29, 28, 7, 4), (2, 9, 53, 4), (20, 23, 21, 4), (4, 6, 17, 3),
    (15, 34, 15, 4), (1, 43, 81, 5), (21, 29, 14, 4), (7, 71, 47, 5), (4, 55, 5, 4),
    (0, 8, 19, 3), (14, 27, 23, 4), (17, 17, 30, 4), (20, 7, 0, 3), (17, 6, 4, 3),
    (1, 4, 3, 2), (27, 35, 2, 4), (3, 22, 2, 3), (1, 58, 5, 4), (2, 58, 4, 4),
    (6, 1, 1, 2), (1, 19, 7, 3), (2, 4, 21, 3), (1, 23, 3, 3), (1, 109, 15, 5),
    (24, 5, 35, 4), (12, 10, 5, 3), (1, 46, 17, 4), (6, 11, 10, 3), (4, 50, 10, 4),
    (13, 1, 13, 3), (6, 2, 0, 2), (3, 43, 18, 4), (1, 7, 0, 2), (0, 56, 8, 4),
    (5, 3, 0, 2), (40, 1, 23, 4), (7, 0, 57, 4), (10, 8, 46, 4), (20, 29, 15, 4),
    (2, 7, 18, 3), (3, 4, 57, 4), (0, 9, 55, 4), (9, 53, 2, 4), (4, 119, 2, 5)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=225+j.val := by decide
  let j : Fin 45 := ⟨r - 225, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_270 (r : ℕ) (hl : 270 ≤ r) (hh : r < 315) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (0, 6, 21, 3), (1, 6, 57, 4), (26, 6, 32, 4), (13, 4, 10, 3), (5, 16, 6, 3),
    (15, 10, 39, 4), (7, 88, 30, 5), (27, 14, 23, 4), (4, 8, 113, 5), (37, 19, 8, 4),
    (20, 28, 16, 4), (0, 7, 1, 2), (5, 53, 6, 4), (0, 29, 96, 5), (3, 7, 54, 4),
    (14, 8, 5, 3), (3, 11, 50, 4), (16, 35, 74, 5), (25, 4, 35, 4), (3, 8, 16, 3),
    (5, 9, 50, 4), (1, 13, 13, 3), (7, 3, 17, 3), (7, 14, 6, 3), (6, 21, 37, 4),
    (1, 18, 106, 5), (4, 2, 2, 2), (10, 49, 5, 4), (0, 5, 22, 3), (8, 6, 50, 4),
    (1, 1, 25, 3), (0, 86, 39, 5), (2, 0, 25, 3), (4, 31, 90, 5), (24, 14, 26, 4),
    (1, 95, 29, 5), (4, 40, 20, 4), (9, 11, 7, 3), (2, 18, 44, 4), (11, 41, 12, 4),
    (4, 9, 14, 3), (3, 52, 9, 4), (7, 67, 51, 5), (0, 11, 53, 4), (0, 25, 2, 3)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=270+j.val := by decide
  let j : Fin 45 := ⟨r - 270, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_315 (r : ℕ) (hl : 315 ≤ r) (hh : r < 360) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (4, 28, 32, 4), (9, 8, 10, 3), (4, 11, 49, 4), (20, 38, 6, 4), (16, 0, 11, 3),
    (7, 5, 15, 3), (3, 24, 37, 4), (5, 1, 2, 2), (4, 74, 47, 5), (3, 21, 3, 3),
    (19, 15, 30, 4), (1, 23, 40, 4), (23, 20, 21, 4), (3, 113, 9, 5), (4, 44, 168, 6),
    (7, 16, 102, 5), (0, 23, 41, 4), (15, 1, 11, 3), (1, 19, 44, 4), (0, 2, 25, 3),
    (11, 15, 38, 4), (11, 32, 21, 4), (0, 38, 87, 5), (22, 5, 0, 3), (10, 16, 99, 5),
    (3, 47, 14, 4), (1, 38, 86, 5), (10, 25, 29, 4), (14, 46, 4, 4), (16, 23, 25, 4),
    (4, 16, 7, 3), (21, 80, 24, 5), (1, 152, 63, 6), (7, 1, 0, 2), (9, 26, 29, 4),
    (6, 4, 17, 3), (6, 3, 18, 3), (11, 4, 49, 4), (4, 53, 7, 4), (3, 3, 2, 2),
    (0, 68, 57, 5), (20, 6, 1, 3), (10, 1, 114, 5), (3, 5, 56, 4), (2, 6, 0, 2)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=315+j.val := by decide
  let j : Fin 45 := ⟨r - 315, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_360 (r : ℕ) (hl : 360 ≤ r) (hh : r < 405) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (13, 4, 47, 4), (3, 11, 13, 3), (10, 2, 52, 4), (10, 16, 1, 3), (3, 65, 57, 5),
    (5, 6, 16, 3), (8, 2, 17, 3), (7, 0, 1, 2), (6, 16, 5, 3), (1, 34, 29, 4),
    (5, 28, 31, 4), (3, 4, 1, 2), (16, 10, 1, 3), (0, 8, 0, 2), (1, 8, 18, 3),
    (17, 8, 2, 3), (1, 6, 1, 2), (7, 95, 23, 5), (3, 6, 18, 3), (3, 23, 1, 3),
    (1, 32, 31, 4), (10, 10, 7, 3), (0, 59, 66, 5), (7, 2, 18, 3), (4, 4, 0, 2),
    (0, 32, 32, 4), (25, 65, 35, 5), (10, 37, 17, 4), (2, 28, 34, 4), (2, 21, 41, 4),
    (2, 59, 3, 4), (12, 29, 84, 5), (4, 23, 0, 3), (1, 70, 54, 5), (3, 2, 59, 4),
    (1, 74, 50, 5), (4, 1, 59, 4), (18, 8, 1, 3), (0, 4, 4, 2), (7, 19, 1, 3),
    (0, 26, 99, 5), (1, 26, 0, 3), (3, 18, 43, 4), (9, 8, 47, 4), (18, 4, 5, 3)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=360+j.val := by decide
  let j : Fin 45 := ⟨r - 360, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_405 (r : ℕ) (hl : 405 ≤ r) (hh : r < 450) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (6, 15, 6, 3), (0, 23, 4, 3), (4, 35, 25, 4), (6, 0, 2, 2), (8, 10, 9, 3),
    (0, 28, 36, 4), (2, 17, 8, 3), (24, 32, 8, 4), (1, 32, 92, 5), (4, 58, 2, 4),
    (2, 19, 43, 4), (10, 38, 16, 4), (8, 20, 36, 4), (6, 29, 90, 5), (19, 2, 6, 3),
    (1, 34, 90, 5), (12, 47, 5, 4), (12, 7, 8, 3), (28, 16, 20, 4), (0, 26, 1, 3),
    (4, 2, 58, 4), (14, 14, 36, 4), (23, 1, 3, 3), (16, 5, 6, 3), (0, 27, 37, 4),
    (12, 17, 35, 4), (1, 116, 8, 5), (4, 16, 44, 4), (21, 5, 1, 3), (4, 26, 34, 4),
    (17, 32, 15, 4), (17, 10, 0, 3), (7, 11, 9, 3), (5, 2, 20, 3), (18, 14, 32, 4),
    (0, 10, 17, 3), (4, 22, 38, 4), (12, 11, 4, 3), (4, 41, 19, 4), (2, 41, 21, 4),
    (5, 4, 18, 3), (5, 15, 7, 3), (1, 79, 45, 5), (21, 11, 32, 4), (18, 7, 2, 3)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=405+j.val := by decide
  let j : Fin 45 := ⟨r - 405, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_450 (r : ℕ) (hl : 450 ≤ r) (hh : r < 495) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (22, 1, 41, 4), (0, 17, 10, 3), (5, 0, 59, 4), (2, 56, 6, 4), (0, 62, 63, 5),
    (8, 9, 10, 3), (2, 2, 23, 3), (0, 44, 20, 4), (12, 4, 11, 3), (0, 21, 6, 3),
    (1, 21, 42, 4), (7, 38, 19, 4), (2, 62, 0, 4), (1, 0, 26, 3), (2, 21, 4, 3),
    (8, 14, 5, 3), (27, 5, 32, 4), (0, 1, 26, 3), (10, 10, 44, 4), (3, 2, 22, 3),
    (2, 3, 59, 4), (4, 1, 22, 3), (4, 0, 23, 3), (14, 12, 1, 3), (2, 14, 11, 3),
    (3, 56, 5, 4), (14, 0, 111, 5), (1, 25, 38, 4), (7, 3, 54, 4), (1, 62, 1, 4),
    (13, 7, 7, 3), (14, 1, 12, 3), (17, 0, 10, 3), (8, 17, 2, 3), (5, 1, 119, 5),
    (8, 12, 105, 5), (10, 40, 14, 4), (10, 3, 51, 4), (1, 50, 13, 4), (7, 16, 4, 3),
    (10, 6, 11, 3), (11, 0, 16, 3), (1, 28, 96, 5), (0, 50, 14, 4), (6, 1, 20, 3)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=450+j.val := by decide
  let j : Fin 45 := ⟨r - 450, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_495 (r : ℕ) (hl : 495 ≤ r) (hh : r < 540) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (10, 1, 53, 4), (14, 4, 46, 4), (1, 2, 61, 4), (20, 14, 30, 4), (8, 16, 3, 3),
    (0, 61, 3, 4), (8, 11, 8, 3), (36, 2, 26, 4), (4, 32, 89, 5), (1, 43, 20, 4),
    (8, 22, 34, 4), (4, 56, 4, 4), (8, 53, 3, 4), (25, 0, 2, 3), (1, 17, 9, 3),
    (0, 36, 28, 4), (14, 1, 110, 5), (8, 0, 0, 2), (0, 24, 3, 3), (3, 5, 19, 3),
    (16, 29, 19, 4), (1, 10, 16, 3), (8, 1, 18, 3), (1, 14, 12, 3), (17, 5, 5, 3),
    (2, 4, 2, 2), (9, 10, 8, 3), (13, 31, 20, 4), (5, 13, 46, 4), (16, 26, 22, 4),
    (22, 1, 4, 3), (22, 0, 5, 3), (5, 0, 22, 3), (2, 23, 2, 3), (15, 2, 47, 4),
    (0, 7, 20, 3), (13, 46, 5, 4), (9, 17, 1, 3), (5, 15, 44, 4), (1, 94, 121, 6),
    (7, 15, 5, 3), (8, 3, 16, 3), (6, 0, 58, 4), (0, 17, 47, 4), (4, 56, 65, 5)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=495+j.val := by decide
  let j : Fin 45 := ⟨r - 495, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_540 (r : ℕ) (hl : 540 ≤ r) (hh : r < 585) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (4, 7, 53, 4), (10, 6, 48, 4), (1, 59, 4, 4), (0, 6, 2, 2), (0, 5, 3, 2),
    (1, 5, 21, 3), (7, 52, 66, 5), (0, 59, 5, 4), (9, 1, 17, 3), (22, 31, 11, 4),
    (12, 2, 13, 3), (1, 38, 25, 4), (7, 4, 16, 3), (4, 12, 11, 3), (6, 7, 51, 4),
    (1, 97, 27, 5), (21, 2, 41, 4), (4, 41, 80, 5), (10, 7, 47, 4), (2, 25, 37, 4),
    (1, 35, 28, 4), (32, 14, 18, 4), (3, 62, 60, 5), (17, 9, 1, 3), (5, 5, 17, 3),
    (54, 8, 2, 4), (9, 4, 14, 3), (3, 12, 12, 3), (3, 14, 10, 3), (17, 0, 47, 4),
    (14, 11, 39, 4), (10, 15, 2, 3), (11, 12, 4, 3), (1, 82, 42, 5), (27, 23, 14, 4),
    (1, 59, 65, 5), (13, 40, 11, 4), (15, 11, 1, 3), (1, 56, 7, 4), (19, 7, 1, 3),
    (11, 10, 6, 3), (23, 0, 4, 3), (1, 61, 63, 5), (0, 29, 35, 4), (7, 35, 83, 5)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=540+j.val := by decide
  let j : Fin 45 := ⟨r - 540, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_585 (r : ℕ) (hl : 585 ≤ r) (hh : r < 630) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (19, 34, 11, 4), (16, 3, 45, 4), (7, 14, 43, 4), (5, 59, 0, 4), (0, 71, 54, 5),
    (1, 71, 144, 6), (0, 3, 61, 4), (36, 26, 2, 4), (1, 62, 62, 5), (6, 21, 0, 3),
    (14, 16, 34, 4), (10, 50, 4, 4), (38, 26, 0, 4), (6, 113, 6, 5), (21, 1, 42, 4),
    (1, 100, 24, 5), (9, 14, 41, 4), (21, 1, 5, 3), (4, 49, 11, 4), (2, 37, 25, 4),
    (20, 36, 8, 4), (7, 13, 7, 3), (14, 13, 0, 3), (13, 14, 0, 3), (1, 106, 18, 5),
    (0, 47, 17, 4), (7, 26, 92, 5), (13, 19, 32, 4), (2, 61, 1, 4), (5, 51, 8, 4),
    (8, 44, 12, 4), (7, 0, 20, 3), (4, 20, 3, 3), (5, 14, 8, 3), (3, 8, 53, 4),
    (3, 4, 20, 3), (3, 24, 0, 3), (5, 52, 7, 4), (8, 15, 41, 4), (0, 0, 8, 2),
    (1, 6, 20, 3), (2, 9, 16, 3), (13, 67, 45, 5), (18, 5, 41, 4), (18, 1, 8, 3)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=585+j.val := by decide
  let j : Fin 45 := ⟨r - 585, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_630 (r : ℕ) (hl : 630 ≤ r) (hh : r < 675) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (11, 104, 10, 5), (21, 2, 4, 3), (2, 48, 14, 4), (17, 11, 36, 4), (4, 21, 2, 3),
    (7, 8, 12, 3), (13, 64, 48, 5), (30, 2, 32, 4), (10, 83, 32, 5), (13, 10, 41, 4),
    (14, 28, 22, 4), (1, 8, 55, 4), (5, 41, 18, 4), (8, 13, 6, 3), (10, 8, 9, 3),
    (3, 6, 55, 4), (0, 62, 2, 4), (4, 47, 74, 5), (6, 6, 15, 3), (2, 4, 58, 4),
    (7, 2, 55, 4), (11, 35, 18, 4), (3, 5, 0, 2), (4, 17, 6, 3), (8, 5, 14, 3),
    (3, 14, 47, 4), (0, 19, 8, 3), (2, 5, 1, 2), (9, 2, 16, 3), (11, 51, 2, 4),
    (44, 2, 18, 4), (0, 92, 33, 5), (4, 14, 9, 3), (11, 14, 2, 3), (3, 20, 41, 4),
    (0, 16, 11, 3), (37, 25, 2, 4), (8, 49, 7, 4), (6, 31, 88, 5), (5, 32, 27, 4),
    (5, 10, 12, 3), (19, 8, 0, 3), (0, 6, 58, 4), (0, 53, 11, 4), (3, 13, 11, 3)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=630+j.val := by decide
  let j : Fin 45 := ⟨r - 630, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_675 (r : ℕ) (hl : 675 ≤ r) (hh : r < 720) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (25, 1, 38, 4), (9, 14, 4, 3), (7, 20, 37, 4), (5, 20, 39, 4), (2, 22, 3, 3),
    (15, 37, 12, 4), (4, 67, 54, 5), (3, 59, 2, 4), (4, 116, 5, 5), (10, 19, 35, 4),
    (2, 10, 52, 4), (1, 47, 16, 4), (14, 35, 15, 4), (8, 7, 12, 3), (4, 5, 18, 3),
    (4, 64, 57, 5), (3, 38, 23, 4), (4, 104, 17, 5), (1, 7, 56, 4), (20, 25, 19, 4),
    (4, 20, 40, 4), (19, 4, 4, 3), (3, 71, 51, 5), (8, 15, 4, 3), (6, 15, 43, 4),
    (33, 26, 5, 4), (1, 107, 17, 5), (0, 12, 15, 3), (18, 5, 4, 3), (8, 12, 44, 4),
    (26, 32, 6, 4), (1, 15, 11, 3), (0, 64, 0, 4), (1, 10, 114, 5), (3, 23, 38, 4),
    (6, 10, 11, 3), (1, 55, 8, 4), (0, 11, 16, 3), (2, 30, 32, 4), (13, 10, 4, 3),
    (3, 2, 3, 2), (1, 20, 6, 3), (4, 1, 3, 2), (0, 38, 26, 4), (3, 16, 8, 3)]
  have hcheck : ∀ j : Fin 45,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=675+j.val := by decide
  let j : Fin 45 := ⟨r - 675, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


set_option maxRecDepth 4000 in
private theorem bound6_720 (r : ℕ) (hl : 720 ≤ r) (hh : r < 729) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  let witness : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (19, 43, 2, 4), (7, 21, 36, 4), (4, 38, 22, 4), (1, 4, 22, 3), (6, 71, 48, 5),
    (3, 13, 48, 4), (2, 20, 5, 3), (0, 35, 29, 4), (0, 4, 23, 3)]
  have hcheck : ∀ j : Fin 9,
      let (x,y,z,t) := witness[j.val]!
      x < 729 ∧ y < 729 ∧ z < 729 ∧ x+y+z=t^3 ∧
      (x^3+5*y^3+24*z^3)%729=720+j.val := by decide
  let j : Fin 9 := ⟨r - 720, by omega⟩
  have h := hcheck j
  generalize witness[j.val]! = tuple at h
  rcases tuple with ⟨x,y,z,t⟩
  dsimp only at h
  rcases h with ⟨hx,hy,hz,ht,hr⟩
  exact ⟨_,_,_,hx,hy,hz,⟨_,ht⟩,by simpa [j, Nat.add_sub_of_le hl] using hr⟩


private theorem small6 (r : ℕ) (hr : r < 729) :
    ∃ x y z : ℕ, x < 729 ∧ y < 729 ∧ z < 729 ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%729=r := by
  by_cases h0 : r < 45
  · exact bound6_0 r (by omega) h0
  by_cases h45 : r < 90
  · exact bound6_45 r (by omega) h45
  by_cases h90 : r < 135
  · exact bound6_90 r (by omega) h90
  by_cases h135 : r < 180
  · exact bound6_135 r (by omega) h135
  by_cases h180 : r < 225
  · exact bound6_180 r (by omega) h180
  by_cases h225 : r < 270
  · exact bound6_225 r (by omega) h225
  by_cases h270 : r < 315
  · exact bound6_270 r (by omega) h270
  by_cases h315 : r < 360
  · exact bound6_315 r (by omega) h315
  by_cases h360 : r < 405
  · exact bound6_360 r (by omega) h360
  by_cases h405 : r < 450
  · exact bound6_405 r (by omega) h405
  by_cases h450 : r < 495
  · exact bound6_450 r (by omega) h450
  by_cases h495 : r < 540
  · exact bound6_495 r (by omega) h495
  by_cases h540 : r < 585
  · exact bound6_540 r (by omega) h540
  by_cases h585 : r < 630
  · exact bound6_585 r (by omega) h585
  by_cases h630 : r < 675
  · exact bound6_630 r (by omega) h630
  by_cases h675 : r < 720
  · exact bound6_675 r (by omega) h675
  exact bound6_720 r (by omega) (by omega)


/-- The remaining even moduli. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n →
    ∀ r : ℕ, r < n →
      ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
        (∃ t : ℕ, x + y + z = t ^ 3) ∧
        (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % n = r

/-- The remaining odd moduli other than powers of three. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → (∀ a : ℕ, n ≠ 3 ^ a) →
    ∀ r : ℕ, r < n →
      ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
        (∃ t : ℕ, x + y + z = t ^ 3) ∧
        (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % n = r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273488.main := by
  intro h1 h2 n hn r hr
  by_cases he : ∃ a : ℕ, n = 3^a
  · obtain ⟨a,rfl⟩ := he
    by_cases ha : 7 ≤ a
    · exact power_large a ha r hr
    interval_cases a
    · exact small0 r hr
    · exact small1 r hr
    · exact small2 r hr
    · exact small3 r hr
    · exact small4 r hr
    · exact small5 r hr
    · exact small6 r hr
  · rcases Nat.even_or_odd n with hn' | hn'
    · exact h1 n hn hn' r hr
    · exact h2 n hn hn' (by simpa only [not_exists] using he) r hr

end OMA.R_oeis_a273488_R2
