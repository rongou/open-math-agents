import OMAReductions.R_oeis_a389852_R1_H1_R1

-- Reduction oeis-a389852.R1.H1.R1.H2.R2 of step oeis-a389852.R1.H1.R1.H2
-- Credit: @pRizz

namespace OMA.R_oeis_a389852_R1_H1_R1_H2_R2

/-!
        # Remaining odd cube-free multiples of three

        The modular premise is automatic. The nonlinear identity for 9 modulo 18 appears
        in AndreaCicca's pending earlier reduction. The other polynomial identities and
        the bounded affine transfer certify additional progressions. The two hypotheses
        retain only inputs not handled by these certificates.
        -/


        
def H1 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k^3 ∣ n) → n % 18 = 3 →
    n % 126 ≠ 63 → n % 234 ≠ 0 → n % 312 ≠ 243 → n % 288 ≠ 225 → n % 288 ≠ 63 → n % 492 ≠ 189 → n % 492 ≠ 303 → n % 396 ≠ 117 → n % 396 ≠ 279 → n % 1092 ≠ 975 → n % 3174 ≠ 825 → n % 3708 ≠ 999 →
    (¬ ∃ a b c d u v w h M K : ℕ,
      0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < d ∧ d ≤ 1800 ∧
      0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < h ∧ 0 < M ∧ M ≤ 18000 ∧ 0 < K ∧ K ≤ n ∧
      K ≡ n [MOD M] ∧ a^3+b^3+c^3=d^3 ∧ a^2*u+b^2*v+c^2*w=d^2*h ∧
      M+3*d*h^2=3*(a*u^2+b*v^2+c*w^2) ∧ K+h^3=u^3+v^3+w^3) →
    (¬ ((531 ≤ n ∧ n % 1500 = 531) ∨
      (1281 ≤ n ∧ n % 1500 = 1281) ∨
      (2625 ≤ n ∧ n % 10500 = 2625) ∨
      (7875 ≤ n ∧ n % 10500 = 7875) ∨
      (25725 ≤ n ∧ n % 20580 = 5145) ∨
      (15435 ≤ n ∧ n % 20580 = 15435) ∨
      (230685 ≤ n ∧ n % 184548 = 46137) ∨
      (138411 ≤ n ∧ n % 184548 = 138411) ∨
      (1672125 ≤ n ∧ n % 1543500 = 128625) ∨
      (2443875 ≤ n ∧ n % 1543500 = 900375) ∨
      (4693143 ≤ n ∧ n % 2063460 = 566223) ∨
      (3661413 ≤ n ∧ n % 2063460 = 1597953) ∨
      (1269531 ≤ n ∧ n % 4687500 = 1269531) ∨
      (3613281 ≤ n ∧ n % 4687500 = 3613281) ∨
      (115414845 ≤ n ∧ n % 26632788 = 8883693) ∨
      (102098451 ≤ n ∧ n % 26632788 = 22200087))) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3

def H2 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k^3 ∣ n) → n % 18 = 15 →
    n % 126 ≠ 63 → n % 234 ≠ 0 → n % 312 ≠ 243 → n % 288 ≠ 225 → n % 288 ≠ 63 → n % 492 ≠ 189 → n % 492 ≠ 303 → n % 396 ≠ 117 → n % 396 ≠ 279 → n % 1092 ≠ 975 → n % 3174 ≠ 825 → n % 3708 ≠ 999 →
    (¬ ∃ a b c d u v w h M K : ℕ,
      0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < d ∧ d ≤ 1800 ∧
      0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < h ∧ 0 < M ∧ M ≤ 18000 ∧ 0 < K ∧ K ≤ n ∧
      K ≡ n [MOD M] ∧ a^3+b^3+c^3=d^3 ∧ a^2*u+b^2*v+c^2*w=d^2*h ∧
      M+3*d*h^2=3*(a*u^2+b*v^2+c*w^2) ∧ K+h^3=u^3+v^3+w^3) →
    (¬ ((531 ≤ n ∧ n % 1500 = 531) ∨
      (1281 ≤ n ∧ n % 1500 = 1281) ∨
      (2625 ≤ n ∧ n % 10500 = 2625) ∨
      (7875 ≤ n ∧ n % 10500 = 7875) ∨
      (25725 ≤ n ∧ n % 20580 = 5145) ∨
      (15435 ≤ n ∧ n % 20580 = 15435) ∨
      (230685 ≤ n ∧ n % 184548 = 46137) ∨
      (138411 ≤ n ∧ n % 184548 = 138411) ∨
      (1672125 ≤ n ∧ n % 1543500 = 128625) ∨
      (2443875 ≤ n ∧ n % 1543500 = 900375) ∨
      (4693143 ≤ n ∧ n % 2063460 = 566223) ∨
      (3661413 ≤ n ∧ n % 2063460 = 1597953) ∨
      (1269531 ≤ n ∧ n % 4687500 = 1269531) ∨
      (3613281 ≤ n ∧ n % 4687500 = 3613281) ∨
      (115414845 ≤ n ∧ n % 26632788 = 8883693) ∨
      (102098451 ≤ n ∧ n % 26632788 = 22200087))) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3

theorem affine_case (n : ℕ) (H : ∃ a b c d u v w h M K : ℕ,
      0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < d ∧ d ≤ 1800 ∧
      0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < h ∧ 0 < M ∧ M ≤ 18000 ∧ 0 < K ∧ K ≤ n ∧
      K ≡ n [MOD M] ∧ a^3+b^3+c^3=d^3 ∧ a^2*u+b^2*v+c^2*w=d^2*h ∧
      M+3*d*h^2=3*(a*u^2+b*v^2+c*w^2) ∧ K+h^3=u^3+v^3+w^3) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨a,b,c,d,u,v,w,h,M,K,_,_,_,_,_,hu,hv,hw,hh,_,_,_,hmin,hmod,
    hcube,htangent,hperiod,hfirst⟩ := H
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hmin).mp hmod
  have he : n = M*t+K := by omega
  subst n
  refine ⟨d*t+h, a*t+u, b*t+v, c*t+w, by omega, by omega, by omega, by omega, ?_⟩
  zify at *
  linear_combination - (t : ℤ)^3 * hcube - 3*(t : ℤ)^2 * htangent +
    (t : ℤ) * hperiod + hfirst


private theorem odd_local {n m : ℕ} (h3 : 3 ∣ n) (hm : Odd m) : (∃ d x y z : ZMod m, (n : ZMod m) + d^3 = x^3+y^3+z^3) := by
  obtain ⟨k, rfl⟩ := h3
  let u := ZMod.unitOfCoprime 2 hm.coprime_two_left
  let a : ZMod m := (↑u⁻¹ : ZMod m) * (k : ZMod m)
  have h2 : (2 : ZMod m) * a = k := by
    have hu : (2 : ZMod m) = u := (ZMod.coe_unitOfCoprime 2 hm.coprime_two_left).symm
    dsimp only [a]
    rw [← mul_assoc, hu]
    simp
  refine ⟨a,a+1,a-1,-a,?_⟩
  push_cast
  linear_combination -3*h2

private theorem two_power_local {n : ℕ} (hn : Odd n) (k : ℕ) : (∃ d x y z : ZMod (2^k), (n : ZMod (2^k)) + d^3 = x^3+y^3+z^3) := by
  cases k with
  | zero =>
    let _ : Subsingleton (ZMod (2^0)) := by rw [pow_zero]; infer_instance
    exact ⟨0,0,0,0,Subsingleton.elim _ _⟩
  | succ k =>
    let m := 2^(k+1)
    have hm : m ≠ 0 := by dsimp [m]; positivity
    let _ : NeZero m := ⟨hm⟩
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime n (hn.coprime_two_right.pow_right _)
    have hcard : Nat.card (ZMod m)ˣ = 2^k := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      dsimp [m]
      rw [Nat.totient_prime_pow_succ Nat.prime_two]
      simp
    have hcop : (Nat.card (ZMod m)ˣ).Coprime 3 := by
      rw [hcard]
      exact (by decide : Nat.Coprime 2 3).pow_left _
    obtain ⟨v,hv⟩ := (powCoprime hcop).surjective u
    have hc : (v : ZMod m)^3 = (n : ZMod m) := by
      change v^3 = u at hv
      simpa [u] using congrArg (fun e : (ZMod m)ˣ => (e : ZMod m)) hv
    refine ⟨0, v, 0, 0, ?_⟩
    simpa using hc.symm

private theorem merge_local {n p q : ℕ} (h : p.Coprime q)
    (h₁ : (∃ d x y z : ZMod p, (n : ZMod p) + d^3 = x^3+y^3+z^3)) (h₂ : (∃ d x y z : ZMod q, (n : ZMod q) + d^3 = x^3+y^3+z^3)) : (∃ d x y z : ZMod (p*q), (n : ZMod (p*q)) + d^3 = x^3+y^3+z^3) := by
  obtain ⟨d1,x1,y1,z1,h1⟩ := h₁
  obtain ⟨d2,x2,y2,z2,h2⟩ := h₂
  let e := ZMod.chineseRemainder h
  refine ⟨e.symm (d1,d2),e.symm (x1,x2),e.symm (y1,y2),e.symm (z1,z2),?_⟩
  apply e.injective
  simp only [map_add, map_natCast, map_pow, RingEquiv.apply_symm_apply]
  exact Prod.ext h1 h2

private theorem positive_rep_exists {m : ℕ} [NeZero m] (x : ZMod m) :
    ∃ a : ℕ, 0 < a ∧ a ≤ m ∧ (a : ZMod m) = x := by
  by_cases hz : x.val = 0
  · refine ⟨m, NeZero.pos _, le_rfl, ?_⟩
    rw [← ZMod.natCast_zmod_val x, hz, ZMod.natCast_self, Nat.cast_zero]
  · exact ⟨x.val, Nat.pos_of_ne_zero hz, x.val_lt.le, ZMod.natCast_zmod_val x⟩

/-- Every odd multiple of three satisfies the local premise in A389852's odd branch. -/
private theorem odd_multiple_three_local (n m : ℕ) (hn : Odd n) (h3 : 3 ∣ n) (hm : 0 < m) :
    ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3+y^3+z^3 [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hl : (∃ d x y z : ZMod m, (n : ZMod m) + d^3 = x^3+y^3+z^3) := by
    obtain ⟨k,q,hq,he⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
    rw [he]
    exact merge_local (hq.coprime_two_right.symm.pow_left k)
      (two_power_local hn k) (odd_local h3 hq)
  obtain ⟨d,x,y,z,hl⟩ := hl
  obtain ⟨D,D0,Dm,hD⟩ := positive_rep_exists d
  obtain ⟨X,X0,Xm,hX⟩ := positive_rep_exists x
  obtain ⟨Y,Y0,Ym,hY⟩ := positive_rep_exists y
  obtain ⟨Z,Z0,Zm,hZ⟩ := positive_rep_exists z
  refine ⟨D,X,Y,Z,D0,Dm,X0,Xm,Y0,Ym,Z0,Zm,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  simpa only [hD,hX,hY,hZ] using hl


private theorem higher1 (n : ℕ) (hs : 531 ≤ n ∧ n % 1500 = 531) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 1500*t+531 := ⟨(n-531)/1500, by omega⟩
  exact ⟨(35 + 172*t + 216*t^2 + 96*t^3)+1, 16 + 46*t + 24*t^2, 6 + 26*t + 24*t^2, 35 + 172*t + 216*t^2 + 96*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher2 (n : ℕ) (hs : 1281 ≤ n ∧ n % 1500 = 1281) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 1500*t+1281 := ⟨(n-1281)/1500, by omega⟩
  exact ⟨(187 + 460*t + 360*t^2 + 96*t^3)+1, 45 + 70*t + 24*t^2, 25 + 50*t + 24*t^2, 187 + 460*t + 360*t^2 + 96*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher3 (n : ℕ) (hs : 2625 ≤ n ∧ n % 10500 = 2625) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 10500*t+2625 := ⟨(n-2625)/10500, by omega⟩
  exact ⟨(33080 + 11240*t + 1272*t^2 + 48*t^3)+70, 3425 + 812*t + 48*t^2, 5750 + 1288*t + 72*t^2, 33080 + 11240*t + 1272*t^2 + 48*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher4 (n : ℕ) (hs : 7875 ≤ n ∧ n % 10500 = 7875) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 10500*t+7875 := ⟨(n-7875)/10500, by omega⟩
  exact ⟨(39024 + 12548*t + 1344*t^2 + 48*t^3)+70, 3843 + 860*t + 48*t^2, 6412 + 1360*t + 72*t^2, 39024 + 12548*t + 1344*t^2 + 48*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher5 (n : ℕ) (hs : 25725 ≤ n ∧ n % 20580 = 5145) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 20580*t+25725 := ⟨(n-25725)/20580, by omega⟩
  exact ⟨(120 + 220*t + 120*t^2 + 24*t^3)+35, 94 + 98*t + 24*t^2, 106 + 112*t + 36*t^2, 120 + 220*t + 120*t^2 + 24*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher6 (n : ℕ) (hs : 15435 ≤ n ∧ n % 20580 = 15435) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 20580*t+15435 := ⟨(n-15435)/20580, by omega⟩
  exact ⟨(37 + 118*t + 84*t^2 + 24*t^3)+35, 51 + 74*t + 24*t^2, 59 + 76*t + 36*t^2, 37 + 118*t + 84*t^2 + 24*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher7 (n : ℕ) (hs : 230685 ≤ n ∧ n % 184548 = 46137) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 184548*t+230685 := ⟨(n-230685)/184548, by omega⟩
  exact ⟨(125 + 244*t + 120*t^2 + 24*t^3)+91, 164 + 152*t + 36*t^2, 158 + 142*t + 48*t^2, 125 + 244*t + 120*t^2 + 24*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher8 (n : ℕ) (hs : 138411 ≤ n ∧ n % 184548 = 138411) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 184548*t+138411 := ⟨(n-138411)/184548, by omega⟩
  exact ⟨(30 + 142*t + 84*t^2 + 24*t^3)+91, 97 + 116*t + 36*t^2, 99 + 94*t + 48*t^2, 30 + 142*t + 84*t^2 + 24*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher9 (n : ℕ) (hs : 1672125 ≤ n ∧ n % 1543500 = 128625) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 1543500*t+1672125 := ⟨(n-1672125)/1543500, by omega⟩
  exact ⟨(125 + 270*t + 108*t^2 + 24*t^3)+35, 45 + 18*t + 24*t^2, 155 + 132*t + 36*t^2, 125 + 270*t + 108*t^2 + 24*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher10 (n : ℕ) (hs : 2443875 ≤ n ∧ n % 1543500 = 900375) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 1543500*t+2443875 := ⟨(n-2443875)/1543500, by omega⟩
  exact ⟨(290 + 396*t + 144*t^2 + 24*t^3)+35, 60 + 42*t + 24*t^2, 230 + 168*t + 36*t^2, 290 + 396*t + 144*t^2 + 24*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher11 (n : ℕ) (hs : 4693143 ≤ n ∧ n % 2063460 = 566223) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 2063460*t+4693143 := ⟨(n-4693143)/2063460, by omega⟩
  exact ⟨(1279 + 1732*t + 504*t^2 + 96*t^3)+1, 184 + 118*t + 24*t^2, 150 + 50*t + 24*t^2, 1279 + 1732*t + 504*t^2 + 96*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher12 (n : ℕ) (hs : 3661413 ≤ n ∧ n % 2063460 = 1597953) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 2063460*t+3661413 := ⟨(n-3661413)/2063460, by omega⟩
  exact ⟨(527 + 1300*t + 360*t^2 + 96*t^3)+1, 131 + 94*t + 24*t^2, 131 + 26*t + 24*t^2, 527 + 1300*t + 360*t^2 + 96*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher13 (n : ℕ) (hs : 1269531 ≤ n ∧ n % 4687500 = 1269531) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 4687500*t+1269531 := ⟨(n-1269531)/4687500, by omega⟩
  exact ⟨(93 + 1708*t + 648*t^2 + 96*t^3)+1, 109 + 158*t + 24*t^2, 9 + 58*t + 24*t^2, 93 + 1708*t + 648*t^2 + 96*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher14 (n : ℕ) (hs : 3613281 ≤ n ∧ n % 4687500 = 3613281) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 4687500*t+3613281 := ⟨(n-3613281)/4687500, by omega⟩
  exact ⟨(1121 + 2428*t + 792*t^2 + 96*t^3)+1, 194 + 182*t + 24*t^2, 44 + 82*t + 24*t^2, 1121 + 2428*t + 792*t^2 + 96*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher15 (n : ℕ) (hs : 115414845 ≤ n ∧ n % 26632788 = 8883693) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 26632788*t+115414845 := ⟨(n-115414845)/26632788, by omega⟩
  exact ⟨(2544 + 3724*t + 504*t^2 + 96*t^3)+1, 407 + 142*t + 24*t^2, 407 + 26*t + 24*t^2, 2544 + 3724*t + 504*t^2 + 96*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem higher16 (n : ℕ) (hs : 102098451 ≤ n ∧ n % 26632788 = 22200087) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d^3 = x^3+y^3+z^3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 26632788*t+102098451 := ⟨(n-102098451)/26632788, by omega⟩
  exact ⟨(796 + 3292*t + 360*t^2 + 96*t^3)+1, 342 + 118*t + 24*t^2, 400 + 2*t + 24*t^2, 796 + 3292*t + 360*t^2 + 96*t^3, by positivity, by positivity,
    by positivity, by positivity, by ring⟩

private theorem back (h : OMA.R_oeis_a389852_R1_H1_R1.H2) : H1 ∧ H2 := by
  constructor <;> intro n hn hc hm c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 _ _ <;>
    exact h n hn hc (by omega) (by omega) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 fun m hm' =>
      odd_multiple_three_local n m (Nat.odd_iff.mpr (by omega))
        (Nat.dvd_of_mod_eq_zero (by omega)) hm'

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a389852_R1_H1_R1.H2 := by
  intro h1 h2 n hn hc h3 hodd c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 _
  by_cases h9 : n % 18 = 9
  · obtain ⟨s, rfl⟩ : ∃ s, n = 18*s+27 := ⟨(n-27)/18, by omega⟩
    exact ⟨s^3+7*s^2+17*s+15, s^2+6*s+7, 2*s^2+9*s+11,
      s^3+7*s^2+17*s+12, by positivity, by positivity, by positivity, by positivity, by ring⟩
  by_cases ha : ∃ a b c d u v w h M K : ℕ,
      0 < a ∧ a ≤ b ∧ b ≤ c ∧ c < d ∧ d ≤ 1800 ∧
      0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < h ∧ 0 < M ∧ M ≤ 18000 ∧ 0 < K ∧ K ≤ n ∧
      K ≡ n [MOD M] ∧ a^3+b^3+c^3=d^3 ∧ a^2*u+b^2*v+c^2*w=d^2*h ∧
      M+3*d*h^2=3*(a*u^2+b*v^2+c*w^2) ∧ K+h^3=u^3+v^3+w^3
  · exact affine_case n ha
  by_cases hq : (531 ≤ n ∧ n % 1500 = 531) ∨
      (1281 ≤ n ∧ n % 1500 = 1281) ∨
      (2625 ≤ n ∧ n % 10500 = 2625) ∨
      (7875 ≤ n ∧ n % 10500 = 7875) ∨
      (25725 ≤ n ∧ n % 20580 = 5145) ∨
      (15435 ≤ n ∧ n % 20580 = 15435) ∨
      (230685 ≤ n ∧ n % 184548 = 46137) ∨
      (138411 ≤ n ∧ n % 184548 = 138411) ∨
      (1672125 ≤ n ∧ n % 1543500 = 128625) ∨
      (2443875 ≤ n ∧ n % 1543500 = 900375) ∨
      (4693143 ≤ n ∧ n % 2063460 = 566223) ∨
      (3661413 ≤ n ∧ n % 2063460 = 1597953) ∨
      (1269531 ≤ n ∧ n % 4687500 = 1269531) ∨
      (3613281 ≤ n ∧ n % 4687500 = 3613281) ∨
      (115414845 ≤ n ∧ n % 26632788 = 8883693) ∨
      (102098451 ≤ n ∧ n % 26632788 = 22200087)
  · rcases hq with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
    · exact higher1 n h1
    · exact higher2 n h2
    · exact higher3 n h3
    · exact higher4 n h4
    · exact higher5 n h5
    · exact higher6 n h6
    · exact higher7 n h7
    · exact higher8 n h8
    · exact higher9 n h9
    · exact higher10 n h10
    · exact higher11 n h11
    · exact higher12 n h12
    · exact higher13 n h13
    · exact higher14 n h14
    · exact higher15 n h15
    · exact higher16 n h16
  have hm : n % 18 = 3 ∨ n % 18 = 15 := by
    clear h1 h2 hc ha hq c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
    omega
  rcases hm with hm | hm
  · exact h1 n hn hc hm c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ha hq
  · exact h2 n hn hc hm c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ha hq

end OMA.R_oeis_a389852_R1_H1_R1_H2_R2

