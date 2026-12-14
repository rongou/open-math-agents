import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R1

namespace TwistCore

theorem decompose (A B : ℤ) (hΔ : 4*A^3+27*B^2 ≠ 0)
    (hred : ∀ p : ℕ, p.Prime → ¬ ((p^4 : ℤ) ∣ A ∧ (p^6 : ℤ) ∣ B)) :
    ∃ (d : ℕ) (a b : ℤ), 0 < d ∧ Squarefree d ∧ A=(d:ℤ)^2*a ∧ B=(d:ℤ)^3*b ∧
      (∀ p : ℕ, p.Prime → ¬ ((p^2 : ℤ) ∣ a ∧ (p^3 : ℤ) ∣ b)) := by
  let P (n : ℕ) : Prop := ((n : ℤ)^2 ∣ A) ∧ ((n : ℤ)^3 ∣ B)
  classical
  have hnz : A ≠ 0 ∨ B ≠ 0 := by
    by_cases hA : A = 0
    · right
      intro hB
      exact hΔ (by simp [hA, hB])
    · exact Or.inl hA
  let N := A.natAbs + B.natAbs + 1
  have hbound (n : ℕ) (hn : P n) : n ≤ N := by
    rcases hn with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rcases hnz with hA | hB
    · have hdiv : (n : ℤ) ∣ A := ⟨(n : ℤ)*a, by rw [ha]; ring⟩
      have hle : n ≤ A.natAbs := by simpa using Int.natAbs_le_of_dvd_ne_zero hdiv hA
      dsimp [N]
      omega
    · have hdiv : (n : ℤ) ∣ B := ⟨(n : ℤ)^2*b, by rw [hb]; ring⟩
      have hle : n ≤ B.natAbs := by simpa using Int.natAbs_le_of_dvd_ne_zero hdiv hB
      dsimp [N]
      omega
  have h1 : P 1 := by simp [P]
  have h1N : 1 ≤ N := by dsimp [N]; omega
  let d := Nat.findGreatest P N
  have hd : 0 < d := Nat.findGreatest_pos.mpr ⟨1, by decide, h1N, h1⟩
  have hdP : P d := Nat.findGreatest_spec h1N h1
  have hmax (n : ℕ) (hn : P n) : n ≤ d := Nat.le_findGreatest (hbound n hn) hn
  rcases hdP with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  refine ⟨d, a, b, hd, ?_, ha, hb, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpdiv
    obtain ⟨c, hc⟩ := hpdiv
    have hc' : (d : ℤ) = (p : ℤ)*(p : ℤ)*(c : ℤ) := by exact_mod_cast hc
    apply hred p hp
    exact ⟨⟨(c : ℤ)^2*a, by rw [ha, hc']; ring⟩,
      ⟨(c : ℤ)^3*b, by rw [hb, hc']; ring⟩⟩
  · intro p hp h
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := h
    have hdp : P (d*p) := by
      refine ⟨⟨a', ?_⟩, ⟨b', ?_⟩⟩
      · rw [ha, ha', Nat.cast_mul]
        ring
      · rw [hb, hb', Nat.cast_mul]
        ring
    exact (not_lt_of_ge (hmax (d*p) hdp)) (by
      simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hd)

end TwistCore

namespace TwistUnique

private theorem cancel_scale {g u v : ℕ} (hg : g ≠ 0) (k : ℕ) {a x : ℤ}
    (h : ((g*u : ℕ) : ℤ)^k*a = ((g*v : ℕ) : ℤ)^k*x) :
    (u : ℤ)^k*a = (v : ℤ)^k*x := by
  simp only [Nat.cast_mul, mul_pow, mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hg)) h

private theorem scale_eq_one {u v : ℕ} (hcop : Nat.Coprime u v)
    {a b x y : ℤ}
    (hprim : ∀ p : ℕ, p.Prime → ¬ ((p^2 : ℤ) ∣ x ∧ (p^3 : ℤ) ∣ y))
    (hA : (u : ℤ)^2*a = (v : ℤ)^2*x) (hB : (u : ℤ)^3*b = (v : ℤ)^3*y) :
    u = 1 := by
  by_contra hu
  obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu
  have hpu' : (p : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr hpu
  have hdvd (k : ℕ) (r s : ℤ) (h : (u : ℤ)^k*r = (v : ℤ)^k*s) :
      (p : ℤ)^k ∣ s := by
    have huv : (u : ℤ)^k ∣ s := by
      apply (hcop.isCoprime.pow (m := k) (n := k)).dvd_of_dvd_mul_left
      exact ⟨r, h.symm⟩
    exact (pow_dvd_pow_of_dvd hpu' k).trans huv
  exact hprim p hp ⟨hdvd 2 a x hA, hdvd 3 b y hB⟩

theorem raw (d e : ℕ) (hd : 0 < d) (he : 0 < e) (a b x y : ℤ)
    (ha : ∀ p : ℕ, p.Prime → ¬ ((p^2 : ℤ) ∣ a ∧ (p^3 : ℤ) ∣ b))
    (hx : ∀ p : ℕ, p.Prime → ¬ ((p^2 : ℤ) ∣ x ∧ (p^3 : ℤ) ∣ y))
    (hA : (d:ℤ)^2*a=(e:ℤ)^2*x) (hB : (d:ℤ)^3*b=(e:ℤ)^3*y) :
    d=e ∧ a=x ∧ b=y := by
  let g := Nat.gcd d e
  let u := d / g
  let v := e / g
  have hg : g ≠ 0 := Nat.gcd_ne_zero_left (Nat.ne_of_gt hd)
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hg)
  have hdu : g*u = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have hev : g*v = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hA' : (u : ℤ)^2*a = (v : ℤ)^2*x :=
    cancel_scale hg 2 (by rw [hdu, hev]; exact hA)
  have hB' : (u : ℤ)^3*b = (v : ℤ)^3*y :=
    cancel_scale hg 3 (by rw [hdu, hev]; exact hB)
  have hu := scale_eq_one hcop hx hA' hB'
  have hv := scale_eq_one hcop.symm ha hA'.symm hB'.symm
  have hde : d = e := by rw [← hdu, ← hev, hu, hv]
  rw [hde] at hA hB
  have he' : (e : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt he)
  exact ⟨hde, mul_left_cancel₀ (pow_ne_zero 2 he') hA,
    mul_left_cancel₀ (pow_ne_zero 3 he') hB⟩

end TwistUnique

namespace TwistBack

private theorem pow_dvd_of_twist_nat {d p a n : ℕ} (hs : Squarefree d) (hp : p.Prime)
    (h : p ^ (n + n) ∣ d ^ n * a) : p ^ n ∣ a := by
  by_cases hd : p ∣ d
  · obtain ⟨k, rfl⟩ := hd
    have hk : ¬ p ∣ k := by
      intro hpk
      apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
      exact Nat.mul_dvd_mul_left p hpk
    rw [pow_add, mul_pow, mul_assoc] at h
    have h' := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos n) h
    exact (Nat.Coprime.pow n n (hp.coprime_iff_not_dvd.mpr hk)).dvd_of_dvd_mul_left h'
  · have h' : p ^ n ∣ d ^ n * a := (pow_dvd_pow p (Nat.le_add_right n n)).trans h
    exact (Nat.Coprime.pow n n (hp.coprime_iff_not_dvd.mpr hd)).dvd_of_dvd_mul_left h'

private theorem pow_dvd_of_twist {d p n : ℕ} {a : ℤ} (hs : Squarefree d) (hp : p.Prime)
    (h : (p : ℤ) ^ (n + n) ∣ (d : ℤ) ^ n * a) : (p : ℤ) ^ n ∣ a := by
  apply Int.natAbs_dvd_natAbs.mp
  simp only [Int.natAbs_pow, Int.natAbs_natCast]
  apply pow_dvd_of_twist_nat hs hp
  simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
    Int.natAbs_dvd_natAbs.mpr h

theorem reduced (d : ℕ) (hs : Squarefree d) (a b : ℤ)
    (prim : ∀ p : ℕ, p.Prime → ¬ ((p ^ 2 : ℤ) ∣ a ∧ (p ^ 3 : ℤ) ∣ b)) :
    ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ (d : ℤ) ^ 2 * a ∧ (p ^ 6 : ℤ) ∣ (d : ℤ) ^ 3 * b) := by
  rintro p hp ⟨ha, hb⟩
  exact prim p hp ⟨pow_dvd_of_twist hs hp ha, pow_dvd_of_twist hs hp hb⟩

end TwistBack

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R1_H1_R1
open EllipticCurveRank

private theorem eq_of_coeff{E F : RatEllipticCurve} (ha : E.A=F.A) (hb : E.B=F.B) : E=F := by
  cases E
  cases F
  cases ha
  cases hb
  rfl

/-- Every reduced model has a unique primitive base and positive squarefree twisting parameter.
Conversely every such pair defines a unique reduced model. -/
theorem canonical_coefficients :
  let Primitive := fun F : RatEllipticCurve => (∀ p : ℕ, p.Prime → ¬ ((p^2 : ℤ) ∣ F.A ∧ (p^3 : ℤ) ∣ F.B))
  let LiesOver := fun (E F : RatEllipticCurve) (d : ℕ) =>
    E.A = (d:ℤ)^2*F.A ∧ E.B = (d:ℤ)^3*F.B
  (∀ E : RatEllipticCurve, ∃! z : RatEllipticCurve × ℕ,
    Primitive z.1 ∧ 0 < z.2 ∧ Squarefree z.2 ∧ LiesOver E z.1 z.2) ∧
  ∀ F : RatEllipticCurve, Primitive F → ∀ d : ℕ, 0 < d → Squarefree d →
    ∃! E : RatEllipticCurve, LiesOver E F d := by
  constructor
  · intro E
    obtain ⟨d,a,b,hd,hs,hA,hB,hp⟩ := TwistCore.decompose E.A E.B E.Δ_ne_zero E.reduced
    let F : RatEllipticCurve :=
      { A := a, B := b
        reduced := by
          intro p pr both
          exact hp p pr ⟨(pow_dvd_pow (p:ℤ) (by decide : 2 ≤ 4)).trans both.1,
            (pow_dvd_pow (p:ℤ) (by decide : 3 ≤ 6)).trans both.2⟩
        Δ_ne_zero := by
          intro hz
          apply E.Δ_ne_zero
          rw [hA,hB]
          calc
            _ = (d:ℤ)^6 * (4*a^3 + 27*b^2) := by ring
            _ = 0 := by rw [hz,mul_zero] }
    refine ⟨(F,d), ⟨hp,hd,hs,hA,hB⟩, ?_⟩
    rintro ⟨G,e⟩ ⟨hG,he,_,heA,heB⟩
    obtain ⟨hz,hx,hy⟩ := TwistUnique.raw e d he hd G.A G.B a b hG hp
      (heA.symm.trans hA) (heB.symm.trans hB)
    exact Prod.ext (eq_of_coeff hx hy) hz
  · intro F primitive d hd hs
    let E : RatEllipticCurve :=
      { A := (d:ℤ)^2*F.A, B := (d:ℤ)^3*F.B
        reduced := TwistBack.reduced d hs F.A F.B primitive
        Δ_ne_zero := by
          have hpos : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
          convert mul_ne_zero (pow_ne_zero 6 hpos) F.Δ_ne_zero using 1
          ring }
    exact ⟨E, ⟨rfl,rfl⟩, fun G hG => eq_of_coeff hG.1 hG.2⟩

/-- Only finitely many primitive bases admit a twist of rank at least 22. -/
def H1 : Prop :=
  {F : RatEllipticCurve | (∀ p : ℕ, p.Prime → ¬ ((p^2 : ℤ) ∣ F.A ∧ (p^3 : ℤ) ∣ F.B)) ∧ ∃ d : ℕ, 0 < d ∧ Squarefree d ∧ ∃ E : RatEllipticCurve, E.A = (d:ℤ)^2*F.A ∧ E.B = (d:ℤ)^3*F.B ∧ 21 < E.rank}.Finite

/-- On any single primitive base, only finitely many positive squarefree twisting
parameters yield a curve of rank at least 22. -/
def H2 : Prop := ∀ F : RatEllipticCurve, (∀ p : ℕ, p.Prime → ¬ ((p^2 : ℤ) ∣ F.A ∧ (p^3 : ℤ) ∣ F.B)) →
  {d : ℕ | 0 < d ∧ Squarefree d ∧ ∃ E : RatEllipticCurve, E.A = (d:ℤ)^2*F.A ∧ E.B = (d:ℤ)^3*F.B ∧ 21 < E.rank}.Finite

theorem height_of_twist_coefficients (E F : RatEllipticCurve) (d : ℕ)
    (hA : E.A = (d:ℤ)^2*F.A) (hB : E.B = (d:ℤ)^3*F.B) :
    E.naiveHeight = d^6*F.naiveHeight := by
  simp only [RatEllipticCurve.naiveHeight, hA, hB, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_natCast, mul_pow, ← pow_mul, ← Nat.mul_max_mul_left]
  congr 1 <;> ring

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R1.H1 := by
  intro bases fibers
  let T (F : RatEllipticCurve) : Set ℕ := {d | 0 < d ∧ Squarefree d ∧ ∃ E : RatEllipticCurve, E.A = (d:ℤ)^2*F.A ∧ E.B = (d:ℤ)^3*F.B ∧ 21 < E.rank}
  let S : Set RatEllipticCurve := {F | (∀ p : ℕ, p.Prime → ¬ ((p^2 : ℤ) ∣ F.A ∧ (p^3 : ℤ) ∣ F.B)) ∧ ∃ d, d ∈ T F}
  let heights (F : RatEllipticCurve) := (fun d : ℕ => d^6*F.naiveHeight) '' T F
  have hfin : (⋃ F ∈ S, heights F).Finite :=
    (show S.Finite from bases).biUnion (fun F hF => (fibers F hF.1).image _)
  obtain ⟨M,hM⟩ := hfin.bddAbove
  refine ⟨M, ?_⟩
  intro E high
  obtain ⟨⟨F,d⟩,⟨hp,hd,hs,hA,hB⟩,_⟩ := canonical_coefficients.1 E
  have hmem : d ∈ T F := ⟨hd,hs,E,hA,hB,high⟩
  rw [height_of_twist_coefficients E F d hA hB]
  exact hM (Set.mem_iUnion₂.mpr ⟨F, ⟨hp,d,hmem⟩, d, hmem, rfl⟩)

end OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R1_H1_R1

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R1_H1_R1
open EllipticCurveRank

private theorem bounded_models (N : ℕ) : {F : RatEllipticCurve | F.naiveHeight ≤ N}.Finite := by
  let box := Set.Icc (-(N:ℤ)) N
  have hbox : box.Finite := Set.finite_Icc _ _
  let coeff (F : RatEllipticCurve) := (F.A,F.B)
  have injective : Function.Injective coeff := by
    rintro ⟨a,b,_,_⟩ ⟨x,y,_,_⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,b) = (x,y) from h)
    rfl
  apply Set.Finite.of_finite_image (f := coeff) _ injective.injOn
  apply (hbox.prod hbox).subset
  rintro _ ⟨F,hF,rfl⟩
  change max (4*F.A.natAbs^3) (27*F.B.natAbs^2) ≤ N at hF
  have ⟨a,b⟩ := max_le_iff.mp hF
  have bound (x : ℤ) (h : x.natAbs ≤ N) : x ∈ box := by
    change -(N:ℤ) ≤ x ∧ x ≤ (N:ℤ)
    omega
  exact ⟨bound F.A (by have := Nat.le_self_pow (by decide : 3 ≠ 0) F.A.natAbs; omega),
    bound F.B (by have := Nat.le_self_pow (by decide : 2 ≠ 0) F.B.natAbs; omega)⟩

private theorem height_pos (F : RatEllipticCurve) : 0 < F.naiveHeight := by
  by_contra! hz
  change max (4*F.A.natAbs^3) (27*F.B.natAbs^2) ≤ 0 at hz
  obtain ⟨ha,hb⟩ := max_le_iff.mp hz
  have hA : F.A = 0 := by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) F.A.natAbs
    omega
  have hB : F.B = 0 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) F.B.natAbs
    omega
  exact F.Δ_ne_zero (by rw [hA,hB]; decide)

theorem height_bound_iff_finite_twist_families : OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R1.H1 ↔ H1 ∧ H2 := by
  refine ⟨?_, fun ⟨bases, fibers⟩ => main bases fibers⟩
  rintro ⟨M,hM⟩
  constructor
  · apply (bounded_models M).subset
    rintro F ⟨_,d,hd,_,E,hA,hB,high⟩
    have h := hM E high
    rw [height_of_twist_coefficients E F d hA hB] at h
    exact (Nat.le_mul_of_pos_left _ (pow_pos hd 6)).trans h
  · intro F _
    apply (Set.finite_Iic M).subset
    rintro d ⟨_,_,E,hA,hB,high⟩
    have h := hM E high
    rw [height_of_twist_coefficients E F d hA hB] at h
    exact (Nat.le_self_pow (by decide : 6 ≠ 0) d).trans
      ((Nat.le_mul_of_pos_right _ (height_pos F)).trans h)

end OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R1_H1_R1
