import OMAStatements.S_mo_402548

/-!
# A Noetherian domain with two height-two primes sharing no nonzero prime

The mathematical counterexample is classical: Stephen McAdam,
"A Noetherian Example", Communications in Algebra 4 (1976), 245–247,
doi:10.1080/00927877608822104. See also H. C. Hutchins,
Examples of Commutative Rings, Example 170, pp. 142–143.

We can omit the semilocalization in the presentation in Hutchins. Work over
A = ℚ[[x]] with R = A[y,z]/(xz - y(y+1)). If a nonzero prime ideal lay below
both evaluation kernels, it would contract to a nonzero prime in A[y],
missing x. An irreducible element of this contraction would reduce to a
nonzero polynomial vanishing at both 0 and -1. Weierstrass preparation
and division then produce a nontrivial factorization already in A[y].
-/

/-! ## The ring and its coordinates -/

section
namespace McAdam

noncomputable section


abbrev D := PowerSeries ℚ
abbrev B := Polynomial D
abbrev P := Polynomial B

instance baseCommRing : CommRing B := inferInstance
instance polyCommRing : CommRing P := inferInstance

def red : B →+* Polynomial ℚ :=
  Polynomial.mapRingHom (PowerSeries.constantCoeff : D →+* ℚ)

abbrev X0 : D := PowerSeries.X
def a : B := Polynomial.C X0
def b : B := Polynomial.X * (Polynomial.X + 1)
def rel : Polynomial B := Polynomial.C a * Polynomial.X - Polynomial.C b
def I : Ideal P := Ideal.span {rel}
instance twoSidedI : I.IsTwoSided := inferInstance
abbrev R := P ⧸ I

def ι : B →+* R := (Ideal.Quotient.mk I).comp Polynomial.C

def x : R := ι a
def y : R := ι Polynomial.X
def z : R := Ideal.Quotient.mk I Polynomial.X

theorem relation : x * z = y * (y + 1) := by
  have h : Ideal.Quotient.mk I rel = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton rel))
  unfold rel at h
  rw [map_sub, map_mul, sub_eq_zero] at h
  simpa only [x, y, z, ι, RingHom.comp_apply, b, map_mul, map_add, map_one] using h

end

end McAdam
end

/-! ## Height two from one strict intermediate prime and two equations -/

section
namespace McAdam

theorem heightTwoLower {S : Type*} [CommRing S] [IsDomain S]
    (L P : Ideal S) [L.IsPrime] [P.IsPrime]
    (x z : S) (hx0 : x ≠ 0) (hxL : x ∈ L) (hzL : z ∉ L)
    (hLP : L ≤ P) (hzP : z ∈ P) : 2 ≤ P.height := by
  have hbot : (⊥ : Ideal S) < L := by
    refine lt_of_le_of_ne bot_le ?_
    intro he
    have hx : x ∈ (⊥ : Ideal S) := he.symm ▸ hxL
    exact hx0 (by simpa using hx)
  have hlt : L < P := by
    refine lt_of_le_of_ne hLP ?_
    intro he
    exact hzL (he.symm ▸ hzP)
  have h₁ : (1 : ℕ∞) ≤ L.height := by
    simpa using Ideal.height_add_one_le_of_lt_of_isPrime hbot
  have h₂ : (1 : ℕ∞) + 1 ≤ L.height + 1 := by gcongr
  exact (show (2 : ℕ∞) = 1 + 1 by decide) ▸
    (h₂.trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt))

theorem heightTwoUpper {S : Type*} [CommRing S] [IsNoetherianRing S]
    (P : Ideal S) [P.IsPrime] (x y z u : S)
    (hx : x ∈ P) (hz : z ∈ P) (hu : u ∉ P)
    (hq : x * z = y * u) (hgen : P ≤ Ideal.span ({x, y, z} : Set S)) :
    P.height ≤ 2 := by
  classical
  let s : Finset S := {x, z}
  have hsP : Ideal.span (s : Set S) ≤ P := by
    apply Ideal.span_le.mpr
    intro k hk
    simp [s] at hk
    rcases hk with h | h
    · exact h.symm ▸ hx
    · exact h.symm ▸ hz
  have hmin : P ∈ (Ideal.span (s : Set S)).minimalPrimes := by
    refine ⟨⟨inferInstance, hsP⟩, ?_⟩
    intro J hJ hJP
    have hxJ : x ∈ J :=
      hJ.2 (Ideal.subset_span (by simp [s] : x ∈ (s : Set S)))
    have hzJ : z ∈ J :=
      hJ.2 (Ideal.subset_span (by simp [s] : z ∈ (s : Set S)))
    have hpJ : y * u ∈ J := hq ▸ J.mul_mem_left x hzJ
    have hyJ : y ∈ J := (hJ.1.mem_or_mem hpJ).resolve_right (fun h => hu (hJP h))
    apply hgen.trans
    apply Ideal.span_le.mpr
    intro k hk
    simp at hk
    rcases hk with h | h | h
    · exact h.symm ▸ hxJ
    · exact h.symm ▸ hyJ
    · exact h.symm ▸ hzJ
  have hun : s.card ≤ 2 := by
    exact (Finset.card_insert_le x ({z} : Finset S)).trans_eq (by simp)
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans
    (by exact_mod_cast hun)

theorem heightTwo {S : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    (L P : Ideal S) [L.IsPrime] [P.IsPrime] (x y z u : S)
    (hx0 : x ≠ 0) (hxL : x ∈ L) (hzL : z ∉ L) (hLP : L ≤ P)
    (hzP : z ∈ P) (hu : u ∉ P) (hq : x * z = y * u)
    (hgen : P ≤ Ideal.span ({x, y, z} : Set S)) : P.height = 2 :=
  le_antisymm (heightTwoUpper P x y z u (hLP hxL) hzP hu hq hgen)
    (heightTwoLower L P x z hx0 hxL hzL hLP hzP)

end McAdam
end

/-! ## The two evaluation kernels and their heights -/

section
namespace McAdam

noncomputable section

open Polynomial

def reduceAt (s : D) : B →+* ℚ :=
  (Polynomial.evalRingHom (PowerSeries.constantCoeff s)).comp red

theorem reduceAt_apply (s : D) (f : B) :
    reduceAt s f = PowerSeries.constantCoeff (f.eval s) := by
  exact Polynomial.eval_map_apply (PowerSeries.constantCoeff : D →+* ℚ) s

private theorem reduceAt_a (s : D) : reduceAt s a = 0 := by
  simp [reduceAt_apply, a, X0]

private theorem reduceAt_b (s : D) (hs : s = 0 ∨ s = -1) : reduceAt s b = 0 := by
  rcases hs with rfl | rfl <;> simp [reduceAt_apply, b]

def eps (s : D) (hs : s = 0 ∨ s = -1) : R →+* Polynomial ℚ :=
  Ideal.Quotient.lift I (mapRingHom (reduceAt s)) (by
    have hh : I ≤ RingHom.ker (mapRingHom (reduceAt s)) := by
      apply Ideal.span_le.mpr
      intro f hf
      rw [Set.mem_singleton_iff] at hf
      rw [hf]
      apply RingHom.mem_ker.mpr
      simp [rel, reduceAt_a, reduceAt_b s hs]
    exact fun _ h => RingHom.mem_ker.mp (hh h))

def ev (s : D) (hs : s = 0 ∨ s = -1) : R →+* ℚ :=
  (Polynomial.evalRingHom 0).comp (eps s hs)

theorem eps_mk (s : D) (hs) (f : Polynomial B) :
    eps s hs (Ideal.Quotient.mk I f) = f.map (reduceAt s) := by
  rfl

theorem eps_ι (s : D) (hs) (f : B) :
    eps s hs (ι f) = C (reduceAt s f) := by
  change eps s hs (Ideal.Quotient.mk I (C f)) = _
  rw [eps_mk, map_C]

theorem ev_ι (s : D) (hs) (f : B) :
    ev s hs (ι f) = (red f).eval (PowerSeries.constantCoeff s) := by
  change (eps s hs (ι f)).eval 0 = _
  rw [eps_ι, eval_C]
  rfl

theorem eps_x (s : D) (hs) : eps s hs x = 0 := by
  simp [x, eps_ι, reduceAt_a]

theorem eps_z (s : D) (hs) : eps s hs z = X := by
  rw [z, eps_mk, map_X]

theorem ev_y (s : D) (hs) : ev s hs y = PowerSeries.constantCoeff s := by
  simp [y, ev_ι, red]

theorem ev_z (s : D) (hs) : ev s hs z = 0 := by
  change (eps s hs z).eval 0 = _
  rw [eps_z, eval_X]

theorem ev_mk (s : D) (hs) (f : Polynomial B) :
    ev s hs (Ideal.Quotient.mk I f) = PowerSeries.constantCoeff ((f.eval 0).eval s) := by
  change (eps s hs (Ideal.Quotient.mk I f)).eval 0 = _
  rw [eps_mk, ← reduceAt_apply]
  simpa only [map_zero] using Polynomial.eval_map_apply (reduceAt s) (0 : B) (p := f)

private theorem polynomial_mem {A : Type} [CommRing A] (j : Polynomial A →+* R)
    (J : Ideal R) (s : A) (p : Polynomial A)
    (hs : j (X - C s) ∈ J) (hp : j (C (p.eval s)) ∈ J) : j p ∈ J := by
  have h := J.mem_of_dvd
    (map_dvd j (Polynomial.X_sub_C_dvd_sub_C_eval (a := s) (p := p))) hs
  rw [map_sub] at h
  simpa only [sub_add_cancel] using J.add_mem h hp

private theorem ker_generated (s : D) (hs) :
    RingHom.ker (ev s hs) ≤ Ideal.span ({x, y - ι (C s), z} : Set R) := by
  let J := Ideal.span ({x, y - ι (C s), z} : Set R)
  have hx : x ∈ J := Ideal.subset_span (by simp)
  have hy : y - ι (C s) ∈ J := Ideal.subset_span (by simp)
  have hz : z ∈ J := Ideal.subset_span (by simp)
  intro r hr
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [RingHom.mem_ker, ev_mk] at hr
  apply polynomial_mem (Ideal.Quotient.mk I) J 0 f
  · simpa only [map_zero, sub_zero, z] using hz
  change ι (f.eval 0) ∈ J
  apply polynomial_mem ι J s (f.eval 0)
  · rw [map_sub]
    exact hy
  have hh : X0 ∣ (f.eval 0).eval s := PowerSeries.X_dvd_iff.mpr hr
  exact J.mem_of_dvd (map_dvd ι (map_dvd C hh)) hx

def P₀ := RingHom.ker (ev 0 (Or.inl rfl))
def P₁ := RingHom.ker (ev (-1) (Or.inr rfl))

theorem eps_le_ev (s : D) (hs) : RingHom.ker (eps s hs) ≤ RingHom.ker (ev s hs) := by
  intro r h
  rw [RingHom.mem_ker] at h ⊢
  simp [ev, h]

theorem height_P₀ [IsDomain R] [IsNoetherianRing R] (hx : x ≠ 0) : P₀.height = 2 := by
  unfold P₀
  let hs : (0 : D) = 0 ∨ (0 : D) = -1 := Or.inl rfl
  have hL := RingHom.ker_isPrime (eps 0 hs)
  have hP := RingHom.ker_isPrime (ev 0 hs)
  apply heightTwo (RingHom.ker (eps 0 hs)) _ x y z (y+1) hx
  · exact RingHom.mem_ker.mpr (eps_x _ _)
  · simp [RingHom.mem_ker, eps_z]
  · exact eps_le_ev _ _
  · exact RingHom.mem_ker.mpr (ev_z _ _)
  · simp [RingHom.mem_ker, ev_y]
  · exact relation
  · simpa only [map_zero, sub_zero] using ker_generated 0 hs

theorem height_P₁ [IsDomain R] [IsNoetherianRing R] (hx : x ≠ 0) : P₁.height = 2 := by
  unfold P₁
  let hs : (-1 : D) = 0 ∨ (-1 : D) = -1 := Or.inr rfl
  have hL := RingHom.ker_isPrime (eps (-1) hs)
  have hP := RingHom.ker_isPrime (ev (-1) hs)
  apply heightTwo (RingHom.ker (eps (-1) hs)) _ x (y+1) z y hx
  · exact RingHom.mem_ker.mpr (eps_x _ _)
  · simp [RingHom.mem_ker, eps_z]
  · exact eps_le_ev _ _
  · exact RingHom.mem_ker.mpr (ev_z _ _)
  · simp [RingHom.mem_ker, ev_y]
  · rw [relation, mul_comm y]
  · simpa only [map_neg, map_one, sub_neg_eq_add] using ker_generated (-1) hs

end
end McAdam
end

/-! ## The domain property and clearing powers of x -/

section
open Polynomial

namespace McAdam

noncomputable section

theorem a_prime : Prime a := by
  exact Polynomial.prime_C_iff.mpr PowerSeries.X_prime

theorem red_a : red a = 0 := by
  simp [red, a]

theorem red_b : red b = (Polynomial.X : Polynomial ℚ) * (Polynomial.X + 1) := by
  simp [red, b]

theorem a_not_dvd_b : ¬ a ∣ b := by
  intro h
  have h₀ : red b = 0 := by
    simpa only [red_a, zero_dvd_iff] using map_dvd red h
  rw [red_b] at h₀
  exact (mul_ne_zero Polynomial.X_ne_zero (by
    simpa only [Polynomial.C_1] using (Polynomial.X_add_C_ne_zero (1 : ℚ)))) h₀

theorem rel_irreducible : Irreducible rel := by
  rw [rel, sub_eq_add_neg, ← map_neg]
  apply Polynomial.irreducible_C_mul_X_add_C a_prime.ne_zero
  intro d hd₁ hd₂
  obtain ⟨e, he⟩ := hd₁
  rcases a_prime.irreducible.isUnit_or_isUnit he with hu | hu
  · exact hu
  · have h : a ∣ d := by
      rw [he]
      exact hu.mul_right_dvd.mpr (dvd_refl d)
    exact False.elim (a_not_dvd_b (h.trans (dvd_neg.mp hd₂)))

theorem rel_natDegree : rel.natDegree = 1 := by
  rw [rel, sub_eq_add_neg, ← map_neg]
  exact Polynomial.natDegree_linear a_prime.ne_zero

instance primeI : I.IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp rel_irreducible)

instance domainR : IsDomain R :=
  (Ideal.Quotient.isDomain_iff_prime I).mpr primeI

instance noetherianR : IsNoetherianRing R :=
  isNoetherianRing_of_surjective _ _ (Ideal.Quotient.mk I) (Ideal.Quotient.mk_surjective (I := I))

theorem ι_injective : Function.Injective ι := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  rw [RingHom.ker_eq_bot_iff_eq_zero]
  intro r hr
  have hm : Polynomial.C r ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hr
  have hd : rel ∣ Polynomial.C r := Ideal.mem_span_singleton.mp hm
  by_contra hn
  have h := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr hn)
  simp [rel_natDegree] at h

theorem x_ne_zero : x ≠ 0 := fun h => a_prime.ne_zero (ι_injective (h.trans (map_zero ι).symm))

theorem xz_eq : x * z = ι b := by simpa [b,y] using relation

theorem clear_denom (r : R) : ∃ k : ℕ, ∃ c : B, x ^ k * r = ι c := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) r
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨i,a,ha⟩ := hp
    obtain ⟨j,b,hb⟩ := hq
    refine ⟨i+j, McAdam.a ^ j * a + McAdam.a ^ i * b, ?_⟩
    rw [map_add, mul_add]
    calc
      _ = x^j * (x^i * Ideal.Quotient.mk I p) +
          x^i * (x^j * Ideal.Quotient.mk I q) := by rw [pow_add]; ring
      _ = _ := by rw [ha,hb]; simp [x]
  | monomial n c =>
    refine ⟨n,c * b^n,?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    change x^n * (ι c * z^n) = _
    rw [show x^n * (ι c * z^n) = ι c * (x*z)^n by rw [mul_pow]; ring, xz_eq]
    simp

theorem comap_ne_bot (T : Ideal R) (hT : T ≠ ⊥) : T.comap ι ≠ ⊥ := by
  intro hz
  have ht : ∃ r ∈ T, r ≠ 0 := by
    by_contra! h
    exact hT (le_antisymm (fun r hr => Ideal.mem_bot.mpr (h _ hr)) bot_le)
  obtain ⟨r,hr,hr₀⟩ := ht
  obtain ⟨k,c,hc⟩ := clear_denom r
  have hmem : c ∈ T.comap ι := by
    change ι c ∈ T
    rw [← hc]
    exact T.mul_mem_left _ hr
  rw [hz] at hmem
  have hcz := Ideal.mem_bot.mp hmem
  rw [hcz,map_zero] at hc
  exact (mul_ne_zero (pow_ne_zero _ x_ne_zero) hr₀) hc


end
end McAdam
end

/-! ## Weierstrass preparation and the obstruction in the base ring -/

section
namespace McAdam

open scoped Polynomial
open Polynomial

local instance : IsAdicComplete (IsLocalRing.maximalIdeal D) D := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

private theorem red_distinguished {g : B}
    (hg : g.IsDistinguishedAt (IsLocalRing.maximalIdeal D)) :
    red g = Polynomial.X ^ g.natDegree := by
  ext i
  rcases lt_trichotomy i g.natDegree with hl | he | hh
  · have hc : PowerSeries.constantCoeff (g.coeff i) = 0 := by
      rw [← RingHom.mem_ker, PowerSeries.ker_coeff_eq_max_ideal]
      exact hg.mem hl
    simpa [red, Polynomial.coeff_X_pow, ne_of_lt hl] using hc
  · subst i
    simp [red, Polynomial.coeff_X_pow, hg.monic]
  · simp [red, Polynomial.coeff_X_pow, ne_of_gt hh, Polynomial.coeff_eq_zero_of_natDegree_lt hh]

theorem reducible_vanishing (f : B) (hn : red f ≠ 0)
    (h0 : (red f).eval 0 = 0) (h1 : (red f).eval (-1) = 0) :
    ¬ Irreducible f := by
  classical
  have hf0 : PowerSeries.constantCoeff (f.coeff 0) = 0 := by
    rw [← coeff_zero_eq_eval_zero] at h0
    simpa [red] using h0
  have hseries : (f : PowerSeries D).map (IsLocalRing.residue D) ≠ 0 := by
    intro he
    apply hn
    ext i
    have hc := congrArg (PowerSeries.coeff i) he
    have hc' : f.coeff i ∈ IsLocalRing.maximalIdeal D := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [PowerSeries.coeff_map, Polynomial.coeff_coe, map_zero] at hc
      exact hc
    rw [← PowerSeries.ker_coeff_eq_max_ideal, RingHom.mem_ker] at hc'
    simpa [red] using hc'
  obtain ⟨g, h, H⟩ :=
    PowerSeries.exists_isWeierstrassFactorization hseries
  have hd : g ∣ f := by
    have ho : g.degree = ((g : PowerSeries D).map
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal D))).order.toNat := by
      convert!
        H.isDistinguishedAt.degree_eq_coe_lift_order_map g 1
          (by rw [PowerSeries.constantCoeff_one, ← Ideal.ne_top_iff_one]; exact Ideal.IsMaximal.ne_top inferInstance)
          (by simp)
      exact (ENat.lift_eq_toNat_of_lt_top _).symm
    let r := f %ₘ g
    let q := f /ₘ g
    have hr : r.degree < ((g : PowerSeries D).map
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal D))).order.toNat :=
      (Polynomial.degree_modByMonic_lt f H.isDistinguishedAt.monic).trans_eq ho
    have hz : (0 : B).degree < ((g : PowerSeries D).map
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal D))).order.toNat :=
      lt_of_le_of_lt (by rw [Polynomial.degree_zero]; exact bot_le) hr
    have he : (g : PowerSeries D) * (q : PowerSeries D) + (r : PowerSeries D) =
        (g : PowerSeries D) * h + ((0 : B) : PowerSeries D) := by
      rw [Polynomial.coe_zero, add_zero, ← H.eq_mul, ← Polynomial.coe_mul, ← Polynomial.coe_add]
      apply congrArg (fun p : B => (p : PowerSeries D))
      exact (add_comm _ _).trans (Polynomial.modByMonic_add_div f g)
    have hrem := (H.isDistinguishedAt.isWeierstrassDivisorAt'.eq_of_mul_add_eq_mul_add
      hr hz he).2
    exact (Polynomial.modByMonic_eq_zero_iff_dvd H.isDistinguishedAt.monic).mp hrem
  intro hirr
  obtain ⟨v, hv⟩ := hd
  have hg_nu : ¬ IsUnit g := by
    intro hu
    have hu' : IsUnit (f : PowerSeries D) := by
      rw [H.eq_mul]
      exact (hu.map Polynomial.coeToPowerSeries.ringHom).mul H.isUnit
    have hu0 := (PowerSeries.isUnit_iff_constantCoeff.mp hu').map
      (PowerSeries.constantCoeff : D →+* ℚ)
    rw [Polynomial.constantCoeff_coe, hf0] at hu0
    exact not_isUnit_zero hu0
  have hvu : IsUnit v := (hirr.isUnit_or_isUnit hv).resolve_left hg_nu
  have hev : IsUnit ((red v).eval (-1)) :=
    (hvu.map red).map (Polynomial.evalRingHom (-1 : ℚ))
  rw [hv, map_mul, eval_mul, red_distinguished H.isDistinguishedAt] at h1
  have hp : ((Polynomial.X : Polynomial ℚ) ^ g.natDegree).eval (-1) ≠ 0 := by simp
  exact hev.ne_zero ((mul_eq_zero.mp h1).resolve_left hp)

theorem noCommonBase (T : Ideal B) (hT : T.IsPrime) (hn : T ≠ ⊥)
    (hx : Polynomial.C (PowerSeries.X : D) ∉ T)
    (h0 : ∀ f ∈ T, (red f).eval 0 = 0)
    (h1 : ∀ f ∈ T, (red f).eval (-1) = 0) : False := by
  classical
  have : T.IsPrime := hT
  obtain ⟨f, hf, hf0⟩ : ∃ f ∈ T, f ≠ 0 := by
    by_contra! hc
    apply hn
    exact le_antisymm (fun x hx' => Ideal.mem_bot.mpr (hc x hx')) bot_le
  obtain ⟨g, hg, hgt⟩ : ∃ g ∈ T, Irreducible g := by
    refine (UniqueFactorizationMonoid.induction_on_prime
      (P := fun x : B => x ∈ T → x ≠ 0 → ∃ p ∈ T, Irreducible p) f ?_ ?_ ?_) hf hf0
    · intro _ h
      exact (h rfl).elim
    · intro x hu hx' _
      exact (hT.ne_top (Ideal.eq_top_of_isUnit_mem T hx' hu)).elim
    · intro x p hx0 hp ih hpxt _
      rcases hT.mem_or_mem hpxt with hpT | hxT
      · exact ⟨p, hpT, hp.irreducible⟩
      · exact ih hxT hx0
  have hne : red g ≠ 0 := by
    intro he
    apply hx
    have hd : Polynomial.C (PowerSeries.X : D) ∣ g := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      rw [PowerSeries.X_dvd_iff]
      have hc := congrArg (fun f : Polynomial ℚ => f.coeff i) he
      simpa [red] using hc
    obtain ⟨u, hu⟩ := hd
    have hw : ¬ IsUnit (Polynomial.C (PowerSeries.X : D) : B) := by
      rw [Polynomial.isUnit_C, PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
      exact not_isUnit_zero
    have hu' := (hgt.isUnit_or_isUnit hu).resolve_left hw
    have hg' : Polynomial.C (PowerSeries.X : D) * u ∈ T := hu ▸ hg
    exact (hT.mem_or_mem hg').resolve_right
      (fun hmem => hT.ne_top (Ideal.eq_top_of_isUnit_mem T hmem hu'))
  exact reducible_vanishing g hne (h0 g hg) (h1 g hg) hgt

end McAdam
end

/-! ## No common nonzero prime -/

section
namespace McAdam

theorem noCommonPrime (T : Ideal R) (hp : T.IsPrime) (hn : T ≠ ⊥) (hs : T ≤ P₀ ⊓ P₁) :
    False := by
  have hx : x ∉ T := by
    intro h
    have he : y * (y + 1) ∈ T := relation ▸ T.mul_mem_right z h
    rcases hp.mem_or_mem he with hy | hy
    · have hh : ev (-1) (Or.inr rfl) y = 0 := RingHom.mem_ker.mp (hs hy).2
      simp [ev_y] at hh
    · have hh : ev 0 (Or.inl rfl) (y+1) = 0 := RingHom.mem_ker.mp (hs hy).1
      simp [ev_y] at hh
  apply noCommonBase (T.comap ι) (hp.comap ι) (comap_ne_bot T hn) hx
  · intro f hf
    have hh : ev 0 (Or.inl rfl) (ι f) = 0 := RingHom.mem_ker.mp (hs hf).1
    simpa [ev_ι] using hh
  · intro f hf
    have hh : ev (-1) (Or.inr rfl) (ι f) = 0 := RingHom.mem_ker.mp (hs hf).2
    simpa [ev_ι] using hh

theorem refute :
    ¬ (∀ (S : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S] (P Q : Ideal S),
      P.IsPrime → Q.IsPrime → P.height = 2 → Q.height = 2 →
        ∃ T : Ideal S, T.IsPrime ∧ T ≠ ⊥ ∧ T ≤ P ⊓ Q) := by
  intro h
  obtain ⟨T, hp, hn, hs⟩ := h R P₀ P₁
    (RingHom.ker_isPrime (ev 0 (Or.inl rfl)))
    (RingHom.ker_isPrime (ev (-1) (Or.inr rfl)))
    (height_P₀ x_ne_zero) (height_P₁ x_ne_zero)
  exact noCommonPrime T hp hn hs


end McAdam
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402548.main) :=
  McAdam.refute
