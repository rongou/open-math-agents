import OMAReductions.R_oeis_a268112_R1_H2_R1
import Mathlib

/-!
OEIS A268112, Wolstenholme index. Credit: @Deldor14.
Parent reduction by @samuelmichelich. Statement by @JeremyDevs.
Reflection gives 2 p H^{(2)} + 4 H = p^3 sum 1/(i(p-i))^2.
Doubling the index multiplies the last sum by 16 modulo p without
changing it, so it vanishes modulo p for p >= 11.
The two primes in H1 are the Wolstenholme primes in the search
of Booker et al., https://arxiv.org/abs/2101.11157 .
The valuation bridge is adapted from the Deldor14 A330718 supplement:
https://github.com/Deldor14/open-math-agents/commit/fb0f6c4a0eaafb8b33e16c7c95e40fb9f976507f
-/
namespace OMA.R_oeis_a268112_R1_H2_R1_H2_R1
open Finset OMA.S_oeis_a268112

/-- Two explicit nonzero cubic digits at the known exceptional primes. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p = 16843 ∨ p = 2124679) →
    (p:ℤ)^4 ∣ (H (p-1) - (if p = 16843 then 10083 else 812187) * (p:ℚ)^3).num

/-- The lower-precision second harmonic test away from these two primes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → p ≠ 16843 → p ≠ 2124679 →
    ¬ (p:ℤ)^3 ∣ (∑ i ∈ Icc 1 (p-1), ((i:ℚ)^2)⁻¹).num

theorem scale_test {p e k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ℚ) :
    (p : ℤ)^k ∣ x.num ↔
      (p : ℚ)^e * x = 0 ∨ (e:ℤ)+k ≤ padicValRat p ((p : ℚ)^e*x) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · simp [hx]
  have hn : x.num ≠ 0 := by
    intro he
    apply hx
    simpa [he] using (Rat.num_div_den x).symm
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz : (p:ℚ)^e*x ≠ 0 := mul_ne_zero (pow_ne_zero _ hpq) hx
  rw [or_iff_right hz, padicValRat.mul (pow_ne_zero _ hpq) hx,
    padicValRat.pow, padicValRat.self hp.one_lt, mul_one, padicValRat_def p x]
  constructor
  · intro hd
    have hnum := ((padicValInt_dvd_iff (p:=p) k x.num).mp hd).resolve_left hn
    have hn1 : (p : ℤ) ∣ x.num := (dvd_pow_self _ hk.ne').trans hd
    have hden : ¬ p ∣ x.den := by
      intro hq
      have ha : p ∣ x.num.natAbs := by
        obtain ⟨z,he⟩ := hn1
        rw [he, Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_right p _
      exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd ha hq)
    rw [padicValNat.eq_zero_of_not_dvd hden]
    omega
  · intro h
    exact (padicValInt_dvd_iff (p:=p) k x.num).mpr (Or.inr (by omega))


theorem test {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ℚ) :
    (p:ℤ)^k ∣ x.num ↔ x=0 ∨ (k:ℤ) ≤ padicValRat p x := by
  simpa using scale_test (e:=0) hp hk x

theorem add_bound {p : ℕ} [Fact p.Prime] {a : ℤ} {x y : ℚ}
    (h : x=0 ∨ a ≤ padicValRat p x) (g : y=0 ∨ a ≤ padicValRat p y) :
    x+y=0 ∨ a ≤ padicValRat p (x+y) := by
  rcases h with rfl|hx
  · simpa using g
  rcases g with rfl|hy
  · exact Or.inr (by simpa using hx)
  by_cases z : x+y=0
  · exact Or.inl z
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add z))

theorem cancel_nat {p d : ℕ} [Fact p.Prime] (nd : ¬p ∣ d) {x : ℚ} {e : ℤ}
    (h : (d:ℚ)*x=0 ∨ e ≤ padicValRat p ((d:ℚ)*x)) :
    x=0 ∨ e ≤ padicValRat p x := by
  by_cases z : x=0
  · exact Or.inl z
  have dn : (d:ℚ)≠0 := by exact_mod_cast (show d≠0 from fun eq => nd (by rw [eq];simp))
  have v := h.resolve_left (mul_ne_zero dn z)
  rw [padicValRat.mul dn z,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nd] at v
  exact Or.inr (by simpa using v)

theorem residue_bound {p d : ℕ} (hp : p.Prime) (nd : ¬p ∣ d) {x : ℚ} {u v : ℕ}
    (h : u ≡ v [MOD p]) (eq : (d:ℚ)*x=(v:ℚ)-u) :
    x=0 ∨ 1 ≤ padicValRat p x := by
  let : Fact p.Prime := ⟨hp⟩
  apply cancel_nat nd
  obtain ⟨t,ht⟩ := Nat.modEq_iff_dvd.mp h
  have r : (v:ℚ)-u=(p:ℚ)*t := by exact_mod_cast ht
  rw [eq,r]
  by_cases z : t=0
  · simp [z]
  right
  rw [padicValRat.mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast z),
    padicValRat.self hp.one_lt,padicValRat.of_int]
  exact le_add_of_nonneg_right (by positivity)

theorem permute {s : Finset ℕ} (f : ℕ → ℕ) (g : ℕ → ℚ)
    (into : ∀ i ∈ s, f i ∈ s) (inj : Set.InjOn f ↑s) :
    (∑ i ∈ s, g (f i)) = ∑ i ∈ s, g i := by
  have sub : s.image f ⊆ s := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact into j hj
  rw [←sum_image inj,eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge]

theorem fourth {p : ℕ} (hp : p.Prime) (big : 11 ≤ p) :
    let S := ∑ i ∈ Icc 1 (p-1), (((i*(p-i):ℕ):ℚ)^2)⁻¹
    S=0 ∨ 1 ≤ padicValRat p S := by
  let : Fact p.Prime := ⟨hp⟩
  let I := Icc 1 (p-1)
  let f := fun i : ℕ => 2*i%p
  let d := fun i : ℕ => (i*(p-i))^2
  let g := fun i : ℕ => (d i:ℚ)⁻¹
  have nd (i) (hi : i ∈ I) : ¬p ∣ d i := by
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    intro h
    exact (hp.dvd_mul.mp (hp.dvd_of_dvd_pow h)).elim
      (Nat.not_dvd_of_pos_of_lt a (by omega)) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have into (i) (hi : i∈I) : f i∈I := by
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    have nz : 2*i%p ≠ 0 := fun h => (hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h)).elim
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) (Nat.not_dvd_of_pos_of_lt a (by omega))
    have lt := Nat.mod_lt (2*i) hp.pos
    exact mem_Icc.mpr ⟨by dsimp [f];omega,by dsimp [f];omega⟩
  have inj : Set.InjOn f ↑I := by
    intro i hi j hj eq
    have r := Nat.ModEq.cancel_left_of_coprime
      (Nat.coprime_primes hp Nat.prime_two |>.mpr (by omega)).gcd_eq_one
      (show 2*i ≡ 2*j [MOD p] from eq)
    have := (mem_Icc.mp hi).2
    have := (mem_Icc.mp hj).2
    exact r.eq_of_lt_of_lt (by omega) (by omega)
  have row (i) (hi : i∈I) :
      16*g (f i)-g i=0 ∨ 1 ≤ padicValRat p (16*g (f i)-g i) := by
    have fi := into i hi
    have a := (mem_Icc.mp hi).2
    have b := (mem_Icc.mp fi).2
    have z : f i ≡ 2*i [MOD p] := Nat.mod_modEq _ _
    have z' : p-f i ≡ 2*(p-i) [MOD p] := by
      have t : p ≡ 2*p [MOD p] := by simp [Nat.ModEq]
      rw [Nat.mul_sub]
      exact Nat.ModEq.sub (by omega) (by omega) t z
    have eq : d (f i) ≡ 16*d i [MOD p] := by
      dsimp [d]
      exact ((z.mul z').pow 2).trans (by ring_nf;exact Nat.ModEq.refl _)
    have nz (j) (hj : j∈I) : (d j:ℚ)≠0 := by
      exact_mod_cast (show d j≠0 from fun h => nd j hj (by rw [h];simp))
    apply residue_bound hp (d:=d (f i)*d i) (fun h => (hp.dvd_mul.mp h).elim (nd _ fi) (nd _ hi)) eq
    dsimp [g]
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    field_simp [nz _ fi,nz _ hi]
  have total := sum_induction (fun i => 16*g (f i)-g i)
    (fun x => x=0 ∨ 1 ≤ padicValRat p x) (fun _ _ => add_bound) (Or.inl rfl) row
  rw [sum_sub_distrib,←mul_sum,permute f g into inj] at total
  have id : 16*(∑ i ∈ I,g i)-(∑ i ∈ I,g i)=((15:ℕ):ℚ)*(∑ i ∈ I,g i) := by push_cast;ring
  rw [id] at total
  have non : ¬p ∣ 15 := by
    rw [show 15=3*5 by decide]
    exact fun h => (hp.dvd_mul.mp h).elim (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  simpa only [g,d,I,Nat.cast_pow] using cancel_nat non total

theorem reflection {p : ℕ} (big : 11 ≤ p) :
    2*(p:ℚ)*(∑ i ∈ Icc 1 (p-1), ((i:ℚ)^2)⁻¹)+4*H (p-1) =
      (p:ℚ)^3*∑ i ∈ Icc 1 (p-1), (((i*(p-i):ℕ):ℚ)^2)⁻¹ := by
  let I := Icc 1 (p-1)
  let f := fun i : ℕ => p-i
  have into (i) (hi : i∈I) : f i∈I := by
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨by dsimp [f];omega,by dsimp [f];omega⟩
  have inj : Set.InjOn f ↑I := by
    intro i hi j hj eq
    have := (mem_Icc.mp hi).2
    have := (mem_Icc.mp hj).2
    dsimp [f] at eq
    omega
  let g := fun i : ℕ => (p:ℚ)*((i:ℚ)^2)⁻¹+2*(1/(i:ℚ))
  have row (i) (hi : i∈I) :
      g (f i)+g i=(p:ℚ)^3*(((i*(p-i):ℕ):ℚ)^2)⁻¹ := by
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    have nz : (i:ℚ)≠0 := by positivity
    have mz : ((p-i:ℕ):ℚ)≠0 := by exact_mod_cast (show p-i≠0 by omega)
    dsimp [g,f]
    rw [Nat.cast_mul]
    field_simp
    rw [Nat.cast_sub (by omega : i ≤ p)]
    ring
  have e := sum_congr rfl row
  rw [sum_add_distrib,permute f g into inj,←mul_sum] at e
  rw [←e]
  dsimp [g,I,H]
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  ring

theorem second_test {p : ℕ} (hp : p.Prime) (big : 11≤p)
    (bad : (p:ℤ)^4 ∣ (H (p-1)).num) :
    (p:ℤ)^3 ∣ (∑ i ∈ Icc 1 (p-1), ((i:ℚ)^2)⁻¹).num := by
  let : Fact p.Prime := ⟨hp⟩
  let S := ∑ i ∈ Icc 1 (p-1), (((i*(p-i):ℕ):ℚ)^2)⁻¹
  have pp : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have a : (p:ℚ)^3*S=0 ∨ 4≤padicValRat p ((p:ℚ)^3*S) := by
    by_cases z : S=0
    · exact Or.inl (by rw [z,mul_zero])
    have u := (fourth hp big).resolve_left z
    right
    rw [padicValRat.mul (pow_ne_zero _ pp) z,padicValRat.pow,padicValRat.self hp.one_lt]
    change 1≤padicValRat p S at u
    norm_num
    omega
  have b : -(4*H (p-1))=0 ∨ 4≤padicValRat p (-(4*H (p-1))) := by
    rcases (test hp (by decide : 0<4) _).mp bad with z|v
    · simp [z]
    by_cases z : H (p-1)=0
    · simp [z]
    right
    rw [padicValRat.neg,padicValRat.mul (by norm_num) z]
    have w : 0 ≤ padicValRat p (4:ℚ) := by simpa using (zero_le_padicValRat_of_nat (p:=p) 4)
    norm_num at v
    omega
  have c := add_bound a b
  let X := ∑ i ∈ Icc 1 (p-1), ((i:ℚ)^2)⁻¹
  have id : (p:ℚ)^3*S + -(4*H (p-1))=((2:ℕ):ℚ)*((p:ℚ)^1*X) := by
    dsimp [S,X];rw [←reflection big];push_cast;ring
  rw [id] at c
  apply (scale_test (e:=1) hp (by decide : 0<3) X).mpr
  simpa using cancel_nat (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)) c

theorem main : H1 → H2 → OMA.R_oeis_a268112_R1_H2_R1.H2 := by
  intro digits other p hp big bad
  let : Fact p.Prime := ⟨hp⟩
  by_cases known : p=16843 ∨ p=2124679
  · let c : ℕ := if p=16843 then 10083 else 812187
    have cp : 0<c ∧ c<p := by rcases known with rfl|rfl <;> decide
    have d : (p:ℤ)^4 ∣ (H (p-1)-(c:ℚ)*(p:ℚ)^3).num := by
      simpa only [c,Nat.cast_ite,Nat.cast_ofNat] using digits p hp known
    have h := (test hp (by decide : 0<4) _).mp bad
    have e := (test hp (by decide : 0<4) _).mp d
    have v := add_bound h (show -(H (p-1)-(c:ℚ)*(p:ℚ)^3)=0 ∨
        ((4:ℕ):ℤ) ≤ padicValRat p (-(H (p-1)-(c:ℚ)*(p:ℚ)^3)) by simpa only [neg_eq_zero,padicValRat.neg] using e)
    rw [←sub_eq_add_neg,sub_sub_cancel] at v
    have cn : (c:ℚ)≠0 := by exact_mod_cast cp.1.ne'
    have pn : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
    have val := v.resolve_left (mul_ne_zero cn (pow_ne_zero _ pn))
    rw [padicValRat.mul cn (pow_ne_zero _ pn),padicValRat.pow,padicValRat.self hp.one_lt,
      padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt cp.1 cp.2)] at val
    norm_num at val
  · exact other p hp big (fun h => known (Or.inl h)) (fun h => known (Or.inr h)) (second_test hp big bad)

end OMA.R_oeis_a268112_R1_H2_R1_H2_R1
