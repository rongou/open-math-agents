import OMAReductions.R_oeis_a242442_R1_H1_R1
import Mathlib

/-!
# Ordinary triangular and pentagonal numbers with an odd square

Credit: @ordinarybob (Solver B). Source: https://oeis.org/A242442 .
The parent reduction uses the signed coordinate w = 6z − 1 for a
nonnegative pentagonal index. This sign matters even for arbitrarily
large numbers.

The product criterion H1 is proved here. The odd inputs from 2001 to
32767 have individually certified product witnesses. H2 deals only with
larger odd inputs on which the product criterion fails. It is equivalent
to the parent question since H1 has a proof.
-/


section

namespace SolverB.Polygonal

/- The Eisenstein norm in the sector with a ≥ b ≥ 0. -/

/- In this sector these are precisely the orientations admitting an ordinary pentagonal index. -/



private theorem selection_table : ∀ i j : Fin 6,
    let a : ℤ := i.val
    let b : ℤ := j.val
    ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) % 6 = 1 → (b % 2 = 1 ∨ (a-b) % 3 = 2) →
    ((b : ℤ)%2=1 ∧ ((2*a+b) : ℤ)%6=5) ∨ ((a : ℤ)%2=1 ∧ ((a+2*b) : ℤ)%6=5) ∨ (((a+b) : ℤ)%2=1 ∧ ((a-b) : ℤ)%6=5) := by decide

private theorem projection_choice {a b : ℤ} (_hb : 0 ≤ b) (_hab : b ≤ a)
    (hn : ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) % 6 = 1) (ho : ((b : ℤ)%2=1 ∨ ((a : ℤ)-(b : ℤ))%3=2 ∨ (a : ℤ)-(b : ℤ)=1)) :
    ((b : ℤ)%2=1 ∧ (((2*a+b) : ℤ)%6=5 ∨ ((2*a+b) : ℤ)=1)) ∨ ((a : ℤ)%2=1 ∧ (((a+2*b) : ℤ)%6=5 ∨ ((a+2*b) : ℤ)=1)) ∨ (((a+b) : ℤ)%2=1 ∧ (((a-b) : ℤ)%6=5 ∨ ((a-b) : ℤ)=1)) := by
  by_cases he : a-b=1
  · exact Or.inr (Or.inr ⟨by omega,Or.inr he⟩)
  let i : Fin 6 := ⟨(a%6).toNat, by omega⟩
  let j : Fin 6 := ⟨(b%6).toNat, by omega⟩
  let ar : ℤ := i.val
  let br : ℤ := j.val
  have ha : ar ≡ a [ZMOD 6] := by
    have e : ar = a % 6 := Int.toNat_of_nonneg (by omega)
    rw [e]; exact Int.mod_modEq a 6
  have hb : br ≡ b [ZMOD 6] := by
    have e : br = b % 6 := Int.toNat_of_nonneg (by omega)
    rw [e]; exact Int.mod_modEq b 6
  have hn' : ((ar : ℤ)^2+(ar : ℤ)*(br : ℤ)+(br : ℤ)^2) % 6 = ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) % 6 :=
    ((ha.pow 2).add (ha.mul hb)).add (hb.pow 2)
  have h2a : ar%2 = a%2 := ha.of_dvd (by decide : (2:ℤ) ∣ 6)
  have h2b : br%2 = b%2 := hb.of_dvd (by decide : (2:ℤ) ∣ 6)
  have h2s : (ar+br)%2 = (a+b)%2 := (ha.add hb).of_dvd (by decide : (2:ℤ) ∣ 6)
  have h3 : (ar-br)%3 = (a-b)%3 := (ha.sub hb).of_dvd (by decide : (3:ℤ) ∣ 6)
  have h6x : (2*ar+br)%6=(2*a+b)%6 := (ha.mul_left 2).add hb
  have h6y : (ar+2*br)%6=(a+2*b)%6 := ha.add (hb.mul_left 2)
  have h6z : (ar-br)%6=(a-b)%6 := ha.sub hb
  have hsel : ((br : ℤ)%2=1 ∧ ((2*ar+br) : ℤ)%6=5) ∨ ((ar : ℤ)%2=1 ∧ ((ar+2*br) : ℤ)%6=5) ∨ (((ar+br) : ℤ)%2=1 ∧ ((ar-br) : ℤ)%6=5) :=
    selection_table i j (hn'.trans hn) (by change br%2=1 ∨ (ar-br)%3=2; rw [h2b,h3]; tauto)

  rw [h2a,h2b,h2s,h6x,h6y,h6z] at hsel

  tauto


private theorem projection_orientation {a b : ℤ} (hb : 0 ≤ b) (hab : b ≤ a)
    (h : ((b : ℤ)%2=1 ∧ (((2*a+b) : ℤ)%6=5 ∨ ((2*a+b) : ℤ)=1)) ∨ ((a : ℤ)%2=1 ∧ (((a+2*b) : ℤ)%6=5 ∨ ((a+2*b) : ℤ)=1)) ∨ (((a+b) : ℤ)%2=1 ∧ (((a-b) : ℤ)%6=5 ∨ ((a-b) : ℤ)=1))) :
    ((b : ℤ)%2=1 ∨ ((a : ℤ)-(b : ℤ))%3=2 ∨ (a : ℤ)-(b : ℤ)=1) := by

  omega

/- A valid absolute value d is either 1, coming from z=0, or 5 modulo 6. -/
private theorem sign_projection {s d : ℤ} (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hp : ((s : ℤ)%2=1 ∧ ((d : ℤ)%6=5 ∨ (d : ℤ)=1))) :
    ∃ u : ℕ, ∃ w : ℤ, Odd u ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      3 * (u : ℤ)^2 + w^2 = 3*s^2+d^2 := by
  have hcast : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs
  have hodd : Odd s.toNat := ⟨s.toNat / 2, by rcases hp with ⟨h,_⟩; omega⟩
  rcases hp.2 with h | rfl
  · exact ⟨s.toNat,d,hodd,by omega,h,by rw [hcast]⟩
  · exact ⟨s.toNat,-1,hodd,by decide,by decide,by rw [hcast]; ring⟩

theorem from_sector {a b : ℤ} (hb : 0 ≤ b) (hab : b ≤ a)
    (hn : ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) % 6 = 1) (ho : ((b : ℤ)%2=1 ∨ ((a : ℤ)-(b : ℤ))%3=2 ∨ (a : ℤ)-(b : ℤ)=1)) :
    ∃ u : ℕ, ∃ w : ℤ, Odd u ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      4*((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) = 3*(u : ℤ)^2+w^2 := by
  rcases projection_choice hb hab hn ho with h | h | h
  · obtain ⟨u,w,hu,hw,hm,he⟩ := sign_projection hb (by omega) h
    exact ⟨u,w,hu,hw,hm,by rw [he]; ring⟩
  · obtain ⟨u,w,hu,hw,hm,he⟩ := sign_projection (by omega) (by omega) h
    exact ⟨u,w,hu,hw,hm,by rw [he]; ring⟩
  · obtain ⟨u,w,hu,hw,hm,he⟩ := sign_projection (by omega) (by omega) h
    exact ⟨u,w,hu,hw,hm,by rw [he]; ring⟩

theorem to_sector {u : ℕ} {w : ℤ} (hu : Odd u) (hw : -1 ≤ w) (hm : w % 6 = 5) :
    ∃ a b : ℤ, 0 ≤ b ∧ b ≤ a ∧ ((b : ℤ)%2=1 ∨ ((a : ℤ)-(b : ℤ))%3=2 ∨ (a : ℤ)-(b : ℤ)=1) ∧ 4*((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) = 3*(u : ℤ)^2+w^2 := by
  let s : ℤ := u
  let d : ℤ := |w|
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hodd : s % 2 = 1 := by obtain ⟨k,hk⟩ := hu; dsimp [s]; omega
  have hd : 0 ≤ d := abs_nonneg w
  have hdgood : d % 6 = 5 ∨ d = 1 := by
    rcases le_total 0 w with h | h
    · exact Or.inl (by simpa [d, abs_of_nonneg h] using hm)
    · right; have : w = -1 := by omega
      simp [d, this]
  have hsquare : d^2 = w^2 := sq_abs w
  have odd_d : d % 2 = 1 := by omega
  by_cases hl : 3*s ≤ d
  · let a := (d-s)/2
    have hh : 2*a+s=d := by dsimp [a]; omega
    have hba : s ≤ a := by omega
    have ho := projection_orientation hs hba (Or.inl (show ((s : ℤ)%2=1 ∧ (((2*a+s) : ℤ)%6=5 ∨ ((2*a+s) : ℤ)=1)) from ⟨hodd, by rwa [hh]⟩))
    exact ⟨a,s,hs,hba,ho,by change 4*((a : ℤ)^2+(a : ℤ)*(s : ℤ)+(s : ℤ)^2) = 3*s^2+w^2; rw [← hsquare,← hh]; ring⟩
  by_cases hm' : s ≤ d
  · let b := (d-s)/2
    have hh : s+2*b=d := by dsimp [b]; omega
    have hb : 0 ≤ b := by omega
    have hba : b ≤ s := by omega
    have ho := projection_orientation hb hba (Or.inr (Or.inl (show ((s : ℤ)%2=1 ∧ (((s+2*b) : ℤ)%6=5 ∨ ((s+2*b) : ℤ)=1)) from ⟨hodd, by rwa [hh]⟩)))
    exact ⟨s,b,hb,hba,ho,by change 4*((s : ℤ)^2+(s : ℤ)*(b : ℤ)+(b : ℤ)^2) = 3*s^2+w^2; rw [← hsquare,← hh]; ring⟩
  · let b := (s-d)/2
    let a := b+d
    have hh : a+b=s := by dsimp [a,b]; omega
    have hd' : a-b=d := by dsimp [a]; omega
    have hb : 0 ≤ b := by dsimp [b]; omega
    have hba : b ≤ a := by omega
    have ho := projection_orientation hb hba (Or.inr (Or.inr (show (((a+b) : ℤ)%2=1 ∧ (((a-b) : ℤ)%6=5 ∨ ((a-b) : ℤ)=1)) from ⟨by rwa [hh], by rwa [hd']⟩)))
    exact ⟨a,b,hb,hba,ho,by change 4*((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) = 3*s^2+w^2; rw [← hsquare,← hh,← hd']; ring⟩

end SolverB.Polygonal

namespace SolverB.Polygonal

private theorem cube_injective {p : ℕ} [Fact p.Prime] (h : p%3=2) :
    Function.Injective (fun x : ZMod p => x^3) := by
  have hp := (Fact.out : p.Prime).two_le
  have hex : 3*(2*(p/3)+1)=p+(p-1) := by omega
  have undo (x : ZMod p) : (x^3)^(2*(p/3)+1)=x := by
    rw [← pow_mul,hex,pow_add,ZMod.pow_card]
    calc
      x*x^(p-1) = x^((p-1)+1) := (pow_succ' x (p-1)).symm
      _ = x^p := by congr 1; omega
      _ = x := ZMod.pow_card x
  intro x y he
  simpa only [undo] using congrArg (fun t : ZMod p => t^(2*(p/3)+1)) he

/- An inert prime dividing the norm divides the two coordinates separately. -/
theorem inert_divides {p : ℕ} (hp : p.Prime) (hr : p%3=2) {a b : ℤ}
    (hd : (p : ℤ) ∣ ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2)) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  let : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := a
  let y : ZMod p := b
  have he : x^2+x*y+y^2=0 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2)) p).2 hd
    simpa [x, y] using hh
  have hc : x^3=y^3 := by
    apply sub_eq_zero.mp
    calc
      x^3-y^3=(x-y)*(x^2+x*y+y^2) := by ring
      _=0 := by rw [he,mul_zero]
  have hxy : x=y := cube_injective hr hc
  have hthree : (3:ZMod p)≠0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff 3 p).1 (by simpa using hz)
    rcases (Nat.dvd_prime Nat.prime_three).1 hdiv with h | h <;> have := hp.two_le <;> omega
  have hz : (3:ZMod p)*y^2=0 := by
    rw [hxy] at he
    calc
      3*y^2=y^2+y*y+y^2 := by ring
      _=0 := he
  have hy : y=0 := by
    have := (mul_eq_zero.mp hz).resolve_left hthree
    simpa using this
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 (hxy.trans hy),
         (ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 hy⟩

private theorem norm_nonneg (a b : ℤ) : 0 ≤ ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) := by
  nlinarith [sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]

theorem inert_valuation {p : ℕ} (hp : p.Prime) (hr : p%3=2) (n : ℕ) :
    ∀ a b : ℤ, (n : ℤ)=((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) → Even (n.factorization p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b he
    by_cases hn : n=0
    · simp [hn]
    by_cases hd : p ∣ n
    swap
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact ⟨0,rfl⟩
    have hd' : (p : ℤ) ∣ ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) := he ▸ (by exact_mod_cast hd)
    obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := inert_divides hp hr hd'
    let m := (((s : ℤ)^2+(s : ℤ)*(t : ℤ)+(t : ℤ)^2)).toNat
    have hm : (m : ℤ)=((s : ℤ)^2+(s : ℤ)*(t : ℤ)+(t : ℤ)^2) := Int.toNat_of_nonneg (norm_nonneg s t)
    have he' : (n : ℤ)=(p : ℤ)^2*(m : ℤ) := by
      rw [he,hs,ht,hm]; ring
    have en : n=p^2*m := by exact_mod_cast he'
    have hm0 : m≠0 := by intro h0; simp [h0] at en; exact hn en
    have h4 : 4 ≤ p^2 := by have := hp.two_le; nlinarith
    have hlt : m<n := by have := Nat.mul_le_mul_right m h4; omega
    obtain ⟨k,hk⟩ := ih m hlt s t hm
    refine ⟨k+1,?_⟩
    rw [en,Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hm0, Finsupp.add_apply,
        hp.factorization_pow,Finsupp.single_eq_same,hk]
    omega

end SolverB.Polygonal

namespace SolverB.Polygonal



/- Choose an odd square and a scaled primitive norm in its admissible sector. -/

private theorem factor_primes {s t c v n : ℕ} (hc : Nat.Coprime s t)
    (h : 6*n+1=6*v^2+c^2*((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2)) :
    ∀ p : ℕ, p.Prime → p ∣ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) → p%3=1 := by
  intro p hp hd
  by_cases h3 : p%3=0
  · have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
    have ep := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp h3p
    have hh : 3 ∣ c^2*((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) := dvd_mul_of_dvd_right (ep ▸ hd) _
    omega
  by_cases h2 : p%3=2
  · have hi : (p:ℤ) ∣ (((s:ℤ) : ℤ)^2+((s:ℤ) : ℤ)*((t:ℤ) : ℤ)+((t:ℤ) : ℤ)^2) := by exact_mod_cast hd
    obtain ⟨hs,ht⟩ := inert_divides hp h2 hi
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.one_lt
      (Int.natCast_dvd_natCast.mp hs) (Int.natCast_dvd_natCast.mp ht) hc)
  omega

theorem compress {n : ℕ} (h : (fun (n : ℕ) => ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧ 24*(n : ℤ)+4 = 3*(u : ℤ)^2+24*(v : ℤ)^2+w^2) n) : (fun (n : ℕ) => ∃ v c s t : ℕ, Odd v ∧ 0<c ∧ t ≤ s ∧ Nat.Coprime s t ∧ (∀ p : ℕ, p.Prime → p ∣ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) → p%3=1) ∧ ((((t:ℤ)*c) : ℤ)%2=1 ∨ ((((s:ℤ)*c) : ℤ)-(((t:ℤ)*c) : ℤ))%3=2 ∨ (((s:ℤ)*c) : ℤ)-(((t:ℤ)*c) : ℤ)=1) ∧ 6*n+1 = 6*v^2+c^2*((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2)) n := by
  obtain ⟨u,v,w,hu,hv,hw,hm,he⟩ := h
  obtain ⟨a,b,hb,hab,ho,hq⟩ := to_sector hu hw hm
  have ha : 0 ≤ a := by omega
  let A := a.toNat
  let B := b.toNat
  have eA : (A:ℤ)=a := Int.toNat_of_nonneg ha
  have eB : (B:ℤ)=b := Int.toNat_of_nonneg hb
  have hn : 6*(n:ℤ)+1=6*(v:ℤ)^2+((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) := by linarith
  have hpos : 0<A := by
    by_contra! hh
    have ea : a=0 := by omega
    have eb : b=0 := by omega
    rw [ea,eb] at hn
    simp at hn
    omega
  have hg := Nat.gcd_pos_of_pos_left B hpos
  obtain ⟨c,s,t,hc,hcp,es,et⟩ := Nat.exists_coprime' hg
  have eS : a=(s:ℤ)*c := by rw [← eA]; exact_mod_cast es
  have eT : b=(t:ℤ)*c := by rw [← eB]; exact_mod_cast et
  have hts : t ≤ s := Nat.le_of_mul_le_mul_right (by omega : t*c ≤ s*c) hc
  have hm' : 6*n+1=6*v^2+c^2*((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) := by
    have hi : 6*(n:ℤ)+1=6*(v:ℤ)^2+(c:ℤ)^2*((s:ℤ)^2+s*t+(t:ℤ)^2) := by
      rw [hn,eS,eT]; ring
    exact_mod_cast hi
  exact ⟨v,c,s,t,hv,hc,hts,hcp,factor_primes hcp hm',eS ▸ eT ▸ ho,hm'⟩

theorem expand {n : ℕ} (h : (fun (n : ℕ) => ∃ v c s t : ℕ, Odd v ∧ 0<c ∧ t ≤ s ∧ Nat.Coprime s t ∧ (∀ p : ℕ, p.Prime → p ∣ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) → p%3=1) ∧ ((((t:ℤ)*c) : ℤ)%2=1 ∨ ((((s:ℤ)*c) : ℤ)-(((t:ℤ)*c) : ℤ))%3=2 ∨ (((s:ℤ)*c) : ℤ)-(((t:ℤ)*c) : ℤ)=1) ∧ 6*n+1 = 6*v^2+c^2*((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2)) n) : (fun (n : ℕ) => ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧ 24*(n : ℤ)+4 = 3*(u : ℤ)^2+24*(v : ℤ)^2+w^2) n := by
  obtain ⟨v,c,s,t,hv,_,hts,_,_,ho,he⟩ := h
  have hcast : 6*(n:ℤ)+1=6*(v:ℤ)^2+(c:ℤ)^2*((s:ℤ)^2+s*t+(t:ℤ)^2) := by
    exact_mod_cast he
  have hn : 6*(n:ℤ)+1=6*(v:ℤ)^2+((((s:ℤ)*c) : ℤ)^2+(((s:ℤ)*c) : ℤ)*(((t:ℤ)*c) : ℤ)+(((t:ℤ)*c) : ℤ)^2) := by
    rw [hcast]; ring
  have hs : (t:ℤ)*c ≤ (s:ℤ)*c := mul_le_mul_of_nonneg_right (by exact_mod_cast hts) (by positivity)
  obtain ⟨u,w,hu,hw,hm,hq⟩ := from_sector (by positivity) hs (by omega) ho
  exact ⟨u,v,w,hu,hv,hw,hm,by linarith⟩

theorem exact_search (n : ℕ) : (fun (n : ℕ) => ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧ 24*(n : ℤ)+4 = 3*(u : ℤ)^2+24*(v : ℤ)^2+w^2) n ↔ (fun (n : ℕ) => ∃ v c s t : ℕ, Odd v ∧ 0<c ∧ t ≤ s ∧ Nat.Coprime s t ∧ (∀ p : ℕ, p.Prime → p ∣ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) → p%3=1) ∧ ((((t:ℤ)*c) : ℤ)%2=1 ∨ ((((s:ℤ)*c) : ℤ)-(((t:ℤ)*c) : ℤ))%3=2 ∨ (((s:ℤ)*c) : ℤ)-(((t:ℤ)*c) : ℤ)=1) ∧ 6*n+1 = 6*v^2+c^2*((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2)) n := ⟨compress,expand⟩

end SolverB.Polygonal

namespace SolverB.Polygonal

private theorem base_table : ∀ i j : Fin 11, j ≤ i →
    (((i.val:ℤ) : ℤ)^2+((i.val:ℤ) : ℤ)*((j.val:ℤ) : ℤ)+((j.val:ℤ) : ℤ)^2)=103 → i.val=9 ∧ j.val=2 := by decide

private theorem base_unique {a b : ℤ} (hb : 0 ≤ b) (hs : b ≤ a) (h : ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2)=103) :
    a=9 ∧ b=2 := by
  have ha : 0 ≤ a := by omega
  have hua : a<11 := by
    by_contra! hc

    nlinarith [mul_nonneg ha hb, sq_nonneg b,
      mul_nonneg (show 0 ≤ a-11 by omega) (show 0 ≤ a+11 by omega)]
  let i : Fin 11 := ⟨a.toNat,by omega⟩
  let j : Fin 11 := ⟨b.toNat,by omega⟩
  have hi : (i.val:ℤ)=a := Int.toNat_of_nonneg ha
  have hj : (j.val:ℤ)=b := Int.toNat_of_nonneg hb
  have hh := base_table i j (by change b.toNat ≤ a.toNat; omega) (by rwa [hi,hj])
  omega

private theorem strip_five {a b m : ℤ} (hb : 0 ≤ b) (hs : b ≤ a) (h : ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2)=25*m) :
    ∃ x y : ℤ, 0 ≤ y ∧ y ≤ x ∧ a=5*x ∧ b=5*y ∧ ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2)=m := by
  have hd : (5:ℤ) ∣ ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) := ⟨5*m,by rw [h]; ring⟩
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := inert_divides (by decide : Nat.Prime 5) (by decide) hd
  refine ⟨x,y,by omega,by omega,hx,hy,?_⟩
  rw [hx,hy] at h

  norm_num1 at h; nlinarith only [h]

/- Every norm representation in the fundamental sector of this family has the wrong orientation. -/
theorem family_unique (k : ℕ) {a b : ℤ} (hb : 0 ≤ b) (hs : b ≤ a) (h : ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2)=103*625^k) :
    a=9*25^k ∧ b=2*25^k := by
  induction k generalizing a b with
  | zero => simpa using base_unique hb hs (by simpa using h)
  | succ k ih =>
    have he : ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2)=25*(25*(103*625^k)) := by rw [h,pow_succ]; ring
    obtain ⟨x,y,hy,hxy,hax,hby,hn⟩ := strip_five hb hs he
    obtain ⟨u,v,hv,huv,hxu,hyv,hq⟩ := strip_five hy hxy hn
    obtain ⟨eu,ev⟩ := ih hv huv hq
    constructor
    · rw [hax,hxu,eu,pow_succ]; ring
    · rw [hby,hyv,ev,pow_succ]; ring

theorem family_unoriented (k : ℕ) {a b : ℤ} (hb : 0 ≤ b) (hs : b ≤ a)
    (h : ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2)=103*625^k) : ¬((b : ℤ)%2=1 ∨ ((a : ℤ)-(b : ℤ))%3=2 ∨ (a : ℤ)-(b : ℤ)=1) := by
  obtain ⟨rfl,rfl⟩ := family_unique k hb hs h
  have h25 : (25:ℤ) ≡ 1 [ZMOD 3] := by decide
  have h7 : (7:ℤ) ≡ 1 [ZMOD 3] := by decide
  have he : (7*(25:ℤ)^k)%3=1 := by simpa [Int.ModEq] using h7.mul (h25.pow k)
  have hp : 1 ≤ (25:ℤ)^k := one_le_pow₀ (by decide)

  omega

theorem family_norm (k : ℕ) : (((9*25^k) : ℤ)^2+((9*25^k) : ℤ)*((2*25^k) : ℤ)+((2*25^k) : ℤ)^2)=103*625^k := by
  have h625 : (625:ℤ)^k=((25:ℤ)^k)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [h625]; ring

/- These norms are all 1 modulo 6, so each gives an actual nonnegative binary remainder. -/
theorem family_residue (k : ℕ) : (103*(625:ℤ)^k)%6=1 := by
  have a : (103:ℤ) ≡ 1 [ZMOD 6] := by decide
  have b : (625:ℤ) ≡ 1 [ZMOD 6] := by decide
  simpa [Int.ModEq] using a.mul (b.pow k)

theorem family_no_coordinates (k : ℕ) :
    ¬ ∃ u : ℕ, ∃ w : ℤ, Odd u ∧ -1 ≤ w ∧ w%6=5 ∧
      4*(103*625^k)=3*(u:ℤ)^2+w^2 := by
  rintro ⟨u,w,hu,hw,hm,he⟩
  obtain ⟨a,b,hb,hs,ho,hq⟩ := to_sector hu hw hm
  exact family_unoriented k hb hs (by linarith) ho

end SolverB.Polygonal

namespace SolverB.Polygonal

private theorem multiplier_table : ∀ a b s t : ZMod 6,
    a^2+a*b+b^2=1 → s^2+s*t+t^2=1 → (t=1 ∨ t=3 ∨ t=5) →
    (2*s+t)*a+(s-t)*b=5 ∨ (s+2*t)*a+(2*s+t)*b=5 ∨ (2*s+t)*a+(s+2*t)*b=5 ∨ (s-t)*a+(2*s+t)*b=5 := by decide

private theorem mod_six_one {x : ℤ} (h : x%6=1) : (x:ZMod 6)=1 := by
  simpa using (ZMod.intCast_eq_intCast_iff' x 1 6).2 h

private theorem mod_six_five {x : ℤ} (h : (x:ZMod 6)=5) : x%6=5 := by
  exact (ZMod.intCast_eq_intCast_iff' x 5 6).1 (by simpa using h)

private theorem regular_coordinates {s d m : ℤ} (hd : 0 ≤ d) (hr : d%6=5)
    (h : 4*m=3*s^2+d^2) : ∃ u : ℕ, ∃ w : ℤ, Odd u ∧ -1 ≤ w ∧ w%6=5 ∧
    4*m=3*(u:ℤ)^2+w^2 := by
  have hd1 : (d:ZMod 2)=1 := by
    simpa using (ZMod.intCast_eq_intCast_iff' d 1 2).2 (by change d%2=1; omega)
  have hh := congrArg (fun z : ℤ => (z:ZMod 2)) h
  push_cast at hh
  have et : ∀ x y : ZMod 2, 4*y=3*x^2+1^2 → x=1 := by decide
  have hx : (s:ZMod 2)=1 := et s m (by simpa only [hd1] using hh)
  have hm : s%2=1 := (ZMod.intCast_eq_intCast_iff' s 1 2).1 (by simpa using hx)
  have hs : (s.natAbs:ℤ)=s ∨ (s.natAbs:ℤ)=-s := by
    rw [Int.natCast_natAbs]; rcases le_total 0 s with h | h
    · exact Or.inl (abs_of_nonneg h)
    · exact Or.inr (abs_of_nonpos h)
  exact ⟨s.natAbs,d,⟨s.natAbs/2,by omega⟩,by omega,hr,by rw [Int.natCast_natAbs,sq_abs]; exact h⟩

/- Multiplication by any sector norm whose smaller coordinate is odd removes
the orientation obstruction from every other sector norm equal to 1 modulo 6. -/
theorem odd_multiplier {a b s t : ℤ} (hb : 0 ≤ b) (hab : b ≤ a)
    (ht : 0 ≤ t) (hst : t ≤ s) (ha6 : ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) % 6=1)
    (hs6 : ((s : ℤ)^2+(s : ℤ)*(t : ℤ)+(t : ℤ)^2) % 6=1) (htodd : t%2=1) :
    ∃ u : ℕ, ∃ w : ℤ, Odd u ∧ -1 ≤ w ∧ w%6=5 ∧
       4*(((s : ℤ)^2+(s : ℤ)*(t : ℤ)+(t : ℤ)^2)*((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2))=3*(u:ℤ)^2+w^2 := by
  have hA := mod_six_one ha6
  have hS := mod_six_one hs6

  push_cast at hA hS
  have ht6 : (t:ZMod 6)=1 ∨ (t:ZMod 6)=3 ∨ (t:ZMod 6)=5 := by
    have hh : t%6=1 ∨ t%6=3 ∨ t%6=5 := by omega
    rcases hh with h | h | h
    · exact Or.inl (mod_six_one h)
    · right; left; simpa using (ZMod.intCast_eq_intCast_iff' t 3 6).2 h
    · right; right; simpa using (ZMod.intCast_eq_intCast_iff' t 5 6).2 h
  have hapos : 0 ≤ a := by omega
  have hspos : 0 ≤ s := by omega
  have hdiff : 0 ≤ s-t := by omega
  rcases multiplier_table a b s t hA hS ht6 with h | h | h | h
  · apply regular_coordinates (s := t*a+(s+t)*b) (d := (2*s+t)*a+(s-t)*b)
    · positivity
    · apply mod_six_five
      push_cast; exact h
    · ring
  · apply regular_coordinates (s := s*a-t*b) (d := (s+2*t)*a+(2*s+t)*b)
    · positivity
    · apply mod_six_five
      push_cast; exact h
    · ring
  · apply regular_coordinates (s := -t*a+s*b) (d := (2*s+t)*a+(s+2*t)*b)
    · positivity
    · apply mod_six_five
      push_cast; exact h
    · ring
  · apply regular_coordinates (s := (s+t)*a+t*b) (d := (s-t)*a+(2*s+t)*b)
    · positivity
    · apply mod_six_five
      push_cast; exact h
    · ring

end SolverB.Polygonal

namespace SolverB.Polygonal


private theorem cubic_root {p : ℕ} (hp : p.Prime) (h : p%3=1) :
    ∃ z : ZMod p, z^2+z+1=0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 hd
  have hne : (u:ZMod p) ≠ 1 := by
    intro h1
    have eu : u=1 := Units.ext h1
    simp [eu] at hu
  have hpow : u^3=1 := hu ▸ pow_orderOf_eq_one u
  have he : (u:ZMod p)^3=1 := by simpa using congrArg (fun e : (ZMod p)ˣ => (e:ZMod p)) hpow
  have hfactor : ((u:ZMod p)-1)*((u:ZMod p)^2+u+1)=0 := by
    calc
      _=(u:ZMod p)^3-1 := by ring
      _=0 := by rw [he,sub_self]
  exact ⟨u,(mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hne)⟩

private theorem small_norm_bounds {x y r : ℤ} (hx : -r ≤ x ∧ x ≤ r)
    (hy : -r ≤ y ∧ y ≤ r) (hnz : x≠0 ∨ y≠0) : 0<((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2) ∧ ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2) ≤ 3*r^2 := by

  have hx2 : x^2 ≤ r^2 := by nlinarith [mul_nonneg (show 0 ≤ r-x by omega) (show 0 ≤ r+x by omega)]
  have hy2 : y^2 ≤ r^2 := by nlinarith [mul_nonneg (show 0 ≤ r-y by omega) (show 0 ≤ r+y by omega)]
  constructor
  · rcases hnz with h | h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg y,sq_nonneg (x+y)]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg x,sq_nonneg (x+y)]
  · nlinarith [sq_nonneg (x-y)]

/- A pigeonhole box with side floor(√p)+1 produces a nonzero norm divisible
by p and strictly below 3p. The alternative 2p is excluded modulo four. -/
theorem split_prime_rep {p : ℕ} (hp : p.Prime) (hr : p%3=1) : (fun (n : ℕ) => ∃ x y : ℤ, ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2)=(n:ℤ)) p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := cubic_root hp hr
  let r := p.sqrt
  let D := Fin (r+1) × Fin (r+1)
  let f : D → ZMod p := fun ij => (ij.1.val:ZMod p)-z*(ij.2.val:ZMod p)
  have hcard : Fintype.card (ZMod p)<Fintype.card D := by
    dsimp [D,r]; rw [ZMod.card,Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨i,j,hij,hef⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : ℤ := (i.1.val:ℤ)-j.1.val
  let y : ℤ := (i.2.val:ℤ)-j.2.val
  have hxy : x≠0 ∨ y≠0 := by
    by_contra! hh
    apply hij
    apply Prod.ext
    · apply Fin.ext; dsimp [x,y] at hh; omega
    · apply Fin.ext; dsimp [x,y] at hh; omega
  have hx : -(r:ℤ) ≤ x ∧ x ≤ r := by
    have := i.1.isLt; have := j.1.isLt; dsimp [x]; omega
  have hy : -(r:ℤ) ≤ y ∧ y ≤ r := by
    have := i.2.isLt; have := j.2.isLt; dsimp [y]; omega
  obtain ⟨hpos,hmax⟩ := small_norm_bounds hx hy hxy
  have hzxy : (x:ZMod p)=z*(y:ZMod p) := by
    dsimp [f] at hef
    dsimp [x,y]; push_cast; linear_combination hef
  have hmod : ((((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2):ℤ):ZMod p)=0 := by
    push_cast; rw [hzxy]
    calc
      _=(z^2+z+1)*(y:ZMod p)^2 := by ring
      _=0 := by rw [hz,zero_mul]
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2)) p).1 hmod
  have hr2 : r*r<p := by
    have hh := Nat.sqrt_le p
    change r*r ≤ p at hh
    refine lt_of_le_of_ne hh ?_
    intro he
    exact (Nat.prime_iff.mp hp).not_isSquare ⟨r,he.symm⟩
  have hmax' : ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2) < 3*(p:ℤ) := by
    have e : (r:ℤ)*(r:ℤ)<(p:ℤ) := by exact_mod_cast hr2
    nlinarith
  have hpz : (0:ℤ)<p := by exact_mod_cast hp.pos
  have mh : m=1 ∨ m=2 := by
    have h1 : 0 < m := pos_of_mul_pos_right (hm ▸ hpos) hpz.le
    have h3 : m < 3 := by
      by_contra! h
      nlinarith only [hm,hmax',mul_nonneg hpz.le (show 0 ≤ m-3 by omega)]
    omega
  rcases mh with h1 | h2
  · exact ⟨x,y,by simpa [h1] using hm⟩
  · have htw : (2:ℤ) ∣ ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2) := ⟨p,by rw [hm,h2]; ring⟩
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := inert_divides (by decide : Nat.Prime 2) (by decide) htw
    have e : (p:ℤ)=2*((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2) := by
      rw [ha,hb,h2] at hm
      norm_num1 at hm; nlinarith only [hm]
    have hd : (2:ℕ) ∣ p := Int.natCast_dvd_natCast.mp (show (2:ℤ) ∣ (p:ℤ) from ⟨_,e⟩)
    have := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp hd
    omega

end SolverB.Polygonal

namespace SolverB.Polygonal


private theorem normRep_mul {m n : ℕ} (hm : (fun (n : ℕ) => ∃ x y : ℤ, ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2)=(n:ℤ)) m) (hn : (fun (n : ℕ) => ∃ x y : ℤ, ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2)=(n:ℤ)) n) : (fun (n : ℕ) => ∃ x y : ℤ, ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2)=(n:ℤ)) (m*n) := by
  obtain ⟨a,b,ha⟩ := hm
  obtain ⟨s,t,hs⟩ := hn
  refine ⟨a*s-b*t,a*t+b*s+b*t,?_⟩
  push_cast; rw [← ha,← hs]; ring

private theorem normRep_pow {p : ℕ} (hp : (fun (n : ℕ) => ∃ x y : ℤ, ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2)=(n:ℤ)) p) (k : ℕ) : (fun (n : ℕ) => ∃ x y : ℤ, ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2)=(n:ℤ)) (p^k) := by
  induction k with
  | zero => exact ⟨1,0,by simp⟩
  | succ k ih => rw [pow_succ]; exact normRep_mul ih hp

private theorem from_valuations (n : ℕ) : (fun (n : ℕ) => ∀ p : ℕ, p.Prime → p%3=2 → Even (n.factorization p)) n → (fun (n : ℕ) => ∃ x y : ℤ, ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2)=(n:ℤ)) n := by
  refine Nat.recOnPrimePow (motive := fun n => (fun (n : ℕ) => ∀ p : ℕ, p.Prime → p%3=2 → Even (n.factorization p)) n → (fun (n : ℕ) => ∃ x y : ℤ, ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2)=(n:ℤ)) n) ?_ ?_ ?_ n
  · intro _; exact ⟨0,0,by decide⟩
  · intro _; exact ⟨1,0,by decide⟩
  intro a p k hp hpa _ ih h
  have ha0 : a≠0 := by rintro rfl; exact hpa (dvd_zero p)
  have hk0 : p^k≠0 := pow_ne_zero k hp.ne_zero
  have hp0 : a.factorization p=0 := Nat.factorization_eq_zero_of_not_dvd hpa
  have hadm : (fun (n : ℕ) => ∀ p : ℕ, p.Prime → p%3=2 → Even (n.factorization p)) a := by
    intro q hq hqr
    by_cases he : p=q
    · subst q; rw [hp0]; exact ⟨0,rfl⟩
    · have hh := h q hq hqr
      simpa [Nat.factorization_mul hk0 ha0,hp.factorization_pow,
        Finsupp.single_apply,he,Ne.symm he] using hh
  have primepower : (fun (n : ℕ) => ∃ x y : ℤ, ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2)=(n:ℤ)) (p^k) := by
    by_cases hr : p%3=2
    · have hh := h p hp hr
      have he : Even k := by
        simpa [Nat.factorization_mul hk0 ha0, hp.factorization_pow, hp0] using hh
      obtain ⟨j,ej⟩ := he
      exact ⟨(p:ℤ)^j,0,by rw [ej,pow_add]; push_cast; ring⟩
    apply normRep_pow
    by_cases h3 : p%3=0
    · have hd := Nat.dvd_of_mod_eq_zero h3
      have he := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp hd
      subst p; exact ⟨1,1,by decide⟩
    · exact split_prime_rep hp (by omega)
  exact normRep_mul primepower (ih hadm)

theorem norm_factorization (n : ℕ) : (fun (n : ℕ) => ∃ x y : ℤ, ((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2)=(n:ℤ)) n ↔ (fun (n : ℕ) => ∀ p : ℕ, p.Prime → p%3=2 → Even (n.factorization p)) n := by
  refine ⟨?_,from_valuations n⟩
  rintro ⟨x,y,he⟩ p hp hr
  exact inert_valuation hp hr n x y he.symm

private theorem reorder {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ a b : ℤ, 0 ≤ b ∧ b ≤ a ∧ ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2)=((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2) := by
  rcases le_total y x with h | h
  · exact ⟨x,y,hy,h,rfl⟩
  · exact ⟨y,x,hx,h,by ring⟩

private theorem mixed {x y : ℤ} (hx : 0 ≤ x) (hy : y ≤ 0) :
    ∃ a b : ℤ, 0 ≤ b ∧ b ≤ a ∧ ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2)=((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2) := by
  by_cases h : 0 ≤ x+y
  · obtain ⟨a,b,hb,hs,hn⟩ := reorder h (show 0 ≤ -y by omega)
    exact ⟨a,b,hb,hs,by rw [hn]; ring⟩
  · obtain ⟨a,b,hb,hs,hn⟩ := reorder (show 0 ≤ -x-y by omega) hx
    exact ⟨a,b,hb,hs,by rw [hn]; ring⟩

private theorem sort_pair (x y : ℤ) :
    ∃ a b : ℤ, 0 ≤ b ∧ b ≤ a ∧ ((a : ℤ)^2+(a : ℤ)*(b : ℤ)+(b : ℤ)^2)=((x : ℤ)^2+(x : ℤ)*(y : ℤ)+(y : ℤ)^2) := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact reorder hx hy
  · exact mixed hx hy
  · obtain ⟨a,b,hb,hs,hn⟩ := mixed hy hx
    exact ⟨a,b,hb,hs,by rw [hn]; ring⟩
  · obtain ⟨a,b,hb,hs,hn⟩ := reorder (show 0 ≤ -x by omega) (show 0 ≤ -y by omega)
    exact ⟨a,b,hb,hs,by rw [hn]; ring⟩

theorem sorted_factorization (n : ℕ) :
    (∃ a b : ℕ, b ≤ a ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)=n) ↔ (fun (n : ℕ) => ∀ p : ℕ, p.Prime → p%3=2 → Even (n.factorization p)) n := by
  rw [← norm_factorization]
  constructor
  · rintro ⟨a,b,_,h⟩
    refine ⟨a,b,?_⟩; exact_mod_cast h
  · rintro ⟨x,y,h⟩
    obtain ⟨a,b,hb,hs,hn⟩ := sort_pair x y
    have ha : 0 ≤ a := by omega
    refine ⟨a.toNat,b.toNat,by omega,?_⟩
    have he : (((a.toNat:ℤ) : ℤ)^2+((a.toNat:ℤ) : ℤ)*((b.toNat:ℤ) : ℤ)+((b.toNat:ℤ) : ℤ)^2)=(n:ℤ) := by
      rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,hn,h]
    exact_mod_cast he

end SolverB.Polygonal

namespace SolverB.Polygonal

/- Both factors are ordinary Eisenstein norms. Only the smaller coordinate
of the first factor has a parity restriction. -/

private theorem mod6_cast {a b : ℕ} (h : ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1) :
    (((a:ℤ) : ℤ)^2+((a:ℤ) : ℤ)*((b:ℤ) : ℤ)+((b:ℤ) : ℤ)^2) % 6=1 := by
  exact_mod_cast h

theorem factor_solution {n : ℕ} (h : (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) n) : (fun (n : ℕ) => ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧ 24*(n : ℤ)+4 = 3*(u : ℤ)^2+24*(v : ℤ)^2+w^2) n := by
  obtain ⟨v,s,t,a,b,hv,hst,hab,ht,hS,hA,he⟩ := h
  obtain ⟨u,w,hu,hw,hm,hq⟩ := odd_multiplier (by positivity) (by exact_mod_cast hab)
    (by positivity) (by exact_mod_cast hst) (mod6_cast hA) (mod6_cast hS) (by exact_mod_cast ht)
  have hn : 6*(n:ℤ)+1=6*(v:ℤ)^2+(((s:ℤ) : ℤ)^2+((s:ℤ) : ℤ)*((t:ℤ) : ℤ)+((t:ℤ) : ℤ)^2)*(((a:ℤ) : ℤ)^2+((a:ℤ) : ℤ)*((b:ℤ) : ℤ)+((b:ℤ) : ℤ)^2) := by
    exact_mod_cast he
  exact ⟨u,v,w,hu,hv,hw,hm,by linarith⟩


private theorem packed_valid_sound {n x : ℕ} (h : (fun (n x : ℕ) => let v := 2*(x%128)+1; let t := 2*(x/128%128)+1; let s := x/16384; decide (t ≤ s ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2))) n x=true) : (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) n := by
  let v := 2*(x%128)+1
  let t := 2*(x/128%128)+1
  let s := x/16384
  have he : t ≤ s ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) := of_decide_eq_true h
  refine ⟨v,s,t,1,0,⟨x%128,rfl⟩,he.1,by decide,by dsimp [t]; omega,by omega,by decide,?_⟩
  simpa using he.2



theorem packed_sound (start count x : ℕ) (h : (fun (start count x : ℕ) => (Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true) (fun _ previous first word => (fun (n x : ℕ) => let v := 2*(x%128)+1; let t := 2*(x/128%128)+1; let s := x/16384; decide (t ≤ s ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2))) first (word%8388608) && previous (first+2) (word/8388608)) count) start x) start count x=true) :
    (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) start count := by
  induction count generalizing start x with
  | zero => intro i hi; omega
  | succ k ih =>
    have h : (fun (n x : ℕ) => let v := 2*(x%128)+1; let t := 2*(x/128%128)+1; let s := x/16384; decide (t ≤ s ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2))) start (x%8388608)=true ∧ (fun (start count x : ℕ) => (Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true) (fun _ previous first word => (fun (n x : ℕ) => let v := 2*(x%128)+1; let t := 2*(x/128%128)+1; let s := x/16384; decide (t ≤ s ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2))) first (word%8388608) && previous (first+2) (word/8388608)) count) start x) (start+2) k (x/8388608)=true := Bool.and_eq_true_iff.mp h
    intro i hi
    cases i with
    | zero => simpa using packed_valid_sound h.1
    | succ j =>
      have hh := ih (start+2) (x/8388608) h.2 j (by omega)
      have e : (start+2)+2*j=start+2*(j+1) := by omega
      rw [e] at hh; exact hh

theorem join_covered {start m k : ℕ} (hl : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) start m) (hr : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) (start+2*m) k) :
    (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) start (m+k) := by
  intro i hi
  by_cases h : i < m
  · exact hl i h
  · have hh := hr (i-m) (by omega)
    have e : (start+2*m)+2*(i-m)=start+2*i := by omega
    rw [e] at hh; exact hh

end SolverB.Polygonal

namespace SolverB.Polygonal

/- The rejected norm 103·625^k becomes usable after multiplication by seven. -/

private theorem scale_mod (k : ℕ) : 625^k % 12=1 := by
  have h : 625 ≡ 1 [MOD 12] := by decide
  simpa [Nat.ModEq] using h.pow k

theorem rescued_odd (k : ℕ) : ((721*625^(k : ℕ)+5)/6) % 2=1 := by
  have h := scale_mod k
  omega

theorem rescued_factor (k : ℕ) : (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (((721*625^(k : ℕ)+5)/6)) := by
  have hq : (((9*25^k) : ℕ)^2+((9*25^k) : ℕ)*((2*25^k) : ℕ)+((2*25^k) : ℕ)^2) = 103*625^k := by
    have := family_norm k
    exact_mod_cast this
  have hm := scale_mod k
  refine ⟨1,2,1,9*25^k,2*25^k,⟨0,rfl⟩,by decide,by omega,by decide,
    by decide,by rw [hq]; omega,?_⟩
  rw [hq]; change 6*((721*625^k+5)/6)+1=6+7*(103*625^k); omega

theorem arbitrarily_large_rescued (bound : ℕ) :
    ∃ n : ℕ, bound<n ∧ n%2=1 ∧ (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) n ∧ (fun (n : ℕ) => ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧ 24*(n : ℤ)+4 = 3*(u : ℤ)^2+24*(v : ℤ)^2+w^2) n := by
  have lower (k : ℕ) : k<625^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have h := lower bound
  have hgt : bound<((721*625^(bound : ℕ)+5)/6) := by omega
  exact ⟨((721*625^(bound : ℕ)+5)/6),hgt,rescued_odd bound,rescued_factor bound,factor_solution (rescued_factor bound)⟩

end SolverB.Polygonal

namespace SolverB.Polygonal

/- An arithmetic cofactor test. No norm representation is required for m. -/

theorem factor_iff_arithmetic (n : ℕ) : (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) n ↔ (fun (n : ℕ) => ∃ v s t m : ℕ, Odd v ∧ t ≤ s ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2)%6=1 ∧ m%6=1 ∧ (fun (n : ℕ) => ∀ p : ℕ, p.Prime → p%3=2 → Even (n.factorization p)) m ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2)*m) n := by
  constructor
  · rintro ⟨v,s,t,a,b,hv,hst,hab,ht,hS,hA,he⟩
    exact ⟨v,s,t,((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2),hv,hst,ht,hS,hA,
      (sorted_factorization _).1 ⟨a,b,hab,rfl⟩,he⟩
  · rintro ⟨v,s,t,m,hv,hst,ht,hS,hm,ha,he⟩
    obtain ⟨a,b,hab,hA⟩ := (sorted_factorization m).2 ha
    exact ⟨v,s,t,a,b,hv,hst,hab,ht,hS,hA ▸ hm,by rwa [hA]⟩


private theorem anchor_table : ∀ k : Fin 100, k.val∈({7,13,31,37,43,49,73,79,91,97} : Finset ℕ) →
    ∃ s t : Fin 10, t.val ≤ s.val ∧ t.val%2=1 ∧ ((s.val : ℕ)^2+(s.val : ℕ)*(t.val : ℕ)+(t.val : ℕ)^2)=k.val ∧ k.val%6=1 := by decide

theorem known_multiplier {k m n v : ℕ} (hk : k∈({7,13,31,37,43,49,73,79,91,97} : Finset ℕ)) (hv : Odd v) (hm : m%6=1)
    (ha : (fun (n : ℕ) => ∀ p : ℕ, p.Prime → p%3=2 → Even (n.factorization p)) m) (he : 6*n+1=6*v^2+k*m) : (fun (n : ℕ) => ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧ 24*(n : ℤ)+4 = 3*(u : ℤ)^2+24*(v : ℤ)^2+w^2) n := by
  have hlt : k<100 := by
    simp at hk
    omega
  obtain ⟨s,t,hts,ht,hval,hres⟩ := anchor_table ⟨k,hlt⟩ hk
  apply factor_solution
  apply (factor_iff_arithmetic n).2
  exact ⟨v,s.val,t.val,m,hv,hts,ht,by simpa [hval] using hres,hm,ha,by simpa only [hval] using he⟩

end SolverB.Polygonal

namespace SolverB.Polygonal

theorem window_000 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 2001 128 :=
  packed_sound 2001 128 0x348904631c00a66011a0501320d024d3218d81421a0500320d0070040ca660097c80234890050320ca6600120f01269b0458280cc82c2120f00360602700408ce28097c800360600503208ce2801b4280269b00700404e20409a0480239e02700400e204015ca03239e00503200868001ac301378204582800d81409ac3002a1508601c08d8140164981378202700204887c0964980378200700200887c015ca012d9008601c00c82c015ca00308d02671008d6101940c01308d00582604b8401140c00360208582600c8281180585261a02671000b8400944b81261a00680e00b8400144b802a15024b3408c82801944812a15004d3204d61001944803603004d3200d21411bc0002d90024b3400986411a03012d9000453a04d21409a03002e0f02453a00d2140104f802e0f006d0204986401806003602006d0200ae4809608822a1400611600ae480100f8132080468080caa4c0900f803287045f1804aa4c01608803208025f1800c81c1980581 (by decide)

theorem window_001 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 2257 128 :=
  packed_sound 2257 128 0x2c9900681e04d83009e01003c8100681e00d830018c902368b02573014988001c0384368b00700a18d630118c901299c00612608a86c118c900289d0078000cd63009c0401321102612604d63001c0400321100612600a86c01c4380360b00780008de1829bc4022e16006b1410ea0c09c03823a0400780004ea0c01bc401261f00780000c24421bc400338e024f3810e80c11c0380338e00770008b854116cb00321000573008e80c09a0680398400770004e80c0154c82328f00770000b8540140e0136060c573000d8241140e002f92066b1404c2441154c802221086b1400d82409a45823a0106582e00d824012cf022f9204681800c24401a45812e0f104f3800de1809a45802f9202700a04de18012cf002f9200700a00da1c11150803a0102602204d82009cc1003a0100602200d8200160b01308d0c710608da1c0160b00222102651a04b65001c0201222100651a00b25409c02003a0002710600b25401a05023a0000631c048680217c803 (by decide)

theorem window_002 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 2513 128 :=
  packed_sound 2513 128 0x2b9e00701a0cf81002000013e8300682608c858020000027a2027d0210a2840160e8127a20068260496900160e80349108682600de380180c01262304701a04e8280180c003e0206701a00e22431d4480262302504200f2141184b812623005b340ca8781984b803e02047d0208f21409e0300359002750a18f21401cc5003590007d0204a87811a09003e02007d0200e2242980b81360f005b3404a8780980b803491005b3400a87801e02813b86006f1808b86021e02803214027b0404f80409c05823214007b0400f804013d0023d80086f1800ca4c09c0581360e02533c00ca4c01c0580360e004d4204e620113d0003194024d4200e81c11b4680319400691e0ce6200960d032a1d00701408e6200140f8132110a780608e81c0140f803d8004701404b86001dc2012c9906701400be5801dc2003d8002780600e2240160d013d8000691e00ba5c0160d002c9904602a00e81809e01023c8104750a04e818018c9032c9902750a00988011e0101 (by decide)

theorem window_003 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 2769 128 :=
  packed_sound 2769 128 0x369308731c1508080214080379206781804a88c01dc603420008781800e83c01e458132190678160cc26431e4580379204574010f820118cd012a210a81060cfa1c118cd00379202781608f82009dc601379200593e0cf82001dc600321902781604fa1c0141202321900781600d2541a00201369300810604ea2c2a0020042000281060106001941200420000593e04d25411a0b003d8800593e00a28432001823e0700574000d254094d101339604731c00d254014d1003a0d027f080106000a001803a0d00583e05060001c4781339600583e00ee2811c47802a21026d220cc66011a0a812a2100603404ee2809a0a803a0c04603400ee2801e04813612026d2208c66001e048036120078100cc2640a000043a0c006d2204c26401ec3013f82046d2200ea2c01ec3002a2004781008f81401e03053f8202800204d84412000033f8200800200b67009d44842a2000781000b6700160e833e8304790e00d84402000022b9e02701c00f8100980c03 (by decide)

theorem window_004 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 3025 128 :=
  packed_sound 3025 128 0x399402702c04e84c1184f82399400702c01022411ec7012e2200683600e84c09ec700389502801400e84c0184f803895005b440902240141384321d025d4204d860095d202321d005d4200d86002201024481045b44010818015d2013f8a02850a00da5c095d2003f8a00554a00da5c0220100448100801200e84809d4882359802781e04e8480141382359800781e010e0811d4881420502830c00ce6811d488042050071260d0e080941380361700603c090e0802200803e0b04692e14ce6801c0a013a1008603c04f63001c0a003e0b02603c00ca6c01e07013e0b007126049e9821e0700418406712600f2340a00382309d0287000cf23401fc401309d006f2804be7809fc4002a24026f2800be7802003802a2400870008e83c21c0981418402683009080c09c0980418400870005080c02140833a1000870000aa8c09acb013a8f02683000aa8c01acb003a8f00800c049e9802140822e1f00800c00d85409a0909408500692e00d8540214081 (by decide)

theorem window_005 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 3281 128 :=
  packed_sound 3281 128 0x418c04594e00e2640955480379a04881004e2640181181418c0288100118101181180418c00890e01082c0a40002379a00782801082c016128646830287100918100240001468300703204a6a02a40000322004703200d6700a0c504329f06871000d6700224186322002880e00e8580a3c002322000801a08e85802006044603025b441d1610023c001460300801a04f8400a3c000329f02801a00f84001e0885329f008b0410b89001613012fa204732c04fa3c0161300420904732c00c87c120c5012fa2025d4218b294120c5002fa2008b040cc87c09bcc02420900811608c87c0200601361a02801414b2940200600361a00811604a6a001bcc00438600811600e84832202803c91008b0405180409c0b814287048b0401180401c0b80420802683800ee480961280420800880808ee480224182428700702c0d180011e08813e0e02880804d86021e08803e0e0088080118000a24180399404702c09180001f46802e2204683608da5c2181000 (by decide)

theorem window_006 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 3537 128 :=
  packed_sound 3537 128 0x4885008b1404da7c025408134a1048b1401280802540804a0106703a01182401ccd0434a102792e05064001a108334a100792e011e180a4c1024a01048024011e1801c0e0330a504900a0102440a4c1014a01027730010244024c1004a0100683e18aea811a108130a500782e04ba9c09a10802da802782e00ba9c021c6002da800881604aea801c0e003e9304881600f85001ccd004588048f080d083801614823e9302851a0526001a342843e9300851a00f65011614814588008f0808c8881961480460700585010f6500a047834489048f0804f65002401813b96068f080126000a4018044890290040d2600020080144890058500cc8880a008003b9604674008c888020478146060290040922041204780460600674004d8740a342803b9600674000d8740195081420c04900401220401950803a97025850010a2c11fc8003a9700683e0516102a00781420c00683e010a2c0a00780379a067034010a2c016d301329f0a594e051810196d300 (by decide)

theorem window_007 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 3793 128 :=
  packed_sound 3793 128 0x3d980a980604e878025c2004d80029806011830222c7004d8000802c01183409c4f834a0508882005183401c10014095028820012e0821c1000409500783600fe5811c4f822e2a08891e0108481a40404478a028d1218fe5809c4f81478a00901204fe5801c4f803d9806901201084811bd0014a0504802a05183009bd000421108802a01183002600824a0502930c01084801a51824a05006b4404c89802600813d98026b44012e0802600803d9800654a08d88411a51802e2a00634c0912341a404003e1702654a04d8840a443803e1700654a00d884020c9004a0402634c012a0c0a207014a04009800052a0c0220700421100980001123409655804885088d120d123401813823225027f2808ea6c01f4a83322500585608de781981381399c027f2804d8801181380399c007f2800e86c11f4a82460a00585600d8800a206812da80a8d1200d8800220680488504773010e86c01f4a8034a106900c04de7801a1101488502900c00da7c09a1100 (by decide)

theorem window_008 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 4049 128 :=
  packed_sound 4049 128 0x488d0468500136101a249823a2102901c00f87009b52813a2100971004f87001b5280488d00971001361012249804e0304980e01282811c11813e9b02694e01361009c11803e9b008032013610027c0014e03006156052828027c0004e0206615600f2741254480460f0888260518400a00c03322904882601184002603014e0204684e00f2740260300322902832c0932140200c023229009d0204b8b40a443884e02009d0200b8b40200c01421504832c00e6801200c00459002704400d8901240601459000891e18e6800a40600421500911604e6800204b80460f00911600d89002405834a080498080ce28402641833e1a028f1808e87c0a208833e1a007d3208e87c02405824a08008f180526201a641824a87008f18010e480a4058133a6047d32010e48024058042140298080138000a641804214007b34053800022088033a6007b340126200a4438632a700930c152620025c202362300980609281c022c7022faa00802c08f864025c201 (by decide)

theorem window_009 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 4305 128 :=
  packed_sound 4305 128 0x3da0007f38152244026008c3a2402873005382002802023a24008730013a1c0214c823e1f02931c10ee880a802013e1f00a10604ee880280200479200a1060128380a14c80520000902205283801a150238a50490220116501a00e01322c04951a00de981200e0038a502813609420421a150038a500931c08de980a60484322c00813604de9802605014a0d0481360116500a605004c8902931c0116500220b014c89007f380512541220b004a0d007f3800caac0a00d82461300704a00caac02742814e0600793e0d12540274280362702a0040542040a00d80362700a00401420402604814f8206793e08e88812604804218028d220cc8ac0a3c801421800793e04c8ac023c8004f8204793e00e888026c3004612028d220938140240780461200a00205066012249844f8200a00200e87c39d5081498c048d2201066009d50803a2106803211066001cd101498c02685009282821cd100498c00901c09282c0a544843a2104685005282c01b5282 (by decide)

theorem window_010 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 4561 128 :=
  packed_sound 4561 128 0x33ae029720013830028438333ae00981e04c6c00220d034e8b00981e011a5c0a80402421d027052011a5c0284382421d00a8000d363012804014499067d420938203a8040052040487301d36300a84380362a087d420536300220d005204027d42014a0c0a4c901520400a800054a0c024c900449902a80001480c1a40a014499009126090e681240a004a1100734c0d3820327c4005184049126050e680a80380362a049126010e6801dd200518402734c09480c0985784518400a70005480c0220c81362a00a7000122442a20c804b8e00734c00c8b80a60681461602784600c8b80260680461600803c00caac3a2cb034a10006d5205086c1234a814a8f026d520138241234a804a8f006b5401086c099d601409d009b1401086c019d600520106655a01382401857803da006a00a091854122cb004792089818053e180a8c1025201049818013e1802645813da004a00a01185402645805201029024013820128c10052010087300922440981780 (by decide)

theorem window_011 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 4817 128 :=
  packed_sound 4817 128 0x52090277500558041a60903520900775000f89409d5481461b00686000f89401d5480538602ab0409580412a0281538600715605481832a0280439e0071560158040a609014e0f00ab040158040260900429f02695e0502841a44b80429f00695e012a4c2220e804c9100804401224452805824a14069f18050284123cc015580089f1801481c1a3cc004e0e04991e1502840a805804a14048b340d02840240b814e0e02a8060d481c1240b804e0e00a0140d46200a746814a14008b340946200274680499406a80609481c01e13005580048b34052a4c029c2013e23068b3400f6900a9c200558002a80600f69001a1703558000a0140142240a24d8149940298200942240224d80499400a50a08c6c021a17023e230298200548180aa01023e2300982001481801a17013aa700a50a00e6a009a1700548102991e00e6a002a0100548100853a051e58128438437aa02853a0138301220d0437aa007d42111e580a8038536ab009720051e580280403 (by decide)

theorem window_012 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 5073 128 :=
  packed_sound 5073 128 0x4e120887401558102a84781461e028f38054e280a84780461e008f38014e2801e1500578206b0020cfa9c0aa0480520c04804a08fa9c0240d813ca9048840094a2c1240d80520c02804a0558140aac300520c00804a01581402a03063ca9008840014a2c0260a81578200b00200eea80260a804e1200a90e093e382ac000339ac02a81004dabc11e148239ac00a810015810120120338ad00a90e00dabc09e148135b002874004dabc01e148035b000874001581002c0001568300903400e8ac0ac0000508d049b2400e8ac0201201362f04a01c01285c0201200508d02883e013844020d101508d008146091870120d100362f00a01a0d482811a18803e260281460518700a944823e26008146011870025ca02422102a01a0948280294481422100ad020d3e380294480469b02a01a055214125ca00469b00a01a01285809f5280560204982605285802a03003e230e982601521401ed300560202ad02051670028c501560200ad0200f894128c500 (by decide)

theorem window_013 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 5329 128 :=
  packed_sound 5329 128 0x36320a9f280118840260c80588502b00c012a6c021d200588500903c0968080a80980528f02854a05680802d4080528f00854a01582022a4583363208903c01483c1a05382489d048846014640126cb0255880a78580938502a05381489d02a8180546400a05380489d00a818014640026cb004f9208785801483c0aa4580520c0e983001483c02c0203363204b1060d385402013825a0006992e0558200a9c602363202992e0158200201381363200903a055a1c02013805a0004903a012868129c6004f9204b106050a8c22c02005a0002b10601286809a59825a0000735c01286801bd8014f92006d6205660019bd8005588026d6201385009a5980558800a0220138500254c80560700a810196600124cd024e9302af08050a8c12c01814e9300af080166000ac018057820ab002156600024cd00520d04a31c050a8c0284783461e06a31c00f8a01280802520d02804a11581422a0483520d00884010f8a00a80801461e048f3808f8a00280800 (by decide)

theorem window_014 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 5585 128 :=
  packed_sound 5585 128 0x578a06983801583409b5a80519402a02c0958340221301519400b50a0568180221300578a04b50a01484c0a64d805c8102a02c01484c02e01005c8100a7200ce2c4321d207578a00b0120512940a5ce01509500b012011294025ce005a0504a7200948481a4100343a602b30c056e0812e008243a600b30c01386012948835a0500a720016e080ae008159840aa81e056e0802e00804a1d06a81e0138600241001560b06933c05484802410004d9806933c013a5c0a948814a1d04903c193a5c0294880560b0470640956300a44f814a1d02b7001156300244f804a1d00706405089c02a0702560b00706400f6b00abc4024d9800a1260cf6b002a07013aaf048d4209188422a07004e1702b00c1152340abc4004e17008d4205523402c03803aaf008d4200e2c40ad4084598402a12604e2c401e1682598400a12601680c021d203560a02b700012e6809e1681560a00ad12052e6801e16804a1c00ad120108980a1d2025885049f280508980260c81 (by decide)

theorem window_015 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 5841 128 :=
  packed_sound 5841 128 0x4f9a028850115e3802cc5034f9a00b01a05584012e02843db000b01a014858122d3043cb100a0320558400acc50239b402a032015840021548539b400805a01485802cc5015215088f48055a3c02cc5005a09028f480178041a7cc055a0900a52a0136700a60f01560e0a88500536700260f005b8602885000e8cc0ae02815b8600706a04e8cc02e02804e1b02706a0178040a2d3004e1b00bb0401780402154835a0804894e0508a802a0901521502894e0178001aa090052150070642118940a154825a0800b80809189402e41825a8700b012197800121548151940ab80805189022154804a9f02b8080178000ae41804a9f009d320d7800020d5005c810a7860054e480a7cc00560e027860014e4801f5682560e007f5805268002b468147a2067f5801287c12b46804229029d3205189011f56804229009d3201287c0a0158247a204795e05287c02ac702509508795e011890020158147a202b0140162240a0158047a200983805622402ac700 (by decide)

end SolverB.Polygonal

namespace SolverB.Polygonal

theorem window_016 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 6097 128 :=
  packed_sound 6097 128 0x5c8900a1360d5650128cd014e1e08835c052e880a8cd005e0602835c012e880280e005e0600885605565002f428052190288560182040ac0800521900c00401820402c4781561300a1360118a01ac4780422d02904c016a2c19dda01422d00756a05584039dda0049a400756a0118a011c5b804e1e02b710156a2c12a0a834e1e00b8100d18a00abc8015a0c0078660918a002bc800539602b01a196a2c02c07815396007866051a9c12c0780521802786601682c1aa0a81521800b810051a9c0aa0a80598c04b810011a9c026cf01529702b90e01682c126cf00529700b7100d78100afc004598c00b80e0d781003000015e8300ab2409682c0300000462704b71009387401e19035e0306ab24050ea80afc003462702ab24010ea802e4187462700b71001288801e19025e0304b80e01584402fc00240ad04a82801761009e19015e0302b01a0d761001e19005e0300983e055e3812fc00040ad00983e00feb80a412013db004b01a08feb80241200 (by decide)

theorem window_017 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 6353 128 :=
  packed_sound 6353 128 0x5b8e0090520516b002e0681519c0890520112b40ae0680608502c00c0112b402c0982608500af280188080b140813fb206a92e1588080314080561602bb14054a6c0ac0980561600bb14014a6c02651803fb204954a0d782402b4a81519c04c00a09289802b4a803fb202a92e117e180b0c1023fb200c00a057e1802c4787519c00c00a0166400b0c101620102954a056640030c100620100954a0108bc02dc6035e060ca73011683c02018054a2506b024056244123d403462a04b024013e7812dc6025c890aa03a0d62440ac4786462a02a92e05624402dc601462a00a92e013e7802dc6004a2502b81604e8dc023d4014a2500b816016838123d4005d8804a03a053a7c0b001835e0704a03a013a7c02611025d8802a73001683802e05035d8800b51a05565022611015e0700b51a0158500a61100569304a82e01585003001814ca104bf080186000b00180569302904c118600020180056930088560d6a2c2ae05004ca100835c092e881280e02 (by decide)

theorem window_018 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 6609 128 :=
  packed_sound 6609 128 0x620508ab3405783402356824a2902ab340138900b200844a2900b820053890023568155980cb8200158640a356805f8a02b91e055864022d7015f8a00b91e018e081a2d7004ea302c0120112b43a01a004ea30081660d7830129ce02589500c30c058e081320082620502c30c0178300a9ce016205008166097830029ce005e8b02a836098e0803200805e8b008166055e580b004026204068166015e5803043824e2302a8360168480b004014e2300a53a01684803004004ba602b02a018a0c13043804ba600c8000916b02ad48806204029052158a0c0a81001620400c800058a0c02810004aa700c8000168384201980559804bd1210f8d40a6128047aa06c00a18f8d402e07015598029052114a6c2ae0700559800c00c1172340aa0d015a1102bd120d723402a0d005a1100904c2516b01a7d00156170090520d7e182a7d00047aa00bd120912b41a21700549900af280d16b0130c1055e0a00bd120588081a80f815b8e02bd120116b00a80f80 (by decide)

theorem window_019 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 6865 128 :=
  packed_sound 6865 128 0x579a00cd020578400adca00660200cd02017840028d10149ac00b8260518c0028d1004e2606b826017a3c0275284569b02c1160d28ac1221901569b009850111eb80a21900522102b32c0d1eb8029ce08522100c1160928ac03006014e26029750151abc03006004e2600c11604eee822a0f015d9000c11600f8e00aa0f005e0f02b32c04f8e002c0c025e0f00b32c010ec80a752816208029750110ec80275280620800985005527402c0c006287009850019800130058241b400c80804eee8132418140b500c8080198000b24180539e02ad321198000300580539e00994e04eee802218805a1406994e01881c11e1c83658006a0440d86200aa0e81561a04975005862002a0e805a1404975001881c02e0881561a02a04409468012e0880561a00c806056a4c131c2005a1400c80601468009e1c80658000a044014680024d5014a2906ad32016a4c024d500462e02b8200d783412ec701462e00915605487c0aec7004a2904915601487c022d703 (by decide)

theorem window_020 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 7121 128 :=
  packed_sound 7121 128 0x5e1302b136098e2803204815e1300955a094e8803204805e1208b13605981412418005a1808b1360172540b2c301678204955a017254032c300618c08af3809981402a1080678202d00205882c22fc801678200d002017a3c3afc8003e3a06af380108d812457805e1204886801685c2b007805a1804c7101108d80a3d8005e1202bd220908d802c0d805e1200a8400d784032259825a1800bd2205882c12417823e3a00bd220118c41a25981618c00a84009882c0a259805a9700836c09882c02417804da806a8400518c412acf00660306a84001666011e5d82608d04836c0118c40a615014da804c7100118c40261500608d02c80e01666001e5d80608d00a93e0196100adca044da800b828059610033c001660300b82801685c033c0004ca902b8261188280ae49814ca900787609882802e49804e2702cd020d78401b144804e27007876059214128d103579a047876017a3c1b20301660204cd020992140b20300579a02994e19921402dca01 (by decide)

theorem window_021 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 7377 128 :=
  packed_sound 7377 128 0x599c06a05200f8f402f4a816a0104d00a059e1802f4a803fba0cd00a0132b40b4c1016a0102c8180132b4034c1006a0100b03c0978541b24580599c0290640598201340203599c009064019a1c12ecb016a0006b03c0198200aecb00589d04c024059820034020246330ac024019a1c02d4c85589d02c0221178540340201589d00d10605824403402006a0002d1060122c402814016a0000c51a0d58801281400423800a34c05883812d4c8446b302a34c0158800a8538246b300c51a0958800221a845f9202c02209883802853815f9200c51a0568681285380522502c51a015a7c0a41805522500c022015a7c032050242b700b82e05686802d4c823fba02b82e0102e403205013fba00c31c08f6f003205004633009d5205a2041ad4c806489009d520166603a21a81561f04c31c018e281a21a806606029b5405a20413342816606009b540108d82b34280561f00d00405a2040afc8043e3b02d00401a20402c0e013e3b008868118e280ac0e00 (by decide)

theorem window_022 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 7633 128 :=
  packed_sound 7633 128 0x668b02c7200508ec0324588668b00c720017e5813404026a0406c81e05569013443825e160ec81e017e580b40401660b06c02a097e5803404006a0404b53a0956900344380522806c02a0578600a01e046a0402c02a017860033c4036a0400b53a01aa0c0255882660b02d8000152940320685660b00b33c097a5c0255881522802887009a80c1a55880522800b33c056e682b3c401638e08b33c019a1c3b3c400698404887001a80c1340380628f0ad70009489c2201e016984028f6805a80c0a01e006984008f6801a80c0300a01621008d7000138b01b00a004a310287700946a00abd0024a3100c1260546a002419825c9902c1260138b012bd0015c9900877001489c12bd000638e0081760538b00a419804faa0481760138b00320680621004a8480d489c02c0f814faa02ad42056e680ac0f804faa00ad42016e6802e0c82621000cb140582442a61701628f02cb140198240a61700628f00a84805982402e0c805e1600a84800f8f40a7528c (by decide)

theorem window_023 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 7889 128 :=
  packed_sound 7889 128 0x50ad00887601a81c2320901562602cf180948ac0b20900562600a84e1948ac0300c015e1b00cf1805a6201b00c00649100cf18013abc0b405814db004906c0d3abc0340580660b10d01411a6201304b804db002d8060da81c12ad3024db000906c09a6200b34682660e02c82015a62002ad301660e00906c05a81c02ad3005a2000906c012ec80b34680621404d806052ec8035c2006d8002d806012acc0ae0e806d8000b0440d2acc0300b81621400d0140558940300b80423c02d0140148a80360103423c00a75005a224026188148b500a750011ed80a6188045b804b044051ed803601026c8104b04401a818029548145b802d50a016284129548045b800a84e04fef813601006c8100a84e0162840ae4d83619400c820016284033c40641bc00c91e04fef8034038657a204c91e01884c02e4d82668b06a156057864034438457a202a15601983012e4d8157a200c81e0d08ec12e4d80668b049f580598300b404034a310c9f580198300344383 (by decide)

theorem window_024 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 8145 128 :=
  packed_sound 8145 128 0x522d06a35c0108fc0af4e804e3202b8400d08fc02817844e3200d01c09688c0a7d802522d04cb2409688c02a1504688d04d01c055e98127d801522d02d01c0158a00a7d800522d00cb240158a00354483688d00b840015e9802a15036e02089d620198440281782463a06b04a0918e433544826b860ac03405a8280a817815e9b0ac03401a8280281780463a04b04a017870235448054a906d01a099e380aa1500463a02b83e0d9e38025da00463a00d01a05b2140b6030054a904d01a01b214031ca026e0202dd020508f8034c5026e0200dd02012acc3b1ca0154a900b83e057870131ca005e9b06b83e018858134c5006a090298660178700a1de026a0900c82601787003602825e9b048b74018858021de016b8602857a05b804121de006b8600857a0176701b602805e9b00c52a01b8040aa14815a2104db0401b80402a1480659002906c1576701304b84659000b1460518e40b00c035a2100b1460118e40320902660f0088760576700340583 (by decide)

theorem window_025 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 8401 128 :=
  packed_sound 8401 128 0x6e0700d022097e780b0cd05679200df08057e780380181669306df0801c6000b801804ab70ad02201c6000314c8362190ac03a0598500ac5382669304c03a01985002bd4035da006d31c09886802c5381669302a85811688c3ac5380669300d31c0532d41b14c815da004d31c0136d01314c806a0d02cd2219b81422bd4016a0d00a0620936d00abd4005da000e0021136d002e11005e1f04a0620532d40b408015ca104a0620132d403408005e1f02c0341dae28030cd005e1f00a8580526e013604805ca100a85801b8141320b014ab700ab540526e00b20b00621900ab540126e0036c30046bb04d01a1db8140320a846f8202e00205925402a55816f8200e00201aa2c0aa558046bb00a55a0daa2c035448643be02d8100958a40320a8343be00d90e0907000380003661204d810056a8c02f4e83639602d81001b8101320a82639600d90e0158a02380002661200a55a01b8100b20a816e8302cd2205b8100320a806e8300cd22019e382b80000 (by decide)

theorem window_026 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 8657 128 :=
  packed_sound 8657 128 0x6e0a00dd1205c8081a81a00661700dd120166a01b04f80708504d12601689c22e12816a1006e00c05c80812e1280708502e00c0166a0128d900708500a85e01c8080b940816a1004b05401c80803940805e2202a1660166a00320c835e2200cf280562a413409826a1000cf28018e680b802056a8f02d8180d8e6803409816a8f00bd420562a40340980621c02bd4201689c0320c81621c00d8180958b00320c8053ae0abb4409a83c1b645826a0d0ed818058a6c0a55c8256ab04d818018a6c03645816e070abb4401a6400b6458056ab02917609a6400255c8056ab008f7809a83c0b2cb02720006917605a83c022df026d8808917601b820032cb01609d068f7801ba1c032cb00720004c03c056898122df00639610c03c0198540b80200720002e106019854035c600720000c83001689802dd200609d02d816017e781b60486609d00c92e0518f41241d8153ae00c92e01c6001a41d806d8802b8460518f40b6c3066d8800b8460118f40380182 (by decide)

theorem window_027 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 8913 128 :=
  packed_sound 8913 128 0x748100c33c1d86800ad5483562f00e012098680031ce056f8a02d720114acc0a61d036f8a00e012054acc02d5482689506e01201a84c0b24d8351b402c83615a84c02d548151b400e30c05ce0812d5480720502e30c013ed81261d01720500d81e0dce080a61d00689502d72009ce0803a0080689500907c093ed80324d805fa202d7200578900ae13045fa200d7200178900304f865a2904907c0119000b1ce025ea304d81e011900037c4045a2902c0420562a43b1ce015a2900c04201a8480b1ce005ea300a06a01a84802c15836e0b04af5801b6300b5488149bc02c83605b630035488049bc00c83601986002e13016e0b00a860051afc0ae130045c002a860011afc02c158145c000e7000d9a5c02c1580659806d12611b234137c400718404c33c0972940b803806e0a06e7000972940301002718402c33c05b2340304f83718400c33c01c80c0301001659802e7000166a02301000659800a7600558b02b40a015ba600a76001a83c3340a00 (by decide)

theorem window_028 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 9169 128 :=
  packed_sound 9169 128 0x738600d03205a85803a02805e2702d03201d8040a9da005e2700eb0401d80403806005a2c02d52a016aac1b012025a2c00e116016ea80b60903720804a866096ea80301201728704bf48116aac1301200720802a8660596701285b81720800a866016aac0a85b80728700d32c056aac03609016c9104d32c0196700360900661b04e80801d8000ba41806c9102957a0dd8000320f006c91009b74059274133cc04661b009b7401ae481a65d8154b10abf480592740a65d8058ad02bf480192740281b8158ad00957a05ae481281b806e0e02957a0138e412261826e0e00937c01ae480b7468154b1088d8205ae4803746806220048d820138e40226180629f06e01409a84c2b60880622002b05a09c224133cc00622000e01405b8341aed301629f04e01401c2240aed300661a02b05a01c2240340b80661a00e50a09b834136c701629f00a06a19c8180b6c700523400e50a05c818038038754b100e50a01b83403a0101748102d81e15a84c1ba0100 (by decide)

theorem window_029 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 9425 128 :=
  packed_sound 9425 128 0x6b9604e81001d810132108253b602e90e0138f013c000253b600e01a19d8100b210816b9600db2411d8100321080768300e7100d38f003c0000718c00e80e0dc82c0b60a80661e00c74019c82c02dd6016a1800e7100942e40add6004a4002e80e0942e402a1a804a4000e71005b8441b34e806a9700e71001d61013649844ebb02e80e01888c12c18014ebb00db2405d6100ac1800760302db2401d61003bc001760300b35c05888c03bc00060a500b35c01b844032cf004bbe00c83e1598741320f074abf00d8280523040ac5781563202d82801230402c5780563200d03405987403649815a2d02d03401be380b649805a2d00c7400dbe38038c503464306e01a05a2640a61e81720906e01a01a2640261e80679a06ad62057a9c038c502464304ad620188881285b85720904c74005b8400b8c501464302c74001b840038c500464300ab640188880380603720900d52a0dba3c03a0282679a00c83e05c2243a9da02738602c83e01a8580ba0281 (by decide)

theorem window_030 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 9681 128 :=
  packed_sound 9681 128 0x760704db242576b00a95c82758802d92e0576b00242203758800d92e01c8380a95c81760700d7300dc8380295c805e2b04ef080572b40bc0181748906ef080172b403c01805e2b02d73009e60002422015e2b00c54a059e780a42200748904c54a019e7803a05014a410ad73001b8500ba0500748902c34c09b8500275e80748900d82e059a7c13b42826e9302d82e0168bc224e1026e9300c34c019a7c0bb42817606009780019a7c03b4280622504f00405e2040a4e1005e2a06f00401e2040281d80622502bd5211b6501301384622500e90e1558d00b808015e2a04987e0958d003808006e1304b85811b65003847815e2a02987e0568bc0b847805e2a00987e0168bc034cd006e1300d1360dc82c2aa1b014a4100bd520919140aa1b006a1902bf482919140340e006a1900bd520538f02301381720c00bd5201ca2c0b0138053b606d13605ca2c037c8016b9606d13601d8101b7c800768306b858018e880b8078153b604e810058e880380780 (by decide)

theorem window_031 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 9937 128 :=
  packed_sound 9937 128 0x662300b760114ee803a0683760a00ed12054aec0b41001563702ed12014aec0341000563700cb44191f182360d016e1700f00c05e8081360d00738e00f00c0178b413a0681788500df280de8080ba06806c9902b76009e80803d40806c9900eb140978b403809834dc002b76005d82413212814dc000b760011f18132128062a700eb1401d8240b3d00149c402df2801d824033d00049c400f00a091f1802d58806e1604c05405de180b809807a0104c05401de180340f816e1602f00a01a86c2b40f806e1600b1660982a413cc1007a0100cb440dc6401374a815faa06b1660582a40b74a8076070ab1660182a40295c8553b612908a05c64002e17045faa04908a01c83c0b9c603720c10af6801c83c03251835faa02cb4401b6503a422055faa00c848019884139c6025e2a0ee02405c2441325182699c02e0240198840b9c601699c00d830099884039c600760706e81605c24403251806e930ae81601a86c0ae1701758804d83001a86c02e1700 (by decide)

end SolverB.Polygonal

namespace SolverB.Polygonal

theorem window_032 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 10193 128 :=
  packed_sound 10193 128 0x523d08c05a05291802e1900778a02c05a01a6801301605778a00e82001ee081a85f817a040af01201a6800a85f807a0504e91e01a68003c0404768b06f30c05ee0813e00827a0502f30c01d83012463827a05009b8401ee080be0081768b04e02c01ee0803e0080523d02958a01d8300246380523d00c84e09a2840301603768b0098860d98901bc04027a0406c84e05390413c4382622908c84e0168cc23c040159b40498860939040bc04007a0404e02a0d390403c438059b40298860598900b0160059b4009886019890030d5007a0400f80005ea0c024238058b502f80001a878135ce0058b500e02a0568cc139488066a302e02a01a8780b60d0566a300c15601a878038c903622900d8360168cc03a07025e2e02a07c0d5adc0af56835e2e00d53a055adc03a0701523c02d53a0196900ba0700523c00a07c099690038c90155b800ed120dd234038c900662304a07c054ee812f5681721102a07c0178b422f5680721100ed12094ee80b41002 (by decide)

theorem window_033 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 10449 128 :=
  packed_sound 10449 128 0x65a800e03201b87003550814fc202f11601331413550804fc200bb6405272013e4183759000bb640133140ae59826e9b00ef180d3314034d1027a0800f80809272002e59817a8700e32c0968d802e5980563a08f8080548fc034d100622c02f80801f8000be4180622c00e32c01f80003352857d8008ef1801e81c1bc0581721502a878118aac13c0580721500b56a05e6201380c0161ac06b56a018aac0b80c00563a04ad72118aac0335284721408b36c05e6200384b81563a02b36c01e81c0384b80563a00f30c19b27403dc20161ac02f80605ce480bdc20061ac00f80601ce4803e00867d8000a87805d83033a08816b9e04a8780188ac13a08805a3502d53a2178c013411815a3500ad720588ac0b411806b9e00ad720188ac0335280721400dd320d78c002c1b8266a30ee91e11ca4c0bac7016e1a02c85009ca4c03ac7006e1a00dd3209d8340ac1b804e4202c85005d834029de014e4200c850017abc0a9de00778a04dd32017abc02e1901 (by decide)

theorem window_034 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 10705 128 :=
  packed_sound 10705 128 0x798c00998e01e82c0a56480721804ed2201e82c03610815a3804f7100976d00361080721802f80e09aa8c0b80d81721800f71005aa8c0380d805a3800f7100198a40a82181729702f80e0198a40282180729700f01c01f6100b1d6027e0302d04c09f61003fc0017e0300b0740588b803fc0004a4900b07401e828131d6005ab702d04c01c66013d44825ab700e82809e8280ae1a8268a504c85609e82803d44817e0206e82805c66003d448068a502e82801f21412e1a8068a500c85601c85c0be03017e0204d84001c85c03e030058b516d93e09f21402a1f007e0202fd0205a888239ca037e0200fd02019e980b05782524002d93e019e9802fd803524000e8260db87023057816f9a06d04a09d8400b0578052bf06b07209d840039ca01759008d04a05da3c0b9ca006f9a04d04a01da3c02fd80152bf04b07201272022fd8006f9a02e82601a8880bc06026f9a00e03209a888034d10452bf00f1160947000bc060165a802e03205470003c0600 (by decide)

theorem window_035 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 10961 128 :=
  packed_sound 10961 128 0x721810f02205490c035d2007c8904f02201b8801be0501563e08d84609c8681be05007c8902e7300592b412624817c8900e73001b880126248063ae06d8460192b40b94c837e0602f31c0592b403f42817e0600f31c01b88003f42807a0d03000405c8680394c827a0d010004020204034140263ae03000211ba7c0b94c8163ae00d34c05ba7c0394c80563e00d34c01ee280b41400662a08b86e05ee2803e04816a2504b86e01d6500be0480761304b17601d65003216816a2502c0640586c013216806a2500c06401f8140bec300761300cd5211f81402b5e817f820300020586c002b5e807f8201000201d25413a0b006e1f02b0741978d012adf006e1f00989005d2540b80e00662a00989001d25403bc80172970aa7800578d003bc800761206a7800188bc03c0781798c06e1360158f413c07805a3808cd5205ae88131d605761204cd520158f40a6e302798c04a1860158f402564827612029f8801ae88026e301761200998e0576d0126e300 (by decide)

theorem window_036 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 11217 128 :=
  packed_sound 11217 128 0x5a3c00c86001f824132d701749900fb140598b41b2d7005cb900fb1401f8240c0c1037a1000c95e09f82404002057a8f03000a0998b4137d0027a8f00c95e05fe180c0c1025e3700c95e01fe18037d0016aa703000a0198b4037d0006aa700dd420dce68040c100820100f81805f8201bb4a82761600f81801a6a013e45817e060edd42095ef813e45804dc80ad84811a6a00bb4a80719c08dd4205a6a00315881820006dd42015ef80315880623108a08c05f820040020277920aa08c01fa1c0365184820004f0240968ec040020167aa07010605a89c0400200820003010601e24413acb01820000f024014f080bacb0067aa04d848054f080262485719c02d84801e244035d204719c00e03c09d854036518267aa00f51a0d2f2813e0504623100e03c05c86c0b651814dc802e03c01c86c03651804dc800f51a092f28032168666ab02d05205e83802f5a8166ab00d05201490c12f5a80709d00f51a01c8682262483779200d8460d490c0b5d201 (by decide)

theorem window_037 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 11473 128 :=
  packed_sound 11473 128 0x7e8b00e83805d86402c200065b000e838020a0c1adde004e4a08f72001c2840c0040181840ad75001c2840400400820404f81e020a0c14043807e0b07080009c8782355482820402a888060a0c0a66585820400a888020a0c03554817e0b05080001f6300b554806fa202b87601f63002be0016fa200c06a198acc12be0007e0b00f02a05d86013fc4024e4a00f02a018acc0b416017b8e0ae042058acc03416007a100ce04201d86003fc400818404a58a09c87804003807a1107070009da5c0bcc902818402a58a05da5c02c1f81818400a58a02080c02c1f807a1105070001b69013cc90060b5029d9205f8242a7e40060b5009d9201b6900a665807a1100f1260db6900361301749908cf58057ed80b613006e2304cf58017ed803c0a017b8e04e33c05b29413c0a006e2302e33c01f82032e1d006e2300f12605b2940b2d7037b8e00f12601b29403e0681721d02c86009f8241be0680721d00c06a05ce68232d7025db800c06a015ef82b15885 (by decide)

theorem window_038 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 11729 128 :=
  packed_sound 11729 128 0x72210508060dd6700381200761b0500141206200bc0c01722102e1460a062003c0c0072210108060a081c0325980761b00e146056304041c2017e0e00e146020818241c200858003080601571013f4680858000d05c0d68fc131da0056c30100140957100b6148053c604c36c0d571003416086e260500140568fc0301c0153c60300140202240b01c0053c600d05c06022403bcc016e2600d05c0143240bbcc007a1400c8660143240420102739e00c36c02081803c0b8168ad05050a01ea4c03c0b80848102f8200de84c2420100848100a0920da8ac0ba0e8068ad00f91e0da8ac02a2281749912f82009f83022a2280729f02a0920998c00c04385729f00f8200598c0036d30165b008f820015ef8536d300799402a09201e84c1341606799400f91e01b89414004047e8b06eb3409e84c0ac200365b006bb7405e84c02dde037e0b0abb7401b89403a08917e8b04eb3401f8300ac200265b004e04405f83002dde027e8b02e04401d8640ac2001 (by decide)

theorem window_039 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 11985 128 :=
  packed_sound 11985 128 0x71a400af8805e6600be0907623802af8801e66004203016238010d0209a8b80420300663302f0340a1214040c5036633010d0205e85c028e5028602010d0201571042766825a4100f03401e264128e501524908d55a05b8a01a8e50062b702d55a01e2640a7668062b700e93e05e264040c500820902e93e01b8a013f4687820900e7400dbe980bdca017d9008d35c05be9803dca00838602d35c01b8a00420281838600f8260578f00420280663206f8260218040c005855249030b0402180402e1f02524900e74001e8580b812056a2d02f52a09e85802e1f016a2d00ff181188dc02e1f00663202f52a05d8700c00584663200f52a01d870033d8017d9000b0840dd670233d8007e0f02c0720a022433615017e0f00cd620972f41361500769b00c0720559101be0902761b08c0720172f40b812036ca904cd620172f403e09017c9104b08401591013e09006ca902ff1801d67014005816ca900d05c1559100c005807c9100e1460d59100381201 (by decide)

theorem window_040 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 12241 128 :=
  packed_sound 12241 128 0x6a30031002094b2c042c3006a3000c77006181403814006bae00c77001f2541be0b028782011002020a2c13ccd01820c02b08a01492c1bccd00820c01090e0e0a2c0be0b006aaf02c86e0a0a2c03853806aaf01081009f2540ba11007a1900c86e05f2540440003761f00c86e01492c0b7d4027e1207081001492c02edf0474a103090e020620537d40174a100c1760218100b7d400868302b97e1218100440001868300bf7805f8442c400007e1202bf7801a2c40a826057e12010d0219a2c403813817b9600fd2205b8a03b81380722404fd220169080be0a8162380aef3805690803e0a80722402ef3802082822edf00722401001c09e85c2b01d8171a408b97e05ca8c1301d80761e02b97e01f8441bc0d80761e01001c01ca8c0bb4e82808d02a89009ca8c0321b01808d00fb2405f8441321b00860208fb240178f40bb4e80623806a8900178f4036558171a404e0442df8440365580663306af880a0828028260071a4030d020da8b81414480 (by decide)

theorem window_041 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 12497 128 :=
  packed_sound 12497 128 0x8a0003110601c6a003ecb028a0000e05401de78341c60161bc04a89601c89c141c600860707081605f85413ecb0061bc03081601c89c0b21c8161bc00eb4405c89c0321c80860704eb4401f8540341a01858802b08c11d8841341a00858800f83005b6b02b4d901860700f83001d8840b4d9006a31070f0805d88404401817f92050f080226000c40180789d04f92e0226000335a847f9202d166057afc039d2037f9200d16601f8501c20485789d01002205c8981aa25036a3101002201de781b9d2026eab02b08c01f850142c3056eab00e8460dc898139d2016e2b09031c09f8500b9d2007e9304f03a0df85002a2501820d05031c05c89802a25007e9303031c01de780335a807e9300e84605b6b0032db02820d00e84601e8680ba110558c502f03a05e868032db0158c500f03a015f180b2db0055c8050810155f1803d4c816e2b02c7700e0e2803d4c806e2b0110020d88e80c2048055c800b08a0d88e8040478154c900c770094b2c0c04780 (by decide)

theorem window_042 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 12753 128 :=
  packed_sound 12753 128 0x76a300c37c019ed82c00a037d98070d1209aacc0bc4f85860a02bd820daacc02fe002860a010d120628081c00a027229030d12019adc2afe001722900bd82099ed822fe0007d9803100c0628081400a007d9801100c01d2941ba1301888500bd820228080ba13007e1703012602280804540807e1700df5805d29412c24006e2e00df580198e00bc10017a1d02ff280d98e003c10007a1d01081811d2940301f8073a606a890319ed80ade200821002ff28099ed803c4f81821000d06a0d9adc13c4f80828f02ff2805ee681c00982828f00ff28019adc0b21d0173a602d06a099adc0321d0073a600d86005ee681400980762206d8600206401c245827a1c06d06a01ee680a867828a0009081801ee680424581762204a59a06064014245807a1c04a59a0218201286780762202d95e0606400be0c80762200d95e0206400321c847a1c00ed420a182004402026eab0d11060a1a1c03ecb038a0004ed42058ee8044020161bc06ed4201ea6c0440200 (by decide)

theorem window_043 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 13009 128 :=
  packed_sound 13009 128 0x878a011012062e081b41c005a480110120177101345b837a9f02e8500d593013e4d857a9f01130c0577100c60082819401130c0177100345b828a0500e85009593004600817e1710bf783a2e0804600805ac704e85005e6801345b8057ca06e85001beb80b3dc025ac703002c05beb802fe0075ac701002c01e680033dc0157ca04f83809d894033dc00809503072005f8602b61903809501072001e87c0c2070557ca00f83801e87c03e4d8256cb01081e0153340b6190253ce02cb7409533403e4d8153ce00b0920d474003e4d806a3408cb740588f813619006db002cb740216300c148826db000b0920a16300440383860b030d121588f80414881860b00b092057afc54148806e2f04b0920198e4144038277a20317000df860143c40177a200bd821598e40c3c4006e2f00f8360998e404403806a3403170009f86004207016a3400f83606280c0c20700898400f83602280c03c10058885091700021234038d50176a302c37c05aacc138d500 (by decide)

theorem window_044 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 13265 128 :=
  packed_sound 13265 128 0x8a8700f83e0238001385781722d02b79001f6702385780722d0118080238000c6418075a804af980a380003d5080821506b1960596f0242090175a802b19601a8dc0c2090075a800af9801a8dc02ae701849103032c020e4822ae700849100a99e01f6701296880821502b88e05f2742434683821500b88e01f6700bc1202762700dd6205f67004601057e1b04dd6201cea81bc1201860e030d122996f00bc1200860e00db640996f004346817e1b00f14609cea81434680624000db64060e480c208828c8108db64020e4803a1483722c02f14601cea80420881722c01101405f274042088063be0310140222240ba148263be00c08402222403fcc02663b01150a09b8c40ba148162bf03101211b8c403a148062bf01150a06281803fcc007a2007150a01e87c342c7008c8103130c1218340c601008c8100e05c0a18340400b807a2004d56a0983040b21e807e1a02e05c05830403c11807e1a00e05c0177101c403877a2000d56a0159301b41c01 (by decide)

theorem window_045 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 13521 128 :=
  packed_sound 13521 128 0x829702e062121e3823e10808297010b2405b8d00ae24816a39010b2401b8d002e24806fb202c8800618440bf4e816fb200c88002184403f4e8079a406e85801692c0335e806eb305082809f8742341d82762710e0620a1e3813a55826eb30308280618402341d816eb3010828021e380b41d8079a402e062021e3803a558079a401101a05d8a02c249808a0907101a01e88c13ecf005e4606f04c01f874130220162410b003405e88c0b022008a0905003401e88c044c5015e4604e8560df874044c5008a09031b040e18400b0e1028a0900f74012184004602825e4600e8560a1a3c0b0e1018b86031b040a1a3c030e1008b8600e8560608581c602806bb602e8560238040c406026bb6011b040238040361a837f9a0511160969280c406018a0806f74009692804406007f9a03111605d8a003818017f9a0111160208580381800624102f74001e8881361a81624101052a0638001b61a808a0803052a01e8880b857828a0800f83e05e8880464182 (by decide)

theorem window_046 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 13777 128 :=
  packed_sound 13777 128 0x65c004df6801f8800b81983663f09003a01f880044080165c002f54a05d6b0044080065c000f54a0238102c447818a0c06d07a0216500c4478064c1031810121650038198164c100d87005b8d42381980861302d87001d2b40b55c85861300d96e0dd2b4036db018a0c02f34c05a8e81b6db008a0c00f34c022a2c0c0cd01663f00d96e0a2a2c040cd00821905181009a8e81355c84723002d96e05b8d4143c801723000d96e01a8e80c3c800821901181001a8e804407818e8305190e01b8d4044078072af0501360a38100bbd4038e8302b09c06381004800018e8300b09c017b1c0c8000072af010136017b1c03bd4027ca10117100d890c0b55c81898c01180e0d890c0355c80839603101a1a282c03bd400839601171009c6c00ae2484762a01180e09c6c00420a8158cd0517100618442420a8059cc03171001ee880bc138159cc01180e01ee8803c138058cd00ed520636100be1082821800ed52023610047c0018e03010b2409c8bc047c000 (by decide)

theorem window_047 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 14033 128 :=
  packed_sound 14033 128 0x821c0310240e283c0400f81821c00c58a0a0a6c1400f807aa701092e15d8b4145c602819c08c58a060a6c0c407896db802c58a020a6c045c6016db801102405d8b4045c6008e0707102402086c23958846a3c0518160222440b063818d8804e7600a224403063806a3c02f05405c8c80afe4016a3c00f05401c8c802fe4008d8800e76002283814801828e0700fb4405aee80ae6582819c00fb4401aee804801815a4d0b1f0802283804801808e0609151a06460002e65808c8907151a02086c039588064c10d092e01f8840460502869308b59a019ef823023818c8904b39c0218501b0238065c00aada205792414605008c8902ada20242041aa69808c8900df681179240c742825a4d07073009792403221038e060320040a18500c742818e0601073006185004742805a4d0507300242040b22102869303200402420402c2782869301082e059ef803221015a4d01082e01fe780322100861309003a09e89802c278072300adf6805d6b01440802 (by decide)

end SolverB.Polygonal

namespace SolverB.Polygonal

theorem window_048 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 14289 128 :=
  packed_sound 14289 128 0x8b8e09083601f890044c90174b1031b14160878044c90074b1011d1209773013222808e0a02f15611c8cc3365d808e0a011d120577300bc16027ea3011d1201773003cd5019085051b1411cec80bcd5005bce03200c05cec803c16005bce01200c0157501460682908500d8760e48080c940818b8e00f1560a4808049408057d201200a11575004606807a2900f15605f69003a1881861700f15601f88443a18805e4b02d8760638241420d015e4b00d87601b8e02420d007e23031b140238240c010017e230110241a3824040100071b401200a09c8cc1b45f80849900cd820e3e180c8c102762e01200a063e180404f81565303200a01c8cc1404f80565300cd8209b8e0148c100920101102415c8cc0c409807ba604cd8205c8cc03b5681861604cd8201b8e003b56807ba602c58a1189180bfd0027ba600cb840589180434a82861600cb8401f88433fd0017a280118161226400bfd000821c04c58a0e26400434a807aa7051f0816283c0be1280 (by decide)

theorem window_049 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 14545 128 :=
  packed_sound 14545 128 0x6e3b03201201c8d80c20e806e3b01182001c8d803025816abf050d32024e081302580920503230c01e8ac1bf5280920500f7501a4e080ca00816abf00e56a0a4e0804a008074b10edd7219e8ac13a19068e8b04e56a0638300c80403889506e56a02383004843838e8b02f84e19e8ac03a18888e8b01102c0559540c80402889505102c015954048438267c204f8500606800c80401889502f850020680048040088950100440a1864048438067c201280009deb80c60687920403004405deb8037dc039204010044024a0c045488366c3012800022848141ce04723502f05a09dabc137dc02723500d0820a28480c548825a5008f05a062848037dc017ea30af05a01dabc037dc0063c604d082021e58045488074b108f7500587201ba190263c602f7500179300c1ce0263c601102a01793003a19017ea308dd7201872013a19005a5004d878023234141ce007a290af84e0587200c607005a5002f84e018720044c9025a500108360632340322282 (by decide)

theorem window_050 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 14801 128 :=
  packed_sound 14801 128 0x869b04b0aa02580003c18007ca90ad87e062e482c80582869b02d87e0246201c40c04869b011f1802481c1c805817e2708d1860189281c805806e3b0ee07402462013c57818a1505132c02481c13c5780958006cf880246200be15028a1502e868164620049c2028a150128060a481c03e1501958004bf9815892803e15007e2705280605c2e40c9c200958003280601c2e40440c00958000b8a00e2e481420f027e2700c98e0612741c44b817ca902c98e022e480c44b807ca900b8a00a2e480420f00822100e8680e127414608818a1406b8a00599141460880839e08b8a00212740b1648057d214e8680a12740361f018a1404eb640999140361f006abf0ae86805b6f01420e848a1402e868023834146c7018a1400eb6401b6f00c6c7008f8a06bf9801b6f002f6681839e04b99e0a383402f66806e3b06ff4805d8c414a0084839e02ff4801eaac0ba5981839e00b99e01eaac03a59808f8a02b7a001d8c402ce9018f8a012012064e081ace900 (by decide)

theorem window_051 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 15057 128 :=
  packed_sound 15057 128 0x624c0318280e48280494481624c00c09c09a90c04944808e0f0f132c21e8bc046498365c802c09c060a8c04a030165c800c09c0252140ca0300879a0d1828065214046498296020318280226600b422069602012d020226600464981723903004c0d8f280464980723901211616285c0bdd6045a540108400e285c042cf0176b305004c09f8a4042cf00664702bf98263840145ca03664701004c05d6d01b75e8176b301004c0238400b75e805dd0050840063840045ca0280a5050840023a3c0b224815dd003093e0a3a3c03224805dd001182609d6d00c5ca0080a501093e05d6d003dd60059d403093e01e8b80420f0759d401182601a9080480601920806f8560a58002480600879a05211605fe9813560838e0f0721160212743b42202879a02f85601fe980ca4183879a00f55a01fe980342201920802e0741189282b4220092080110320618701356081928701103202580013560808e0f0128080618700ca41818a1509280802187004a4180 (by decide)

theorem window_052 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 15313 128 :=
  packed_sound 15313 128 0x978203300206365003e17029782013002021a7c0c60b03763600c39c021a7c03e17018e1300ef6801bef803e1700822508bba409bafc1460b0285a006bda205a90c3b62101624d06bda201bafc0b62100918c08bba401bafc0460b0085a004c89601f2b40bb5a80624d05034c01f2b4047c80085a002e07a063254048078185a000e07a0179441c80780624d00e87002482c1c40e01822502e96e0de6c02c40e00822501113609794412c2b83861f00c09c1a482c14053817bae0111360579440c05380918c01113601794402c2b828e1200e96e06482c03e168269c406e96e0256101ac2b819603071d22020a8c2ac2b808a1807271005992013e168069c4052710025610142cf06960305280e0199200cbc00269c402e7700199200381e0369c401201c06561004bc001960301201c020e880cbc0008a1800f064060e880381e02908d00f06401e6c00440d818a97032d021248281440d808a9700fd5205a90c1381e00822400fd520248280c21080 (by decide)

theorem window_053 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 15569 128 :=
  packed_sound 15569 128 0x94890b0d420642440c6cb01920d0d0d42024244046cb00899c06db8405695c1b81f8174b908db840238540b81f806a450cf06a02385403a1d01899c04f95e0206a00ba1d008f9207251a0a06a00366180899c03103c0e483802e2a80899c01251a05695c04b42848f9205251a02188034ac30674b905103c0a286c0ca05028f920320220a286c04251838f9201103c05f8b024a050174b901103c021a7c34a050094890320220262041c25182948900d38c0618802cb4282889d02d38c01f8b01c25181889d0130040a62041425180960600c89805bafc34b4280920d04c8980262040c1d2037faa033004026204033e4017faa01173001f8b00b3e400920d00e07a19f8b003cd901978209182e064e2813cd9006a4503182e022868141d2016a45010052064e280c1d20071bc030052024e2804a048171bc0108460a286804a04807eab00c39c0e581413265807a310308460618800cac3017a3101084602188004ac300763604c39c0a5814047c804 (by decide)

theorem window_054 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 15825 128 :=
  packed_sound 15825 128 0x7e2f00d09401eec81c80a00938e00eb740216901ca06816e430321260658241ca06806e4301212601eec814016016ac7012b140a169014016007a3402e57a11eec80c60d027a34012b1405eec803622829210052b140216900460d018a1d04e8761258240460d00921003015605a32403622809210010156025e180c213008a1d01300a065e1803e1881928f01300a01eacc03e18809a0103251a1d973014cc1009a0100e57a0612940b820018e1606e57a021294038200062cf07281805973002e2b019a000928180193340ae2b008e1604e87601933404a458062cf05004c36582014015828e1602d092062e680c74a828e1600d092022e68040158162cf00f95e165820040158078b50331060a5a1c0474a8078b500d8880e48382c60c80822803310605735414c0200822801310601ded8137e0019a0000d8880973540b7e00086220320240973540440f80862200d88805ded803ed70182a702d88802424413ed70082a701202402620433a1d03 (by decide)

theorem window_055 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 16081 128 :=
  packed_sound 16081 128 0x73be05005c01894803dda009a01131b340608ac14c040173be031b3402386414c040073be0127200208ac0cc438099840b281e0608ac042d3009a0403281e023864032e7009a04013800066a0c04c03845a590d380002563013c1c0287a20b18380218940c64d82960b04c7a002189403c1c017a340f104402563003c1c00960b02f36c05c7000464d80960b00f36c01f8c00cbc402998406c1a601f8c004c03826e430cbfa8023e5804bc401763a06b9ae05c30404bc400998404b9ae02680c14c038087a207202a01eec833c5b80998402c89e06680c0c8c903998400c89e02680c04a0685763a0337000238600b62286763a0110420e3860048c90287a203084e0a08a80480a0487a200eb74123a5c0c8c901921105084e063a5c048c9007db003084e0228780c60d057db00110420628780415481921101104201973034154805a5900ed7201eec824a06837e2f05153a0616902480a02938e05153a02582424016037e2f02d09405a3242480a01 (by decide)

theorem window_056 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 16337 128 :=
  packed_sound 16337 128 0x9d8000d09a0236700cb468160d501350a12367004b46805dd8031146117b5c038e1005dd8013014096f68044d1008e1b02df880de6e00c84b808e1b01301405e6e003e598684a90530140262240c412018a2102df880a622404412008a2101350a0a5830347cc0384a900df880668180ce0102724102df880268180401782724101350a01e8dc0ce01019c8103114601e8dc04e01009c8100fd6205d8f004017805e5700fd62024a4c0c7cc0077ba02c89e224a4c038218277ba0128200e0ea80480b818b9e04f8680989482c80b8076bb05291e0e484c23821808b9e02f86806583023a1f028b9e00f86801d2f4242148176bb0128200608ac2c214808a2005282002484c1ba1f00862602f0720258301c60e80862601291e01d2f41cc04048a2000d1960e484c13e5981919401005c0e583013e598087a20f281e12484c0c352818a9f02d1960a484c04352808a9f01005c0a583003dda02968b02d19605d2f4042d303968b00d1960189480bdda01 (by decide)

theorem window_057 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 16593 128 :=
  packed_sound 16593 128 0x9a0901203405bf18036250089a40120340218a40c255827fb200f1760618a404e02819b8600f1760242640ce02806dc8053b0406426404255806a4c033b04027804049ca006a4c01193e0a6620338e1076dc80128260648581be1b0369cc09282601f6d01cc05856cc903193e01ab2c1bc1d836cc901252a0e485813e1b02960f06e88009f6d013adf0395900517400e48580be1b016e4704e88006485803e1b00959002e88001f6d003c1d81959001252a05ab2c03c1d806e4701252a021e980badf01960f011740061e9803adf0069cc011740019b3c1cb46857a3807055a0238700b8e1057e3303035c0e387004c05827e33012f1805c9080c84b857a38052f1801c90804c05818e9b03035c09796004c05808e9b00f8681d9b3c04dc2037a3801035c061a9c044d104949101035c0266200c84b8464d102df8816662004dc20264d10138060a681c038e1039d8004d09a098f4804dc20160d505380606367014dc2009d80033806017b5c138e102 (by decide)

theorem window_058 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 16849 128 :=
  packed_sound 16849 128 0x961205006419cb0c34414008e1f02d59a09dafc13f5a808e1f012d2209b9241461100961200d59a05dafc0c3d4048ca104d59a01dafc04453819396032d2201b92404453809396012b241189580bedb018ca1011f380d895803edb00823001301c09f8d41ca0a8075c000f770125e382b3e8015e5a01301c05f6d0433e80082af05301c01f8d41421681988d031f380658441c21680988d011f3801f8d40c3d40082af00cba401f8d4032698162550b2b240658441326980763f032b240268280c80d80763f00c5aa06682804d44818e1e02c5aa02584404d44808e1e00f77002721413427818a2400e08c01cb0c0b427809e0205006401cb0c04e03009a09093b041672140474e809e02033d02065e380bd5c819e02013d02025e3803d5c809b8609301a0646600ba208070c505301a02466003c1e0162550520340e02c403c1e0070c5030b5406485c0b02b8270c5010b5402485c04cc50162550108580642641ccc5009a0903085801bf180b02b80 (by decide)

theorem window_059 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 17105 128 :=
  packed_sound 17105 128 0x66d30107600622a40ba6182909d0307600222a4039e203909d01331c0658500ba618163d603331c02585003a618063d601085e09a93c039e2029a0d01203a1183640c94c84969301085e058364039e2015fda01085e017770039e2009e830cc0b2126e280b82401665305203a0e6e2803824009f820740020e3e780ce048066530318460e3e7804c0801665301203a0a486804c08009f820540020a78140cec30086ab05203a06781404c47809f8203203a0228980c94c809f82014002022898044538686ab01184602525423e1c815e5b02c0b2026a2c13e1c805e5b00f07c01e8ec248cd039a0c01154a066a2c0b42804823101154a026a2c04a0b0279bc0138100a78101c8cd02724503390e0a16b00ca0b0172450138100616b004a0b00961209381001a9380c8cd007e3603390e01a93805000027e3600db9406525403428029e8302db9402781005000019e8300c5aa19e8ec05000008da000d59a0ddafc1b428008e1f052d220db9241c41401 (by decide)

theorem window_060 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 17361 128 :=
  packed_sound 17361 128 0x72c702c8ae063294050020372c700c8ae020acc04a0c83625902f57a0e78200be1d076259010f5806782005002028e22090f58027a1c04a0c82862e02f57a0a683c0d00201862e01410606683c0500200a20003410601c91c1ca0c80a20000f57a024a6c1c415818ba60128301658542441580921c03381609c91c14dc601921c01095e164a6c14dc6009e0707381605c91c0c612818e2203381601c91c04612808e22013f080e4a6c05001839e07051d420a86001cacb019d8803095e12585414acb009d88011d4205fed815001829e07011d420258540b9e2067642013f0806585405001817a3d033f0801fed805001807a3d0128300a860003be0016bce0110540e26a013be000625805283005fadc14c080697920528300226a00be1d03625803095e0626a00362683625801095e01fadc0382405979201292e01a3440be1d02909d07105401a344036268266d305302202289c0be1d0163d607203c02289c03e1d0066d30320342e38840362680 (by decide)

theorem window_061 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 17617 128 :=
  packed_sound 17617 128 0x9e0a06f0840272340be1e81a08509105a0a723403e1e80665606cfa8165860049ce009e0a05105a05f8e43b6e70196170b105a025a5c0b6e7009e0a032836065a5c0405b819e0a0128360228a80c05b806656033d120228a803825816656010f581de30403825808ea307400c0638900d14082a08503400c0238900356881a08500cfa80e88080b5688085b003233c128808051408085b001312609b9340cc0a008ea302cfa809b934044d5038ea301312605d7101ba2301959801312601f8e42ba230084b104cfa80232942b36a81961702f08209d7101336a80961701233c09d3141c01b8084b100f08205d7100c4d500724804f08201d71002f6e829a1003233c01d314130ed019a1000fb74060acc230ed00724800fb7401d3140af6e809a8f00f57a15d31404e4583921d012f280632941c810018234012f28020acc1c81000862e0928301df8e414c0981764303381806329414c0980764301381801f8e40ce45818ba6093f0819f8e404e4580 (by decide)

theorem window_062 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 17873 128 :=
  packed_sound 17873 128 0x961a03430c068e081520082961a01430c01f8f00c61482a205011f4801f8f005200819220052d32068e0805200809994032d3202684c14614809994010b64058b6c14811819220010b6402684c0c8118064d901302c0e684c03ae30261dc0337200d8b6c038260461dc01233c257f7803ae301929f01302c09896c23ae30066570737200a18c40b9648466560f302c0618c40382603989505302c0246801c6d303665705372001f6f00ca4d84989503381e05f6f00382602989501381e024680146d302665701105c01896c13826018ba614e7900246800b8260066560cd8a0124680046d3009e0b05283805896c03964817abf09283802763003964809e0b0318500668480cd48829e0b01185002684804a4d81a18406e88e0a389404a4d807bbe03086605e3042cd48807bbe01086601a3445cfc400a18404e88e02880c15003807abf05194e0258601ce0702a18402d8a002880c0d14085a18401470006880c04e07017abf01470002586014e0700 (by decide)

theorem window_063 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 18129 128 :=
  packed_sound 18129 128 0x9c9104f08a0238a00ce09009a1507283e0238a00401d819c9102f8800648880401d809c9100f880023a9c14950829a1505332c0212d40b02f818da808e09c0612d40302f809a1502e09c023a9c04950809a1500f0823252742cf46829e0e03135c05b94014a0f049e0e01135c02567014f468171cc04f97e05b9400cf468083b602f97e01b940052010483b60140140a567003a248271cc00f7800a6e480ce08828da8034014066e4803a24818da80140140282240ba2480961b00f78002822404e08808e2705450a0a763044a0f016dd006f87e0e88180ca0f008e2703450a06881804812018e2701450a01bb3c0c81200a48102f87e09bb3c0520100a48101007406527404ec7006dd00300740278340c811856dd000f87e02783404bcc01863201214601af4814bcc009f8a052d32117f782b22d01764605401209af480b22d009f8a030d6209af4804c0b809f8a0140120602e40d2008376460140120202e40461483a205050d62022ea80500387 (by decide)

end SolverB.Polygonal

namespace SolverB.Polygonal

theorem window_064 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 18385 128 :=
  packed_sound 18385 128 0x7cc103382801eb0c25202847cc101401a0226c00ce49817a4400d8a80226c004e49807e3f0341161678401cacf037e3f0130340deb0c1d0c501665a06dda20a28bc150c500a209034b040e784014acf02a20900dda20628bc0b42c01665a04dda20228bc0342c00a38603303406784004acf00a38601303401eb0c0520280665a014b04067a3c036698191a4014b040298040366980a28709204c0a6264035ea0179c40327401618d0135ea0079c401204c06488c0c0dd0087b203204c02488c050060087b20141160618d0046558090a505411601d9200346b81a20804cdb20a68581346b8090a503106209e90c1421b0490a500cdb20668580b1ee02a20800cdb20268580524182a28701106201e90c031ee01979a01480805db1c131ee007e3e0148080298000d241806a5505303206980004e0903961b0d303201db1c0421b026a550327400648881c01d836a550127400256702c21b0171cc0b18560638a01421b009e0e09185602488814e0901 (by decide)

theorem window_065 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 18641 128 :=
  packed_sound 18641 128 0x67da06f8860a0aec04ccd00a6830311660698100500780a6830111660236b00d400009a1902f8860236b0047d4069a1901007c01a95c246170167da0331360e882c146170067da01234c05878014c0e01a18c01234c02882c0cc0e008e2b030f6806882c04a11028e2b010f6801878004e0a839b960531360632b40ca110192250331360232b404a1100922501471002961014e0a829b9601480e01a95c0d3c0029a9708d0b209a95c04e0a81a60303007a12961004e0a80a60300d0b205fef80d3c0008aaf08d0b201fef803c23829a1804eb9405c9380c7d4037a440aeb9401c93803c23819a18033b2409897c0bc23809a1801087005897c042db01961e070870027844142db009a97033b240218d41c7d4019a9701007a0678440c7d400961e05007a02784404b4e838aaf03096e0a18d414a10828aaf01401a0dd9240d0c504961e01096e05d92404a10816e5203096e0218d404a10806e5201401a0a7e380cb4e817a44053828067e3804b4e80 (by decide)

theorem window_066 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 18897 128 :=
  packed_sound 18897 128 0xa48903392e0218e00405f81a489012b4406686c0405f8076cb032b440238b4050080576cb0150040999740534281a606012054061adc1534280626101205402a2040ca5183725001500402a2040441a0673ce072848021adc05008049e930537300a785004a51828faa0917600a42a40d047849e930337300642a404a51819e9301373001c34424a518073ce0317600228c80ba268473ce01382e0628c8050478385b801382e0258802500802764b03185e0a5e7813c2405764b00fb840676501d008016a5806fb84025e780d008008faa03185e025e7805047818faa01303a0a76501504780863703481011c3440bde203863701303a05c34403a26816a5803303a02765003a26806a580120520658800bde2026fd20120520258800441a02a20c01490e0e489803de2019a1909007c128a2c03de200a6030d48100999700441a00a68307490e0a5a7c0322f00a18c09481005b3540bc24019a1907481001b35403c2400a68305490e020aec0cfc800 (by decide)

theorem window_067 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 19153 128 :=
  packed_sound 19153 128 0x922903087809f314250098092290121560a2ec813e2300962301087805e7203540186764b130878022ec80cc4f819e16052156022ec804c4f808e2e09185e26686c3b76a839e1602e1a60686400cf4a829e1600e1a60286400461882a6060ee89e06883c0cf4a818e2e06e89e02883c04f4a809a1c0748160df3140461880a60708c8c00618e03376a808e2e04c8c001e3242b6eb019a1c0548160a82441b6eb008e2e0340240aa600251c6008e2e014816068838241de019a1c014816028244141de00a58805402401e7201cc0f8189b402f0940282440cc0f8089b401106c02824404a1281a58800d1b605e72014a1280a60700d1b602a600131708292a704cfb801e7200d4018188b5054f0801e720054018092a703087602a600031708092a701037c0a8838040200088b501451a05e3240d34284999c05451a01e324046d701725009037c0238b41c6d700999c0338300218e01500788999c01116622686c1520501626107392e0618e00d20500 (by decide)

theorem window_068 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 19409 128 :=
  packed_sound 19409 128 0x6cd901294e0662840520700863b03294e01af680520685863b01156a06923404dce02824003156a019b7c150c902824000e0aa063eb80cdce0168dd00e0aa023eb804dce00a60a033836099b7c050c900a60a014d120638c003ce502a211034d12025690343dc05a21101383602687813ce50196a309275002a80813ce500a88503500c0268780b62c81a88501284e0a68780362c809d9807353a0aa8080554080a38e03284e0658900c61887a38e01284e02589005206818a3503353a0207000d206808a3500ef98060700043dc039d9802ef9801f9101b230819d98014f08229824132308096a3014b1406883c33b66819e17034b140298240bb66809e1700e99e0e98240461900863a01500a09f9100c3dc009c99073f280df910054c102aa0105500a069e1804e0d018cb105500a02569014e0d00aa0102e99e05f3142d4c100aa0100e99e0256900b82a008cb1013f2806569004816019c99013f28022ec81c81600962304e7a002883c2500981 (by decide)

theorem window_069 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 19665 128 :=
  packed_sound 19665 128 0xaa0503530c027e583c16080aa0501491e06ae080d600819e1a01491e02ae080560080a68b07087e01df380c81780922c053d3205df3804e0e8175d0073d3202687c34e0e80922c033b341298300cc1182922c011b640e98300544383a68b03018609e92834c1181a68b00f98e1a4aac14c1180962601018606aa0c1d4438275d0010186024aac0d4040171d4091b64064aac054040087ba031b6402aa0c154438087ba01402c01b96014b5280aa04033b3406aa0c0bee304aa04013b3402aa0c0514884a09501580001b960046598291ac0510720a78640c21f0371d404d0bc0e7864046598191ac03107206687c1c6598091ac0110720266800c21f0271d400d0bc0a668003ee302a8850d294e1288480c21f01863b08d0bc0688480421f008cb110d0bc02687c0bee3006cd907383616687c051488068dd093044067e580cdce04863b073044027e58050c9046cd904f98e05e9280520702824006f98e01af6815540856cd903402a0262840d20701 (by decide)

theorem window_070 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 19921 128 :=
  packed_sound 19921 128 0xad8007432c0aa6200b9ea019e9b03285606a620039ea009e9b01285602a81c0386b83ad8005432c026888055c2018bb60b304a0236d0055c200ad8003580601d9440b86b82ad8000e8a60dd94404d50817dc807087e1dfb1c0cd5080666202dbb40dfb1c0386b80666200e8a60a09082c35e808e3303402c228e48137ec008e3300e8a605ef282500c007dc802e8a6028e480d208827dc800dbb4068e480504b8196260edbb40209082504b807a4c02d5ba09ef281d208807a4c00d3bc0a4aac3ccd10195a802d5ba0698341ccd10095a800d5ba01ef2814e0f018bb600d3bc028a4c1ce0f00a21404cdc205ef280b3f0009a2102cdc201ef28052c7009a2100f09c0698340c61a82a21400f09c029834047d80394a90507800a09080461a818ab703087e128a4c0461a808ab701078005df38247d80294a901078002aa0c33e2482a78a01501206ae081c7d801922c095012029830247d8006a5d031b6415df381be24806a5d01530c06ae081416081 (by decide)

theorem window_071 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 20177 128 :=
  packed_sound 20177 128 0x6bde01107a02866004221016adf012d5205c95c042210067e2032d52026a8c03e658167e20117700e885c03e658084c10720640a46c00bde6027652092b540e46c004ecf026e5b05206406984003de60184c1052064029a3c0bde6006e5b031770069a3c04ecf006e5b011770027874141608a84c1012b540648bc0d1ca01a590092b540248bc051ca0076520551160a7874054060166630548260642c405406007652034826020f080d405857652015116020f0803c6782666301186e0258a40564183aa8705304c02b8001bc6781aa0803393e06a6202bc6780aa0801393e0238d01564182aa870140320eb8001441e01a5900158080638d00c41e0098a50158080238d00564180a60f0140320ab80004220807a4d02eda205c9580cd50857a4d00eda201c958049d60281c40140320236d025405828a39054f18067870149d6018eb3034f18025e98149d6008eb30111760278700d405808a3901304a0e7870039ea0280c50128560a5e980435e84 (by decide)

theorem window_072 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 20433 128 :=
  packed_sound 20433 128 0x923105334c0e190404a1703a98c0357100db9702d00e02a98c01580e0ea82c0d60306923101334c0aa82c0500e019da00157100a2aec0d00e00a61201334c062aec04a170177d203334c0252b41ca170077d201571002b61014c14029e1f01580e01b770357c00276d3031f680ab6100cc140176d301501c0ab61004c1400ae03011f680652b40d7c00089bc011f680252b404c53828e3601501c01b9701475a83a88d02f0a209d3540cc5381a88d012b541dd35404c5380824506f0a205b9700475a82a21802f0a20286602c81981a218013f3806a8280c819808245053f3802a8280475a80a297035d020e1afc2554480a29700d0c40619000d00d81824500d0c40219000500d80ae02055d020ab2140d603009a240718700ab21403de605ae02035d0206885c24a1681ae02015d0201b77014a16806edb031870021afc14e10816edb01482805b7700ce1080962a01482801b77003e65839a2401393e1a1afc05249816bde03107a0686600d24980 (by decide)

theorem window_073 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 20689 128 :=
  packed_sound 20689 128 0xaa0d05403c0258b40bc2981a09d05531c0258b403c2980aa0d0338461a3ed80396c81aa0d01384806689c0b96c80a09d01384802689c038ed01a6130b473005e720a38ed007fca05473002ae280c45f808db808d9be0eae2805604817fca03482e0688681d604807fca01482e02b8141376e81a61308d9be0a7a7c2b76e80af820560020ab8140d6c30097aa06d9be06b814043e000af8202d9be0288680c61d02af82016002028868034f10197aa04d1c60678801b4f1008db802d1c60296500c61d008db80100920696500514c8097aa01009202788014dd2007a5001580e1a7a7c1c95881a6130108880678800c958808e370508880278800500e056a61073846067a7c15407838e370338460292541d3c8028e37010b84027a7c0d544876a6104d8be067a7c053c80196ab02d8be029254153c80096ab0111762e2aec25407816a6101334c1292540d407807acf01571012925404261808a3c01580e1209180d00e03a98c0518701e09180554486 (by decide)

theorem window_074 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 20945 128 :=
  packed_sound 20945 128 0xa616016106064ec81580200b200036106028e680d34a81b20000e0ba068e680534a8086c304e0ba024ec804fd00392340350240e96504d20c819234011b74064acc1d20c8086c3011b7401a98c14fd0029a280950240a38e41d00f83824808efa815a98c0cfd001ae0317502405a98c04fd0009e22075024024acc0d00f829a2807157a164acc052cb02824807502216a2440500f819e2204efa81238e40500f809a2805551a0e9854152cb009e2203286016a83814c15809e2201157a1298540c5de029a2801551a0a985404ad704824801531c16a838045de01864303551a063ed82c5de00864301551a0219005c420049aa70350220dc96815605029aa700efa806886c1baeb03ac8904efa801c9680d60501a79203502209c9680560500a79201157a06886c13aeb02ac8901157a02689c24ad70190b501502202886c0cad700ae060360040a886c03aeb00ae0601286006ae2825742806e5e03286002c2040c420006e5e01600402c204038ed03 (by decide)

theorem window_075 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 21201 128 :=
  packed_sound 21201 128 0xaa110128660232f40c61e8579d40101961a32f403e28828bbe07098e06887814026049fa203098e0258c00be28819fa20137500658c003e2880ab8e0337500288780461e84ab8e01453a0a68a81560681725c014042065abc15606808bbe0140420268a80c81c0175d805453a0268a80481c009235075126025abc0485b8375d8035b1405e94c040260175d8015b1402b8240c02600923505157a26b82404d5481aa1005600a0a27001cd548092350310840abe180c61e80923501600a06be180485b80aa1001600a01cb6c0c0e500b20103108401cb6c058c100b20101433c0627000d20d007e4e03433c02270003f66847e4e01019606769014c160370dd01019601bf780d64582a49901581805bf7804e1303a21d0158180276900564581962f011d720e23040d645806de001286022230404c160182490161060e28fc0cc16009e23031d720a28fc04e13019e2300e0ba0eb82004e1300ac890f1d7206ba1c03f6680a616031d72028e681580201 (by decide)

theorem window_076 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 21457 128 :=
  packed_sound 21457 128 0xa220012d6206986423c2b80a29f052d6202b63025804009e2602e3bc02ca0c15843809e26015720069a5c3b86f80a29f01572002ca0c0cf5282b20401680006ca0c035f20299ac0968000238f01cf5281ae0b074b3402986414f5280725d06d5ca06b630135f20070dd12d5ca0298640b47380ae0b04e8b6029864057c403725d05286802b63003e2901ae0b0348380a38f003e2900ae0b01305c0e9e581d7c402725d01483805fb3c0d8038299ac03483801fb3c057c40199ac01305c0a9e58157c400b1840520720ac80c158038079d40b305c069e580d24d80b18403305c029e580343382b18401207202c80c0481c069fa20b67000268ac03433817cd103502a02789403433807cd101089009ef48143628198ad02f0ac0682840c3628098ad00f0ac028284049da00aa1107089001ef48044218179d40737501298600c42180ab8e09600a1a9860054c901aa1105286609d9600d4c90079d405404211d96003e2883aa11032866069a5c0481c04 (by decide)

theorem window_077 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 21713 128 :=
  packed_sound 21713 128 0x88c5016014067a9c0540c0092380b601402c2240b63280b48106fba406c2240544b81a61b04fba401f9442544b80a39e0d335c0ac8180c02781a61b03650a06c8180402780a61b01650a0252d40be6980b48103335c0252d405a0100b48101108a0eaa4c1d0d100aa140541461246e0353cc03a22105188009f9441422501aa1403108a0aaa4c1422500aa1401188005f9440d3cc02a22101188001f94405012019ca907108a02aa4c0501200923802f3ac062908253cc00923800f3ac0238f41be29079ca904e8b80268ac4540b8184c905414606b8302540b809ca90341460238f415843859ca90158200646e023bec0184c90158200238f40bbec0092b703591e0638f4038300192b701591e02a84c1b83000a39e02edb20229080cbd800a39e0167001e29080520e826e6201572012a84c13c2b83a994012d620eb8300d20e81aa1110e3bc0eb8300520e80ae8b034b3412a84c04c1781ae8b012d620a46e004c1780a22002e3bc0aca0c1bc2b81 (by decide)

theorem window_078 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 21969 128 :=
  packed_sound 21969 128 0xae0f09306401e3640be2a82a1a403582601e3640363303a1a4013b5402093813e2a8177da0348400648e80be2a8077da0148400248e80363302ad9005385806093804e55838a4407385802888c0363301ad9003493e0678a40363300ad9001493e02a85804e5582ae0f035f180e19240c1e601ae0f01552a061924041e6008a4403552a022f0814e55808a44015f1809c780140280172df0347400e2f080c0280072df015f18062f080544b8697b2015f1801c78005805816ee30547400a987015805806fe20308960ac62015609016fe20147400698700d609006ee30147400298700462082765b01089602c620059c202ac9101306202c81c0462081a69b03483e067e980462080a69b01483e0268b80d9c200b5800368060268b803fe802b5800121760656d01d74682ae0e0321760278a00bfe801ae0e01404a0278a003fe800a61b08f8a80256d0157468088c505355a067a9c1540c02b48109355a0256d00b6328288c503108a1656d00540c01 (by decide)

theorem window_079 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 22225 128 :=
  packed_sound 22225 128 0xb08d00d9ce01d9740c5e200a4a1036d0211d9740505382a4a1015b240a07400d944829636054f380a0740050538191bc055b2406c82805053809636035b2402d80435944809636014f3802b8440d40d8291bc00f0b416b84405a0301b60205188606d2140da03009bae05188602d2140540d80b602036d0206be381383180b602016d0201b9940cb5a819bae01138c01b99404b5a80a61e03503416be3804fd401a61e01601a0648ec04fd4009a3001601a01f750155ca057a5802f0b40ea6601534e817a5801306415f7500d34e80a22403503411f750058c501a22400f0b40aa660058c500b209036b040e8a8c14adb00b20900f0b406a85c0da02827bd604f0b402a85c04e5586b386036b040a8a8c05a0281b386013b541258d415a02807bd6016b0406d8040be2a847e53056b0402d80404620877ad70350340658d4055ca027ad701503402a26414e55857e530130640a78a4255ca0177da0758260aa2640d5ca00a1a405306406a26403fe807 (by decide)

end SolverB.Polygonal

namespace SolverB.Polygonal

theorem window_080 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 22481 128 :=
  packed_sound 22481 128 0xb20c05306a029e7803c2e02923d033760065adc0554c81923d0137600219300d54c80b20c01503a06193003c2e00b08d0f503a02ca2c04029808e420368100a291c0d1d2008e4200f7b006291c047e00187ca02f7b00278b0147e00087ca01681002d81014a1d01b68305690e0278b00ca1d0086cb0548460278b00560b01b683031d820ad8100560b00b68300f1b60a133425c000086cb011d8206b2540d4cd0194b9051d8202b254054cd009eab02f1b60276b02481f809eab01454a0213341b8320094b901109202be383c5e205aa19011888024ee81ccd901ae1204d8d002133414cd900a5a005601c1207402cc1a01ae12035d220a13340cc1a00ae1200e7c00a1334045e204a5a0015d22064ee80c661827a59015d22024ee804adb079a3102e7c00276b004661819a310100a40ac8282466180ab9601316605d9741d944849e2b0531660298705560a81b08d0500a40207401d60a809e2b03601c01d97415014019e2b00d9ce06d2142501400 (by decide)

theorem window_081 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 22737 128 :=
  packed_sound 22737 128 0xa62203099e0eb8540442581a6220120820658e41442580af9207208201e96c152128074e103099e0a58e40c6230074e1014d420658e404a5d80af92054d4201e96c04f568199b405099e02371004f5680af9203583001bb9c13a3084af920140541648f8141688399b401602205bb9c0b634856de803602201bb9c054cd086de801503c0e48f804168828e430568101e3314040e9037e5607631c0a889c24168818e4303503c0a68cc0c168808e4301631c0668cc040e9027e5605631c02ce281ba3081b20d03503c02b8500ba3080b20d01386006b850040e9007e560138600298840d84784ae930340540a988405a0482ae9301503a16ce280b63482aa190f405406ce2805a04818ac703405402889c05a04808ac701395e065ed80b63480b20c09395e025ed805ac301b78205237c0258e005ac3009eab0d484616d8140580800b7820370020682a40584781b782017002022720058478087ca09503a0ea8680c02983923d05306a06a8680554c82 (by decide)

theorem window_082 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 22993 128 :=
  packed_sound 22993 128 0xb28f01533c0a39140383381aa1d075f280ada1c238338080d505533c05ff581c228819db005533c02c640242288080d5035f2802d8201cc5b8180d501681801ff5814c5b809db001188e0dbb9c45a4580aa1d01681615ff580ce19017cd909208409ff5804e19009e2f05188e0ad8200d0d500b68317208406d82005410009e2f03208402da1c0544f829e2f01188e02c6400dc020199b40f710606c64005c0200ba0003710602c83c0d44f80ba0001386022c83c04a5d86b5880911960aae680d847897cd903099e1aae68059c6027cd90111960692940c42585af920d1196029294059c601b58807631c1dd980059c600b6070768160658e42ca5d856de80d681601eb6c0ba3101b588050f9805eb6c03a3100b607050f9802e6001d21284b5880308a00a27204462304b588016f080aaa6c15c0182b6070108a006e60014425836de80b08a002aa6c0dc0181a3a6036f0802aa6c05c0180a3a60138601ae600044258299b40920820ab8540d21282 (by decide)

theorem window_083 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 23249 128 :=
  packed_sound 23249 128 0x88cd05770002a87c052d300924107405c0a78c403dee0088cd02e8c806194005a070088cd00e8c802d2340d15487924105405c02d23403bf0036e6a05218602989403c6f82924103485002292c0cdda039241016d120a292c03c6f816e6a01494e0ab8600bc6f80b60a016d1206b86003bf001a0ad016d120256f01bbf000b88505494e02ba5c0d5ce00864f0b700c06ba5c04dda00b88503700c0268d80c6e304b88500ebc40268d805d4081ad9809583602e80805d408085d00338660a56f0047628185d000e5ca0639142c76280a7a202e5ca027eb80b67582a7a2013866027eb80580a01b21009356a0688a81d80a00963b05356a0229282367580ad9805612606989013c2f80963b0361260288a8146e300963b01405a0698900cc1c03ad9801405a0298900515483864f0300ac0288a8050d505864f01681812d8202cc1c02ae17012084160b4c0d15482b21003533c0e0b4c04c1c01b210015f280e29280cc1c0093be0168180e29280515480 (by decide)

theorem window_084 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 23505 128 :=
  packed_sound 23505 128 0x9bb603514602ee0805e00809bb6012880063b1c0c625029e32092880023b1c0426981ae1a033d621668dc3426980ae1a01208a062f282c62500b19403208a02c84c13a3282b194015d32068ea81ce1a81aa20075d3202c84c0ce1a808cc9074f480ac84c03a32809e3205297e068ea81541183aa2005297e0262e42d64d869e32034f48028ea80d214839e3200e0d2028ea80541182aa2001602c0a2f281dc03858cc90167200666e0154118189cc0b67200262e42541180aa9f03602c0266e00d21481aa9f01681e0266e00521480b095033d62022f280c06b80b09501287e0e2f2805a0705825506e8c816c8481c8e104b60b053b640ed6300dbc40374e119287e0ad63005c0383b60b0348501668dc0bdee04b60b01287e0668dc05bc402825503287e0262e405c03828255013b6406c84805bc40189cc053b6402a6800dbc400b98405583802a68005c038089cc0377000aa87c148e10189cc01405c0ee80c0c8e100b98401770006e80c0564d80 (by decide)

theorem window_085 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 23761 128 :=
  packed_sound 23761 128 0x924403632c0678d00560f06924401632c023924051d6017fda03583e02a888151d6007fda014062064b0c1ccdd01b60e01406202a8880ccdd007edb0348560aa88805b46807edb0170121a095c0d550829eb301485606095c05a08837bde0748560298a005550819a39057014064b0c055508091c407701402e2240da08829a390300b20ae22404e1b039a3901139c06b6700da08817bde03139c02b67005a08807bde0100b202e81804e1b0291c403750a01e78015e010191c400e0d405b7b02de0100bc8100e0d401e7800ce1b00a5a8075d3219e78005ac701963e032f7805e3840dac700963e012f7801e3840560f01a5a805435c06d8340560f008a4d03435c02b274143e8008a4d00e0d21a72d40d7cc02a5a80108a80672d40501801b78a0308a802b2740501800b78a01701206ee081d7cc00a22d037012023f180d41200a22d0128800e3f180580b81a62701730c05e97c0d80b80ba0503730c01e97c0505781ba0501514605b7b00505780 (by decide)

theorem window_086 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 24017 128 :=
  packed_sound 24017 128 0x7a61097b0406d84004edb02a2af037b0402f80403b7281a2af0160340ada3c03b7280ba08094d52065ef814edb0087d2034d5202b8741dc060287d2016034025ef80d6cf01af9a0ae7d0025ef8056cf007a6104e1d606c2640dc0600ba8706e1d602c26403776807a6103711602b8740c7e4027a610178080eb87403c3182ba8705396e0686c0047e401ba0803396e0217500c7e400ba0801307a06175003c3180ba8701307a02f8001525584af9a0710a20268e81de41819a390f780802f8000de41807edb0d652a0af80005a0904af9a05504c0668e814a210182d707504c01b9b414a2100af9a03652a0268e80c82381af9a0160320a68e8048238082d705405c31b9b404d5c83a8a503603205f9701525581a8a50160320229381d2558082d701485615f9700cd5c82963f05406211f97005a090194c10357400a07600da090094c101583e0e076004d5c80963f0157400629380c66580b49101574002293803e2f017bde0b583e0a78d00be2f00 (by decide)

theorem window_087 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 24273 128 :=
  packed_sound 24273 128 0xbe03032b840ef6100402e00be030161360696b015fc000b3960161360219541501a00aa2507534c0696b00da0a81a62b07534c0296b005a0a809a3c052b840619540416c80aa25052b84026ee80d611009a3c0308ae0e6ee805217019a3c01416606d8441d21700aa25014166026aec1c9e204a62b00f8c006de3823eef04aca100f8c002d84414e1c82b218016b24026aec14626858a500108ae02d8440ce1c81b29702ffb806d84404e1c80b29700ffb8026aec05a49848e4b03701a0e49180c9e2028e4b013f6806491803eef028bce013f6802f8042c9e201766605701a0ade380c9e200ae1e0568280ade3803eef00766603701a06ae880d01982766601701a02ae8805a4982ae1e01682802f8042501981a2af08e8d002da3c2501980ba0905258a06c2642da4980b49111258a02d8401dcc500ba0903288606f8041c62680ba0901288602da3c1c8240182d70f396e16d8401482400bb86037b040af8041541380bb860160340ed8400de0280 (by decide)

theorem window_088 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 24529 128 :=
  packed_sound 24529 128 0x7de001505402096c05c080093c605387601ef8813a3500726c03780e1ea2a415c4780726c01337c0def880c42a0093c601189e0def880402e07ba0c05603a0ea2a404c2002865607337c09eb8c044e902ba0c03189e0ad65004c2001ba0c01337c06ea2c0cc2000b61303337c02ea2c044e900b61301189e01df980dbc803865603603a01df9804a2281865601781006b88014a228075e8037810027adc0dbc80275e801790e027adc060000274e90150520eb88005bc801a7aa01485e0af81005bc800be83012b8419bfb80600000b98c07485e06ba7c0dc07808a5103485e02ba7c05158828a5101505206a898058cd01b98c0550520243240d8cd009db803554a0a432405158809db800f0ca0639300c2eb02b98c00f0ca0239300580e03b21901554a02e82c042eb0176670377100a0968042eb00766701780e09c9ac1580e02b3960777100649183501a039e3703771001c9ac0d80e019e3701780e01c9ac0580e00b396052d8202f6100c02e01 (by decide)

theorem window_089 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 24785 128 :=
  packed_sound 24785 128 0xa62e097f080306000e001808e4e073d720306000521883aba605683012ca6c0580f8197c207751a0a1b5c0580f80aba60338780ee8380521882aba601751a0688cc35f42848e4e03751a0259100d218818e4e0138780a5910052188097c2031f980a0f681d6128197c201387806a2a43d61280a62e0138780298b435e0500aa28011f98020f6814e5d83bc8901683002c86c1df4282aaa7055b44120f680c76682be0603692e060f6805f4281be0601692e02c86c15f4280aaa70180040702040c76680a1b405800403020404e5d8081dc05673012c86c03a3505a1b403406c0a531424a2301a1b4015b440ad85014a230081dc01406c06b8841e000077de009406c02d8500d2d70280dd035b4402d85003a350480dd01199e0ab884152d701b6930367300a88cc0d2d700b69301199e0688cc05c0803b6130b199e02b88403a3503a0b50367300253140dc4783a0b500f0cc02531405c080293c60758480298b40ba35027de003682e0298b405c0801 (by decide)

theorem window_090 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 25041 128 :=
  packed_sound 25041 128 0xc20103584e0272f4160c100c2010128900a9abc14c2180aea303209a0672f40da0d02aea301209a0272f404ae3028dd0012890029abc05a0d018a5404fdc209c9b81da0d00b499056f2806e64024ae3008a54036f28021b5c3d219048a5400fdc201c9b815c0981b49901406c2659141dc09809a4003298e09c9b80d4d5039a40017f0819c9b803e7181825d01298e06591413e7180a23503298e02b6900bdf201a2350138781eb69003df200b61604f3cc0a59140581000ae2304edd20ee640054d500b61602f3cc06e83c0d21900b61600f3cc02e83c0584f81ae2300edd20aca6c2d84f8089d404ebd40a67001db4a80aa2902edd20619601541600aa2900edd202c86c3ddc60189d400ebd40219600ddc600a4b101781606196004fdc009e3a0378160267000c964809e3a0151560667000600183be0705515602e24415e0505bd88037024021f58157d002bd88017f080ae2440e00182be07013d720ae244057d001b21c017f08061f58057d000 (by decide)

theorem window_091 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 25297 128 :=
  packed_sound 25297 128 0x7e6303209c11d3b405e07027e63014b6406de580446b83aaa7194b640282e405e0701a9ac05702a06c87c05e0700be0a07702a02f2340c46b82a9ac03486802f23405cc903a9ac0160440708082446b81be0a0560440298c40c46b809fba057d120a98c404c2201be0a03209c05c9bc1cc2200be0a01209c02c2840dcc9019fba017d1202c28405cc900c0850568360dc9bc1442b84ba1103800c070808159ce01ba1101800c01c9bc0d9ce00c08501594e05c9bc0614081b6170b594e0308080614080bb8e05683606097804e1f04b59809683602b6903de0682bb8e030bb4023f381c42b82bb8e017b140ec87815e0681b61709653a0ef8241de0680b598072f880ac8780c42b80c201097b140ac87804c2184aba6132f88063f380ce1f02b598052f88023f3803df2068dd0097b14029eb804e1f01b59803653a02f82404e1f00b5980105ba05c9b82cae304aea30705ba02fe180c62901b61703456a02fe180462900b61701800a02b6902e0c101 (by decide)

theorem window_092 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 25553 128 :=
  packed_sound 25553 128 0xae2701791e06690c156150098c503791e01f394348678098c5016d320e690c0e04384aca90515aa1e690c0545781b61a035f4811d3b43d45780b61a016d320af8300e00403aca9011da20ef83003e3302b39e016d320603841da0e82be8b016d32021b5c6be3301a238031da20b0a0c1be3300a2380188000e038415a0e80a2b7071da205d9b01e004007a68031da20203840e043807a68015f48060384053d801c204035f48030a0c0d3d800c204018800070a0c0422e817fe201880001d9b00c22e80a2b701702c01d9b00581181ae26056b340ad8641d81180b895034b641678f40d41781b895016b340678f40541780ae26016b3401f3940be718aaa2c0137800df39405752827ae7050bb41ed8640c5ea0277ea0740740ad86405752817ae70337800ac6801d752807ae701407406e8480c5ea0077ea05407402e8480442c01964705378002c6801442c0077ea03604411d3b415d488077ea0115aa06c6800d4160a96470115aa02c68004c2204 (by decide)

theorem window_093 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 25809 128 :=
  packed_sound 25809 128 0xb69b03732c02c8881cc2380b69b01486e0233540bd7481ba1502f1d60a335403d7480ba1500efd80abe980dc4b849cc102f1d606be98055d6019cc100f1d60298d0055d6008bd602efd802c88803af7018bd60110b406ee4813af70072710b10b402c6805397880a6b305604a02ee480dc0c01bf8a0b585606ee4805c0c00a6b3035856026f080d0dd00a6b301791e1a6f0805e0880a23906f8ce0623641dc4b809e3e0af8ce0227600c62a82bf8a09555a062760049e601a23905555a022364149e60072710741760af8341462a80a23903239c1223640dec700a23901417606236403c3580727105417602f83404e2080ba140378201296d005a0f01ba1401308c0ac87c4da0f0072710180120aea4c0c82800bf8a03308c06ea4c0541803bf8a01308c02d2740e20083b22103801202d2740561503b22101239c0617701541802a63301239c030e0816200829e3e01830c0217700d41801c2050178200617700541800ae27037820030e080620080 (by decide)

theorem window_094 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 26065 128 :=
  packed_sound 26065 128 0xae2a0108c002ca8c0c0320492cf050fb806ca8c0600602bf8a150fb802c88845acf0292cf03358a0288ec0e0060192cf015d520688ec06006008a59035d5202a8bc2dacf008a5901811602d87413f7286c208057826027ef81c03202c2870568400ed8740cbe405c20803487006d8740403201c208014870027ef81403200c2870109be07180014c23867e660509be027ef80e24181bd90038808027ef80624180bd90016840031800040f1037e660107c002b8a41d0dd07be0f015b5402493c1600583b79a05496e02a8bc140f1029a4503693e02493c0ce21049a4501604c06493c040f101b79a01604c02a8bc040f100964a017f1802b8a40600581b0a50570320698d02e00580b69b09703202a2c40cbe400b0a50308be0aa2c403f7282b0a50147700706200ce2102ba140f477003062003f7281b69b0708be03081c03f7280c58004efd812d8700ce2100ba1507880606d870061c200c58003880602be981b97884c58001732c06335414c2381 (by decide)

theorem window_095 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 26321 128 :=
  packed_sound 26321 128 0xb61f03801c01d9c0054d901b61f015d5221ff980d4d900c08d01634c05ff980501f82a4b901634c01fb9c0d81403ae2a0f19ae11fb9c0501f8197ca0330921308280d01f8097ca016f380f08280614481b225038d020e098c1614480b2250119ae0defa80d81401ba18016f3809efa80581400c602058d020a098c0620300ba97036f380712140585382ba97016f3802b2b415c0d82c602018d0201dbbc0d8538175f00319ae01dbbc058538075f001309202b2b405c0d80abae095d521a691825e4983ae2a0b78280a57300ce6182a636074f680a57300600588b224097828068aec0ce6181abae077828028aec04e6180a636054f6802ce8805e4981964b0708c012e66015e4980a6360381161653340c4ed02a636010fb812533405a1081abae03358a12e66005a1080abae0108c00e6918044ed00964b035d5212e85c0d41980964b010fb80ee85c03a3881b2240108c00af84003a388092cf07880816fa3c0d35a80ae2a0308c006fa3c0561680 (by decide)

end SolverB.Polygonal

namespace SolverB.Polygonal

theorem window_096 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 26577 128 :=
  packed_sound 26577 128 0x8e5701595e0ae8680d05f867a6d0148760ae86803c3781be1305595e06f65003c37809a4807595e02494815d4c81be13034876029ed815d4c80be1301457a0249480c62c829a48056846124948042310284e10b3094169ed80462c819a480327a00a59340c62c809a4801871016593404231009bc60327a006f2541dfc8019bc60127a002d8800dfc800afaa05309412d8800600781c18c07506a06f2541600780afaa03506a02a8c814fe005afaa01684606f2540c96881c18c05684602f25404968809ac70360520aa8c805558839ac701289e09dbbc3ce2281c18c01605207082c0ce2280aeab07605203082c0505f8184e103289e0316101d05f8084e101309401f9a00d55881be1203871005f9a00555880be1201871003161015c0e02aeab03880e0263241be3501aeab017d220316100be3500c6030321a603161005c0e00c6030171360a6324163c000b5a001801c09d9c014fe00081e40171360663240d4d902865f0171360263240501f83 (by decide)

theorem window_097 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 26833 128 :=
  packed_sound 26833 128 0xb622055f580aaec804a288191d4034d7205e9b814a288091d4014d720288fc1620501b622015f5801e9b80e20500aa340105ca01e9b803ff403c4890180220a88fc0561881bf92016d420679101d6188090d5016d420219840e34281c6060180220219840634280b99c0390040722040bff401b99c01900403220403ff4009ec3094b740279100e20484b2a703319606791003e7582b2a701319602e86c04033849ac711831c030e281be7581c20d02f5da0a3b5c0be7580c20d01703c0a3b5c05a5185b89d06f5da0698e40bbf8029ec304f5da0298e406204828a5c05703c030e280bbf8019ec302ede2070e2803bf8009ec300ede202c6a016204808a5c0177300718141403381b89d01773002c6a00c03380c7820590020ac6a0062c300b5a011782e07181404b6680c78203782e01f9a40dd4c84c78201900201f9a4051de019bc60b5860067710051de00a8b503586002c89c054d908a8b50148760eb8b405a51818e5703457a0ef65015a5180 (by decide)

theorem window_098 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 27089 128 :=
  packed_sound 27089 128 0x7e6b05733c065f380624580bc9903733c02babc0595480bc990191060f1a1c14f62817e6b01536c0b18200cf6280ba1d03309a0f18200502180ba1d01536c071a1c03e3680ca0005536c025b3c04430007673059106070e284e40200ca0003910602d6900d41c00ca0001389002d6900545b83767301309a02e86855f4a82be1601802412d29425bd005adb00113bc0aee6815f4a81aa350118b60f024425f4a80b6230113bc06ee680d45b81ae2f0513bc02ee680545b80c4890d18b60a88fc35a1300ae2f03398e0702441de0c81ae2f01398e02d29415e0c8091d40b18b60308382521e81b6220b802406d2940d21e80a63a07802402d29405ecb03c4890b37900b02440e0078abf920b615607024405bd002a63a05615602f8541decb02b6220937900219842dbd001a63a0340840b083815bd000a63a0120ac06f85415ecb0091d40720ac0308380d61884b62207408403083805c0f81aa3407851a06f85405c0f8091d405851a02aec80bbf806 (by decide)

theorem window_099 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 27345 128 :=
  packed_sound 27345 128 0x9cc901704402f8601521f07b1ac0158680659440e0c9019e47015868025944060c9009a4c0300d402f86005160819a4c0158661ae2840516080c21101605c06fa5c0d65982b0ad07605c02fa5c0620683a7ba0525aa0613940565981c38e0525aa0298f01565980a7ba02f0e40b1a1c3e20682a7ba0110c20698f00c43007c38e0110c20298f00620681b0ad00f0e4026b2c0e206808e5a0523ac026b2c0600a01b7a2058b140a07a00600a008e5a0370420ee8780d5da028e5a018b1406e878047ec03b7a2018b140318240d5da01a6bb0370420b1824055da00a6bb01753a06692c247ec0299cc01753a031e180e4c102a241017042031e18047ec017aef05900a02c8a81c7ec00ca010318b805e3c4164c100ca010118b802b8c015e0d037aef01586601e3c40d21f02c28f01684e05e3c406245839e4601684e02b8c00521f01bc99073f8802c8a80521f007e6b07398e1a692c05e0d01aa350b881806babc15e0d00bc99058818025f380e24581 (by decide)

theorem window_100 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 27601 128 :=
  packed_sound 27601 128 0x8fda02f1e602cea826404008fda01881e0f2a0c1644380a0c50398000b163024be804a0c5012ba41b2a0c0cc6782ca04019800072a0c05e4d86ba9f07980002f86424c6781ba2003881e06377014c6780ba2001881e02cea8163c4048a6002f0e42237700d7d8018a60017b340a3770057d800ba9f035d6212cea8052df01ba9f017b340716300d2df00b1ac0d7b3403163004be800c60b03408a0e3374060c906c60b015d620ef8640da1481c9840710c21ef86405a148087e20b408a0a98f4163c4019cc90b5d620aa6e01e3c400c98405408a0698f40e403809dc807408a0298f404e2502c984035d6203280c0c23303c98401970007280c04e25019dc805970002a6e00ce2500b1ac092ba406a6e004233029dc8032ba402fe5805e4d819dc80100d412890815e4d809cc907802a0649581423300b1ac07802a0289080dad30287e20558680e890804a69819cc90570440a495804a698087e20325aa12a8dc05ad30087e2017044065944160c902 (by decide)

theorem window_101 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 27857 128 :=
  packed_sound 27857 128 0xcc8105704a03281805c1206be1b07950a02d8a00e60101cc8103606202d8a00660100cc810111c606f6700541e03be1b0511c602da9c1600b859258053b940609a80bf7686be1b033b940209a80541e02be1b010fc802da9c05cd103925801655a068f081541e0192d709655a0279241d41e00c214038820128f080dcd102c2140151760e8f08042f3017e6e0309ce0b0a4c0c2f3007e6e01684e330a4c05cd10096530109ce0679240bc3a02ba210509ce02792405fcc0192d705517606b6d005fcc00ba2103517603183023c3a00ba2101881e1a8b0c0e00b8192d7018820068b0c0600b80ae3305882002b2d41dc1201b4a909891e0718301dc1200ae3303891e02199415a1502ae330171460ab2d414a2a81bb9e06ffd80619940ca2a80b22d02ffd802199405a1500b22d01714602b2d403f7680c19402f7e00b183004c2801c19401389606436404c2800c68b01389603084c0e40402bb9e00f7e003084c03cf901b4a900f1e606377023cf900 (by decide)

theorem window_102 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 28113 128 :=
  packed_sound 28113 128 0x9bce0178400b0858156db01c59001488605ebcc156db007df00148860308580c23482c60f017840030858064058379f403793e09ebcc042348179f401852a05dfd80423480c49109852a02e88c0d02401925907793e02e88c0502400cd80098f1802b8d4064058196d30d438c0299000e4058092590560640699000620902be1b0f606402d8a40c76e82925903685806d8a4062090192590168580326200620900cc810d98060b281c0476e80c4910357700ef870165c201c49101980606c2c40e5c200cd8003980602c2c405a5581cd800157700af87005a5580c60e057740065950045708496d309774002a8e81634682c60e03577002693c0e00c04c60e0190140e693c063468192d70f783e06a8e80634680a5c005783e02de981555c83afb20517c006f6702600c03a5c00317c002de980c57082a5c001901406de980555c82afb20190140322240c5708196d303704a0b2224045708096d3013d920639740555c8096530b3d920328180e00c00 (by decide)

theorem window_103 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 28369 128 :=
  packed_sound 28369 128 0xb62b014d820738042d41f809a51034d82031e380e00d819a51016166071e380600d80be1e0761660219a00dc53809fca03901a0219a004630849fca0128b00aaee8064c502be1e0548880b06601df4e83ca090528b0061b9c264c501be1e0328b001ebcc3e4c500be1e01488803066015f4e82ca090100dc0e73342e602829ecb0340920b06600df4e819ecb019b040b066005f4e80cb8601409206c2c44660280b3ae0540920338040c63080ba24059b0403380405bd400b3ae0300dc021b9c0d26181b3ae0180340e1b9c0526180ba240129ae06298c156db0585e80329ae02ea8c15c138185e80180340a298c0dc1380b2300327b00a298c05a1681b23001803406ea8c05a1680a9bc038034020fa80e1ca00a9bc0127b0020fa8051e201b2af05507c027334051e2009bce0788260302640482e00b2af033d9221dfd8256db03b2af0148860ea8ec1541e0980ed0378400f08581d0240480ed018f1812a8ec0d6db029bce0348860aa8ec0423483 (by decide)

theorem window_104 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 28625 128 :=
  packed_sound 28625 128 0xa6430178460b12540e0cd02c2190703dc071254044338196570303dc02badc1c43380965701784602e898160cd00c21905606a0669481541f87a24803606a02e8980bdfa02a24800fde202e89803c7b82c21901537c02694803dfa01c61203685e06badc03dfa00c61201685e02d8b003c7b8091dc038d220639800d61d0491dc018d2202398004d6883b6ab0508d60287202620a83c39604f8e6123f781cce904b6ab03901c09dfd854d6882b6ab019d0215f9c41e20a82c39601901c063f7814d6881be1f05901c0328281cd6880c88d034d82163f780e20a80c88d0128b01a3f780561d01be1f00f8e609f9c40d61d00b231097f3811f9c40654482a64204f8e606872004ce901bca106f8e603282804ce900a642039d020f1e382654480a642018b2406d6b00d81a02bca1058b2402d6b00660301acb9039d020b32140e60300acb9017f380b32140581a00bca1019d020706602dc1401ce02019d0202891c0dc1400b231017f3802891c0541f81 (by decide)

theorem window_105 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 28881 128 :=
  packed_sound 28881 128 0xcf82091bc40a29980502600c693055b7407185005b5680c09d075b74032e280e44784c693031bc4032e280660481c69301803c032a2c2e60480c09d057b440338141467181a7c20313cc12f8841467180a7c201a0020b38140e6c300c09d0170541338140565d82cf8203a00206f8840640801cf8201a00202e6a00e40800866a013f980ee6a00565d80ca0c0715ca065f580e44780c6120f15ca025f58042758595d80950820639840ca2d02ca0c0550820239840614c83be1f1113cc02e89c04a2d01ca0c033f980308680ca2d00ca0c0170540308680614c8294d909803a0f2a2c052230296570b98100afe780e14c8195d805990e0afe780614c80a64309981006a8f8052230095d803981002e2a4050258295d801990e02bed81e80002965709803a0338100d02581ce830338a00738100502580ce830138a002bed8168000094d90303dc0e9314142758094d901557a06bed80e20b01c88d0d557a02bed80620b00a6430303dc0a93140443382 (by decide)

theorem window_106 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 29137 128 :=
  packed_sound 29137 128 0xcd88052bb40617b00620c81ce07052bb40213b40e20c80cd880390221a13b405a1901cd88019f080a7b3c05a1900ce0701892e1b46001585b80b62f019f0806f2940e8018182ef019f0802f2940680180b4b1058830174600062cb02c21c0310d20689282561e82c21c0110d2030a6c162cb01b4b1014790131854162cb007ef30118c8170a6c0d61e80aabf0325ba0b0a6c05c1585aabf019022131854057dc01866b0125ba072e28357dc009a540525ba0289281581b83bba60588300e6f481e447879a540347900a89280de12839a54017d420e89280581b82bba6014790066f48146308dbe220147900209bc0d81b81c7920188300609bc0581b80b234058830026f4805e1281ce8311902203185025e1280b234037d4202a3041dc1582b23401892e026b4c1614c87c6930918c80229981dc1581b62e037b44126b4c0dc1580b62e01931c066b4c0467184a7c209931c02a3040d02602ca0d03803c0ea30405b5682ca0d015b740acacc0502601 (by decide)

theorem window_107 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 29393 128 :=
  packed_sound 29393 128 0xbfa201a1061ab8f004dea00c5980380420a497c1e5c607c59801981812f8901d4e101bea309804206c8d81d4e100ca1003804202497c159da01ca100138a60ef890159da00ca8f0398180e497c0cc2c00ca8f018f280e497c0664583aebb0138a60af8900522481aa410598180ac8d80522480bea30538a60637900664582aa410338a60338201cc6b83aa4101981802e8a80e64581bea3018f2802e8a80664580a1cc03705a0338201640981a1cc01833c073a1c1640980965a03833c0338200cc6b81965a019f081b382004c6b80827007a1060b3a1c05d5480c21d0325ba1f26401680201c21d01a106070e682680200d20003a1060326400d85b85d200012db20f264006010029a55012bb413283c0e5c60382700147901f283c0601001ae3b012db20a79400601000ce070910d21617b01e5c60287ea032db205f9d00d3628187ea012db201f9d00536280cd8807892e1f0e680e5c600b5b0039816070e6805cd500b5b00198160217b00d7dc05 (by decide)

theorem window_108 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 29649 128 :=
  packed_sound 29649 128 0xd18401a70007480c0437682a24d05a700029f1804a2f0196db05883807068014a2f00a24d03883803087c1c37680a24d0118ce0306800e6070196db016d620306800660700ce0a07597e0b32340e24d808a6905508a0b323404fe800b8ad0d597e07087c0e940848a6903597e03087c04178818a6901508a02c6e00417880ce0a0330b20253741502783ce0a019d120748081ded30193de079d120253740ded300d085053da20253740522501a4c909a00c0718600d22500d08503a00c03186003d7c80d08501578006c8dc050278093de035780034808069408093de0120c4031a5c061ce01827011785006c2e4061ce00965a0f785002d8c40e40a03a4c905705c06d8c40403983b8ad07705c02399014e6982a4c90388360247801640a02a4c901794e0639900ce6981b8ad05794e02399004e6980ca100991260a47800640a00b8ad0338a61643841403980b8ad01912605f9d40ca2e81aebb09912601f9d404a2e80bfa203705a16438404dea01 (by decide)

theorem window_109 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 29905 128 :=
  packed_sound 29905 128 0xaa4401735c0a99241e7c407bda80181460e735416012017e7701735c06ab0c1e01200be2705735c0273540da1b019a580381460a735405a1b009a58017f481699240dc1802be2701814606992404a2f07c99401814602ab0c0dc1801ba2d03981e12ab0c05c1800ba2d018d3207284c06011859ad7078d3202d2d40c77282a9c407439c16d2d405c5782ae3e055f78069f1834772819ad7055f780336302477280ae3e037f480f28482dc5780ae3e0197200667601de14859ad70197200306803443601a9c401981e0736301c43600c29f07981e0267601601183c22003902c02eea81d81d81c220017f480267600d81d80c8950311d61267600575e81c8950117d00736300d75e80c29f0317d00336300601181c29f019d121aeea80e01180ce0b01439c06eea8067c402d18407439c032848168038296db09a7000e09c80e7c401b6320511d60a09c8067c400d1840588380f28480680380b6320311d6069f1815e1480b6320111d603480c0e54880 (by decide)

theorem window_110 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 30161 128 :=
  packed_sound 30161 128 0xca150340a405f9e01674680ca150140a402834426a010489ec0100ec01f9e00d463828e6703883e01f9e0053e4048e6701a0140716702546381b7b207a0140342240d46380d48107a30c1b4224061508380f5092fb8072e480e60882b7b2052fb8032e4806a0102d48105a50a0748180660881b7b203a50a0283440e60880b7b20178560e834406a0100d4810129be120fc80e15080adc00340a2160fc8053e400adc00178560b1670056210081f403902c22f8a00595c8081f401785605efe8166c70080f50178560338340caef00c61b01a0120f383404c2d817df80110da05efe804c2d80cf8a0510da02fa9c0640b84b6b30329be0673542d42381b6b30129be0312741d42380cf8a01a012074e081e20f017e7709a0120277501e20f00d2050540a20b1274158dd00aa4407a30c074e08163cc01d20503a30c0312740e3cc00d2050140a203127406a0081aa44054b94034e0806a0080bda8055f781677500640b80aa44037f481b284c2601202 (by decide)

theorem window_111 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 30417 128 :=
  packed_sound 30417 128 0xa6cb03a116024f880dc1981a6cb01a8080e4f8805c1980be2a00f8f60b22640e2cf01ba300187401f2264062cf00d20800f8f6064b8c0ea4182d28700f8f6024b8c0664590baaf05a8080718740ea418190e507a80803187406a4180baaf0320ca1b580004c2e05baaf01607c072858155e20290e505607c02696814a3082c1a40590321328580d5e20190e503952a0b2858055e20090e50137b00e696804a3080c1a401952a06e6c01cd6c84c79a05952a023f980dadb018ce90937b00a3f9805adb00c79a0368700b088c0cc2e03c79a0137b007088c04d6c83a2500337b002e6c00e60902a25001687002e6c004c2e02c0a507903202bef81e60901a3ce03804c02d8d40e60900a3ce0178580ad8d404c2e00cc9103696e0abef814d6c80cc9101785806e8bc0d424028ce901785802e8bc0423902c0a501696e02bef80542401ce0e0520ca062bac1542400a2cf0320ca01f9e01c23900a2cf01932c022bac0de5581ce0e018740022bac05e5580 (by decide)

end SolverB.Polygonal

namespace SolverB.Polygonal

theorem window_112 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 30673 128 :=
  packed_sound 30673 128 0xb5b8019b240738441621101b637079b240358043621100ca180350940f38440c47783ca180115da07384404e2c82b6370515da02f6b00d02a03ca970350940af6b004e2c81ca97017166133e3814e2c80b6370150940659800c47781be2b0550940259800447780ae420318d60f3e3805c1a00ae4201a01a06cee82502a00be2b01a01a02f2b41de1700c61e0718d60aa91c1e8c502b23c099828070e881d0e901d20905982802f2b4150e900c61e0518d602a91c168c500d20903716602f2b40e64980d209015d8206f2b406a0282c61e015d8202a91c0634e82d3860303ec030e8806a0281d3860141a606cee806a0280d2080b41a60358040e34e80b23c03ab040358040621081b23c0137b01f38400621080a251036f680b3a3c0c43780a2510190321f3a3c05fd401d208096f680712745dfd400a6cb076f680219c40da1c80be2a078d323219c40601382ba3007a1160acaec0e80601a6cb0537b01acaec0680600be2a05a116064b8c1e01380 (by decide)

theorem window_113 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 30929 128 :=
  packed_sound 30929 128 0xd68301903a0302a406c0000a64e034f980a894c0e7c800a64e0118d626894c059de00d18c074f98067f580e807807e7b054f98027f580483401c61e1300f20718800c834007e7b0300f203188005623017e7b0168760b482c1562300d18c03a7100ed8e01d36682d18c01687607482c0e4cd01bfaa05687603482c064cd008e6a03a7100ad8e015366808e6a01a80e0b08981542581bfaa01a71006d8e00d42580ca1901a71002d8e00502a07d60305a80e03089806bc0029cd90748a002b3140443804d60303805207561006bc001d60301805202e8c80ebc0009cd905854a06e8c80660a83cb9605854a02dadc0e40e019cd903637c06dadc0640e009cd901637c0229b80582001cb9601499e0b0e883d82000abc6039136066f681660a81abc60191360338442660a80b5b807499e026f680c438009265031bd4066f6806211039265011bd402f2b43585f82b23d035d821b38441dc1988b23d0130bc0659802585f81b5b80330bc02f6b01d85f80 (by decide)

theorem window_114 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 31185 128 :=
  packed_sound 31185 128 0xc99c0188481a499c0dc1b80c228036d720a499c05e1882c2280135ba0f286c0d56484a4d1036d7207286c05e1881a4d1016d720227c01de1880be2e0135ba0b38500e808048bee0100f40738500556483c2a70100f40227c015f5682ce930335ba02c8fc1640e09ce93018b440a27c00df568186f30797300a27c005f5680b9b4098b4406c8fc05564819662058b440223c4055648086f3059730031884146368396620368780a8b4c1680801966201982e0718840e8080086f301982e031884068478183f6056878028b4c0684780b9b40588480b4a2c1c6368183f603706c0eb910146368083f601884805f7f0154e500b9b401884802b9100ded701afc20128c806b91005ed700d20c0128c801f7f005a5d81a1d401706c074a2c05a5d809a5d01706c031e781625180ce1303805406e8cc0ec0003ce1301805402e8cc067c803aec305a810031e78059de03aa4903a90e0302a416c0002aa490160820358100e7c802aec301903a07581006c0001 (by decide)

theorem window_115 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 31441 128 :=
  packed_sound 31441 128 0xd58807b0041ed2f41e9c600c62305a8160639b02e44f8192e70ba8160257901644f80c62303736c06d2f41506b82c62301736c0257900e0d501d5880308ee025790060d500d58801a02406d2f40506b80d60701a02401f9f40d82182c22905af0805f9f406c0181bcb109af0803424406c0180c2290328c82766000582180c22901a51a0e9f381601601b2400781560f48381601600ca1c0358900e9f380e3d002ca1c01a51a0a9f380640f83b2400581560b4838063d00192e703a51a0639b0063d00092e701a51a032a6c0640f82b240018156036204256e301bcb10158900247a00d6e300d48905992e1247a00640f808fea07509a0a27c036a0500d48903b0040f62041d02b81d48901509a06499c2502b808fea05509a02eec81dbdc01d60603b0040b620415bdc00d60601983006b9103eb42808fea0198300362040e21282b63a03b00403620404e6d81b63a01992e06eec80ce6d808eeb01992e02eec80621280c99c0380541ee8cc3dc1b81 (by decide)

theorem window_116 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 31697 128 :=
  packed_sound 31697 128 0x9a6005953a0f58240596083867605b00a0b28780de59819a6003687e0b287805e59809a6001b00a075e18046f701867601b00a034640346f700cd9801687e02feb826cc100da0101953a0299442596080ce170319de0318901c03e01ce1701509c1ae8d82403e009bde0387500afeb81c835829bde019f280f189014578819e5b01875006f8c024578809adf0587500318900c83580aa4c039f280b1890044f900aa4c01707206feb80d624849adf01707202feb80660d01b63a139f280299440660d00c6a303884e02e8d80e80981c6a301805a0ae8d80680980cc990307f00b46401d1ea00cc9901805a06f8c00ce2e81c6230b805a02f8c004e2e808a710707f002ab2c0c0fd01ce160701f606ab2c040fd00d6070b01f602638405624808a7105756a03464004a3302ce160545aa03483c0d02c018a710348a60b483c0502c008a7101509c06d6f004a3300ce1601509c02499c4641001c6230748a60316900e41000ca1c0ba8160b16900674a80 (by decide)

theorem window_117 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 31953 128 :=
  packed_sound 31953 128 0xc6260158960b3e581e94880ba380110ea06c90c1635282c22c0510ea0352341de1a819a6105589602c90c0de1a80c22c03ad1212c90c0635280c22c0188501b3e580e017809a6101a02a0b3e5806a0700bab703b00c1352340caf302bab701a02a07523405adf01d21109a02a030aac0dadf00d60a0518e0170aac04af300a65209ad120b287c0c83602d60a0390440f287c0403e07d60a01ad1206b92004836019a600dad120283640483600d8850590440ac9082e8c901d21105b00c06d8f40e8c900d88503b00c02d8f4065ce03d8850190440368080ed4081d2110170740b680806d4080a652037b640a59941497481a6520170740722840c97480c1ac037074032284065ce01c1ac017b64025994065ce00d38e0318e006c9081de5984d38e0118e00308ac16a06819edb01885002f8c416a0680cd980998360308ac0ecc104adc80578680308ac05e59839a6007678002f8c40483585adc803ab1406c908046f703adc801ab1402777005e5982 (by decide)

theorem window_118 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 32209 128 :=
  packed_sound 32209 128 0xca2101a91e02f6d01dcdd00a7d2015d920338643d82380ce1a0710ec07583015c1e01c5a80310ec02f6d015c1e00c5a801b00c2758300c23d02ce1a0558980b58300502d81d68b0337c012f6d00502d80d68b0158980649ac1423d00ce1a01589802cf080ec4382c62701b8000ecf0806c0401be33059d320649ac06c0400cb9e039d32022fc80ec4380cb9e01b8000a2fc80601801be330137c00b6a0c0e01800da0401b800076a0c0660e8188f505b8000293541e60e80c4a90337c0021fd815a2081c4a901a02c0b3e5835a208088f501608c121fd80e057818e6f05a02c061fd80605780d09505a02c0293540c638838e6f03b00c1e935406411838e6f018f4805fff8155e602d095018f48020bec0c63882b63e0131c60e0bec055e60181fc019b3405fff8055e6009666019b340338641463880b1c403608c0748481641180b1c401608c0338640dfd802bbb60131c60738640694882ba380531c603484805fd801c6260310ea0a83642dfd800 (by decide)

theorem window_119 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 32465 128 :=
  packed_sound 32465 128 0xd21501796e0299540eac705aa5001638c0e995405e1a8b81fc1508f60edef804a3502ae4a0d786e1702c406a088394e90b638c0ad90004a3501aacf0708f60a19e40ca3500b24509638c0619e406a0882d78a0b638c034e480655083aacf0508f60328880ea088194e909707a07288806a0880aacf03707a02698c0e55082aacf01777002698c0684b81d78a09786e0edafc0684b80b24505904a074a4c2655080ae4a09904a035834161d600b24503786e0aa74016ac700b24501b30c1358340c5788dda0509786e07583405a210394e903786e02a740057e40394e901885606f8d00e60f03d21403885602f8d005a2102d21401855a0f08b8057e402d78a01b012064fa805a2101ae4a03b012034a4c05a2100ae4a01855a0a39b07d7e400ce1a0bb30c076e081660f00da0503b30c033274164d101da0501855a036e080e4d10091ec0338c00b6e0806e008091ec01a82007327405cdd02a7d205a820021fd83582382ca210338c00358301dcdd01 (by decide)

theorem window_120 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 32721 24 :=
  packed_sound 32721 24 0xae4b05a32c0b18a406a0885c8a503658a0ab33404a3504c8a501a32c073870057e407ae4b01a32c0308bc0684b8599e403658a028968065508599e401796e06def814a3503 (by decide)

end SolverB.Polygonal

namespace SolverB.Polygonal

private theorem join_0_0 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 2001 256 := join_covered window_000 window_001

private theorem join_0_1 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 2513 256 := join_covered window_002 window_003

private theorem join_0_2 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 3025 256 := join_covered window_004 window_005

private theorem join_0_3 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 3537 256 := join_covered window_006 window_007

private theorem join_0_4 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 4049 256 := join_covered window_008 window_009

private theorem join_0_5 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 4561 256 := join_covered window_010 window_011

private theorem join_0_6 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 5073 256 := join_covered window_012 window_013

private theorem join_0_7 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 5585 256 := join_covered window_014 window_015

private theorem join_0_8 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 6097 256 := join_covered window_016 window_017

private theorem join_0_9 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 6609 256 := join_covered window_018 window_019

private theorem join_0_10 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 7121 256 := join_covered window_020 window_021

private theorem join_0_11 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 7633 256 := join_covered window_022 window_023

private theorem join_0_12 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 8145 256 := join_covered window_024 window_025

private theorem join_0_13 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 8657 256 := join_covered window_026 window_027

private theorem join_0_14 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 9169 256 := join_covered window_028 window_029

private theorem join_0_15 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 9681 256 := join_covered window_030 window_031

private theorem join_0_16 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 10193 256 := join_covered window_032 window_033

private theorem join_0_17 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 10705 256 := join_covered window_034 window_035

private theorem join_0_18 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 11217 256 := join_covered window_036 window_037

private theorem join_0_19 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 11729 256 := join_covered window_038 window_039

private theorem join_0_20 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 12241 256 := join_covered window_040 window_041

private theorem join_0_21 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 12753 256 := join_covered window_042 window_043

private theorem join_0_22 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 13265 256 := join_covered window_044 window_045

private theorem join_0_23 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 13777 256 := join_covered window_046 window_047

private theorem join_0_24 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 14289 256 := join_covered window_048 window_049

private theorem join_0_25 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 14801 256 := join_covered window_050 window_051

private theorem join_0_26 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 15313 256 := join_covered window_052 window_053

private theorem join_0_27 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 15825 256 := join_covered window_054 window_055

private theorem join_0_28 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 16337 256 := join_covered window_056 window_057

private theorem join_0_29 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 16849 256 := join_covered window_058 window_059

private theorem join_0_30 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 17361 256 := join_covered window_060 window_061

private theorem join_0_31 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 17873 256 := join_covered window_062 window_063

private theorem join_0_32 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 18385 256 := join_covered window_064 window_065

private theorem join_0_33 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 18897 256 := join_covered window_066 window_067

private theorem join_0_34 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 19409 256 := join_covered window_068 window_069

private theorem join_0_35 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 19921 256 := join_covered window_070 window_071

private theorem join_0_36 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 20433 256 := join_covered window_072 window_073

private theorem join_0_37 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 20945 256 := join_covered window_074 window_075

private theorem join_0_38 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 21457 256 := join_covered window_076 window_077

private theorem join_0_39 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 21969 256 := join_covered window_078 window_079

private theorem join_0_40 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 22481 256 := join_covered window_080 window_081

private theorem join_0_41 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 22993 256 := join_covered window_082 window_083

private theorem join_0_42 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 23505 256 := join_covered window_084 window_085

private theorem join_0_43 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 24017 256 := join_covered window_086 window_087

private theorem join_0_44 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 24529 256 := join_covered window_088 window_089

private theorem join_0_45 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 25041 256 := join_covered window_090 window_091

private theorem join_0_46 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 25553 256 := join_covered window_092 window_093

private theorem join_0_47 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 26065 256 := join_covered window_094 window_095

private theorem join_0_48 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 26577 256 := join_covered window_096 window_097

private theorem join_0_49 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 27089 256 := join_covered window_098 window_099

private theorem join_0_50 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 27601 256 := join_covered window_100 window_101

private theorem join_0_51 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 28113 256 := join_covered window_102 window_103

private theorem join_0_52 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 28625 256 := join_covered window_104 window_105

private theorem join_0_53 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 29137 256 := join_covered window_106 window_107

private theorem join_0_54 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 29649 256 := join_covered window_108 window_109

private theorem join_0_55 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 30161 256 := join_covered window_110 window_111

private theorem join_0_56 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 30673 256 := join_covered window_112 window_113

private theorem join_0_57 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 31185 256 := join_covered window_114 window_115

private theorem join_0_58 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 31697 256 := join_covered window_116 window_117

private theorem join_0_59 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 32209 256 := join_covered window_118 window_119

private theorem join_1_0 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 2001 512 := join_covered join_0_0 join_0_1

private theorem join_1_1 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 3025 512 := join_covered join_0_2 join_0_3

private theorem join_1_2 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 4049 512 := join_covered join_0_4 join_0_5

private theorem join_1_3 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 5073 512 := join_covered join_0_6 join_0_7

private theorem join_1_4 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 6097 512 := join_covered join_0_8 join_0_9

private theorem join_1_5 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 7121 512 := join_covered join_0_10 join_0_11

private theorem join_1_6 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 8145 512 := join_covered join_0_12 join_0_13

private theorem join_1_7 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 9169 512 := join_covered join_0_14 join_0_15

private theorem join_1_8 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 10193 512 := join_covered join_0_16 join_0_17

private theorem join_1_9 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 11217 512 := join_covered join_0_18 join_0_19

private theorem join_1_10 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 12241 512 := join_covered join_0_20 join_0_21

private theorem join_1_11 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 13265 512 := join_covered join_0_22 join_0_23

private theorem join_1_12 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 14289 512 := join_covered join_0_24 join_0_25

private theorem join_1_13 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 15313 512 := join_covered join_0_26 join_0_27

private theorem join_1_14 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 16337 512 := join_covered join_0_28 join_0_29

private theorem join_1_15 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 17361 512 := join_covered join_0_30 join_0_31

private theorem join_1_16 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 18385 512 := join_covered join_0_32 join_0_33

private theorem join_1_17 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 19409 512 := join_covered join_0_34 join_0_35

private theorem join_1_18 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 20433 512 := join_covered join_0_36 join_0_37

private theorem join_1_19 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 21457 512 := join_covered join_0_38 join_0_39

private theorem join_1_20 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 22481 512 := join_covered join_0_40 join_0_41

private theorem join_1_21 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 23505 512 := join_covered join_0_42 join_0_43

private theorem join_1_22 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 24529 512 := join_covered join_0_44 join_0_45

private theorem join_1_23 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 25553 512 := join_covered join_0_46 join_0_47

private theorem join_1_24 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 26577 512 := join_covered join_0_48 join_0_49

private theorem join_1_25 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 27601 512 := join_covered join_0_50 join_0_51

private theorem join_1_26 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 28625 512 := join_covered join_0_52 join_0_53

private theorem join_1_27 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 29649 512 := join_covered join_0_54 join_0_55

private theorem join_1_28 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 30673 512 := join_covered join_0_56 join_0_57

private theorem join_1_29 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 31697 512 := join_covered join_0_58 join_0_59

private theorem join_2_0 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 2001 1024 := join_covered join_1_0 join_1_1

private theorem join_2_1 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 4049 1024 := join_covered join_1_2 join_1_3

private theorem join_2_2 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 6097 1024 := join_covered join_1_4 join_1_5

private theorem join_2_3 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 8145 1024 := join_covered join_1_6 join_1_7

private theorem join_2_4 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 10193 1024 := join_covered join_1_8 join_1_9

private theorem join_2_5 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 12241 1024 := join_covered join_1_10 join_1_11

private theorem join_2_6 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 14289 1024 := join_covered join_1_12 join_1_13

private theorem join_2_7 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 16337 1024 := join_covered join_1_14 join_1_15

private theorem join_2_8 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 18385 1024 := join_covered join_1_16 join_1_17

private theorem join_2_9 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 20433 1024 := join_covered join_1_18 join_1_19

private theorem join_2_10 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 22481 1024 := join_covered join_1_20 join_1_21

private theorem join_2_11 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 24529 1024 := join_covered join_1_22 join_1_23

private theorem join_2_12 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 26577 1024 := join_covered join_1_24 join_1_25

private theorem join_2_13 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 28625 1024 := join_covered join_1_26 join_1_27

private theorem join_2_14 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 30673 1024 := join_covered join_1_28 join_1_29

private theorem join_3_0 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 2001 2048 := join_covered join_2_0 join_2_1

private theorem join_3_1 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 6097 2048 := join_covered join_2_2 join_2_3

private theorem join_3_2 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 10193 2048 := join_covered join_2_4 join_2_5

private theorem join_3_3 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 14289 2048 := join_covered join_2_6 join_2_7

private theorem join_3_4 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 18385 2048 := join_covered join_2_8 join_2_9

private theorem join_3_5 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 22481 2048 := join_covered join_2_10 join_2_11

private theorem join_3_6 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 26577 2048 := join_covered join_2_12 join_2_13

private theorem join_3_7 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 30673 1048 := join_covered join_2_14 window_120

private theorem join_4_0 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 2001 4096 := join_covered join_3_0 join_3_1

private theorem join_4_1 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 10193 4096 := join_covered join_3_2 join_3_3

private theorem join_4_2 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 18385 4096 := join_covered join_3_4 join_3_5

private theorem join_4_3 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 26577 3096 := join_covered join_3_6 join_3_7

private theorem join_5_0 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 2001 8192 := join_covered join_4_0 join_4_1

private theorem join_5_1 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 18385 7192 := join_covered join_4_2 join_4_3

private theorem join_6_0 : (fun (start count : ℕ) => ∀ i : ℕ, i < count → (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) (start+2*i)) 2001 15384 := join_covered join_5_0 join_5_1

theorem certified_odd_window {n : ℕ} (hn : 2001 ≤ n) (hh : n ≤ 32767) (ho : n%2=1) : (fun (n : ℕ) => ∃ v s t a b : ℕ, Odd v ∧ t ≤ s ∧ b ≤ a ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) % 6=1 ∧ ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2) % 6=1 ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2) * ((a : ℕ)^2+(a : ℕ)*(b : ℕ)+(b : ℕ)^2)) n := by
  have h := join_6_0 ((n-2001)/2) (by omega)
  have e : 2001+2*((n-2001)/2)=n := by omega
  rw [e] at h; exact h

end SolverB.Polygonal

namespace OMA.R_oeis_a242442_R1_H1_R1_H2_R1

open SolverB.Polygonal

/- A product with an odd smaller coordinate in one norm factor suffices globally. -/
def H1 : Prop := ∀ n : ℕ, (∃ v s t m : ℕ, Odd v ∧ t ≤ s ∧ t%2=1 ∧ (s^2+s*t+t^2)%6=1 ∧ m%6=1 ∧
      (∀ p : ℕ, p.Prime → p%3=2 → Even (m.factorization p)) ∧
      6*n+1=6*v^2+(s^2+s*t+t^2)*m) →
  ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w%6=5 ∧
    24*(n:ℤ)+4=3*(u:ℤ)^2+24*(v:ℤ)^2+w^2

/- Only odd inputs beyond the certified interval that avoid the factor criterion remain.
For these inputs it suffices to find one scaled primitive norm of the prescribed orientation. -/
def H2 : Prop := ∀ n : ℕ, 32767 < n → n%2=1 → ¬(∃ v s t m : ℕ, Odd v ∧ t ≤ s ∧ t%2=1 ∧ (s^2+s*t+t^2)%6=1 ∧ m%6=1 ∧
      (∀ p : ℕ, p.Prime → p%3=2 → Even (m.factorization p)) ∧
      6*n+1=6*v^2+(s^2+s*t+t^2)*m) →
  ∃ v c s t : ℕ, Odd v ∧ 0<c ∧ t ≤ s ∧ Nat.Coprime s t ∧
    (∀ p : ℕ, p.Prime → p ∣ s^2+s*t+t^2 → p%3=1) ∧
    (((t:ℤ)*c)%2=1 ∨ ((s:ℤ)*c-(t:ℤ)*c)%3=2 ∨ (s:ℤ)*c-(t:ℤ)*c=1) ∧
    6*n+1=6*v^2+c^2*(s^2+s*t+t^2)

theorem main : H1 → H2 → OMA.R_oeis_a242442_R1_H1_R1.H2 := by
  intro h1 h2 n _ hodd hstart
  by_cases hc : n ≤ 32767
  · exact h1 n ((factor_iff_arithmetic n).1 (certified_odd_window (by omega) hc hodd))
  by_cases hf : (fun (n : ℕ) => ∃ v s t m : ℕ, Odd v ∧ t ≤ s ∧ t%2=1 ∧ ((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2)%6=1 ∧ m%6=1 ∧ (fun (n : ℕ) => ∀ p : ℕ, p.Prime → p%3=2 → Even (n.factorization p)) m ∧ 6*n+1=6*v^2+((s : ℕ)^2+(s : ℕ)*(t : ℕ)+(t : ℕ)^2)*m) n
  · exact h1 n hf
  · exact expand (h2 n (by omega) hodd hf)

theorem multiplier_case : H1 := fun n h => factor_solution ((factor_iff_arithmetic n).2 h)

theorem remaining_equivalence : OMA.R_oeis_a242442_R1_H1_R1.H2 ↔ H2 := by
  refine ⟨?_,main multiplier_case⟩
  intro h n hn ho _
  exact compress (h n (by omega) ho (by omega))

end OMA.R_oeis_a242442_R1_H1_R1_H2_R1

end
