import OMAStatements.S_oeis_a002071
import Mathlib

namespace OMA.R_oeis_a002071_R1

open Finset OMA.S_oeis_a002071

/-- Upper certificates enumerate Pell powers for squarefree divisors of the
primorial. Only smooth candidates with positive starting value are counted. -/
def H1 : Prop := ∀ i : Fin 17,
  let B := Nat.nth Nat.Prime (19+i.val)
  let primes := (range (B+1)).filter Nat.Prime
  let R := primes.prod id
  let D := R.divisors.filter (fun d => 1 < d ∧ Squarefree d)
  ∃ G : (d : ℕ) → Pell.Solution₁ (d : ℤ),
    (∀ d ∈ D, Pell.IsFundamental (G d)) ∧
    let C := D.biUnion (fun d => (range (Nat.log 2 (2*R^2+1)+1)).image
      (fun j : ℕ => (((G d)^j).x.toNat-1)/2))
    (C.filter (fun x => 0 < x ∧ (x*(x+1)).primeFactors ⊆ primes)).card ≤ counts i

/-- Independent lower certificates give distinct starting values and the
two lists of prime factors for each neighboring pair. -/
def H2 : Prop := ∀ i : Fin 17, ∃ W : Finset ℕ, counts i ≤ W.card ∧
  ∀ x ∈ W, 0 < x ∧ ∃ u v : List ℕ, u.prod=x ∧ v.prod=x+1 ∧
    ∀ q ∈ u++v, q.Prime ∧ q ≤ Nat.nth Nat.Prime (19+i.val)

lemma pell_growth {d : ℕ} {g : Pell.Solution₁ (d:ℤ)} (fg : Pell.IsFundamental g)
    (j : ℕ) : (2:ℤ)^j ≤ (g^j).x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hy : 0 ≤ (g^j).y := by
      cases j with
      | zero => simp
      | succ j => exact (Pell.Solution₁.y_pow_succ_pos fg.x_pos fg.2.1 j).le
    rw [pow_succ,pow_succ,Pell.Solution₁.x_mul]
    have a := mul_le_mul_of_nonneg_right ih (by decide : (0:ℤ) ≤ 2)
    have b := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ g.x by have := fg.1; omega)
      (Pell.Solution₁.x_pow_pos fg.x_pos j).le
    have c := mul_nonneg (Int.natCast_nonneg d) (mul_nonneg hy fg.2.1.le)
    nlinarith only [a,b,c]

/-- Effective abc bounds the first coordinate. The squarefree kernel of the
product selects a single Pell equation whose positive powers exhaust it. -/
lemma pell_cover {B x : ℕ} (abc : effectiveAbc) (hx : x ∈ smoothPairs B) :
    let primes := (range (B+1)).filter Nat.Prime
    let R := primes.prod id
    ∃ d ∈ R.divisors, 1 < d ∧ Squarefree d ∧
      ∀ g : Pell.Solution₁ (d:ℤ), Pell.IsFundamental g →
        ∃ j ≤ Nat.log 2 (2*R^2+1), ((g^j).x.toNat-1)/2 = x := by
  classical
  let primes := (range (B+1)).filter Nat.Prime
  let R := primes.prod id
  change ∃ d ∈ R.divisors, 1 < d ∧ Squarefree d ∧
    ∀ g : Pell.Solution₁ (d:ℤ), Pell.IsFundamental g →
      ∃ j ≤ Nat.log 2 (2*R^2+1), ((g^j).x.toNat-1)/2 = x
  obtain ⟨pos,smooth⟩ := hx
  have sub : (x*(x+1)).primeFactors ⊆ primes := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have small := smooth p pp (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),pp⟩
  have rpos : 0 < R := prod_pos (fun p hp => (mem_filter.mp hp).2.pos)
  have rad : (x*(x+1)).primeFactors.prod id ∣ R := prod_dvd_prod_of_subset _ _ _ sub
  have ub := abc 1 x (by decide) pos (Nat.coprime_one_left x)
  simp only [one_mul, show 1+x=x+1 by omega] at ub
  have small : x+1 < R^2 := ub.trans_le (Nat.pow_le_pow_left (Nat.le_of_dvd rpos rad) 2)
  have ypos := Nat.mul_pos pos (Nat.succ_pos x)
  obtain ⟨d,s,dp,sp,decomp,sqf⟩ := Nat.sq_mul_squarefree_of_pos ypos
  have ddiv : d ∣ x*(x+1) := decomp ▸ dvd_mul_left d (s^2)
  have dsub := (Nat.primeFactors_mono ddiv ypos.ne').trans sub
  have dr : d ∣ R := by
    rw [← Nat.prod_primeFactors_of_squarefree sqf]
    exact prod_dvd_prod_of_subset _ _ _ dsub
  have dlarge : 1 < d := by
    by_contra! le
    have eq : d=1 := by omega
    simp only [eq,mul_one] at decomp
    by_cases st : s ≤ x
    · nlinarith [Nat.pow_le_pow_left st 2]
    · nlinarith [Nat.pow_le_pow_left (show x+1 ≤ s by omega) 2]
  refine ⟨d,Nat.mem_divisors.mpr ⟨dr,rpos.ne'⟩,dlarge,sqf,?_⟩
  intro g fg
  have di : (s:ℤ)^2*(d:ℤ) = (x:ℤ)*(x+1) := by exact_mod_cast decomp
  let a : Pell.Solution₁ (d:ℤ) := Pell.Solution₁.mk (2*(x:ℤ)+1) (2*(s:ℤ))
    (by linear_combination -4*di)
  obtain ⟨j,gen⟩ := fg.eq_pow_of_nonneg (a:=a)
    (by change 0 < 2*(x:ℤ)+1; positivity) (by change 0 ≤ 2*(s:ℤ); positivity)
  have coord : (g^j).x = 2*(x:ℤ)+1 := gen ▸ rfl
  have exp := pell_growth fg j
  rw [coord] at exp
  have ej : (2:ℕ)^j ≤ 2*x+1 := by exact_mod_cast exp
  refine ⟨j,Nat.le_log_of_pow_le (by decide) (ej.trans (by omega)),?_⟩
  rw [coord]
  omega

lemma smooth_of_lists {B x : ℕ} (pos : 0 < x) {u v : List ℕ} (hu : u.prod=x)
    (hv : v.prod=x+1) (allowed : ∀ q ∈ u++v, q.Prime ∧ q ≤ B) : x ∈ smoothPairs B := by
  refine ⟨pos,?_⟩
  intro p pp dv
  have aux (l : List ℕ) (h : ∀ q ∈ l, q.Prime ∧ q ≤ B) (div : p ∣ l.prod) : p ≤ B := by
    induction l with
    | nil => exact (pp.not_dvd_one div).elim
    | cons a l ih =>
      obtain ⟨ap,ab⟩ := h a (by simp)
      rcases pp.dvd_mul.mp div with d | d
      · exact ((ap.eq_one_or_self_of_dvd p d).resolve_left pp.ne_one) ▸ ab
      · exact ih (fun q hq => h q (by simp [hq])) d
  exact aux (u++v) allowed (by simpa [hu,hv] using dv)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002071.main := by
  classical
  intro upper lower abc i
  let B := Nat.nth Nat.Prime (19+i.val)
  let primes := (range (B+1)).filter Nat.Prime
  let R := primes.prod id
  let D := R.divisors.filter (fun d => 1 < d ∧ Squarefree d)
  obtain ⟨G,fund,budget⟩ := upper i
  let C := D.biUnion (fun d => (range (Nat.log 2 (2*R^2+1)+1)).image
    (fun j : ℕ => (((G d)^j).x.toNat-1)/2))
  let E := C.filter (fun x => 0 < x ∧ (x*(x+1)).primeFactors ⊆ primes)
  change E.card ≤ counts i at budget
  have cover : smoothPairs B ⊆ (E : Set ℕ) := by
    intro x hx
    obtain ⟨d,dr,lg,sqf,all⟩ := pell_cover abc hx
    have hd : d∈D := mem_filter.mpr ⟨dr,lg,sqf⟩
    obtain ⟨j,hj,eq⟩ := all (G d) (fund d hd)
    change j ≤ Nat.log 2 (2*R^2+1) at hj
    apply mem_filter.mpr
    refine ⟨mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨dr,lg,sqf⟩,mem_image.mpr ⟨j,mem_range.mpr (by omega),eq⟩⟩,
      hx.1,?_⟩
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have bound := hx.2 p pp (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),pp⟩
  have top : (smoothPairs B).ncard ≤ E.card := by simpa using Set.ncard_le_ncard cover E.finite_toSet
  obtain ⟨W,lb,cert⟩ := lower i
  have sub : (W : Set ℕ) ⊆ smoothPairs B := by
    intro x hx
    obtain ⟨pos,u,v,hu,hv,allowed⟩ := cert x hx
    exact smooth_of_lists pos hu hv allowed
  have bot : W.card ≤ (smoothPairs B).ncard := by
    simpa using Set.ncard_le_ncard sub (E.finite_toSet.subset cover)
  exact le_antisymm (top.trans budget) (lb.trans bot)

end OMA.R_oeis_a002071_R1
