import OMAStatements.S_mo_270661

/-!
MO 270661, https://mathoverflow.net/questions/270661.
Statement credit @jarrettbranch. Compare OEIS A260212 (triple starts)
and the Rouse–Yang result on triples referenced by OEIS A254625.

Order the triple starts by size. The remaining question is whether
unit gaps recur arbitrarily late. We build an infinite subsequence by
x² - 6y² = 3 and n+1 = (x³-3x)/2. Both adjacent shifts have explicit
square factors. We also check the strict endpoint at n+3: equality
of its core squared with n would force the core to divide 3.
-/

namespace OMA.R_mo_270661_R3

open OMA.S_mo_270661

/-- Removing a square leaves a multiple of the squarefree part. -/
def H1 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → sfp (a*b^2) ∣ a

/-- Unit gaps recur in the increasing enumeration of triple starts. -/
def H2 : Prop :=
  let t := Nat.nth fun n : ℕ => ∀ i : ℕ, i < 3 → sfp (n+i)^2 < n
  ∀ K : ℕ, ∃ k > K, t (k+1) = t k + 1

theorem pell (B : ℕ) : ∃ u y : ℕ, B+13 ≤ u ∧ 0 < y ∧
    (2*u+1)^2 = 6*y^2+3 := by
  induction B with
  | zero => exact ⟨13,11,by decide,by decide,by decide⟩
  | succ B ih =>
    obtain ⟨u,y,hu,hy,e⟩ := ih
    refine ⟨5*u+6*y+2,4*u+5*y+2,by omega,by omega,?_⟩
    nlinarith only [e]

theorem triples (h : H1) :
    (Set.ofPred fun n : ℕ => ∀ i : ℕ, i < 3 → sfp (n+i)^2 < n).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨u,y,hu,hy,e⟩ := pell B
  let n := 2*(2*u-1)*(u+1)^2
  have large : (6*u+3)^2 < n := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (by omega : 13 ≤ u)
    unfold n
    rw [hv,show 2*(13+v)-1 = 25+2*v by omega]
    ring_nf
    omega
  have bound (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (le : a ≤ 6*u+3) :
      sfp (a*b^2)^2 < n :=
    lt_of_le_of_lt (Nat.pow_le_pow_left ((Nat.le_of_dvd ha (h a b ha hb)).trans le) 2) large
  refine ⟨n,?_,by nlinarith⟩
  change ∀ i : ℕ, i < 3 → sfp (n+i)^2 < n
  intro i hi
  have sub : 2*u-1+1 = 2*u := by omega
  have mid : n+1 = (6*u+3)*y^2 := by
    unfold n
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    linear_combination 4*(u+1)^2 * sub + (2*u+1) * e
  have high : n+2 = 2*(2*u+3)*u^2 := by
    unfold n
    linear_combination 2*(u+1)^2 * sub
  interval_cases i
  · exact bound _ _ (by omega : 0 < 2*(2*u-1)) (by omega : 0 < u+1) (by omega)
  · rw [mid]; exact bound _ _ (by omega) hy le_rfl
  · rw [high]; exact bound _ _ (by omega) (by omega) (by omega)

theorem necessary (h : H1) (sol : type_of% @OMA.S_mo_270661.main) : H2 := by
  classical
  let p := fun n : ℕ => ∀ i : ℕ, i < 3 → sfp (n+i)^2 < n
  have inf : (Set.ofPred p).Infinite := triples h
  have sm := Nat.nth_strictMono inf
  intro K
  obtain ⟨n,hn,good⟩ := sol (Nat.nth p K)
  have f : p n := fun i hi => good i (by omega)
  have g : p (n+1) := by
    intro i hi
    rw [show n+1+i = n+(i+1) by omega]
    exact (good (i+1) (by omega)).trans (Nat.lt_succ_self _)
  let k := Nat.count p n
  let j := Nat.count p (n+1)
  have ek : Nat.nth p k = n := Nat.nth_count f
  have ej : Nat.nth p j = n+1 := Nat.nth_count g
  have kj : k < j := sm.lt_iff_lt.mp (by omega)
  refine ⟨k,sm.lt_iff_lt.mp (by omega),?_⟩
  change Nat.nth p (k+1) = Nat.nth p k + 1
  have upper := sm.monotone (show k+1 ≤ j from kj)
  have lower : Nat.nth p k < Nat.nth p (k+1) := sm (Nat.lt_succ_self k)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_270661.main := by
  intro h gap N
  let p := fun n : ℕ => ∀ i : ℕ, i < 3 → sfp (n+i)^2 < n
  have inf : (Set.ofPred p).Infinite := triples h
  obtain ⟨k,hk,eq⟩ := gap (N+9)
  let n := Nat.nth p k
  have nk : k ≤ n := Nat.le_nth fun hf => (inf hf).elim
  have a : p n := Nat.nth_mem_of_infinite inf k
  have b : p (n+1) := eq ▸ Nat.nth_mem_of_infinite inf (k+1)
  refine ⟨n,by omega,?_⟩
  intro i hi
  by_cases lt : i < 3
  · exact a i lt
  have := b 2 (by decide)
  rw [show i = 3 by omega]
  change sfp (n+3)^2 < n+1 at this
  by_contra bad
  have he : sfp (n+3)^2 = n := by omega
  have dv : sfp (n+3) ∣ n+3 := by simpa using h (n+3) 1 (by omega) (by decide)
  have dn : sfp (n+3) ∣ n := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (dvd_of_eq he)
  have := Nat.le_of_dvd (by decide : 0 < 3) ((Nat.dvd_add_right dn).mp dv)
  nlinarith

end OMA.R_mo_270661_R3
