import OMAReductions.R_wpc_morton_silverman_R1

-- Credit: @ordinarybob
/-! Solver B separates periodic points from the time to enter a cycle. The fibre bound includes infinity. For a nonzero monomial twist, any two nonzero preperiodic points have root-of-unity ratio. -/
open scoped BigOperators Polynomial
open Polynomial OMA.S_wpc_morton_silverman
namespace SolverBMorton

lemma single_fibre {K : Type} [Field K] (p q : K[X]) (cp : IsCoprime p q) {d : ℕ}
    (deg : max p.natDegree q.natDegree=d) (hd : 2≤d) (y : Option K) :
    ∃ S : Finset (Option K), S.card≤d ∧ ∀ x, act p q x=y → x∈S := by
  classical
  have pd : p.natDegree≤d := deg ▸ le_max_left _ _
  have qd : q.natDegree≤d := deg ▸ le_max_right _ _
  have unitdeg (u : K[X]) (hu : IsUnit u) : u.natDegree=0 :=
    natDegree_eq_of_degree_eq_some (isUnit_iff_degree_eq_zero.mp hu)
  have qnz : q≠0 := by
    intro h; subst q
    have a := unitdeg p (isCoprime_zero_right.mp cp)
    simp [a] at deg
    omega
  have build (F : K[X]) (nz : F≠0) (size : F.natDegree≤d)
      (root : ∀ x : K, act p q (some x)=y → F.IsRoot x)
      (drop : act p q none=y → F.natDegree<d) :
      ∃ S : Finset (Option K), S.card≤d ∧ ∀ x, act p q x=y → x∈S := by
    let T := F.roots.toFinset.image (some : K → Option K)
    have bound : T.card≤F.natDegree :=
      (Finset.card_image_le.trans F.roots.toFinset_card_le).trans (Polynomial.card_roots' F)
    have hit (x : K) (hx : act p q (some x)=y) : (some x)∈T := by
      apply Finset.mem_image.mpr
      exact ⟨x,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr (root x hx)),rfl⟩
    by_cases h : act p q none=y
    · refine ⟨insert none T,?_,?_⟩
      have := Finset.card_insert_le none T
      have := drop h
      omega
      rintro (_|x) hx
      · simp
      · exact Finset.mem_insert_of_mem (hit x hx)
    · refine ⟨T,bound.trans size,?_⟩
      rintro (_|x) hx
      · exact (h hx).elim
      · exact hit x hx
  cases y with
  | none =>
    apply build q qnz qd
    · intro x hx
      by_contra h
      change ¬q.eval x=0 at h
      simp [act,h] at hx
    · intro h
      by_contra H
      have notlt : ¬q.natDegree<p.natDegree := by omega
      by_cases eqn : p.natDegree=q.natDegree <;> simp [act,notlt,eqn] at h
  | some y =>
    let F := p-C y*q
    have nz : F≠0 := by
      intro e
      have pe : p=C y*q := sub_eq_zero.mp e
      have uq := cp.symm.isUnit_of_dvd (show q∣p from ⟨C y,by rw [pe,mul_comm]⟩)
      have q0 := unitdeg q uq
      have p0 : p.natDegree≤q.natDegree := pe ▸ natDegree_C_mul_le y q
      omega
    have fd : F.natDegree≤d := (natDegree_sub_le _ _).trans (max_le pd ((natDegree_C_mul_le _ _).trans qd))
    apply build F nz fd
    · intro x hx
      by_cases h : q.eval x=0
      · simp [act,h] at hx
      · have eqn : p.eval x/q.eval x=y := by simpa [act,h] using hx
        change F.eval x=0
        simp [F,(div_eq_iff h).mp eqn]
    · intro hx
      by_cases gt : q.natDegree<p.natDegree
      · simp [act,gt] at hx
      by_cases eqn : p.natDegree=q.natDegree
      · have e : p.leadingCoeff/q.leadingCoeff=y := by simpa [act,gt,eqn] using hx
        have num := (div_eq_iff (leadingCoeff_ne_zero.mpr qnz)).mp e
        have dp : d=p.natDegree := by omega
        have dq : d=q.natDegree := by omega
        have van : F.coeff d=0 := by
          simp only [F,coeff_sub,coeff_C_mul]
          rw [show p.coeff d=p.leadingCoeff from dp ▸ rfl, show q.coeff d=q.leadingCoeff from dq ▸ rfl,num,sub_self]
        by_contra hl
        have ed : d=F.natDegree := by omega
        rw [ed] at van
        exact (leadingCoeff_ne_zero.mpr nz) van
      · have yz : y=0 := by simpa [act,gt,eqn] using hx.symm
        simp [F,yz]
        omega

lemma iterate_cover {α : Type} [DecidableEq α] (f : α → α) (d : ℕ)
    (fib : ∀ y, ∃ S : Finset α, S.card ≤ d ∧ ∀ x, f x=y → x∈S) (n : ℕ) (T : Finset α) :
    ∃ S : Finset α, S.card ≤ d^n*T.card ∧ ∀ x, f^[n] x∈T → x∈S := by
  classical
  choose S bound hit using fib
  induction n generalizing T with
  | zero => exact ⟨T,by simp,fun _ h => h⟩
  | succ n ih =>
    let U := T.biUnion S
    have small : U.card ≤ d*T.card := calc
      _ ≤ ∑ y ∈ T, (S y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ T, d := Finset.sum_le_sum fun y _ => bound y
      _ = _ := by simp [mul_comm]
    obtain ⟨V,vsize,vcover⟩ := ih U
    refine ⟨V,?_,?_⟩
    · calc V.card ≤ d^n*U.card := vsize
           _ ≤ _ := Nat.mul_le_mul_left _ small
           _ = _ := by rw [pow_succ]; ring
    · intro x hx
      apply vcover
      rw [Function.iterate_succ_apply'] at hx
      exact Finset.mem_biUnion.mpr ⟨f (f^[n] x),hx,hit _ _ rfl⟩
end SolverBMorton
open Polynomial OMA.S_wpc_morton_silverman
namespace SolverBMortonPower

lemma iter_power {K : Type} [Field K] (d n : ℕ) (x : K) :
    (fun z : K => z^d)^[n] x=x^(d^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ,pow_mul]

lemma root_unity_of_preperiodic {K : Type} [Field K] {d : ℕ} (hd : 2≤d) {x : K} (hx : x≠0)
    (hp : IsPreperiodic (fun z : K => z^d) x) : ∃ r : ℕ, 0<r ∧ x^r=1 := by
  obtain ⟨m,k,hk,eqn⟩ := hp
  rw [iter_power,iter_power] at eqn
  have strict : d^m<d^(m+k) := Nat.pow_lt_pow_right (by omega) (by omega)
  refine ⟨d^(m+k)-d^m,Nat.sub_pos_of_lt strict,?_⟩
  have E : d^(m+k)=d^m+(d^(m+k)-d^m) := (Nat.add_sub_of_le strict.le).symm
  conv_rhs at eqn => rw [E,pow_add]
  exact (mul_left_cancel₀ (pow_ne_zero _ hx) (by simpa using eqn.symm : x^(d^m)*x^(d^(m+k)-d^m)=x^(d^m)*1))

lemma weighted_root {K : Type} [Field K] {a x : K} (ha : a≠0) (hx : x≠0) {d : ℕ} (hd : 2≤d)
    (hp : IsPreperiodic (fun z : K => a*z^d) x) : ∃ r : ℕ, 0<r ∧ (a*x^(d-1))^r=1 := by
  let h := fun z : K => a*z^(d-1)
  have semi : Function.Semiconj h (fun z : K => a*z^d) (fun z : K => z^d) := by
    intro z
    change a*(a*z^d)^(d-1)=(a*z^(d-1))^d
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm d (d-1)]
    have eh : a*a^(d-1)=a^d := by
      nth_rewrite 1 [show a=a^1 by simp]
      rw [← pow_add,show 1+(d-1)=d by omega]
    rw [← mul_assoc,eh]
  apply root_unity_of_preperiodic hd (mul_ne_zero ha (pow_ne_zero _ hx))
  obtain ⟨m,k,hk,e⟩ := hp
  refine ⟨m,k,hk,?_⟩
  change (fun z : K => z^d)^[m] (h x) = (fun z : K => z^d)^[m+k] (h x)
  rw [← semi.iterate_right m x,← semi.iterate_right (m+k) x,e]

lemma ratio_torsion {K : Type} [Field K] {a x y : K} (ha : a≠0) (hx : x≠0) (hy : y≠0) {d : ℕ} (hd : 2≤d)
    (X : IsPreperiodic (fun z : K => a*z^d) x) (Y : IsPreperiodic (fun z : K => a*z^d) y) :
    ∃ r : ℕ, 0<r ∧ (x/y)^r=1 := by
  obtain ⟨u,up,ux⟩ := weighted_root ha hx hd X
  obtain ⟨v,vp,vy⟩ := weighted_root ha hy hd Y
  have h1 : (a*x^(d-1))^(u*v)=1 := by rw [pow_mul,ux,one_pow]
  have h2 : (a*y^(d-1))^(u*v)=1 := by rw [Nat.mul_comm u v,pow_mul,vy,one_pow]
  have h3 : (x/y)^(d-1)=(a*x^(d-1))/(a*y^(d-1)) := by
    rw [div_pow]
    field_simp
  refine ⟨(d-1)*(u*v),Nat.mul_pos (by omega) (Nat.mul_pos up vp),?_⟩
  rw [pow_mul,h3,div_pow,h1,h2,div_self (by norm_num)]
end SolverBMortonPower
namespace OMA.R_wpc_morton_silverman_R1_H2_R1
open SolverBMorton Polynomial OMA.S_wpc_morton_silverman

/-- Cover just the periodic points, uniformly over all fields and maps of the prescribed degrees. -/
def H1 : Prop :=
  ∀ d D : ℕ, 2≤d → 2≤D → ∃ P : ℕ,
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K=D →
      ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree=d →
        ∃ T : Finset (Option K), T.card≤P ∧
          ∀ x : Option K, (∃ k : ℕ, 0<k ∧ (act p q)^[k] x=x) → x∈T
/-- A uniform entry time into the eventual cycle, independent of the cycle length. -/
def H2 : Prop :=
  ∀ d D : ℕ, 2≤d → 2≤D → ∃ L : ℕ,
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K=D →
      ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree=d →
        ∀ x : Option K, IsPreperiodic (act p q) x →
          ∃ k : ℕ, 0<k ∧ (act p q)^[k] ((act p q)^[L] x)=(act p q)^[L] x
theorem main : H1 → H2 → OMA.R_wpc_morton_silverman_R1.H2 := by
  classical
  intro periods tails d D hd hD
  obtain ⟨P,pbound⟩ := periods d D hd hD
  obtain ⟨L,lbound⟩ := tails d D hd hD
  refine ⟨d^L*P,?_⟩
  intro K _ _ KD p q cp degree
  obtain ⟨T,tcard,thit⟩ := pbound K KD p q cp degree
  obtain ⟨A,acard,ahit⟩ := iterate_cover (act p q) d (single_fibre p q cp degree hd) L T
  have incl : {x : Option K | IsPreperiodic (act p q) x} ⊆ (A : Set (Option K)) := fun x hx =>
    ahit x (thit _ (lbound K KD p q cp degree x hx))
  constructor
  · have c := Set.ncard_le_ncard incl A.finite_toSet
    rw [Set.ncard_coe_finset] at c
    exact c.trans (acard.trans (Nat.mul_le_mul_left _ tcard))
  · exact A.finite_toSet.subset incl
end OMA.R_wpc_morton_silverman_R1_H2_R1
