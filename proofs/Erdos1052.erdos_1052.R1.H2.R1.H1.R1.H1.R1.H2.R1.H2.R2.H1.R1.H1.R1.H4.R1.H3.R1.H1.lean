import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H3_R1

/-! The strict ratio of two unit-fraction products bounds their denominators
at fixed support size. The height induction is the earlier 43-supplier argument.
Here the support size is bounded by counting only primes one modulo three
whose shifted odd prime factors are also one modulo three. -/

open Finset

namespace OMA.Indirect43Height

/-- Numerator of the unit-fraction product for these denominators. -/
def shifted (s : Multiset ℕ) : ℕ := (s.map (fun x => x+1)).prod

private theorem shifted_cons (x : ℕ) (s : Multiset ℕ) :
    shifted (x ::ₘ s) = (x+1)*shifted s := by simp [shifted]

private theorem positive_product (s : Multiset ℕ) (positive : ∀x∈s, 0<x) :
    0<s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons]
    exact Nat.mul_pos (positive x (Multiset.mem_cons_self ..))
      (ih (fun y hy => positive y (Multiset.mem_cons_of_mem hy)))

private theorem shifted_ge (s : Multiset ℕ) : s.prod ≤ shifted s := by
  induction s using Multiset.induction_on with
  | empty => simp [shifted]
  | cons x s ih =>
    rw [Multiset.prod_cons,shifted_cons]
    exact Nat.mul_le_mul (by omega) ih

/-- Control the excess of the product using only its least permitted denominator. -/
private theorem envelope (d : ℕ) (s : Multiset ℕ)
    (least : ∀x∈s, d≤x) (positive : ∀x∈s, 0<x) :
    shifted s ≤ 2^s.card * s.prod ∧
      d * shifted s ≤ (d+2^s.card)*s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp [shifted]
  | cons x s ih =>
    have dx := least x (Multiset.mem_cons_self ..)
    have xp := positive x (Multiset.mem_cons_self ..)
    obtain ⟨h,h'⟩ := ih (fun y hy => least y (Multiset.mem_cons_of_mem hy))
      (fun y hy => positive y (Multiset.mem_cons_of_mem hy))
    simp only [shifted_cons,Multiset.card_cons,Multiset.prod_cons,pow_succ]
    constructor
    · calc
        (x+1)*shifted s ≤ (2*x)*(2^s.card*s.prod) := Nat.mul_le_mul (by omega) h
        _ = _ := by ring
    · calc
        d*((x+1)*shifted s) = x*(d*shifted s)+d*shifted s := by ring
        _ ≤ x*((d+2^s.card)*s.prod)+x*(2^s.card*s.prod) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h') (Nat.mul_le_mul dx h)
        _ = _ := by ring

/-- An explicit upper bound for all denominators in a product of a given length. -/
def height : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, A =>
    let first := A*2^(k+1)
    max first (height k (A*(first+1)))

theorem factors_bounded (k : ℕ) : ∀(C A R : ℕ) (s : Multiset ℕ), s.card=k →
    0<A → A≤C → (∀x∈s,0<x) → A*shifted s=R*s.prod → ∀x∈s,x≤height k C := by
  induction k with
  | zero =>
    intro C A R s size _ _ _ _ x mem
    have eq : s=0 := Multiset.card_eq_zero.mp size
    subst s
    simp at mem
  | succ k ih =>
    intro C A R s size ap ac positive balance
    have nonempty : s.toFinset.Nonempty := by
      by_contra h
      have nil : s=0 := by simpa using h
      simp [nil] at size
    let d := s.toFinset.min' nonempty
    have dm : d∈s := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
    have least : ∀x∈s,d≤x := fun x hx =>
      Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hx)
    let tail := s.erase d
    have decomp : d ::ₘ tail = s := Multiset.cons_erase dm
    have count : tail.card=k := by
      have h := congrArg Multiset.card decomp
      simp only [Multiset.card_cons,size] at h
      omega
    have tailpos : ∀x∈tail,0<x := fun x hx =>
      positive x (decomp ▸ Multiset.mem_cons_of_mem hx)
    have tp := positive_product tail tailpos
    have strict : s.prod < shifted s := by
      rw [←decomp, Multiset.prod_cons, shifted_cons]
      calc
        d*tail.prod < (d+1)*tail.prod := by nlinarith
        _ ≤ (d+1)*shifted tail := Nat.mul_le_mul_left _ (shifted_ge tail)
    have gap : A<R := by
      by_contra! rev
      have small := Nat.mul_le_mul_right s.prod rev
      have strong := Nat.mul_lt_mul_of_pos_left strict ap
      omega
    have ep := (envelope d s least positive).2
    have prodpos := positive_product s positive
    have cancel : d*R ≤ A*(d+2^s.card) := by
      refine Nat.le_of_mul_le_mul_right (c:=s.prod) ?_ prodpos
      calc
        (d*R)*s.prod = d*(R*s.prod) := by ring
        _ = A*(d*shifted s) := by rw [←balance]; ring
        _ ≤ A*((d+2^s.card)*s.prod) := Nat.mul_le_mul_left _ ep
        _ = _ := by ring
    have inc := Nat.mul_le_mul_left d (show A+1≤R by omega)
    have boundA : d ≤ A*2^s.card := by nlinarith only [inc,cancel]
    have bound : d≤C*2^(k+1) := by
      rw [size] at boundA
      exact boundA.trans (Nat.mul_le_mul_right _ ac)
    have cap : A*(d+1)≤C*(C*2^(k+1)+1) :=
      Nat.mul_le_mul ac (by omega)
    have tailbal : (A*(d+1))*shifted tail=(R*d)*tail.prod := by
      rw [←decomp,shifted_cons,Multiset.prod_cons] at balance
      simpa only [Nat.mul_assoc] using balance
    have all := ih (C*(C*2^(k+1)+1)) (A*(d+1)) (R*d) tail count
      (Nat.mul_pos ap (by omega)) cap tailpos tailbal
    intro x hx
    rw [←decomp,Multiset.mem_cons] at hx
    rcases hx with rfl|rest
    · exact bound.trans (le_max_left _ _)
    · exact (all _ rest).trans (le_max_right _ _)

private theorem coefficient_coprime {r : ℕ} (hr : r.Prime) (ne : r ≠ 2) (h : r%3 = 2)
    (a : ℕ) : r.Coprime (2^(a+1)*(3^8*43)) :=
  ((Nat.coprime_primes hr Nat.prime_two).mpr ne).pow_right _ |>.mul_right
    ((((Nat.coprime_primes hr Nat.prime_three).mpr (by omega)).pow_right _).mul_right
       ((Nat.coprime_primes hr (by decide : Nat.Prime 43)).mpr (by omega)))

private theorem denominator_charge {a d : ℕ} {S : Finset ℕ}
    (bal : (2^a+1)*2^19*(∏ p ∈ S,(p+1))=2^(a+1)*(3^8*43)*(∏ p ∈ S,p))
    (hit : d ∣ ∏ p ∈ S,(p+1)) :
    d ∣ 2^(a+1)*(3^8*43)*(∏ p ∈ S,p) := by
  rw [←bal]
  exact hit.trans (Nat.dvd_mul_left _ _)

private theorem ternary_budget {a : ℕ} {S : Finset ℕ}
    (prime : ∀p∈S,p.Prime ∧ p ≠ 3)
    (bal : (2^a+1)*2^19*(∏ p ∈ S,(p+1))=2^(a+1)*(3^8*43)*(∏ p ∈ S,p)) :
    (S.filter (fun p => p % 3 = 2)).card ≤ 8 := by
  let F := S.filter (fun p => p % 3 = 2)
  have each : (∏ _p ∈ F,(3:ℕ)) ∣ ∏ p ∈ F,(p+1) := by
    apply prod_dvd_prod_of_dvd
    intro p hp
    have := (mem_filter.mp hp).2
    omega
  rw [prod_const] at each
  have divs := each.trans (prod_dvd_prod_of_subset F S (fun p => p+1) (filter_subset ..))
  have left := divs.trans (Nat.dvd_mul_left (∏p∈S,(p+1)) ((2^a+1)*2^19))
  rw [bal] at left
  have grouped : 3^F.card ∣ 3^8*((2^(a+1)*43)*(∏ p ∈ S,p)) := by
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using left
  have cp : Nat.Coprime 3 ((2^(a+1)*43)*(∏p∈S,p)) :=
    ((((by decide : Nat.Coprime 3 2).pow_right _).mul_right (by decide : Nat.Coprime 3 43)).mul_right
      (Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes Nat.prime_three (prime p hp).1).mpr (prime p hp).2.symm))
  have le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (3:ℕ))).mp
    ((cp.pow_left _).dvd_of_dvd_mul_right grouped)
  change F.card ≤ 8
  omega

private theorem exceptional_shift_budget {a : ℕ} {S : Finset ℕ}
    (prime : ∀p∈S,p.Prime ∧ p ≠ 3)
    (bal : (2^a+1)*2^19*(∏ p ∈ S,(p+1))=2^(a+1)*(3^8*43)*(∏ p ∈ S,p)) :
    (S.filter (fun p => ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2)).card ≤ 8 := by
  classical
  let mixed (p : ℕ) : Prop := ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2
  have squarefree : Squarefree (∏p∈S,p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq diff
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime _ hp).1 (prime _ hq).1).mpr diff)
    · intro p hp
      exact (Nat.prime_iff.mp (prime _ hp).1).squarefree
  let f (p : ℕ) := if h : mixed p then h.choose else 0
  have info {p : ℕ} (hp : mixed p) :
      (f p).Prime ∧ f p ∣ p+1 ∧ f p ≠ 2 ∧ f p % 3 = 2 := by
    simp only [f,dif_pos hp]
    obtain ⟨m,ne,mod⟩ := hp.choose_spec
    exact ⟨(Nat.mem_primeFactors.mp m).1,(Nat.mem_primeFactors.mp m).2.1,ne,mod⟩
  let F := S.filter (fun p => p%3=2)
  have into : Set.MapsTo f (S.filter mixed) F := by
    intro p hp
    obtain ⟨mp,w⟩ := mem_filter.mp hp
    obtain ⟨rp,rd,ne,mod⟩ := info w
    have rhs := denominator_charge bal (rd.trans (dvd_prod_of_mem (fun v : ℕ => v+1) mp))
    have inside := (coefficient_coprime rp ne mod a).dvd_of_dvd_mul_left rhs
    obtain ⟨t,mt,rt⟩ := ((Nat.prime_iff.mp rp).dvd_finsetProd_iff (S:=S) id).mp inside
    have same := (Nat.prime_dvd_prime_iff_eq rp (prime _ mt).1).mp rt
    exact mem_filter.mpr ⟨same.symm ▸ mt,mod⟩
  have inj : Set.InjOn f (S.filter mixed) := by
    intro p hp t ht equal
    obtain ⟨mp,wp⟩ := mem_filter.mp hp
    obtain ⟨mt,wt⟩ := mem_filter.mp ht
    obtain ⟨rp,dp,ne,mod⟩ := info wp
    have dt : f p ∣ t+1 := equal ▸ (info wt).2.1
    by_contra diff
    have sub : ({p,t} : Finset ℕ) ⊆ S := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | h
      · exact mp
      · simpa only [Finset.mem_singleton.mp h] using mt
    have twice : f p*f p ∣ ∏v∈({p,t}:Finset ℕ),(v+1) := by
      simpa [diff] using Nat.mul_dvd_mul dp dt
    have rhs := denominator_charge bal
      (twice.trans (prod_dvd_prod_of_subset _ _ (fun v => v+1) sub))
    exact (rp.coprime_iff_not_dvd.mp (coefficient_coprime rp ne mod a))
      (squarefree.dvd_of_squarefree_of_mul_dvd_mul_left rhs)
  exact (card_le_card_of_injOn f into inj).trans (ternary_budget prime bal)

end OMA.Indirect43Height

open OMA.Indirect43Height

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  classical
  intro k
  refine ⟨(Finset.range (k+17)).sup (fun j => height (j+1) (2^18)), ?_⟩
  intro a S prime clean bal
  let mixed (p : ℕ) : Prop := ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2
  have paid := exceptional_shift_budget prime bal
  have residue := ternary_budget prime bal
  let T := S.filter (fun p => p%3 = 1)
  have residue_eq : S.filter (fun p => ¬p%3=1) = S.filter (fun p => p%3=2) := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hp, h⟩
      have n3 : ¬3 ∣ p := Nat.prime_three.coprime_iff_not_dvd.mp
        ((Nat.coprime_primes Nat.prime_three (prime _ hp).1).mpr (prime _ hp).2.symm)
      exact ⟨hp, by omega⟩
    · rintro ⟨hp, h⟩
      exact ⟨hp, by omega⟩
  have positive_class := card_filter_add_card_filter_not (s := S) (fun p => p%3=1)
  rw [residue_eq] at positive_class
  have split := card_filter_add_card_filter_not (s := T) mixed
  have incl : T.filter mixed ⊆ S.filter mixed := by
    intro p hp
    obtain ⟨pm, factor⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp pm).1, factor⟩
  have good : T.filter (fun p => ¬mixed p) = S.filter (fun p => p%3=1 ∧ ¬mixed p) := by
    ext p
    simp [T, and_assoc]
  rw [good] at split
  have tcap : T.card ≤ 8 + k :=
    split ▸ Nat.add_le_add ((card_le_card incl).trans paid) clean
  have size : S.card ≤ (8+k)+8 := positive_class ▸ Nat.add_le_add tcap residue
  have key : S.card ∈ Finset.range (k+17) := Finset.mem_range.mpr (by omega)
  have outer := Finset.le_sup (f:=fun j => height (j+1) (2^18)) key
  let s : Multiset ℕ := (2^a) ::ₘ S.val
  have scard : s.card = S.card+1 := by simp [s]
  have positives : ∀x∈s, 0<x := by
    intro x xm
    change x ∈ (2^a) ::ₘ S.val at xm
    rcases Multiset.mem_cons.mp xm with rfl | inside
    · positivity
    · exact (prime _ inside).1.pos
  have prodId : S.val.prod=∏p∈S,p := by
    change S.val.prod=(S.val.map (fun t => t)).prod
    simp
  have ratio : 2^18*shifted s=(43*3^8)*s.prod := by
    change 2^18*shifted ((2^a) ::ₘ S.val)=(43*3^8)*(((2^a) ::ₘ S.val).prod)
    rw [shifted_cons,Multiset.prod_cons,prodId]
    change 2^18*((2^a+1)*(∏ p∈S,(p+1)))=(43*3^8)*(2^a*(∏p∈S,p))
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(2:ℕ))
    calc
      _ = (2^a+1)*2^19*(∏p∈S,(p+1)) := by ring
      _ = _ := bal
      _ = _ := by rw [pow_succ (2:ℕ) a]; ring
  have bound := factors_bounded (S.card+1) (2^18) (2^18) (43*3^8) s scard
    (by decide) le_rfl positives ratio
  exact ⟨(bound _ (Multiset.mem_cons_self ..)).trans outer,
    fun p hp => (bound _ (Multiset.mem_cons_of_mem hp)).trans outer⟩
