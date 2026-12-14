import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H1_R1
import Mathlib.Tactic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Chain

/-! Bound the binary exponent in the 1783 support branch at valuation ten of the exponent of 257. The proof uses the ordinary supply identity from the registered ancestors and the two support cases identified in public reductions #54070 and #70775. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
section
/- Uses the public path estimate of @adammcarter and the 1783 cases identified in project PRs #54070 and #70775. -/
namespace Whole257CutTail
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
abbrev mass (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev T : ℕ := 1048576

private theorem fixed_fibre {L : Finset ℕ} {j s : ℕ} (H : 3 ≤ 2^s * 257^j)
    (low : 2^s*257^j ≤ T) (shape : ∀ x ∈ L, ∃ k, x+1=2^k*257^j)
    (large : ∀ x ∈ L, T < x) :
    (∏ x ∈ L, B x) ≤ ((2^s*257^j : ℕ):ℚ)/(((2^s*257^j : ℕ):ℚ)-2) := by
  apply fiber_bound H
  intro x hx
  obtain ⟨k,h⟩ := shape x hx
  have hs : s < k := by
    by_contra! hk
    have := Nat.mul_le_mul_right (257^j) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    have := large x hx
    omega
  refine ⟨k-s,by omega,?_⟩
  rw [h,←mul_assoc,←pow_add,Nat.sub_add_cancel hs.le]

theorem smooth_large {L : Finset ℕ} (large : ∀ x ∈ L,T < x)
    (shape : ∀ x ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ x+1=2^k*257^j) :
    (∏ x ∈ L,B x) ≤ (1048576:ℚ)/1048564 := by
  classical
  choose! k j h using shape
  let F (n : ℕ) := L.filter fun x => j x = n
  let R := L.filter fun x => 3 ≤ j x
  have split : (∏ x ∈ L,B x) = (∏ x ∈ F 0,B x)*(∏ x ∈ F 1,B x)*
      (∏ x ∈ F 2,B x)*(∏ x ∈ R,B x) := by
    have bucket : ∀ n, (L.filter fun x => n ≤ j x) =
        (F n) ∪ (L.filter fun x => n+1 ≤ j x) := by
      intro n; ext x
      simp only [F, mem_union, mem_filter]
      constructor
      · rintro ⟨hx,hle⟩
        by_cases he : j x=n
        · exact Or.inl ⟨hx,he⟩
        · exact Or.inr ⟨hx,by omega⟩
      · rintro (⟨hx,he⟩|⟨hx,he⟩) <;> exact ⟨hx,by omega⟩
    have step (n : ℕ) : (∏ x ∈ L.filter (fun x => n ≤ j x),B x) =
        (∏ x ∈ F n,B x)*(∏ x ∈ L.filter (fun x => n+1 ≤ j x),B x) := by
      rw [bucket n, prod_union]
      exact disjoint_left.mpr fun x ha hb => by
        have := (mem_filter.mp (show x∈ L.filter (fun x=> j x=n) from ha)).2
        have := (mem_filter.mp hb).2
        omega
    have h0 := step 0
    simp only [Nat.zero_le,filter_true, Nat.zero_add] at h0
    rw [h0,step 1,step 2]
    change _ = _ * ∏ x ∈ L.filter (fun x=>3 ≤ j x),B x
    ring
  have fixed (n s : ℕ) (h1 : 3 ≤ 2^s*257^n) (h2 : 2^s*257^n ≤ T) :=
    fixed_fibre (L:=F n) h1 h2 (fun x hx => by
      obtain ⟨hxL,he⟩ := mem_filter.mp (show x∈ L.filter (fun x=>j x=n) from hx)
      exact ⟨k x,he ▸ (h x hxL).2⟩) (fun x hx => large x (mem_filter.mp hx).1)
  have a := fixed 0 20 (by decide) (by decide)
  have b := fixed 1 11 (by decide) (by decide)
  have c := fixed 2 3 (by decide) (by decide)
  have d := zleaf_bound (z:=257) (by decide) 3 (by decide) R (fun x hx =>
    ⟨k x,j x,(h x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2,(h x (mem_filter.mp hx).1).2⟩)
  have nonneg {K : Finset ℕ} (hK : K ⊆ L) : 0 ≤ ∏ x ∈ K,B x :=
    prod_nonneg fun x hx => B_nonneg (by have := large x (hK hx); omega)
  have hB := mul_le_mul a b (nonneg (filter_subset _ _)) (by norm_num)
  have hC := mul_le_mul hB c (nonneg (filter_subset _ _)) (by norm_num)
  have hD := mul_le_mul hC d (nonneg (filter_subset _ _)) (by norm_num)
  rw [split]
  exact hD.trans (by norm_num)

theorem actual_cut {m e : ℕ} {P : Finset ℕ} (pr : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+257^e)* ∏p∈P,(p+1)=2^(m+1)*257^e* ∏p∈P,p) :
    let S := P.filter fun p=> p ≤ T
    let U := S.filter fun p=> ∀ q∈S,¬p∣q+1
    (∏ p∈P,mass p) ≤ (∏ p∈S,mass p)*(B T)^U.card*((1048576:ℚ)/1048564) := by
  classical
  let S := P.filter fun p=>p ≤ T
  let U := S.filter fun p=>∀ q∈S,¬p∣q+1
  let A := P.filter fun p=>¬p ≤ T
  change _ ≤ (∏ p∈S,mass p)*(B T)^U.card*_
  have hz : Nat.Prime 257 := by norm_num
  have hk : ∀ q : ℕ,q.Prime → q∣257^e → q∈({257}:Finset ℕ) :=
    fun q hq hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨inside,_,unique,_,_,_,_,_⟩ := facts pr hk E
  obtain ⟨g,hg⟩ := exists_child ({257}:Finset ℕ)
  have full (p) (hp:p∈A) : p∈P := (mem_filter.mp hp).1
  have large (p) (hp:p∈A) : T < p := by have := (mem_filter.mp hp).2; omega
  have child (p) (hp:p∈A) (hn:g p≠1) : g p∈P :=
    let h := (hg p).2.2.1 hn
    inside _ h.1 h.2.1 h.2.2 p (full p hp) (hg p).1
  have neq (p) (hp:g p∈A) : g p≠1 := (pr _ (full _ hp)).1.ne_one
  have dbl (p) (hp:p∈A) (h:g p∈A) : 2*g p ≤ p+1 :=
    let hc := (hg p).2.2.1 (neq _ h)
    two_mul_le hc.1 hc.2.1 (pr p (full _ hp)).1 (pr p (full _ hp)).2 (hg p).1
  have inj (p) (hp:p∈A) (q) (hq:q∈A) (hn:g p≠1) (eq:g p=g q) : p=q :=
    let hc := (hg p).2.2.1 hn
    unique _ hc.1 hc.2.1 hc.2.2 _ (full _ hp) _ (full _ hq) (hg p).1 (eq ▸ (hg q).1)
  let V := A.filter fun p=>g p∉A
  let D := V.filter fun p=>g p≠1
  let L := V.filter fun p=>¬g p≠1
  have path : (∏p∈A,mass p) ≤ ∏p∈V,B p :=
    path_bound g B A.card A rfl (fun p hp => (pr _ (full _ hp)).1.pos)
      (fun p hp h => by have := dbl _ hp h; have := (pr _ (full _ h)).1.two_le; omega)
      (fun p hp q hq h eq => inj _ hp _ hq (neq _ h) eq)
      (fun p hp => one_add_le_B (pr _ (full _ hp)).1.two_le)
      (fun p hp h => B_step (pr _ (full _ h)).1.two_le (dbl _ hp h))
  have maps (p) (hp:p∈D) : g p∈U := by
    obtain ⟨hv,hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hout⟩ := mem_filter.mp hv
    have hP := child _ ha hn
    have leT : g p ≤ T := by
      by_contra hl
      exact hout (mem_filter.mpr ⟨hP,hl⟩)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hP,leT⟩,?_⟩
    intro q hq hd
    have hc := (hg p).2.2.1 hn
    have eq := unique _ hc.1 hc.2.1 hc.2.2 _ (full _ ha) _ (mem_filter.mp hq).1 (hg p).1 hd
    have := (mem_filter.mp hq).2
    have := large _ ha
    omega
  have size : D.card ≤ U.card := card_le_card_of_injOn g maps (fun p hp q hq eq =>
    inj _ (mem_filter.mp (mem_filter.mp hp).1).1 _ (mem_filter.mp (mem_filter.mp hq).1).1 (mem_filter.mp hp).2 eq)
  have dcap : (∏p∈D,B p) ≤ (B T)^U.card := by
    calc
      _ ≤ ∏ _p∈D,B T := prod_le_prod (fun p hp => B_nonneg (pr _ (full _
        (mem_filter.mp (mem_filter.mp hp).1).1)).1.one_lt.le)
        (fun p hp => B_anti (by decide : 2 ≤ T) (large _ (mem_filter.mp (mem_filter.mp hp).1).1).le)
      _ = _ := prod_const _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num [B,T]) size
  have lcap : (∏p∈L,B p) ≤ (1048576:ℚ)/1048564 := by
    apply smooth_large (fun p hp => large _ (mem_filter.mp (mem_filter.mp hp).1).1)
    intro p hp
    have ha := (mem_filter.mp (mem_filter.mp hp).1).1
    have hn : g p=1 := by simpa using (mem_filter.mp hp).2
    obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=p+1) (z:=257) (by omega)
      (fun c hc ho hd => mem_singleton.mp ((hg p).2.1 hn c hc ho hd))
    refine ⟨k,j,?_,h⟩
    by_contra! hk0
    have hk0 : k=0 := by omega
    rw [hk0,pow_zero,one_mul] at h
    obtain ⟨q,hq⟩ := (pr p (full p ha)).1.odd_of_ne_two (pr p (full p ha)).2
    obtain ⟨r,hr⟩ := Odd.pow (by decide : Odd 257) (n:=j)
    omega
  have pcap : (∏p∈A,mass p) ≤ (B T)^U.card*((1048576:ℚ)/1048564) := by
    apply path.trans
    rw [←prod_filter_mul_prod_filter_not V (fun p=>g p≠1)]
    exact mul_le_mul dcap lcap (prod_nonneg fun p hp => B_nonneg
      (pr _ (full _ (mem_filter.mp (mem_filter.mp hp).1).1)).1.one_lt.le) (pow_nonneg (by norm_num [B,T]) _)
  rw [←prod_filter_mul_prod_filter_not P (fun p=>p ≤ T), mul_assoc]
  exact mul_le_mul_of_nonneg_left pcap (prod_nonneg fun p _ => by positivity)

end Whole257CutTail

namespace Whole257CutTail
open Finset
def candidates : Finset ℕ := {3,5,7,19,31,223,607,8191,16381,16447,19423,37633,63487,
  131071,155383,253951,262111,263167,507901,524221,524287,528391,602143,1019713,1048447,1048573}

theorem balance_q {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem mass_window {m e : ℕ} {P : Finset ℕ} (pr : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+257^e)* ∏p∈P,(p+1)=2^(m+1)*257^e* ∏p∈P,p)
    (hm : 24 ≤ m) (he : 32 ≤ e) :
    (1999999:ℚ)/1000000 ≤ (∏p∈P,mass p) ∧ (∏p∈P,mass p) < 2 := by
  have eq := balance_q pr (show 0 < 257^e by positivity) E
  push_cast at eq
  have sec : (1+(257:ℚ)^e)/257^e = 1+1/257^e := by field_simp <;> ring
  rw [sec] at eq
  change (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e)*(∏p∈P,mass p)=2 at eq
  have cap (z:ℚ) (n k:ℕ) (hz:1 ≤ z) (le:k ≤ n) : 1+1/z^n ≤ 1+1/z^k :=
    add_le_add le_rfl (one_div_le_one_div_of_le (pow_pos (lt_of_lt_of_le zero_lt_one hz) _) (pow_le_pow_right₀ hz le))
  have cm := cap 2 m 24 (by norm_num) hm
  have ce := cap 257 e 32 (by norm_num) he
  have upper := mul_le_mul cm ce (by positivity) (by norm_num)
  have positive : 0 < (∏p∈P,mass p) := prod_pos fun p _ => by unfold mass; positivity
  have lower : 1 < (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e) := by
    have h1 : (0:ℚ) < 1/2^m := by positivity
    have h2 : (0:ℚ) < 1/257^e := by positivity
    nlinarith [mul_pos h1 h2]
  constructor
  · have h := mul_le_mul_of_nonneg_right upper positive.le
    rw [eq] at h
    norm_num at h
    linarith
  · have h := mul_lt_mul_of_pos_right lower positive
    rw [one_mul,eq] at h
    exact h

end Whole257CutTail
namespace Whole257CandidateProducts
open Finset

def smallProducts : List ℕ → List ℕ
  | [] => [1]
  | q::qs =>
    let rest := smallProducts qs
    rest ++ (rest.map (q*·)).filter (· ≤ 524288)

theorem includes (L : List ℕ) (S : Finset ℕ) (hs : ∀ x∈S,x∈L)
    (positive : ∀ x∈S,0 < x) (cap : ∏x∈S,x ≤ 524288) :
    (∏x∈S,x) ∈ smallProducts L := by
  classical
  induction L generalizing S with
  | nil =>
    have h : S=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using hs x hx)
    simp [h,smallProducts]
  | cons q qs ih =>
    by_cases hq : q∈S
    · let A := S.erase q
      have rest : ∀ x∈A,x∈qs := by
        intro x hx
        have h := hs x (mem_of_mem_erase hx)
        exact (List.mem_cons.mp h).resolve_left (ne_of_mem_erase hx)
      have eq : q*(∏x∈A,x)=∏x∈S,x := mul_prod_erase S (fun x=>x) hq
      have bnd : (∏x∈A,x) ≤ 524288 := (Nat.le_mul_of_pos_left _ (positive q hq)).trans (eq ▸ cap)
      have mem := ih A rest (fun x hx => positive x (mem_of_mem_erase hx)) bnd
      simp only [smallProducts,List.mem_append,List.mem_filter,List.mem_map,decide_eq_true_eq]
      exact Or.inr ⟨⟨_,mem,eq⟩,cap⟩
    · apply List.mem_append_left
      exact ih S (fun x hx => (List.mem_cons.mp (hs x hx)).resolve_left (fun h=>hq (h ▸ hx))) positive cap

end Whole257CandidateProducts
namespace Support1783
open Finset Whole257CutTail
open Whole257CandidateProducts (smallProducts includes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)

structure Data where
  kept : List ℕ
  absent : List ℕ
  owned : List ℕ
  products : List ℕ
  divisors : List ℕ

def basis (r : Data) := r.kept.filter (fun q => !r.owned.contains q)

def checked (r : Data) (d k j : ℕ) : Bool :=
  let v := 2^(k+1)*257^j*d-1
  decide (1048576 < v) || r.kept.contains v || r.absent.contains v || decide (v ≤ 1) ||
    r.divisors.any (fun q=>decide (1 < q ∧ q < v ∧ q∣v))

def certified (r : Data) : Bool :=
  (smallProducts (basis r)).all (fun x=>r.products.contains x) &&
  r.products.all (fun d=>(List.range 20).all (fun k=>(List.range 3).all (checked r d k)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem finite_census (r : Data) (cert : certified r = true) {S : Finset ℕ} (hs : ∀ x∈S,x∈basis r) (pos : ∀ x∈S,0 < x)
    {b c p : ℕ} (hb : 1 ≤ b) (hb' : b ≤ 20) (hc : c ≤ 2) (hp : p.Prime) (bound : p ≤ 1048576)
    (eq : p+1=2^b*257^c*∏x∈S,x) : p∈r.kept ∨ p∈r.absent := by
  obtain ⟨coverage,table⟩ := Bool.and_eq_true_iff.mp cert
  have tab := List.all_eq_true.mp table
  have two : 2 ≤ 2^b := Nat.le_of_dvd (pow_pos (by decide) _) (dvd_pow_self 2 (by omega))
  have one : 0 < 257^c := by positivity
  have mult : 2 ≤ 2^b*257^c := (Nat.le_mul_of_pos_right _ one).trans' two
  have cap : ∏x∈S,x ≤ 524288 := by
    have := Nat.mul_le_mul_right (∏x∈S,x) mult
    omega
  have memb : (∏x∈S,x)∈r.products := by
    simpa using (List.all_eq_true.mp coverage _ (includes (basis r) S hs pos cap))
  have val : 2^(b-1+1)*257^c*(∏x∈S,x)-1 = p := by rw [Nat.sub_add_cancel hb,←eq]; omega
  have check := List.all_eq_true.mp (List.all_eq_true.mp (tab _ memb) (b-1) (List.mem_range.mpr (by omega))) c (List.mem_range.mpr (by omega))
  simp only [checked, val, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem,List.any_eq_true] at check
  rcases check with (((v|good)|no)|v)|⟨q,_,v⟩
  · omega
  · exact Or.inl good
  · exact Or.inr no
  · have := hp.two_le; omega
  · exact False.elim (((Nat.dvd_prime hp).mp v.2.2).elim (by omega) (by omega))

private theorem fact_pow_apply {p : ℕ} (hp : p.Prime) (e q : ℕ) :
    (p^e).factorization q = if p=q then e else 0 := by
  rw [hp.factorization_pow, Finsupp.single_apply]

private theorem fact_prod_primes {T : Finset ℕ} (hT : ∀ p∈T,p.Prime) (q : ℕ) :
    (∏ p∈T,p).factorization q = if q∈T then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hT p hp).ne_zero)]
  calc
    ∑ p∈T,p.factorization q = ∑ p∈T, if p=q then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      simpa only [pow_one] using fact_pow_apply (hT p hp) 1 q
    _ = _ := Finset.sum_ite_eq' T q (fun _ => 1)

private theorem grouped {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (hT : ∀ p∈T,p.Prime ∧ p≠2 ∧ p≠257)
    (hsupp : ∀ p, p.Prime → p≠2 → p≠257 → (p∣X ↔ p∈T))
    (hsimple : ∀ p∈T, ¬p^2∣X) :
    X = 2^X.factorization 2 * 257^X.factorization 257 * ∏ p∈T,p := by
  have prod_ne : ∏ p∈T,p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  apply Nat.eq_of_factorization_eq hX (mul_ne_zero (by positivity) prod_ne)
  intro q
  rw [Nat.factorization_mul (by positivity) prod_ne, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    fact_pow_apply Nat.prime_two, fact_pow_apply (by norm_num : Nat.Prime 257),
    fact_prod_primes (fun p hp => (hT p hp).1)]
  by_cases q2 : q=2
  · subst q
    simp [show 2∉T from fun h => (hT 2 h).2.1 rfl]
  by_cases q257 : q=257
  · subst q
    simp [show 257∉T from fun h => (hT 257 h).2.2 rfl]
  simp only [Ne.symm q2,Ne.symm q257,if_false,add_zero,zero_add]
  by_cases hq : q∈T
  · rw [if_pos hq]
    have pr := (hT q hq).1
    have h1 := (pr.dvd_iff_one_le_factorization hX).mp ((hsupp q pr q2 q257).mpr hq)
    have h2 : ¬2 ≤ X.factorization q :=
      fun he => hsimple q hq ((pr.pow_dvd_iff_le_factorization hX).mpr he)
    omega
  · rw [if_neg hq]
    by_cases pr : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hq ((hsupp q pr q2 q257).mp h))
    · exact Nat.factorization_eq_zero_of_not_prime X pr


private theorem forest_census (r : Data) (cert : certified r = true) {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (closed : ∀p∈P,∀q : ℕ, q.Prime→q≠2→q≠257→q∣p+1→q∈P)
    (squarefree : ∀p∈P,∀q : ℕ, q.Prime→q≠2→q≠257→¬q*q∣p+1)
    (smaller : ∀p∈P,∀q : ℕ, q.Prime→q≠2→q∣p+1→q < p)
    (owned : ∀p∈P,p∉r.kept→∀q∈r.owned,¬q∣p+1)
    (away : ∀p∈P,p∉r.absent) :
    ∀p∈P,p ≤ 1048576→p∈r.kept := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp bound
    by_contra bad
    let X := (p+1).primeFactors.filter (fun r => r≠2 ∧ r≠257)
    have props (r) (hr:r∈X) : r.Prime ∧ r≠2 ∧ r≠257 := by
      obtain ⟨hF,ha⟩ := Finset.mem_filter.mp hr
      exact ⟨Nat.prime_of_mem_primeFactors hF,ha⟩
    have dvd (r) (hr:r∈X) : r∣p+1 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    have inbasis : ∀q∈X,q∈basis r := by
      intro q hq
      obtain ⟨pq,q2,q257⟩ := props _ hq
      have div := dvd _ hq
      have lt := smaller _ hp _ pq q2 div
      have hR := ih q lt (closed _ hp _ pq q2 q257 div) (lt.trans_le bound).le
      have notsmall : q∉r.owned := fun h => owned _ hp bad q h div
      simp [basis,hR,notsmall]
    let b := (p+1).factorization 2
    let c := (p+1).factorization 257
    have exact_shift : p+1=2^b*257^c*∏q∈X,q := grouped (by omega) props
      (fun q hq h2 hz=> by
        simp only [X,Finset.mem_filter,Nat.mem_primeFactors]
        constructor
        · intro hd; exact ⟨⟨hq,hd,by omega⟩,h2,hz⟩
        · exact fun h=>h.1.2.1)
      (fun q hq h => squarefree _ hp q (props q hq).1 (props q hq).2.1 (props q hq).2.2 (by simpa [pow_two] using h))
    have bpos : 1 ≤ b := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p+1≠0)).mp (by
      obtain ⟨v,hv⟩ := (pr _ hp).1.odd_of_ne_two (pr _ hp).2
      exact ⟨v+1,by omega⟩)
    have capb : 2^b ≤ p+1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)
    have capc : 257^c ≤ p+1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)
    have bmax : b ≤ 20 := by
      by_contra! low
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) low
      norm_num at h
      omega
    have cmax : c ≤ 2 := by
      by_contra! low
      have h := Nat.pow_le_pow_right (by decide : 0 < 257) low
      norm_num at h
      omega
    exact (finite_census r cert inbasis (fun x hx=>(props _ hx).1.pos) bpos bmax cmax
      (pr _ hp).1 bound exact_shift).elim bad (away _ hp)

private theorem close (r : Data) (cert : certified r = true)
    (num : (∏p∈r.kept.toFinset,mass p)*(B T)^r.kept.toFinset.card*((1048576:ℚ)/1048564) < 1999999/1000000)
    {m e : ℕ} {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (E : (2^m+1)*(1+257^e)*∏p∈P,(p+1)=2^(m+1)*257^e*∏p∈P,p)
    (hm : 24 ≤ m) (he : 32 ≤ e)
    (owned : ∀p∈P,p∉r.kept→∀q∈r.owned,¬q∣p+1) (away : ∀p∈P,p∉r.absent) : False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hk : ∀ q : ℕ,q.Prime→q∣257^e→ q∈({257}:Finset ℕ) :=
    fun q hq hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨closed,_,_,_,_,sq,_,_⟩ := facts pr hk E
  have small := forest_census r cert pr
    (fun p hp q hq h2 hz hd=>closed q hq h2 (by simpa using hz) p hp hd)
    (fun p hp q hq h2 hz hd=>sq q hq h2 (by simpa using hz) p hp hd)
    (fun p hp q hq h2 hd=>by
      have d:=two_mul_le hq h2 (pr p hp).1 (pr p hp).2 hd
      have := hq.two_le
      omega) owned away
  let S := P.filter fun p=>p ≤ T
  let U := S.filter fun p=>∀ q∈S,¬p∣q+1
  have sub : S⊆r.kept.toFinset := fun p hp=> List.mem_toFinset.mpr (small p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
  have h := actual_cut pr E
  change (∏ p∈P,mass p) ≤ (∏ p∈S,mass p)*(B T)^U.card*((1048576:ℚ)/1048564) at h
  have sm : (∏ p∈S,mass p) ≤ ∏ p∈r.kept.toFinset,mass p :=
    prod_le_prod_of_subset_of_one_le sub (fun p _ => by unfold mass; positivity)
      (fun p _ _ => by exact le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ)))
  have card : U.card ≤ r.kept.toFinset.card := card_le_card ((filter_subset _ _).trans sub)
  have pw := pow_le_pow_right₀ (by norm_num [T,B] : 1 ≤ B T) card
  have cap := mul_le_mul sm pw (by positivity) (prod_nonneg fun p _ => by unfold mass; positivity)
  exact (not_lt_of_ge (mass_window pr E hm he).1) ((h.trans
    (mul_le_mul_of_nonneg_right cap (by norm_num))).trans_lt num)

def required : Finset ℕ := {3,5,7,19,31,223,1783}
def forbidden : Finset ℕ := {13,37,61,127,151,257,607}
def missingFirst : Data := ⟨[3, 5, 7, 19, 31, 223, 1783, 3967, 4111, 7933, 8191, 8221, 16381, 16447, 19531, 32887, 63463, 63487, 75391, 126943, 131071, 156217, 228223, 253951, 262111, 263071, 263167, 312397, 507901, 524221, 524287, 528391, 602983, 622477, 1015423, 1019713, 1048447, 1048573],[13, 37, 61, 127, 151, 257, 607, 991],[3, 5, 7, 223],[1, 19, 31, 589, 1783, 3967, 4111, 7933, 8191, 8221, 16381, 16447, 19531, 32887, 33877, 55273, 63463, 63487, 75373, 75391, 78109, 122977, 126943, 127441, 131071, 150727, 155629, 156199, 156217, 228223, 245923, 253921, 253951, 254851, 262111, 263071, 263167, 311239, 312397, 312493, 371089, 507811, 507901, 509857, 524221, 524287],[3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 53, 59, 71, 107, 131, 167, 181, 211, 317, 419, 487, 509, 683]⟩
private theorem missingFirst_cert : certified missingFirst = true := by decide +kernel
private theorem missingFirst_num : (∏p∈missingFirst.kept.toFinset,mass p)*(B T)^missingFirst.kept.toFinset.card*((1048576:ℚ)/1048564) < 1999999/1000000 := by decide +kernel
private theorem missingFirst_false {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (ha : 24 ≤ a) (he : 32 ≤ e) (req : required⊆P) (ban : ∀q∈forbidden,q∉P)
     (no991 : 991∉P) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hk : ∀ q : ℕ,q.Prime→q∣257^e→ q∈({257}:Finset ℕ) :=
    fun q hq hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts pr hk E
  apply close missingFirst missingFirst_cert missingFirst_num pr E ha he
  · intro p hp bad q hq hd
    change q∈([3, 5, 7, 223]:List ℕ) at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · have eq := unique 3 (by norm_num) (by decide) (by decide) _ hp 5 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 5∈missingFirst.kept))
    · have eq := unique 5 (by norm_num) (by decide) (by decide) _ hp 19 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 19∈missingFirst.kept))
    · have eq := unique 7 (by norm_num) (by decide) (by decide) _ hp 223 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 223∈missingFirst.kept))
    · have eq := unique 223 (by norm_num) (by decide) (by decide) _ hp 1783 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 1783∈missingFirst.kept))
  · intro p hp hmem
    change p∈([13, 37, 61, 127, 151, 257, 607, 991]:List ℕ) at hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ban 13 (by decide) hp
    · exact ban 37 (by decide) hp
    · exact ban 61 (by decide) hp
    · exact ban 127 (by decide) hp
    · exact ban 151 (by decide) hp
    · exact ban 257 (by decide) hp
    · exact ban 607 (by decide) hp
    · exact no991 hp
def withDonor : Data := ⟨[3, 5, 7, 19, 31, 223, 991, 1783, 7927, 8191, 16381, 16447, 19531, 131071, 228223, 262111, 263167, 524221, 524287, 528391, 622477, 1048447, 1048573],[13, 37, 61, 127, 151, 257, 607, 4111],[3, 5, 7, 31, 223, 991],[1, 19, 1783, 7927, 8191, 16381, 16447, 19531, 33877, 131071, 150613, 155629, 228223, 262111, 263167, 311239, 312493, 371089, 524221, 524287],[3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 71, 83, 107, 167, 181, 317]⟩
private theorem withDonor_cert : certified withDonor = true := by decide +kernel
private theorem withDonor_num : (∏p∈withDonor.kept.toFinset,mass p)*(B T)^withDonor.kept.toFinset.card*((1048576:ℚ)/1048564) < 1999999/1000000 := by decide +kernel
private theorem withDonor_false {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (ha : 24 ≤ a) (he : 32 ≤ e) (req : required⊆P) (ban : ∀q∈forbidden,q∉P)
    (yes991 : 991∈P) (yes7927 : 7927∈P) (no4111 : 4111∉P) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hk : ∀ q : ℕ,q.Prime→q∣257^e→ q∈({257}:Finset ℕ) :=
    fun q hq hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts pr hk E
  apply close withDonor withDonor_cert withDonor_num pr E ha he
  · intro p hp bad q hq hd
    change q∈([3, 5, 7, 31, 223, 991]:List ℕ) at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := unique 3 (by norm_num) (by decide) (by decide) _ hp 5 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 5∈withDonor.kept))
    · have eq := unique 5 (by norm_num) (by decide) (by decide) _ hp 19 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 19∈withDonor.kept))
    · have eq := unique 7 (by norm_num) (by decide) (by decide) _ hp 223 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 223∈withDonor.kept))
    · have eq := unique 31 (by norm_num) (by decide) (by decide) _ hp 991 yes991 hd (by decide)
      exact bad (eq ▸ (by decide : 991∈withDonor.kept))
    · have eq := unique 223 (by norm_num) (by decide) (by decide) _ hp 1783 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 1783∈withDonor.kept))
    · have eq := unique 991 (by norm_num) (by decide) (by decide) _ hp 7927 yes7927 hd (by decide)
      exact bad (eq ▸ (by decide : 7927∈withDonor.kept))
  · intro p hp hmem
    change p∈([13, 37, 61, 127, 151, 257, 607, 4111]:List ℕ) at hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ban 13 (by decide) hp
    · exact ban 37 (by decide) hp
    · exact ban 61 (by decide) hp
    · exact ban 127 (by decide) hp
    · exact ban 151 (by decide) hp
    · exact ban 257 (by decide) hp
    · exact ban 607 (by decide) hp
    · exact no4111 hp
def withoutDonor : Data := ⟨[3, 5, 7, 19, 31, 223, 991, 1783, 8191, 16381, 16447, 19531, 37657, 131071, 228223, 262111, 263167, 524221, 524287, 528391, 622477, 1048447, 1048573],[13, 37, 61, 127, 151, 257, 607, 4111, 7927],[3, 5, 7, 31, 223],[1, 19, 991, 1783, 8191, 16381, 16447, 18829, 19531, 33877, 37657, 131071, 155629, 228223, 262111, 263167, 311239, 312493, 371089, 524221, 524287],[3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 67, 71, 107, 167, 181, 317, 461]⟩
private theorem withoutDonor_cert : certified withoutDonor = true := by decide +kernel
private theorem withoutDonor_num : (∏p∈withoutDonor.kept.toFinset,mass p)*(B T)^withoutDonor.kept.toFinset.card*((1048576:ℚ)/1048564) < 1999999/1000000 := by decide +kernel
private theorem withoutDonor_false {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (ha : 24 ≤ a) (he : 32 ≤ e) (req : required⊆P) (ban : ∀q∈forbidden,q∉P)
    (yes991 : 991∈P) (no4111 : 4111∉P) (no7927 : 7927∉P) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hk : ∀ q : ℕ,q.Prime→q∣257^e→ q∈({257}:Finset ℕ) :=
    fun q hq hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts pr hk E
  apply close withoutDonor withoutDonor_cert withoutDonor_num pr E ha he
  · intro p hp bad q hq hd
    change q∈([3, 5, 7, 31, 223]:List ℕ) at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · have eq := unique 3 (by norm_num) (by decide) (by decide) _ hp 5 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 5∈withoutDonor.kept))
    · have eq := unique 5 (by norm_num) (by decide) (by decide) _ hp 19 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 19∈withoutDonor.kept))
    · have eq := unique 7 (by norm_num) (by decide) (by decide) _ hp 223 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 223∈withoutDonor.kept))
    · have eq := unique 31 (by norm_num) (by decide) (by decide) _ hp 991 yes991 hd (by decide)
      exact bad (eq ▸ (by decide : 991∈withoutDonor.kept))
    · have eq := unique 223 (by norm_num) (by decide) (by decide) _ hp 1783 (req (by decide)) hd (by decide)
      exact bad (eq ▸ (by decide : 1783∈withoutDonor.kept))
  · intro p hp hmem
    change p∈([13, 37, 61, 127, 151, 257, 607, 4111, 7927]:List ℕ) at hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ban 13 (by decide) hp
    · exact ban 37 (by decide) hp
    · exact ban 61 (by decide) hp
    · exact ban 127 (by decide) hp
    · exact ban 151 (by decide) hp
    · exact ban 257 (by decide) hp
    · exact ban 607 (by decide) hp
    · exact no4111 hp
    · exact no7927 hp
theorem forced {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (ha : 24 ≤ a) (he : 32 ≤ e) (req : required⊆P) (ban : ∀q∈forbidden,q∉P) :
    991∈P ∧ 4111∈P := by
  classical
  have h991 : 991∈P := by
    by_contra hn
    exact missingFirst_false pr E ha he req ban hn
  refine ⟨h991,?_⟩
  by_contra hn
  by_cases h7927 : 7927∈P
  · exact withDonor_false pr E ha he req ban h991 h7927 hn
  · exact withoutDonor_false pr E ha he req ban h991 hn h7927
end Support1783
end

/- Ordinary descendants of a divisor of the repeated 257 source. -/
namespace RepeatedSource257
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Root a fibre at the ordinary primes dividing F and close downwards along
all ordinary prime divisors of each shift. -/
noncomputable def descendants (P : Finset ℕ) (F : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun p => ∃ r∈P, r∣F ∧
    Relation.ReflTransGen (fun x y => x∈P ∧ y∈P ∧ y∣x+1) r p)

/- The grouping calculation is adapted from Erdos1052MiddleAllocation.grouped
in checker-991.lean; the root set here is the chosen repeated-source divisor. -/
private theorem fact_pow_apply {p : ℕ} (hp : p.Prime) (e q : ℕ) :
    (p^e).factorization q = if p=q then e else 0 := by
  rw [hp.factorization_pow, Finsupp.single_apply]

private theorem fact_prod_primes {T : Finset ℕ} (hT : ∀ p∈T,p.Prime) (q : ℕ) :
    (∏ p∈T,p).factorization q = if q∈T then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hT p hp).ne_zero)]
  calc
    ∑ p∈T,p.factorization q = ∑ p∈T, if p=q then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      simpa only [pow_one] using fact_pow_apply (hT p hp) 1 q
    _ = _ := Finset.sum_ite_eq' T q (fun _ => 1)

private theorem grouped {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (hT : ∀ p∈T,p.Prime ∧ p≠2 ∧ p≠257)
    (hsupp : ∀ p, p.Prime → p≠2 → p≠257 → (p∣X ↔ p∈T))
    (hsimple : ∀ p∈T, ¬p^2∣X) :
    X = 2^X.factorization 2 * 257^X.factorization 257 * ∏ p∈T,p := by
  have prod_ne : ∏ p∈T,p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  apply Nat.eq_of_factorization_eq hX (mul_ne_zero (by positivity) prod_ne)
  intro q
  rw [Nat.factorization_mul (by positivity) prod_ne, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    fact_pow_apply Nat.prime_two, fact_pow_apply (by norm_num : Nat.Prime 257),
    fact_prod_primes (fun p hp => (hT p hp).1)]
  by_cases q2 : q=2
  · subst q
    simp [show 2∉T from fun h => (hT 2 h).2.1 rfl]
  by_cases q257 : q=257
  · subst q
    simp [show 257∉T from fun h => (hT 257 h).2.2 rfl]
  simp only [Ne.symm q2,Ne.symm q257,if_false,add_zero,zero_add]
  by_cases hq : q∈T
  · rw [if_pos hq]
    have pr := (hT q hq).1
    have h1 := (pr.dvd_iff_one_le_factorization hX).mp ((hsupp q pr q2 q257).mpr hq)
    have h2 : ¬2 ≤ X.factorization q :=
      fun he => hsimple q hq ((pr.pow_dvd_iff_le_factorization hX).mpr he)
    omega
  · rw [if_neg hq]
    by_cases pr : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hq ((hsupp q pr q2 q257).mp h))
    · exact Nat.factorization_eq_zero_of_not_prime X pr

/-- Exact forest cancellation from the original unitary balance. Both charges
are the actual sums of valuations on the canonical descendant set. -/
theorem fibre_product {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divF : F∣1+257^e) (f2 : ¬2∣F) (f257 : ¬257∣F) :
    let T := descendants P F
    F*(∏p∈T,(p+1)) =
      2^(∑p∈T,(p+1).factorization 2) * 257^(∑p∈T,(p+1).factorization 257) * ∏p∈T,p := by
  classical
  let T := descendants P F
  have sub : T⊆P := Finset.filter_subset _ _
  have posF : F≠0 := fun h => f2 (h ▸ dvd_zero 2)
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have excl {p : ℕ} (hne : p≠257) : p∉({257}:Finset ℕ) := by simpa using hne
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  obtain ⟨shift,_,_,_,_,_,root,_⟩ := facts primeP core bal
  have hRoot {p : ℕ} (hp : p∈P) (hd : p∣F) : p∈T :=
    mem_filter.mpr ⟨hp,p,hp,hd,Relation.ReflTransGen.refl⟩
  have hShift {p q : ℕ} (hp : p∈T) (hq : q∈P) (hd : q∣p+1) : q∈T := by
    obtain ⟨hpP,r,hr,hrF,path⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hq,r,hr,hrF,path.tail ⟨hpP,hq,hd⟩⟩
  have hin {q : ℕ} (hq : q∈T) : q∣F ∨ ∃ p∈T,q∣p+1 := by
    obtain ⟨_,r,hr,hrF,path⟩ := mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hrF
    | tail prev step => exact Or.inr ⟨_,mem_filter.mpr ⟨step.1,r,hr,hrF,prev⟩,step.2.2⟩
  let X := F * ∏p∈T,(p+1)
  have hprod : ∏p∈T,(p+1) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hX : X≠0 := mul_ne_zero posF hprod
  have supp (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hp257 : p≠257) : p∣X ↔ p∈T := by
    constructor
    · intro hd
      rcases hp.dvd_mul.mp hd with d | d
      · exact hRoot (root p hp hp2 (excl hp257) (d.trans divF)) d
      · obtain ⟨r,hr,hrd⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
        exact hShift hr (shift p hp hp2 (excl hp257) r (sub hr) hrd) hrd
    · intro h
      rcases hin h with d | ⟨r,hr,rd⟩
      · exact d.mul_right _
      · exact (rd.trans (dvd_prod_of_mem (fun z : ℕ => z+1) hr)).mul_left F
  have hXdiv : X ∣ (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) :=
    mul_dvd_mul (dvd_mul_of_dvd_right divF _) (prod_dvd_prod_of_subset T P _ sub)
  have hSimple (p : ℕ) (hp : p∈T) : ¬p^2∣X := by
    intro hd
    obtain ⟨pr,ne2,nez⟩ := hP p (sub hp)
    exact S_sq primeP core bal pr ne2 (excl nez) ((by simpa only [pow_two] using hd : p*p∣X).trans hXdiv)
  have hgroup := grouped hX (fun p hp => hP p (sub hp)) supp hSimple
  have valuation (q : ℕ) (nq : ¬q∣F) : X.factorization q=∑p∈T,(p+1).factorization q := by
    dsimp only [X]
    rw [Nat.factorization_mul posF hprod,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nq,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),zero_add]
  rw [valuation 2 f2,valuation 257 f257] at hgroup
  exact hgroup

theorem euler_mass {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divF : F∣1+257^e) (f2 : ¬2∣F) (f257 : ¬257∣F) :
    let T := descendants P F
    (∏p∈T,((p:ℚ)+1)/(p:ℚ)) =
      (2:ℚ)^(∑p∈T,(p+1).factorization 2) * (257:ℚ)^(∑p∈T,(p+1).factorization 257) / F := by
  classical
  let T := descendants P F
  have hn := fibre_product hP bal divF f2 f257
  have eq := congrArg (fun n : ℕ => (n:ℚ)) hn
  have fp : (F:ℚ)≠0 := by exact_mod_cast (show F≠0 from fun h => f2 (h ▸ dvd_zero 2))
  have sub : T⊆P := Finset.filter_subset _ _
  have den : (∏p∈T,(p:ℚ))≠0 :=
    prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (hP p (sub hp)).1.ne_zero)
  change (∏p∈T,((p:ℚ)+1)/(p:ℚ)) = _
  rw [Finset.prod_div_distrib]
  apply (div_eq_div_iff den fp).mpr
  push_cast at eq
  simpa only [mul_comm (F:ℚ)] using eq


theorem edge_iff {a e F p q : ℕ} {P : Finset ℕ}
    (hP : ∀ w∈P,w.Prime ∧ w≠2 ∧ w≠257)
    (bal : (2^a+1)*(1+257^e)*(∏w∈P,(w+1))=2^(a+1)*257^e*(∏w∈P,w))
    (divF : F∣1+257^e) (pp:p∈P) (qq:q∈P) (edge:q∣p+1) :
    p∈descendants P F ↔ q∈descendants P F := by
  classical
  have hk : ∀ w : ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp
      (hw.dvd_of_dvd_pow hd))
  have primeP (w : ℕ) (hw : w∈P) : w.Prime ∧ w≠2 := ⟨(hP w hw).1,(hP w hw).2.1⟩
  obtain ⟨_,_,unique,_,_,_,_,seed⟩ := facts primeP hk bal
  obtain ⟨pr,neq2,neq257⟩ := hP q qq
  have nz : q∉({257}:Finset ℕ) := by simpa using neq257
  constructor
  · rintro h
    obtain ⟨_,r,hr,rd,path⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨qq,r,hr,rd,path.tail ⟨pp,qq,edge⟩⟩
  · intro h
    obtain ⟨_,r,hr,rd,path⟩ := mem_filter.mp h
    cases path with
    | refl => exact (seed _ pr neq2 nz (rd.trans divF) p pp edge).elim
    | tail prev step =>
      have eq := unique _ pr neq2 nz _ step.1 p pp step.2.2 edge
      subst p
      exact mem_filter.mpr ⟨step.1,r,hr,rd,prev⟩

theorem base_source {t u : ℕ} (ht:0 < t) (hu:Odd u) :
    let F := (257^t+1)/2
    2*F=257^t+1 ∧ 1 < F ∧ ¬2∣F ∧ ¬257∣F ∧ F∣1+257^(t*u) := by
  have hM := (by decide : 257 ≡ 1 [MOD 4]).pow t
  rw [one_pow] at hM
  change 257^t%4=1 at hM
  have h2 : 2*((257^t+1)/2)=257^t+1 := by omega
  have hlow : 257 ≤ 257^t := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 257) (show 1 ≤ t by omega)
  have dz : 257 ∣ 257^t := dvd_pow_self _ ht.ne'
  have sub : (257^t+1)/2 ∣ 257^t+1 := by
    exact ⟨2,by rw [mul_comm]; exact h2.symm⟩
  refine ⟨h2,by omega,by omega,?_,?_⟩
  · intro h
    have hd := h.trans sub
    omega
  · have d := hu.nat_add_dvd_pow_add_pow (257^t) 1
    rw [one_pow,←pow_mul] at d
    simpa [add_comm] using sub.trans d

end RepeatedSource257

namespace RepeatedDyadicTransfer

theorem normalize {s k : ℕ} {M R h δ : ℚ}
    (mass : 1 ≤ M ∧ M ≤ 2) (_radius : 0 < δ ∧ δ ≤ 1)
    (tiny : 0 < h ∧ h ≤ δ/16) (band : 1+δ < R ∧ R < 2-δ)
    (exactMass : ((1+h)*M*R)*(2:ℚ)^k=2^(s+1)) :
    s=k ∧ (1+h)*M*R=2 := by
  have hm : 0 < M := by linarith [mass.1]
  have hr : 0 < R := by linarith [band.1,_radius.1]
  have low : 1 < (1+h)*M*R := by
    calc
      1 < R := by linarith [band.1,_radius.1]
      _ ≤ (1+h)*M*R := by
        apply le_mul_of_one_le_left hr.le
        calc
          (1:ℚ) ≤ M := mass.1
          _ ≤ (1+h)*M := le_mul_of_one_le_left hm.le (by linarith [tiny.1])
  have high : (1+h)*M*R < 4 := by
    calc
      _ ≤ ((1+δ/16)*2)*(2-δ) := by gcongr <;> linarith [mass.2,tiny.1,tiny.2,band.2]
      _ < 4 := by nlinarith [sq_nonneg δ,_radius.1]
  have hp : 0 < (2:ℚ)^k := by positivity
  have same : s=k := by
    rcases lt_trichotomy s k with less|eq|greater
    · have p := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show s+1 ≤ k by omega)
      rw [←exactMass] at p
      nlinarith [mul_pos (sub_pos.mpr low) hp]
    · exact eq
    · have p := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show k + 2 ≤ s + 1 from by omega)
      rw [←exactMass,pow_add] at p
      norm_num at p
      nlinarith [mul_pos (sub_pos.mpr high) hp]
  subst s
  rw [pow_succ] at exactMass
  have nul : ((1+h)*M*R-2)*(2:ℚ)^k=0 := by linear_combination exactMass
  exact ⟨rfl,sub_eq_zero.mp ((mul_eq_zero.mp nul).resolve_right hp.ne')⟩

theorem windows {M N R h x y δ : ℚ}
    (mass : 1 ≤ M ∧ M ≤ 2) (other : 0 ≤ N ∧ N ≤ 2) (rad : 0 < δ ∧ δ ≤ 1)
    (fac : 0 < h ∧ h ≤ δ/16) (smallx : 0 ≤ x ∧ x ≤ δ/16) (smally : 0 ≤ y ∧ y ≤ δ/16)
    (range : 1 < R ∧ R < 2) (id : (1+h)*M*R=2)
    (total : M*N*(1+x)*(1+y)=2) :
    2/R-δ < M ∧ M < 2/R+δ ∧ R-δ < N ∧ N < R+δ := by
  have hr : R≠0 := by linarith [range.1]
  have hm : M≠0 := by linarith [mass.1]
  have split : 2/R=(1+h)*M := (div_eq_iff hr).mpr id.symm
  have nul : M*(N*(1+x)*(1+y)-R*(1+h))=0 := by
    linear_combination total-id
  have complement := sub_eq_zero.mp ((mul_eq_zero.mp nul).resolve_left hm)
  have hmH : h*M ≤ δ/8 := by
    calc
      h*M ≤ (δ/16)*2 := by gcongr <;> linarith [fac.1,fac.2,mass.2]
      _ = δ/8 := by ring
  have hR : R*h ≤ δ/8 := by
    calc
      R*h ≤ 2*(δ/16) := by gcongr <;> linarith [fac.1,fac.2,range.2]
      _ = δ/8 := by ring
  have hxy : x*y ≤ x := mul_le_of_le_one_right smallx.1 (by linarith [smally.2,rad.2])
  have nx : 0 ≤ x+y+x*y := by nlinarith [mul_nonneg smallx.1 smally.1,smallx.1,smally.1]
  have nxu : N*(x+y+x*y) ≤ 3*δ/8 := by
    calc
      _ ≤ 2*(3*δ/16) := by gcongr <;> linarith [other.2,smallx.2,smally.2,hxy]
      _ = 3*δ/8 := by ring
  have comp : N-R=R*h-N*(x+y+x*y) := by linear_combination complement
  rw [split]
  constructor
  · linarith [hmH,rad.1]
  constructor
  · nlinarith [mul_nonneg fac.1.le (by linarith [mass.1] : 0 ≤ M),rad.1]
  constructor
  · linarith [comp,nxu,mul_nonneg (by linarith [range.1] : 0 ≤ R) fac.1.le,rad.1]
  · linarith [comp,hR,mul_nonneg other.1 nx,rad.1]

end RepeatedDyadicTransfer

namespace RepeatedDyadicTransfer

theorem deficit {M h : ℚ} {t c s : ℕ}
    (small : 0 < h ∧ h < 1) (mass : 1 ≤ M ∧ M ≤ 2) (sp:0 < s)
    (eq : (1+h)*M*(257:ℚ)^t=2^(s+1)*257^c) :
    c < t ∧ (1+h)*M*(257:ℚ)^(t-c)=2^(s+1) := by
  have ub : (1+h)*M < 4 := by
    calc
      _ ≤ (1+h)*2 := mul_le_mul_of_nonneg_left mass.2 (by linarith [small.1])
      _ < 4 := by linarith [small.2]
  have pow4 : (4:ℚ) ≤ 2^(s+1) := by
    calc
      (4:ℚ)=2^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have ct : c < t := by
    by_contra! hct
    have cmp : (257:ℚ)^t ≤ 257^c := pow_le_pow_right₀ (by norm_num) hct
    have lower : 4*(257:ℚ)^t ≤ 2^(s+1)*257^c := by gcongr
    rw [←eq] at lower
    exact (not_le_of_gt (mul_lt_mul_of_pos_right ub (by positivity : (0:ℚ) < 257^t))) lower
  refine ⟨ct,?_⟩
  have plus : t=t-c+c := by omega
  have hpow : (257:ℚ)^t=257^(t-c)*257^c := by rw [←pow_add,←plus]
  rw [hpow,←mul_assoc] at eq
  exact mul_right_cancel₀ (by positivity : (257:ℚ)^c≠0) eq

private theorem grow_le {A B d : ℕ} (h:A*256^d ≤ B*257^d) (r : ℕ) :
    A*256^(d+r) ≤ B*257^(d+r) := by
  rw [pow_add,pow_add,←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)

private theorem grow_lt {A B d : ℕ} (h:A*256^d < B*257^d) (r : ℕ) :
    A*256^(d+r) < B*257^(d+r) := by
  rw [pow_add,pow_add,←mul_assoc,←mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < 256^r)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

private theorem endpoint_block {d l u n : ℕ} (dl:l ≤ d) (du:d ≤ u)
    (left:(2^36+1)*2^n*256^l < 2^36*257^l)
    (right:2^36*257^u < (2^37-1)*2^n*256^u) :
    (2^36+1)*2^(Nat.log2 (257^d)) < 2^36*257^d ∧
    2^36*257^d < (2^37-1)*2^(Nat.log2 (257^d)) := by
  have lk := grow_lt left (d-l)
  rw [show l+(d-l)=d by omega] at lk
  have uk : 2^36*257^d < (2^37-1)*2^n*256^d := by
    by_contra! h
    have c := grow_le h (u-d)
    rw [show d+(u-d)=u by omega] at c
    omega
  have pk : 2^(8*d+n) = 256^d*2^n := by rw [pow_add,pow_mul]; norm_num
  have l' : (2^36+1)*2^(8*d+n) < 2^36*257^d := by
    rw [pk]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using lk
  have u' : 2^36*257^d < (2^37-1)*2^(8*d+n) := by
    rw [pk]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using uk
  have ord : (257^d).log2=8*d+n := by
    apply (Nat.log2_eq_iff (by positivity)).mpr
    constructor
    · norm_num1 at l'
      omega
    · rw [pow_succ]
      norm_num1 at u'
      omega
  simpa only [ord] using And.intro l' u'

theorem dyadic_table (j : Fin 1025) (pos : 0 < j.val) :
      (2^36+1)*2^(Nat.log2 (257^j.val)) < 2^36*257^j.val ∧
      2^36*257^j.val < (2^37-1)*2^(Nat.log2 (257^j.val)) := by
  have bound := j.isLt
  by_cases h0 : j.val ≤ 177
  · exact endpoint_block (l:=1) (u:=177) (n:=0) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel)
  by_cases h1 : j.val ≤ 355
  · exact endpoint_block (l:=178) (u:=355) (n:=1) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel)
  by_cases h2 : j.val ≤ 533
  · exact endpoint_block (l:=356) (u:=533) (n:=2) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel)
  by_cases h3 : j.val ≤ 711
  · exact endpoint_block (l:=534) (u:=711) (n:=3) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel)
  by_cases h4 : j.val ≤ 888
  · exact endpoint_block (l:=712) (u:=888) (n:=4) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel)
  exact endpoint_block (l:=889) (u:=1024) (n:=5) (by omega) (by omega)
      (by decide +kernel) (by decide +kernel)

theorem power_small {n : ℕ} (large : 40 ≤ n) :
    0 < 1/(2:ℚ)^n ∧ 1/(2:ℚ)^n ≤ (1/2^36)/16 := by
  refine ⟨by positivity,?_⟩
  have v : (2:ℚ)^40 ≤ 2^n := pow_le_pow_right₀ (by norm_num) large
  calc
    1/(2:ℚ)^n ≤ 1/2^40 := one_div_le_one_div_of_le (by positivity) v
    _ = _ := by norm_num

theorem repeated_small {n : ℕ} (large : 40 ≤ n) :
    0 < 1/(257:ℚ)^n ∧ 1/(257:ℚ)^n ≤ (1/2^36)/16 := by
  refine ⟨by positivity,?_⟩
  calc
    1/(257:ℚ)^n ≤ 1/2^n := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    _ ≤ _ := (power_small large).2

end RepeatedDyadicTransfer

namespace RepeatedSource257
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem ordinary_source {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ w∈P,w.Prime ∧ w≠2 ∧ w≠257)
    (bal : (2^a+1)*(1+257^e)*(∏w∈P,(w+1))=2^(a+1)*257^e*(∏w∈P,w))
    (divF : F∣1+257^e) (notwo : ¬2∣F) (noz : ¬257∣F) (large : 1 < F) :
    Squarefree F ∧ 0 < ∑p∈descendants P F,(p+1).factorization 2 := by
  classical
  have hk : ∀ w : ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp
      (hw.dvd_of_dvd_pow hd))
  have pr (w : ℕ) (hw : w∈P) : w.Prime ∧ w≠2 := ⟨(hP w hw).1,(hP w hw).2.1⟩
  obtain ⟨_,_,_,_,_,_,root,_⟩ := facts pr hk bal
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q pq hd
    have rd : q∣F := (dvd_mul_right q q).trans hd
    have nz : q≠257 := fun eq => noz (eq ▸ rd)
    exact S_sq pr hk bal pq (fun eq => notwo (eq ▸ rd)) (by simpa using nz)
      ((hd.trans divF).mul_left (2^a+1) |>.mul_right _)
  · obtain ⟨q,pq,rd⟩ := Nat.exists_prime_and_dvd (show F≠1 by omega)
    have nz : q≠257 := fun eq => noz (eq ▸ rd)
    have n2 : q≠2 := fun eq => notwo (eq ▸ rd)
    have qP := root q pq n2 (by simpa using nz) (rd.trans divF)
    have qT : q∈descendants P F := mem_filter.mpr ⟨qP,q,qP,rd,Relation.ReflTransGen.refl⟩
    have od := pq.odd_of_ne_two n2
    have ev : 2∣q+1 := by rcases od with ⟨k,hk⟩; omega
    exact lt_of_lt_of_le (Nat.prime_two.factorization_pos_of_dvd (by omega) ev)
      (single_le_sum (f:=fun p : ℕ => (p+1).factorization 2) (fun _ _ => Nat.zero_le _) qT)

theorem base_identity {t u a e : ℕ} {P : Finset ℕ}
    (hP : ∀ w∈P,w.Prime ∧ w≠2 ∧ w≠257)
    (bal : (2^a+1)*(1+257^e)*(∏w∈P,(w+1))=2^(a+1)*257^e*(∏w∈P,w))
    (ht:0 < t) (hu:Odd u) (he:e=t*u) :
    let F := (257^t+1)/2
    let T := descendants P F
    let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
    let S := ∑p∈T,(p+1).factorization 2
    let C := ∑p∈T,(p+1).factorization 257
    Squarefree F ∧ 0 < S ∧
      (1+1/(257:ℚ)^t)*M*(257:ℚ)^t=2^(S+1)*257^C := by
  classical
  subst e
  obtain ⟨hF,large,notwo,noz,divF⟩ := base_source ht hu
  obtain ⟨sf,pos⟩ := ordinary_source hP bal divF notwo noz large
  refine ⟨sf,pos,?_⟩
  let F := (257^t+1)/2
  let T := descendants P F
  let S := ∑p∈T,(p+1).factorization 2
  let C := ∑p∈T,(p+1).factorization 257
  have castF : (2:ℚ)*F=(257:ℚ)^t+1 := by exact_mod_cast hF
  have fpos : (F:ℚ)≠0 := by exact_mod_cast (show F≠0 by dsimp [F]; omega)
  have bpos : (257:ℚ)^t≠0 := by positivity
  change (1+1/(257:ℚ)^t)*(∏p∈T,((p:ℚ)+1)/(p:ℚ))*(257:ℚ)^t=2^(S+1)*257^C
  rw [euler_mass hP bal divF notwo noz]
  change (1+1/(257:ℚ)^t)*((2:ℚ)^S*257^C/F)*257^t=2^(S+1)*257^C
  rw [pow_succ]
  field_simp
  linear_combination -castF

end RepeatedSource257

namespace RepeatedSource257
open Finset

theorem full_mass {a e : ℕ} {P T : Finset ℕ} (sub:T⊆P)
    (hP : ∀ w∈P,w.Prime ∧ w≠2 ∧ w≠257)
    (bal : (2^a+1)*(1+257^e)*(∏w∈P,(w+1))=2^(a+1)*257^e*(∏w∈P,w)) :
    let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
    let N := ∏p∈P\T,((p:ℚ)+1)/(p:ℚ)
    1 ≤ M ∧ 1 ≤ N ∧ M*N*(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)=2 := by
  classical
  let f (p:ℕ) : ℚ := ((p:ℚ)+1)/(p:ℚ)
  have low (V : Finset ℕ) (vs : V⊆P) : 1 ≤ ∏p∈V,f p := by
    calc
      (1:ℚ) = ∏ _p∈V,(1:ℚ) := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) (fun p hp => by
        have pos : 0 < (p:ℚ) := by exact_mod_cast (hP p (vs hp)).1.pos
        change 1 ≤ ((p:ℚ)+1)/(p:ℚ)
        apply (le_div_iff₀ pos).mpr
        linarith)
  refine ⟨low T sub,low (P\T) sdiff_subset,?_⟩
  change (∏p∈T,f p)*(∏p∈P\T,f p)*(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)=2
  rw [mul_comm (∏p∈T,f p),prod_sdiff sub]
  dsimp [f]
  rw [prod_div_distrib]
  have nz : (∏p∈P,(p:ℚ))≠0 := prod_ne_zero_iff.mpr (fun p hp => by
    exact_mod_cast (hP p hp).1.ne_zero)
  have eq := congrArg (fun n:ℕ => (n:ℚ)) bal
  push_cast at eq
  rw [pow_succ] at eq
  field_simp
  linear_combination eq

end RepeatedSource257

namespace RepeatedSource257
open Finset
open RepeatedDyadicTransfer

private theorem tiny_small {h δ : ℚ} (h1:h ≤ δ/16) (h2:δ ≤ 1) : h < 1 := by linarith

/-- Every odd multiple e of 1024 with dyadic valuation ten gives two complementary
closed forests inside the tested joint mass windows. -/
theorem joint_of_layer_ten {a u : ℕ} {P : Finset ℕ} (ha:40 ≤ a) (hu:Odd u)
    (hP : ∀ w∈P,w.Prime ∧ w≠2 ∧ w≠257)
    (bal : (2^a+1)*(1+257^(1024*u))*(∏w∈P,(w+1))
      =2^(a+1)*257^(1024*u)*(∏w∈P,w)) :
    ∃ T⊆P, (∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) ∧
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ 1024 ∧
      let R := (257:ℚ)^D / 2^(Nat.log2 (257^D))
      let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
      let N := ∏p∈P\T,((p:ℚ)+1)/(p:ℚ)
      2/R-1/2^36 < M ∧ M < 2/R+1/2^36 ∧ R-1/2^36 < N ∧ N < R+1/2^36 := by
  classical
  let t : ℕ := 1024
  let F := (257^t+1)/2
  let T := descendants P F
  let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
  let N := ∏p∈P\T,((p:ℚ)+1)/(p:ℚ)
  let S := ∑p∈T,(p+1).factorization 2
  let C := ∑p∈T,(p+1).factorization 257
  let δ : ℚ := 1/2^36
  let x := 1/(2:ℚ)^a
  let y := 1/(257:ℚ)^(t*u)
  let h := 1/(257:ℚ)^t
  have ht : 40 ≤ t := by decide
  have heu : 40 ≤ t*u := by
    have up : 0 < u := by rcases hu with ⟨k,hk⟩; omega
    exact ht.trans (Nat.le_mul_of_pos_right t up)
  have rad : 0 < δ ∧ δ ≤ 1 := by norm_num [δ]
  have hs : 0 < h ∧ h ≤ δ/16 := repeated_small ht
  have xs : 0 < x ∧ x ≤ δ/16 := power_small ha
  have ys : 0 < y ∧ y ≤ δ/16 := repeated_small heu
  have sub : T⊆P := filter_subset _ _
  obtain ⟨_,_,_,_,dv⟩ := base_source (by decide : 0 < t) hu
  refine ⟨T,sub,(fun _ hp _ hq edge => edge_iff hP bal dv hp hq edge),?_⟩
  obtain ⟨_,sp,ident⟩ := base_identity hP bal (by decide : 0 < t) hu rfl
  change (1+h)*M*(257:ℚ)^t=2^(S+1)*257^C at ident
  obtain ⟨m1,n1,total⟩ := full_mass sub hP bal
  change 1 ≤ M at m1
  change 1 ≤ N at n1
  change M*N*(1+x)*(1+y)=2 at total
  have mn : 0 ≤ M*N := mul_nonneg (by linarith only [m1]) (by linarith only [n1])
  have mup : M*N ≤ 2 := by
    calc
      _ ≤ M*N*(1+x) := le_mul_of_one_le_right mn (by linarith only [xs.1])
      _ ≤ M*N*(1+x)*(1+y) := le_mul_of_one_le_right (mul_nonneg mn (by linarith only [xs.1])) (by linarith only [ys.1])
      _ = _ := total
  have m2 : M ≤ 2 := (le_mul_of_one_le_right (by linarith only [m1] : 0 ≤ M) n1).trans mup
  have n2 : N ≤ 2 := (le_mul_of_one_le_left (by linarith only [n1] : 0 ≤ N) m1).trans mup
  obtain ⟨ct,balD⟩ := deficit ⟨hs.1,tiny_small hs.2 rad.2⟩ ⟨m1,m2⟩ sp ident
  let D := t-C
  have dlow : 1 ≤ D := by dsimp [D]; omega
  have dhi : D ≤ 1024 := Nat.sub_le _ _
  refine ⟨D,dlow,dhi,?_⟩
  let k := Nat.log2 (257^D)
  let R := (257:ℚ)^D/2^k
  have kp : 0 < (2:ℚ)^k := by positivity
  obtain ⟨lo,hi⟩ := dyadic_table ⟨D,by omega⟩ dlow
  change (2^36+1)*2^k < 2^36*257^D at lo
  change 2^36*257^D < (2^37-1)*2^k at hi
  have qlo : ((2:ℚ)^36+1)*2^k < 2^36*257^D := by exact_mod_cast lo
  have qhi : (2:ℚ)^36*257^D < (2^37-1)*2^k := by
    norm_num1 at hi ⊢
    exact_mod_cast hi
  have band : 1+δ < R ∧ R < 2-δ := by
    dsimp [δ,R]
    constructor
    · apply (lt_div_iff₀ kp).mpr
      norm_num1 at qlo ⊢
      linarith only [qlo]
    · apply (div_lt_iff₀ kp).mpr
      norm_num1 at qhi ⊢
      linarith only [qhi]
  have Rmul : R * (2:ℚ)^k=257^D := div_mul_cancel₀ _ kp.ne'
  have eq : ((1+h)*M*R)*(2:ℚ)^k=2^(S+1) := by
    rw [mul_assoc ((1+h)*M),Rmul]
    exact balD
  have pair := (normalize ⟨m1,m2⟩ rad hs band eq).2
  exact windows ⟨m1,m2⟩ ⟨by linarith only [n1],n2⟩ rad hs ⟨xs.1.le,xs.2⟩ ⟨ys.1.le,ys.2⟩
    ⟨by linarith only [band.1,rad.1],by linarith only [band.2,rad.1]⟩ pair total

end RepeatedSource257

namespace RepeatedSource257
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Exact finite-census interface at the rational radius 2^-36. -/
def HasLayerTenWindow (P : Finset ℕ) : Prop :=
    ∃ T⊆P, (∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) ∧
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ 1024 ∧
      let R := (257:ℚ)^D / 2^(Nat.log2 (257^D))
      let M := ∏p∈T,((p:ℚ)+1)/(p:ℚ)
      let N := ∏p∈P\T,((p:ℚ)+1)/(p:ℚ)
      2/R-1/2^36 < M ∧ M < 2/R+1/2^36 ∧ R-1/2^36 < N ∧ N < R+1/2^36

theorem official_layer_ten {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ha : 40 ≤ n.factorization 2) (hu : Odd u) (e : n.factorization 257=1024*u) :
    HasLayerTenWindow ((n.primeFactors.erase 2).filter (fun p => p∉({257}:Finset ℕ))) := by
  classical
  obtain ⟨pr,_,sq⟩ := (rep 257).mpr rfl
  have zd := (dvd_pow_self 257 two_ne_zero).trans sq
  have simple (r) (hr:r∈n.primeFactors) (r2:r≠2) (r257:r≠257) :
      n.factorization r=1 := by
    have rp := Nat.prime_of_mem_primeFactors hr
    have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra neq
    have d := (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization r by omega)
    exact r257 ((rep r).mp ⟨rp,r2,d⟩)
  obtain ⟨hp,bal⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨pr,zd,hn.2.ne'⟩)
    (by decide) simple
  rw [e] at bal
  apply joint_of_layer_ten ha hu _ bal
  intro p pp
  exact ⟨(hp p pp).1,(hp p pp).2,by simpa using (mem_filter.mp pp).2⟩

end RepeatedSource257

/- Bounds for the part above a cutoff of a closed part of a squarefree repeat-257 ordinary forest. -/

namespace JointClosedCut
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
abbrev mass (p : ℕ) : ℚ := 1+1/(p:ℚ)
private theorem fixed_fibre {L : Finset ℕ} {T j s : ℕ} (H : 3 ≤ 2^s * 257^j)
    (low : 2^s*257^j ≤ T) (shape : ∀ x ∈ L, ∃ k, x+1=2^k*257^j)
    (large : ∀ x ∈ L, T < x) :
    (∏ x ∈ L, B x) ≤ ((2^s*257^j : ℕ):ℚ)/(((2^s*257^j : ℕ):ℚ)-2) := by
  apply fiber_bound H
  intro x hx
  obtain ⟨k,h⟩ := shape x hx
  have hs : s < k := by
    by_contra! hk
    have := Nat.mul_le_mul_right (257^j) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    have := large x hx
    omega
  refine ⟨k-s,by omega,?_⟩
  rw [h,←mul_assoc,←pow_add,Nat.sub_add_cancel hs.le]

theorem smooth_100000000 {L : Finset ℕ} (large : ∀ x ∈ L,100000000 < x)
    (shape : ∀ x ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ x+1=2^k*257^j) :
    (∏ x ∈ L,B x) ≤ (99999999:ℚ)/99999978 := by
  classical
  choose! k j h using shape
  let F (n : ℕ) := L.filter fun x => j x = n
  let R := L.filter fun x => 4 ≤ j x
  have split : (∏ x ∈ L,B x) = (∏ x ∈ F 0,B x)*(∏ x ∈ F 1,B x)*(∏ x ∈ F 2,B x)*(∏ x ∈ F 3,B x)*(∏ x ∈ R,B x) := by
    have bucket : ∀ n, (L.filter fun x => n ≤ j x) =
        (F n) ∪ (L.filter fun x => n+1 ≤ j x) := by
      intro n; ext x
      simp only [F, mem_union, mem_filter]
      constructor
      · rintro ⟨hx,hle⟩
        by_cases he : j x=n
        · exact Or.inl ⟨hx,he⟩
        · exact Or.inr ⟨hx,by omega⟩
      · rintro (⟨hx,he⟩|⟨hx,he⟩) <;> exact ⟨hx,by omega⟩
    have step (n : ℕ) : (∏ x ∈ L.filter (fun x => n ≤ j x),B x) =
        (∏ x ∈ F n,B x)*(∏ x ∈ L.filter (fun x => n+1 ≤ j x),B x) := by
      rw [bucket n, prod_union]
      exact disjoint_left.mpr fun x ha hb => by
        have := (mem_filter.mp (show x∈ L.filter (fun x=> j x=n) from ha)).2
        have := (mem_filter.mp hb).2
        omega
    have h0 := step 0
    simp only [Nat.zero_le,filter_true, Nat.zero_add] at h0
    rw [h0,step 1,step 2,step 3]
    change _ = _ * ∏ x ∈ L.filter (fun x=>4 ≤ j x),B x
    ring
  have fixed (n s : ℕ) (h1 : 3 ≤ 2^s*257^n) (h2 : 2^s*257^n ≤ 100000000) :=
    fixed_fibre (L:=F n) h1 h2 (fun x hx => by
      obtain ⟨hxL,he⟩ := mem_filter.mp (show x∈ L.filter (fun x=>j x=n) from hx)
      exact ⟨k x,he ▸ (h x hxL).2⟩) (fun x hx => large x (mem_filter.mp hx).1)
  have bound0 := fixed 0 26 (by decide) (by decide)
  have bound1 := fixed 1 18 (by decide) (by decide)
  have bound2 := fixed 2 10 (by decide) (by decide)
  have bound3 := fixed 3 2 (by decide) (by decide)
  have d := zleaf_bound (z:=257) (by decide) 4 (by decide) R (fun x hx =>
    ⟨k x,j x,(h x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2,(h x (mem_filter.mp hx).1).2⟩)
  have nonneg {K : Finset ℕ} (hK : K ⊆ L) : 0 ≤ ∏ x ∈ K,B x :=
    prod_nonneg fun x hx => B_nonneg (by have := large x (hK hx); omega)
  have prod1 := mul_le_mul bound0 bound1 (nonneg (filter_subset _ _)) (by norm_num)
  have prod2 := mul_le_mul prod1 bound2 (nonneg (filter_subset _ _)) (by norm_num)
  have prod3 := mul_le_mul prod2 bound3 (nonneg (filter_subset _ _)) (by norm_num)
  have hD := mul_le_mul prod3 d (nonneg (filter_subset _ _)) (by norm_num)
  rw [split]
  exact hD.trans (by norm_num)

theorem smooth_100000000000 {L : Finset ℕ} (large : ∀ x ∈ L,100000000000 < x)
    (shape : ∀ x ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ x+1=2^k*257^j) :
    (∏ x ∈ L,B x) ≤ (99999999999:ℚ)/99999999974 := by
  classical
  choose! k j h using shape
  let F (n : ℕ) := L.filter fun x => j x = n
  let R := L.filter fun x => 5 ≤ j x
  have split : (∏ x ∈ L,B x) = (∏ x ∈ F 0,B x)*(∏ x ∈ F 1,B x)*(∏ x ∈ F 2,B x)*(∏ x ∈ F 3,B x)*(∏ x ∈ F 4,B x)*(∏ x ∈ R,B x) := by
    have bucket : ∀ n, (L.filter fun x => n ≤ j x) =
        (F n) ∪ (L.filter fun x => n+1 ≤ j x) := by
      intro n; ext x
      simp only [F, mem_union, mem_filter]
      constructor
      · rintro ⟨hx,hle⟩
        by_cases he : j x=n
        · exact Or.inl ⟨hx,he⟩
        · exact Or.inr ⟨hx,by omega⟩
      · rintro (⟨hx,he⟩|⟨hx,he⟩) <;> exact ⟨hx,by omega⟩
    have step (n : ℕ) : (∏ x ∈ L.filter (fun x => n ≤ j x),B x) =
        (∏ x ∈ F n,B x)*(∏ x ∈ L.filter (fun x => n+1 ≤ j x),B x) := by
      rw [bucket n, prod_union]
      exact disjoint_left.mpr fun x ha hb => by
        have := (mem_filter.mp (show x∈ L.filter (fun x=> j x=n) from ha)).2
        have := (mem_filter.mp hb).2
        omega
    have h0 := step 0
    simp only [Nat.zero_le,filter_true, Nat.zero_add] at h0
    rw [h0,step 1,step 2,step 3,step 4]
    change _ = _ * ∏ x ∈ L.filter (fun x=>5 ≤ j x),B x
    ring
  have fixed (n s : ℕ) (h1 : 3 ≤ 2^s*257^n) (h2 : 2^s*257^n ≤ 100000000000) :=
    fixed_fibre (L:=F n) h1 h2 (fun x hx => by
      obtain ⟨hxL,he⟩ := mem_filter.mp (show x∈ L.filter (fun x=>j x=n) from hx)
      exact ⟨k x,he ▸ (h x hxL).2⟩) (fun x hx => large x (mem_filter.mp hx).1)
  have bound0 := fixed 0 36 (by decide) (by decide)
  have bound1 := fixed 1 28 (by decide) (by decide)
  have bound2 := fixed 2 20 (by decide) (by decide)
  have bound3 := fixed 3 12 (by decide) (by decide)
  have bound4 := fixed 4 4 (by decide) (by decide)
  have d := zleaf_bound (z:=257) (by decide) 5 (by decide) R (fun x hx =>
    ⟨k x,j x,(h x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2,(h x (mem_filter.mp hx).1).2⟩)
  have nonneg {K : Finset ℕ} (hK : K ⊆ L) : 0 ≤ ∏ x ∈ K,B x :=
    prod_nonneg fun x hx => B_nonneg (by have := large x (hK hx); omega)
  have prod1 := mul_le_mul bound0 bound1 (nonneg (filter_subset _ _)) (by norm_num)
  have prod2 := mul_le_mul prod1 bound2 (nonneg (filter_subset _ _)) (by norm_num)
  have prod3 := mul_le_mul prod2 bound3 (nonneg (filter_subset _ _)) (by norm_num)
  have prod4 := mul_le_mul prod3 bound4 (nonneg (filter_subset _ _)) (by norm_num)
  have hD := mul_le_mul prod4 d (nonneg (filter_subset _ _)) (by norm_num)
  rw [split]
  exact hD.trans (by norm_num)

theorem smooth_10000000000000 {L : Finset ℕ} (large : ∀ x ∈ L,10000000000000 < x)
    (shape : ∀ x ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ x+1=2^k*257^j) :
    (∏ x ∈ L,B x) ≤ (9999999999999:ℚ)/9999999999970 := by
  classical
  choose! k j h using shape
  let F (n : ℕ) := L.filter fun x => j x = n
  let R := L.filter fun x => 6 ≤ j x
  have split : (∏ x ∈ L,B x) = (∏ x ∈ F 0,B x)*(∏ x ∈ F 1,B x)*(∏ x ∈ F 2,B x)*(∏ x ∈ F 3,B x)*(∏ x ∈ F 4,B x)*(∏ x ∈ F 5,B x)*(∏ x ∈ R,B x) := by
    have bucket : ∀ n, (L.filter fun x => n ≤ j x) =
        (F n) ∪ (L.filter fun x => n+1 ≤ j x) := by
      intro n; ext x
      simp only [F, mem_union, mem_filter]
      constructor
      · rintro ⟨hx,hle⟩
        by_cases he : j x=n
        · exact Or.inl ⟨hx,he⟩
        · exact Or.inr ⟨hx,by omega⟩
      · rintro (⟨hx,he⟩|⟨hx,he⟩) <;> exact ⟨hx,by omega⟩
    have step (n : ℕ) : (∏ x ∈ L.filter (fun x => n ≤ j x),B x) =
        (∏ x ∈ F n,B x)*(∏ x ∈ L.filter (fun x => n+1 ≤ j x),B x) := by
      rw [bucket n, prod_union]
      exact disjoint_left.mpr fun x ha hb => by
        have := (mem_filter.mp (show x∈ L.filter (fun x=> j x=n) from ha)).2
        have := (mem_filter.mp hb).2
        omega
    have h0 := step 0
    simp only [Nat.zero_le,filter_true, Nat.zero_add] at h0
    rw [h0,step 1,step 2,step 3,step 4,step 5]
    change _ = _ * ∏ x ∈ L.filter (fun x=>6 ≤ j x),B x
    ring
  have fixed (n s : ℕ) (h1 : 3 ≤ 2^s*257^n) (h2 : 2^s*257^n ≤ 10000000000000) :=
    fixed_fibre (L:=F n) h1 h2 (fun x hx => by
      obtain ⟨hxL,he⟩ := mem_filter.mp (show x∈ L.filter (fun x=>j x=n) from hx)
      exact ⟨k x,he ▸ (h x hxL).2⟩) (fun x hx => large x (mem_filter.mp hx).1)
  have bound0 := fixed 0 43 (by decide) (by decide)
  have bound1 := fixed 1 35 (by decide) (by decide)
  have bound2 := fixed 2 27 (by decide) (by decide)
  have bound3 := fixed 3 19 (by decide) (by decide)
  have bound4 := fixed 4 11 (by decide) (by decide)
  have bound5 := fixed 5 3 (by decide) (by decide)
  have d := zleaf_bound (z:=257) (by decide) 6 (by decide) R (fun x hx =>
    ⟨k x,j x,(h x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2,(h x (mem_filter.mp hx).1).2⟩)
  have nonneg {K : Finset ℕ} (hK : K ⊆ L) : 0 ≤ ∏ x ∈ K,B x :=
    prod_nonneg fun x hx => B_nonneg (by have := large x (hK hx); omega)
  have prod1 := mul_le_mul bound0 bound1 (nonneg (filter_subset _ _)) (by norm_num)
  have prod2 := mul_le_mul prod1 bound2 (nonneg (filter_subset _ _)) (by norm_num)
  have prod3 := mul_le_mul prod2 bound3 (nonneg (filter_subset _ _)) (by norm_num)
  have prod4 := mul_le_mul prod3 bound4 (nonneg (filter_subset _ _)) (by norm_num)
  have prod5 := mul_le_mul prod4 bound5 (nonneg (filter_subset _ _)) (by norm_num)
  have hD := mul_le_mul prod5 d (nonneg (filter_subset _ _)) (by norm_num)
  rw [split]
  exact hD.trans (by norm_num)

theorem actual_cut {T : ℕ} {cap : ℚ} {P : Finset ℕ} (hT : 2 ≤ T)
    (smooth : ∀{L : Finset ℕ}, (∀ x∈L,T < x) →
      (∀ x∈L,∃ k j : ℕ,1 ≤ k ∧ x+1=2^k*257^j) → (∏x∈L,B x) ≤ cap)
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (inside : ∀q:ℕ,q.Prime → q≠2 → q∉({257}:Finset ℕ) → ∀p∈P,q∣p+1→q∈P)
    (unique : ∀q:ℕ,q.Prime → q≠2 → q∉({257}:Finset ℕ) →
        ∀p∈P,∀r∈P,q∣p+1→q∣r+1→p=r) :
    let S := P.filter fun p=> p ≤ T
    let U := S.filter fun p=> ∀ q∈S,¬p∣q+1
    (∏ p∈P,mass p) ≤ (∏ p∈S,mass p)*(B T)^U.card*cap := by
  classical
  let S := P.filter fun p=>p ≤ T
  let U := S.filter fun p=>∀ q∈S,¬p∣q+1
  let A := P.filter fun p=>¬p ≤ T
  change _ ≤ (∏ p∈S,mass p)*(B T)^U.card*_
  have bone : 1 ≤ B T := by
    have pos : (0:ℚ) < (T:ℚ)-1 := by
      apply sub_pos.mpr
      exact_mod_cast (show 1 < T by omega)
    apply (le_div_iff₀ pos).mpr
    linarith
  obtain ⟨g,hg⟩ := exists_child ({257}:Finset ℕ)
  have full (p) (hp:p∈A) : p∈P := (mem_filter.mp hp).1
  have large (p) (hp:p∈A) : T < p := by have := (mem_filter.mp hp).2; omega
  have child (p) (hp:p∈A) (hn:g p≠1) : g p∈P :=
    let h := (hg p).2.2.1 hn
    inside _ h.1 h.2.1 h.2.2 p (full p hp) (hg p).1
  have neq (p) (hp:g p∈A) : g p≠1 := (pr _ (full _ hp)).1.ne_one
  have dbl (p) (hp:p∈A) (h:g p∈A) : 2*g p ≤ p+1 :=
    let hc := (hg p).2.2.1 (neq _ h)
    two_mul_le hc.1 hc.2.1 (pr p (full _ hp)).1 (pr p (full _ hp)).2 (hg p).1
  have inj (p) (hp:p∈A) (q) (hq:q∈A) (hn:g p≠1) (eq:g p=g q) : p=q :=
    let hc := (hg p).2.2.1 hn
    unique _ hc.1 hc.2.1 hc.2.2 _ (full _ hp) _ (full _ hq) (hg p).1 (eq ▸ (hg q).1)
  let V := A.filter fun p=>g p∉A
  let D := V.filter fun p=>g p≠1
  let L := V.filter fun p=>¬g p≠1
  have path : (∏p∈A,mass p) ≤ ∏p∈V,B p :=
    path_bound g B A.card A rfl (fun p hp => (pr _ (full _ hp)).1.pos)
      (fun p hp h => by have := dbl _ hp h; have := (pr _ (full _ h)).1.two_le; omega)
      (fun p hp q hq h eq => inj _ hp _ hq (neq _ h) eq)
      (fun p hp => one_add_le_B (pr _ (full _ hp)).1.two_le)
      (fun p hp h => B_step (pr _ (full _ h)).1.two_le (dbl _ hp h))
  have maps (p) (hp:p∈D) : g p∈U := by
    obtain ⟨hv,hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hout⟩ := mem_filter.mp hv
    have hP := child _ ha hn
    have leT : g p ≤ T := by
      by_contra hl
      exact hout (mem_filter.mpr ⟨hP,hl⟩)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hP,leT⟩,?_⟩
    intro q hq hd
    have hc := (hg p).2.2.1 hn
    have eq := unique _ hc.1 hc.2.1 hc.2.2 _ (full _ ha) _ (mem_filter.mp hq).1 (hg p).1 hd
    have := (mem_filter.mp hq).2
    have := large _ ha
    omega
  have size : D.card ≤ U.card := card_le_card_of_injOn g maps (fun p hp q hq eq =>
    inj _ (mem_filter.mp (mem_filter.mp hp).1).1 _ (mem_filter.mp (mem_filter.mp hq).1).1 (mem_filter.mp hp).2 eq)
  have dcap : (∏p∈D,B p) ≤ (B T)^U.card := by
    calc
      _ ≤ ∏ _p∈D,B T := prod_le_prod (fun p hp => B_nonneg (pr _ (full _
        (mem_filter.mp (mem_filter.mp hp).1).1)).1.one_lt.le)
        (fun p hp => B_anti hT (large _ (mem_filter.mp (mem_filter.mp hp).1).1).le)
      _ = _ := prod_const _
      _ ≤ _ := pow_le_pow_right₀ bone size
  have lcap : (∏p∈L,B p) ≤ cap := by
    apply smooth (fun p hp => large _ (mem_filter.mp (mem_filter.mp hp).1).1)
    intro p hp
    have ha := (mem_filter.mp (mem_filter.mp hp).1).1
    have hn : g p=1 := by simpa using (mem_filter.mp hp).2
    obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=p+1) (z:=257) (by omega)
      (fun c hc ho hd => mem_singleton.mp ((hg p).2.1 hn c hc ho hd))
    refine ⟨k,j,?_,h⟩
    by_contra! hk0
    have hk0 : k=0 := by omega
    rw [hk0,pow_zero,one_mul] at h
    obtain ⟨q,hq⟩ := (pr p (full p ha)).1.odd_of_ne_two (pr p (full p ha)).2
    obtain ⟨r,hr⟩ := Odd.pow (by decide : Odd 257) (n:=j)
    omega
  have pcap : (∏p∈A,mass p) ≤ (B T)^U.card*cap := by
    apply path.trans
    rw [←prod_filter_mul_prod_filter_not V (fun p=>g p≠1)]
    exact mul_le_mul dcap lcap (prod_nonneg fun p hp => B_nonneg
      (pr _ (full _ (mem_filter.mp (mem_filter.mp hp).1).1)).1.one_lt.le) (pow_nonneg (zero_le_one.trans bone) _)
  rw [←prod_filter_mul_prod_filter_not P (fun p=>p ≤ T), mul_assoc]
  exact mul_le_mul_of_nonneg_left pcap (prod_nonneg fun p _ => by positivity)



theorem side_cut {T a e : ℕ} {cap : ℚ} {P F : Finset ℕ} (hT : 2 ≤ T)
    (smooth : ∀{L : Finset ℕ}, (∀ x∈L,T < x) →
      (∀ x∈L,∃ k j : ℕ,1 ≤ k ∧ x+1=2^k*257^j) → (∏x∈L,B x) ≤ cap)
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (sub : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1→q∈F) :
    let S := F.filter fun p=>p ≤ T
    (∏p∈F,mass p) ≤ (∏p∈S,mass p)*(B T)^S.card*cap := by
  classical
  have hk : ∀ w : ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp
      (hw.dvd_of_dvd_pow hd))
  obtain ⟨supply,_,uniq,_,_,_,_,_⟩ := facts pr hk bal
  have narrow := actual_cut hT smooth (P:=F) (fun p hp => pr p (sub hp))
    (fun q pq q2 qz p hp d => closed p hp q (supply q pq q2 qz p (sub hp) d) d)
    (fun q pq q2 qz p hp r hr => uniq q pq q2 qz p (sub hp) r (sub hr))
  have base : 1 ≤ B T := by
    have pos : (0:ℚ) < (T:ℚ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1 < T by omega)
    apply (le_div_iff₀ pos).mpr
    linarith
  have positive : 0 ≤ cap := by
    have h := smooth (L:=∅) (by simp) (by simp)
    simpa using (zero_le_one.trans (by simpa using h : (1:ℚ) ≤ cap))
  let S := F.filter fun p=>p ≤ T
  let U := S.filter fun p=>∀q∈S,¬p∣q+1
  have size : U.card ≤ S.card := card_le_card (filter_subset _ _)
  have mpos : 0≤∏p∈S,mass p := prod_nonneg fun p _ => by positivity
  exact narrow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base size) mpos) positive)

end JointClosedCut

set_option maxRecDepth 10000 in
section
/- Verified outer support in the small-prime census. -/
namespace JointOuterSound
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

inductive Tree where
  | empty
  | node (left : Tree) (key value : ℕ) (right : Tree)
  deriving Inhabited

def keys : Tree → List ℕ
  | .empty => []
  | .node l k _ r => keys l ++ k :: keys r

def lookup (q : ℕ) : Tree → ℕ
  | .empty => 0
  | .node l k v r => if q < k then lookup q l else if q=k then v else lookup q r

theorem mem_of_lookup {q : ℕ} {t : Tree} (h : lookup q t ≠ 0) : q∈keys t := by
  induction t with
  | empty => simp [lookup] at h
  | node l k v r il ir =>
    simp only [lookup] at h
    by_cases lt : q < k
    · exact List.mem_append_left _ (il (by simpa [lt] using h))
    · by_cases eq : q=k
      · simp [keys,eq]
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (ir (by simpa [lt,eq] using h)))

def smallProducts (maxProd : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | q::qs =>
    let rest := smallProducts maxProd qs
    rest ++ (rest.map (q*·)).filter (· ≤ maxProd)

theorem includes (maxProd : ℕ) (L : List ℕ) (S : Finset ℕ) (hs : ∀ x∈S,x∈L)
    (positive : ∀ x∈S,0 < x) (cap : ∏x∈S,x ≤ maxProd) :
    (∏x∈S,x) ∈ smallProducts maxProd L := by
  classical
  induction L generalizing S with
  | nil =>
    have h : S=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using hs x hx)
    simp [h,smallProducts]
  | cons q qs ih =>
    by_cases hq : q∈S
    · let A := S.erase q
      have rest : ∀ x∈A,x∈qs := by
        intro x hx
        have h := hs x (mem_of_mem_erase hx)
        exact (List.mem_cons.mp h).resolve_left (ne_of_mem_erase hx)
      have eq : q*(∏x∈A,x)=∏x∈S,x := mul_prod_erase S (fun x=>x) hq
      have bnd : (∏x∈A,x) ≤ maxProd := (Nat.le_mul_of_pos_left _ (positive q hq)).trans (eq ▸ cap)
      have mem := ih A rest (fun x hx => positive x (mem_of_mem_erase hx)) bnd
      simp only [smallProducts,List.mem_append,List.mem_filter,List.mem_map,decide_eq_true_eq]
      exact Or.inr ⟨⟨_,mem,eq⟩,cap⟩
    · apply List.mem_append_left
      exact ih S (fun x hx => (List.mem_cons.mp (hs x hx)).resolve_left (fun h=>hq (h ▸ hx))) positive cap


structure Data where
  T : ℕ
  threshold : ℕ
  bmax : ℕ
  cmax : ℕ
  allow : Tree
  factors : Tree
  owned : List ℕ

def kept (r : Data) := keys r.allow
def basis (r : Data) := (kept r).filter (fun q=> !r.owned.contains q)

def smallMod : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

def good (r : Data) (p : ℕ) : Bool :=
  Nat.blt r.T p || Nat.ble p r.threshold || Nat.beq p 257 || !(Nat.beq (lookup p r.allow) 0) ||
    ((Nat.blt 1 (p.gcd smallMod) && Nat.blt (p.gcd smallMod) p) ||
    let q := lookup p r.factors
    Nat.blt 1 q && Nat.blt q p && Nat.beq (p%q) 0)

def shapes (r : Data) :=
  (List.range r.bmax).flatMap fun k => (List.range (r.cmax+1)).map fun j => 2^(k+1)*257^j

def certified (r : Data) : Bool :=
  (smallProducts ((r.T+1)/2) (basis r)).all (fun d => (shapes r).all (fun h => good r (h*d-1)))

theorem finite_census (r : Data) (cert : certified r=true) {S : Finset ℕ}
    (hs : ∀x∈S,x∈basis r) (positive : ∀x∈S,0 < x) {b c p : ℕ}
    (hb:1 ≤ b) (hb':b ≤ r.bmax) (hc:c ≤ r.cmax) (prime:p.Prime) (bound:p ≤ r.T)
    (floor:r.threshold < p) (noz:p≠257) (eq:p+1=2^b*257^c*∏x∈S,x) : p∈kept r := by
  have two : 2 ≤ 2^b := Nat.le_of_dvd (pow_pos (by decide) _) (dvd_pow_self 2 (by omega))
  have mult : 2 ≤ 2^b*257^c := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 257^c)).trans' two
  have cap : ∏x∈S,x ≤ (r.T+1)/2 := by
    have := Nat.mul_le_mul_right (∏x∈S,x) mult
    omega
  have dm := includes _ (basis r) S hs positive cap
  have mem : 2^b*257^c∈shapes r := by
    apply List.mem_flatMap.mpr
    refine ⟨b-1,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),?_⟩⟩
    rw [Nat.sub_add_cancel hb]
  have h := List.all_eq_true.mp (List.all_eq_true.mp cert _ dm) _ mem
  rw [←eq,Nat.add_sub_cancel] at h
  simp only [good,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,
    Bool.not_eq_true'] at h
  by_contra absent
  have no : lookup p r.allow=0 := by
    by_contra ne
    exact absent (mem_of_lookup ne)
  simp [no,noz,Nat.not_lt_of_ge bound,Nat.not_le_of_gt floor] at h
  rcases h with hg|hh
  · exact ((Nat.dvd_prime prime).mp (Nat.gcd_dvd_left p smallMod)).elim (by omega) (by omega)
  · have dv := Nat.dvd_of_mod_eq_zero hh.2
    exact ((Nat.dvd_prime prime).mp dv).elim (by omega) (by omega)

private theorem fact_pow_apply {p : ℕ} (hp : p.Prime) (e q : ℕ) :
    (p^e).factorization q = if p=q then e else 0 := by
  rw [hp.factorization_pow, Finsupp.single_apply]

private theorem fact_prod_primes {T : Finset ℕ} (hT : ∀ p∈T,p.Prime) (q : ℕ) :
    (∏ p∈T,p).factorization q = if q∈T then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hT p hp).ne_zero)]
  calc
    ∑ p∈T,p.factorization q = ∑ p∈T, if p=q then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      simpa only [pow_one] using fact_pow_apply (hT p hp) 1 q
    _ = _ := Finset.sum_ite_eq' T q (fun _ => 1)

private theorem grouped {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (hT : ∀ p∈T,p.Prime ∧ p≠2 ∧ p≠257)
    (hsupp : ∀ p, p.Prime → p≠2 → p≠257 → (p∣X ↔ p∈T))
    (hsimple : ∀ p∈T, ¬p^2∣X) :
    X = 2^X.factorization 2 * 257^X.factorization 257 * ∏ p∈T,p := by
  have prod_ne : ∏ p∈T,p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  apply Nat.eq_of_factorization_eq hX (mul_ne_zero (by positivity) prod_ne)
  intro q
  rw [Nat.factorization_mul (by positivity) prod_ne, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    fact_pow_apply Nat.prime_two, fact_pow_apply (by norm_num : Nat.Prime 257),
    fact_prod_primes (fun p hp => (hT p hp).1)]
  by_cases q2 : q=2
  · subst q
    simp [show 2∉T from fun h => (hT 2 h).2.1 rfl]
  by_cases q257 : q=257
  · subst q
    simp [show 257∉T from fun h => (hT 257 h).2.2 rfl]
  simp only [Ne.symm q2,Ne.symm q257,if_false,add_zero,zero_add]
  by_cases hq : q∈T
  · rw [if_pos hq]
    have pr := (hT q hq).1
    have h1 := (pr.dvd_iff_one_le_factorization hX).mp ((hsupp q pr q2 q257).mpr hq)
    have h2 : ¬2 ≤ X.factorization q :=
      fun he => hsimple q hq ((pr.pow_dvd_iff_le_factorization hX).mpr he)
    omega
  · rw [if_neg hq]
    by_cases pr : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hq ((hsupp q pr q2 q257).mp h))
    · exact Nat.factorization_eq_zero_of_not_prime X pr


theorem forest_census (r : Data) (cert : certified r = true) {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (closed : ∀p∈P,∀q : ℕ, q.Prime→q≠2→q≠257→q∣p+1→q∈P)
    (squarefree : ∀p∈P,∀q : ℕ, q.Prime→q≠2→q≠257→¬q*q∣p+1)
    (smaller : ∀p∈P,∀q : ℕ, q.Prime→q≠2→q∣p+1→q < p)
    (owned : ∀p∈P,p∉kept r→∀q∈r.owned,¬q∣p+1)
    (floor : ∀p∈P,p∉kept r → r.threshold < p) (noz : 257∉P)
    (bcap : r.T+1 < 2^(r.bmax+1)) (ccap : r.T+1 < 257^(r.cmax+1)) :
    ∀p∈P,p ≤ r.T→p∈kept r := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp bound
    by_contra bad
    let X := (p+1).primeFactors.filter (fun r => r≠2 ∧ r≠257)
    have props (r) (hr:r∈X) : r.Prime ∧ r≠2 ∧ r≠257 := by
      obtain ⟨hF,ha⟩ := Finset.mem_filter.mp hr
      exact ⟨Nat.prime_of_mem_primeFactors hF,ha⟩
    have dvd (r) (hr:r∈X) : r∣p+1 := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    have inbasis : ∀q∈X,q∈basis r := by
      intro q hq
      obtain ⟨pq,q2,q257⟩ := props _ hq
      have div := dvd _ hq
      have lt := smaller _ hp _ pq q2 div
      have hR := ih q lt (closed _ hp _ pq q2 q257 div) (lt.trans_le bound).le
      have notsmall : q∉r.owned := fun h => owned _ hp bad q h div
      simp [basis,hR,notsmall]
    let b := (p+1).factorization 2
    let c := (p+1).factorization 257
    have exact_shift : p+1=2^b*257^c*∏q∈X,q := grouped (by omega) props
      (fun q hq h2 hz=> by
        simp only [X,Finset.mem_filter,Nat.mem_primeFactors]
        constructor
        · intro hd; exact ⟨⟨hq,hd,by omega⟩,h2,hz⟩
        · exact fun h=>h.1.2.1)
      (fun q hq h => squarefree _ hp q (props q hq).1 (props q hq).2.1 (props q hq).2.2 (by simpa [pow_two] using h))
    have bpos : 1 ≤ b := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p+1≠0)).mp (by
      obtain ⟨v,hv⟩ := (pr _ hp).1.odd_of_ne_two (pr _ hp).2
      exact ⟨v+1,by omega⟩)
    have capb : 2^b ≤ p+1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)
    have capc : 257^c ≤ p+1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)
    have bmax : b ≤ r.bmax := by
      by_contra! no
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) no
      omega
    have cmax : c ≤ r.cmax := by
      by_contra! no
      have h := Nat.pow_le_pow_right (by decide : 0 < 257) no
      omega
    exact bad (finite_census r cert inbasis (fun x hx=>(props _ hx).1.pos) bpos bmax cmax
      (pr _ hp).1 bound (floor p hp bad) (fun eq=>noz (eq ▸ hp)) exact_shift)

end JointOuterSound
end

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
section
/- Kernel certificates for the three finite ordinary-prime inventories. -/

/- Stop a dyadic row once every remaining source is beyond the cutoff. -/
namespace JointOuterLocalFast
open JointOuterSound

def row (r : Data) (x : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => if r.T+1 < x then true else good r (x-1) && row r (2*x) i

def fast (r : Data) : Bool :=
  (smallProducts ((r.T+1)/2) (basis r)).all fun d =>
    (List.range (r.cmax+1)).all fun j => row r (2*257^j*d) r.bmax

private theorem outside {r : Data} {x : ℕ} (h : r.T+1 < x) : good r (x-1)=true := by
  have gt : Nat.blt r.T (x-1)=true := Nat.blt_eq.mpr (by omega)
  simp only [good,gt,Bool.true_or]

theorem row_ok {r : Data} {n i x : ℕ} (h : row r x n=true) (hi : i < n) :
    good r (2^i*x-1)=true := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    by_cases large : r.T+1 < x
    · have mul : x ≤ 2^i*x := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
      exact outside (large.trans_le mul)
    · rw [row,if_neg large,Bool.and_eq_true] at h
      cases i with
      | zero => simpa using h.1
      | succ i =>
        have child := ih h.2 (by omega : i < n)
        simpa only [pow_succ,Nat.mul_assoc] using child

theorem certified_of_fast {r : Data} (h : fast r=true) : certified r=true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨b,hb,jj⟩ := List.mem_flatMap.mp hc
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp jj
  have allj := List.all_eq_true.mp h d hd
  have rowj := List.all_eq_true.mp allj j hj
  have done := row_ok rowj (List.mem_range.mp hb)
  simpa only [pow_succ,Nat.mul_assoc] using done

end JointOuterLocalFast

/- Enumerate each admissible squarefree subproduct along its own decreasing
quotient bound. Sorted labels permit an immediate return upon crossing it. -/
namespace JointOuterLocalSorted
open JointOuterSound JointOuterLocalFast

def enumerate : List ℕ → ℕ → List ℕ
  | [],_ => [1]
  | p::ps,C => if C < p then [1] else
    enumerate ps C ++ (enumerate ps (C/p)).map (p*·)

private theorem minimum {B k : ℕ} (hk : 0 < k) {L : List ℕ} (bound : ∀q∈L,k ≤ q)
    {d : ℕ} (mem : d∈smallProducts B L) : d=1 ∨ k ≤ d := by
  induction L generalizing d with
  | nil => exact Or.inl (by simpa [smallProducts] using mem)
  | cons p ps ih =>
    have rest := fun q hq => bound q (List.mem_cons_of_mem p hq)
    rcases List.mem_append.mp mem with tail|inc
    · exact ih rest tail
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_filter.mp inc).1
      have pos : 0 < v := by rcases ih rest hv with h|h <;> omega
      exact Or.inr ((bound p List.mem_cons_self).trans (Nat.le_mul_of_pos_right p pos))

private theorem bounded {B : ℕ} (hB : 0 < B) {L : List ℕ} {d : ℕ}
    (mem : d∈smallProducts B L) : d ≤ B := by
  induction L with
  | nil => have : d=1 := by simpa [smallProducts] using mem
           omega
  | cons _ _ ih =>
    rcases List.mem_append.mp mem with tail|inc
    · exact ih tail
    · exact of_decide_eq_true (List.mem_filter.mp inc).2

theorem covers {L : List ℕ} (order : L.Pairwise (·≤·)) (pos : ∀p∈L,0 < p)
    {B C d : ℕ} (mem : d∈smallProducts B L) (cap : d ≤ C) : d∈enumerate L C := by
  induction L generalizing d C with
  | nil => simpa [smallProducts,enumerate] using mem
  | cons p ps ih =>
    have pp := pos p List.mem_cons_self
    obtain ⟨after,tail⟩ := List.pairwise_cons.mp order
    have pos' := fun q hq => pos q (List.mem_cons_of_mem p hq)
    by_cases large : C < p
    · have floor (q : ℕ) (hq : q∈p::ps) : p ≤ q := by
        rcases List.mem_cons.mp hq with rfl|h
        · exact le_rfl
        · exact after q h
      have low := minimum pp floor mem
      simp [enumerate,large,show d=1 by omega]
    · rw [enumerate,if_neg large]
      rcases List.mem_append.mp mem with old|inc
      · exact List.mem_append_left _ (ih tail pos' old cap)
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_filter.mp inc).1
        have small : v ≤ C/p := (Nat.le_div_iff_mul_le pp).mpr (by simpa [Nat.mul_comm] using cap)
        exact List.mem_append_right _ (List.mem_map.mpr ⟨v,ih tail pos' hv small,rfl⟩)

def check (r : Data) : Bool :=
  (enumerate (basis r) ((r.T+1)/2)).all fun d =>
    (List.range (r.cmax+1)).all fun j => row r (2*257^j*d) r.bmax

theorem cert {r : Data} (chain : (0::basis r).IsChain (·<·))
    (big : 0 < (r.T+1)/2) (ok : check r=true) : certified r=true := by
  apply certified_of_fast
  apply List.all_eq_true.mpr
  intro d hd
  have ord := List.pairwise_cons.mp (List.isChain_iff_pairwise.mp chain)
  have covered := covers (ord.2.imp (fun h=>Nat.le_of_lt h)) ord.1 hd (bounded big hd)
  exact List.all_eq_true.mp ok d covered

end JointOuterLocalSorted



/- Concrete outer inventory for the 3967 anchor. -/



/- Concrete outer inventory for the 4111 anchor. -/



/- Concrete outer inventory for the 1783 anchor. -/
namespace JointOuterData1783
open JointOuterSound
private abbrev n := JointOuterSound.Tree.node
private abbrev e := JointOuterSound.Tree.empty

private def allow1 : JointOuterSound.Tree := (n (n (n (n (n (n e 3 1 e) 5 1 e) 7 1 (n e 19 1 e)) 31 1 (n (n (n e 223 1 e) 991 1 e) 1783 1 (n e 4111 1 e))) 7927 1 (n (n (n (n e 8191 1 e) 8221 1 e) 16381 1 (n e 16447 1 e)) 19531 1 (n (n (n e 32887 1 e) 37657 1 e) 131071 1 (n e 156217 1 e)))) 228223 1 (n (n (n (n (n e 262111 1 e) 263071 1 e) 263167 1 (n e 312397 1 e)) 524221 1 (n (n (n e 524287 1 e) 528391 1 e) 622477 1 (n e 1048447 1 e))) 1048573 1 (n (n (n (n e 1052287 1 e) 1244953 1 e) 2029567 1 (n e 2096893 1 e)) 2104567 1 (n (n e 2113567 1 e) 2499943 1 (n e 2499967 1 e)))))
private def allow2 : JointOuterSound.Tree := (n (n (n (n (n (n e 2968711 1 e) 4074991 1 e) 4194271 1 (n e 4209151 1 e)) 4226107 1 (n (n (n e 4980127 1 e) 4998823 1 e) 4998943 1 (n e 4999933 1 e))) 8418271 1 (n (n (n (n e 8451187 1 e) 9640447 1 e) 9960217 1 (n e 9996703 1 e)) 9997951 1 (n (n (n e 11874847 1 e) 16294021 1 e) 16777183 1 (n e 16842751 1 e)))) 16904431 1 (n (n (n (n (n e 17345023 1 e) 19278463 1 e) 19999543 1 (n e 29212543 1 e)) 29326783 1 (n (n (n e 33548287 1 e) 33554167 1 e) 33673207 1 (n e 39845887 1 e))) 64946143 1 (n (n (n (n e 65176087 1 e) 67108351 1 e) 67346143 1 (n e 67593061 1 e)) 79682047 1 (n (n e 80311471 1 e) 129860113 1 (n e 130368031 1 e)))))
private def allow3 : JointOuterSound.Tree := (n allow1 2509861 1 allow2)
private def allow4 : JointOuterSound.Tree := (n (n (n (n (n (n e 134742007 1 e) 154841767 1 e) 159353983 1 (n e 159354367 1 e)) 159363487 1 (n (n (n e 159363943 1 e) 160583881 1 e) 160631167 1 (n e 234600007 1 e))) 268353541 1 (n (n (n (n e 269484013 1 e) 278590183 1 e) 309615853 1 (n e 309699391 1 e)) 319895551 1 (n (n (n e 319953691 1 e) 319992703 1 e) 321128701 1 (n e 321167761 1 e)))) 321184207 1 (n (n (n (n (n e 321261727 1 e) 381479491 1 e) 452282911 1 (n e 521390497 1 e)) 523636471 1 (n (n (n e 536866807 1 e) 538754833 1 e) 538770943 1 (n e 540744487 1 e))) 543054877 1 (n (n (n (n e 619156393 1 e) 619172797 1 e) 619398781 1 (n e 637453951 1 e)) 637532953 1 (n (n e 639788671 1 e) 639985663 1 (n e 642257401 1 e)))))
private def allow5 : JointOuterSound.Tree := (n (n (n (n (n (n e 659110873 1 e) 756931423 1 e) 759749503 1 (n e 1043197951 1 e)) 1073733343 1 (n (n (n e 1077538303 1 e) 1077542911 1 e) 1082142703 1 (n e 1085977657 1 e))) 1114007701 1 (n (n (n (n e 1238797561 1 e) 1274910943 1 e) 1275065983 1 (n e 1279698943 1 e)) 1279729663 1 (n (n (n e 1279811683 1 e) 1284268177 1 e) 1284514801 1 (n e 1284576463 1 e)))) 1285046911 1 (n (n (n (n (n e 1519688551 1 e) 1876229503 1 e) 2077761823 1 (n e 2086395391 1 e)) 2086395901 1 (n (n (n e 2147205121 1 e) 2147477503 1 e) 2147483647 1 (n e 2155606003 1 e))) 2163635743 1 (n (n (n (n e 2164293631 1 e) 2476664317 1 e) 2476992607 1 (n e 2477594527 1 e)) 2549823103 1 (n (n e 2550117337 1 e) 2559146893 1 (n e 2559941623 1 e)))))
private def allow6 : JointOuterSound.Tree := (n allow4 642290287 1 allow5)
private def allow7 : JointOuterSound.Tree := (n allow3 134725567 1 allow6)
private def allow8 : JointOuterSound.Tree := (n (n (n (n (n (n e 2569941403 1 e) 3039961087 1 e) 3051093757 1 (n e 3255372871 1 e)) 3618247441 1 (n (n (n e 3618263287 1 e) 4171251793 1 e) 4171269631 1 (n e 4172249617 1 e))) 4172790781 1 (n (n (n (n e 4172791801 1 e) 4293656671 1 e) 4294148101 1 (n e 4309629061 1 e)) 4310169727 1 (n (n (n e 4310171647 1 e) 4310663047 1 e) 4310687713 1 (n e 4310955007 1 e)))) 4311201793 1 (n (n (n (n (n e 4311744511 1 e) 4326991807 1 e) 4326991813 1 (n e 4327139911 1 e)) 4327534591 1 (n (n (n e 4328587261 1 e) 4456587103 1 e) 4457442943 1 (n e 4935778303 1 e))) 4952742037 1 (n (n (n (n e 4953985213 1 e) 5099339743 1 e) 5099621887 1 (n e 5117391637 1 e)) 5118327463 1 (n (n e 5119259071 1 e) 5119552051 1 (n e 5136431473 1 e)))))
private def allow9 : JointOuterSound.Tree := (n (n (n (n (n (n e 5138790043 1 e) 5138947327 1 e) 5672349223 1 (n e 6055829833 1 e)) 7507167361 1 (n (n (n e 7507656703 1 e) 8312046097 1 e) 8345581561 1 (n e 8345583607 1 e))) 8587313311 1 (n (n (n (n e 8588877823 1 e) 8620310527 1 e) 8620331233 1 (n e 8621391871 1 e)) 8621910013 1 (n (n (n e 8655068671 1 e) 8688878047 1 e) 9868750357 1 (n e 9910378111 1 e)))) 10197418213 1 (n (n (n (n (n e 10198679551 1 e) 10200467071 1 e) 10205649511 1 (n e 10236657631 1 e)) 10239104101 1 (n (n (n e 10240315087 1 e) 10276611703 1 e) 10277892223 1 (n e 10279243423 1 e))) 10279864303 1 (n (n (n (n e 10280375263 1 e) 10545773983 1 e) 11767974367 1 (n e 12159722713 1 e)) 14473053151 1 (n (n e 14956845271 1 e) 16624123903 1 (n e 16688998471 1 e)))))
private def allow10 : JointOuterSound.Tree := (n allow8 5138684191 1 allow9)
private def allow11 : JointOuterSound.Tree := (n (n (n (n (n (n e 17239102303 1 e) 17308028911 1 e) 17309085943 1 (n e 17314216957 1 e)) 17314316287 1 (n (n (n e 17377755067 1 e) 17377756063 1 e) 17377756093 1 (n e 17759068693 1 e))) 17829761077 1 (n (n (n (n e 19737484861 1 e) 19740627853 1 e) 19743486871 1 (n e 19815938881 1 e)) 19897167187 1 (n (n (n e 19897657543 1 e) 20393591473 1 e) 20398575103 1 (n e 20401055743 1 e)))) 20411299021 1 (n (n (n (n (n e 20473175143 1 e) 20475758437 1 e) 20478208207 1 (n e 20479698793 1 e)) 20480630173 1 (n (n (n e 20550658783 1 e) 20553914581 1 e) 23531279143 1 (n e 28870481113 1 e))) 29913547903 1 (n (n (n (n e 33252180487 1 e) 33370014343 1 e) 33370030207 1 (n e 33370125343 1 e)) 33370140613 1 (n (n e 33382332481 1 e) 33382334431 1 (n e 33512734207 1 e)))))
private def allow12 : JointOuterSound.Tree := (n (n (n (n (n (n e 34475026693 1 e) 34477164031 1 e) 34616057821 1 (n e 34617119287 1 e)) 34620274687 1 (n (n (n e 34755512191 1 e) 35522453503 1 e) 35648242897 1 (n e 35659186951 1 e))) 39482304151 1 (n (n (n (n e 39486973741 1 e) 39626629087 1 e) 39626910871 1 (n e 39631881727 1 e)) 39639468823 1 (n (n e 39640469503 1 e) 39641371543 1 (n e 40797052927 1 e)))) 40946455513 1 (n (n (n (n (n e 40946591743 1 e) 40951483981 1 e) 40951516873 1 (n e 40954072447 1 e)) 40954459393 1 (n (n (n e 40956338287 1 e) 40959064063 1 e) 41096581663 1 (n e 41100067831 1 e))) 41104457413 1 (n (n (n (n e 41106402643 1 e) 41106578431 1 e) 41282190643 1 (n e 47061308551 1 e)) 48452507353 1 (n (n e 48630471271 1 e) 48639377407 1 (n e 48811546261 1 e)))))
private def allow13 : JointOuterSound.Tree := (n allow11 34474928407 1 allow12)
private def allow14 : JointOuterSound.Tree := (n allow10 17238565633 1 allow13)
private def allow15 : JointOuterSound.Tree := (n allow7 2568528133 1 allow14)
private def allow16 : JointOuterSound.Tree := (n (n (n (n (n (n e 58125671623 1 e) 59820020863 1 e) 59820192031 1 (n e 60044558407 1 e)) 60281190247 1 (n (n (n e 66496305367 1 e) 66496385407 1 e) 66740028703 1 (n e 66740052487 1 e))) 66764652511 1 (n (n (n (n e 67017014143 1 e) 67025436703 1 e) 67025468287 1 (n e 68718952447 1 e)) 68962203781 1 (n (n (n e 68975297023 1 e) 68979490303 1 e) 68987123713 1 (n e 69227922943 1 e)))) 69485651293 1 (n (n (n (n (n e 69511024381 1 e) 71296653397 1 e) 71296721113 1 (n e 71318373901 1 e)) 78964588543 1 (n (n (n e 78964608301 1 e) 78973947487 1 e) 78974511103 1 (n e 79253258173 1 e))) 79253821741 1 (n (n (n (n e 79278984703 1 e) 81584145637 1 e) 81589433983 1 (n e 81589436407 1 e)) 81594105727 1 (n (n e 81604145113 1 e) 81883002463 1 (n e 81885538621 1 e)))))
private def allow17 : JointOuterSound.Tree := (n (n (n (n (n (n e 81918164863 1 e) 81923145727 1 e) 82203153121 1 (n e 82208596153 1 e)) 82233118567 1 (n (n (n e 82238947327 1 e) 82243125247 1 e) 82559367733 1 (n e 84366191743 1 e))) 84664585351 1 (n (n (n (n e 94122617101 1 e) 94516345537 1 e) 96893000551 1 (n e 96893277343 1 e)) 96905197183 1 (n (n (n e 97259454463 1 e) 97265687983 1 e) 97277781703 1 (n e 97623125407 1 e)))) 104171928337 1 (n (n (n (n (n e 119640327007 1 e) 120089116813 1 e) 120089643007 1 (n e 120115203583 1 e)) 120584404111 1 (n (n (n e 123704169097 1 e) 129179004433 1 e) 132975995743 1 (n e 133009506823 1 e))) 133529337631 1 (n (n (n (n e 133529337727 1 e) 134001432463 1 e) 134018328967 1 (n e 137396489311 1 e)) 137412739231 1 (n (n e 137422045183 1 e) 137437872127 1 (n e 137494005247 1 e)))))
private def allow18 : JointOuterSound.Tree := (n allow16 81893261311 1 allow17)
private def allow19 : JointOuterSound.Tree := (n (n (n (n (n (n e 137511336007 1 e) 137924900863 1 e) 137924902783 1 (n e 137950067743 1 e)) 137950556143 1 (n (n (n e 137975824351 1 e) 138426381823 1 e) 138430459423 1 (n e 138468477151 1 e))) 139055800063 1 (n (n (n (n e 142073091583 1 e) 142592985727 1 e) 152839646737 1 (n e 152839654663 1 e)) 153451973743 1 (n (n (n e 157899878887 1 e) 157909280317 1 e) 157909898623 1 (n e 157925625343 1 e)))) 157929216607 1 (n (n (n (n (n e 157929787423 1 e) 157947857317 1 e) 157947894967 1 (n e 157949100031 1 e)) 158488252543 1 (n (n (n e 158502711391 1 e) 158508208357 1 e) 158508236287 1 (n e 158566087807 1 e))) 163158920773 1 (n (n (n (n e 163188211453 1 e) 163208290303 1 e) 163771077241 1 (n e 163776451711 1 e)) 163785273031 1 (n (n e 163786433281 1 e) 163815894523 1 (n e 163825665631 1 e)))))
private def allow20 : JointOuterSound.Tree := (n (n (n (n (n (n e 163826133403 1 e) 163845668863 1 e) 163846291417 1 (n e 164400271327 1 e)) 164417894527 1 (n (n (n e 164425688893 1 e) 164425787263 1 e) 164445261823 1 (n e 164456197687 1 e))) 165773875237 1 (n (n (n (n e 169381138021 1 e) 181492279711 1 e) 187506256801 1 (n e 188245234201 1 e)) 188251438093 1 (n (n e 188280707101 1 e) 188292230143 1 (n e 188297229271 1 e)))) 189032691073 1 (n (n (n (n (n e 193774444543 1 e) 194482979017 1 e) 194521416343 1 (n e 194531844127 1 e)) 194542958443 1 (n (n (n e 195207513463 1 e) 195246250813 1 e) 195279978931 1 (n e 223541215621 1 e))) 231568850431 1 (n (n (n (n e 231939453007 1 e) 231939511603 1 e) 232417926241 1 (n e 232501724803 1 e)) 232502735623 1 (n (n e 233410957393 1 e) 239308704001 1 (n e 240156345937 1 e)))))
private def allow21 : JointOuterSound.Tree := (n allow19 163825668133 1 allow20)
private def allow22 : JointOuterSound.Tree := (n allow18 137510747743 1 allow21)
private def allow23 : JointOuterSound.Tree := (n (n (n (n (n (n e 241110158221 1 e) 265953511423 1 e) 265985982463 1 (n e 266951934463 1 e)) 266960052223 1 (n (n (n e 266961002743 1 e) 267023975551 1 e) 267026010247 1 (n e 267058675327 1 e))) 268002801511 1 (n (n (n (n e 268002849073 1 e) 274810540063 1 e) 274825478461 1 (n e 274842255487 1 e)) 274842779647 1 (n (n (n e 274842779713 1 e) 274986805591 1 e) 275022672013 1 (n e 275800213543 1 e)))) 275814685381 1 (n (n (n (n (n e 275817312247 1 e) 275834015713 1 e) 275882435071 1 (n e 275951648701 1 e)) 276062182411 1 (n (n (n e 276928388641 1 e) 276936954367 1 e) 277027471327 1 (n e 277029565363 1 e))) 277942666831 1 (n (n (n (n e 278010280447 1 e) 278043571327 1 e) 278044081087 1 (n e 278044097503 1 e)) 279197577271 1 (n (n e 284145912151 1 e) 284180060167 1 (n e 285218499127 1 e)))))
private def allow24 : JointOuterSound.Tree := (n (n (n (n (n (n e 305640752401 1 e) 306896382193 1 e) 306903872173 1 (n e 315818592343 1 e)) 315831970303 1 (n (n (n e 315840355393 1 e) 315857450497 1 e) 315859638271 1 (n e 316975300183 1 e))) 317055022111 1 (n (n (n (n e 317112769663 1 e) 317122551007 1 e) 317132176951 1 (n e 317132177407 1 e)) 318351618763 1 (n (n (n e 318370972993 1 e) 318370974367 1 e) 326376734833 1 (n e 326377201663 1 e)))) 327552870661 1 (n (n (n (n (n e 327562873543 1 e) 327572108053 1 e) 327572733343 1 (n e 327573044191 1 e)) 327631791103 1 (n (n (n e 327633931231 1 e) 327635806207 1 e) 327651331261 1 (n e 327651331327 1 e))) 327651336343 1 (n (n (n (n e 327670160023 1 e) 327692561023 1 e) 328731417031 1 (n e 328761604447 1 e)) 328810540543 1 (n (n e 328851377863 1 e) 328851574783 1 (n e 328892609497 1 e)))))
private def allow25 : JointOuterSound.Tree := (n allow23 286333888507 1 allow24)
private def allow26 : JointOuterSound.Tree := (n (n (n (n (n (n e 330240147871 1 e) 338698384021 1 e) 375049560967 1 (n e 375129073663 1 e)) 376447086943 1 (n (n (n e 376527680383 1 e) 376575052927 1 e) 376594368217 1 (n e 376594458847 1 e))) 387501892093 1 (n (n (n (n e 387549822937 1 e) 387620035423 1 e) 387620058823 1 (n e 389040269311 1 e)) 389067519871 1 (n (n (n e 390413777191 1 e) 390539961961 1 e) 390539998591 1 (n e 390559957861 1 e)))) 390654259993 1 (n (n (n (n (n e 416687727487 1 e) 418315414051 1 e) 464878266487 1 (n e 464977213873 1 e)) 478616951557 1 (n (n (n e 478619048671 1 e) 480458711167 1 e) 482366715007 1 (n e 516697983517 1 e))) 532252184377 1 (n (n (n (n e 533855166463 1 e) 533920229503 1 e) 534047951071 1 (n e 536135859487 1 e)) 549587529823 1 (n (n e 549686607871 1 e) 549976019623 1 (n e 550030794751 1 e)))))
private def allow27 : JointOuterSound.Tree := (n (n (n (n (n (n e 551634624493 1 e) 551751250207 1 e) 551767501183 1 (n e 551899621381 1 e)) 551902244863 1 (n (n (n e 551903264767 1 e) 552045067681 1 e) 553822968421 1 (n e 553856529403 1 e))) 553873908607 1 (n (n (n (n e 553991007223 1 e) 554054942653 1 e) 554057064433 1 (n e 554059169407 1 e)) 555868373737 1 (n (n e 555885210343 1 e) 555952828063 1 (n e 558396211327 1 e)))) 568253817037 1 (n (n (n (n (n e 568291553287 1 e) 568291820737 1 e) 568360120297 1 (n e 568360120333 1 e)) 568361713663 1 (n (n (n e 568361732167 1 e) 570373768903 1 e) 570425804287 1 (n e 572810741521 1 e))) 613583986453 1 (n (n (n (n e 634145541151 1 e) 634184351743 1 e) 634186929967 1 (n e 634264289023 1 e)) 634264317157 1 (n (n e 636506804203 1 e) 636509675407 1 (n e 636587062597 1 e)))))
private def allow28 : JointOuterSound.Tree := (n allow26 550045130071 1 allow27)
private def allow29 : JointOuterSound.Tree := (n allow25 328952499583 1 allow28)
private def allow30 : JointOuterSound.Tree := (n allow22 240244101631 1 allow29)
private def allow31 : JointOuterSound.Tree := (n allow15 48819999463 1 allow30)
private def allow32 : JointOuterSound.Tree := (n (n (n (n (n (n e 652674721393 1 e) 652713623893 1 e) 652715487103 1 (n e 652829872543 1 e)) 652830038527 1 (n (n (n e 655063394917 1 e) 655145934847 1 e) 655146074053 1 (n e 655146088447 1 e))) 655146090343 1 (n (n (n (n e 655262821783 1 e) 655265161063 1 e) 655302596863 1 (n e 655379989843 1 e)) 655385165671 1 (n (n (n e 657525313663 1 e) 657545150917 1 e) 657668769223 1 (n e 657670956703 1 e)))) 657671578111 1 (n (n (n (n (n e 657671579647 1 e) 657751580671 1 e) 657822489013 1 (n e 657831267151 1 e)) 657864686431 1 (n (n (n e 657871184407 1 e) 660240611311 1 e) 660320918671 1 (n e 660334520653 1 e))) 660512852953 1 (n (n (n (n e 660515050303 1 e) 674844610333 1 e) 726060625357 1 (n e 752816789623 1 e)) 753188917693 1 (n (n e 777839164681 1 e) 777913241761 1 (n e 778075635703 1 e)))))
private def allow33 : JointOuterSound.Tree := (n (n (n (n (n (n e 778227811993 1 e) 780925033753 1 e) 780984740191 1 (n e 781022489083 1 e)) 781119991423 1 (n (n (n e 781269997567 1 e) 781308521887 1 e) 923976727633 1 (n e 927526252573 1 e))) 929893667071 1 (n (n (n (n e 957118422277 1 e) 957120333823 1 e) 957233903113 1 (n e 957238097407 1 e)) 957238953247 1 (n (n (n e 960629277823 1 e) 960712934527 1 e) 960917389441 1 (n e 960921628663 1 e)))) 960921632767 1 (n (n (n (n (n e 960978225187 1 e) 964727833543 1 e) 964729202881 1 (n e 964733430013 1 e)) 1063883277343 1 (n (n (n e 1063943671873 1 e) 1063948255231 1 e) 1064070029311 1 (n e 1064076054583 1 e))) 1067844550111 1 (n (n (n (n e 1067845025791 1 e) 1067966770141 1 e) 1068169230367 1 (n e 1068234701311 1 e)) 1071978863887 1 (n (n e 1072011206047 1 e) 1072011459703 1 (n e 1072272226303 1 e)))))
private def allow34 : JointOuterSound.Tree := (n allow32 778134777631 1 allow33)
private def allow35 : JointOuterSound.Tree := (n (n (n (n (n (n e 1099374264577 1 e) 1099376361463 1 e) 1099494588481 1 (n e 1099500093463 1 e)) 1099503239167 1 (n (n (n e 1103201607733 1 e) 1103201902591 1 e) 1103260321873 1 (n e 1103265055231 1 e))) 1103538159487 1 (n (n (n (n e 1103671787527 1 e) 1103731065343 1 e) 1103798157247 1 (n e 1107545759743 1 e)) 1107709375483 1 (n (n (n e 1107709902847 1 e) 1107714112507 1 e) 1107848855551 1 (n e 1107978319873 1 e)))) 1108118273791 1 (n (n (n (n (n e 1111770420703 1 e) 1112176324351 1 e) 1112243231731 1 (n e 1112442173377 1 e)) 1136584667143 1 (n (n (n e 1136584732663 1 e) 1145335554031 1 e) 1263279179263 1 (n e 1263279188383 1 e))) 1263592177663 1 (n (n (n (n e 1267905954583 1 e) 1268021625361 1 e) 1268061284197 1 (n e 1268064763033 1 e)) 1268186537983 1 (n (n e 1268212097023 1 e) 1268291018887 1 (n e 1268303004511 1 e)))))
private def allow36 : JointOuterSound.Tree := (n (n (n (n (n (n e 1268528703487 1 e) 1268528709631 1 e) 1272856428433 1 (n e 1273140316333 1 e)) 1273174200511 1 (n (n (n e 1273258061233 1 e) 1273418700031 1 e) 1273483897471 1 (n e 1305268482943 1 e))) 1305346330207 1 (n (n (n (n e 1305417877303 1 e) 1305421023007 1 e) 1306323062221 1 (n e 1306323137407 1 e)) 1310048909797 1 (n (n e 1310051014333 1 e) 1310132216773 1 (n e 1310132233177 1 e)))) 1310277989983 1 (n (n (n (n (n e 1310291466247 1 e) 1310407969537 1 e) 1310537700673 1 (n e 1310608449823 1 e)) 1310767753423 1 (n (n (n e 1310767830523 1 e) 1315046417791 1 e) 1315090592383 1 (n e 1315201907527 1 e))) 1315326193927 1 (n (n (n (n e 1315329944023 1 e) 1315342811833 1 e) 1315406297983 1 (n e 1315450533247 1 e)) 1315525515607 1 (n (n e 1315743158143 1 e) 1315880488807 1 (n e 1320543286261 1 e)))))
private def allow37 : JointOuterSound.Tree := (n allow35 1268528397727 1 allow36)
private def allow38 : JointOuterSound.Tree := (n allow34 1099239014911 1 allow37)
private def allow39 : JointOuterSound.Tree := (n (n (n (n (n (n e 1320708937087 1 e) 1320709331197 1 e) 1320709385167 1 (n e 1320709463257 1 e)) 1321028221423 1 (n (n (n e 1321028224507 1 e) 1326190473511 1 e) 1355049036421 1 (n e 1355061841927 1 e))) 1452159812503 1 (n (n (n (n e 1506011355031 1 e) 1506246259327 1 e) 1506300211711 1 (n e 1555966828543 1 e)) 1556157641287 1 (n (n (n e 1556175080671 1 e) 1556444506783 1 e) 1556448202207 1 (n e 1556527893223 1 e)))) 1561659795313 1 (n (n (n (n (n e 1561665104863 1 e) 1561802265181 1 e) 1561949386741 1 (n e 1562112504703 1 e)) 1562239831447 1 (n (n (n e 1562524295503 1 e) 1568723244433 1 e) 1847957285857 1 (n e 1852783596031 1 e))) 1859513065951 1 (n (n (n (n e 1867287659143 1 e) 1914237757447 1 e) 1914239517703 1 (n e 1914245232127 1 e)) 1914467033761 1 (n (n e 1914469632007 1 e) 1921257182737 1 (n e 1921258498591 1 e)))))
private def allow40 : JointOuterSound.Tree := (n (n (n (n (n (n e 1928881265767 1 e) 1929232242193 1 e) 1929466860031 1 (n e 1979266638421 1 e)) 2059312333951 1 (n (n (n e 2127871054471 1 e) 2127887859703 1 e) 2128152109183 1 (n e 2128155213823 1 e))) 2129220771871 1 (n (n (n (n e 2135420095111 1 e) 2136453105727 1 e) 2136468353023 1 (n e 2143902205777 1 e)) 2144022412087 1 (n (n (n e 2144163022303 1 e) 2144228190463 1 e) 2144293263487 1 (n e 2198352215551 1 e)))) 2198478029821 1 (n (n (n (n (n e 2198746432261 1 e) 2199006445567 1 e) 2199894444127 1 (n e 2199904083967 1 e)) 2200113463501 1 (n (n (n e 2200171963903 1 e) 2206403805181 1 e) 2206536401023 1 (n e 2206672191487 1 e))) 2206739800063 1 (n (n (n (n e 2206782132481 1 e) 2206799495167 1 e) 2206807881727 1 (n e 2207058954367 1 e)) 2207065834627 1 (n (n e 2207076318973 1 e) 2207208898303 1 (n e 2207326897183 1 e)))))
private def allow41 : JointOuterSound.Tree := (n allow39 1928470790647 1 allow40)
private def allow42 : JointOuterSound.Tree := (n (n (n (n (n (n e 2207596314493 1 e) 2207606873083 1 e) 2208224774407 1 (n e 2214611388511 1 e)) 2214619083367 1 (n (n (n e 2214889422847 1 e) 2215157320153 1 e) 2215419542527 1 (n e 2215419805693 1 e))) 2215697579551 1 (n (n (n (n e 2215830874111 1 e) 2215952412613 1 e) 2216219242231 1 (n e 2223262478347 1 e)) 2224893721597 1 (n (n (n e 2224893852667 1 e) 2233041526237 1 e) 2273015268151 1 (n e 2273150832613 1 e)))) 2282199418117 1 (n (n (n (n (n e 2289850161373 1 e) 2290114038241 1 e) 2290406895991 1 (n e 2290407163441 1 e)) 2291241896287 1 (n (n (n e 2300193148243 1 e) 2350389373117 1 e) 2445369663487 1 (n e 2454400971271 1 e))) 2455230977383 1 (n (n (n (n e 2455231579903 1 e) 2455296177247 1 e) 2526404134417 1 (n e 2526847554943 1 e)) 2527166281957 1 (n (n e 2535801196567 1 e) 2535975994477 1 (n e 2536063460113 1 e)))))
private def allow43 : JointOuterSound.Tree := (n (n (n (n (n (n e 2536104261631 1 e) 2536114571953 1 e) 2536121090143 1 (n e 2536131673183 1 e)) 2536131935647 1 (n (n (n e 2536297886533 1 e) 2536422944311 1 e) 2536440430591 1 (n e 2537057419261 1 e))) 2545411380793 1 (n (n (n (n e 2545717255261 1 e) 2545896849373 1 e) 2545908193207 1 (n e 2545908333013 1 e)) 2545970790871 1 (n (n e 2546218009207 1 e) 2546218032991 1 (n e 2546348381491 1 e)))) 2546836775071 1 (n (n (n (n (n e 2546900165503 1 e) 2546967787471 1 e) 2556785983657 1 (n e 2610841423537 1 e)) 2610842045407 1 (n (n (n e 2610861965311 1 e) 2611013878663 1 e) 2612646274687 1 (n e 2620254453253 1 e))) 2620582932511 1 (n (n (n (n e 2620584361951 1 e) 2620740691171 1 e) 2620894974847 1 (n e 2620895630623 1 e)) 2620926451711 1 (n (n e 2621218149883 1 e) 2621398945663 1 (n e 2630404341247 1 e)))))
private def allow44 : JointOuterSound.Tree := (n allow42 2536064589823 1 allow43)
private def allow45 : JointOuterSound.Tree := (n allow41 2207333213191 1 allow44)
private def allow46 : JointOuterSound.Tree := (n allow38 1320641837341 1 allow45)
private def allow47 : JointOuterSound.Tree := (n (n (n (n (n (n e 2630685138541 1 e) 2630812598263 1 e) 2630819847727 1 (n e 2630821019647 1 e)) 2631050504881 1 (n (n (n e 2631061028863 1 e) 2631141023743 1 e) 2631292822303 1 (n e 2631443686561 1 e))) 2631449754727 1 (n (n (n (n e 2631459794143 1 e) 2631646314463 1 e) 2631776075623 1 (n e 2631780880723 1 e)) 2631781054687 1 (n (n (n e 2640438159157 1 e) 2640454749133 1 e) 2641097660143 1 (n e 2641283534887 1 e)))) 2641397019103 1 (n (n (n (n (n e 2641418926513 1 e) 2641765527073 1 e) 2641899762283 1 (n e 2642056451071 1 e)) 2642060398591 1 (n (n (n e 2710123683853 1 e) 2903953288021 1 e) 3000276326041 1 (n e 3000398897791 1 e))) 3000654364633 1 (n (n (n (n e 3012023009503 1 e) 3023769370003 1 e) 3100391112703 1 (n e 3100576017631 1 e)) 3100960283383 1 (n (n e 3111652967047 1 e) 3111943097503 1 (n e 3112314037621 1 e)))))
private def allow48 : JointOuterSound.Tree := (n (n (n (n (n (n e 3112504515583 1 e) 3112539896863 1 e) 3112888868863 1 (n e 3112920154111 1 e)) 3123310217527 1 (n (n (n e 3123320215423 1 e) 3123928138207 1 e) 3123938960767 1 (n e 3123939996031 1 e))) 3124195016311 1 (n (n (n (n e 3124288608373 1 e) 3124698518971 1 e) 3125048747263 1 (n e 3226074516151 1 e)) 3576659449837 1 (n (n (n e 3577333434937 1 e) 3682397492953 1 e) 3696140193751 1 (n e 3705101606911 1 e)))) 3705113143981 1 (n (n (n (n (n e 3719574668287 1 e) 3720027596863 1 e) 3828917354623 1 (n e 3828952389631 1 e)) 3842514372607 1 (n (n (n e 3843445505131 1 e) 3857762531551 1 e) 3858916811527 1 (n e 4255013761951 1 e))) 4255256213503 1 (n (n (n (n e 4271353756441 1 e) 4271360835583 1 e) 4272140091391 1 (n e 4272391694371 1 e)) 4288046843203 1 (n (n e 4288065115903 1 e) 4288065180667 1 (n e 4289629971427 1 e)))))
private def allow49 : JointOuterSound.Tree := (n allow47 3112342661503 1 allow48)
private def allow50 : JointOuterSound.Tree := (n (n (n (n (n (n e 4397207655391 1 e) 4399808156983 1 e) 4400226927001 1 (n e 4413344382973 1 e)) 4413475390591 1 (n (n (n e 4413581042047 1 e) 4413596893183 1 e) 4413614587903 1 (n e 4413615767551 1 e))) 4414149410311 1 (n (n (n (n e 4414417928191 1 e) 4414664321047 1 e) 4415217958903 1 (n e 4415383660717 1 e)) 4417552113223 1 (n (n (n e 4429761546367 1 e) 4446524956693 1 e) 4447487389087 1 (n e 4448299828507 1 e)))) 4448972926927 1 (n (n (n (n (n e 4449500263171 1 e) 4464997198693 1 e) 4465540125583 1 (n e 4546030536301 1 e)) 4546292992753 1 (n (n (n e 4546873892863 1 e) 4546885295377 1 e) 4562433148093 1 (n e 4562709584413 1 e))) 4562955097537 1 (n (n (n (n e 4562972808703 1 e) 4562975543263 1 e) 4564399749127 1 (n e 4581371528647 1 e)) 4581371541883 1 (n (n e 4582205523331 1 e) 4582207336723 1 (n e 4582483792573 1 e)))))
private def allow51 : JointOuterSound.Tree := (n (n (n (n (n (n e 4890252038431 1 e) 4891353813901 1 e) 4908649733461 1 (n e 4908802168453 1 e)) 4909972955863 1 (n (n (n e 5052828842317 1 e) 5053445567383 1 e) 5054332561933 1 (n e 5054332563913 1 e))) 5054361259273 1 (n (n (n (n e 5071607846911 1 e) 5071619261791 1 e) 5071644388417 1 (n e 5071817304373 1 e)) 5072262516823 1 (n (n e 5072286128593 1 e) 5072545817113 1 (n e 5072880353791 1 e)))) 5073235686751 1 (n (n (n (n (n e 5073803844247 1 e) 5073816343381 1 e) 5074114813951 1 (n e 5074114833511 1 e)) 5074114838521 1 (n (n (n e 5090838736933 1 e) 5092053228727 1 e) 5092054417777 1 (n e 5092054433623 1 e))) 5092354580017 1 (n (n (n (n e 5092436034271 1 e) 5093283419857 1 e) 5093293074943 1 (n e 5093365116583 1 e)) 5093674800127 1 (n (n e 5093935599463 1 e) 5220759417343 1 (n e 5221073145751 1 e)))))
private def allow52 : JointOuterSound.Tree := (n allow50 4890142312897 1 allow51)
private def allow53 : JointOuterSound.Tree := (n allow49 4396704431101 1 allow52)
private def allow54 : JointOuterSound.Tree := (n (n (n (n (n (n e 5222032426213 1 e) 5222037684223 1 e) 5222680100863 1 (n e 5224771898197 1 e)) 5224771928407 1 (n (n (n e 5225292248887 1 e) 5240209037311 1 e) 5240509012351 1 (n e 5240674471807 1 e))) 5241163733503 1 (n (n (n (n e 5241481362811 1 e) 5241481382341 1 e) 5241772703743 1 (n e 5241852903421 1 e)) 5242108657663 1 (n (n (n e 5242121255803 1 e) 5242165399423 1 e) 5242752559711 1 (n e 5242760200063 1 e)))) 5242762427911 1 (n (n (n (n (n e 5242769745943 1 e) 5260197510487 1 e) 5260327731583 1 (n e 5260730379781 1 e)) 5261308814077 1 (n (n (n e 5261370277081 1 e) 5261372653567 1 e) 5261622038527 1 (n e 5261961603103 1 e))) 5262010540543 1 (n (n (n (n e 5262012612607 1 e) 5262228382591 1 e) 5262579912103 1 (n e 5262650137207 1 e)) 5262899509453 1 (n (n e 5263239978943 1 e) 5263270523911 1 (n e 5263560015871 1 e)))))
private def allow55 : JointOuterSound.Tree := (n (n (n (n (n (n e 5280251554243 1 e) 5280910731493 1 e) 5281904812627 1 (n e 5282567382271 1 e)) 5282827855231 1 (n (n (n e 5284120402423 1 e) 5418550495153 1 e) 6001172558047 1 (n e 6001331922073 1 e))) 6002065178623 1 (n (n (n (n e 6002065650583 1 e) 6023147676967 1 e) 6024982627231 1 (n e 6025328469151 1 e)) 6200787206143 1 (n (n (n e 6201152035327 1 e) 6201920566783 1 e) 6222727690033 1 (n e 6223083820297 1 e)))) 6223455328543 1 (n (n (n (n (n e 6223860717223 1 e) 6224630565151 1 e) 6224690322943 1 (n e 6224985377041 1 e)) 6225840308221 1 (n (n (n e 6245900672383 1 e) 6247059096037 1 e) 6248199921511 1 (n e 6248446269697 1 e))) 6272285791021 1 (n (n (n (n e 6272727559621 1 e) 7126392412681 1 e) 7153318899751 1 (n e 7154666869873 1 e)) 7154926005631 1 (n (n e 7410203213311 1 e) 7410203230207 1 (n e 7420210020583 1 e)))))
private def allow56 : JointOuterSound.Tree := (n allow54 5280250930477 1 allow55)
private def allow57 : JointOuterSound.Tree := (n (n (n (n (n (n e 7436435622661 1 e) 7437340204927 1 e) 7439149336573 1 (n e 7656980928511 1 e)) 7656991883263 1 (n (n (n e 7657878071617 1 e) 7717401863167 1 e) 7917066822271 1 (n e 8267167736287 1 e))) 8510027521921 1 (n (n (n (n e 8511553568767 1 e) 8516034950047 1 e) 8542723673983 1 (n e 8542758176767 1 e)) 8542759682047 1 (n (n (n e 8542760206327 1 e) 8545875525631 1 e) 8545877608447 1 (n e 8545877614591 1 e)))) 8572963096897 1 (n (n (n (n (n e 8574044597023 1 e) 8576089648351 1 e) 8577173495551 1 (n e 8577173553121 1 e)) 8578196449741 1 (n (n (n e 8579257847791 1 e) 8609614578601 1 e) 8794949820703 1 (n e 8795010891703 1 e))) 8796067856383 1 (n (n (n (n e 8799100820647 1 e) 8799577776511 1 e) 8799577778911 1 (n e 8825577347863 1 e)) 8826112023583 1 (n (n e 8826946571647 1 e) 8827161829393 1 (n e 8827229437951 1 e)))))
private def allow58 : JointOuterSound.Tree := (n (n (n (n (n (n e 8828287912063 1 e) 8828305276927 1 e) 8828829598207 1 (n e 8829374758783 1 e)) 8830452758527 1 (n (n (n e 8830767321433 1 e) 8834651857951 1 e) 8858476186033 1 (n e 8859250550911 1 e))) 8859555717631 1 (n (n (n (n e 8861439493183 1 e) 8861687554723 1 e) 8861712908287 1 (n e 8864913030943 1 e)) 8864946190327 1 (n (n e 8864946716671 1 e) 8893354304137 1 (n e 8895788098303 1 e)))) 8896290798013 1 (n (n (n (n (n e 8897106776611 1 e) 8897945853847 1 e) 8928908287633 1 (n e 8931080259391 1 e)) 8932166104951 1 (n (n (n e 8934322472671 1 e) 9092643157063 1 e) 9093730752037 1 (n e 9125940008113 1 e))) 9126990146311 1 (n (n (n (n e 9127089862783 1 e) 9128711404177 1 e) 9129275335681 1 (n e 9161627583967 1 e)) 9162743085823 1 (n (n e 9164968269823 1 e) 9782637962353 1 (n e 9818239417351 1 e)))))
private def allow59 : JointOuterSound.Tree := (n allow57 8827967121031 1 allow58)
private def allow60 : JointOuterSound.Tree := (n allow56 7420639199377 1 allow59)
private def allow61 : JointOuterSound.Tree := (n allow53 5221364876173 1 allow60)
private def allow62 : JointOuterSound.Tree := (n allow46 2630676326911 1 allow61)
private def allow63 : JointOuterSound.Tree := (n allow31 636670639573 1 allow62)
private def factors1 : JointOuterSound.Tree := (n (n (n (n (n (n e 3565 5 e) 9727 71 (n e 14263 17 e)) 15853 83 (n (n e 15855 3 e) 16383 3 e)) 16441 41 (n (n (n e 28527 3 e) 32763 3 e) 32767 7 (n (n e 32883 3 e) 32893 7 e))) 38911 167 (n (n (n (n e 39061 11 e) 39063 3 e) 65527 7 (n (n e 65535 3 e) 65773 17 e)) 126831 3 (n (n (n e 131047 7 e) 132097 7 e) 150627 3 (n (n e 155647 317 e) 156247 7 e)))) 156255 3 (n (n (n (n (n e 262095 3 e) 271015 5 (n e 301263 3 e)) 312495 3 (n (n e 312511 17 e) 456445 5 e)) 456447 3 (n (n (n e 507327 3 e) 524191 19 e) 526303 17 (n (n e 542031 3 e) 622515 3 e))) 622591 17 (n (n (n (n e 624871 13 e) 624985 5 e) 1014783 3 (n (n e 1052283 3 e) 1084063 37 e)) 1825783 17 (n (n (n e 1825791 3 e) 1832923 17 e) 2104573 19 (n (n e 2489907 3 e) 3651567 3 e)))))
private def factors2 : JointOuterSound.Tree := (n (n (n (n (n (n e 4058623 1367 e) 4074477 3 (n e 4193767 41 e)) 4193787 3 (n (n e 4194295 5 e) 4194303 3 e)) 4210431 3 (n (n (n e 4980697 1747 e) 7303135 5 e) 8148955 5 (n (n e 8149981 7 e) 8387583 3 e))) 9959647 1747 (n (n (n (n e 9996697 17 e) 9997887 3 e) 10000383 3 (n (n e 14606335 5 e) 15711313 2677 e)) 16236535 5 (n (n (n e 16236543 3 e) 16299967 19 e) 16775071 1447 (n (n e 16775167 1531 e) 16777167 3 e)))) 16836541 1117 (n (n (n (n (n e 16907515 5 e) 16908535 5 (n e 19920507 3 e)) 19922905 5 (n (n e 19993405 5 e) 19995295 5 e)) 33550143 3 (n (n (n e 33676287 3 e) 33681391 1231 e) 38561791 179 (n (n e 39841023 3 e) 39986815 5 e))) 40001383 4591 (n (n (n (n e 58639303 1483 e) 58650001 241 e) 67108335 3 (n (n e 67346167 7 e) 67609495 5 e)) 79677183 3 (n (n (n e 79973887 7 e) 95374717 1031 e) 117307131 3 (n (n e 134193151 1381 e) 134284861 10211 e)))))
private def factors3 : JointOuterSound.Tree := (n factors1 3665847 3 factors2)
private def factors4 : JointOuterSound.Tree := (n (n (n (n (n (n e 134692351 313 e) 134709247 2749 (n e 134740987 6131 e)) 135235447 1489 (n (n e 149272347 3 e) 154227711 3 e)) 154247167 1973 (n (n (n e 154849657 3191 e) 159382297 9967 e) 159383095 5 (n (n e 160622943 3 e) 189997491 3 e))) 259752991 2153 (n (n (n (n e 260704351 1613 e) 268435455 3 e) 268576855 5 (n (n e 269385607 14843 e) 269385655 5 e)) 269484031 23 (n (n (n e 270396913 4127 e) 270536191 3257 e) 308494183 1607 (n (n e 309644473 14771 e) 318726367 6151 e)))) 319894297 2069 (n (n (n (n (n e 319934431 2383 e) 321245887 2417 (n e 469100167 14251 e)) 519474271 43 (n (n e 519504001 1949 e) 521598847 7 e)) 536707081 4507 (n (n (n e 536803327 5197 e) 538769343 3 e) 538963951 1499 (n (n e 540875517 3 e) 540876031 3527 e))) 557005633 1993 (n (n (n (n e 557208895 5 e) 616875697 3209 e) 619248151 9433 (n (n e 619367071 11467 e) 639868927 5657 e)) 639874621 13217 (n (n (n e 640022143 9013 e) 642335521 2011 e) 756979303 4721 (n (n e 1039007743 3343 e) 1039130887 5879 e)))))
private def factors5 : JointOuterSound.Tree := (n (n (n (n (n (n e 1042912543 17417 e) 1042944247 12637 (n e 1073545183 1483 e)) 1073733631 8941 (n (n e 1077538687 13633 e) 1077542623 3257 e)) 1081747951 23857 (n (n (n e 1086373437 3 e) 1110076671 3 e) 1114417753 1583 (n (n e 1238463415 5 e) 1238734135 5 e))) 1274907901 18289 (n (n (n (n e 1274912751 3 e) 1274912767 1567 e) 1279729407 3 (n (n e 1284416173 27947 e) 1284631993 10457 e)) 1284983551 8419 (n (n (n e 1465347943 30713 e) 1804976287 40099 e) 2077634991 3 (n (n e 2085888495 3 e) 2146828335 3 e)))) 2147090431 7247 (n (n (n (n (n e 2155069381 2347 e) 2155282431 3 e) 2155596751 7 (n (n e 2155741183 9403 e) 2155872255 3 e)) 2163504127 22381 (n (n (n e 2220153343 18049 e) 2477282623 8087 e) 2549825503 4801 (n (n e 2558852017 8209 e) 2559163807 9619 e))) 2559164407 1181 (n (n (n (n e 2559625423 5437 e) 2559967231 15959 e) 2569029601 6971 (n (n e 2569161151 3691 e) 2570093821 2851 e)) 2930695887 3 (n (n (n e 3039284383 2141 e) 3753600127 53593 e) 4155269983 2617 (n (n e 4155507793 1171 e) 4156047871 9371 e)))))
private def factors6 : JointOuterSound.Tree := (n factors4 1042780993 1021 factors5)
private def factors7 : JointOuterSound.Tree := (n factors3 134684581 1709 factors6)
private def factors8 : JointOuterSound.Tree := (n (n (n (n (n (n e 4188073027 1193 e) 4294436863 21407 (n e 4294443007 33601 e)) 4294967293 9241 (n (n e 4310145061 37201 e) 4311710587 33179 e)) 4325413381 6659 (n (n (n e 4328058871 7069 e) 4456030807 63367 e) 4457400151 44839 (n (n e 4935306847 4639 e) 4953251143 1483 e))) 4953360343 14543 (n (n (n (n e 4953985177 9643 e) 5098717297 8387 e) 5117981353 13007 (n (n e 5138305855 5 e) 5140177843 1453 e)) 6055451383 11689 (n (n (n e 6078754207 1213 e) 6079919743 37337 e) 6079920127 14143 (n (n e 6102460887 3 e) 6103981951 2239 e)))) 7477520437 15919 (n (n (n (n (n e 7505602687 11 e) 7507200223 1951 (n e 8310999733 13163 e)) 8313106303 57329 (n (n e 8343554047 2477 e) 8345579503 4513 e)) 8587313341 1597 (n (n (n e 8588869633 1447 e) 8594231167 8423 e) 8619258121 7669 (n (n e 8620306567 50503 e) 8655589351 3079 e))) 8657141623 13 (n (n (n (n e 8657174521 54151 e) 8657174527 84313 e) 8687804821 13567 (n (n e 8912061607 13297 e) 8914882321 1993 e)) 9552225247 6911 (n (n (n e 9871818751 8527 e) 9906727717 5381 e) 9906765223 2161 (n (n e 9907406071 43591 e) 9907667185 5 e)))))
private def factors9 : JointOuterSound.Tree := (n (n (n (n (n (n e 10200527863 10627 e) 10234766833 1543 (n e 10236618751 73877 e)) 10237589503 25633 (n (n e 10237902847 5147 e) 10239770607 3 e)) 10240392607 1019 (n (n (n e 10276118407 6163 e) 10277368351 1693 e) 10320024151 5749 (n (n e 12158240257 5399 e) 12159844351 2633 e))) 13021491487 100483 (n (n (n (n e 14496220657 2861 e) 14529588547 5531 e) 14955048007 23687 (n (n e 15009770263 20047 e) 16622094583 11549 e)) 16624076341 1223 (n (n (n e 16624096351 90931 e) 16626094207 9851 e) 16684495903 18341 (n (n e 16685003263 24251 e) 16688047231 4523 e)))) 16750253587 5119 (n (n (n (n (n e 16752292111 19391 e) 16756362991 1913 e) 17174626621 67867 (n (n e 17240621053 20963 e) 17243725573 99497 e)) 17243820031 98047 (n (n (n e 17301653527 5081 e) 17307967231 8243 e) 17308559647 4909 (n (n e 17309546257 4051 e) 17312235487 21031 e))) 17314348027 105337 (n (n (n (n e 17375642527 18541 e) 17381983231 8353 e) 17758052383 106321 (n (n e 17825802817 3109 e) 17830606543 1217 e)) 17830616917 39097 (n (n (n e 19106860543 6421 e) 19739498143 3347 e) 19813465345 5 (n (n e 19898178007 1433 e) 20398584823 18593 e)))))
private def factors10 : JointOuterSound.Tree := (n factors8 10200527263 2791 factors9)
private def factors11 : JointOuterSound.Tree := (n (n (n (n (n (n e 20473237471 1423 e) 20473315327 1949 (n e 20477036287 40759 e)) 20478286183 1459 (n (n e 20548225063 79493 e) 20552236927 41777 e)) 20553211087 1181 (n (n (n e 20555789311 1531 e) 20640009241 17957 e) 20641105087 53149 (n (n e 24223247743 11497 e) 24223250137 2153 e))) 24319445503 14929 (n (n (n (n e 24415927807 58369 e) 24415937383 1033 e) 25046213173 3631 (n (n e 28879620607 3779 e) 29062842943 91493 e)) 30019672063 148691 (n (n (n e 30022410751 32363 e) 30136932841 1213 e) 30147919687 6569 (n (n e 33244141621 1453 e) 33244189183 21179 e)))) 33248256127 2689 (n (n (n (n (n e 33365805217 2819 e) 33365947903 139537 (n e 33370156543 9109 e)) 33378259471 1109 (n (n e 33508491217 4261 e) 34353184807 89519 e)) 34355347455 3 (n (n (n e 34359670783 33773 e) 34477032487 2377 e) 34481242111 1009 (n (n e 34489696063 4759 e) 34603290613 15217 e))) 34616050627 1777 (n (n (n (n e 34620276727 3299 e) 34624338877 5557 e) 34624405447 7151 (n (n e 34628632573 1109 e) 34751152957 101489 e)) 34751268613 5939 (n (n (n e 34751280943 52363 e) 34763834365 5 e) 35518133821 1901 (n (n e 35522607103 1493 e) 35659529287 13009 e)))))
private def factors12 : JointOuterSound.Tree := (n (n (n (n (n (n e 39487254943 125101 e) 39641512447 131783 (n e 39795239773 2081 e)) 39796371871 1237 (n (n e 40794619903 1489 e) 40797169663 196927 e)) 40801867033 19259 (n (n (n e 40801868287 104347 e) 40801877407 15331 e) 40945367383 15073 (n (n e 40956412303 3803 e) 41096318623 116089 e))) 41096425477 69497 (n (n (n (n e 41096581087 49169 e) 41104473727 21599 e) 41111578615 5 (n (n e 41114049421 11701 e) 41119473151 1823 e)) 41279700313 2081 (n (n (n e 41282193727 136177 e) 45378793783 2341 e) 47056984903 15823 (n (n e 47074307431 9187 e) 48624123751 7 e)))) 48629717503 45869 (n (n (n (n (n e 48630033631 1217 e) 48811562551 8539 e) 57748164937 141871 (n (n e 57891959071 70139 e) 57899515903 2017 e)) 59827081543 79973 (n (n (n e 59827434577 142469 e) 60039329863 7177 e) 60061025407 65677 (n (n e 61852352017 15149 e) 64604907313 205487 e))) 66492704833 7283 (n (n (n (n e 66496368783 3 e) 66731642143 1289 e) 66731879953 35227 (n (n e 66740284381 9767 e) 67001014351 1117 e)) 67007130951 3 (n (n (n e 67025451967 30559 e) 68719345663 20897 e) 68954065951 2423 (n (n e 68960552977 31 e) 68962746367 10513 e)))))
private def factors13 : JointOuterSound.Tree := (n factors11 39480044671 157229 factors12)
private def factors14 : JointOuterSound.Tree := (n factors10 20398604287 2267 factors13)
private def factors15 : JointOuterSound.Tree := (n factors7 4187563653 3 factors14)
private def factors16 : JointOuterSound.Tree := (n (n (n (n (n (n e 69206614111 5881 e) 69231869023 14771 (n e 69232123903 6553 e)) 69240549367 11 (n (n e 69240549373 11483 e) 69248545657 3547 e)) 69256867831 1511 (n (n (n e 69257396191 96097 e) 71303211271 55051 e) 71304922951 34667 (n (n e 78954933457 6917 e) 78954948703 55439 e))) 78972452863 33773 (n (n (n (n e 78974541823 65951 e) 79251339841 14897 e) 79254123007 55889 (n (n e 79263256063 129443 e) 79283043967 4259 e)) 79283044237 213461 (n (n (n e 79588668751 11657 e) 81584440513 146563 e) 81588813937 230059 (n (n e 81594105855 3 e) 81878068903 13591 e)))) 81888028527 3 (n (n (n (n (n e 81888094303 64891 e) 81892388173 1481 (n e 81908482807 8837 e)) 81918326431 117833 (n (n e 82182903583 11 e) 82223137783 6529 e)) 82243002103 6481 (n (n (n e 82243119103 9283 e) 82540115347 1571 e) 82560036967 255137 (n (n e 82560154153 7753 e) 84350545561 4283 e))) 84366191863 19249 (n (n (n (n e 93762616183 188653 e) 93764955463 53881 e) 94111470631 13567 (n (n e 96887221663 29333 e) 96893277913 144719 e)) 97247581933 1741 (n (n (n e 97278746623 52177 e) 97603444297 5939 e) 97627811263 87553 (n (n e 97657773313 5483 e) 104579308177 258827 e)))))
private def factors17 : JointOuterSound.Tree := (n (n (n (n (n (n e 115783918111 1871 e) 116208440701 170003 (n e 120078656161 1663 e)) 120591507583 9349 (n (n e 128691372973 8867 e) 133076298241 53791 e)) 133475967487 15901 (n (n (n e 133480104973 4663 e) 133480120831 3889 e) 133480596511 46933 (n (n e 133480628191 1427 e) 133511987743 6679 e))) 133511987767 74699 (n (n (n (n e 133521219583 43541 e) 133529305087 154669 e) 137421651967 28627 (n (n e 137421914143 7817 e) 137907605761 73523 e)) 137908525063 1621 (n (n (n e 137958981631 1993 e) 137966350273 2011 e) 137975816191 10709 (n (n e 138497621791 36011 e) 139013563657 1109 e)))) 139022048761 2203 (n (n (n (n (n e 139047411583 146801 e) 142063796593 203969 (n e 142089352543 88873 e)) 153436692523 60773 (n (n e 157919798143 47699 e) 157927972183 7481 e)) 157928875861 4817 (n (n (n e 158487745183 28921 e) 158503359037 1097 e) 158508245977 93283 (n (n e 159177335521 6133 e) 163188600703 12437 e))) 163188600823 1913 (n (n (n (n e 163207473151 4759 e) 163208445823 1021 e) 163765380133 315967 (n (n e 163765887913 2039 e) 163771208791 87383 e)) 163786483711 368153 (n (n (n e 163805935927 55243 e) 163805976913 55721 e) 163806133093 3719 (n (n e 163816290271 6607 e) 163825353151 8263 e)))))
private def factors18 : JointOuterSound.Tree := (n factors16 111792787783 247943 factors17)
private def factors19 : JointOuterSound.Tree := (n (n (n (n (n (n e 163846279903 106261 e) 163846287343 18797 (n e 164406306241 30071 e)) 164415790687 95731 (n (n e 164417894911 1669 e) 164431283761 8053 e)) 164436316543 3533 (n (n (n e 164445689623 1303 e) 164446298047 18049 e) 164466171607 1933 (n (n e 164475690661 106949 e) 164486250493 98009 e))) 165060152827 115883 (n (n (n (n e 165128774911 27527 e) 169382831263 36479 e) 188287589887 2473 (n (n e 189027671353 5927 e) 193774910233 202127 e)) 194495163943 66377 (n (n (n e 194495873023 78787 e) 194496495007 77647 e) 194520134527 4019 (n (n e 194521885087 309457 e) 194533720873 2953 e)))) 194533743553 4507 (n (n (n (n (n e 195245508637 2957 e) 195246185047 31319 (n e 195269999257 55259 e)) 195274021633 95101 (n (n e 215549270473 7369 e) 232473416767 1423 e)) 232488607927 1559 (n (n (n e 240142609705 5 e) 240156324223 4153 e) 240185528545 5 (n (n e 240229355551 212897 e) 247408338193 15913 e))) 258403981357 55291 (n (n (n (n e 265985541631 10463 e) 266019405823 10859 e) 266927329567 2521 (n (n e 266960209951 13463 e) 266961256447 1723 e)) 266993727487 114749 (n (n (n e 267008755711 5441 e) 267009775807 2423 e) 267023975487 3 (n (n e 267042307591 2399 e) 267058675423 10957 e)))))
private def factors20 : JointOuterSound.Tree := (n (n (n (n (n (n e 274841993473 4507 e) 274877120383 1511 (n e 275014192351 1033 e)) 275022700543 68071 (n (n e 275848815127 71563 e) 275884539871 1013 e)) 275900793367 8563 (n (n (n e 275901120511 54941 e) 275950073857 40151 e) 275951648767 82549 (n (n e 276089676271 5147 e) 276827245663 223253 e))) 276827442967 49103 (n (n (n (n e 276877788493 1877 e) 276910507591 5867 e) 276962197471 1621 (n (n e 276962213887 166949 e) 277012742143 7723 e)) 277029056503 5531 (n (n (n e 277029568447 3109 e) 277942654501 140779 e) 278094296863 4177 (n (n e 284128838143 3181 e) 285185971453 1117 e)))) 285272359717 25793 (n (n (n (n (n e 285273481351 10613 e) 285273495607 1811 e) 285273609727 28607 (n (n e 286405372543 8663 e) 305717855263 5413 e)) 315800518783 109937 (n (n (n e 315898200061 162593 e) 316976203861 6899 e) 317015136343 2447 (n (n e 317016472573 1171 e) 317075751127 1069 e))) 317115750583 244157 (n (n (n (n e 317132099551 1093 e) 318238543681 1787 e) 318277252141 18133 (n (n e 318285022597 1367 e) 318330817183 10091 e)) 318370848127 30187 (n (n (n e 327513064831 1823 e) 327530135473 464767 e) 327542154487 504323 (n (n e 327562938463 56687 e) 327571649583 3 e)))))
private def factors21 : JointOuterSound.Tree := (n factors19 268004042143 4909 factors20)
private def factors22 : JointOuterSound.Tree := (n factors18 163836329983 22063 factors21)
private def factors23 : JointOuterSound.Tree := (n (n (n (n (n (n e 327572430673 1787 e) 327572866561 14557 (n e 327612135007 182957 e)) 327612266263 3049 (n (n e 327612882913 570781 e) 327612891097 1249 e)) 327632660863 82349 (n (n (n e 327635609623 7 e) 328771568263 335033 e) 328771601023 2447 (n (n e 328772653303 140593 e) 328835790847 4583 e))) 328851377407 7 (n (n (n (n e 328852314943 13037 e) 328852588543 250741 e) 328852627447 2557 (n (n e 328870527871 35801 e) 328872600193 3251 e)) 328892628991 31729 (n (n (n e 328912264327 11027 e) 328952498683 11299 e) 330135526453 27917 (n (n e 330177234271 1423 e) 330240768751 6869 e)))) 338658341407 404387 (n (n (n (n (n e 338690253541 3967 e) 375073284877 201961 (n e 376490468401 45247 e)) 376490468407 1409 (n (n e 376502838757 3079 e) 376561564831 91373 e)) 376575140713 420319 (n (n (n e 376583029321 5839 e) 378065382151 3851 e) 387549200383 481207 (n (n e 388968447943 373171 e) 389043737413 2969 e))) 390548043343 420479 (n (n (n (n e 390557418703 1873 e) 390559904473 6359 e) 390611093863 14221 (n (n e 392160175597 10333 e) 392160761527 1787 e)) 447182875351 19763 (n (n (n e 460214305183 4457 e) 463766094997 2731 e) 463766251063 1427 (n (n e 463878906013 2753 e) 464833762807 1487 e)))))
private def factors24 : JointOuterSound.Tree := (n (n (n (n (n (n e 531907026943 2617 e) 531970950271 196073 (n e 531973620223 2309 e)) 531973865503 15601 (n (n e 532039073791 1873 e) 533824716001 2857 e)) 533855023777 371071 (n (n (n e 534052151551 1447 e) 534117219967 1429 e) 535877762647 1483 (n (n e 536008147711 345907 e) 536073343471 4049 e))) 538230394843 1697 (n (n (n (n e 538297274467 98519 e) 549585957247 20849 e) 549588051967 1187 (n (n e 549618459007 7649 e) 549655150591 18719 e)) 549684363793 1109 (n (n (n e 549684510853 1451 e) 549751611391 18583 e) 551600820247 20773 (n (n e 551632519807 11273 e) 551634477073 300823 e)))) 551651273727 3 (n (n (n (n (n e 551668047871 28031 e) 551681792863 53569 e) 551701970431 6073 (n (n e 551801849887 18127 e) 551802208261 29959 e)) 551832768511 12073 (n (n (n e 551868164191 2777 e) 551899086847 1151 e) 551992583293 19213 (n (n e 553654770841 4817 e) 553854425857 2903 e))) 553856810047 7577 (n (n (n (n e 553856925151 93997 e) 553957718527 1783 e) 553987316821 122449 (n (n e 554023379071 26399 e) 554025451393 1213 e)) 554053894087 2003 (n (n (n e 554059169535 3 e) 554059169791 65537 e) 555750147541 21521 (n (n e 556019508607 21013 e) 556020297823 145969 e)))))
private def factors25 : JointOuterSound.Tree := (n factors23 482220316441 7937 factors24)
private def factors26 : JointOuterSound.Tree := (n (n (n (n (n (n e 568257672721 147773 e) 568289114143 1109 (n e 568360662367 15451 e)) 570371886367 123733 (n (n e 570371942911 95527 e) 570552694783 310129 e)) 570581909503 116989 (n (n (n e 572601723997 1117 e) 611358349141 3313 e) 631701597607 1987 (n (n e 634013436151 1747 e) 634026065383 1301 e))) 634030573951 166219 (n (n (n (n e 634032982081 441281 e) 634073988607 5557 e) 634090699903 3229 (n (n e 634090760977 11321 e) 634110107263 3109 e)) 634151629087 552179 (n (n (n e 634231877623 110771 e) 634264354813 13001 e) 636554502301 405323 (n (n e 636660429463 1319 e) 636741949951 1049 e)))) 652715491327 35111 (n (n (n (n (n e 652752846847 3677 e) 655065494053 64849 (n e 655085756503 2459 e)) 655101482263 134867 (n (n e 655104228223 1373 e) 655105806847 18947 e)) 655123312957 1993 (n (n (n e 655140667561 105253 e) 655143279103 1571 e) 655146088381 18127 (n (n e 655220338231 1361 e) 655224269983 14327 e))) 655231612927 32191 (n (n (n (n e 655264696741 3331 e) 655265161087 13931 e) 655269112447 99679 (n (n e 655271350303 10391 e) 655305162751 32051 e)) 655346349313 104707 (n (n (n e 655346455207 6701 e) 655385126911 688403 e) 657463162903 108439 (n (n e 657538286077 664511 e) 657662768023 234239 e)))))
private def factors27 : JointOuterSound.Tree := (n (n (n (n (n (n e 657702754663 160933 e) 657725135047 2153 (n e 657765125503 5171 e)) 657785192191 6343 (n (n e 657824790751 47297 e) 657945264127 6151 e)) 660515358703 1483 (n (n (n e 677396903551 78479 e) 677565977443 30971 e) 726060700543 802129 (n (n e 750143858413 296243 e) 750166490263 6257 e))) 752905952671 1621 (n (n (n (n e 752911758463 136751 e) 752962861471 28559 e) 752980936831 4657 (n (n e 753005677477 362863 e) 753055059541 1091 e)) 753122828407 9859 (n (n (n e 778135039741 23741 e) 778228554133 10859 e) 780901288807 17443 (n (n e 781022489503 467749 e) 781048754077 1511 e)))) 781079997031 166457 (n (n (n (n (n e 781114993663 72073 e) 781214315137 592993 e) 781269687103 294529 (n (n e 784361680831 51263 e) 960570438823 919427 e)) 960745682761 36527 (n (n (n e 960857252203 2251 e) 960976406527 2731 e) 968266847473 44537 (n (n e 993452592577 107197 e) 1033395965053 1451 e))) 1063753440487 33037 (n (n (n (n e 1063807965943 684109 e) 1063809995263 1087 e) 1063882784863 3739 (n (n e 1063935796753 41543 e) 1067579997193 1663 e)) 1067840459263 4673 (n (n (n e 1068095902207 5387 e) 1068226290721 1709 e) 1068230117377 153443 (n (n e 1068234639391 12829 e) 1068234701047 1453 e)))))
private def factors28 : JointOuterSound.Tree := (n factors26 657664642981 25939 factors27)
private def factors29 : JointOuterSound.Tree := (n factors25 556020428797 7433 factors28)
private def factors30 : JointOuterSound.Tree := (n factors22 327571963903 6257 factors29)
private def factors31 : JointOuterSound.Tree := (n factors15 68975278071 3 factors30)
private def factors32 : JointOuterSound.Tree := (n (n (n (n (n (n e 1071755573233 1019 e) 1071946283917 171293 (n e 1072012220431 4943 e)) 1072048913197 40289 (n (n e 1072276585537 6229 e) 1072406966263 1301 e)) 1099171914487 4663 (n (n (n e 1099176108031 49451 e) 1099235869573 4673 e) 1099301619253 577007 (n (n e 1099301914111 19427 e) 1099369006081 1171 e))) 1099371118591 1423 (n (n (n (n e 1103399616511 308383 e) 1103400785023 61613 e) 1103401771543 68227 (n (n e 1103402891263 2129 e) 1103403450367 302399 e)) 1103501448031 742757 (n (n (n e 1103603173471 1847 e) 1103604481663 1026457 e) 1103604482047 6217 (n (n e 1103793979423 31391 e) 1103799242761 1049599 e)))) 1103806595071 1511 (n (n (n (n (n e 1103981632681 145391 e) 1107301090513 1277 (n e 1107443675383 3299 e)) 1107705167377 4457 (n (n e 1107713357983 446387 e) 1107714047767 3023 e)) 1107747817213 31531 (n (n (n e 1107810960511 7109 e) 1107848078383 147743 e) 1107976730527 1021 (n (n e 1107983071231 19501 e) 1111365108961 61987 e))) 1111766457667 2909 (n (n (n (n e 1111770552223 14723 e) 1111973380711 19979 e) 1136579752543 47417 (n (n e 1136583106573 1291 e) 1136720240671 1753 e)) 1136723464333 28309 (n (n (n e 1140851380351 10939 e) 1140873996511 616789 e) 1140886298623 2333 (n (n e 1141093978897 28307 e) 1141163751253 1123 e)))))
private def factors33 : JointOuterSound.Tree := (n (n (n (n (n (n e 1222563009607 2399 e) 1263199031167 410489 (n e 1263279173137 8423 e)) 1263358377223 317323 (n (n e 1263431006743 56431 e) 1263433416703 84059 e)) 1263437340103 76423 (n (n (n e 1268291082301 1327 e) 1268373859933 1627 e) 1268451454471 16787 (n (n e 1268463138463 2707 e) 1268463256063 6959 e))) 1268494948813 339331 (n (n (n (n e 1272954174727 1979 e) 1273019272687 2927 e) 1273483587391 183959 (n (n e 1273483895791 26029 e) 1305425347021 1277 e)) 1305428492743 16561 (n (n (n e 1305505562623 3187 e) 1305510674431 659639 e) 1305660074623 34319 (n (n e 1310126789833 9661 e) 1310127253087 405179 e)))) 1310168617951 349381 (n (n (n (n (n e 1310209508863 3169 e) 1310211613687 289369 (n e 1310250506581 2293 e)) 1310282184247 3623 (n (n e 1310441566591 2011 e) 1310448540031 828109 e)) 1310462701663 31081 (n (n (n e 1310523143623 62191 e) 1310523237271 83641 e) 1310525511991 290209 (n (n e 1310530318303 21767 e) 1310602825183 8543 e))) 1310605324927 766439 (n (n (n (n e 1310609067223 11863 e) 1310690115583 19441 e) 1310692871353 786763 (n (n e 1311425962291 2953 e) 1314920834197 30757 e)) 1314926457343 13127 (n (n (n e 1315202170591 91433 e) 1315249937251 1567 e) 1315250449951 258703 (n (n e 1315329627811 294629 e) 1315343159293 1997 e)))))
private def factors34 : JointOuterSound.Tree := (n factors32 1145342817973 9697 factors33)
private def factors35 : JointOuterSound.Tree := (n (n (n (n (n (n e 1315490006143 4903 e) 1315490531743 89083 (n e 1315503161341 27271 e)) 1315570437991 2207 (n (n e 1315649057311 177209 e) 1315722367501 1297 e)) 1315729897087 82223 (n (n (n e 1315730000671 64279 e) 1315742368813 72797 e) 1315742631967 5791 (n (n e 1315804998961 179953 e) 1315822630783 365213 e))) 1315888037887 103399 (n (n (n (n e 1320320669581 1069 e) 1320379514437 4273 e) 1320709459183 595123 (n (n e 1320960591487 4049 e) 1349608728991 3797 e)) 1349859067903 520649 (n (n (n e 1355131956943 59471 e) 1457719114393 114553 e) 1500048849511 21011 (n (n e 1500050054407 1583 e) 1500293139511 5059 e)))) 1500327557737 1193503 (n (n (n (n (n e 1505633579551 3319 e) 1505811604117 29 (n e 1505961873631 20441 e)) 1506245581501 134401 (n (n e 1506245656807 87643 e) 1506377472871 1693 e)) 1506377834167 1459 (n (n (n e 1549909217161 576539 e) 1550292446623 1951 e) 1551258725671 53197 (n (n e 1556156391277 31 e) 1556157641173 353657 e))) 1556174556511 10103 (n (n (n (n e 1556263617841 154043 e) 1556270079487 15889 e) 1556343823351 96667 (n (n e 1556444434393 5531 e) 1556459454463 1579 e)) 1556459945983 38639 (n (n (n e 1561617621127 19381 e) 1561964850343 784961 e) 1562224051081 86293 (n (n e 1562239830427 2243 e) 1562444868871 5381 e)))))
private def factors36 : JointOuterSound.Tree := (n (n (n (n (n (n e 1568643142711 67759 e) 1568643666991 56267 (n e 1788329724967 2791 e)) 1788731501407 3163 (n (n e 1788732103783 710977 e) 1852542689791 69239 e)) 1852550802943 157991 (n (n (n e 1852770373303 6823 e) 1855159979593 27611 e) 1860021884983 279413 (n (n e 1913897461543 3607 e) 1914246144991 1051 e))) 1914466552351 484301 (n (n (n (n e 1914467806231 50593 e) 1921199734477 6947 e) 1921248768007 13229 (n (n e 1921251480703 306091 e) 1921425803281 10357 e)) 1921425869053 441179 (n (n (n e 1921484294143 98251 e) 1921944391711 6691 e) 1928646665767 1993 (n (n e 1928762097187 1571 e) 1928763929083 1933 e)))) 1928939825041 42683 (n (n (n (n (n e 1928989635721 137209 e) 1928998544383 133253 e) 1936533691381 40031 (n (n e 2058802231501 1279 e) 2066603398303 37357 e)) 2067617833471 22481 (n (n (n e 2127498168391 33529 e) 2127506873047 107071 e) 2127628091383 50599 (n (n e 2128140058621 5659 e) 2128150206463 1709 e))) 2129008737511 209431 (n (n (n (n e 2135412294943 4877 e) 2135429347231 1051 e) 2135615475703 128683 (n (n e 2135673757561 40627 e) 2135680952221 54767 e)) 2135681933311 150203 (n (n (n e 2135689083841 1409773 e) 2135883837727 571579 e) 2135933540281 17107 (n (n e 2135949836287 1993 e) 2136191804287 10427 e)))))
private def factors37 : JointOuterSound.Tree := (n factors35 1568262191611 10487 factors36)
private def factors38 : JointOuterSound.Tree := (n factors34 1315406298103 6917 factors37)
private def factors39 : JointOuterSound.Tree := (n (n (n (n (n (n e 2144814986227 1109 e) 2153193168751 628651 (n e 2198484320503 3089 e)) 2198603304031 443867 (n (n e 2198603827711 4591 e) 2198725462111 6337 e)) 2198738044927 3833 (n (n (n e 2198740140823 24169 e) 2199006478303 26627 e) 2199023255551 13367 (n (n e 2200181477503 5039 e) 2206530079231 5503 e))) 2206530110461 2309 (n (n (n (n e 2206672125703 158591 e) 2206736642911 29873 e) 2206803674623 5521 (n (n e 2207005000831 6299 e) 2207326864387 5659 e)) 2207596310383 30103 (n (n (n e 2208180270727 285983 e) 2208583125313 5653 e) 2208717334861 1033 (n (n e 2208776063743 46073 e) 2215291428991 61643 e)))) 2215427634943 4271 (n (n (n (n (n e 2216228255743 5333 e) 2216230338463 402863 (n e 2223473494951 420029 e)) 2223532389193 9739 (n (n e 2223811706911 6203 e) 2224068523393 1601 e)) 2224343801737 14983 (n (n (n e 2224622260207 20551 e) 2224889643007 814139 e) 2232973759963 1193 (n (n e 2233584845311 2399 e) 2273166213151 513593 e))) 2273167282951 12917 (n (n (n (n e 2281485320287 112799 e) 2281494060553 4021 e) 2281495076863 1609 (n (n e 2281904232571 169361 e) 2281932197143 83477 e)) 2282188874257 78737 (n (n (n e 2282209874431 224909 e) 2366563805191 187633 e) 2455171057543 1318913 (n (n e 2455296771847 184649 e) 2526400091647 27967 e)))))
private def factors40 : JointOuterSound.Tree := (n (n (n (n (n (n e 2526806390431 5813 e) 2526867465631 3851 (n e 2526874696063 4057 e)) 2535802401463 4909 (n (n e 2536121053093 1044091 e) 2536122295807 7333 e)) 2536131333727 24631 (n (n (n e 2536295954431 1363139 e) 2536463001607 29723 e) 2536525511503 24197 (n (n e 2536592862247 1613 e) 2537038063051 213139 e))) 2537056795417 59011 (n (n (n (n e 2537057268631 35117 e) 2537057404927 441923 e) 2545419491137 32051 (n (n e 2545908341527 3529 e) 2546348401021 10303 e)) 2546491707307 888091 (n (n (n e 2546646537433 5581 e) 2546837400061 13033 e) 2546967794941 1009 (n (n e 2546967799807 9419 e) 2610535327921 126691 e)))) 2610543255967 83641 (n (n (n (n (n e 2610692136193 460463 e) 2610692660413 6691 e) 2611001428351 71843 (n (n e 2611011383263 27551 e) 2611017611263 3499 e)) 2611335135103 12799 (n (n (n e 2612646124441 79901 e) 2620264466353 353867 e) 2620264466431 4783 (n (n e 2620423227391 3301 e) 2620488516103 17077 e))) 2620562670247 27239 (n (n (n (n e 2620584353791 6691 e) 2621054326783 6079 e) 2621060636671 83339 (n (n e 2621061254017 575591 e) 2621061286873 9227 e)) 2621076449791 36527 (n (n (n e 2621210646511 285983 e) 2621218134463 4111 e) 2621375231281 2099 (n (n e 2621401289383 31151 e) 2621520662143 369829 e)))))
private def factors41 : JointOuterSound.Tree := (n factors39 2526555952321 1429 factors40)
private def factors42 : JointOuterSound.Tree := (n (n (n (n (n (n e 2629851023857 2143 e) 2629851336247 143357 (n e 2630171230591 36469 e)) 2630660019583 1004599 (n (n e 2630661071833 1201 e) 2630686318591 92657 e)) 2630820394471 1069 (n (n (n e 2630900014111 379433 e) 2630901065887 15923 e) 2630981064703 9059 (n (n e 2631006305791 760927 e) 2631140409343 1103 e))) 2631141031327 502597 (n (n (n (n e 2631459869767 405817 e) 2631611050591 132851 e) 2631780007903 68023 (n (n e 2640320179621 1619 e) 2640446920723 31771 e)) 2640775933303 423859 (n (n (n e 2640776549953 315127 e) 2641095154393 221311 e) 2641097647813 1777 (n (n e 2641097661823 3607 e) 2641203379663 395119 e)))) 2641257709501 46549 (n (n (n (n (n e 2641337361301 1321 e) 2641418926591 16987 (n e 2652382003807 2657 e)) 2699219626111 15643 (n (n e 2699378170471 11633 e) 2709266731231 10427 e)) 2709587614207 155851 (n (n (n e 2710098072841 2089 e) 2903876475391 159209 e) 3000953133517 15161 (n (n e 3012003730303 96293 e) 3012022709911 1637 e))) 3012022710061 8839 (n (n (n (n e 3012191320471 3449 e) 3012492518653 3329 e) 3012601418713 1523 (n (n e 3023708430163 1134241 e) 3024141558343 5023 e)) 3024289101103 2909 (n (n (n e 3024368670397 5857 e) 3024369393043 95783 e) 3024523057183 1321 (n (n e 3100957514293 102481 e) 3102517451191 7393 e)))))
private def factors43 : JointOuterSound.Tree := (n (n (n (n (n (n e 3111910438177 59233 e) 3111933968383 1675801 (n e 3112348293973 163027 e)) 3112537190263 1381 (n (n e 3112687647007 1579 e) 3112895355847 1873 e)) 3123898773481 607961 (n (n (n e 3123900023071 616153 e) 3124194391477 1307 e) 3124319979007 2027 (n (n e 3124888125937 463949 e) 3125234079943 13757 e))) 3136302226711 12253 (n (n (n (n e 3136524375001 682303 e) 3137255973853 1487 e) 3333501820927 85223 (n (n e 3577011758743 315103 e) 3681944538463 194263 e)) 3695176601341 59063 (n (n (n e 3696555704713 121609 e) 3710840274073 65033 e) 3718217819551 4723 (n (n e 3828473689111 28057 e) 3842501535007 282439 e)))) 3843890905663 11593 (n (n (n (n (n e 3857982428941 124699 e) 3858700931551 18523 e) 3958550529151 318179 (n (n e 3973810370311 1439 e) 4117872554143 21911 e)) 4133206733191 67169 (n (n (n e 4134463701727 1007597 e) 4254477039013 3457 e) 4255252156927 6163 (n (n e 4255767601663 1141103 e) 4255775719423 2011 e))) 4256298315781 3169 (n (n (n (n e 4258017475023 3 e) 4270709569117 743069 e) 4271361835903 2693 (n (n e 4271361836023 6131 e) 4271377932823 6637 e)) 4271378200447 11909 (n (n (n e 4271878310143 2333 e) 4271899639807 97369 e) 4272367247503 243521 (n (n e 4272399542101 12653 e) 4272413137423 2069 e)))))
private def factors44 : JointOuterSound.Tree := (n factors42 3111356658727 1069 factors43)
private def factors45 : JointOuterSound.Tree := (n factors41 2621540597503 4799 factors44)
private def factors46 : JointOuterSound.Tree := (n factors38 2136469403647 251087 factors45)
private def factors47 : JointOuterSound.Tree := (n (n (n (n (n (n e 4272938557567 1481 e) 4287413468383 13477 (n e 4288048887673 1181 e)) 4288064129407 17443 (n (n e 4288195652791 635879 e) 4288586780671 6047 e)) 4305330924781 17909 (n (n (n e 4396679270911 2879 e) 4396930896991 1086641 e) 4396949768983 808739 (n (n e 4396956059647 57179 e) 4397492864521 168943 e))) 4398012882943 2297 (n (n (n (n e 4398012891133 4421 e) 4412807610361 4349 e) 4413050692741 1627 (n (n e 4413577900063 24223 e) 4413606300673 1621 e)) 4413862219147 580631 (n (n (n e 4414117777183 90823 e) 4414118887153 12569 e) 4414118961151 4549 (n (n e 4414140009463 4079 e) 4415196971047 1544789 e)))) 4415213748223 1997 (n (n (n (n (n e 4415226380287 459373 e) 4415892478993 1778593 (n e 4416449548813 9319 e)) 4416477820063 23909 (n (n e 4428967794487 1282343 e) 4429775803693 7177 e)) 4429778845693 399101 (n (n (n e 4430315578111 900551 e) 4430568121471 4219 e) 4430569700383 455419 (n (n e 4430822774847 3 e) 4430856191071 2137 e))) 4431361351201 1019 (n (n (n (n e 4431386968963 143743 e) 4431661748221 36683 e) 4431662800897 885083 (n (n e 4431925944223 6229 e) 4432439541247 11177 e)) 4432452288343 1264261 (n (n (n e 4432456515463 70627 e) 4432458579781 356591 e) 4432473045823 1013 (n (n e 4432473356287 1549 e) 4445460435847 1826549 e)))))
private def factors48 : JointOuterSound.Tree := (n (n (n (n (n (n e 4446524430553 253769 e) 4447082669311 1427 (n e 4448139160351 842869 e)) 4448147050231 4523 (n (n e 4448435089663 322633 e) 4448570292223 13127 e)) 4448688656143 8423 (n (n (n e 4448697141247 14419 e) 4448705560063 1981471 e) 4449762377503 101419 (n (n e 4449787705333 2113 e) 4466081203617 3 e))) 4466083316671 5347 (n (n (n (n e 4546859213653 136207 e) 4562970572821 5443 e) 4562989069663 35923 (n (n e 4564357755487 1171 e) 4564377755647 6263 e)) 4564655120383 616459 (n (n (n e 4579671006661 2383 e) 4581232240687 476419 e) 4582207356217 246511 (n (n e 4582249513507 11149 e) 4700778746233 13697 e)))) 4890739326973 1163 (n (n (n (n (n e 4890869202943 566413 e) 4891485684223 1390757 e) 4909843777471 5623 (n (n e 5053096970143 134597 e) 5053693904983 13171 e)) 5054331434023 2441 (n (n (n e 5054361251383 2143 e) 5071624065553 10271 e) 5072261613031 24767 (n (n e 5072263553023 72937 e) 5072880822271 2341 e))) 5073474813943 144103 (n (n (n (n e 5073476083531 2579 e) 5073495423361 251059 e) 5073805817887 313679 (n (n e 5074114537111 33179 e) 5074114809823 2699 e)) 5074114829977 187111 (n (n (n e 5090203590733 42737 e) 5090219572357 1948091 e) 5090703796153 2917 (n (n e 5090806157113 25463 e) 5091434510521 1031 e)))))
private def factors49 : JointOuterSound.Tree := (n factors47 4446001172113 103769 factors48)
private def factors50 : JointOuterSound.Tree := (n (n (n (n (n (n e 5091899603467 89839 e) 5092021837807 2621 (n e 5092540933603 22013 e)) 5092561550143 241903 (n (n e 5092696762981 1032679 e) 5092696777381 129197 e)) 5092722663877 75017 (n (n (n e 5093925959167 52667 e) 5093933189503 1153 e) 5093935574941 23339 (n (n e 5221086513151 132953 e) 5221700602567 237277 e))) 5221701388087 2239 (n (n (n (n e 5221711314943 682063 e) 5222037716953 2281 e) 5222670270463 2741 (n (n e 5225269654687 1237 e) 5240195639191 27583 e)) 5240479022257 1487 (n (n (n e 5240527687831 10687 e) 5240528916481 14699 e) 5241002026327 6079 (n (n e 5241108814231 11177 e) 5241141950047 2903 e)))) 5241145869121 392113 (n (n (n (n (n e 5241158890783 14713 e) 5241161389663 18313 (n e 5241605835463 38567 e)) 5241631878151 75731 (n (n e 5241800484223 1567 e) 5242102574263 3001 e)) 5242115073991 1619 (n (n (n e 5242115477041 1321 e) 5242121133433 8933 e) 5242169753983 41851 (n (n e 5242400854477 3607 e) 5242440990757 22159 e))) 5243021402263 5783 (n (n (n (n e 5243051403301 6373 e) 5243080976383 46411 e) 5243081325337 1248019 (n (n e 5260202509273 642517 e) 5260341935041 6907 e)) 5261300039623 54403 (n (n (n e 5261352028831 1022053 e) 5261370309847 124477 e) 5261619460303 1591277 (n (n e 5261619538303 140659 e) 5261637039103 90731 e)))))
private def factors51 : JointOuterSound.Tree := (n (n (n (n (n (n e 5261639695453 1977637 e) 5261640789247 121789 (n e 5261642039167 1777 e)) 5261799765127 31721 (n (n e 5262101009761 1009 e) 5262102062431 1637 e)) 5262630059347 2137613 (n (n (n e 5262889549237 12919 e) 5262908571313 774797 e) 5262920002687 189011 (n (n e 5263552151551 9467 e) 5280640375687 20353 e))) 5281924874047 238529 (n (n (n (n e 5282567332927 20857 e) 5282676164203 14029 e) 5282802979311 3 (n (n e 5282837540671 59197 e) 5282837853031 29209 e)) 5284120402303 127703 (n (n (n e 5304492414127 95789 e) 5304753968167 2909 e) 5304761497753 10331 (n (n e 5304764007583 47699 e) 5398415598097 3697 e)))) 5398756882663 564401 (n (n (n (n (n e 5420196145687 1089677 e) 5807752950751 32069 e) 5831175001243 13159 (n (n e 6000574942807 2711 e) 6000576147673 2017 e)) 6000952291813 37273 (n (n (n e 6001173763033 2819 e) 6002020008631 2927 e) 6002065801177 6793 (n (n e 6023153391103 2069783 e) 6023247308941 2237 e))) 6023290452391 3079 (n (n (n (n e 6023293442917 2557 e) 6023886055423 108709 e) 6024982326007 456109 (n (n e 6025144408741 1151 e) 6025199907703 963341 e)) 6025200466303 2003 (n (n (n e 6047107244473 23909 e) 6047267826373 38851 e) 6049046114431 2099 (n (n e 6200025293983 3541 e) 6200038989373 8929 e)))))
private def factors52 : JointOuterSound.Tree := (n factors50 5261639679073 820177 factors51)
private def factors53 : JointOuterSound.Tree := (n factors49 5091793682893 14419 factors52)
private def factors54 : JointOuterSound.Tree := (n (n (n (n (n (n e 6200734917193 1493 e) 6200797167007 1051 (n e 6201152006143 1979 e)) 6201152035213 18973 (n (n e 6223495167103 27077 e) 6223821501223 122753 e)) 6224682833101 111229 (n (n (n e 6225054471367 1946761 e) 6225780529663 591053 e) 6225822495943 388211 (n (n e 6225838211071 199039 e) 6246470484511 215051 e))) 6246616685863 3943 (n (n (n (n e 6246620435071 567883 e) 6246659797093 1511 e) 6247210310311 3119 (n (n e 6247855750273 30403 e) 6247871984113 25243 e)) 6248179915993 193393 (n (n (n e 6248639977471 1289 e) 6249335492611 13339 e) 6249397037941 2069761 (n (n e 6249717503191 3769 e) 6249779475487 1103 e)))) 6250135720897 1051 (n (n (n (n (n e 6250157496223 746791 e) 6273048707851 73673 (n e 6273367451167 456439 e)) 6274572174553 6121 (n (n e 6452149030321 89107 e) 6666189798637 2621 e)) 6690634407697 2422999 (n (n (n e 6896706629017 1217 e) 7152471768031 197569 e) 7153318899673 6977 (n (n e 7155294712297 1087 e) 7390347266437 2111 e))) 7390843165183 570643 (n (n (n (n e 7392280387501 1433 e) 7393111409503 1493 e) 7409298607327 1103 (n (n e 7409298648001 37307 e) 7417885511593 1249 e)) 7419333156517 1117 (n (n (n e 7421611252183 1433 e) 7421613127141 1259 e) 7439116740751 9067 (n (n e 7439635421983 1889 e) 7467334208923 1373 e)))))
private def factors55 : JointOuterSound.Tree := (n (n (n (n (n (n e 7656524252287 1321 e) 7656962670583 1153 (n e 7684329852007 40283 e)) 7685000549383 1583 (n (n e 7685003069983 626173 e) 7685036041251 3 e)) 7685703213127 5939 (n (n (n e 7685912214583 9431 e) 7686901950751 2411 e) 7714586663071 1867 (n (n e 7715026393663 85009 e) 7715525059537 16103 e))) 7716932630257 1033 (n (n (n (n e 7917066368257 1117 e) 7948027421527 1823 e) 8237237683117 130469 (n (n e 8266124939437 1091 e) 8270471327941 138727 e)) 8270473355527 1237 (n (n (n e 8509473484663 5209 e) 8511521103607 24851 e) 8511569670661 3187 (n (n e 8512556040223 135347 e) 8512560234487 3461 e)))) 8512625180671 291103 (n (n (n (n (n e 8541163513081 12451 e) 8541419122381 2417 e) 8541646135807 205703 (n (n e 8541674530321 7759 e) 8541684276661 569161 e)) 8541717388927 4289 (n (n (n e 8542461919231 112289 e) 8542496647903 31391 e) 8542719464977 7937 (n (n e 8542752088063 1231127 e) 8542760198407 43451 e))) 8543734159153 3833 (n (n (n (n e 8543748471331 1097659 e) 8543756556871 352007 e) 8544775239787 6343 (n (n e 8544783388741 2267219 e) 8544799115911 1009 e)) 8574012136567 54133 (n (n (n e 8575040462371 6983 e) 8575576356733 205483 e) 8576095658887 8543 (n (n e 8577689047831 331063 e) 8578177810303 1151 e)))))
private def factors56 : JointOuterSound.Tree := (n factors54 7468208513671 2351 factors55)
private def factors57 : JointOuterSound.Tree := (n (n (n (n (n (n e 8579259942853 16661 e) 8612772675007 28541 (n e 8646416334781 2179 e)) 8791798710241 84697 (n (n e 8793408862201 480017 e) 8793895344127 1837289 e)) 8794415181847 752299 (n (n (n e 8794952179711 13553 e) 8796023545855 5 e) 8796023816191 20333 (n (n e 8798005077997 3089 e) 8799616315807 225839 e))) 8799616316377 4283 (n (n (n (n e 8800453854007 1741 e) 8813701440913 13757 e) 8825342935753 13997 (n (n e 8825606833663 430783 e) 8825615220727 2203 e)) 8826069932191 37409 (n (n (n e 8826103482367 155461 e) 8826118222087 1039 e) 8826120441847 14731 (n (n e 8826143476993 1306159 e) 8826151633183 12973 e)))) 8826153992191 59221 (n (n (n (n (n e 8826420116551 4217 e) 8827129585927 4999 (n e 8827164040693 162529 e)) 8827164188671 2179 (n (n e 8827176949831 27901 e) 8827197891607 2393 e)) 8827758117631 51521 (n (n (n e 8828237790751 303529 e) 8828237922271 6827 e) 8828288436223 1669 (n (n e 8828835856381 1483 e) 8830401837121 7951 e))) 8830419206143 1307 (n (n (n (n e 8830739053753 4657 e) 8831646789751 40529 e) 8832687063271 2608129 (n (n e 8833537554271 924019 e) 8833989535957 4049 e)) 8833989837151 4799 (n (n (n e 8834648381101 2131 e) 8835103953673 2687 e) 8858469756673 90019 (n (n e 8860597351471 113147 e) 8860597474831 4051 e)))))
private def factors58 : JointOuterSound.Tree := (n (n (n (n (n (n e 8861678696641 1197479 e) 8861679233023 157831 (n e 8862521360383 63587 e)) 8862790320127 14411 (n (n e 8863325667583 175891 e) 8863797069151 9887 e)) 8863830888463 2624029 (n (n (n e 8863847794687 1217 e) 8863864504063 1663 e) 8864390841091 2713411 (n (n e 8864878950397 9787 e) 8864946124543 1109 e))) 8869380850237 239527 (n (n (n (n e 8890920855253 8431 e) 8892002360671 28621 e) 8896277263921 10651 (n (n e 8896320520063 1871 e) 8896328966143 2803 e)) 8897136374911 3191 (n (n (n e 8899000526341 1555657 e) 8899558572031 7789 e) 8931062300233 1301 (n (n e 9092108214271 1187 e) 9124309290553 1627 e)))) 9125941281151 2265721 (n (n (n (n (n e 9125945603143 1117 e) 9125977868311 25679 e) 9127616930287 2221 (n (n e 9128751859327 34499 e) 9128754984991 107119 e)) 9128755472383 2730011 (n (n (n e 9128837671423 3547 e) 9129235860631 65171 e) 9129275861977 507431 (n (n e 9161628653767 14149 e) 9162740917543 5039 e))) 9164497194091 1467553 (n (n (n (n e 9164937095851 2691127 e) 9401557492471 6737 e) 9779687611717 19237 (n (n e 9780504076831 306253 e) 9781478653951 14423 e)) 9781733586271 12401 (n (n (n e 9782707627801 221413 e) 9816105454621 74623 e) 9816334717333 3613 (n (n e 9821184708991 1283 e) 9821187087391 3943 e)))))
private def factors59 : JointOuterSound.Tree := (n factors57 8861670813727 2331299 factors58)
private def factors60 : JointOuterSound.Tree := (n factors56 8579255897983 16001 factors59)
private def factors61 : JointOuterSound.Tree := (n factors53 6200417479063 16889 factors60)
private def factors62 : JointOuterSound.Tree := (n factors46 4272646428733 769579 factors61)
private def factors63 : JointOuterSound.Tree := (n factors31 1071620389093 13831 factors62)

def data : JointOuterSound.Data := ⟨10000000000000,3528,43,5, allow63, factors63, [3,5,7,31,223]⟩
private abbrev inventoryRow : ℕ → Bool := (fun (d : ℕ) => (List.range (data.cmax+1)).all fun j => JointOuterLocalFast.row data (2*257^j*d) data.bmax)
private def block0 : List ℕ := [1,4909972955863,4908802168453,4908649733461,4891353813901,4890252038431,4890142312897,4582483792573,4582207336723,4582205523331,4581371541883,4581371528647,4564399749127,4562975543263,4562972808703,4562955097537,4562709584413,4562433148093,4546885295377,4546873892863,4546292992753,4546030536301,4465540125583,4464997198693,4449500263171,4448972926927,4448299828507,4447487389087,4446524956693,4429761546367,4417552113223,4415383660717]
private theorem checked0 : block0.all inventoryRow = true := by decide +kernel
private def block1 : List ℕ := [4415217958903,4414664321047,4414417928191,4414149410311,4413615767551,4413614587903,4413596893183,4413581042047,4413475390591,4413344382973,4400226927001,4399808156983,4397207655391,4396704431101,4289629971427,4288065180667,4288065115903,4288046843203,4272391694371,4272140091391,4271360835583,4271353756441,4255256213503,4255013761951,3858916811527,3857762531551,3843445505131,3842514372607,3828952389631,3828917354623,3720027596863,3719574668287]
private theorem checked1 : block1.all inventoryRow = true := by decide +kernel
private def block2 : List ℕ := [3705113143981,3705101606911,3696140193751,3682397492953,3577333434937,3576659449837,3226074516151,3125048747263,3124698518971,3124288608373,3124195016311,3123939996031,3123938960767,3123928138207,3123320215423,3123310217527,3112920154111,3112888868863,3112539896863,3112504515583,3112342661503,3112314037621,3111943097503,3111652967047,3100960283383,3100576017631,3100391112703,3023769370003,3012023009503,3000654364633,3000398897791,3000276326041]
private theorem checked2 : block2.all inventoryRow = true := by decide +kernel
private def block3 : List ℕ := [2903953288021,2710123683853,2642060398591,2642056451071,2641899762283,2641765527073,2641418926513,2641397019103,2641283534887,2641097660143,2640454749133,2640438159157,2631781054687,2631780880723,2631776075623,2631646314463,2631459794143,2631449754727,2631443686561,2631292822303,2631141023743,2631061028863,2631050504881,2630821019647,2630819847727,2630812598263,2630685138541,2630676326911,2630404341247,2621398945663,2621218149883,2620926451711]
private theorem checked3 : block3.all inventoryRow = true := by decide +kernel
private def block4 : List ℕ := [2620895630623,2620894974847,2620740691171,2620584361951,2620582932511,2620254453253,2612646274687,2611013878663,2610861965311,2610842045407,2610841423537,2556785983657,2546967787471,2546900165503,2546836775071,2546348381491,2546218032991,2546218009207,2545970790871,2545908333013,2545908193207,2545896849373,2545717255261,2545411380793,2537057419261,2536440430591,2536422944311,2536297886533,2536131935647,2536131673183,2536121090143,2536114571953]
private theorem checked4 : block4.all inventoryRow = true := by decide +kernel
private def block5 : List ℕ := [2536104261631,2536064589823,2536063460113,2535975994477,2535801196567,2527166281957,2526847554943,2526404134417,2455296177247,2455231579903,2455230977383,2454400971271,2445369663487,2350389373117,2300193148243,2291241896287,2290407163441,2290406895991,2290114038241,2289850161373,2282199418117,2273150832613,2273015268151,2233041526237,2224893852667,2224893721597,2223262478347,2216219242231,2215952412613,2215830874111,2215697579551,2215419805693]
private theorem checked5 : block5.all inventoryRow = true := by decide +kernel
private def block6 : List ℕ := [2215419542527,2215157320153,2214889422847,2214619083367,2214611388511,2208224774407,2207606873083,2207596314493,2207333213191,2207326897183,2207208898303,2207076318973,2207065834627,2207058954367,2206807881727,2206799495167,2206782132481,2206739800063,2206672191487,2206536401023,2206403805181,2200171963903,2200113463501,2199904083967,2199894444127,2199006445567,2198746432261,2198478029821,2198352215551,2144293263487,2144228190463,2144163022303]
private theorem checked6 : block6.all inventoryRow = true := by decide +kernel
private def block7 : List ℕ := [2144022412087,2143902205777,2136468353023,2136453105727,2135420095111,2129220771871,2128155213823,2128152109183,2127887859703,2127871054471,2059312333951,1979266638421,1929466860031,1929232242193,1928881265767,1928470790647,1921258498591,1921257182737,1914469632007,1914467033761,1914245232127,1914239517703,1914237757447,1867287659143,1859513065951,1852783596031,1847957285857,1568723244433,1562524295503,1562239831447,1562112504703,1561949386741]
private theorem checked7 : block7.all inventoryRow = true := by decide +kernel
private def block8 : List ℕ := [1561802265181,1561665104863,1561659795313,1556527893223,1556448202207,1556444506783,1556175080671,1556157641287,1555966828543,1506300211711,1506246259327,1506011355031,1452159812503,1355061841927,1355049036421,1326190473511,1321028224507,1321028221423,1320709463257,1320709385167,1320709331197,1320708937087,1320641837341,1320543286261,1315880488807,1315743158143,1315525515607,1315450533247,1315406297983,1315342811833,1315329944023,1315326193927]
private theorem checked8 : block8.all inventoryRow = true := by decide +kernel
private def block9 : List ℕ := [1315201907527,1315090592383,1315046417791,1310767830523,1310767753423,1310608449823,1310537700673,1310407969537,1310291466247,1310277989983,1310132233177,1310132216773,1310051014333,1310048909797,1306323137407,1306323062221,1305421023007,1305417877303,1305346330207,1305268482943,1273483897471,1273418700031,1273258061233,1273174200511,1273140316333,1272856428433,1268528709631,1268528703487,1268528397727,1268303004511,1268291018887,1268212097023]
private theorem checked9 : block9.all inventoryRow = true := by decide +kernel
private def block10 : List ℕ := [1268186537983,1268064763033,1268061284197,1268021625361,1267905954583,1263592177663,1263279188383,1263279179263,1145335554031,1136584732663,1136584667143,1112442173377,1112243231731,1112176324351,1111770420703,1108118273791,1107978319873,1107848855551,1107714112507,1107709902847,1107709375483,1107545759743,1103798157247,1103731065343,1103671787527,1103538159487,1103265055231,1103260321873,1103201902591,1103201607733,1099503239167,1099500093463]
private theorem checked10 : block10.all inventoryRow = true := by decide +kernel
private def block11 : List ℕ := [1099494588481,1099376361463,1099374264577,1099239014911,1072272226303,1072011459703,1072011206047,1071978863887,1068234701311,1068169230367,1067966770141,1067845025791,1067844550111,1064076054583,1064070029311,1063948255231,1063943671873,1063883277343,964733430013,964729202881,964727833543,960978225187,960921632767,960921628663,960917389441,960712934527,960629277823,957238953247,957238097407,957233903113,957120333823,957118422277]
private theorem checked11 : block11.all inventoryRow = true := by decide +kernel
private def block12 : List ℕ := [929893667071,927526252573,923976727633,781308521887,781269997567,781119991423,781022489083,780984740191,780925033753,778227811993,778134777631,778075635703,777913241761,777839164681,753188917693,752816789623,726060625357,674844610333,660515050303,660512852953,660334520653,660320918671,660240611311,657871184407,657864686431,657831267151,657822489013,657751580671,657671579647,657671578111,657670956703,657668769223]
private theorem checked12 : block12.all inventoryRow = true := by decide +kernel
private def block13 : List ℕ := [657545150917,657525313663,655385165671,655379989843,655302596863,655265161063,655262821783,655146090343,655146088447,655146074053,655145934847,655063394917,652830038527,652829872543,652715487103,652713623893,652674721393,636670639573,636587062597,636509675407,636506804203,634264317157,634264289023,634186929967,634184351743,634145541151,613583986453,572810741521,570425804287,570373768903,568361732167,568361713663]
private theorem checked13 : block13.all inventoryRow = true := by decide +kernel
private def block14 : List ℕ := [568360120333,568360120297,568291820737,568291553287,568253817037,558396211327,555952828063,555885210343,555868373737,554059169407,554057064433,554054942653,553991007223,553873908607,553856529403,553822968421,552045067681,551903264767,551902244863,551899621381,551767501183,551751250207,551634624493,550045130071,550030794751,549976019623,549686607871,549587529823,536135859487,534047951071,533920229503,533855166463]
private theorem checked14 : block14.all inventoryRow = true := by decide +kernel
private def block15 : List ℕ := [532252184377,516697983517,482366715007,480458711167,478619048671,478616951557,464977213873,464878266487,418315414051,416687727487,390654259993,390559957861,390539998591,390539961961,390413777191,389067519871,389040269311,387620058823,387620035423,387549822937,387501892093,376594458847,376594368217,376575052927,376527680383,376447086943,375129073663,375049560967,338698384021,330240147871,328952499583,328892609497]
private theorem checked15 : block15.all inventoryRow = true := by decide +kernel
private def block16 : List ℕ := [328851574783,328851377863,328810540543,328761604447,328731417031,327692561023,327670160023,327651336343,327651331327,327651331261,327635806207,327633931231,327631791103,327573044191,327572733343,327572108053,327562873543,327552870661,326377201663,326376734833,318370974367,318370972993,318351618763,317132177407,317132176951,317122551007,317112769663,317055022111,316975300183,315859638271,315857450497,315840355393]
private theorem checked16 : block16.all inventoryRow = true := by decide +kernel
private def block17 : List ℕ := [315831970303,315818592343,306903872173,306896382193,305640752401,286333888507,285218499127,284180060167,284145912151,279197577271,278044097503,278044081087,278043571327,278010280447,277942666831,277029565363,277027471327,276936954367,276928388641,276062182411,275951648701,275882435071,275834015713,275817312247,275814685381,275800213543,275022672013,274986805591,274842779713,274842779647,274842255487,274825478461]
private theorem checked17 : block17.all inventoryRow = true := by decide +kernel
private def block18 : List ℕ := [274810540063,268002849073,268002801511,267058675327,267026010247,267023975551,266961002743,266960052223,266951934463,265985982463,265953511423,241110158221,240244101631,240156345937,239308704001,233410957393,232502735623,232501724803,232417926241,231939511603,231939453007,231568850431,223541215621,195279978931,195246250813,195207513463,194542958443,194531844127,194521416343,194482979017,193774444543,189032691073]
private theorem checked18 : block18.all inventoryRow = true := by decide +kernel
private def block19 : List ℕ := [188297229271,188292230143,188280707101,188251438093,188245234201,187506256801,181492279711,169381138021,165773875237,164456197687,164445261823,164425787263,164425688893,164417894527,164400271327,163846291417,163845668863,163826133403,163825668133,163825665631,163815894523,163786433281,163785273031,163776451711,163771077241,163208290303,163188211453,163158920773,158566087807,158508236287,158508208357,158502711391]
private theorem checked19 : block19.all inventoryRow = true := by decide +kernel
private def block20 : List ℕ := [158488252543,157949100031,157947894967,157947857317,157929787423,157929216607,157925625343,157909898623,157909280317,157899878887,153451973743,152839654663,152839646737,142592985727,142073091583,139055800063,138468477151,138430459423,138426381823,137975824351,137950556143,137950067743,137924902783,137924900863,137511336007,137510747743,137494005247,137437872127,137422045183,137412739231,137396489311,134018328967]
private theorem checked20 : block20.all inventoryRow = true := by decide +kernel
private def block21 : List ℕ := [134001432463,133529337727,133529337631,133009506823,132975995743,129179004433,123704169097,120584404111,120115203583,120089643007,120089116813,119640327007,104171928337,97623125407,97277781703,97265687983,97259454463,96905197183,96893277343,96893000551,94516345537,94122617101,84664585351,84366191743,82559367733,82243125247,82238947327,82233118567,82208596153,82203153121,81923145727,81918164863]
private theorem checked21 : block21.all inventoryRow = true := by decide +kernel
private def block22 : List ℕ := [81893261311,81885538621,81883002463,81604145113,81594105727,81589436407,81589433983,81584145637,79278984703,79253821741,79253258173,78974511103,78973947487,78964608301,78964588543,71318373901,71296721113,71296653397,69511024381,69485651293,69227922943,68987123713,68979490303,68975297023,68962203781,68718952447,67025468287,67025436703,67017014143,66764652511,66740052487,66740028703]
private theorem checked22 : block22.all inventoryRow = true := by decide +kernel
private def block23 : List ℕ := [66496385407,66496305367,60281190247,60044558407,59820192031,59820020863,58125671623,48819999463,48811546261,48639377407,48630471271,48452507353,47061308551,41282190643,41106578431,41106402643,41104457413,41100067831,41096581663,40959064063,40956338287,40954459393,40954072447,40951516873,40951483981,40946591743,40946455513,40797052927,39641371543,39640469503,39639468823,39631881727]
private theorem checked23 : block23.all inventoryRow = true := by decide +kernel
private def block24 : List ℕ := [39626910871,39626629087,39486973741,39482304151,35659186951,35648242897,35522453503,34755512191,34620274687,34617119287,34616057821,34477164031,34475026693,34474928407,33512734207,33382334431,33382332481,33370140613,33370125343,33370030207,33370014343,33252180487,29913547903,28870481113,23531279143,20553914581,20550658783,20480630173,20479698793,20478208207,20475758437,20473175143]
private theorem checked24 : block24.all inventoryRow = true := by decide +kernel
private def block25 : List ℕ := [20411299021,20401055743,20398575103,20393591473,19897657543,19897167187,19815938881,19743486871,19740627853,19737484861,17829761077,17759068693,17377756093,17377756063,17377755067,17314316287,17314216957,17309085943,17308028911,17239102303,17238565633,16688998471,16624123903,14956845271,14473053151,12159722713,11767974367,10545773983,10280375263,10279864303,10279243423,10277892223]
private theorem checked25 : block25.all inventoryRow = true := by decide +kernel
private def block26 : List ℕ := [10276611703,10240315087,10239104101,10236657631,10205649511,10200467071,10198679551,10197418213,9910378111,9868750357,8688878047,8655068671,8621910013,8621391871,8620331233,8620310527,8588877823,8587313311,8345583607,8345581561,8312046097,7507656703,7507167361,6055829833,5672349223,5138947327,5138790043,5138684191,5136431473,5119552051,5119259071,5118327463]
private theorem checked26 : block26.all inventoryRow = true := by decide +kernel
private def block27 : List ℕ := [5117391637,5099621887,5099339743,4953985213,4952742037,4935778303,4457442943,4456587103,4328587261,4327534591,4327139911,4326991813,4326991807,4311744511,4311201793,4310955007,4310687713,4310663047,4310171647,4310169727,4309629061,4294148101,4293656671,4172791801,4172790781,4172249617,4171269631,4171251793,3618263287,3618247441,3255372871,3051093757]
private theorem checked27 : block27.all inventoryRow = true := by decide +kernel
private def block28 : List ℕ := [3039961087,2569941403,2568528133,2559941623,2559146893,2550117337,2549823103,2477594527,2476992607,2476664317,2164293631,2163635743,2155606003,2147483647,2147477503,2147205121,2086395901,2086395391,2077761823,1876229503,1519688551,1285046911,1284576463,1284514801,1284268177,1279811683,1279729663,1279698943,1275065983,1274910943,1238797561,1114007701]
private theorem checked28 : block28.all inventoryRow = true := by decide +kernel
private def block29 : List ℕ := [1085977657,1082142703,1077542911,1077538303,1073733343,1043197951,759749503,756931423,659110873,642290287,642257401,639985663,639788671,637532953,637453951,619398781,619172797,619156393,543054877,540744487,538770943,538754833,536866807,523636471,521390497,452282911,381479491,321261727,321184207,321167761,321128701,319992703]
private theorem checked29 : block29.all inventoryRow = true := by decide +kernel
private def block30 : List ℕ := [319953691,319895551,309699391,309615853,278590183,269484013,268353541,234600007,160631167,160583881,159363943,159363487,159354367,159353983,154841767,134742007,134725567,130368031,129860113,80311471,79682047,67593061,67346143,67108351,65176087,64946143,39845887,33673207,33554167,33548287,29326783,29212543]
private theorem checked30 : block30.all inventoryRow = true := by decide +kernel
private def block31 : List ℕ := [19999543,19278463,17345023,16904431,16842751,16777183,16294021,11874847,9997951,9996703,9960217,9640447,8451187,8418271,4999933,4998943,4998823,4980127,4226107,4209151,4194271,4074991,2968711,2509861,2499967,2499943,2113567,2104567,4448143360489,2096893,4431923847331,4413051810331]
private theorem checked31 : block31.all inventoryRow = true := by decide +kernel
private def block32 : List ℕ := [2029567,4289625835489,4271359732489,4255784835331,1244953,3695905665583,3124658981533,3112341416551,3112311537679,2631291577351,2620087000351,2610533231029,2526715525351,1052287,4447077456709,4429234878337,4413576847777,4288060054417,3123935992057,2641094102107,2630682774529,2630657519641,2224079077729,2214608494729,2206533244291,2135686969729,1310047857511,1048573,4431381695311,4413602091523,4397999325283,4272925537843]
private theorem checked32 : block32.all inventoryRow = true := by decide +kernel
private def block33 : List ℕ := [3112910199403,2631772478353,2621397897091,2621372731339,2216229289891,2206792132891,2198745383689,2128149157891,1305424102069,1103399736451,1048447,4430849205829,4413071738497,4397470847137,4272412088977,3112536141817,2631456235867,2621082901249,2621057738521,2215962980449,2206526957449,2198481175171,2127893432449,1305267237991,1103267148289,1099373216131,622477,3112343294041,3111727041811,3111652344571,3100014514579,2630654407039]
private theorem checked33 : block33.all inventoryRow = true := by decide +kernel
private def block34 : List ℕ := [2620099687027,2610837229267,2536588172707,1847954317147,1562330745697,1556171958259,1556157018811,1315646845459,1310044552459,1305267663961,1263358777459,774954608581,655024454899,652712575321,652634143219,528391,4465531150117,4448138631961,2641919597803,2641396490713,2641333083793,2631454285657,2233036903837,2224077506041,2216215047961,2153188569481,1568640174001,1326187963651,1320960063097,1320947381713,1116789780697,1112034261697]
private theorem checked34 : block34.all inventoryRow = true := by decide +kernel
private def block35 : List ℕ := [1107979389163,1072404936697,657821960623,556018980217,554056536043,553989958777,328911244507,524287,4430847478669,4413590047777,2621399872771,2620880828641,2620817914201,2611015844449,2215692960709,2206803150337,2199001759777,2136464806417,1556456584057,1315887494107,1310700198529,1310687615641,1108115701729,1103397118729,1099373740291,1064075593729,652712673511,551700394369,549753192451,549687132289,326356598899,277028532217]
private theorem checked35 : block35.all inventoryRow = true := by decide +kernel
private def block36 : List ℕ := [524221,4430289700327,4413034441891,2621069877193,2620550898403,2620487991883,2610687156067,2215414037647,2206525346371,2198724937891,2136195857011,1556260649131,1315721843281,1310535200707,1310522619403,1107976206307,1103258217307,1099235345353,1063941642307,652630506613,551630943427,549683986633,549617934787,326315515417,276993658411,274842255427,312397,3709666578259,3123329898547,3122940027091,3111541910149,3011646721459]
private theorem checked36 : block36.all inventoryRow = true := by decide +kernel
private def block37 : List ℕ := [2640125465239,2629842605587,1561964069401,1561654796371,1561617308731,1555776734419,1320223148479,1314926144947,1310277677587,1273014963427,927416410267,784073046817,780982190899,780974693371,660271990099,657460417099,655063082521,634030642099,388919582341,328731301939,327571059481,327531697459,194459947369,165067763227,163785685939,163765067737,263167,4564637667841,4448688392977,4432456252417,4415200918561,4288048624507]
private theorem checked37 : block37.all inventoryRow = true := by decide +kernel
private def block38 : List ℕ := [3125067860449,2631130770817,2630802338401,2621200427239,2537047515649,2224073529229,2215411124257,1315817367811,1315556832481,1315525252441,1310605082209,1112171900869,1107709641217,1103793716257,1072403156497,781266767737,660512589787,657908815489,657902499481,556221086689,553852583689,551833040131,534115058689,327630546151,276927212929,275949810691,275916651649,163815404659,139055074297,137975036929,137957667907,82212581299]
private theorem checked38 : block38.all inventoryRow = true := by decide +kernel
private def block39 : List ℕ := [263071,4562972545633,4447065567601,4430839348321,4413590308993,4286484398491,3123927875137,2630170967521,2629842654913,2620244246407,2536122032737,2223262215277,2214602970241,1315337374243,1315076933953,1315045365433,1310126990017,1111766194597,1107305562721,1103391066241,1072011957361,780981771481,660271643131,657668818657,657662504953,556018184257,553650545257,551631738403,533920220257,327511030663,276826193377,275849147683]
private theorem checked39 : block39.all inventoryRow = true := by decide +kernel
private def block40 : List ℕ := [275816000737,163755646867,139004348761,137924705377,137907342691,82182591187,69231605857,262111,4546321323553,4430837313841,4414670307361,4397484213313,4270842138331,3112528022017,2620572934561,2620245820033,2610682438087,2526867203617,2215149075757,2206521430081,1310537438563,1310277948673,1310246495353,1305346068097,1107709131877,1103264777761,1099364566081,1068099966001,778131808921,657862176571,655268850337,655262559673]
private theorem checked40 : block40.all inventoryRow = true := by decide +kernel
private def block41 : List ℕ := [553989159937,551630160937,549618721123,531971835937,326315875783,275815997857,274842517603,274809491617,163158068947,138497093401,137421389857,137404090531,81882690067,68978965537,68953802881,228223,4564355702089,4399788661249,3958533184129,3857979956113,3843903161473,3828939035809,3718670354683,2710113206881,2281762371073,2281477548769,2273150604391,2200171735681,1928755250701,1921243062433,1141099709059,1140873768289]
private theorem checked41 : block41.all inventoryRow = true := by decide +kernel
private def block42 : List ℕ := [1140846381529,1136579524321,964494817861,960625068673,957229110433,930006670993,677528130553,572808007003,570549968641,570544491289,482364601441,480310594441,478559211139,463193869441,284126908519,240156096001,239308475779,239279719681,142063568371,120590979193,119654352001,119639289283,71296180531,60060762241,60038852833,59819758753,156217,4581342059911,4563495829831,3124268608831,3011623654471,2709587457991]
private theorem checked42 : block42.all inventoryRow = true := by decide +kernel
private def block43 : List ℕ := [2640759497527,2631124032967,2620881196711,2545403078557,1855052973799,1561849911367,1561654952551,1555955219089,1506001708999,1320219079579,1315077040807,781074533461,780919878631,780901132591,777980499559,660189757219,657540941767,655216432807,636582869047,463763126287,392082955837,390537344839,390533595631,330175096039,328769143039,327570333781,317052868039,194482822801,164385118279,163804928341,163785244999,97241489509]
private theorem checked43 : block43.all inventoryRow = true := by decide +kernel
private def block44 : List ℕ := [82543656847,81902542279,81892231957,48801722149,41111159239,41096162407,40946194087,35652312391,131071,4413580914697,4397978222857,4397207525377,3843890774593,3828917223553,2621360100553,2526847423873,2273429509633,2215680675601,2207596216321,2199002152993,2135673626491,1556448071137,1310441435521,1310277858913,1305495602407,1263583028737,1107705531277,1103391198241,655346218243,655216457953,655200729433,652750226017]
private theorem checked44 : block44.all inventoryRow = true := by decide +kernel
private def block45 : List ℕ := [553920070597,551697630721,549747294241,534113145361,389111919481,328969991131,327673174657,327670028953,277027340257,275847701257,274841862403,266017376257,163177234663,137924309377,137437511683,137420996737,81588682867,69256736761,68718821377,68710170691,40946187187,34493561857,34480979041,34355150881,29913416833,20475518407,37657,4909268943367,4890142275241,3024289063447,3000586843879,2545351898077]
private theorem checked45 : block45.all inventoryRow = true := by decide +kernel
private def block46 : List ℕ := [2536053706951,2527099173607,2454335908159,2445676906951,1500476566759,1268031955999,1263549266719,1263327843559,1104358667431,1100056731751,753122790751,725969081191,653161531111,636570158167,634247474407,631778380231,613583948797,447171113479,376492840807,376445844871,375071891569,363030312679,318246348859,317006831047,188282476981,188245196551,188240677711,187536642439,159142511299,158503999207,157943663047,153451936087]
private theorem checked46 : block46.all inventoryRow = true := by decide +kernel
private def block47 : List ℕ := [111792750127,94513835677,94141257319,94140353551,79590592519,79251679519,78962699701,76427404519,46881195121,39625971559,39486113461,39481368679,23440616389,19897619887,19743075559,19740590197,11763933829,9910079719,9906464647,9870313927,8594193511,5882663569,4935740647,32887,4431260384209,4430719721929,4287413435497,4270709536231,2641203346777,2620503479689,2222932997107,2214812604841]
private theorem checked47 : block47.all inventoryRow = true := by decide +kernel
private def block48 : List ℕ := [2206992339337,2143445973169,2135883804841,1310411685769,1107410758609,1103495890129,1103302514569,964469912521,960712901641,657724970641,634010812681,570425771401,555936022297,553907552137,551751217321,535861468627,390528093289,328802614537,328761571561,327561656479,317045380489,277934186869,276851678377,164432796571,164400238441,164396292001,163781436649,138983980909,138426348937,137936990377,134014229017,97631998657]
private theorem checked48 : block48.all inventoryRow = true := by decide +kernel
private def block49 : List ℕ := [82541798707,82216414729,82215625441,69508877929,69212894929,68960520091,66746369929,40942769311,34606562569,34484420251,34480276489,20471401099,17377194817,17242226569,17240056027,10273800139,8654773129,8651615977,8620044457,7505569801,5137508479,4310531977,1238425759,19531,4581972736717,3137287322677,3136363779811,3112537170733,3112528264597,3112350141877,3112342641973,3024214551277]
private theorem checked49 : block49.all inventoryRow = true := by decide +kernel
private def block50 : List ℕ := [2631646138717,2631325049077,2546218013461,2536297867003,1568563340101,1556270059957,1320160074391,1315337518933,1310693203381,1272954155197,1268463118933,778230018997,657671405917,655346435677,655231593397,572781398773,570550177333,390611074333,376527660853,338765644213,330160441861,328955769781,327675161173,318238524151,231927636757,195269980981,195245606293,194532998227,188287570357,165060133297,164417250901,97653691423]
private theorem checked50 : block50.all inventoryRow = true := by decide +kernel
private def block51 : List ℕ := [97634355733,97632012013,97266860437,82540095817,82208928181,81918306901,79588649221,57981894541,49020095191,48826855477,48826386733,41280077077,41104298077,40954417183,39639473077,24315177043,20552217397,20479679263,20477218357,12157598287,10320004621,10239849397,10238560351,6101425807,5139914677,5138039701,5119289941,4457423413,3051074227,2559947701,735478867,642315997]
private theorem checked51 : block51.all inventoryRow = true := by decide +kernel
private def block52 : List ℕ := [16447,4581972739801,4432203561811,4413610688827,3858466315129,2641900803649,2641123090807,2621058770521,2621051270689,2620901274049,2620894958401,2546682541849,2216101789129,2215831400449,2144163005857,2135809278511,1320882763537,1310530627009,1111703074267,1107642013921,1103731048897,1071951102889,1068169213921,655345303489,553823235529,551865384649,551768676289,482337600001,480458694721,328932483721,317072880961,285273593281]
private theorem checked52 : block52.all inventoryRow = true := by decide +kernel
private def block53 : List ℕ := [278027176657,277012725697,275934328801,267987763387,195305608609,164436300097,164415774241,163815688999,158556431809,138996672589,138455303137,82233898051,82217615521,82215641881,81908148769,69506781829,69227906497,68983175137,67021376977,48826389817,41279683867,41116957249,41116562521,34761836449,34613813449,34487599171,33380288449,20475741991,17306964289,17245880131,17243807809,10237879219]
private theorem checked53 : block53.all inventoryRow = true := by decide +kernel
private def block54 : List ℕ := [8690446777,8622948289,8621862787,5137993459,4328307649,4326728737,4310939617,3753583681,2569300999,2155724737,619344679,540892489,321226357,16381,4563585787723,4414417616953,4395899355121,3842982714667,2631299146627,2630524554661,2610540750283,2610533280547,2610383885827,2610377595523,2536462985227,2207208816667,2206939513027,2135558715811,2127238511053,1315582206451,1305271611907,1107241932241]
private theorem checked54 : block54.all inventoryRow = true := by decide +kernel
private def block55 : List ℕ := [1103197168483,1099301897731,1067649481147,1063882768483,652715474947,551600803867,549650809627,549554489347,480402032323,478530666883,327612513883,315800502403,284128821763,276911484211,275901104131,274827034723,266912358001,194521868707,163776435331,163755991843,163158314677,157920162307,138438894247,137899697251,81903902473,81887685283,81885719563,81579460387,69227858767,68950102531,68706353251,66752427571]
private theorem checked55 : block55.all inventoryRow = true := by decide +kernel
private def block56 : List ℕ := [48630454891,41114033041,40951959427,40951566283,34622341027,34474912027,34349204233,33246337027,20393575093,17237513347,17176674313,17174610307,10196795737,8655572971,8588345347,8587264201,5117375257,4310938627,4309366051,4293640291,3738520963,2558990677,2147074051,616859317,538721947,319937311,269418307,8221,4464454143817,4445460427627,4429235922403,4429103482093]
private theorem checked56 : block56.all inventoryRow = true := by decide +kernel
private def block57 : List ℕ := [4413582020347,4304815428091,4286351275837,3718217811331,3136142895511,2641092657667,2640455365747,2640320163181,2639999050921,2630660011363,2630339293711,2629861324771,2546038693411,2545351927513,2290289894443,2215428070873,2206134460561,1928646657547,1320548823907,1320160085701,1310130975403,1310127226627,1310052251107,1310049094243,1272954166507,1107714039547,1107578886307,1071755582851,1067579988973,660240603091,655066108387,555682554481]
private theorem checked57 : block57.all inventoryRow = true := by decide +kernel
private def block58 : List ℕ := [553652641603,551697753571,535812611227,533922241603,327573037027,276827434747,275848806907,275800467427,241095483043,240156316003,164416243003,158488244323,142593434083,138971327251,138464255971,137925221443,133953146641,97623117187,82193155171,82182895363,81882943957,79254114787,69477208327,69206605891,41104449193,41096310403,41095323883,40941624067,34742825647,34603430371,34481101891,33500501011]
private theorem checked58 : block58.all inventoryRow = true := by decide +kernel
private def block59 : List ℕ := [24405773131,20633567281,20552228707,20552031403,17375634307,17301645307,17238557353,16685070307,10234758613,8650851427,8620318633,8619282787,5117383417,4343902411,4310163427,4309620841,2568215737,2163495907,2162706691,2154814531,1876221283,1284259957,1077534691,309578197,270364027,160564351,135210787,4446677152069,2640801880897,134668201,4428833126287,2630204633731]
private theorem checked59 : block59.all inventoryRow = true := by decide +kernel
private def block60 : List ℕ := [2214887901847,8191,4448162497507,4429238093017,4413072794113,4412940837103,4397476016137,4289106333961,4270709560927,3704649324001,3124698510781,2631454805857,2630819839537,2630685130351,2630365189891,2621060230273,2620740682981,2620264458241,2536747711681,2536063451923,2281932188953,2207343550483,2198083854331,1921608657337,1315729888897,1315342569271,1305350057113,1305346322017,1305271620097,1305268474753,1268308913497,1103671779337]
private theorem checked60 : block60.all inventoryRow = true := by decide +kernel
private def block61 : List ℕ := [1103537119297,1067844541921,1063684185583,657831258961,652675646977,553654762651,551632257313,549684503041,533857328617,531973857313,326377660417,275817238537,274842181897,274794018817,240215679553,239279939713,163816256713,157909890433,142073083393,138464194321,137958973441,137421905953,133464326011,97266871777,81893216641,81882994273,81584137447,78964901377,69223672717,68954057761,40954451203,40946342113]
private theorem checked61 : block61.all inventoryRow = true := by decide +kernel
private def block62 : List ℕ := [40945359193,40792220257,34616042437,34477155841,34355273761,33378251281,24316711801,20558271451,20477229697,20477033113,17312227297,17238508297,17175650563,16624183297,10197410023,8619282817,8588861443,8587829377,5098709107,4328050681,4294434817,4293894211,2558843827,2155600897,2154814561,2146951201,1869374593,1279573447,1073602561,308448487,269377417,159978421]
private theorem checked62 : block62.all inventoryRow = true := by decide +kernel
private def block63 : List ℕ := [134717377,4430450377399,2631165090187,134176771,4412671467877,2620606514401,2206805352637,67338211,2535755011627,2214551745157,1315182599041,1107511556317,1103067234391,7927,4909974136987,4908182761819,4908052727311,4304796009979,4286481548449,4270837265161,4270709561191,4255743179089,4150866305617,4133062469719,3585246635497,3023987925157,2546641709929,2546027208889,2545896841447,2545587212827,2536582156681,2536272908557]
private theorem checked63 : block63.all inventoryRow = true := by decide +kernel
private def block64 : List ℕ := [2535812032777,2454987072457,2454324866731,2208384380641,2136199771051,2127238519507,1859674255489,1273323260809,1272948424687,1263277976161,1263274361449,1263202067209,1263199023241,1227430687009,1068099889489,1067969569609,1033427381737,1029401115751,636629030617,631639586569,535810194547,533852875561,531967898377,516650841649,514828075561,315858346249,266927511889,265983881809,265937271049,232473408841,231567828361,158536377361]
private theorem checked64 : block64.all inventoryRow = true := by decide +kernel
private def block65 : List ℕ := [152820376201,137493997321,134001424537,133512487177,132992729641,129162704467,94131912169,79253757577,79243864681,78954640159,76419823369,66992559349,66731634217,39634468891,39626621161,39625669921,39477466729,33500350189,33365939977,33247986217,32302453657,23532972097,19895668147,19817238409,19817048161,16754245609,16682902609,16622070811,16088377609,9868742431,8341479049,8312038171]
private theorem checked65 : block65.all inventoryRow = true := by decide +kernel
private def block66 : List ℕ := [8311039369,4934375179,4188555457,4156023049,4155499867,2476371019,2086124809,2085363817,2077753897,1809123721,1238332159,1038999817,298507039,260695249,154822237,130375369,4909545270433,4287654760303,2546361331939,129852187,4889843805859,4270448873869,2536143064297,2135678919589,65167867,2454026367619,2143175642029,1272793610377,1071815908549,1067514829327,64930057,2445071156449]
private theorem checked66 : block66.all inventoryRow = true := by decide +kernel
private def block67 : List ℕ := [2135354784559,1268148943267,1067904647479,1063619263717,533789998597,4111,4579685658811,4464454147927,4448688652033,4429778907121,4429759963633,4414117773073,4288586776561,3123330206833,3111745079953,2709604798903,2640455369857,2640320175511,2630981060593,2630171226481,2620897969783,2620573192561,2546348388691,2545419368467,2545351931623,2232498599347,2223000586057,2214887346673,2214821118463,2207059443577,2152669532281,2143436333167]
private theorem checked67 : block67.all inventoryRow = true := by decide +kernel
private def block68 : List ℕ := [1859335047121,1568262187501,1320706959697,1320388274977,1320320665471,1320160089811,1315490002033,1315329623701,1315090610161,1273174196401,1272830771683,1145284242313,1107848777443,1103201407051,964440628777,660354727537,660160334791,655145169673,655143295057,655105802737,655104224113,636554504137,553924390777,553856805937,535942975441,533854924543,330160457281,327572895217,277875073771,276859993873,275882430961,267938893657]
private theorem checked68 : block68.all inventoryRow = true := by decide +kernel
private def block69 : List ℕ := [266993593873,163806441457,138430553977,137941180537,137917007857,120562404913,120092764273,82218121273,79253761393,71305389553,69494115841,69240549361,68970999313,66984720331,48817496017,41101576561,41096446033,40946452087,39631877617,34742829757,34607512081,20554724563,20550654673,20550161353,20473302097,17373525877,17303819761,17242648081,16752288001,12204370921,10318038571,10277364337]
private theorem checked69 : block69.all inventoryRow = true := by decide +kernel
private def block70 : List ℕ := [10277265673,8688873937,8651874937,8620327123,8343549937,5118001783,4325951857,4310683603,4310165617,2559002947,2172215401,2155343857,2155072531,1284264067,1081879537,1081484881,1077538321,938224753,642208087,538832881,154807927,135198457,80291941,3023553622237,2640561063667,67613617,2546125975369,2223609022279,1320561553627,67342291,2535908652187,2214685924117]
private theorem checked70 : block70.all inventoryRow = true := by decide +kernel
private def block71 : List ℕ := [1315262285521,1107578660077,33796531,4429745114701,1272675967867,1111466514997,660080046961,555851545357,553620974311,33673201,4413580128271,1268031730057,1107410561287,657671288731,553823136847,551600705581,276827385421,32587897,4271328247687,1227162437329,1071718168639,636474216307,535973141959,533822340757,267905101237,266927464327,1783,4582205521549,4579685661139,4564375913809,4562958910219,4546859211871]
private theorem checked71 : block71.all inventoryRow = true := by decide +kernel
private def block72 : List ℕ := [4546334592649,4417551041641,4416477818281,4415892477211,3858935544073,3857762529769,3843445503349,3828963342601,3828952387849,3828466730743,3720043891483,3720042982153,3704649330409,3345317203849,2709604686433,2291238642313,2290399833529,2290289890183,2289850159591,2281904230789,2281757989129,2281703215369,2273442647689,2273166211369,2208776051263,1986275730883,1936298162431,1929460439449,1921259010313,1921250794249,1914466550569,1860021946633]
private theorem checked72 : block72.all inventoryRow = true := by decide +kernel
private def block73 : List ℕ := [1354633363849,1349608727209,1175194686559,1145203581721,1145144945983,1141094437129,1140743200393,1136721255199,1136580394633,1104388026523,1103985097051,1103955848719,968266845691,964147420321,960628591369,960599867239,957233516881,933643827793,929639256151,806420430313,680177932453,572809659241,572671441081,572642117863,572572473883,570546989449,570477431053,570373767433,552194014153,552045065899,496726296289,480489995179]
private theorem checked73 : block73.all inventoryRow = true := by decide +kernel
private def block74 : List ℕ := [478474363603,418291812481,286405370761,286321059823,284145910369,284145097321,284128836361,284128151689,276082870561,240244998481,240215685961,232446199273,231540581479,143195352793,142073089801,120518427763,120078172969,119654189833,116208963121,115798972969,71045216521,60039328081,59827079761,59816595721,52289654089,52085964169,35659185169,34373499529,30926176009,30140600473,30030625033,29913717289]
private theorem checked74 : block74.all inventoryRow = true := by decide +kernel
private def block75 : List ℕ := [29052239443,21172852201,17826346633,17824121449,17759066911,17188917001,15068466421,15009777193,8914880539,8913115369,8912901409,8879566441,7535148781,7504916233,7478385193,7265708953,5293211713,4475082163,4457441161,4457398369,3768489961,3752442961,3738760219,3618717961,2219751199,1876227721,1869605659,1869381001,1109876491,942121153,934803721,934686043]
private theorem checked75 : block75.all inventoryRow = true := by decide +kernel
private def block76 : List ℕ := [557003851,469226761,469055593,467343913,406921609,278534911,233699593,67142431,58637521,2208113128297,34823773,4564386750883,1311358819861,1145249422651,29325001,4581063681217,3843657206071,1104291562657,964411307887,572746594531,29207323,4562680377091,3828233032933,1099860162211,960541231501,570448225513,480372841381,14658043,4579128659071,3857513202181,3856106030053,3842034308773]
private theorem checked76 : block76.all inventoryRow = true := by decide +kernel
private def block77 : List ℕ := [3345302547589,2289835503331,1921244354053,551977925251,482059060141,286286237833,241080833221,240113402383,14604553,4562418543541,3843436399351,3842034362263,3828013991383,3333094899319,2281479456001,1914233366263,549963652321,480299934511,285241524643,240201083191,239237182693,120064030213,14133841,4415369526877,3719560534447,3718203685711,3704635198351,3225667594543,2207946239497,1852536673711,532238050537,464819628967]
private theorem checked77 : block77.all inventoryRow = true := by decide +kernel
private def block78 : List ℕ := [276048048571,232459282927,231526449421,116194306861,115770291631,7329913,4562702254501,3873060059983,3842978097031,3842494322773,2289842831461,1928991214471,1928287542823,1921250826343,1672854734599,1145057019121,960739026823,276022533841,241058848831,143160530803,120555079111,120071304853,60259214773,60039317383,58104220351,991,4909399346083,4908167358667,4891356298273,4417325956513,4416477819073,4289629975651]
private theorem checked78 : block78.all inventoryRow = true := by decide +kernel
private def block79 : List ℕ := [4288586779681,4288195651801,4288048886683,4288048880737,4272938810401,4272400976863,4272156411937,4271891523583,4271867079577,4271380102177,4271378199457,4270842399451,4255500768091,4255013760961,4135236674791,4135235663971,4134699370447,4133728204321,4133710526863,3585698917417,3585683214031,3226074515161,3023633913187,3012601437217,2546811930373,2545411379803,2536902148393,2536114570963,2527166280967,2526874695073,2455296176257,2454699673537]
private theorem checked79 : block79.all inventoryRow = true := by decide +kernel
private def block80 : List ℕ := [2454374338147,2144814988321,2144163021313,2136205548973,2128156294177,2128150205473,2127880274911,2067618337891,2067617832481,2059061966593,1859343437473,1506011354041,1273481488801,1273015274833,1272954167791,1272709763407,1268293377853,1268212096033,1268181652513,1263590389153,1263436744513,1227648382951,1103981631691,1076203858087,1072403418673,1067845024801,1067840458273,1064069742913,1033809169441,752911757473,750119040193,653178875143]
private theorem checked80 : block80.all inventoryRow = true := by decide +kernel
private def block81 : List ℕ := [636509674417,636477084391,634225792033,634030572961,631795156423,631716865441,613824191971,613600241827,613583985463,538167383107,535877786617,533922004513,533906039503,532035005737,518923742761,516697982527,448212364801,378046175581,318370371457,318293549137,318277251151,318238542691,317112768673,317074107781,317016491041,306912096481,306829310323,276082871353,267058656883,265938359131,232488606937,159185486497]
private theorem checked81 : block81.all inventoryRow = true := by decide +kernel
private def block82 : List ℕ := [159138626071,157929667513,157929215617,157920177697,157919797153,153448191097,133529328937,133513036897,129194718721,128691371983,79588667761,78964908577,66984723451,66740027713,66504375841,64589502217,64361627713,39487274017,33370148137,33252179497,33246352417,29062841953,28949630113,19819547113,19104956833,17188917793,16752291121,16691166241,16626188353,16147374811,11767973377,9907969441]
private theorem checked82 : block82.all inventoryRow = true := by decide +kernel
private def block83 : List ℕ := [9906732673,9870575047,9553682977,8375126317,8342506561,4954933603,4953952513,4953833593,4935305857,4188072037,4171268641,4156522561,4038316081,2941992601,2487272251,2477467297,2477443513,2094544897,2085625897,2078020963,2011300897,1233748423,1042816417,1039135843,1039010977,616874707,523635481,519568417,519503011,309585427,260798497,260703361]
private theorem checked83 : block83.all inventoryRow = true := by decide +kernel
private def block84 : List ℕ := [259752001,226168993,154811047,129891361,37318087,4891318981177,32591017,4271737189207,1227279927169,19355221,4417306602283,3023614558957,2536908171691,728859557197,636535153027,16298977,4289352880159,4287788178367,4272141160447,3719801427871,2546177290009,2136323214367,613770576889,536024456599,318335319787,16233571,4272140179357,4270581756541,4254997528381,3704874274333,2535959760907,2127750384541]
private theorem checked84 : block84.all inventoryRow = true := by decide +kernel
private def block85 : List ℕ := [611307583147,533873449477,317057875201,266993542237,8147011,4304807289301,4271371956157,4270834253431,2545101795367,2144024443837,2143242330781,2135421200221,1859335291453,1272701617387,1067836878781,306791993227,267930750757,159119271841,133993889917,133456187191,8117281,4289098224871,4255784903647,4255249163101,2535814232557,2136200488927,2135421229951,2127628640191,1852550221663,1268057285977,1063940137951,305672450617]
private theorem checked85 : block85.all inventoryRow = true := by decide +kernel
private def block86 : List ℕ := [266953020247,158538615211,133504920607,132969180061,66732167101,7855657,4889965802389,4150858457887,4118618841559,4118100368197,2454083679829,2067349685719,2066595542647,2059054111927,1792841607511,1227187169569,1029648818647,295820475649,258348991759,153428836867,129201990679,128683517317,64581356197,64345686487,4074001,4287018290287,4271887450573,4271374126447,2535971920477,2152665462391,2135945762287,2135676878221]
private theorem checked86 : block86.all inventoryRow = true := by decide +kernel
private def block87 : List ℕ := [1272705690397,1072142621167,1071751517071,1067840476111,929780730223,636428214217,533983385071,153414655657,133981670887,79569313531,67005094447,66736210381,33492362221,33370142191,32294605927,1766953,4434806423533,4417324190551,4417281783679,3734573551351,3718670974351,3705111377029,3586149499351,2199773438209,1859341671511,1852779208069,1852556571991,1099887602581,933642062623,926390487511,926273868613,551990816341]
private theorem checked87 : block87.all inventoryRow = true := by decide +kernel
private def block88 : List ℕ := [465003720151,464834092663,463137817783,403259314519,276028096801,231596296663,66538149121,58109783311,34510359043,29061075991,28944457093,14526120613,14473112023,14006636431,7263943783,19,4581093006199,4564637930989,4562970572803,4546865376019,4434808190467,4417551976837,4417532771257,4415940598579,4406850720457,4406849607133,4399808158189,4247283096799,3710319599689,3709678765447,3708942755797,3696316210417]
private theorem checked88 : block88.all inventoryRow = true := by decide +kernel
private def block89 : List ℕ := [3696105038413,3695906910517,3695176601323,3681714446317,3591621130387,3577647356149,3577552372717,3577333434919,3576777323767,3576659449819,3562618879219,3448353314509,3218241622399,3149703629503,3124667756053,3124459974637,3124089957997,3124088088967,3123939996013,3123605155213,3113079536923,3113067708397,3112696534657,3112687694527,3112687646989,3112501995937,3111942232339,3111920187589,3111752582509,3111650467579,3100957515757,3100576017607]
private theorem checked89 : block89.all inventoryRow = true := by decide +kernel
private def block90 : List ℕ := [3100019494687,3012755668333,3011656489453,3011655958783,3011551516429,3011276798317,3001032900589,3001010004373,3001009289023,3000665961037,3000655115533,3000586881517,3000288073837,3000276326023,3000097698853,2915587501117,2903953438597,2903953288003,2709266728813,2699388740077,2642060201197,2630901065869,2630178729037,2630101254637,2621540662669,2621060566717,2621051287117,2620573152877,2620573116397,2612715384133,2612704207117,2612386099693]
private theorem checked90 : block90.all inventoryRow = true := by decide +kernel
private def block91 : List ℕ := [2611319570413,2611018858477,2610842045389,2610533296909,2546348250373,2546027216797,2537057416813,2537057414989,2527180629637,2526543919117,2454401084227,2350379212843,2291103678109,2282188868077,2281703217133,2281693219447,2273166213133,1979266638403,1854839382733,1848277852357,1848048071677,1847929634797,1841198746477,1840972269517,1840967010469,1795810565203,1788329724919,1608627121669,1602957643117,1568627986927,1562619379693,1562539999213]
private theorem checked91 : block91.all inventoryRow = true := by decide +kernel
private def block92 : List ℕ := [1562429252773,1561963326907,1561859909299,1556539768813,1556445132397,1555971964909,1555825233799,1555777046797,1550478757147,1550288008813,1550199291733,1550199245677,1550098767103,1506300709357,1505822613079,1505811905287,1500515710957,1500505002253,1500327557719,1500327182317,1355049104119,1354637701147,1354636414543,1320709463239,1320227374567,1315330535917,1310755350547,1310610315757,1310530643437,1310281871839,1305660096493,1273483897453]
private theorem checked92 : block92.all inventoryRow = true := by decide +kernel
private def block93 : List ℕ := [1273483297357,1273323268717,1268528397709,1268060997253,1268060545357,1263431322733,1263429801973,1145342614693,1140846609733,1136583648589,1136580396397,1104387760837,927579989797,927419378959,924148170733,923978954149,920597639707,894164862469,784361622217,781024990189,781021650217,780984690847,780901288789,780835051597,778222217197,778170427453,778134728467,778127376493,778078820587,778078195639,777985243117,777982654747]
private theorem checked93 : block93.all inventoryRow = true := by decide +kernel
private def block94 : List ℕ := [775144005613,753186059317,753168920557,753149907637,753005752813,752911306549,752905952653,750252501079,750163778869,677524552069,677316615043,674926616557,660354731629,657785219053,657725266453,657705098599,655066116589,655025507167,655023639733,636741949933,634264354189,634264317139,634032671647,634032381517,634030573933,634030272517,631791429253,568357410157,548539141147,447094303717,390524377039,390462516877]
private theorem checked94 : block94.all inventoryRow = true := by decide +kernel
private def block95 : List ℕ := [389131973287,389114277067,389085955933,389039410303,388990327717,387814681399,387620059117,387572926957,387478237987,378055493317,378046176553,376502838739,375126250549,375071929207,375012212359,338765460463,337422305167,330177365767,330177365197,330177346273,328972009453,328970122183,328872632917,328852549309,327542943757,327532747027,317090970949,315858354157,284180060149,274988009869,231034731547,223591512973]
private theorem checked95 : block95.all inventoryRow = true := by decide +kernel
private def block96 : List ℕ := [200369705677,195327129997,195317421757,195305625037,195279952237,195255622357,194565986653,194542977919,194496494989,193907340709,193808874349,193774911469,193750946047,188297184109,187506256783,165088682893,164446304749,163816290247,163806445549,163786293427,163785900013,163188678637,163158952909,158566088533,158566049659,157928875843,142645477357,142636179859,115060766827,107774635237,97639999213,97637010817]
private theorem checked96 : block96.all inventoryRow = true := by decide +kernel
private def block97 : List ℕ := [97634999629,97592197987,97271488969,97265922349,97248221797,97230441103,96892815853,96887455117,94125719047,94102098703,93779787757,84691415917,84675154957,82243157959,82223157229,82215658309,82212844447,82212844333,81923145709,81912834067,81908145133,81903066547,81902597893,81893261293,81893224813,81882952159,81588813919,81579476749,79283044219,79283024839,79272742723,79254122989]
private theorem checked97 : block97.all inventoryRow = true := by decide +kernel
private def block98 : List ℕ := [79253784067,68747002453,68746701379,61852084549,57970781383,57759260653,48828886657,48802034527,48638890837,48623790967,48452229403,48446638957,47074296013,47062859533,47056622023,41121578989,41109079117,40956514057,40802189293,40802072557,40796897299,39641522119,39641512429,39477474637,35648360557,28874082469,24415891309,24406952797,24405781219,24401095363,24316421977,24314863597]
private theorem checked98 : block98.all inventoryRow = true := by decide +kernel
private def block99 : List ℕ := [24314279917,24226253677,24223307917,23537153659,21166146319,20633575483,20560711357,20473315309,20473227757,20400933517,19820761069,14435240557,14381697037,12523106587,12203515453,12202890619,12159727597,12155984749,12113126107,12111625069,11768576839,11764283143,11763971467,10318042663,10274145253,10236647917,10236341827,10200469333,9949092949,9906419443,8593375309,7248110329]
private theorem checked99 : block99.all inventoryRow = true := by decide +kernel
private def block100 : List ℕ := [6103972813,6102499933,6102187459,6101445319,6079861357,6079120129,6078015469,5884288429,5882701207,5293213477,5120196247,5098717279,4457400133,3051992173,3051093739,3027914917,3027906253,3027732973,3027725677,2941993573,2560098133,2559785773,2476992589,2467342147,1525917949,1513958893,1284268159,1279576717,1275058669,1238345653,1233976717,757071853]
private theorem checked100 : block100.all inventoryRow = true := by decide +kernel
private def block101 : List ℕ := [639790933,637529173,637417453,557208877,555038317,379991317,366290797,329555437,321184189,320012269,318766477,309586399,225622093,189961069,189937357,189244123,183168493,160572553,159947149,94998727,94979917,94977637,94622413,80296033,79973869,79691149,77424829,56405509,47687359,47499373,47498917,40157773]
private theorem checked101 : block101.all inventoryRow = true := by decide +kernel
private def block102 : List ℕ := [39986773,39840967,38561773,23654107,19993453,19922887,19920493,11827063,10039429,9961453,9960199,5935543,3694739000011,3136287501313,3111928032841,3111536287003,5000173,3112492688521,2642046411643,2621525701651,2621195690233,1562039044681,4998349,3111357290473,2641082626459,2620569402163,2620239511129,1561469232553,1315400511283,4980109,3100003309993,2631444774619]
private theorem checked102 : block102.all inventoryRow = true := by decide +kernel
private def block103 : List ℕ := [2611006407283,2610677720089,1555771111273,1310600345203,1310122254739,4336237,4562965824019,4546861039801,4546314673939,2699207799049,2291228604667,2273432688019,2273146496377,1354627430089,1141154482579,1140738203827,1136575416307,2968123,3695173633219,3123317247301,3112293638479,3111919654981,1847588300671,1568329480093,1556148303301,1555952407183,927232720831,781112025541,780827085733,777977687653,677393935429,2490349]
private theorem checked103 : block103.all inventoryRow = true := by decide +kernel
private def block104 : List ℕ := [3100367458597,2620561878163,2611312721977,2610998938003,1550184974473,1315877998459,1305657606163,1305493243129,777977556553,655377675283,655138601779,652747866739,568354919827,389034849733,715483,3577367062639,3576658734469,3576572876509,3563196206341,3023707714681,3011575984933,3000929597893,2915586785653,2124062252413,1795762877863,1788683889061,1788666717469,1512221257861,1505781910861,1500291294319,1452120685861,890742707299]
private theorem checked104 : block104.all inventoryRow = true := by decide +kernel
private def block105 : List ℕ := [752893459621,750236155759,750146004901,445371711391,378054777853,375118435621,375071213743,223514742751,188291514661,188222828293,187535964613,163289676709,111770607811,93779072293,624853,3124223134849,3123604530379,3123529548019,3111847296331,2640695637271,2630100629803,2620802817163,2546270351323,1855007974483,1568294175433,1562111879851,1562096883379,1320668680651,1315045003651,1310249881729,1268181028651,777912616909]
private theorem checked105 : block105.all inventoryRow = true := by decide +kernel
private def block106 : List ℕ := [657524688811,655203984769,655125253291,388956620881,330166701523,327602304811,327561064513,195202202641,164440689451,164380703563,163780844683,142605826219,97612661101,81900107563,23530089421,371089,4406625098383,3710129638639,3709666519567,3696126966313,3577463836783,3136142532643,3123927767119,1855420137037,1855052758927,1855008228247,1848070348303,1568261820523,1561969635439,1556447831119,1512184335199,1101655996279]
private theorem checked106 : block106.all inventoryRow = true := by decide +kernel
private def block107 : List ℕ := [931381808629,927710254063,927701347927,784321464463,780981663463,778133926477,753149988463,461988363817,390492130543,389113905997,389067148783,230994367453,196080087799,194557138543,194532646669,115927090333,97658378863,97622754319,97266508879,84691044847,57970410313,48639006319,13974098473,12204003943,312493,3710806563571,3124289701843,3123899710579,3112498090981,3012572204371,2640936779191,2630650759603]
private theorem checked107 : block107.all inventoryRow = true := by decide +kernel
private def block108 : List ℕ := [1562444062969,1562134694899,1562097195739,1556254826611,1320628854751,1315330223443,1310680327603,1273406162563,927701406523,784313993473,781222187731,781214687899,660474892531,657662455531,655264384249,634225480531,389039097829,328832321491,327671722489,327632348371,194519705161,165118488763,163836017491,163815392953,97621875721,82237845331,82207846003,81907852723,71318089939,48816718981,40958770003,11767548901]
private theorem checked108 : block108.all inventoryRow = true := by decide +kernel
private def block109 : List ℕ := [10276957291,6103300783,311239,3695915505433,3111752271289,3111363845017,3100007978863,3000483083833,2630338990693,2620094247769,1556174146987,1555866020377,1555828671697,1550009747353,1315329316573,1310051948089,1305420711769,1268296123849,923978642929,781166627779,778087229113,778079759377,657824479513,655023328513,652634880427,631680403513,387477926767,327512753593,326356811947,326317595833,193739119003,164455886449]
private theorem checked109 : block109.all inventoryRow = true := by decide +kernel
private def block110 : List ℕ := [163178561593,163158019819,97230129883,81907833913,81877954969,81579165529,71031898297,48620822863,40794406969,11720327023,10235716993,6078808909,5118947833,156199,4580814177817,4562970004057,3123908617057,3011276642137,2709275247577,2640455217769,2630820863449,2620579207417,2545109786179,1854839226553,1561669948249,1561475011897,1555775935183,1505828180953,1320066958213,1314925511929,780984534667,780829897657]
private theorem checked110 : block110.all inventoryRow = true := by decide +kernel
private def block111 : List ℕ := [780811153777,777890857273,660113687293,657465177049,655140935929,636509519209,463709689489,392037778339,390492345433,390488596657,330137051833,328731260833,327532589707,317016335833,194460413647,164366177113,163786054027,163766372953,97230284923,82534145809,81893105113,81882795979,48796099003,41106422233,41091427129,40941476089,35648204377,24400939183,20473159129,5881985743,5136916513,3050722669]
private theorem checked111 : block111.all inventoryRow = true := by decide +kernel
private def block112 : List ℕ := [2569004953,2558695819,155629,4564097911507,4546318854547,3112508877547,3000287918227,2699388584467,2630819692099,2621220495379,2611016213107,2535822194209,1848070563763,1555971116179,1555776891187,1550098611493,1500333126163,1315249781623,1310127097459,778134572857,777980500147,777961824667,775052184883,657704806303,655065960979,652750201459,634186774339,462017524219,390607157569,389067364243,389063629147,328932318643]
private theorem checked112 : block112.all inventoryRow = true := by decide +kernel
private def block113 : List ℕ := [327531657643,326337360697,315859482643,193750790437,163766373523,163188367417,163168758163,96875473033,82232962939,81594261523,81583990009,48618032713,40956417043,40941476659,40792072819,35518117267,24311895493,20398448659,5860521253,5118170923,3039589999,2559630163,2549358649,1279426009,150613,4416994767979,4399788738859,3012191169859,2903587147819,2612385949099,2546027066203,2536737256363]
private theorem checked113 : block113.all inventoryRow = true := by decide +kernel
private def block114 : List ℕ := [2526861863179,2454091384873,1788506331211,1505821393963,1505633428939,1500138163021,1451976644011,1272858627631,1267901050123,753054908929,752905802059,752887728499,750071867851,636506653591,633952859563,631711738123,613746619483,447126469843,378017694793,376527529771,376523915059,318330666571,316975149571,315819345409,305679174571,187506106189,158488101931,157928725249,157909748011,93753128401,79582553683,78964437931]
private theorem checked114 : block114.all inventoryRow = true := by decide +kernel
private def block115 : List ℕ := [78954497473,47051049361,39636371371,39621912523,39477324043,34373350699,23528311021,19740996523,5671633741,4953209731,2941622503,2477132011,2467191553,1238189473,1233671083,78109,3112322387683,2630180525563,2620882430203,2620423149283,2290685693347,2281762521187,1562144304187,1505821466467,1354802401507,1320388200979,1315570437859,1310448986947,1272709686289,927532424323,780929954659,780832474627]
private theorem checked115 : block115.all inventoryRow = true := by decide +kernel
private def block116 : List ℕ := [777982589653,753005674723,660113765383,657542729539,390539766697,390462438787,390453065707,388992739843,330096991663,328772575459,327610313539,318293472019,231883047499,196042732849,195269922403,195268047787,165088604803,164385623803,163786215337,158527448803,97242033877,82193085283,81902988457,81893146723,48621055993,41272092619,40951533283,40946378089,24401017273,20555711203,20548212739,20473228099]
private theorem checked116 : block116.all inventoryRow = true := by decide +kernel
private def block117 : List ℕ := [17826270307,12201953653,10237824739,2941350613,2568770683,1525546879,1284658723,1279503529,642134089,639790819,619170043,33877,4564654971139,4564098033259,4416477786187,4399271048101,2720711703067,2699388706219,2289850127497,2281485286411,2273429606827,2207970299299,2200180486411,1349859113899,1140747233539,1136714515459,1136515318699,993503427691,989633319211,677524518211,653096491051,587597344171]
private theorem checked117 : block117.all inventoryRow = true := by decide +kernel
private def block118 : List ℕ := [572671408987,570581875627,568360628491,551992549417,402284191819,338700586027,338658307531,337422271309,326589423019,286300861999,285185766667,169382730241,169349192011,169345126771,168711762379,143167826839,142593408427,142089318667,138048470107,100571022547,85026561097,84691382059,84690569011,71601309259,71296416259,71036444161,68755641259,42175272781,35648326699,35522507521,35518239019,21087653329]
private theorem checked118 : block118.all inventoryRow = true := by decide +kernel
private def block119 : List ℕ := [17900301907,17761270699,17759034817,10583073169,8915308459,8912056267,8879534347,7731510571,5292163309,4440292267,1275706189,1114112899,661651687,557175019,554939137,278502817,4580535831199,4562154645277,277486507,4563820580629,4545506471167,2281216574047,268542979,4416726375613,4399002538999,2207691830359,2199635540989,139268347,4580118127789,2720050085257,2290546503109,2281354792207]
private theorem checked119 : block119.all inventoryRow = true := by decide +kernel
private def block120 : List ℕ := [1144925080687,1140747030277,1103980186669,18829,4417283531803,3024524243443,3023633895349,3000663682747,3000655096723,3000483376243,3000476145907,2915515630843,2537057249803,2536747701043,2454699655699,2445136067677,1512184687459,1500333262963,1272709745569,1268060526547,1263583140979,1227200542123,1222870926547,750258206323,634032814603,631791410443,631680695923,552193997107,550042972147,376571395147,362994179827,326589438067]
private theorem checked120 : block120.all inventoryRow = true := by decide +kernel
private def block121 : List ℕ := [318293531299,317132158579,315897578707,306800121409,223591494163,188251419379,188227920787,187540925893,181519976563,159127400023,158507624659,94143738457,94125097747,94122838267,93770811283,79573368703,79254104179,78973928659,76728005539,55897859419,47258172769,47071878643,47071426747,39796353043,39626892043,39482398297,38214717043,23441220037,19813511923,19743581017,19741208563,11720619433]
private theorem checked121 : block121.all inventoryRow = true := by decide +kernel
private def block122 : List ℕ := [9949074139,9871799923,9870557209,5882123113,4955171443,4953363859,4935288019,4297210867,2941409893,2467935859,709043653,619229323,367749199,309680563,308437849,154793209,3023266164979,2545883908423,2535667556629,154228339,3012233689009,2536593491533,2526414421159,1267911174919,149257483,4908630843421,2915147900473,2454837822901,2444986829023,1227045767743,1222568043253,77406019]
private theorem checked122 : block122.all inventoryRow = true := by decide +kernel
private def block123 : List ℕ := [2914878457483,2545651746853,1511816957089,1273096794493,1267987997239,636354882199,634032701629,613597512613,33572107,4400329636597,1264224833299,1104085882909,655696821817,552160443829,549944684767,275996291647,274989128437,266126092189,138014931877]
private theorem checked123 : block123.all inventoryRow = true := by decide +kernel
private def combined1_3 := block1 ++ block2
private theorem valid1_3 : combined1_3.all inventoryRow = true := by simp only [combined1_3, List.all_append, checked1, checked2, Bool.and_self]
private def combined0_3 := block0 ++ combined1_3
private theorem valid0_3 : combined0_3.all inventoryRow = true := by simp only [combined0_3, List.all_append, checked0, valid1_3, Bool.and_self]
private def combined3_5 := block3 ++ block4
private theorem valid3_5 : combined3_5.all inventoryRow = true := by simp only [combined3_5, List.all_append, checked3, checked4, Bool.and_self]
private def combined5_7 := block5 ++ block6
private theorem valid5_7 : combined5_7.all inventoryRow = true := by simp only [combined5_7, List.all_append, checked5, checked6, Bool.and_self]
private def combined3_7 := combined3_5 ++ combined5_7
private theorem valid3_7 : combined3_7.all inventoryRow = true := by simp only [combined3_7, List.all_append, valid3_5, valid5_7, Bool.and_self]
private def combined0_7 := combined0_3 ++ combined3_7
private theorem valid0_7 : combined0_7.all inventoryRow = true := by simp only [combined0_7, List.all_append, valid0_3, valid3_7, Bool.and_self]
private def combined7_9 := block7 ++ block8
private theorem valid7_9 : combined7_9.all inventoryRow = true := by simp only [combined7_9, List.all_append, checked7, checked8, Bool.and_self]
private def combined9_11 := block9 ++ block10
private theorem valid9_11 : combined9_11.all inventoryRow = true := by simp only [combined9_11, List.all_append, checked9, checked10, Bool.and_self]
private def combined7_11 := combined7_9 ++ combined9_11
private theorem valid7_11 : combined7_11.all inventoryRow = true := by simp only [combined7_11, List.all_append, valid7_9, valid9_11, Bool.and_self]
private def combined11_13 := block11 ++ block12
private theorem valid11_13 : combined11_13.all inventoryRow = true := by simp only [combined11_13, List.all_append, checked11, checked12, Bool.and_self]
private def combined13_15 := block13 ++ block14
private theorem valid13_15 : combined13_15.all inventoryRow = true := by simp only [combined13_15, List.all_append, checked13, checked14, Bool.and_self]
private def combined11_15 := combined11_13 ++ combined13_15
private theorem valid11_15 : combined11_15.all inventoryRow = true := by simp only [combined11_15, List.all_append, valid11_13, valid13_15, Bool.and_self]
private def combined7_15 := combined7_11 ++ combined11_15
private theorem valid7_15 : combined7_15.all inventoryRow = true := by simp only [combined7_15, List.all_append, valid7_11, valid11_15, Bool.and_self]
private def combined0_15 := combined0_7 ++ combined7_15
private theorem valid0_15 : combined0_15.all inventoryRow = true := by simp only [combined0_15, List.all_append, valid0_7, valid7_15, Bool.and_self]
private def combined15_17 := block15 ++ block16
private theorem valid15_17 : combined15_17.all inventoryRow = true := by simp only [combined15_17, List.all_append, checked15, checked16, Bool.and_self]
private def combined17_19 := block17 ++ block18
private theorem valid17_19 : combined17_19.all inventoryRow = true := by simp only [combined17_19, List.all_append, checked17, checked18, Bool.and_self]
private def combined15_19 := combined15_17 ++ combined17_19
private theorem valid15_19 : combined15_19.all inventoryRow = true := by simp only [combined15_19, List.all_append, valid15_17, valid17_19, Bool.and_self]
private def combined19_21 := block19 ++ block20
private theorem valid19_21 : combined19_21.all inventoryRow = true := by simp only [combined19_21, List.all_append, checked19, checked20, Bool.and_self]
private def combined21_23 := block21 ++ block22
private theorem valid21_23 : combined21_23.all inventoryRow = true := by simp only [combined21_23, List.all_append, checked21, checked22, Bool.and_self]
private def combined19_23 := combined19_21 ++ combined21_23
private theorem valid19_23 : combined19_23.all inventoryRow = true := by simp only [combined19_23, List.all_append, valid19_21, valid21_23, Bool.and_self]
private def combined15_23 := combined15_19 ++ combined19_23
private theorem valid15_23 : combined15_23.all inventoryRow = true := by simp only [combined15_23, List.all_append, valid15_19, valid19_23, Bool.and_self]
private def combined23_25 := block23 ++ block24
private theorem valid23_25 : combined23_25.all inventoryRow = true := by simp only [combined23_25, List.all_append, checked23, checked24, Bool.and_self]
private def combined25_27 := block25 ++ block26
private theorem valid25_27 : combined25_27.all inventoryRow = true := by simp only [combined25_27, List.all_append, checked25, checked26, Bool.and_self]
private def combined23_27 := combined23_25 ++ combined25_27
private theorem valid23_27 : combined23_27.all inventoryRow = true := by simp only [combined23_27, List.all_append, valid23_25, valid25_27, Bool.and_self]
private def combined27_29 := block27 ++ block28
private theorem valid27_29 : combined27_29.all inventoryRow = true := by simp only [combined27_29, List.all_append, checked27, checked28, Bool.and_self]
private def combined29_31 := block29 ++ block30
private theorem valid29_31 : combined29_31.all inventoryRow = true := by simp only [combined29_31, List.all_append, checked29, checked30, Bool.and_self]
private def combined27_31 := combined27_29 ++ combined29_31
private theorem valid27_31 : combined27_31.all inventoryRow = true := by simp only [combined27_31, List.all_append, valid27_29, valid29_31, Bool.and_self]
private def combined23_31 := combined23_27 ++ combined27_31
private theorem valid23_31 : combined23_31.all inventoryRow = true := by simp only [combined23_31, List.all_append, valid23_27, valid27_31, Bool.and_self]
private def combined15_31 := combined15_23 ++ combined23_31
private theorem valid15_31 : combined15_31.all inventoryRow = true := by simp only [combined15_31, List.all_append, valid15_23, valid23_31, Bool.and_self]
private def combined0_31 := combined0_15 ++ combined15_31
private theorem valid0_31 : combined0_31.all inventoryRow = true := by simp only [combined0_31, List.all_append, valid0_15, valid15_31, Bool.and_self]
private def combined32_34 := block32 ++ block33
private theorem valid32_34 : combined32_34.all inventoryRow = true := by simp only [combined32_34, List.all_append, checked32, checked33, Bool.and_self]
private def combined31_34 := block31 ++ combined32_34
private theorem valid31_34 : combined31_34.all inventoryRow = true := by simp only [combined31_34, List.all_append, checked31, valid32_34, Bool.and_self]
private def combined34_36 := block34 ++ block35
private theorem valid34_36 : combined34_36.all inventoryRow = true := by simp only [combined34_36, List.all_append, checked34, checked35, Bool.and_self]
private def combined36_38 := block36 ++ block37
private theorem valid36_38 : combined36_38.all inventoryRow = true := by simp only [combined36_38, List.all_append, checked36, checked37, Bool.and_self]
private def combined34_38 := combined34_36 ++ combined36_38
private theorem valid34_38 : combined34_38.all inventoryRow = true := by simp only [combined34_38, List.all_append, valid34_36, valid36_38, Bool.and_self]
private def combined31_38 := combined31_34 ++ combined34_38
private theorem valid31_38 : combined31_38.all inventoryRow = true := by simp only [combined31_38, List.all_append, valid31_34, valid34_38, Bool.and_self]
private def combined38_40 := block38 ++ block39
private theorem valid38_40 : combined38_40.all inventoryRow = true := by simp only [combined38_40, List.all_append, checked38, checked39, Bool.and_self]
private def combined40_42 := block40 ++ block41
private theorem valid40_42 : combined40_42.all inventoryRow = true := by simp only [combined40_42, List.all_append, checked40, checked41, Bool.and_self]
private def combined38_42 := combined38_40 ++ combined40_42
private theorem valid38_42 : combined38_42.all inventoryRow = true := by simp only [combined38_42, List.all_append, valid38_40, valid40_42, Bool.and_self]
private def combined42_44 := block42 ++ block43
private theorem valid42_44 : combined42_44.all inventoryRow = true := by simp only [combined42_44, List.all_append, checked42, checked43, Bool.and_self]
private def combined44_46 := block44 ++ block45
private theorem valid44_46 : combined44_46.all inventoryRow = true := by simp only [combined44_46, List.all_append, checked44, checked45, Bool.and_self]
private def combined42_46 := combined42_44 ++ combined44_46
private theorem valid42_46 : combined42_46.all inventoryRow = true := by simp only [combined42_46, List.all_append, valid42_44, valid44_46, Bool.and_self]
private def combined38_46 := combined38_42 ++ combined42_46
private theorem valid38_46 : combined38_46.all inventoryRow = true := by simp only [combined38_46, List.all_append, valid38_42, valid42_46, Bool.and_self]
private def combined31_46 := combined31_38 ++ combined38_46
private theorem valid31_46 : combined31_46.all inventoryRow = true := by simp only [combined31_46, List.all_append, valid31_38, valid38_46, Bool.and_self]
private def combined46_48 := block46 ++ block47
private theorem valid46_48 : combined46_48.all inventoryRow = true := by simp only [combined46_48, List.all_append, checked46, checked47, Bool.and_self]
private def combined48_50 := block48 ++ block49
private theorem valid48_50 : combined48_50.all inventoryRow = true := by simp only [combined48_50, List.all_append, checked48, checked49, Bool.and_self]
private def combined46_50 := combined46_48 ++ combined48_50
private theorem valid46_50 : combined46_50.all inventoryRow = true := by simp only [combined46_50, List.all_append, valid46_48, valid48_50, Bool.and_self]
private def combined50_52 := block50 ++ block51
private theorem valid50_52 : combined50_52.all inventoryRow = true := by simp only [combined50_52, List.all_append, checked50, checked51, Bool.and_self]
private def combined52_54 := block52 ++ block53
private theorem valid52_54 : combined52_54.all inventoryRow = true := by simp only [combined52_54, List.all_append, checked52, checked53, Bool.and_self]
private def combined50_54 := combined50_52 ++ combined52_54
private theorem valid50_54 : combined50_54.all inventoryRow = true := by simp only [combined50_54, List.all_append, valid50_52, valid52_54, Bool.and_self]
private def combined46_54 := combined46_50 ++ combined50_54
private theorem valid46_54 : combined46_54.all inventoryRow = true := by simp only [combined46_54, List.all_append, valid46_50, valid50_54, Bool.and_self]
private def combined54_56 := block54 ++ block55
private theorem valid54_56 : combined54_56.all inventoryRow = true := by simp only [combined54_56, List.all_append, checked54, checked55, Bool.and_self]
private def combined56_58 := block56 ++ block57
private theorem valid56_58 : combined56_58.all inventoryRow = true := by simp only [combined56_58, List.all_append, checked56, checked57, Bool.and_self]
private def combined54_58 := combined54_56 ++ combined56_58
private theorem valid54_58 : combined54_58.all inventoryRow = true := by simp only [combined54_58, List.all_append, valid54_56, valid56_58, Bool.and_self]
private def combined58_60 := block58 ++ block59
private theorem valid58_60 : combined58_60.all inventoryRow = true := by simp only [combined58_60, List.all_append, checked58, checked59, Bool.and_self]
private def combined60_62 := block60 ++ block61
private theorem valid60_62 : combined60_62.all inventoryRow = true := by simp only [combined60_62, List.all_append, checked60, checked61, Bool.and_self]
private def combined58_62 := combined58_60 ++ combined60_62
private theorem valid58_62 : combined58_62.all inventoryRow = true := by simp only [combined58_62, List.all_append, valid58_60, valid60_62, Bool.and_self]
private def combined54_62 := combined54_58 ++ combined58_62
private theorem valid54_62 : combined54_62.all inventoryRow = true := by simp only [combined54_62, List.all_append, valid54_58, valid58_62, Bool.and_self]
private def combined46_62 := combined46_54 ++ combined54_62
private theorem valid46_62 : combined46_62.all inventoryRow = true := by simp only [combined46_62, List.all_append, valid46_54, valid54_62, Bool.and_self]
private def combined31_62 := combined31_46 ++ combined46_62
private theorem valid31_62 : combined31_62.all inventoryRow = true := by simp only [combined31_62, List.all_append, valid31_46, valid46_62, Bool.and_self]
private def combined0_62 := combined0_31 ++ combined31_62
private theorem valid0_62 : combined0_62.all inventoryRow = true := by simp only [combined0_62, List.all_append, valid0_31, valid31_62, Bool.and_self]
private def combined63_65 := block63 ++ block64
private theorem valid63_65 : combined63_65.all inventoryRow = true := by simp only [combined63_65, List.all_append, checked63, checked64, Bool.and_self]
private def combined62_65 := block62 ++ combined63_65
private theorem valid62_65 : combined62_65.all inventoryRow = true := by simp only [combined62_65, List.all_append, checked62, valid63_65, Bool.and_self]
private def combined65_67 := block65 ++ block66
private theorem valid65_67 : combined65_67.all inventoryRow = true := by simp only [combined65_67, List.all_append, checked65, checked66, Bool.and_self]
private def combined67_69 := block67 ++ block68
private theorem valid67_69 : combined67_69.all inventoryRow = true := by simp only [combined67_69, List.all_append, checked67, checked68, Bool.and_self]
private def combined65_69 := combined65_67 ++ combined67_69
private theorem valid65_69 : combined65_69.all inventoryRow = true := by simp only [combined65_69, List.all_append, valid65_67, valid67_69, Bool.and_self]
private def combined62_69 := combined62_65 ++ combined65_69
private theorem valid62_69 : combined62_69.all inventoryRow = true := by simp only [combined62_69, List.all_append, valid62_65, valid65_69, Bool.and_self]
private def combined69_71 := block69 ++ block70
private theorem valid69_71 : combined69_71.all inventoryRow = true := by simp only [combined69_71, List.all_append, checked69, checked70, Bool.and_self]
private def combined71_73 := block71 ++ block72
private theorem valid71_73 : combined71_73.all inventoryRow = true := by simp only [combined71_73, List.all_append, checked71, checked72, Bool.and_self]
private def combined69_73 := combined69_71 ++ combined71_73
private theorem valid69_73 : combined69_73.all inventoryRow = true := by simp only [combined69_73, List.all_append, valid69_71, valid71_73, Bool.and_self]
private def combined73_75 := block73 ++ block74
private theorem valid73_75 : combined73_75.all inventoryRow = true := by simp only [combined73_75, List.all_append, checked73, checked74, Bool.and_self]
private def combined75_77 := block75 ++ block76
private theorem valid75_77 : combined75_77.all inventoryRow = true := by simp only [combined75_77, List.all_append, checked75, checked76, Bool.and_self]
private def combined73_77 := combined73_75 ++ combined75_77
private theorem valid73_77 : combined73_77.all inventoryRow = true := by simp only [combined73_77, List.all_append, valid73_75, valid75_77, Bool.and_self]
private def combined69_77 := combined69_73 ++ combined73_77
private theorem valid69_77 : combined69_77.all inventoryRow = true := by simp only [combined69_77, List.all_append, valid69_73, valid73_77, Bool.and_self]
private def combined62_77 := combined62_69 ++ combined69_77
private theorem valid62_77 : combined62_77.all inventoryRow = true := by simp only [combined62_77, List.all_append, valid62_69, valid69_77, Bool.and_self]
private def combined77_79 := block77 ++ block78
private theorem valid77_79 : combined77_79.all inventoryRow = true := by simp only [combined77_79, List.all_append, checked77, checked78, Bool.and_self]
private def combined79_81 := block79 ++ block80
private theorem valid79_81 : combined79_81.all inventoryRow = true := by simp only [combined79_81, List.all_append, checked79, checked80, Bool.and_self]
private def combined77_81 := combined77_79 ++ combined79_81
private theorem valid77_81 : combined77_81.all inventoryRow = true := by simp only [combined77_81, List.all_append, valid77_79, valid79_81, Bool.and_self]
private def combined81_83 := block81 ++ block82
private theorem valid81_83 : combined81_83.all inventoryRow = true := by simp only [combined81_83, List.all_append, checked81, checked82, Bool.and_self]
private def combined83_85 := block83 ++ block84
private theorem valid83_85 : combined83_85.all inventoryRow = true := by simp only [combined83_85, List.all_append, checked83, checked84, Bool.and_self]
private def combined81_85 := combined81_83 ++ combined83_85
private theorem valid81_85 : combined81_85.all inventoryRow = true := by simp only [combined81_85, List.all_append, valid81_83, valid83_85, Bool.and_self]
private def combined77_85 := combined77_81 ++ combined81_85
private theorem valid77_85 : combined77_85.all inventoryRow = true := by simp only [combined77_85, List.all_append, valid77_81, valid81_85, Bool.and_self]
private def combined85_87 := block85 ++ block86
private theorem valid85_87 : combined85_87.all inventoryRow = true := by simp only [combined85_87, List.all_append, checked85, checked86, Bool.and_self]
private def combined87_89 := block87 ++ block88
private theorem valid87_89 : combined87_89.all inventoryRow = true := by simp only [combined87_89, List.all_append, checked87, checked88, Bool.and_self]
private def combined85_89 := combined85_87 ++ combined87_89
private theorem valid85_89 : combined85_89.all inventoryRow = true := by simp only [combined85_89, List.all_append, valid85_87, valid87_89, Bool.and_self]
private def combined89_91 := block89 ++ block90
private theorem valid89_91 : combined89_91.all inventoryRow = true := by simp only [combined89_91, List.all_append, checked89, checked90, Bool.and_self]
private def combined91_93 := block91 ++ block92
private theorem valid91_93 : combined91_93.all inventoryRow = true := by simp only [combined91_93, List.all_append, checked91, checked92, Bool.and_self]
private def combined89_93 := combined89_91 ++ combined91_93
private theorem valid89_93 : combined89_93.all inventoryRow = true := by simp only [combined89_93, List.all_append, valid89_91, valid91_93, Bool.and_self]
private def combined85_93 := combined85_89 ++ combined89_93
private theorem valid85_93 : combined85_93.all inventoryRow = true := by simp only [combined85_93, List.all_append, valid85_89, valid89_93, Bool.and_self]
private def combined77_93 := combined77_85 ++ combined85_93
private theorem valid77_93 : combined77_93.all inventoryRow = true := by simp only [combined77_93, List.all_append, valid77_85, valid85_93, Bool.and_self]
private def combined62_93 := combined62_77 ++ combined77_93
private theorem valid62_93 : combined62_93.all inventoryRow = true := by simp only [combined62_93, List.all_append, valid62_77, valid77_93, Bool.and_self]
private def combined94_96 := block94 ++ block95
private theorem valid94_96 : combined94_96.all inventoryRow = true := by simp only [combined94_96, List.all_append, checked94, checked95, Bool.and_self]
private def combined93_96 := block93 ++ combined94_96
private theorem valid93_96 : combined93_96.all inventoryRow = true := by simp only [combined93_96, List.all_append, checked93, valid94_96, Bool.and_self]
private def combined96_98 := block96 ++ block97
private theorem valid96_98 : combined96_98.all inventoryRow = true := by simp only [combined96_98, List.all_append, checked96, checked97, Bool.and_self]
private def combined98_100 := block98 ++ block99
private theorem valid98_100 : combined98_100.all inventoryRow = true := by simp only [combined98_100, List.all_append, checked98, checked99, Bool.and_self]
private def combined96_100 := combined96_98 ++ combined98_100
private theorem valid96_100 : combined96_100.all inventoryRow = true := by simp only [combined96_100, List.all_append, valid96_98, valid98_100, Bool.and_self]
private def combined93_100 := combined93_96 ++ combined96_100
private theorem valid93_100 : combined93_100.all inventoryRow = true := by simp only [combined93_100, List.all_append, valid93_96, valid96_100, Bool.and_self]
private def combined100_102 := block100 ++ block101
private theorem valid100_102 : combined100_102.all inventoryRow = true := by simp only [combined100_102, List.all_append, checked100, checked101, Bool.and_self]
private def combined102_104 := block102 ++ block103
private theorem valid102_104 : combined102_104.all inventoryRow = true := by simp only [combined102_104, List.all_append, checked102, checked103, Bool.and_self]
private def combined100_104 := combined100_102 ++ combined102_104
private theorem valid100_104 : combined100_104.all inventoryRow = true := by simp only [combined100_104, List.all_append, valid100_102, valid102_104, Bool.and_self]
private def combined104_106 := block104 ++ block105
private theorem valid104_106 : combined104_106.all inventoryRow = true := by simp only [combined104_106, List.all_append, checked104, checked105, Bool.and_self]
private def combined106_108 := block106 ++ block107
private theorem valid106_108 : combined106_108.all inventoryRow = true := by simp only [combined106_108, List.all_append, checked106, checked107, Bool.and_self]
private def combined104_108 := combined104_106 ++ combined106_108
private theorem valid104_108 : combined104_108.all inventoryRow = true := by simp only [combined104_108, List.all_append, valid104_106, valid106_108, Bool.and_self]
private def combined100_108 := combined100_104 ++ combined104_108
private theorem valid100_108 : combined100_108.all inventoryRow = true := by simp only [combined100_108, List.all_append, valid100_104, valid104_108, Bool.and_self]
private def combined93_108 := combined93_100 ++ combined100_108
private theorem valid93_108 : combined93_108.all inventoryRow = true := by simp only [combined93_108, List.all_append, valid93_100, valid100_108, Bool.and_self]
private def combined108_110 := block108 ++ block109
private theorem valid108_110 : combined108_110.all inventoryRow = true := by simp only [combined108_110, List.all_append, checked108, checked109, Bool.and_self]
private def combined110_112 := block110 ++ block111
private theorem valid110_112 : combined110_112.all inventoryRow = true := by simp only [combined110_112, List.all_append, checked110, checked111, Bool.and_self]
private def combined108_112 := combined108_110 ++ combined110_112
private theorem valid108_112 : combined108_112.all inventoryRow = true := by simp only [combined108_112, List.all_append, valid108_110, valid110_112, Bool.and_self]
private def combined112_114 := block112 ++ block113
private theorem valid112_114 : combined112_114.all inventoryRow = true := by simp only [combined112_114, List.all_append, checked112, checked113, Bool.and_self]
private def combined114_116 := block114 ++ block115
private theorem valid114_116 : combined114_116.all inventoryRow = true := by simp only [combined114_116, List.all_append, checked114, checked115, Bool.and_self]
private def combined112_116 := combined112_114 ++ combined114_116
private theorem valid112_116 : combined112_116.all inventoryRow = true := by simp only [combined112_116, List.all_append, valid112_114, valid114_116, Bool.and_self]
private def combined108_116 := combined108_112 ++ combined112_116
private theorem valid108_116 : combined108_116.all inventoryRow = true := by simp only [combined108_116, List.all_append, valid108_112, valid112_116, Bool.and_self]
private def combined116_118 := block116 ++ block117
private theorem valid116_118 : combined116_118.all inventoryRow = true := by simp only [combined116_118, List.all_append, checked116, checked117, Bool.and_self]
private def combined118_120 := block118 ++ block119
private theorem valid118_120 : combined118_120.all inventoryRow = true := by simp only [combined118_120, List.all_append, checked118, checked119, Bool.and_self]
private def combined116_120 := combined116_118 ++ combined118_120
private theorem valid116_120 : combined116_120.all inventoryRow = true := by simp only [combined116_120, List.all_append, valid116_118, valid118_120, Bool.and_self]
private def combined120_122 := block120 ++ block121
private theorem valid120_122 : combined120_122.all inventoryRow = true := by simp only [combined120_122, List.all_append, checked120, checked121, Bool.and_self]
private def combined122_124 := block122 ++ block123
private theorem valid122_124 : combined122_124.all inventoryRow = true := by simp only [combined122_124, List.all_append, checked122, checked123, Bool.and_self]
private def combined120_124 := combined120_122 ++ combined122_124
private theorem valid120_124 : combined120_124.all inventoryRow = true := by simp only [combined120_124, List.all_append, valid120_122, valid122_124, Bool.and_self]
private def combined116_124 := combined116_120 ++ combined120_124
private theorem valid116_124 : combined116_124.all inventoryRow = true := by simp only [combined116_124, List.all_append, valid116_120, valid120_124, Bool.and_self]
private def combined108_124 := combined108_116 ++ combined116_124
private theorem valid108_124 : combined108_124.all inventoryRow = true := by simp only [combined108_124, List.all_append, valid108_116, valid116_124, Bool.and_self]
private def combined93_124 := combined93_108 ++ combined108_124
private theorem valid93_124 : combined93_124.all inventoryRow = true := by simp only [combined93_124, List.all_append, valid93_108, valid108_124, Bool.and_self]
private def combined62_124 := combined62_93 ++ combined93_124
private theorem valid62_124 : combined62_124.all inventoryRow = true := by simp only [combined62_124, List.all_append, valid62_93, valid93_124, Bool.and_self]
private def combined0_124 := combined0_62 ++ combined62_124
private theorem valid0_124 : combined0_124.all inventoryRow = true := by simp only [combined0_124, List.all_append, valid0_62, valid62_124, Bool.and_self]
set_option maxHeartbeats 4000000 in
private theorem enumerated : JointOuterLocalSorted.enumerate (basis data) ((data.T+1)/2) = combined0_124 := by rfl
theorem certified_data : certified data=true := by
  apply JointOuterLocalSorted.cert (r:=data) (by decide +kernel) (by decide +kernel)
  unfold JointOuterLocalSorted.check
  apply Eq.trans (congrArg (fun xs : List ℕ => xs.all inventoryRow) enumerated)
  exact valid0_124
end JointOuterData1783



/- Coverage of all three explicit inventories and all smaller truncations. -/
namespace JointOuterInventory
open JointOuterSound
inductive Branch where | present1783
def data : Branch → Data | .present1783 => JointOuterData1783.data
def atCut (c : Branch) (T : ℕ) := (kept (data c)).filter (fun p=>p ≤ T)
theorem computed (c : Branch) : certified (data c)=true := by
  cases c; exact JointOuterData1783.certified_data
end JointOuterInventory
end

/- The finite outer-inventory coverage hypotheses follow from ordinary supply,
the mandatory core, and a single core-mass comparison. -/
namespace JointOuterSound
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem from_balance (r : Data) (cert:certified r=true) {a e : ℕ} {P core : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (mandatory : core⊆P) (listed : ∀q∈core,q∈kept r)
    (owned : ∀q∈r.owned,q.Prime ∧ q≠2 ∧ q≠257 ∧ ∃v∈core,q∣v+1)
    (thresh : 0 < r.threshold)
    (num : 2 ≤ (∏p∈core,((p:ℚ)+1)/(p:ℚ))*(1+1/(r.threshold:ℚ)))
    (bcap : r.T+1 < 2^(r.bmax+1)) (ccap : r.T+1 < 257^(r.cmax+1)) :
    ∀p∈P,p ≤ r.T→p∈kept r := by
  classical
  have hpr (p) (hp:p∈P) : p.Prime ∧ p≠2 := ⟨(pr p hp).1,(pr p hp).2.1⟩
  have hk : ∀ w : ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp
      (hw.dvd_of_dvd_pow hd))
  obtain ⟨inside,_,unique,_,_,sq,_,_⟩ := facts hpr hk bal
  have masslt : (∏p∈P,((p:ℚ)+1)/(p:ℚ)) < 2 := by
    let M := ∏p∈P,((p:ℚ)+1)/(p:ℚ)
    obtain ⟨one,_,h⟩ := RepeatedSource257.full_mass (T:=P) (Subset.rfl) pr bal
    change 1 ≤ M at one
    simp only [sdiff_self,bot_eq_empty,prod_empty,mul_one] at h
    change M*(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)=2 at h
    have mx : M < M*(1+1/(2:ℚ)^a) := by
      apply lt_mul_of_one_lt_right (by linarith only [one])
      linarith only [show (0:ℚ) < 1/2^a by positivity]
    calc
      M < M*(1+1/(2:ℚ)^a) := mx
      _ ≤ M*(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e) := by
        apply le_mul_of_one_le_right (by linarith only [one,mx])
        linarith only [show (0:ℚ) ≤ 1/257^e by positivity]
      _ = _ := h
  apply forest_census r cert hpr
    (fun p hp q pq q2 qz dv => inside q pq q2 (by simpa using qz) p hp dv)
    (fun p hp q pq q2 qz => sq q pq q2 (by simpa using qz) p hp)
    (fun p hp q pq q2 dv => by
      have h := two_mul_le pq q2 (hpr p hp).1 (hpr p hp).2 dv
      have := pq.two_le
      omega)
  · intro p hp outsider q hq dv
    obtain ⟨pq,q2,qz,v,hv,dd⟩ := owned q hq
    have eq := unique q pq q2 (by simpa using qz) p hp v (mandatory hv) dv dd
    exact outsider (eq ▸ listed v hv)
  · intro p hp bad
    by_contra! hi
    have hnot : p∉core := fun h => bad (listed _ h)
    let f (t : ℕ) : ℚ := ((t:ℚ)+1)/(t:ℚ)
    have below : insert p core⊆P := insert_subset hp mandatory
    have small : (∏q∈insert p core,f q)≤∏q∈P,f q :=
      prod_le_prod_of_subset_of_one_le below (fun q _ => by dsimp [f]; positivity) (fun q hq _ => by
        have pos : (0:ℚ) < q := by exact_mod_cast (hpr q hq).1.pos
        apply (le_div_iff₀ pos).mpr
        linarith)
    rw [prod_insert hnot,mul_comm] at small
    have ppos : (0:ℚ) < p := by exact_mod_cast (hpr p hp).1.pos
    have fr : (1+1/(r.threshold:ℚ)) ≤ f p := by
      have inv := one_div_le_one_div_of_le ppos (show (p:ℚ) ≤ r.threshold by exact_mod_cast hi)
      dsimp [f]
      rw [add_div,div_self ppos.ne']
      linarith
    have nonnegative : 0≤∏q∈core,f q := prod_nonneg fun q hq =>
      div_nonneg (by positivity) (by positivity)
    exact (not_le_of_gt masslt) (num.trans ((mul_le_mul_of_nonneg_left fr nonnegative).trans small))
  · exact fun hp => (pr 257 hp).2.2 rfl
  · exact bcap
  · exact ccap

end JointOuterSound

/- The supply identity and the three mandatory support sets imply completeness
of the concrete cutoff inventories. -/
namespace JointOuterInventory
open Finset JointOuterSound

def mandatoryCore : Branch → Finset ℕ
  | .present1783 => {3,5,19,7,223,1783,31,991,4111}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem balance_coverage (c : Branch) {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (mandatory : mandatoryCore c⊆P) {T : ℕ} (cap:T ≤ (data c).T) :
    ∀p∈P,p ≤ T → p∈atCut c T := by
  have listed : ∀q∈mandatoryCore c,q∈kept (data c) := by cases c <;> decide +kernel
  have owned : ∀q∈(data c).owned,q.Prime ∧ q≠2 ∧ q≠257 ∧ ∃v∈mandatoryCore c,q∣v+1 := by
    cases c <;> decide +kernel
  have thresh : 0 < (data c).threshold := by cases c <;> decide +kernel
  have num : 2 ≤ (∏p∈mandatoryCore c,((p:ℚ)+1)/(p:ℚ))*(1+1/((data c).threshold:ℚ)) := by
    cases c <;> decide +kernel
  have lb : (data c).T+1 < 2^((data c).bmax+1) := by cases c <;> decide +kernel
  have lc : (data c).T+1 < 257^((data c).cmax+1) := by cases c <;> decide +kernel
  have covers := from_balance (data c) (computed c) pr bal mandatory listed owned thresh num lb lc
  intro p hp le
  exact List.mem_filter.mpr ⟨covers p hp (le.trans cap),decide_eq_true le⟩

end JointOuterInventory

/- Lucas certificates for each ordinary child used by the three 257-support censuses. -/
namespace JointLucasMod
def residue (n g : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1,k =>
    let r := residue n g j (k/2)
    (r*r*(if k%2=0 then 1 else g))%n
theorem correct (n g : ℕ) : ∀ j k, k < 2^j →
    (residue n g j k : ZMod n) = (g : ZMod n)^k := by
  intro j
  induction j with
  | zero =>
    intro k hk
    have : k=0 := by simpa using hk
    subst k
    simp [residue]
  | succ j ih =>
    intro k hk
    rw [pow_succ] at hk
    have div : k/2 < 2^j := by omega
    simp only [residue, ZMod.natCast_mod, Nat.cast_mul, ih (k/2) div]
    split
    · rename_i h
      rw [Nat.cast_one,mul_one,← pow_add]
      congr 1
      omega
    · rename_i h
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
theorem eq_one {n g k j : ℕ} (bound : k < 2^j) (h : residue n g j k = 1) :
    (g : ZMod n)^k=1 := by rw [← correct n g j k bound,h,Nat.cast_one]
theorem ne_one {n g k j : ℕ} (bound : k < 2^j) (h : residue n g j k % n ≠ 1 % n) :
    (g : ZMod n)^k≠1 := by
  intro eq
  apply h
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  simpa only [correct n g j k bound,Nat.cast_one] using eq
end JointLucasMod

namespace JointChildPrimes
open JointLucasMod

structure Row where
  n : ℕ
  g : ℕ
  fac : List ℕ

def okay (r : Row) (prior : List ℕ) : Bool :=
  decide (r.n < 2^44) && decide (r.fac.prod=r.n-1) &&
  decide (residue r.n r.g 44 (r.n-1)=1) &&
  r.fac.all (fun q=> prior.contains q &&
    decide (residue r.n r.g 44 ((r.n-1)/q) % r.n ≠ 1 % r.n))

def audit : List Row → List ℕ → Bool
  | [], _ => true
  | r::rs, prior => okay r prior && audit rs (r.n::prior)

private theorem factor_mem {q : ℕ} (pr:q.Prime) (xs : List ℕ)
    (known : ∀p∈xs,p.Prime) (div:q∣xs.prod) : q∈xs := by
  induction xs with
  | nil => exact (pr.not_dvd_one (by simpa using div)).elim
  | cons t ts ih =>
    rw [List.prod_cons] at div
    rcases pr.dvd_mul.mp div with d|d
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pr (known t (by simp))).mp d))
    · exact List.mem_cons_of_mem _ (ih (fun p hp => known p (List.mem_cons_of_mem _ hp)) d)

theorem row_prime {r : Row} {prior : List ℕ} (old : ∀p∈prior,p.Prime)
    (h:okay r prior=true) : r.n.Prime := by
  simp only [okay,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at h
  obtain ⟨⟨⟨bound,prod⟩,unit⟩,rest⟩ := h
  apply lucas_primality r.n (r.g : ZMod r.n)
  · exact eq_one (by omega : r.n-1 < 2^44) unit
  · intro q pr d
    have mem := factor_mem pr r.fac (fun p hp=>old p (rest p hp).1) (by simpa only [prod] using d)
    apply ne_one (j:=44) _ (rest q mem).2
    exact (Nat.div_le_self _ _).trans_lt (by omega : r.n-1 < 2^44)

theorem rows_prime (rs : List Row) (prior : List ℕ) (old : ∀p∈prior,p.Prime)
    (h:audit rs prior=true) : ∀r∈rs,r.n.Prime := by
  induction rs generalizing prior with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨head,next⟩ := Bool.and_eq_true_iff.mp h
    have prime := row_prime old head
    intro v hv
    rcases List.mem_cons.mp hv with rfl|mem
    · exact prime
    · apply ih (r.n::prior) _ next v mem
      intro q hq
      rcases List.mem_cons.mp hq with eq|known
      · exact eq ▸ prime
      · exact old q known

def small : List ℕ := [2]

def batch0 : List Row := [
  ⟨3,2,[2]⟩,
  ⟨5,2,[2,2]⟩,
  ⟨7,3,[2,3]⟩,
  ⟨11,2,[2,5]⟩,
  ⟨13,2,[2,2,3]⟩,
  ⟨17,3,[2,2,2,2]⟩,
  ⟨19,2,[2,3,3]⟩,
  ⟨23,5,[2,11]⟩,
  ⟨29,2,[2,2,7]⟩,
  ⟨31,3,[2,3,5]⟩,
  ⟨37,2,[2,2,3,3]⟩,
  ⟨41,6,[2,2,2,5]⟩,
  ⟨43,3,[2,3,7]⟩,
  ⟨47,5,[2,23]⟩,
  ⟨53,2,[2,2,13]⟩,
  ⟨59,2,[2,29]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨67,2,[2,3,11]⟩,
  ⟨71,7,[2,5,7]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨79,3,[2,3,13]⟩,
  ⟨83,2,[2,41]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨97,5,[2,2,2,2,2,3]⟩ ]

def batch1 : List Row := [
  ⟨101,2,[2,2,5,5]⟩,
  ⟨103,5,[2,3,17]⟩,
  ⟨107,2,[2,53]⟩,
  ⟨109,6,[2,2,3,3,3]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨127,3,[2,3,3,7]⟩,
  ⟨131,2,[2,5,13]⟩,
  ⟨137,3,[2,2,2,17]⟩,
  ⟨139,2,[2,3,23]⟩,
  ⟨149,2,[2,2,37]⟩,
  ⟨151,6,[2,3,5,5]⟩,
  ⟨157,5,[2,2,3,13]⟩,
  ⟨163,2,[2,3,3,3,3]⟩,
  ⟨167,5,[2,83]⟩,
  ⟨173,2,[2,2,43]⟩,
  ⟨179,2,[2,89]⟩,
  ⟨181,2,[2,2,3,3,5]⟩,
  ⟨191,19,[2,5,19]⟩,
  ⟨193,5,[2,2,2,2,2,2,3]⟩,
  ⟨197,2,[2,2,7,7]⟩,
  ⟨199,3,[2,3,3,11]⟩,
  ⟨211,2,[2,3,5,7]⟩,
  ⟨223,3,[2,3,37]⟩,
  ⟨227,2,[2,113]⟩ ]

def batch2 : List Row := [
  ⟨229,6,[2,2,3,19]⟩,
  ⟨233,3,[2,2,2,29]⟩,
  ⟨239,7,[2,7,17]⟩,
  ⟨241,7,[2,2,2,2,3,5]⟩,
  ⟨251,6,[2,5,5,5]⟩,
  ⟨257,3,[2,2,2,2,2,2,2,2]⟩,
  ⟨263,5,[2,131]⟩,
  ⟨269,2,[2,2,67]⟩,
  ⟨271,6,[2,3,3,3,5]⟩,
  ⟨277,5,[2,2,3,23]⟩,
  ⟨281,3,[2,2,2,5,7]⟩,
  ⟨283,3,[2,3,47]⟩,
  ⟨293,2,[2,2,73]⟩,
  ⟨307,5,[2,3,3,17]⟩,
  ⟨311,17,[2,5,31]⟩,
  ⟨317,2,[2,2,79]⟩,
  ⟨337,10,[2,2,2,2,3,7]⟩,
  ⟨347,2,[2,173]⟩,
  ⟨353,3,[2,2,2,2,2,11]⟩,
  ⟨359,7,[2,179]⟩,
  ⟨367,6,[2,3,61]⟩,
  ⟨373,2,[2,2,3,31]⟩,
  ⟨379,2,[2,3,3,3,7]⟩,
  ⟨383,5,[2,191]⟩ ]

def batch3 : List Row := [
  ⟨389,2,[2,2,97]⟩,
  ⟨397,5,[2,2,3,3,11]⟩,
  ⟨401,3,[2,2,2,2,5,5]⟩,
  ⟨409,21,[2,2,2,3,17]⟩,
  ⟨419,2,[2,11,19]⟩,
  ⟨431,7,[2,5,43]⟩,
  ⟨433,5,[2,2,2,2,3,3,3]⟩,
  ⟨439,15,[2,3,73]⟩,
  ⟨443,2,[2,13,17]⟩,
  ⟨449,3,[2,2,2,2,2,2,7]⟩,
  ⟨457,13,[2,2,2,3,19]⟩,
  ⟨461,2,[2,2,5,23]⟩,
  ⟨463,3,[2,3,7,11]⟩,
  ⟨467,2,[2,233]⟩,
  ⟨479,13,[2,239]⟩,
  ⟨487,3,[2,3,3,3,3,3]⟩,
  ⟨491,2,[2,5,7,7]⟩,
  ⟨503,5,[2,251]⟩,
  ⟨509,2,[2,2,127]⟩,
  ⟨523,2,[2,3,3,29]⟩,
  ⟨547,2,[2,3,7,13]⟩,
  ⟨563,2,[2,281]⟩,
  ⟨571,3,[2,3,5,19]⟩,
  ⟨587,2,[2,293]⟩ ]

def batch4 : List Row := [
  ⟨593,3,[2,2,2,2,37]⟩,
  ⟨599,7,[2,13,23]⟩,
  ⟨607,3,[2,3,101]⟩,
  ⟨613,2,[2,2,3,3,17]⟩,
  ⟨617,3,[2,2,2,7,11]⟩,
  ⟨619,2,[2,3,103]⟩,
  ⟨641,3,[2,2,2,2,2,2,2,5]⟩,
  ⟨653,2,[2,2,163]⟩,
  ⟨659,2,[2,7,47]⟩,
  ⟨661,2,[2,2,3,5,11]⟩,
  ⟨677,2,[2,2,13,13]⟩,
  ⟨691,3,[2,3,5,23]⟩,
  ⟨701,2,[2,2,5,5,7]⟩,
  ⟨709,2,[2,2,3,59]⟩,
  ⟨719,11,[2,359]⟩,
  ⟨727,5,[2,3,11,11]⟩,
  ⟨733,6,[2,2,3,61]⟩,
  ⟨743,5,[2,7,53]⟩,
  ⟨757,2,[2,2,3,3,3,7]⟩,
  ⟨761,6,[2,2,2,5,19]⟩,
  ⟨773,2,[2,2,193]⟩,
  ⟨787,2,[2,3,131]⟩,
  ⟨797,2,[2,2,199]⟩,
  ⟨809,3,[2,2,2,101]⟩ ]

def batch5 : List Row := [
  ⟨823,3,[2,3,137]⟩,
  ⟨839,11,[2,419]⟩,
  ⟨853,2,[2,2,3,71]⟩,
  ⟨859,2,[2,3,11,13]⟩,
  ⟨877,2,[2,2,3,73]⟩,
  ⟨883,2,[2,3,3,7,7]⟩,
  ⟨887,5,[2,443]⟩,
  ⟨911,17,[2,5,7,13]⟩,
  ⟨929,3,[2,2,2,2,2,29]⟩,
  ⟨953,3,[2,2,2,7,17]⟩,
  ⟨967,5,[2,3,7,23]⟩,
  ⟨983,5,[2,491]⟩,
  ⟨991,6,[2,3,3,5,11]⟩,
  ⟨997,7,[2,2,3,83]⟩,
  ⟨1009,11,[2,2,2,2,3,3,7]⟩,
  ⟨1013,3,[2,2,11,23]⟩,
  ⟨1019,2,[2,509]⟩,
  ⟨1031,14,[2,5,103]⟩,
  ⟨1033,5,[2,2,2,3,43]⟩,
  ⟨1039,3,[2,3,173]⟩,
  ⟨1049,3,[2,2,2,131]⟩,
  ⟨1069,6,[2,2,3,89]⟩,
  ⟨1091,2,[2,5,109]⟩,
  ⟨1093,5,[2,2,3,7,13]⟩ ]

def batch6 : List Row := [
  ⟨1103,5,[2,19,29]⟩,
  ⟨1129,11,[2,2,2,3,47]⟩,
  ⟨1187,2,[2,593]⟩,
  ⟨1217,3,[2,2,2,2,2,2,19]⟩,
  ⟨1223,5,[2,13,47]⟩,
  ⟨1277,2,[2,2,11,29]⟩,
  ⟨1289,6,[2,2,2,7,23]⟩,
  ⟨1297,10,[2,2,2,2,3,3,3,3]⟩,
  ⟨1301,2,[2,2,5,5,13]⟩,
  ⟨1303,6,[2,3,7,31]⟩,
  ⟨1307,2,[2,653]⟩,
  ⟨1319,13,[2,659]⟩,
  ⟨1321,13,[2,2,2,3,5,11]⟩,
  ⟨1327,3,[2,3,13,17]⟩,
  ⟨1373,2,[2,2,7,7,7]⟩,
  ⟨1409,3,[2,2,2,2,2,2,2,11]⟩,
  ⟨1423,3,[2,3,3,79]⟩,
  ⟨1427,2,[2,23,31]⟩,
  ⟨1433,3,[2,2,2,179]⟩,
  ⟨1439,7,[2,719]⟩,
  ⟨1451,2,[2,5,5,29]⟩,
  ⟨1459,3,[2,3,3,3,3,3,3]⟩,
  ⟨1481,3,[2,2,2,5,37]⟩,
  ⟨1487,5,[2,743]⟩ ]

def batch7 : List Row := [
  ⟨1489,14,[2,2,2,2,3,31]⟩,
  ⟨1499,2,[2,7,107]⟩,
  ⟨1511,11,[2,5,151]⟩,
  ⟨1523,2,[2,761]⟩,
  ⟨1531,2,[2,3,3,5,17]⟩,
  ⟨1543,5,[2,3,257]⟩,
  ⟨1549,2,[2,2,3,3,43]⟩,
  ⟨1559,19,[2,19,41]⟩,
  ⟨1567,3,[2,3,3,3,29]⟩,
  ⟨1597,11,[2,2,3,7,19]⟩,
  ⟨1601,3,[2,2,2,2,2,2,5,5]⟩,
  ⟨1607,5,[2,11,73]⟩,
  ⟨1609,7,[2,2,2,3,67]⟩,
  ⟨1619,2,[2,809]⟩,
  ⟨1663,3,[2,3,277]⟩,
  ⟨1693,2,[2,2,3,3,47]⟩,
  ⟨1699,3,[2,3,283]⟩,
  ⟨1709,3,[2,2,7,61]⟩,
  ⟨1741,2,[2,2,3,5,29]⟩,
  ⟨1783,10,[2,3,3,3,3,11]⟩,
  ⟨1831,3,[2,3,5,61]⟩,
  ⟨1847,5,[2,13,71]⟩,
  ⟨1871,14,[2,5,11,17]⟩,
  ⟨1889,3,[2,2,2,2,2,59]⟩ ]

def batch8 : List Row := [
  ⟨1907,2,[2,953]⟩,
  ⟨1979,2,[2,23,43]⟩,
  ⟨2027,2,[2,1013]⟩,
  ⟨2039,7,[2,1019]⟩,
  ⟨2063,5,[2,1031]⟩,
  ⟨2099,2,[2,1049]⟩,
  ⟨2113,5,[2,2,2,2,2,2,3,11]⟩,
  ⟨2179,7,[2,3,3,11,11]⟩,
  ⟨2203,5,[2,3,367]⟩,
  ⟨2237,2,[2,2,13,43]⟩,
  ⟨2267,2,[2,11,103]⟩,
  ⟨2339,2,[2,7,167]⟩,
  ⟨2347,3,[2,3,17,23]⟩,
  ⟨2351,13,[2,5,5,47]⟩,
  ⟨2371,2,[2,3,5,79]⟩,
  ⟨2441,6,[2,2,2,5,61]⟩,
  ⟨2503,3,[2,3,3,139]⟩,
  ⟨2539,2,[2,3,3,3,47]⟩,
  ⟨2551,6,[2,3,5,5,17]⟩,
  ⟨2557,2,[2,2,3,3,71]⟩,
  ⟨2579,2,[2,1289]⟩,
  ⟨2593,7,[2,2,2,2,2,3,3,3,3]⟩,
  ⟨2647,3,[2,3,3,3,7,7]⟩,
  ⟨2677,2,[2,2,3,223]⟩ ]

def batch9 : List Row := [
  ⟨2683,2,[2,3,3,149]⟩,
  ⟨2713,5,[2,2,2,3,113]⟩,
  ⟨2741,2,[2,2,5,137]⟩,
  ⟨2767,3,[2,3,461]⟩,
  ⟨2777,3,[2,2,2,347]⟩,
  ⟨2803,2,[2,3,467]⟩,
  ⟨2833,5,[2,2,2,2,3,59]⟩,
  ⟨2851,2,[2,3,5,5,19]⟩,
  ⟨2909,2,[2,2,727]⟩,
  ⟨2953,13,[2,2,2,3,3,41]⟩,
  ⟨2963,2,[2,1481]⟩,
  ⟨2969,3,[2,2,2,7,53]⟩,
  ⟨3011,2,[2,5,7,43]⟩,
  ⟨3019,2,[2,3,503]⟩,
  ⟨3037,2,[2,2,3,11,23]⟩,
  ⟨3067,2,[2,3,7,73]⟩,
  ⟨3079,6,[2,3,3,3,3,19]⟩,
  ⟨3109,6,[2,2,3,7,37]⟩,
  ⟨3119,7,[2,1559]⟩,
  ⟨3137,3,[2,2,2,2,2,2,7,7]⟩,
  ⟨3181,7,[2,2,3,5,53]⟩,
  ⟨3191,11,[2,5,11,29]⟩,
  ⟨3203,2,[2,1601]⟩,
  ⟨3229,6,[2,2,3,269]⟩ ]

def batch10 : List Row := [
  ⟨3257,3,[2,2,2,11,37]⟩,
  ⟨3313,10,[2,2,2,2,3,3,23]⟩,
  ⟨3391,3,[2,3,5,113]⟩,
  ⟨3407,5,[2,13,131]⟩,
  ⟨3457,7,[2,2,2,2,2,2,2,3,3,3]⟩,
  ⟨3461,2,[2,2,5,173]⟩,
  ⟨3527,5,[2,41,43]⟩,
  ⟨3533,2,[2,2,883]⟩,
  ⟨3547,2,[2,3,3,197]⟩,
  ⟨3557,2,[2,2,7,127]⟩,
  ⟨3673,5,[2,2,2,3,3,3,17]⟩,
  ⟨3719,7,[2,11,13,13]⟩,
  ⟨3733,2,[2,2,3,311]⟩,
  ⟨3761,3,[2,2,2,2,5,47]⟩,
  ⟨3779,2,[2,1889]⟩,
  ⟨3797,2,[2,2,13,73]⟩,
  ⟨3821,3,[2,2,5,191]⟩,
  ⟨3877,2,[2,2,3,17,19]⟩,
  ⟨3923,2,[2,37,53]⟩,
  ⟨3967,6,[2,3,661]⟩,
  ⟨4049,3,[2,2,2,2,11,23]⟩,
  ⟨4111,12,[2,3,5,137]⟩,
  ⟨4129,13,[2,2,2,2,2,3,43]⟩,
  ⟨4157,2,[2,2,1039]⟩ ]

def batch11 : List Row := [
  ⟨4373,2,[2,2,1093]⟩,
  ⟨4483,2,[2,3,3,3,83]⟩,
  ⟨4549,6,[2,2,3,379]⟩,
  ⟨4561,11,[2,2,2,2,3,5,19]⟩,
  ⟨4621,2,[2,2,3,5,7,11]⟩,
  ⟨4673,3,[2,2,2,2,2,2,73]⟩,
  ⟨4733,5,[2,2,7,13,13]⟩,
  ⟨4759,3,[2,3,13,61]⟩,
  ⟨4813,2,[2,2,3,401]⟩,
  ⟨4931,6,[2,5,17,29]⟩,
  ⟨4987,2,[2,3,3,277]⟩,
  ⟨5003,2,[2,41,61]⟩,
  ⟨5039,11,[2,11,229]⟩,
  ⟨5081,3,[2,2,2,5,127]⟩,
  ⟨5113,19,[2,2,2,3,3,71]⟩,
  ⟨5303,5,[2,11,241]⟩,
  ⟨5309,2,[2,2,1327]⟩,
  ⟨5351,11,[2,5,5,107]⟩,
  ⟨5581,6,[2,2,3,3,5,31]⟩,
  ⟨5749,2,[2,2,3,479]⟩,
  ⟨5779,2,[2,3,3,3,107]⟩,
  ⟨5821,6,[2,2,3,5,97]⟩,
  ⟨5849,3,[2,2,2,17,43]⟩,
  ⟨5939,2,[2,2969]⟩ ]

def batch12 : List Row := [
  ⟨6043,5,[2,3,19,53]⟩,
  ⟨6079,17,[2,3,1013]⟩,
  ⟨6131,2,[2,5,613]⟩,
  ⟨6133,5,[2,2,3,7,73]⟩,
  ⟨6173,2,[2,2,1543]⟩,
  ⟨6269,2,[2,2,1567]⟩,
  ⟨6329,3,[2,2,2,7,113]⟩,
  ⟨6343,3,[2,3,7,151]⟩,
  ⟨6389,2,[2,2,1597]⟩,
  ⟨6653,2,[2,2,1663]⟩,
  ⟨6673,5,[2,2,2,2,3,139]⟩,
  ⟨6823,3,[2,3,3,379]⟩,
  ⟨6841,22,[2,2,2,3,3,5,19]⟩,
  ⟨7121,3,[2,2,2,2,5,89]⟩,
  ⟨7309,6,[2,2,3,3,7,29]⟩,
  ⟨7499,2,[2,23,163]⟩,
  ⟨7507,2,[2,3,3,3,139]⟩,
  ⟨7559,13,[2,3779]⟩,
  ⟨7643,2,[2,3821]⟩,
  ⟨7867,3,[2,3,3,19,23]⟩,
  ⟨7873,5,[2,2,2,2,2,2,3,41]⟩,
  ⟨7927,3,[2,3,1321]⟩,
  ⟨7933,2,[2,2,3,661]⟩,
  ⟨7951,6,[2,3,5,5,53]⟩ ]

def batch13 : List Row := [
  ⟨8087,5,[2,13,311]⟩,
  ⟨8171,2,[2,5,19,43]⟩,
  ⟨8191,17,[2,3,3,5,7,13]⟩,
  ⟨8221,2,[2,2,3,5,137]⟩,
  ⟨8363,2,[2,37,113]⟩,
  ⟨8707,5,[2,3,1451]⟩,
  ⟨8737,5,[2,2,2,2,2,3,7,13]⟩,
  ⟨8747,2,[2,4373]⟩,
  ⟨8849,3,[2,2,2,2,7,79]⟩,
  ⟨9029,2,[2,2,37,61]⟩,
  ⟨9239,19,[2,31,149]⟩,
  ⟨9257,3,[2,2,2,13,89]⟩,
  ⟨9479,7,[2,7,677]⟩,
  ⟨9511,3,[2,3,5,317]⟩,
  ⟨9649,7,[2,2,2,2,3,3,67]⟩,
  ⟨9677,2,[2,2,41,59]⟩,
  ⟨9767,5,[2,19,257]⟩,
  ⟨9859,2,[2,3,31,53]⟩,
  ⟨9883,2,[2,3,3,3,3,61]⟩,
  ⟨9907,2,[2,3,13,127]⟩,
  ⟨10007,5,[2,5003]⟩,
  ⟨10069,2,[2,2,3,839]⟩,
  ⟨10159,3,[2,3,1693]⟩,
  ⟨10247,5,[2,47,109]⟩ ]

def batch14 : List Row := [
  ⟨10253,2,[2,2,11,233]⟩,
  ⟨10313,3,[2,2,2,1289]⟩,
  ⟨10589,2,[2,2,2647]⟩,
  ⟨10607,5,[2,5303]⟩,
  ⟨10733,2,[2,2,2683]⟩,
  ⟨10771,3,[2,3,5,359]⟩,
  ⟨10789,2,[2,2,3,29,31]⟩,
  ⟨11083,2,[2,3,1847]⟩,
  ⟨11149,10,[2,2,3,929]⟩,
  ⟨11213,2,[2,2,2803]⟩,
  ⟨11261,2,[2,2,5,563]⟩,
  ⟨11369,3,[2,2,2,7,7,29]⟩,
  ⟨11699,2,[2,5849]⟩,
  ⟨11897,3,[2,2,2,1487]⟩,
  ⟨11927,5,[2,67,89]⟩,
  ⟨12037,5,[2,2,3,17,59]⟩,
  ⟨12101,3,[2,2,5,5,11,11]⟩,
  ⟨12269,2,[2,2,3067]⟩,
  ⟨12281,3,[2,2,2,5,307]⟩,
  ⟨12343,7,[2,3,11,11,17]⟩,
  ⟨12347,2,[2,6173]⟩,
  ⟨12539,2,[2,6269]⟩,
  ⟨12841,21,[2,2,2,3,5,107]⟩,
  ⟨12917,2,[2,2,3229]⟩ ]

def batch15 : List Row := [
  ⟨13171,11,[2,3,5,439]⟩,
  ⟨13421,10,[2,2,5,11,61]⟩,
  ⟨13463,5,[2,53,127]⟩,
  ⟨14083,3,[2,3,2347]⟩,
  ⟨14293,6,[2,2,3,3,397]⟩,
  ⟨14447,5,[2,31,233]⟩,
  ⟨14813,2,[2,2,7,23,23]⟩,
  ⟨15073,5,[2,2,2,2,2,3,157]⟩,
  ⟨15091,2,[2,3,5,503]⟩,
  ⟨15667,2,[2,3,7,373]⟩,
  ⟨16063,5,[2,3,2677]⟩,
  ⟨16217,3,[2,2,2,2027]⟩,
  ⟨16381,2,[2,2,3,3,5,7,13]⟩,
  ⟨16417,10,[2,2,2,2,2,3,3,3,19]⟩,
  ⟨16447,3,[2,3,2741]⟩,
  ⟨16651,2,[2,3,3,5,5,37]⟩,
  ⟨17123,2,[2,7,1223]⟩,
  ⟨17159,7,[2,23,373]⟩,
  ⟨17291,6,[2,5,7,13,19]⟩,
  ⟨17443,2,[2,3,3,3,17,19]⟩,
  ⟨18059,2,[2,9029]⟩,
  ⟨18211,7,[2,3,5,607]⟩,
  ⟨18223,3,[2,3,3037]⟩,
  ⟨19081,17,[2,2,2,3,3,5,53]⟩ ]

def batch16 : List Row := [
  ⟨19423,3,[2,3,3,13,83]⟩,
  ⟨19429,6,[2,2,3,1619]⟩,
  ⟨19531,13,[2,3,3,5,7,31]⟩,
  ⟨19841,3,[2,2,2,2,2,2,2,5,31]⟩,
  ⟨19979,2,[2,7,1427]⟩,
  ⟨20051,2,[2,5,5,401]⟩,
  ⟨20177,3,[2,2,2,2,13,97]⟩,
  ⟨20507,2,[2,10253]⟩,
  ⟨20611,2,[2,3,3,5,229]⟩,
  ⟨21101,2,[2,2,5,5,211]⟩,
  ⟨21157,2,[2,2,3,41,43]⟩,
  ⟨21179,2,[2,10589]⟩,
  ⟨21323,5,[2,7,1523]⟩,
  ⟨21467,2,[2,10733]⟩,
  ⟨21491,2,[2,5,7,307]⟩,
  ⟨22031,7,[2,5,2203]⟩,
  ⟨22039,6,[2,3,3673]⟩,
  ⟨22433,3,[2,2,2,2,2,701]⟩,
  ⟨22721,3,[2,2,2,2,2,2,5,71]⟩,
  ⟨22727,5,[2,11,1033]⟩,
  ⟨22739,2,[2,11369]⟩,
  ⟨22963,3,[2,3,43,89]⟩,
  ⟨23399,17,[2,11699]⟩,
  ⟨24953,3,[2,2,2,3119]⟩ ]

def batch17 : List Row := [
  ⟨25031,13,[2,5,2503]⟩,
  ⟨25057,5,[2,2,2,2,2,3,3,3,29]⟩,
  ⟨25391,7,[2,5,2539]⟩,
  ⟨25657,5,[2,2,2,3,1069]⟩,
  ⟨26317,6,[2,2,3,3,17,43]⟩,
  ⟨28349,2,[2,2,19,373]⟩,
  ⟨28661,2,[2,2,5,1433]⟩,
  ⟨29867,2,[2,109,137]⟩,
  ⟨31817,3,[2,2,2,41,97]⟩,
  ⟨32887,3,[2,3,3,3,3,7,29]⟩,
  ⟨34319,19,[2,17159]⟩,
  ⟨34583,5,[2,17291]⟩,
  ⟨35089,11,[2,2,2,2,3,17,43]⟩,
  ⟨35993,3,[2,2,2,11,409]⟩,
  ⟨37363,3,[2,3,13,479]⟩,
  ⟨37633,5,[2,2,2,2,2,2,2,2,3,7,7]⟩,
  ⟨37657,5,[2,2,2,3,3,523]⟩,
  ⟨37783,3,[2,3,3,2099]⟩,
  ⟨38011,2,[2,3,5,7,181]⟩,
  ⟨38917,5,[2,2,3,3,23,47]⟩,
  ⟨40087,3,[2,3,3,17,131]⟩,
  ⟨40637,2,[2,2,10159]⟩,
  ⟨40813,2,[2,2,3,19,179]⟩,
  ⟨41737,5,[2,2,2,3,37,47]⟩ ]

def batch18 : List Row := [
  ⟨42013,6,[2,2,3,3,3,389]⟩,
  ⟨42197,2,[2,2,7,11,137]⟩,
  ⟨44501,2,[2,2,5,5,5,89]⟩,
  ⟨45343,6,[2,3,3,11,229]⟩,
  ⟨45403,3,[2,3,7,23,47]⟩,
  ⟨46073,5,[2,2,2,13,443]⟩,
  ⟨47527,3,[2,3,89,89]⟩,
  ⟨48589,10,[2,2,3,4049]⟩,
  ⟨54869,2,[2,2,11,29,43]⟩,
  ⟨55213,2,[2,2,3,43,107]⟩,
  ⟨55441,38,[2,2,2,2,3,3,5,7,11]⟩,
  ⟨57791,26,[2,5,5779]⟩,
  ⟨58831,11,[2,3,5,37,53]⟩,
  ⟨59083,2,[2,3,43,229]⟩,
  ⟨61483,2,[2,3,10247]⟩,
  ⟨61651,2,[2,3,3,5,5,137]⟩,
  ⟨62099,2,[2,61,509]⟩,
  ⟨63463,5,[2,3,7,1511]⟩,
  ⟨63487,3,[2,3,3,3527]⟩,
  ⟨63727,6,[2,3,13,19,43]⟩,
  ⟨64627,5,[2,3,10771]⟩,
  ⟨66499,2,[2,3,11083]⟩,
  ⟨66653,2,[2,2,19,877]⟩,
  ⟨66931,3,[2,3,5,23,97]⟩ ]

def batch19 : List Row := [
  ⟨67901,3,[2,2,5,5,7,97]⟩,
  ⟨68639,7,[2,34319]⟩,
  ⟨71563,2,[2,3,11927]⟩,
  ⟨71987,2,[2,35993]⟩,
  ⟨73091,2,[2,5,7309]⟩,
  ⟨77711,14,[2,5,19,409]⟩,
  ⟨80173,6,[2,2,3,3,17,131]⟩,
  ⟨80669,2,[2,2,7,43,67]⟩,
  ⟨81509,2,[2,2,7,41,71]⟩,
  ⟨83791,3,[2,3,3,5,7,7,19]⟩,
  ⟨84521,3,[2,2,2,5,2113]⟩,
  ⟨85147,2,[2,3,23,617]⟩,
  ⟨86297,3,[2,2,2,7,23,67]⟩,
  ⟨87421,6,[2,2,3,5,31,47]⟩,
  ⟨88129,11,[2,2,2,2,2,2,3,3,3,3,17]⟩,
  ⟨90203,2,[2,7,17,379]⟩,
  ⟨93719,13,[2,47,997]⟩,
  ⟨97303,3,[2,3,16217]⟩,
  ⟨98269,2,[2,2,3,19,431]⟩,
  ⟨98429,2,[2,2,11,2237]⟩,
  ⟨99907,2,[2,3,16651]⟩,
  ⟨100069,10,[2,2,3,31,269]⟩,
  ⟨100357,2,[2,2,3,8363]⟩,
  ⟨101663,5,[2,11,4621]⟩ ]

def batch20 : List Row := [
  ⟨103993,5,[2,2,2,3,7,619]⟩,
  ⟨104851,13,[2,3,3,5,5,233]⟩,
  ⟨106411,2,[2,3,5,3547]⟩,
  ⟨106669,19,[2,2,3,3,2963]⟩,
  ⟨109423,3,[2,3,3,6079]⟩,
  ⟨112559,13,[2,167,337]⟩,
  ⟨122741,2,[2,2,5,17,19,19]⟩,
  ⟨124543,5,[2,3,3,11,17,37]⟩,
  ⟨126943,6,[2,3,21157]⟩,
  ⟨130073,3,[2,2,2,71,229]⟩,
  ⟨131071,3,[2,3,5,17,257]⟩,
  ⟨131711,13,[2,5,13171]⟩,
  ⟨132707,2,[2,7,9479]⟩,
  ⟨132887,5,[2,13,19,269]⟩,
  ⟨135059,2,[2,7,11,877]⟩,
  ⟨137147,2,[2,47,1459]⟩,
  ⟨150301,2,[2,2,3,3,5,5,167]⟩,
  ⟨153319,11,[2,3,11,23,101]⟩,
  ⟨155383,6,[2,3,19,29,47]⟩,
  ⟨155423,5,[2,77711]⟩,
  ⟨156217,5,[2,2,2,3,23,283]⟩,
  ⟨157133,2,[2,2,163,241]⟩,
  ⟨164953,5,[2,2,2,3,3,29,79]⟩,
  ⟨178697,5,[2,2,2,7,3191]⟩ ]

def batch21 : List Row := [
  ⟨185951,17,[2,5,5,3719]⟩,
  ⟨189901,2,[2,2,3,3,5,5,211]⟩,
  ⟨211681,13,[2,2,2,2,2,3,3,3,5,7,7]⟩,
  ⟨228223,5,[2,3,3,31,409]⟩,
  ⟨253951,3,[2,3,5,5,1693]⟩,
  ⟨260047,5,[2,3,3,14447]⟩,
  ⟨262111,13,[2,3,5,8737]⟩,
  ⟨262369,11,[2,2,2,2,2,3,3,911]⟩,
  ⟨263071,3,[2,3,3,5,37,79]⟩,
  ⟨263167,6,[2,3,23,1907]⟩,
  ⟨271969,14,[2,2,2,2,2,3,2833]⟩,
  ⟨273061,2,[2,2,3,3,5,37,41]⟩,
  ⟨273943,3,[2,3,3,3,3,19,89]⟩,
  ⟨285643,3,[2,3,3,7,2267]⟩,
  ⟨287141,2,[2,2,5,7,7,293]⟩,
  ⟨290107,2,[2,3,3,71,227]⟩,
  ⟨291569,3,[2,2,2,2,18223]⟩,
  ⟨303361,23,[2,2,2,2,2,2,2,2,3,5,79]⟩,
  ⟨312397,6,[2,2,3,7,3719]⟩,
  ⟨312673,10,[2,2,2,2,2,3,3257]⟩,
  ⟨335893,2,[2,2,3,23,1217]⟩,
  ⟨337091,2,[2,5,13,2593]⟩,
  ⟨339959,7,[2,43,59,67]⟩,
  ⟨350891,2,[2,5,35089]⟩ ]

def batch22 : List Row := [
  ⟨365369,3,[2,2,2,109,419]⟩,
  ⟨370723,2,[2,3,11,41,137]⟩,
  ⟨372353,3,[2,2,2,2,2,2,2,2909]⟩,
  ⟨383051,2,[2,5,5,47,163]⟩,
  ⟨384913,30,[2,2,2,2,3,3,3,3,3,3,3,11]⟩,
  ⟨405817,5,[2,2,2,3,37,457]⟩,
  ⟨446401,13,[2,2,2,2,2,2,3,3,5,5,31]⟩,
  ⟨455809,11,[2,2,2,2,2,2,2,3,1187]⟩,
  ⟨492511,6,[2,3,5,16417]⟩,
  ⟨497303,5,[2,13,31,617]⟩,
  ⟨507901,2,[2,2,3,5,5,1693]⟩,
  ⟨509909,2,[2,2,7,18211]⟩,
  ⟨524221,2,[2,2,3,5,8737]⟩,
  ⟨524287,3,[2,3,3,3,7,19,73]⟩,
  ⟨528391,3,[2,3,3,3,5,19,103]⟩,
  ⟨549023,5,[2,211,1301]⟩,
  ⟨564257,3,[2,2,2,2,2,7,11,229]⟩,
  ⟨574283,2,[2,287141]⟩,
  ⟨579563,2,[2,181,1601]⟩,
  ⟨602047,5,[2,3,3,3,11149]⟩,
  ⟨602143,3,[2,3,100357]⟩,
  ⟨622477,2,[2,2,3,3,17291]⟩,
  ⟨643373,2,[2,2,41,3923]⟩,
  ⟨644869,2,[2,2,3,3,3,7,853]⟩ ]

def batch23 : List Row := [
  ⟨654053,2,[2,2,7,7,47,71]⟩,
  ⟨655387,2,[2,3,19,5749]⟩,
  ⟨679919,7,[2,339959]⟩,
  ⟨699761,3,[2,2,2,2,5,8747]⟩,
  ⟨724331,2,[2,5,113,641]⟩,
  ⟨729679,3,[2,3,31,3923]⟩,
  ⟨744707,2,[2,372353]⟩,
  ⟨751913,3,[2,2,2,7,29,463]⟩,
  ⟨758929,7,[2,2,2,2,3,97,163]⟩,
  ⟨761441,3,[2,2,2,2,2,5,4759]⟩,
  ⟨818821,7,[2,2,3,3,5,4549]⟩,
  ⟨847219,2,[2,3,337,419]⟩,
  ⟨1015423,3,[2,3,83,2039]⟩,
  ⟨1019713,5,[2,2,2,2,2,2,3,47,113]⟩,
  ⟨1020001,7,[2,2,2,2,2,3,5,5,5,5,17]⟩,
  ⟨1048447,5,[2,3,3,7,53,157]⟩,
  ⟨1048573,2,[2,2,3,3,3,7,19,73]⟩,
  ⟨1052287,3,[2,3,109,1609]⟩,
  ⟨1070429,2,[2,2,41,61,107]⟩,
  ⟨1107523,2,[2,3,3,13,4733]⟩,
  ⟨1157591,7,[2,5,7,23,719]⟩,
  ⟨1159127,5,[2,579563]⟩,
  ⟨1178767,3,[2,3,3,3,83,263]⟩,
  ⟨1244953,7,[2,2,2,3,3,17291]⟩ ]

def batch24 : List Row := [
  ⟨1257961,7,[2,2,2,3,5,11,953]⟩,
  ⟨1291009,13,[2,2,2,2,2,2,2,2,3,41,41]⟩,
  ⟨1301257,10,[2,2,2,3,3,11,31,53]⟩,
  ⟨1595771,2,[2,5,11,89,163]⟩,
  ⟨1606741,2,[2,2,3,5,61,439]⟩,
  ⟨1769281,7,[2,2,2,2,2,2,3,5,19,97]⟩,
  ⟨1941881,6,[2,2,2,5,43,1129]⟩,
  ⟨1979141,2,[2,2,5,17,5821]⟩,
  ⟨2015359,3,[2,3,335893]⟩,
  ⟨2029567,3,[2,3,7,11,23,191]⟩,
  ⟨2031103,3,[2,3,3,3,29,1297]⟩,
  ⟨2096893,2,[2,2,3,3,7,53,157]⟩,
  ⟨2104567,3,[2,3,17,47,439]⟩,
  ⟨2113567,3,[2,3,7,7,7,13,79]⟩,
  ⟨2219831,11,[2,5,139,1597]⟩,
  ⟨2249171,2,[2,5,7,11,23,127]⟩,
  ⟨2434903,3,[2,3,405817]⟩,
  ⟨2474917,2,[2,2,3,31,6653]⟩,
  ⟨2499943,6,[2,3,37,11261]⟩,
  ⟨2499967,3,[2,3,3,7,19841]⟩,
  ⟨2509861,6,[2,2,3,5,59,709]⟩,
  ⟨2549081,3,[2,2,2,5,63727]⟩,
  ⟨2643871,3,[2,3,5,88129]⟩,
  ⟨2705419,10,[2,3,3,150301]⟩ ]

def batch25 : List Row := [
  ⟨2901071,23,[2,5,290107]⟩,
  ⟨2968711,3,[2,3,5,17,5821]⟩,
  ⟨2972843,2,[2,23,64627]⟩,
  ⟨3020117,2,[2,2,11,68639]⟩,
  ⟨3069823,3,[2,3,7,73091]⟩,
  ⟨3126731,2,[2,5,312673]⟩,
  ⟨3161341,2,[2,2,3,3,5,7,13,193]⟩,
  ⟨3273001,22,[2,2,2,3,5,5,5,1091]⟩,
  ⟨3325159,3,[2,3,3,3,139,443]⟩,
  ⟨3333257,3,[2,2,2,37,11261]⟩,
  ⟨3423461,2,[2,2,5,17,10069]⟩,
  ⟨3885017,3,[2,2,2,179,2713]⟩,
  ⟨3923279,19,[2,47,41737]⟩,
  ⟨4074991,6,[2,3,5,41,3313]⟩,
  ⟨4095037,5,[2,2,3,3,3,3,3,11,383]⟩,
  ⟨4194271,6,[2,3,3,5,29,1607]⟩,
  ⟨4209151,7,[2,3,5,5,11,2551]⟩,
  ⟨4226107,2,[2,3,31,22721]⟩,
  ⟨4299697,5,[2,2,2,2,3,3,3,37,269]⟩,
  ⟨4616627,5,[2,7,29,83,137]⟩,
  ⟨4624987,3,[2,3,17,45343]⟩,
  ⟨4785769,11,[2,2,2,3,3,13,5113]⟩,
  ⟨4957103,5,[2,109,22739]⟩,
  ⟨4959587,2,[2,257,9649]⟩ ]

def batch26 : List Row := [
  ⟨4980127,6,[2,3,37,22433]⟩,
  ⟨4990753,10,[2,2,2,2,2,3,3,13,31,43]⟩,
  ⟨4998823,3,[2,3,241,3457]⟩,
  ⟨4998943,3,[2,3,3,3,13,7121]⟩,
  ⟨4999933,6,[2,2,3,3,7,19841]⟩,
  ⟨5060827,2,[2,3,3,3,93719]⟩,
  ⟨5107439,14,[2,7,97,3761]⟩,
  ⟨6412121,3,[2,2,2,5,11,13,19,59]⟩,
  ⟨6447787,3,[2,3,109,9859]⟩,
  ⟨6527249,3,[2,2,2,2,7,13,4483]⟩,
  ⟨6846923,2,[2,3423461]⟩,
  ⟨6855659,2,[2,17,17,29,409]⟩,
  ⟨7077127,3,[2,3,7,167,1009]⟩,
  ⟨7147039,15,[2,3,17,41,1709]⟩,
  ⟨7334023,3,[2,3,163,7499]⟩,
  ⟨7428997,2,[2,2,3,3,3,3,3,7643]⟩,
  ⟨8017301,2,[2,2,5,5,80173]⟩,
  ⟨8126401,11,[2,2,2,2,2,2,3,5,5,1693]⟩,
  ⟨8126431,6,[2,3,5,13,67,311]⟩,
  ⟨8173453,2,[2,2,3,7,97303]⟩,
  ⟨8418271,3,[2,3,5,7,40087]⟩,
  ⟨8451187,2,[2,3,1103,1277]⟩,
  ⟨8460797,2,[2,2,379,5581]⟩,
  ⟨8662657,7,[2,2,2,2,2,2,2,3,17,1327]⟩ ]

def batch27 : List Row := [
  ⟨8668193,3,[2,2,2,2,2,13,67,311]⟩,
  ⟨8873591,11,[2,5,11,80669]⟩,
  ⟨9156743,5,[2,7,654053]⟩,
  ⟨9370033,5,[2,2,2,2,3,7,79,353]⟩,
  ⟨9630661,2,[2,2,3,5,13,12347]⟩,
  ⟨9640447,3,[2,3,1606741]⟩,
  ⟨9731671,3,[2,3,5,13,24953]⟩,
  ⟨9943873,19,[2,2,2,2,2,2,3,67,773]⟩,
  ⟨9960217,5,[2,2,2,3,7,101,587]⟩,
  ⟨9980293,2,[2,2,3,7,17,29,241]⟩,
  ⟨9996703,5,[2,3,41,40637]⟩,
  ⟨9997951,3,[2,3,5,5,66653]⟩,
  ⟨10396081,7,[2,2,2,2,3,3,3,5,4813]⟩,
  ⟨10611551,11,[2,5,5,83,2557]⟩,
  ⟨10862681,3,[2,2,2,5,19,14293]⟩,
  ⟨10873601,3,[2,2,2,2,2,2,2,2,5,5,1699]⟩,
  ⟨10886899,2,[2,3,11,164953]⟩,
  ⟨11874847,5,[2,3,1979141]⟩,
  ⟨12177839,7,[2,1303,4673]⟩,
  ⟨12216493,5,[2,2,3,3,439,773]⟩,
  ⟨12640211,6,[2,5,11,151,761]⟩,
  ⟨12824243,2,[2,6412121]⟩,
  ⟨14154247,3,[2,3,3,23,179,191]⟩,
  ⟨14157823,6,[2,3,7,337091]⟩ ]

def batch28 : List Row := [
  ⟨14894141,3,[2,2,5,744707]⟩,
  ⟨14988971,2,[2,5,83,18059]⟩,
  ⟨15076097,3,[2,2,2,2,2,2,2,2,7,47,179]⟩,
  ⟨15083023,6,[2,3,233,10789]⟩,
  ⟨15650309,2,[2,2,131,29867]⟩,
  ⟨15719681,6,[2,2,2,2,2,2,2,2,5,12281]⟩,
  ⟨15744961,31,[2,2,2,2,2,2,3,3,5,7,11,71]⟩,
  ⟨16248703,3,[2,3,17,241,661]⟩,
  ⟨16249951,6,[2,3,3,3,5,5,12037]⟩,
  ⟨16252801,14,[2,2,2,2,2,2,2,3,5,5,1693]⟩,
  ⟨16252861,17,[2,2,3,5,13,67,311]⟩,
  ⟨16294021,2,[2,2,3,5,19,14293]⟩,
  ⟨16310401,17,[2,2,2,2,2,2,2,3,5,5,1699]⟩,
  ⟨16315423,3,[2,3,281,9677]⟩,
  ⟨16316353,10,[2,2,2,2,2,2,3,3,13,2179]⟩,
  ⟨16413451,3,[2,3,5,5,109423]⟩,
  ⟨16777183,3,[2,3,223,12539]⟩,
  ⟨16842751,3,[2,3,5,5,5,17,1321]⟩,
  ⟨16859107,2,[2,3,3,11,85147]⟩,
  ⟨16904431,15,[2,3,3,3,5,137,457]⟩,
  ⟨17326207,3,[2,3,3,157,6131]⟩,
  ⟨17345023,3,[2,3,137,21101]⟩,
  ⟨17569807,3,[2,3,17,281,613]⟩,
  ⟨17747183,5,[2,8873591]⟩ ]

def batch29 : List Row := [
  ⟨19278463,5,[2,3,7,7,23,2851]⟩,
  ⟨19886533,5,[2,2,3,17,71,1373]⟩,
  ⟨19966657,10,[2,2,2,2,2,2,3,103993]⟩,
  ⟨19999543,3,[2,3,3333257]⟩,
  ⟨21233957,2,[2,2,1277,4157]⟩,
  ⟨21755137,5,[2,2,2,2,2,2,2,2,3,13,2179]⟩,
  ⟨25798183,5,[2,3,4299697]⟩,
  ⟨26560657,5,[2,2,2,2,3,3,3,61483]⟩,
  ⟨26663183,5,[2,7,13,43,3407]⟩,
  ⟨26771861,3,[2,2,5,67,19979]⟩,
  ⟨28308493,5,[2,2,3,3,23,179,191]⟩,
  ⟨29212543,5,[2,3,3,3,347,1559]⟩,
  ⟨29326783,3,[2,3,823,5939]⟩,
  ⟨29715989,2,[2,2,7428997]⟩,
  ⟨29931719,11,[2,241,62099]⟩,
  ⟨30364963,5,[2,3,5060827]⟩,
  ⟨32505727,3,[2,3,11,492511]⟩,
  ⟨32620801,7,[2,2,2,2,2,2,2,2,3,5,5,1699]⟩,
  ⟨33548287,3,[2,3,137,40813]⟩,
  ⟨33554167,3,[2,3,239,23399]⟩,
  ⟨33673207,5,[2,3,7,19,42197]⟩,
  ⟨33762023,5,[2,7,23,104851]⟩,
  ⟨35488727,5,[2,7,13,227,859]⟩,
  ⟨35494367,5,[2,17747183]⟩ ]

def batch30 : List Row := [
  ⟨35523877,2,[2,2,3,41,103,701]⟩,
  ⟨35554759,3,[2,3,1889,3137]⟩,
  ⟨37520773,2,[2,2,3,3126731]⟩,
  ⟨38686723,2,[2,3,6447787]⟩,
  ⟨39100001,3,[2,2,2,2,2,5,5,5,5,5,17,23]⟩,
  ⟨39845887,3,[2,3,59,112559]⟩,
  ⟨40853041,13,[2,2,2,2,3,5,17,17,19,31]⟩,
  ⟨45686461,2,[2,2,3,5,761441]⟩,
  ⟨46358329,7,[2,2,2,3,19,101663]⟩,
  ⟨48598331,2,[2,5,11,107,4129]⟩,
  ⟨60939757,5,[2,2,3,3,3,564257]⟩,
  ⟨61189081,11,[2,2,2,3,5,509909]⟩,
  ⟨61534079,17,[2,967,31817]⟩,
  ⟨64946143,3,[2,3,3,19,189901]⟩,
  ⟨65003713,10,[2,2,2,2,2,2,3,19,103,173]⟩,
  ⟨65011447,3,[2,3,3,29,124543]⟩,
  ⟨65176087,11,[2,3,10862681]⟩,
  ⟨65241601,11,[2,2,2,2,2,2,2,2,2,3,5,5,1699]⟩,
  ⟨65241607,3,[2,3,10873601]⟩,
  ⟨67108351,6,[2,3,5,5,17,26317]⟩,
  ⟨67346143,3,[2,3,37,303361]⟩,
  ⟨67524047,5,[2,33762023]⟩,
  ⟨67593061,2,[2,2,3,3,5,137,2741]⟩,
  ⟨69304831,6,[2,3,5,7,401,823]⟩ ]

def batch31 : List Row := [
  ⟨77070463,3,[2,3,7,173,10607]⟩,
  ⟨79682047,3,[2,3,167,281,283]⟩,
  ⟨80311471,6,[2,3,5,443,6043]⟩,
  ⟨91372921,7,[2,2,2,3,5,761441]⟩,
  ⟨93624407,5,[2,17,431,6389]⟩,
  ⟨94318087,3,[2,3,15719681]⟩,
  ⟨96487021,13,[2,2,3,3,5,7,73,1049]⟩,
  ⟨97464449,3,[2,2,2,2,2,2,2,761441]⟩,
  ⟨108512429,2,[2,2,17,1595771]⟩,
  ⟨114277459,2,[2,3,29,277,2371]⟩,
  ⟨116916223,6,[2,3,23,847219]⟩,
  ⟨123874349,2,[2,2,13,193,12343]⟩,
  ⟨129860113,7,[2,2,2,2,3,2705419]⟩,
  ⟨130042153,7,[2,2,2,3,3,3,602047]⟩,
  ⟨130368031,3,[2,3,5,13,223,1499]⟩,
  ⟨130530823,3,[2,3,21755137]⟩,
  ⟨131041153,5,[2,2,2,2,2,2,2,3,3,3,3,3,11,383]⟩,
  ⟨134455793,3,[2,2,2,2,23,365369]⟩,
  ⟨134725567,5,[2,3,31,724331]⟩,
  ⟨134742007,10,[2,3,3,7,53,20177]⟩,
  ⟨139151107,3,[2,3,3,29,127,2099]⟩,
  ⟨144237997,13,[2,2,3,3,3,3,3,7,17,29,43]⟩,
  ⟨148833431,13,[2,5,113,131711]⟩,
  ⟨154841767,3,[2,3,1031,25031]⟩ ]

def batch32 : List Row := [
  ⟨159353983,17,[2,3,3,23,384913]⟩,
  ⟨159354367,3,[2,3,101,439,599]⟩,
  ⟨159363487,3,[2,3,3,83,106669]⟩,
  ⟨159363943,3,[2,3,26560657]⟩,
  ⟨159684703,3,[2,3,19,61,22963]⟩,
  ⟨160583881,11,[2,2,2,3,5,41,127,257]⟩,
  ⟨160631167,3,[2,3,26771861]⟩,
  ⟨169215941,2,[2,2,5,8460797]⟩,
  ⟨169708621,2,[2,2,3,5,17,379,439]⟩,
  ⟨188634961,26,[2,2,2,2,3,3,3,5,23,3797]⟩,
  ⟨214044011,2,[2,5,151,229,619]⟩,
  ⟨222053549,2,[2,2,43,1291009]⟩,
  ⟨234600007,5,[2,3,39100001]⟩,
  ⟨237727913,3,[2,2,2,29715989]⟩,
  ⟨243759029,2,[2,2,60939757]⟩,
  ⟨259979263,3,[2,3,433,100069]⟩,
  ⟨260045791,6,[2,3,5,8668193]⟩,
  ⟨261061627,2,[2,3,7,911,6823]⟩,
  ⟨263215361,6,[2,2,2,2,2,2,2,2,5,19,79,137]⟩,
  ⟨268353541,2,[2,2,3,3,3,5,7,13,43,127]⟩,
  ⟨269484013,2,[2,2,3,3,7,53,20177]⟩,
  ⟨277382177,3,[2,2,2,2,2,8668193]⟩,
  ⟨309493783,3,[2,3,3,13,103,12841]⟩,
  ⟨309615853,2,[2,2,3,7,13,37,79,97]⟩ ]

def batch33 : List Row := [
  ⟨309699391,11,[2,3,5,7,11,13,10313]⟩,
  ⟨318184543,10,[2,3,3,13,101,13463]⟩,
  ⟨319368193,5,[2,2,2,2,2,2,2,2,2,2,3,11,13,727]⟩,
  ⟨319895551,3,[2,3,3,5,5,13,149,367]⟩,
  ⟨319953691,3,[2,3,3,5,7,23,71,311]⟩,
  ⟨319992703,3,[2,3,61,107,8171]⟩,
  ⟨321128701,2,[2,2,3,5,5,1070429]⟩,
  ⟨321167761,7,[2,2,2,2,3,5,41,127,257]⟩,
  ⟨321184207,3,[2,3,3,7,2549081]⟩,
  ⟨321261727,3,[2,3,53,59,17123]⟩,
  ⟨330345937,5,[2,2,2,2,3,3,1481,1549]⟩,
  ⟨341221921,7,[2,2,2,2,2,3,5,13,149,367]⟩,
  ⟨343635451,2,[2,3,5,5,17,17,7927]⟩,
  ⟨346293637,5,[2,2,3,13,2219831]⟩,
  ⟨371337089,3,[2,2,2,2,2,2,2,2901071]⟩,
  ⟨377272351,6,[2,3,3,3,5,5,7,13,37,83]⟩,
  ⟨381479491,2,[2,3,3,3,5,7,17,31,383]⟩,
  ⟨389967911,7,[2,5,31,1257961]⟩,
  ⟨452282911,3,[2,3,5,15076097]⟩,
  ⟨454654183,5,[2,3,571,132707]⟩,
  ⟨492272633,3,[2,2,2,61534079]⟩,
  ⟨503745161,3,[2,2,2,5,149,84521]⟩,
  ⟨519962623,3,[2,3,43,2015359]⟩,
  ⟨521390497,7,[2,2,2,2,2,3,11,23,21467]⟩ ]

def batch34 : List Row := [
  ⟨522179921,11,[2,2,2,2,5,6527249]⟩,
  ⟨523636471,3,[2,3,3,5,7,29,28661]⟩,
  ⟨536866807,3,[2,3,7,47,271969]⟩,
  ⟨538754833,5,[2,2,2,2,3,3,7,11,48589]⟩,
  ⟨538770943,6,[2,3,3,29931719]⟩,
  ⟨540744487,6,[2,3,2371,38011]⟩,
  ⟨543054877,2,[2,2,3,7,13,497303]⟩,
  ⟨554410111,12,[2,3,5,29,659,967]⟩,
  ⟨556299949,2,[2,2,3,46358329]⟩,
  ⟨616482553,15,[2,2,2,3,7,983,3733]⟩,
  ⟨618972163,2,[2,3,41,727,3461]⟩,
  ⟨619156393,10,[2,2,2,3,25798183]⟩,
  ⟨619172797,6,[2,2,3,11,31,337,449]⟩,
  ⟨619398781,14,[2,2,3,5,7,11,13,10313]⟩,
  ⟨637453951,6,[2,3,5,5,7,47,12917]⟩,
  ⟨637532953,5,[2,2,2,3,7,23,139,1187]⟩,
  ⟨638797087,3,[2,3,3,35488727]⟩,
  ⟨638971903,3,[2,3,3,3,3,3,151,8707]⟩,
  ⟨639985663,3,[2,3,3,35554759]⟩,
  ⟨642257401,13,[2,2,2,3,5,5,1070429]⟩,
  ⟨642290287,3,[2,3,11,9731671]⟩,
  ⟨659110873,5,[2,2,2,3,7,3923279]⟩,
  ⟨726737657,3,[2,2,2,7507,12101]⟩,
  ⟨730965181,10,[2,2,3,5,11,1107523]⟩ ]

def batch35 : List Row := [
  ⟨759749503,3,[2,3,4987,25391]⟩,
  ⟨764422453,2,[2,2,3,3,21233957]⟩,
  ⟨775064239,11,[2,3,13,17,59,9907]⟩,
  ⟨840029039,11,[2,167,311,8087]⟩,
  ⟨942650881,17,[2,2,2,2,2,2,2,2,2,3,5,122741]⟩,
  ⟨1007496961,29,[2,2,2,2,2,2,2,2,3,5,262369]⟩,
  ⟨1043197951,3,[2,3,5,5,83,83791]⟩,
  ⟨1043853253,2,[2,2,3,13,23,59,4931]⟩,
  ⟨1043868703,3,[2,3,19,9156743]⟩,
  ⟨1073733343,6,[2,3,11,757,21491]⟩,
  ⟨1077538303,3,[2,3,3,3,3,3,17,41,3181]⟩,
  ⟨1077542911,3,[2,3,3,5,67,178697]⟩,
  ⟨1085977657,5,[2,2,2,3,3,15083023]⟩,
  ⟨1114007701,2,[2,2,3,5,5,13,285643]⟩,
  ⟨1149238801,11,[2,2,2,2,3,3,3,5,5,106411]⟩,
  ⟨1208125097,3,[2,2,2,10007,15091]⟩,
  ⟨1238797561,38,[2,2,2,3,5,7,11,13,10313]⟩,
  ⟨1275065983,3,[2,3,3,3,383,61651]⟩,
  ⟨1277938951,3,[2,3,5,5,2767,3079]⟩,
  ⟨1284268177,5,[2,2,2,2,3,3,3,2972843]⟩,
  ⟨1284514801,13,[2,2,2,2,3,5,5,1070429]⟩,
  ⟨1284576463,3,[2,3,3,3,13,887,2063]⟩,
  ⟨1285046911,3,[2,3,3,3,5,7,679919]⟩,
  ⟨1370219281,11,[2,2,2,2,3,5,277,20611]⟩ ]

def batch36 : List Row := [
  ⟨1461930361,7,[2,2,2,3,5,11,1107523]⟩,
  ⟨1876229503,3,[2,3,7,7,73,87421]⟩,
  ⟨1884614923,2,[2,3,3,43,2434903]⟩,
  ⟨2077761823,3,[2,3,346293637]⟩,
  ⟨2081255431,3,[2,3,5,17,199,20507]⟩,
  ⟨2086395391,6,[2,3,3,5,257,90203]⟩,
  ⟨2086395901,2,[2,2,3,5,5,83,83791]⟩,
  ⟨2096658463,3,[2,3,6329,55213]⟩,
  ⟨2147205121,7,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,8737]⟩,
  ⟨2147477503,5,[2,3,17,17,71,17443]⟩,
  ⟨2155606003,5,[2,3,3,11,10886899]⟩,
  ⟨2163635743,5,[2,3,5039,71563]⟩,
  ⟨2164293631,3,[2,3,3,5,17,43,67,491]⟩,
  ⟨2371886021,2,[2,2,5,7,43,47,83,101]⟩,
  ⟨2465740831,6,[2,3,5,7,43,273061]⟩,
  ⟨2476992607,5,[2,3,11,137,273943]⟩,
  ⟨2549823103,3,[2,3,3,23,317,19429]⟩,
  ⟨2550117337,7,[2,2,2,3,13,8173453]⟩,
  ⟨2555600647,3,[2,3,89,4785769]⟩,
  ⟨2559146893,2,[2,2,3,43,4959587]⟩,
  ⟨2559941623,3,[2,3,3,7,31,655387]⟩,
  ⟨2568528133,2,[2,2,3,214044011]⟩,
  ⟨2569941403,2,[2,3,7,61189081]⟩,
  ⟨2775007241,3,[2,2,2,5,17,199,20507]⟩ ]

def batch37 : List Row := [
  ⟨2923933471,3,[2,3,5,97464449]⟩,
  ⟨2970696713,3,[2,2,2,371337089]⟩,
  ⟨3018178783,3,[2,3,3,223,751913]⟩,
  ⟨3156397303,3,[2,3,103,5107439]⟩,
  ⟨3255372871,3,[2,3,5,108512429]⟩,
  ⟨3618247441,22,[2,2,2,2,3,5,97,155423]⟩,
  ⟨3618263287,5,[2,3,3,11,1871,9767]⟩,
  ⟨3637233463,5,[2,3,47,307,42013]⟩,
  ⟨4171251793,10,[2,2,2,2,3,19,53,86297]⟩,
  ⟨4171269631,3,[2,3,5,11,12640211]⟩,
  ⟨4172790781,2,[2,2,3,3,5,257,90203]⟩,
  ⟨4172791801,11,[2,2,2,3,5,5,83,83791]⟩,
  ⟨4293656671,6,[2,3,5,19,53,311,457]⟩,
  ⟨4294148101,2,[2,2,3,5,5,11,1301257]⟩,
  ⟨4296785407,5,[2,3,29,43,574283]⟩,
  ⟨4310171647,5,[2,3,11,107,199,3067]⟩,
  ⟨4310955007,3,[2,3,59,12177839]⟩,
  ⟨4311201793,11,[2,2,2,2,2,2,2,2,2,2,2,3,71,9883]⟩,
  ⟨4311744511,3,[2,3,5,17,53,269,593]⟩,
  ⟨4326991813,5,[2,2,3,3,3,3,11,13,61,1531]⟩,
  ⟨4327139911,3,[2,3,5,144237997]⟩,
  ⟨4328587261,7,[2,2,3,3,5,17,43,67,491]⟩,
  ⟨4456587103,5,[2,3,11,67524047]⟩,
  ⟨4952742037,2,[2,2,3,11,37520773]⟩ ]

def batch38 : List Row := [
  ⟨4953985213,2,[2,2,3,11,137,273943]⟩,
  ⟨5091258631,3,[2,3,5,169708621]⟩,
  ⟨5091844993,5,[2,2,2,2,2,2,2,3,13,1020001]⟩,
  ⟨5099339743,5,[2,3,7,7,787,22039]⟩,
  ⟨5118327463,3,[2,3,17,131,383051]⟩,
  ⟨5119552051,2,[2,3,5,5,43,73,83,131]⟩,
  ⟨5136431473,7,[2,2,2,2,3,3,47,758929]⟩,
  ⟨5561687557,2,[2,2,3,3,3,31,31,41,1307]⟩,
  ⟨7248750583,3,[2,3,1208125097]⟩,
  ⟨8061419551,3,[2,3,5,5,17,3161341]⟩,
  ⟨8321465311,3,[2,3,5,277382177]⟩,
  ⟨8353972063,3,[2,3,3,239,1941881]⟩,
  ⟨8621391871,7,[2,3,3,3,5,7,13,350891]⟩,
  ⟨8655068671,3,[2,3,5,19,257,59083]⟩,
  ⟨8688878047,6,[2,3,3,3,139,1157591]⟩,
  ⟨8758239361,17,[2,2,2,2,2,2,2,3,5,13,350891]⟩,
  ⟨8933426717,2,[2,2,149,14988971]⟩,
  ⟨9864864007,3,[2,3,17,43,2249171]⟩,
  ⟨9910378111,3,[2,3,5,330345937]⟩,
  ⟨10197418213,5,[2,2,3,3,3,3,3,3,1289,2713]⟩,
  ⟨10198679551,7,[2,3,5,5,23,443,6673]⟩,
  ⟨10205649511,12,[2,3,5,7,48598331]⟩,
  ⟨10236657631,13,[2,3,5,341221921]⟩,
  ⟨10240315087,5,[2,3,2339,729679]⟩ ]

def batch39 : List Row := [
  ⟨10276611703,6,[2,3,7,53,4616627]⟩,
  ⟨10279243423,3,[2,3,3,7,7,337,34583]⟩,
  ⟨10280375263,6,[2,3,3,61,197,47527]⟩,
  ⟨11696025631,12,[2,3,5,127,3069823]⟩,
  ⟨12159722713,7,[2,2,2,3,73,443,15667]⟩,
  ⟨13294915321,11,[2,2,2,3,5,7867,14083]⟩,
  ⟨14473053151,3,[2,3,5,5,96487021]⟩,
  ⟨14956845271,7,[2,3,5,103,547,8849]⟩,
  ⟨16650043447,3,[2,3,2775007241]⟩,
  ⟨16688998471,3,[2,3,5,556299949]⟩,
  ⟨16707882511,6,[2,3,3,5,11,127,132887]⟩,
  ⟨17238565633,5,[2,2,2,2,2,2,2,2,3,19,431,2741]⟩,
  ⟨17308028911,3,[2,3,5,19,30364963]⟩,
  ⟨17314316287,6,[2,3,181,271,58831]⟩,
  ⟨17521363733,2,[2,2,3779,1159127]⟩,
  ⟨17759068693,5,[2,2,3,14813,99907]⟩,
  ⟨19737484861,2,[2,2,3,5,31,10611551]⟩,
  ⟨19743486871,6,[2,3,5,3109,211681]⟩,
  ⟨19897657543,5,[2,3,3,7,179,293,3011]⟩,
  ⟨20411299021,2,[2,2,3,5,7,48598331]⟩,
  ⟨20447023231,17,[2,3,3,5,23,2777,3557]⟩,
  ⟨20475758437,2,[2,2,3,7,243759029]⟩,
  ⟨20550658783,6,[2,3,9239,370723]⟩,
  ⟨20553914581,13,[2,2,3,5,23,14894141]⟩ ]

def batch40 : List Row := [
  ⟨21034015297,5,[2,2,2,2,2,2,3,7,15650309]⟩,
  ⟨22333572077,2,[2,2,79,101,699761]⟩,
  ⟨22661049661,2,[2,2,3,5,15073,25057]⟩,
  ⟨32225480197,6,[2,2,3,7,13,43,173,3967]⟩,
  ⟨32371641871,3,[2,3,5,23,23,23,131,677]⟩,
  ⟨33370125343,5,[2,3,5561687557]⟩,
  ⟨33382334431,3,[2,3,3,5,19,1741,11213]⟩,
  ⟨33512734207,5,[2,3,3,3,7,47,83,22727]⟩,
  ⟨33736535317,2,[2,2,3,3,3,3,11,29,61,5351]⟩,
  ⟨34366510501,2,[2,2,3,5,5,5,7,3273001]⟩,
  ⟨34475026693,2,[2,2,3,23,61,1423,1439]⟩,
  ⟨34477164031,6,[2,3,5,1149238801]⟩,
  ⟨34755512191,7,[2,3,5,7,109,137,11083]⟩,
  ⟨35659186951,15,[2,3,5,5,237727913]⟩,
  ⟨39482304151,6,[2,3,5,5,263215361]⟩,
  ⟨39626629087,3,[2,3,11,21179,28349]⟩,
  ⟨39626910871,3,[2,3,5,103,12824243]⟩,
  ⟨40959064063,3,[2,3,3,7,397,818821]⟩,
  ⟨41106578431,3,[2,3,5,1370219281]⟩,
  ⟨41282190643,2,[2,3,7,11,23,3885017]⟩,
  ⟨47061308551,6,[2,3,5,5,23,101,135059]⟩,
  ⟨48452507353,5,[2,2,2,3,3,41,16413451]⟩,
  ⟨48630471271,3,[2,3,5,173,9370033]⟩,
  ⟨60044558407,7,[2,3,7,29,379,130073]⟩ ]

def batch41 : List Row := [
  ⟨66740028703,3,[2,3,107,1531,67901]⟩,
  ⟨68979490303,5,[2,3,23,97,257,20051]⟩,
  ⟨69485651293,2,[2,2,3,1103,1277,4111]⟩,
  ⟨71296721113,5,[2,2,2,3,2970696713]⟩,
  ⟨78964588543,3,[2,3,7,439,1831,2339]⟩,
  ⟨81594105727,3,[2,3,7,17,114277459]⟩,
  ⟨81885538621,2,[2,2,3,3,5,6841,66499]⟩,
  ⟨81893261311,7,[2,3,5,7,389967911]⟩,
  ⟨82208596153,7,[2,2,2,3,691,4957103]⟩,
  ⟨82233118567,5,[2,3,3,3,3,37,719,19081]⟩,
  ⟨82238947327,3,[2,3,3,3,3,3,169215941]⟩,
  ⟨94122617101,13,[2,2,3,5,5,23,101,135059]⟩,
  ⟨94516345537,10,[2,2,2,2,2,2,3,492272633]⟩,
  ⟨96893000551,15,[2,3,3,3,5,5,29,2474917]⟩,
  ⟨96905197183,5,[2,3,47,343635451]⟩,
  ⟨97259454463,6,[2,3,73,222053549]⟩,
  ⟨97623125407,3,[2,3,3,43,107,1178767]⟩,
  ⟨103321518563,2,[2,17,45403,66931]⟩,
  ⟨106084467367,3,[2,3,2579,6855659]⟩,
  ⟨120115203583,3,[2,3,11,227,8017301]⟩,
  ⟨129179004433,5,[2,2,2,2,3,47,89,643373]⟩,
  ⟨133009506823,3,[2,3,29,764422453]⟩,
  ⟨134001432463,3,[2,3,22333572077]⟩,
  ⟨137412739231,6,[2,3,5,13,773,455809]⟩ ]

def batch42 : List Row := [
  ⟨137422045183,3,[2,3,859,26663183]⟩,
  ⟨137511336007,6,[2,3,3,11,17,40853041]⟩,
  ⟨137975824351,3,[2,3,3,5,5,7,7,13,163,2953]⟩,
  ⟨142073091583,5,[2,3,37,73,197,44501]⟩,
  ⟨142592985727,5,[2,3,81509,291569]⟩,
  ⟨157929787423,3,[2,3,3,3,3,11,43,59,181,193]⟩,
  ⟨163786433281,17,[2,2,2,2,2,2,2,2,3,5,311,137147]⟩,
  ⟨163825665631,6,[2,3,5,11,307,389,4157]⟩,
  ⟨188280707101,2,[2,2,3,5,5,19,23,151,9511]⟩,
  ⟨194482979017,7,[2,2,2,3,19,9257,46073]⟩,
  ⟨195279978931,3,[2,3,5,61,7951,13421]⟩,
  ⟨206643037127,5,[2,103321518563]⟩,
  ⟨233410957393,10,[2,2,2,2,3,137,35494367]⟩,
  ⟨239308704001,14,[2,2,2,2,2,2,2,2,3,3,5,5,5,131,6343]⟩,
  ⟨241110158221,6,[2,2,3,3,3,3,5,148833431]⟩,
  ⟨265985982463,5,[2,3,61,726737657]⟩,
  ⟨268002801511,3,[2,3,5,8933426717]⟩,
  ⟨274986805591,7,[2,3,3,5,7,7873,55441]⟩,
  ⟨275817312247,3,[2,3,7,131,2351,21323]⟩,
  ⟨277027471327,3,[2,3,67,149,4624987]⟩,
  ⟨279197577271,3,[2,3,3,3,3,5,19,89,103,1979]⟩,
  ⟨284180060167,3,[2,3,3877,12216493]⟩,
  ⟨306903872173,5,[2,2,3,197,269,487,991]⟩,
  ⟨326376734833,5,[2,2,2,2,3,3,3,43,17569807]⟩ ]

def batch43 : List Row := [
  ⟨328851574783,5,[2,3,53,311,3325159]⟩,
  ⟨376594458847,3,[2,3,89,103,6846923]⟩,
  ⟨387620035423,3,[2,3,29,53,3533,11897]⟩,
  ⟨390413777191,11,[2,3,5,139,93624407]⟩,
  ⟨478616951557,6,[2,2,3,3,13294915321]⟩,
  ⟨482366715007,3,[2,3,11,59,123874349]⟩,
  ⟨549976019623,3,[2,3,17,54869,98269]⟩,
  ⟨551902244863,3,[2,3,101,509,733,2441]⟩,
  ⟨636506804203,3,[2,3,106084467367]⟩,
  ⟨636670639573,7,[2,2,3,11,163,193,153319]⟩,
  ⟨657822489013,2,[2,2,3,3,13,7559,185951]⟩,
  ⟨657831267151,3,[2,3,5,5,271,1319,12269]⟩,
  ⟨660320918671,3,[2,3,5,7,463,1489,4561]⟩,
  ⟨660515050303,3,[2,3,73,211,7147039]⟩,
  ⟨927526252573,2,[2,2,3,3,19,449,3020117]⟩,
  ⟨1067845025791,3,[2,3,3,3,5,6133,644869]⟩,
  ⟨1099239014911,6,[2,3,5,269,5309,25657]⟩,
  ⟨1099376361463,3,[2,3,1409,130042153]⟩,
  ⟨1103201902591,3,[2,3,5,73,503745161]⟩,
  ⟨1103538159487,3,[2,3,3,7,8758239361]⟩,
  ⟨1103798157247,5,[2,3,3,73,840029039]⟩,
  ⟨1107709902847,3,[2,3,3,3,37363,549023]⟩,
  ⟨1108118273791,3,[2,3,5,11,17,19,10396081]⟩,
  ⟨1112243231731,2,[2,3,5,71,522179921]⟩ ]

def batch44 : List Row := [
  ⟨1268528709631,7,[2,3,5,7,13,109,839,5081]⟩,
  ⟨1320709463257,5,[2,2,2,3,71,775064239]⟩,
  ⟨1355061841927,5,[2,3,13,38917,446401]⟩,
  ⟨2198352215551,7,[2,3,5,5,109,134455793]⟩,
  ⟨2200113463501,2,[2,2,3,3,5,5,5,29,16859107]⟩,
  ⟨2206672191487,3,[2,3,3,7,17,29,35523877]⟩,
  ⟨2223262478347,2,[2,3,7,13,41,1009,98429]⟩,
  ⟨2273015268151,24,[2,3,5,5,11,11,797,157133]⟩,
  ⟨2291241896287,6,[2,3,7,23,2371886021]⟩,
  ⟨2527166281957,14,[2,2,3,347,16063,37783]⟩,
  ⟨2537057419261,24,[2,2,3,5,7,13,109,839,5081]⟩,
  ⟨2620740691171,2,[2,3,3,5,7,383,3203,3391]⟩,
  ⟨2620926451711,7,[2,3,3,5,7,57791,71987]⟩,
  ⟨2630685138541,2,[2,2,3,5,17,167,701,22031]⟩,
  ⟨2631449754727,3,[2,3,13,33736535317]⟩,
  ⟨3112920154111,3,[2,3,5,13,3019,2643871]⟩,
  ⟨3577333434937,7,[2,2,2,3,229,2503,260047]⟩,
  ⟨3719574668287,5,[2,3,3,206643037127]⟩,
  ⟨4415383660717,2,[2,2,3,3,7,17521363733]⟩ ]

def table : List Row := batch0 ++ (batch1 ++ (batch2 ++ (batch3 ++ (batch4 ++ (batch5 ++ (batch6 ++ (batch7 ++ (batch8 ++ (batch9 ++ (batch10 ++ (batch11 ++ (batch12 ++ (batch13 ++ (batch14 ++ (batch15 ++ (batch16 ++ (batch17 ++ (batch18 ++ (batch19 ++ (batch20 ++ (batch21 ++ (batch22 ++ (batch23 ++ (batch24 ++ (batch25 ++ (batch26 ++ (batch27 ++ (batch28 ++ (batch29 ++ (batch30 ++ (batch31 ++ (batch32 ++ (batch33 ++ (batch34 ++ (batch35 ++ (batch36 ++ (batch37 ++ (batch38 ++ (batch39 ++ (batch40 ++ (batch41 ++ (batch42 ++ (batch43 ++ (batch44))))))))))))))))))))))))))))))))))))))))))))

def childPrimes : List ℕ := [3,5,7,19,31,223,607,991,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,63463,63487,126943,131071,155383,156217,228223,253951,262111,263071,263167,312397,507901,524221,524287,528391,602143,622477,1015423,1019713,1048447,1048573,1052287,1244953,1769281,2029567,2031103,2096893,2104567,2113567,2499943,2499967,2509861,2968711,4074991,4095037,4194271,4209151,4226107,4980127,4990753,4998823,4998943,4999933,7077127,7334023,8126401,8126431,8418271,8451187,8662657,9630661,9640447,9943873,9960217,9980293,9996703,9997951,11874847,14154247,14157823,15744961,16248703,16249951,16252801,16252861,16294021,16310401,16315423,16316353,16777183,16842751,16904431,17326207,17345023,19278463,19886533,19966657,19999543,28308493,29212543,29326783,32505727,32620801,33548287,33554167,33673207,38686723,39845887,45686461,64946143,65003713,65011447,65176087,65241601,65241607,67108351,67346143,67593061,69304831,77070463,79682047,80311471,91372921,94318087,116916223,129860113,130368031,130530823,131041153,134725567,134742007,139151107,154841767,159353983,159354367,159363487,159363943,159684703,160583881,160631167,188634961,234600007,259979263,260045791,261061627,268353541,269484013,309493783,309615853,309699391,318184543,319368193,319895551,319953691,319992703,321128701,321167761,321184207,321261727,377272351,381479491,452282911,454654183,519962623,521390497,523636471,536866807,538754833,538770943,540744487,543054877,554410111,616482553,618972163,619156393,619172797,619398781,637453951,637532953,638797087,638971903,639985663,642257401,642290287,659110873,730965181,759749503,942650881,1007496961,1043197951,1043853253,1043868703,1073733343,1077538303,1077542911,1085977657,1114007701,1238797561,1275065983,1277938951,1284268177,1284514801,1284576463,1285046911,1461930361,1876229503,1884614923,2077761823,2081255431,2086395391,2086395901,2096658463,2147205121,2147477503,2155606003,2163635743,2164293631,2465740831,2476992607,2549823103,2550117337,2555600647,2559146893,2559941623,2568528133,2569941403,2923933471,3018178783,3156397303,3255372871,3618247441,3618263287,3637233463,4171251793,4171269631,4172790781,4172791801,4293656671,4294148101,4296785407,4310171647,4310955007,4311201793,4311744511,4326991813,4327139911,4328587261,4456587103,4952742037,4953985213,5091258631,5091844993,5099339743,5118327463,5119552051,5136431473,7248750583,8061419551,8321465311,8353972063,8621391871,8655068671,8688878047,9864864007,9910378111,10197418213,10198679551,10205649511,10236657631,10240315087,10276611703,10279243423,10280375263,11696025631,12159722713,14473053151,14956845271,16650043447,16688998471,16707882511,17238565633,17308028911,17314316287,17759068693,19737484861,19743486871,19897657543,20411299021,20447023231,20475758437,20550658783,20553914581,21034015297,22661049661,32225480197,32371641871,33370125343,33382334431,33512734207,34366510501,34475026693,34477164031,34755512191,35659186951,39482304151,39626629087,39626910871,40959064063,41106578431,41282190643,47061308551,48452507353,48630471271,60044558407,66740028703,68979490303,69485651293,71296721113,78964588543,81594105727,81885538621,81893261311,82208596153,82233118567,82238947327,94122617101,94516345537,96893000551,96905197183,97259454463,97623125407,120115203583,129179004433,133009506823,134001432463,137412739231,137422045183,137511336007,137975824351,142073091583,142592985727,157929787423,163786433281,163825665631,188280707101,194482979017,195279978931,233410957393,239308704001,241110158221,265985982463,268002801511,274986805591,275817312247,277027471327,279197577271,284180060167,306903872173,326376734833,328851574783,376594458847,387620035423,390413777191,478616951557,482366715007,549976019623,551902244863,636506804203,636670639573,657822489013,657831267151,660320918671,660515050303,927526252573,1067845025791,1099239014911,1099376361463,1103201902591,1103538159487,1103798157247,1107709902847,1108118273791,1112243231731,1268528709631,1320709463257,1355061841927,2198352215551,2200113463501,2206672191487,2223262478347,2273015268151,2291241896287,2527166281957,2537057419261,2620740691171,2620926451711,2630685138541,2631449754727,3112920154111,3577333434937,3719574668287,4415383660717]

set_option maxRecDepth 10000 in
private theorem smallOK : small.all (fun p => decide p.Prime)=true := by decide +kernel

def advance (xs : List Row) (known : List ℕ) : List ℕ :=
  xs.foldl (fun k r=>r.n::k) known

private theorem audit_append_ok {xs ys : List Row} {known : List ℕ}
    (h : audit xs known=true) (next : audit ys (advance xs known)=true) :
    audit (xs++ys) known=true := by
  induction xs generalizing known with
  | nil => exact next
  | cons x xs ih =>
    obtain ⟨hx,hr⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨hx,ih hr next⟩

private def known0 := small
set_option maxRecDepth 10000 in
private theorem ok0 : audit batch0 known0=true := by decide +kernel
private def known1 := advance batch0 known0
set_option maxRecDepth 10000 in
private theorem ok1 : audit batch1 known1=true := by decide +kernel
private def known2 := advance batch1 known1
set_option maxRecDepth 10000 in
private theorem ok2 : audit batch2 known2=true := by decide +kernel
private def known3 := advance batch2 known2
set_option maxRecDepth 10000 in
private theorem ok3 : audit batch3 known3=true := by decide +kernel
private def known4 := advance batch3 known3
set_option maxRecDepth 10000 in
private theorem ok4 : audit batch4 known4=true := by decide +kernel
private def known5 := advance batch4 known4
set_option maxRecDepth 10000 in
private theorem ok5 : audit batch5 known5=true := by decide +kernel
private def known6 := advance batch5 known5
set_option maxRecDepth 10000 in
private theorem ok6 : audit batch6 known6=true := by decide +kernel
private def known7 := advance batch6 known6
set_option maxRecDepth 10000 in
private theorem ok7 : audit batch7 known7=true := by decide +kernel
private def known8 := advance batch7 known7
set_option maxRecDepth 10000 in
private theorem ok8 : audit batch8 known8=true := by decide +kernel
private def known9 := advance batch8 known8
set_option maxRecDepth 10000 in
private theorem ok9 : audit batch9 known9=true := by decide +kernel
private def known10 := advance batch9 known9
set_option maxRecDepth 10000 in
private theorem ok10 : audit batch10 known10=true := by decide +kernel
private def known11 := advance batch10 known10
set_option maxRecDepth 10000 in
private theorem ok11 : audit batch11 known11=true := by decide +kernel
private def known12 := advance batch11 known11
set_option maxRecDepth 10000 in
private theorem ok12 : audit batch12 known12=true := by decide +kernel
private def known13 := advance batch12 known12
set_option maxRecDepth 10000 in
private theorem ok13 : audit batch13 known13=true := by decide +kernel
private def known14 := advance batch13 known13
set_option maxRecDepth 10000 in
private theorem ok14 : audit batch14 known14=true := by decide +kernel
private def known15 := advance batch14 known14
set_option maxRecDepth 10000 in
private theorem ok15 : audit batch15 known15=true := by decide +kernel
private def known16 := advance batch15 known15
set_option maxRecDepth 10000 in
private theorem ok16 : audit batch16 known16=true := by decide +kernel
private def known17 := advance batch16 known16
set_option maxRecDepth 10000 in
private theorem ok17 : audit batch17 known17=true := by decide +kernel
private def known18 := advance batch17 known17
set_option maxRecDepth 10000 in
private theorem ok18 : audit batch18 known18=true := by decide +kernel
private def known19 := advance batch18 known18
set_option maxRecDepth 10000 in
private theorem ok19 : audit batch19 known19=true := by decide +kernel
private def known20 := advance batch19 known19
set_option maxRecDepth 10000 in
private theorem ok20 : audit batch20 known20=true := by decide +kernel
private def known21 := advance batch20 known20
set_option maxRecDepth 10000 in
private theorem ok21 : audit batch21 known21=true := by decide +kernel
private def known22 := advance batch21 known21
set_option maxRecDepth 10000 in
private theorem ok22 : audit batch22 known22=true := by decide +kernel
private def known23 := advance batch22 known22
set_option maxRecDepth 10000 in
private theorem ok23 : audit batch23 known23=true := by decide +kernel
private def known24 := advance batch23 known23
set_option maxRecDepth 10000 in
private theorem ok24 : audit batch24 known24=true := by decide +kernel
private def known25 := advance batch24 known24
set_option maxRecDepth 10000 in
private theorem ok25 : audit batch25 known25=true := by decide +kernel
private def known26 := advance batch25 known25
set_option maxRecDepth 10000 in
private theorem ok26 : audit batch26 known26=true := by decide +kernel
private def known27 := advance batch26 known26
set_option maxRecDepth 10000 in
private theorem ok27 : audit batch27 known27=true := by decide +kernel
private def known28 := advance batch27 known27
set_option maxRecDepth 10000 in
private theorem ok28 : audit batch28 known28=true := by decide +kernel
private def known29 := advance batch28 known28
set_option maxRecDepth 10000 in
private theorem ok29 : audit batch29 known29=true := by decide +kernel
private def known30 := advance batch29 known29
set_option maxRecDepth 10000 in
private theorem ok30 : audit batch30 known30=true := by decide +kernel
private def known31 := advance batch30 known30
set_option maxRecDepth 10000 in
private theorem ok31 : audit batch31 known31=true := by decide +kernel
private def known32 := advance batch31 known31
set_option maxRecDepth 10000 in
private theorem ok32 : audit batch32 known32=true := by decide +kernel
private def known33 := advance batch32 known32
set_option maxRecDepth 10000 in
private theorem ok33 : audit batch33 known33=true := by decide +kernel
private def known34 := advance batch33 known33
set_option maxRecDepth 10000 in
private theorem ok34 : audit batch34 known34=true := by decide +kernel
private def known35 := advance batch34 known34
set_option maxRecDepth 10000 in
private theorem ok35 : audit batch35 known35=true := by decide +kernel
private def known36 := advance batch35 known35
set_option maxRecDepth 10000 in
private theorem ok36 : audit batch36 known36=true := by decide +kernel
private def known37 := advance batch36 known36
set_option maxRecDepth 10000 in
private theorem ok37 : audit batch37 known37=true := by decide +kernel
private def known38 := advance batch37 known37
set_option maxRecDepth 10000 in
private theorem ok38 : audit batch38 known38=true := by decide +kernel
private def known39 := advance batch38 known38
set_option maxRecDepth 10000 in
private theorem ok39 : audit batch39 known39=true := by decide +kernel
private def known40 := advance batch39 known39
set_option maxRecDepth 10000 in
private theorem ok40 : audit batch40 known40=true := by decide +kernel
private def known41 := advance batch40 known40
set_option maxRecDepth 10000 in
private theorem ok41 : audit batch41 known41=true := by decide +kernel
private def known42 := advance batch41 known41
set_option maxRecDepth 10000 in
private theorem ok42 : audit batch42 known42=true := by decide +kernel
private def known43 := advance batch42 known42
set_option maxRecDepth 10000 in
private theorem ok43 : audit batch43 known43=true := by decide +kernel
private def known44 := advance batch43 known43
set_option maxRecDepth 10000 in
private theorem ok44 : audit batch44 known44=true := by decide +kernel

private theorem allOK : audit table small=true := by
  apply audit_append_ok ok0
  apply audit_append_ok ok1
  apply audit_append_ok ok2
  apply audit_append_ok ok3
  apply audit_append_ok ok4
  apply audit_append_ok ok5
  apply audit_append_ok ok6
  apply audit_append_ok ok7
  apply audit_append_ok ok8
  apply audit_append_ok ok9
  apply audit_append_ok ok10
  apply audit_append_ok ok11
  apply audit_append_ok ok12
  apply audit_append_ok ok13
  apply audit_append_ok ok14
  apply audit_append_ok ok15
  apply audit_append_ok ok16
  apply audit_append_ok ok17
  apply audit_append_ok ok18
  apply audit_append_ok ok19
  apply audit_append_ok ok20
  apply audit_append_ok ok21
  apply audit_append_ok ok22
  apply audit_append_ok ok23
  apply audit_append_ok ok24
  apply audit_append_ok ok25
  apply audit_append_ok ok26
  apply audit_append_ok ok27
  apply audit_append_ok ok28
  apply audit_append_ok ok29
  apply audit_append_ok ok30
  apply audit_append_ok ok31
  apply audit_append_ok ok32
  apply audit_append_ok ok33
  apply audit_append_ok ok34
  apply audit_append_ok ok35
  apply audit_append_ok ok36
  apply audit_append_ok ok37
  apply audit_append_ok ok38
  apply audit_append_ok ok39
  apply audit_append_ok ok40
  apply audit_append_ok ok41
  apply audit_append_ok ok42
  apply audit_append_ok ok43
  exact ok44
set_option maxRecDepth 10000 in
private theorem in_table : childPrimes.Sublist (small++table.map Row.n) := by decide +kernel

theorem child_prime {q : ℕ} (h:q∈childPrimes) : q.Prime := by
  have prior : ∀p∈small,p.Prime := fun p hp => of_decide_eq_true (List.all_eq_true.mp smallOK p hp)
  have side := in_table.subset h
  simp only [List.mem_append,List.mem_map] at side
  rcases side with lo|⟨r,mem,rfl⟩
  · exact prior q lo
  · exact rows_prime table small prior allOK r mem

end JointChildPrimes

/- Sparse balanced lookup for the supplied ordinary child edges. All
arithmetic attached to a traversed edge is certified in the kernel. -/
namespace JointSearch
open Finset

inductive ArcTable where
  | leaf
  | node (left : ArcTable) (label : ℕ) (kids : List ℕ) (right : ArcTable)
deriving Inhabited

def ArcTable.get (p : ℕ) : ArcTable → List ℕ
  | .leaf => []
  | .node l q vs r => if p < q then l.get p else if p=q then vs else r.get p

def ArcTable.check (prime : ℕ→Bool) : ArcTable → Bool
  | .leaf => true
  | .node l p vs r => l.check prime && vs.all (fun q =>
      prime q && decide (q≠2 ∧ q≠257 ∧ q ≤ p ∧ q∣p+1)) && r.check prime

theorem ArcTable.get_valid (t : ArcTable) {prime : ℕ→Bool} (pr : ∀ q, prime q=true → q.Prime)
    (ok : t.check prime=true) {p q : ℕ} (h : q∈t.get p) :
    q.Prime ∧ q≠2 ∧ q≠257 ∧ q ≤ p ∧ q∣p+1 := by
  induction t with
  | leaf => simp [get] at h
  | node l b cs r il ir =>
    simp only [check,Bool.and_eq_true] at ok
    simp only [get] at h
    split at h
    · exact il ok.1.1 h
    split at h
    · rename_i eq
      subst p
      have hb := List.all_eq_true.mp ok.1.2 q h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
      exact ⟨pr q hb.1,hb.2⟩
    · exact ir ok.2 h

end JointSearch

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
section
/- Equality with the certified outer inventories and arithmetic validation of ordinary child edges. -/


namespace JointCasePools
private abbrev n := JointOuterSound.Tree.node
private abbrev e := JointOuterSound.Tree.empty
private def childBlock1 : JointOuterSound.Tree := (n (n (n (n (n e 3 1 e) 5 1 (n e 7 1 e)) 19 1 (n (n e 31 1 e) 223 1 e)) 607 1 (n (n (n e 991 1 e) 1783 1 e) 3967 1 (n (n e 4111 1 e) 7927 1 e))) 7933 1 (n (n (n (n e 8191 1 e) 8221 1 (n e 16381 1 e)) 16447 1 (n (n e 19423 1 e) 19531 1 e)) 32887 1 (n (n (n e 37633 1 e) 37657 1 e) 63463 1 (n (n e 63487 1 e) 126943 1 e))))
private def childBlock2 : JointOuterSound.Tree := (n (n (n (n (n e 155383 1 e) 156217 1 (n e 228223 1 e)) 253951 1 (n (n e 262111 1 e) 263071 1 e)) 263167 1 (n (n (n e 312397 1 e) 507901 1 e) 524221 1 (n (n e 524287 1 e) 528391 1 e))) 602143 1 (n (n (n (n e 622477 1 e) 1015423 1 e) 1019713 1 (n (n e 1048447 1 e) 1048573 1 e)) 1052287 1 (n (n (n e 1244953 1 e) 1769281 1 e) 2029567 1 (n (n e 2031103 1 e) 2096893 1 e))))
private def childBlock3 : JointOuterSound.Tree := (n childBlock1 131071 1 childBlock2)
private def childBlock4 : JointOuterSound.Tree := (n (n (n (n (n e 2113567 1 e) 2499943 1 (n e 2499967 1 e)) 2509861 1 (n (n e 2968711 1 e) 4074991 1 e)) 4095037 1 (n (n (n e 4194271 1 e) 4209151 1 e) 4226107 1 (n (n e 4980127 1 e) 4990753 1 e))) 4998823 1 (n (n (n (n e 4998943 1 e) 4999933 1 (n e 7077127 1 e)) 7334023 1 (n (n e 8126401 1 e) 8126431 1 e)) 8418271 1 (n (n (n e 8451187 1 e) 8662657 1 e) 9630661 1 (n (n e 9640447 1 e) 9943873 1 e))))
private def childBlock5 : JointOuterSound.Tree := (n (n (n (n (n e 9980293 1 e) 9996703 1 (n e 9997951 1 e)) 11874847 1 (n (n e 14154247 1 e) 14157823 1 e)) 15744961 1 (n (n (n e 16248703 1 e) 16249951 1 e) 16252801 1 (n (n e 16252861 1 e) 16294021 1 e))) 16310401 1 (n (n (n (n e 16315423 1 e) 16316353 1 e) 16777183 1 (n (n e 16842751 1 e) 16904431 1 e)) 17326207 1 (n (n (n e 17345023 1 e) 19278463 1 e) 19886533 1 (n (n e 19966657 1 e) 19999543 1 e))))
private def childBlock6 : JointOuterSound.Tree := (n childBlock4 9960217 1 childBlock5)
private def childBlock7 : JointOuterSound.Tree := (n childBlock3 2104567 1 childBlock6)
private def childBlock8 : JointOuterSound.Tree := (n (n (n (n (n e 29212543 1 e) 29326783 1 (n e 32505727 1 e)) 32620801 1 (n (n e 33548287 1 e) 33554167 1 e)) 33673207 1 (n (n (n e 38686723 1 e) 39845887 1 e) 45686461 1 (n (n e 64946143 1 e) 65003713 1 e))) 65011447 1 (n (n (n (n e 65176087 1 e) 65241601 1 (n e 65241607 1 e)) 67108351 1 (n (n e 67346143 1 e) 67593061 1 e)) 69304831 1 (n (n (n e 77070463 1 e) 79682047 1 e) 80311471 1 (n (n e 91372921 1 e) 94318087 1 e))))
private def childBlock9 : JointOuterSound.Tree := (n (n (n (n (n e 129860113 1 e) 130368031 1 (n e 130530823 1 e)) 131041153 1 (n (n e 134725567 1 e) 134742007 1 e)) 139151107 1 (n (n (n e 154841767 1 e) 159353983 1 e) 159354367 1 (n (n e 159363487 1 e) 159363943 1 e))) 159684703 1 (n (n (n (n e 160583881 1 e) 160631167 1 e) 188634961 1 (n (n e 234600007 1 e) 259979263 1 e)) 260045791 1 (n (n (n e 261061627 1 e) 268353541 1 e) 269484013 1 (n (n e 309493783 1 e) 309615853 1 e))))
private def childBlock10 : JointOuterSound.Tree := (n childBlock8 116916223 1 childBlock9)
private def childBlock11 : JointOuterSound.Tree := (n (n (n (n (n e 318184543 1 e) 319368193 1 (n e 319895551 1 e)) 319953691 1 (n (n e 319992703 1 e) 321128701 1 e)) 321167761 1 (n (n (n e 321184207 1 e) 321261727 1 e) 377272351 1 (n (n e 381479491 1 e) 452282911 1 e))) 454654183 1 (n (n (n (n e 519962623 1 e) 521390497 1 e) 523636471 1 (n (n e 536866807 1 e) 538754833 1 e)) 538770943 1 (n (n (n e 540744487 1 e) 543054877 1 e) 554410111 1 (n (n e 616482553 1 e) 618972163 1 e))))
private def childBlock12 : JointOuterSound.Tree := (n (n (n (n (n e 619172797 1 e) 619398781 1 (n e 637453951 1 e)) 637532953 1 (n (n e 638797087 1 e) 638971903 1 e)) 639985663 1 (n (n (n e 642257401 1 e) 642290287 1 e) 659110873 1 (n (n e 730965181 1 e) 759749503 1 e))) 942650881 1 (n (n (n (n e 1007496961 1 e) 1043197951 1 e) 1043853253 1 (n (n e 1043868703 1 e) 1073733343 1 e)) 1077538303 1 (n (n (n e 1077542911 1 e) 1085977657 1 e) 1114007701 1 (n (n e 1238797561 1 e) 1275065983 1 e))))
private def childBlock13 : JointOuterSound.Tree := (n childBlock11 619156393 1 childBlock12)
private def childBlock14 : JointOuterSound.Tree := (n childBlock10 309699391 1 childBlock13)
private def childBlock15 : JointOuterSound.Tree := (n childBlock7 28308493 1 childBlock14)
private def childBlock16 : JointOuterSound.Tree := (n (n (n (n (n e 1284268177 1 e) 1284514801 1 (n e 1284576463 1 e)) 1285046911 1 (n (n e 1461930361 1 e) 1876229503 1 e)) 1884614923 1 (n (n (n e 2077761823 1 e) 2081255431 1 e) 2086395391 1 (n (n e 2086395901 1 e) 2096658463 1 e))) 2147205121 1 (n (n (n (n e 2147477503 1 e) 2155606003 1 (n e 2163635743 1 e)) 2164293631 1 (n (n e 2465740831 1 e) 2476992607 1 e)) 2549823103 1 (n (n (n e 2550117337 1 e) 2555600647 1 e) 2559146893 1 (n (n e 2559941623 1 e) 2568528133 1 e))))
private def childBlock17 : JointOuterSound.Tree := (n (n (n (n (n e 2923933471 1 e) 3018178783 1 (n e 3156397303 1 e)) 3255372871 1 (n (n e 3618247441 1 e) 3618263287 1 e)) 3637233463 1 (n (n (n e 4171251793 1 e) 4171269631 1 e) 4172790781 1 (n (n e 4172791801 1 e) 4293656671 1 e))) 4294148101 1 (n (n (n (n e 4296785407 1 e) 4310171647 1 e) 4310955007 1 (n (n e 4311201793 1 e) 4311744511 1 e)) 4326991813 1 (n (n (n e 4327139911 1 e) 4328587261 1 e) 4456587103 1 (n (n e 4952742037 1 e) 4953985213 1 e))))
private def childBlock18 : JointOuterSound.Tree := (n childBlock16 2569941403 1 childBlock17)
private def childBlock19 : JointOuterSound.Tree := (n (n (n (n (n e 5091844993 1 e) 5099339743 1 (n e 5118327463 1 e)) 5119552051 1 (n (n e 5136431473 1 e) 7248750583 1 e)) 8061419551 1 (n (n (n e 8321465311 1 e) 8353972063 1 e) 8621391871 1 (n (n e 8655068671 1 e) 8688878047 1 e))) 9864864007 1 (n (n (n (n e 9910378111 1 e) 10197418213 1 (n e 10198679551 1 e)) 10205649511 1 (n (n e 10236657631 1 e) 10240315087 1 e)) 10276611703 1 (n (n (n e 10279243423 1 e) 10280375263 1 e) 11696025631 1 (n (n e 12159722713 1 e) 14473053151 1 e))))
private def childBlock20 : JointOuterSound.Tree := (n (n (n (n (n e 16650043447 1 e) 16688998471 1 (n e 16707882511 1 e)) 17238565633 1 (n (n e 17308028911 1 e) 17314316287 1 e)) 17759068693 1 (n (n (n e 19737484861 1 e) 19743486871 1 e) 19897657543 1 (n (n e 20411299021 1 e) 20447023231 1 e))) 20475758437 1 (n (n (n (n e 20550658783 1 e) 20553914581 1 e) 21034015297 1 (n (n e 22661049661 1 e) 32225480197 1 e)) 32371641871 1 (n (n (n e 33370125343 1 e) 33382334431 1 e) 33512734207 1 (n (n e 34366510501 1 e) 34475026693 1 e))))
private def childBlock21 : JointOuterSound.Tree := (n childBlock19 14956845271 1 childBlock20)
private def childBlock22 : JointOuterSound.Tree := (n childBlock18 5091258631 1 childBlock21)
private def childBlock23 : JointOuterSound.Tree := (n (n (n (n (n e 34755512191 1 e) 35659186951 1 (n e 39482304151 1 e)) 39626629087 1 (n (n e 39626910871 1 e) 40959064063 1 e)) 41106578431 1 (n (n (n e 41282190643 1 e) 47061308551 1 e) 48452507353 1 (n (n e 48630471271 1 e) 60044558407 1 e))) 66740028703 1 (n (n (n (n e 68979490303 1 e) 69485651293 1 (n e 71296721113 1 e)) 78964588543 1 (n (n e 81594105727 1 e) 81885538621 1 e)) 81893261311 1 (n (n (n e 82208596153 1 e) 82233118567 1 e) 82238947327 1 (n (n e 94122617101 1 e) 94516345537 1 e))))
private def childBlock24 : JointOuterSound.Tree := (n (n (n (n (n e 96905197183 1 e) 97259454463 1 (n e 97623125407 1 e)) 120115203583 1 (n (n e 129179004433 1 e) 133009506823 1 e)) 134001432463 1 (n (n (n e 137412739231 1 e) 137422045183 1 e) 137511336007 1 (n (n e 137975824351 1 e) 142073091583 1 e))) 142592985727 1 (n (n (n (n e 157929787423 1 e) 163786433281 1 e) 163825665631 1 (n (n e 188280707101 1 e) 194482979017 1 e)) 195279978931 1 (n (n (n e 233410957393 1 e) 239308704001 1 e) 241110158221 1 (n (n e 265985982463 1 e) 268002801511 1 e))))
private def childBlock25 : JointOuterSound.Tree := (n childBlock23 96893000551 1 childBlock24)
private def childBlock26 : JointOuterSound.Tree := (n (n (n (n (n e 275817312247 1 e) 277027471327 1 (n e 279197577271 1 e)) 284180060167 1 (n (n e 306903872173 1 e) 326376734833 1 e)) 328851574783 1 (n (n (n e 376594458847 1 e) 387620035423 1 e) 390413777191 1 (n (n e 478616951557 1 e) 482366715007 1 e))) 549976019623 1 (n (n (n (n e 551902244863 1 e) 636506804203 1 e) 636670639573 1 (n (n e 657822489013 1 e) 657831267151 1 e)) 660320918671 1 (n (n (n e 660515050303 1 e) 927526252573 1 e) 1067845025791 1 (n (n e 1099239014911 1 e) 1099376361463 1 e))))
private def childBlock27 : JointOuterSound.Tree := (n (n (n (n (n e 1103538159487 1 e) 1103798157247 1 (n e 1107709902847 1 e)) 1108118273791 1 (n (n e 1112243231731 1 e) 1268528709631 1 e)) 1320709463257 1 (n (n (n e 1355061841927 1 e) 2198352215551 1 e) 2200113463501 1 (n (n e 2206672191487 1 e) 2223262478347 1 e))) 2273015268151 1 (n (n (n (n e 2291241896287 1 e) 2527166281957 1 e) 2537057419261 1 (n (n e 2620740691171 1 e) 2620926451711 1 e)) 2630685138541 1 (n (n (n e 2631449754727 1 e) 3112920154111 1 e) 3577333434937 1 (n (n e 3719574668287 1 e) 4415383660717 1 e))))
private def childBlock28 : JointOuterSound.Tree := (n childBlock26 1103201902591 1 childBlock27)
private def childBlock29 : JointOuterSound.Tree := (n childBlock25 274986805591 1 childBlock28)
private def childBlock30 : JointOuterSound.Tree := (n childBlock22 34477164031 1 childBlock29)
private def childBlock31 : JointOuterSound.Tree := (n childBlock15 1277938951 1 childBlock30)
def childTree : JointOuterSound.Tree := childBlock31
private theorem known : JointOuterSound.keys childTree = JointChildPrimes.childPrimes := by decide +kernel
def childTest (q : ℕ) : Bool := decide (JointOuterSound.lookup q childTree ≠ 0)
theorem child_prime {q : ℕ} (h : childTest q = true) : q.Prime := by
  apply JointChildPrimes.child_prime
  rw [← known]
  apply JointOuterSound.mem_of_lookup
  simpa only [childTest, decide_eq_true_eq] using h
end JointCasePools

/- Ascending pool and ordinary child edges for the 3967 case. -/



/- Ascending pool and ordinary child edges for the 4111 case. -/



/- Ascending pool and ordinary child edges for the 1783 case. -/
namespace JointSearch.Arm1783
private abbrev n := ArcTable.node
private abbrev e := ArcTable.leaf
def pool : List ℕ := JointOuterSound.kept (JointOuterInventory.data .present1783)
set_option maxRecDepth 10000 in
def arcs : ArcTable := (n (n (n (n (n (n (n (n (n (n (n e 5 [3] e) 19 [5] e) 223 [7] (n e 991 [31] e)) 1783 [223] (n (n (n e 7927 [991] e) 8221 [4111] e) 16381 [8191] (n e 19531 [19] e))) 32887 [4111] (n (n (n (n e 37657 [19, 991] e) 156217 [19, 4111] e) 228223 [1783] (n e 262111 [8191] e)) 263071 [8221] (n (n (n e 312397 [19, 8221] e) 524221 [262111] e) 622477 [19, 16381] (n e 1048447 [8191] e)))) 1048573 [524287] (n (n (n (n (n e 1052287 [8221] e) 1244953 [622477] e) 2029567 [991] (n e 2096893 [1048447] e)) 2104567 [263071] (n (n (n e 2499943 [19, 16447] e) 2499967 [19531] e) 2509861 [19] (n e 2968711 [19, 19531] e))) 4074991 [991] (n (n (n (n e 4194271 [131071] e) 4209151 [8221] e) 4226107 [4111] (n e 4980127 [19, 8191] e)) 4998823 [19, 32887] (n (n e 4998943 [156217] e) 4999933 [2499967] (n e 8418271 [263071] e))))) 8451187 [8221] (n (n (n (n (n (n e 9640447 [19, 991] e) 9960217 [19, 262111] e) 9996703 [312397] (n e 9997951 [19, 4111] e)) 11874847 [19, 19531] (n (n (n e 16294021 [991, 8221] e) 16777183 [524287] e) 16904431 [4111] (n e 17345023 [19, 1783] e))) 19278463 [19, 7927] (n (n (n (n e 19999543 [2499943] e) 29212543 [228223] e) 29326783 [1783] (n e 33548287 [16381] e)) 33554167 [4194271] (n (n e 33673207 [4209151] e) 39845887 [19] (n e 64946143 [2029567] e)))) 65176087 [991, 8221] (n (n (n (n (n e 67108351 [131071] e) 67346143 [2104567] e) 67593061 [4111, 8221] (n e 79682047 [19, 8191] e)) 80311471 [19531] (n (n (n e 129860113 [7927, 8191] e) 130368031 [991, 4111] e) 134725567 [8191] (n e 134742007 [16842751] e))) 154841767 [991, 19531] (n (n (n (n e 159353983 [1244953] e) 159354367 [19, 16381] e) 159363487 [19, 262111] (n e 159363943 [19, 1048447] e)) 160583881 [4111, 19531] (n (n e 160631167 [19] e) 234600007 [1783, 16447] (n e 268353541 [8191, 16381] e)))))) 269484013 [134742007] (n (n (n (n (n (n (n e 278590183 [1783, 19531] e) 309615853 [4111, 37657] e) 309699391 [19, 991] (n e 319895551 [19, 8221] e)) 319953691 [19, 16381] (n (n (n e 319992703 [2499943] e) 321128701 [8221, 19531] e) 321167761 [160583881] (n e 321184207 [19, 4111] e))) 321261727 [19, 528391] (n (n (n (n e 381479491 [19, 19531] e) 452282911 [1783, 7927] e) 521390497 [7927, 32887] (n e 523636471 [991] e)) 536866807 [67108351] (n (n e 538754833 [8191, 32887] e) 538770943 [1052287] (n e 540744487 [67593061] e)))) 543054877 [4111] (n (n (n (n (n e 619156393 [8221, 37657] e) 619172797 [19, 16294021] e) 619398781 [309699391] (n e 637453951 [19, 262111] e)) 637532953 [19, 16777183] (n (n (n e 639788671 [19, 263071] e) 639985663 [19, 16447] e) 642257401 [321128701] (n e 642290287 [19, 8221] e))) 659110873 [19, 17345023] (n (n (n (n e 756931423 [19, 1244953] e) 759749503 [19, 312397] e) 1043197951 [991] (n e 1073733343 [33554167] e)) 1077538303 [2104567] (n (n e 1077542911 [8221] e) 1082142703 [263167] (n e 1085977657 [8221] e))))) 1114007701 [1783, 312397] (n (n (n (n (n (n e 1238797561 [619398781] e) 1274910943 [19, 2096893] e) 1275065983 [19, 524287] (n e 1279698943 [19, 32887] e)) 1279729663 [156217] (n (n (n e 1279811683 [1244953] e) 1284268177 [19, 4111, 8221] e) 1284514801 [642257401] (n e 1284576463 [312397] e))) 1285046911 [19, 528391] (n (n (n (n e 1519688551 [19, 9997951] e) 1876229503 [1783, 8221] e) 2077761823 [7927, 8191] (n e 2086395391 [4074991] e)) 2086395901 [1043197951] (n (n e 2147205121 [8191, 131071] e) 2147477503 [1048573] (n e 2155606003 [2096893] e)))) 2163635743 [4111, 16447] (n (n (n (n (n e 2476664317 [7927, 156217] e) 2476992607 [19, 991, 4111] e) 2477594527 [19, 4074991] (n e 2549823103 [19, 1048447] e)) 2550117337 [19, 67108351] (n (n (n e 2559146893 [8191, 156217] e) 2559941623 [319992703] e) 2568528133 [4111, 312397] (n e 2569941403 [2499943] e))) 3039961087 [19, 19531] (n (n (n (n e 3051093757 [19, 4111, 19531] e) 3255372871 [1783, 228223] e) 3618247441 [7927, 228223] (n e 3618263287 [452282911] e)) 4171251793 [991, 2104567] (n (n e 4171269631 [991, 8221] e) 4172249617 [7927, 263167] (n e 4172790781 [2086395391] e))))))) 4172791801 [2086395901] (n (n (n (n (n (n (n (n e 4293656671 [8191, 16381] e) 4294148101 [16381, 131071] e) 4309629061 [8221, 262111] (n e 4310169727 [4111, 8191] e)) 4310171647 [8221] (n (n (n e 4310663047 [4111, 131071] e) 4310687713 [4111, 524287] e) 4310955007 [16381] (n e 4311201793 [8191, 263167] e))) 4326991807 [263071] (n (n (n (n e 4326991813 [8221, 263167] e) 4327139911 [16447, 32887] e) 4327534591 [4111] (n e 4328587261 [2164293631] e)) 4456587103 [19, 1783, 4111] (n (n (n e 4457442943 [1783, 19531] e) 4935778303 [37657] e) 4952742037 [7927, 312397] (n e 4953985213 [2476992607] e)))) 5099339743 [159354367] (n (n (n (n (n e 5099621887 [19, 524221] e) 5117391637 [19, 8221, 16381] e) 5118327463 [19, 33673207] (n e 5119259071 [19, 16381] e)) 5119552051 [19, 262111] (n (n (n e 5136431473 [8221, 312397] e) 5138684191 [160583881] e) 5138790043 [4998823] (n e 5138947327 [19, 4111] e))) 5672349223 [19, 991, 37657] (n (n (n (n e 6055829833 [19, 159363943] e) 7507167361 [16447, 228223] e) 7507656703 [1783] (n e 8312046097 [7927, 524287] e)) 8345581561 [4172790781] (n (n e 8345583607 [1043197951] e) 8587313311 [268353541] (n e 8588877823 [1048447] e))))) 8620310527 [263071] (n (n (n (n (n (n e 8620331233 [4111, 1048447] e) 8621391871 [4111] e) 8621910013 [4310955007] (n e 8655068671 [16904431] e)) 8688878047 [4111] (n (n (n e 9868750357 [7927, 622477] e) 9910378111 [19, 4074991] e) 10197418213 [8191, 622477] (n e 10198679551 [19, 16381] e))) 10200467071 [19, 4194271] (n (n (n (n e 10205649511 [19, 1783, 37657] e) 10236657631 [319895551] e) 10239104101 [5119552051] (n e 10240315087 [19, 131071] e)) 10276611703 [1284576463] (n (n e 10277892223 [19, 4226107] e) 10279243423 [16447, 19531] (n e 10279864303 [2499967] e)))) 10280375263 [321261727] (n (n (n (n (n e 10545773983 [19, 17345023] e) 11767974367 [19, 991, 19531] e) 12159722713 [19, 319992703] (n e 14473053151 [452282911] e)) 14956845271 [1783, 1048573] (n (n (n e 16624123903 [7927] e) 16688998471 [7927, 263167] e) 17238565633 [8191, 1052287] (n e 17239102303 [16381, 32887] e))) 17308028911 [4209151] (n (n (n (n e 17309085943 [2163635743] e) 17314216957 [131071] e) 17314316287 [528391] (n e 17377755067 [16904431] e)) 17377756063 [543054877] (n (n e 17377756093 [8688878047] e) 17759068693 [19, 1783, 262111] (n e 17829761077 [1783, 4999933] e)))))) 19737484861 [7927, 1244953] (n (n (n (n (n (n (n e 19740627853 [37657, 262111] e) 19743486871 [19, 991, 131071] e) 19815938881 [991, 9997951] (n e 19897167187 [991, 19531] e)) 19897657543 [37657] (n (n (n e 20393591473 [16381, 622477] e) 20398575103 [19, 2096893] e) 20401055743 [19, 524287] (n e 20411299021 [10205649511] e))) 20473175143 [2559146893] (n (n (n (n e 20475758437 [16447, 622477] e) 20478208207 [19, 262111] e) 20479698793 [19531, 524287] (n e 20480630173 [10240315087] e)) 20550658783 [4111, 156217] (n (n e 20553914581 [19, 16447, 32887] e) 23531279143 [19, 991, 156217] (n e 28870481113 [19, 759749503] e)))) 29913547903 [1783, 131071] (n (n (n (n (n e 33252180487 [991, 4194271] e) 33370014343 [4171251793] e) 33370030207 [991, 263071] (n e 33370125343 [991, 1052287] e)) 33370140613 [8221, 2029567] (n (n (n e 33382332481 [991, 16842751] e) 33382334431 [1043197951] e) 33512734207 [991] (n e 34474928407 [16381, 263071] e))) 34475026693 [16381, 1052287] (n (n (n (n e 34477164031 [8191, 8221] e) 34616057821 [17308028911] e) 34617119287 [4327139911] (n e 34620274687 [16904431] e)) 34755512191 [4111] (n (n e 35522453503 [19, 228223] e) 35648242897 [1783, 9996703] (n e 35659186951 [1783, 2499943] e))))) 39482304151 [19, 991, 262111] (n (n (n (n (n (n e 39486973741 [19743486871] e) 39626629087 [7927, 156217] e) 39626910871 [19, 991, 263071] (n e 39631881727 [19, 991, 4111] e)) 39639468823 [991, 4999933] (n (n (n e 39640469503 [37657] e) 39641371543 [19, 991, 263167] e) 40797052927 [19, 262111] (n e 40946455513 [19, 1077538303] e))) 40946591743 [19, 1052287] (n (n (n (n e 40951483981 [16447, 1244953] e) 40951516873 [20475758437] e) 40954072447 [319953691] (n e 40954459393 [8191, 2499967] e)) 40956338287 [19, 524221] (n (n e 40959064063 [19999543] e) 41096581663 [1284268177] (n e 41100067831 [32887, 156217] e)))) 41104457413 [8221, 2499967] (n (n (n (n (n e 41106402643 [19, 2104567] e) 41106578431 [19, 8221] e) 41282190643 [19, 2113567] (n e 47061308551 [37657, 156217] e)) 48452507353 [19, 1275065983] (n (n (n e 48630471271 [19, 16381, 19531] e) 48639377407 [19, 19531] e) 48811546261 [8221, 2968711] (n e 48819999463 [19, 321184207] e))) 58125671623 [1783, 4074991] (n (n (n (n e 59820020863 [1783, 262111] e) 59820192031 [1783, 1048447] e) 60044558407 [32887, 228223] (n e 60281190247 [1783, 4226107] e)) 66496305367 [7927, 1048573] (n (n e 66496385407 [991, 524221] e) 66740028703 [991, 2104567] (n e 66740052487 [991, 8418271] e)))))))) 66764652511 [2086395391] (n (n (n (n (n (n (n (n (n e 67017014143 [7927] e) 67025436703 [991, 2113567] e) 67025468287 [523636471] (n e 68718952447 [131071] e)) 68962203781 [8221, 4194271] (n (n (n e 68975297023 [8191, 16447] e) 68979490303 [134725567] e) 68987123713 [131071, 263167] (n e 69227922943 [8221, 16447] e))) 69485651293 [8221, 4226107] (n (n (n (n e 69511024381 [34755512191] e) 71296653397 [19, 1783, 1052287] e) 71296721113 [19, 1876229503] (n e 71318373901 [35659186951] e)) 78964588543 [19, 7927] (n (n (n e 78964608301 [39482304151] e) 78973947487 [19, 991, 131071] e) 78974511103 [19, 2029567] (n e 79253258173 [39626629087] e)))) 79253821741 [39626910871] (n (n (n (n (n e 79278984703 [154841767] e) 81584145637 [19, 8191, 262111] e) 81589433983 [19, 33548287] (n e 81589436407 [10198679551] e)) 81594105727 [637453951] (n (n (n e 81604145113 [19, 2147477503] e) 81883002463 [8191, 312397] e) 81885538621 [32887, 1244953] (n e 81893261311 [19, 8221] e))) 81918164863 [639985663] (n (n (n (n e 81923145727 [19] e) 82203153121 [4111, 9997951] e) 82208596153 [19531, 2104567] (n e 82233118567 [19, 8191] e)) 82238947327 [19531] (n (n e 82243125247 [2509861] e) 82559367733 [16447, 2509861] (n e 84366191743 [659110873] e))))) 84664585351 [19, 1783, 312397] (n (n (n (n (n (n e 94122617101 [47061308551] e) 94516345537 [19, 991, 2509861] e) 96893000551 [19, 637453951] (n e 96893277343 [19, 159363943] e)) 96905197183 [19, 39845887] (n (n (n e 97259454463 [19, 156217] e) 97265687983 [19, 1244953] e) 97277781703 [12159722713] (n e 97623125407 [19, 8221, 19531] e))) 104171928337 [1783, 29212543] (n (n (n (n e 119640327007 [1783, 2096893] e) 120089116813 [60044558407] e) 120089643007 [1783, 32887] (n e 120115203583 [234600007] e)) 120584404111 [1783, 16447] (n (n e 123704169097 [19, 3255372871] e) 129179004433 [991, 65176087] (n e 132975995743 [7927, 524221] e)))) 133009506823 [991, 16777183] (n (n (n (n (n e 133529337631 [4172791801] e) 133529337727 [1043197951] e) 134001432463 [4111, 7927] (n e 134018328967 [991, 16904431] e)) 137396489311 [16381, 262111] (n (n (n e 137412739231 [4294148101] e) 137422045183 [1048447] e) 137437872127 [4194271] (n e 137494005247 [19, 1783, 7927] e))) 137510747743 [19, 991, 228223] (n (n (n (n e 137511336007 [1783, 9640447] e) 137924900863 [67346143] e) 137924902783 [1077538303] (n e 137950067743 [16447, 262111] e)) 137950556143 [33548287] (n (n e 137975824351 [4311744511] e) 138426381823 [8221, 32887] (n e 138430459423 [4111, 1052287] e)))))) 138468477151 [4327139911] (n (n (n (n (n (n (n e 139055800063 [2113567] e) 142073091583 [19, 1783, 8191] e) 142592985727 [1114007701] (n e 152839646737 [7927, 9640447] e)) 152839654663 [991, 19278463] (n (n (n e 153451973743 [991, 37657] e) 157899878887 [19737484861] e) 157909280317 [7927, 9960217] (n e 157909898623 [19, 7927, 8191] e))) 157925625343 [8191, 37657] (n (n (n (n e 157929216607 [19, 991, 262111] e) 157929787423 [991, 4980127] e) 157947857317 [19, 991, 4194271] (n e 157947894967 [19743486871] e)) 157949100031 [19, 991] (n (n e 158488252543 [19, 7927, 8221] e) 158502711391 [19, 7927, 32887] (n e 158508208357 [19, 991, 4209151] e)))) 158508236287 [19, 16294021] (n (n (n (n (n e 158566087807 [1238797561] e) 163158920773 [16381, 4980127] e) 163188211453 [81594105727] (n e 163208290303 [19, 1048573] e)) 163771077241 [81885538621] (n (n (n e 163776451711 [19, 4111, 16381] e) 163785273031 [19, 8221, 131071] e) 163786433281 [8191, 9997951] (n e 163815894523 [159353983] e))) 163825665631 [5119552051] (n (n (n (n e 163825668133 [19, 4311201793] e) 163826133403 [159363943] e) 163845668863 [19, 263167] (n e 163846291417 [19, 4311744511] e)) 164400271327 [32887, 156217] (n (n e 164417894527 [1284514801] e) 164425688893 [19, 4326991813] (n e 164425787263 [1284576463] e))))) 164445261823 [156217] (n (n (n (n (n (n e 164456197687 [19, 16381] e) 165773875237 [19] e) 169381138021 [19, 1783, 2499943] (n e 181492279711 [19, 7927, 37657] e)) 187506256801 [19, 7927, 622477] (n (n (n e 188245234201 [94122617101] e) 188251438093 [19, 4953985213] e) 188280707101 [37657, 2499943] (n e 188292230143 [19, 37657] e))) 188297229271 [19, 1238797561] (n (n (n (n e 189032691073 [94516345537] e) 193774444543 [19, 1244953] e) 194482979017 [156217, 622477] (n e 194521416343 [19531, 1244953] e)) 194531844127 [19, 319953691] (n (n e 194542958443 [19, 9960217] e) 195207513463 [19, 8221, 156217] (n e 195246250813 [97623125407] e)))) 195279978931 [19, 9997951] (n (n (n (n (n e 223541215621 [19, 37657, 156217] e) 231568850431 [452282911] e) 231939453007 [19, 2968711] (n e 231939511603 [19, 11874847] e)) 232417926241 [1783, 65176087] (n (n (n e 232501724803 [991, 228223] e) 232502735623 [991, 29326783] e) 233410957393 [991, 1783] (n e 239308704001 [228223, 524287] e))) 240156345937 [1783, 67346143] (n (n (n (n e 240244101631 [1783, 263167] e) 241110158221 [1783, 4111, 16447] e) 265953511423 [129860113] (n e 265985982463 [7927] e)) 266951934463 [521390497] (n (n e 266960052223 [4111, 7927] e) 266961002743 [33370125343] (n e 267023975551 [7927, 263167] e))))))) 267026010247 [8191, 4074991] (n (n (n (n (n (n (n (n e 267058675327 [2086395901] e) 268002801511 [7927, 4226107] e) 268002849073 [7927, 16904431] (n e 274810540063 [8191, 1048447] e)) 274825478461 [137412739231] (n (n (n e 274842255487 [2147205121] e) 274842779647 [524221] e) 274842779713 [262111, 524287] (n e 274986805591 [19, 7927, 228223] e))) 275022672013 [137511336007] (n (n (n (n e 275800213543 [34475026693] e) 275814685381 [263071, 524221] e) 275817312247 [34477164031] (n e 275834015713 [4111, 33548287] e)) 275882435071 [4111, 131071] (n (n (n e 275951648701 [137975824351] e) 276062182411 [19, 1783, 7927] e) 276928388641 [8191, 16904431] (n e 276936954367 [16447, 32887] e)))) 277027471327 [131071] (n (n (n (n (n e 277029565363 [269484013] e) 277942666831 [67593061] e) 278010280447 [8221] (n e 278043571327 [4111, 528391] e)) 278044081087 [16904431] (n (n (n e 278044097503 [8688878047] e) 279197577271 [528391] e) 284145912151 [19, 1783, 1048447] (n e 284180060167 [19, 1783, 1048573] e))) 285218499127 [156217, 228223] (n (n (n (n e 286333888507 [1783, 156217] e) 305640752401 [7927, 19278463] e) 306896382193 [991, 154841767] (n e 306903872173 [37657, 4074991] e)) 315818592343 [19, 7927, 262111] (n (n e 315831970303 [16381, 37657] e) 315840355393 [991, 159354367] (n e 315857450497 [19, 7927, 1048573] e))))) 315859638271 [19, 991, 8191] (n (n (n (n (n (n e 316975300183 [19, 7927, 263071] e) 317055022111 [991, 9997951] e) 317112769663 [991, 2499943] (n e 317122551007 [37657, 263167] e)) 317132176951 [19, 2086395901] (n (n (n e 317132177407 [19, 991] e) 318351618763 [19, 991, 16447] e) 318370972993 [991, 160631167] (n e 318370974367 [19, 523636471] e))) 326376734833 [19, 8191, 1048573] (n (n (n (n e 326377201663 [19, 2096893] e) 327552870661 [16381, 9997951] e) 327562873543 [8191, 4998823] (n e 327572108053 [19, 8221, 1048573] e)) 327572733343 [19, 538770943] (n (n e 327573044191 [10236657631] e) 327631791103 [1244953] (n e 327633931231 [19531, 524221] e)))) 327635806207 [8191, 19531] (n (n (n (n (n e 327651331261 [163825665631] e) 327651331327 [19, 262111] e) 327651336343 [19, 8191, 263167] (n e 327670160023 [19, 16447, 131071] e)) 327692561023 [19, 134742007] (n (n (n e 328731417031 [19, 8221, 263071] e) 328761604447 [32887, 312397] e) 328810540543 [4111, 156217] (n e 328851377863 [19, 8221, 263167] e))) 328851574783 [312397] (n (n (n (n e 328892609497 [19, 8655068671] e) 328952499583 [2569941403] e) 330240147871 [19531, 528391] (n e 338698384021 [19, 1783, 4998943] e)) 375049560967 [37657, 1244953] (n (n e 375129073663 [19, 9640447] e) 376447086943 [19, 619156393] (n e 376527680383 [19, 7927, 19531] e)))))) 376575052927 [991, 2968711] (n (n (n (n (n (n (n e 376594368217 [19, 9910378111] e) 376594458847 [19, 619398781] e) 387501892093 [19, 10197418213] (n e 387549822937 [19, 10198679551] e)) 387620035423 [19, 637532953] (n (n (n e 387620058823 [48452507353] e) 389040269311 [19, 9997951] e) 389067519871 [19, 8191, 19531] (n e 390413777191 [156217, 312397] e))) 390539961961 [19531, 9997951] (n (n (n (n e 390539998591 [19, 160583881] e) 390559957861 [195279978931] e) 390654259993 [19, 10280375263] (n e 416687727487 [3255372871] e)) 418315414051 [1783, 228223] (n (n e 464878266487 [991, 1783, 32887] e) 464977213873 [991, 234600007] (n e 478616951557 [228223, 1048573] e)))) 478619048671 [14956845271] (n (n (n (n (n e 480458711167 [16447, 228223] e) 482366715007 [1783, 2113567] e) 516697983517 [991, 7927, 32887] (n e 532252184377 [19, 991, 1783, 7927] e)) 533855166463 [7927, 8221] (n (n (n e 533920229503 [4171251793] e) 534047951071 [16688998471] e) 536135859487 [7927, 2113567] (n e 549587529823 [16381, 1048447] e))) 549686607871 [262111] (n (n (n (n e 549976019623 [19, 3618263287] e) 550030794751 [1783, 37657] e) 550045130071 [19, 1783, 2029567] (n e 551634624493 [275817312247] e)) 551751250207 [32887, 524287] (n (n e 551767501183 [4111, 1048573] e) 551899621381 [263167, 1048573] (n e 551902244863 [524287] e))))) 551903264767 [16842751] (n (n (n (n (n (n e 552045067681 [1783, 4111, 37657] e) 553822968421 [16381, 16904431] e) 553856529403 [538770943] (n e 553873908607 [4327139911] e)) 553991007223 [1048447] (n (n (n e 554054942653 [277027471327] e) 554057064433 [524287, 528391] e) 554059169407 [4328587261] (n e 555868373737 [32887, 8451187] e))) 555885210343 [69485651293] (n (n (n (n e 555952828063 [4111, 4226107] e) 568253817037 [228223, 1244953] e) 568291553287 [19, 1783, 2096893] (n e 568291820737 [1783, 159363943] e)) 568360120297 [19, 14956845271] (n (n e 568360120333 [284180060167] e) 568361713663 [17345023] (n e 568361732167 [1783, 39845887] e)))) 570373768903 [71296721113] (n (n (n (n (n e 570425804287 [19, 1783, 32887] e) 572810741521 [1783, 160631167] e) 613583986453 [991, 8221, 37657] (n e 634145541151 [7927, 2499943] e)) 634184351743 [19, 7927] (n (n (n e 634186929967 [19, 991, 8191] e) 634264289023 [9640447] e) 634264317157 [19, 991, 16842751] (n e 636506804203 [19, 4111, 7927] e))) 636509675407 [19, 991, 8221] (n (n (n (n e 636587062597 [19, 991, 16904431] e) 636670639573 [991, 16447, 19531] e) 652674721393 [19, 8191, 2096893] (n e 652713623893 [19, 16381, 1048573] e)) 652715487103 [5099339743] (n (n e 652829872543 [19, 1073733343] e) 652830038527 [19, 67108351] (n e 655063394917 [312397, 1048447] e))))))))) 655145934847 [19, 4209151] (n (n (n (n (n (n (n (n (n (n e 655146074053 [8221, 39845887] e) 655146088447 [319895551] e) 655146090343 [19, 4310171647] (n e 655262821783 [19, 16447, 262111] e)) 655265161063 [19, 4310955007] (n (n (n e 655302596863 [9960217] e) 655379989843 [19, 33554167] e) 655385165671 [19, 4311744511] (n e 657525313663 [19, 8221, 32887] e))) 657545150917 [19, 4111, 4209151] (n (n (n (n e 657668769223 [82208596153] e) 657670956703 [19531, 1052287] e) 657671578111 [1284514801] (n e 657671579647 [321128701] e)) 657751580671 [4111, 19531] (n (n (n e 657822489013 [528391, 622477] e) 657831267151 [8191, 19531] e) 657864686431 [8191, 2509861] (n e 657871184407 [16447, 4999933] e)))) 660240611311 [8221, 19531] (n (n (n (n (n e 660320918671 [160583881] e) 660334520653 [4998823] e) 660512852953 [19, 263167] (n e 660515050303 [19, 2113567] e)) 674844610333 [19, 17759068693] (n (n (n e 726060625357 [37657, 9640447] e) 752816789623 [19, 4952742037] e) 753188917693 [376594458847] (n e 777839164681 [312397, 1244953] e))) 777913241761 [19, 32887, 622477] (n (n (n (n e 778075635703 [97259454463] e) 778134777631 [8191, 2968711] e) 778227811993 [19, 19531, 1048573] (n e 780925033753 [19, 20550658783] e)) 780984740191 [8221, 2968711] (n (n e 781022489083 [759749503] e) 781119991423 [19, 321184207] (n e 781269997567 [381479491] e))))) 781308521887 [19, 1285046911] (n (n (n (n (n (n e 923976727633 [19, 19531, 1244953] e) 927526252573 [156217, 2968711] e) 929893667071 [1783, 7927] (n e 957118422277 [228223, 2096893] e)) 957120333823 [1783, 262111] (n (n (n e 957233903113 [478616951557] e) 957238097407 [1783, 1048573] e) 957238953247 [1783, 16777183] (n e 960629277823 [1783, 4209151] e))) 960712934527 [32887, 228223] (n (n (n (n e 960917389441 [16447, 29212543] e) 960921628663 [120115203583] e) 960921632767 [1783, 16447] (n e 960978225187 [1783, 524287] e)) 964727833543 [228223, 528391] (n (n e 964729202881 [228223, 2113567] e) 964733430013 [482366715007] (n e 1063883277343 [991, 33548287] e)))) 1063943671873 [262111, 2029567] (n (n (n (n (n e 1063948255231 [991, 8191] e) 1064070029311 [991, 131071] e) 1064076054583 [133009506823] (n e 1067844550111 [991, 4111, 8191] e)) 1067845025791 [991, 8221] (n (n (n e 1067966770141 [991, 4111, 131071] e) 1068169230367 [16447, 2029567] e) 1068234701311 [2086395901] (n e 1071978863887 [7927, 32887] e))) 1072011206047 [7927, 4226107] (n (n (n (n e 1072011459703 [134001432463] e) 1072272226303 [7927] e) 1099239014911 [8191, 262111] (n e 1099374264577 [524287, 1048447] e)) 1099376361463 [137422045183] (n (n e 1099494588481 [131071, 4194271] e) 1099500093463 [131071, 1048573] (n e 1099503239167 [131071] e)))))) 1103201607733 [16381, 33673207] (n (n (n (n (n (n (n e 1103201902591 [8221, 16381] e) 1103260321873 [262111, 2104567] e) 1103265055231 [8191, 263071] (n e 1103538159487 [8621391871] e)) 1103671787527 [8191, 16842751] (n (n (n e 1103731065343 [16447, 131071] e) 1103798157247 [67108351] e) 1107545759743 [4111, 32887] (n e 1107709375483 [1077538303] e))) 1107709902847 [263071] (n (n (n (n e 1107714112507 [1077542911] e) 1107848855551 [4111] e) 1107978319873 [262111, 2113567] (n e 1108118273791 [16842751] e)) 1111770420703 [8221, 4226107] (n (n e 1112176324351 [16904431] e) 1112243231731 [16381] (n e 1112442173377 [263167, 2113567] e)))) 1136584667143 [8191, 17345023] (n (n (n (n (n e 1136584732663 [142073091583] e) 1145335554031 [1783, 156217] e) 1263279179263 [19, 129860113] (n e 1263279188383 [19, 2077761823] e)) 1263592177663 [19, 2029567] (n (n (n e 1267905954583 [8221, 19278463] e) 1268021625361 [32887, 19278463] e) 1268061284197 [312397, 2029567] (n e 1268064763033 [19, 33370125343] e))) 1268186537983 [4111, 37657] (n (n (n (n e 1268212097023 [991, 156217] e) 1268291018887 [7927, 19999543] e) 1268303004511 [7927, 4999933] (n e 1268528397727 [19, 2086395391] e)) 1268528703487 [619398781] (n (n e 1268528709631 [19, 991] e) 1272856428433 [991, 4111, 156217] (n e 1273140316333 [37657, 16904431] e))))) 1273174200511 [19, 991, 4111] (n (n (n (n (n (n e 1273258061233 [7927, 80311471] e) 1273418700031 [991, 19531] e) 1273483897471 [19, 523636471] (n e 1305268482943 [8191, 1244953] e)) 1305346330207 [19, 8191, 262111] (n (n (n e 1305417877303 [131071, 1244953] e) 1305421023007 [19, 16381, 131071] e) 1306323062221 [37657, 17345023] (n e 1306323137407 [10205649511] e))) 1310048909797 [622477, 1052287] (n (n (n (n e 1310051014333 [19, 34475026693] e) 1310132216773 [8221, 79682047] e) 1310132233177 [19, 34477164031] (n e 1310277989983 [131071, 312397] e)) 1310291466247 [163786433281] (n (n e 1310407969537 [19, 32887, 1048573] e) 1310537700673 [262111, 2499967] (n e 1310608449823 [19, 2155606003] e)))) 1310767753423 [19, 16777183] (n (n (n (n (n e 1310767830523 [1275065983] e) 1315046417791 [32887, 312397] e) 1315090592383 [19, 540744487] (n e 1315201907527 [32887, 4998943] e)) 1315326193927 [16447, 9996703] (n (n (n e 1315329944023 [8221, 19999543] e) 1315342811833 [19531, 33673207] e) 1315406297983 [10276611703] (n e 1315450533247 [19, 16447, 32887] e))) 1315525515607 [19, 32887, 263167] (n (n (n (n e 1315743158143 [10279243423] e) 1315880488807 [19, 131071] e) 1320543286261 [263071, 2509861] (n e 1320641837341 [660320918671] e)) 1320708937087 [4111, 2509861] (n (n e 1320709331197 [9997951] e) 1320709385167 [19, 16904431] (n e 1320709463257 [19, 34755512191] e))))))) 1321028221423 [321261727] (n (n (n (n (n (n (n (n e 1321028224507 [1285046911] e) 1326190473511 [2509861] e) 1355049036421 [19, 1783, 19999543] (n e 1355061841927 [19, 1783, 4999933] e)) 1452159812503 [19, 991, 9640447] (n (n (n e 1506011355031 [19, 991, 9997951] e) 1506246259327 [19, 16447, 37657] e) 1506300211711 [991, 2968711] (n e 1555966828543 [19, 9996703] e))) 1556157641287 [19, 16447, 622477] (n (n (n (n e 1556175080671 [48630471271] e) 1556444506783 [19, 2559941623] e) 1556448202207 [19, 19531, 131071] (n e 1556527893223 [19, 10240315087] e)) 1561659795313 [19, 8221, 4998943] (n (n (n e 1561665104863 [19, 2568528133] e) 1561802265181 [156217, 4998823] e) 1561949386741 [312397, 2499943] (n e 1562112504703 [19, 19531, 32887] e)))) 1562239831447 [195279978931] (n (n (n (n (n e 1562524295503 [19, 19999543] e) 1568723244433 [19, 41282190643] e) 1847957285857 [19, 16381, 2968711] (n e 1852783596031 [1783, 2029567] e)) 1859513065951 [991, 1783, 32887] (n (n (n e 1867287659143 [233410957393] e) 1914237757447 [228223, 1048447] e) 1914239517703 [8191, 29212543] (n e 1914245232127 [1783, 2096893] e))) 1914467033761 [1783, 536866807] (n (n (n (n e 1914469632007 [239308704001] e) 1921257182737 [1783, 538770943] e) 1921258498591 [1783, 33673207] (n e 1928470790647 [1783, 4111, 32887] e)) 1928881265767 [241110158221] (n (n e 1929232242193 [1783, 8191] e) 1929466860031 [1783, 2113567] (n e 1979266638421 [19, 1783, 29212543] e))))) 2059312333951 [7927, 2029567] (n (n (n (n (n (n e 2127871054471 [7927, 33554167] e) 2127887859703 [265985982463] e) 2128152109183 [991, 16777183] (n e 2128155213823 [64946143] e)) 2129220771871 [991, 1783, 37657] (n (n (n e 2135420095111 [7927, 33673207] e) 2136453105727 [991, 131071] e) 2136468353023 [2029567] (n e 2143902205777 [16447, 65176087] e))) 2144022412087 [268002801511] (n (n (n (n e 2144163022303 [991, 4111, 16447] e) 2144228190463 [991, 32887] e) 2144293263487 [991, 16904431] (n e 2198352215551 [4293656671] e)) 2198478029821 [1099239014911] (n (n e 2198746432261 [1048447, 1048573] e) 2199006445567 [67108351] (n e 2199894444127 [19, 3618247441] e)))) 2199904083967 [19, 1783, 7927] (n (n (n (n (n e 2200113463501 [37657, 29212543] e) 2200171963903 [19, 991, 228223] e) 2206403805181 [1103201902591] (n e 2206536401023 [17238565633] e)) 2206672191487 [4111, 16381] (n (n (n e 2206739800063 [8191, 32887] e) 2206782132481 [263071, 4194271] e) 2206799495167 [263071] (n e 2206807881727 [1077542911] e))) 2207058954367 [4111, 4194271] (n (n (n (n e 2207065834627 [8191, 262111] e) 2207076318973 [1103538159487] e) 2207208898303 [33548287] (n e 2207326897183 [262111, 263167] e)) 2207333213191 [263167, 1048447] (n (n e 2207596314493 [1103798157247] e) 2207606873083 [2147477503] (n e 2208224774407 [991, 1783, 156217] e)))))) 2214611388511 [8221, 8418271] (n (n (n (n (n (n (n e 2214619083367 [4111, 8191, 8221] e) 2214889422847 [67593061] e) 2215157320153 [4111, 16381, 16447] (n e 2215419542527 [8418271] e)) 2215419805693 [1107709902847] (n (n (n e 2215697579551 [4111, 16842751] e) 2215830874111 [16381] e) 2215952412613 [524221, 2113567] (n e 2216219242231 [4194271] e))) 2223262478347 [8221, 263071] (n (n (n (n e 2224893721597 [16842751] e) 2224893852667 [2164293631] e) 2233041526237 [16904431] (n e 2273015268151 [228223, 1244953] e)) 2273150832613 [19, 228223, 262111] (n (n e 2282199418117 [228223, 4999933] e) 2289850161373 [19, 1783, 4111, 8221] (n e 2290114038241 [1783, 4111, 156217] e)))) 2290406895991 [19, 1783, 8451187] (n (n (n (n (n e 2290407163441 [1783, 642290287] e) 2291241896287 [19, 1783, 2113567] e) 2300193148243 [19, 1783] (n e 2350389373117 [1783, 659110873] e)) 2445369663487 [7927, 37657] (n (n (n e 2454400971271 [19, 991, 16294021] e) 2455230977383 [306903872173] e) 2455231579903 [991, 37657] (n e 2455296177247 [19, 991, 4074991] e))) 2526404134417 [7927, 159354367] (n (n (n (n e 2526847554943 [19, 7927, 131071] e) 2527166281957 [19, 991, 67108351] e) 2535801196567 [19, 7927, 2104567] (n e 2535975994477 [19, 991, 4111, 16381] e)) 2536063460113 [4111, 8191, 37657] (n (n e 2536064589823 [8221, 37657] e) 2536104261631 [7927, 156217] (n e 2536114571953 [991, 8191, 156217] e))))) 2536121090143 [19, 4171251793] (n (n (n (n (n (n e 2536131673183 [8221, 9640447] e) 2536131935647 [19, 4171269631] e) 2536297886533 [7927, 8191, 19531] (n e 2536422944311 [156217, 2029567] e)) 2536440430591 [19, 991, 4111] (n (n (n e 2537057419261 [1268528709631] e) 2545411380793 [991, 4111, 312397] e) 2545717255261 [19, 7927, 8451187] (n e 2545896849373 [7927, 160583881] e))) 2545908193207 [19531, 16294021] (n (n (n (n e 2545908333013 [8221, 154841767] e) 2545970790871 [37657, 8451187] e) 2546218009207 [991, 321167761] (n e 2546218032991 [991, 4111, 19531] e)) 2546348381491 [19, 130368031] (n (n e 2546836775071 [19531, 4074991] e) 2546900165503 [19897657543] (n e 2546967787471 [619398781] e)))) 2556785983657 [991, 19531] (n (n (n (n (n e 2610841423537 [19, 16381, 4194271] e) 2610842045407 [19, 4294148101] e) 2610861965311 [19, 16381] (n e 2611013878663 [326376734833] e)) 2612646274687 [20411299021] (n (n (n e 2620254453253 [8221, 159363487] e) 2620582932511 [8191, 9997951] e) 2620584361951 [81893261311] (n e 2620740691171 [19, 8191, 16381] e))) 2620894974847 [16447, 1244953] (n (n (n (n e 2620895630623 [19, 4111, 1048573] e) 2620926451711 [16381, 19531] e) 2621218149883 [2549823103] (n e 2621398945663 [19531, 1048573] e)) 2630404341247 [32887, 156217] (n (n e 2630676326911 [19531, 263071] e) 2630685138541 [8191, 160583881] (n e 2630812598263 [328851574783] e)))))))) 2630819847727 [19, 4111, 8191] (n (n (n (n (n (n (n (n (n e 2630821019647 [19, 8221] e) 2631050504881 [263167, 4998823] e) 2631061028863 [19, 32887] (n e 2631141023743 [321184207] e)) 2631292822303 [1244953] (n (n (n e 2631443686561 [524221, 2509861] e) 2631449754727 [19, 262111] e) 2631459794143 [82233118567] (n e 2631646314463 [82238947327] e))) 2631776075623 [19, 17314316287] (n (n (n (n e 2631780880723 [19, 134742007] e) 2631781054687 [19, 4328587261] e) 2640438159157 [156217, 8451187] (n e 2640454749133 [19, 69485651293] e)) 2641097660143 [642290287] (n (n (n e 2641283534887 [19531, 16904431] e) 2641397019103 [156217, 528391] e) 2641418926513 [1320709463257] (n e 2641765527073 [16447, 80311471] e)))) 2641899762283 [2569941403] (n (n (n (n (n e 2642056451071 [19, 528391] e) 2642060398591 [2509861] e) 2710123683853 [1355061841927] (n e 2903953288021 [19, 7927, 9640447] e)) 3000276326041 [19, 7927, 9960217] (n (n (n e 3000398897791 [37657, 622477] e) 3000654364633 [19, 78964588543] e) 3012023009503 [19, 4953985213] (n e 3023769370003 [19, 991, 156217] e))) 3100391112703 [19, 1244953] (n (n (n (n e 3100576017631 [96893000551] e) 3100960283383 [387620035423] e) 3111652967047 [19, 32887, 622477] (n e 3111943097503 [19, 5118327463] e)) 3112314037621 [622477, 2499943] (n (n e 3112342661503 [19531, 1244953] e) 3112504515583 [19, 622477] (n e 3112539896863 [8191, 11874847] e))))) 3112888868863 [19, 19999543] (n (n (n (n (n (n e 3112920154111 [19, 19531] e) 3123310217527 [390413777191] e) 3123320215423 [19, 8221, 156217] (n e 3123928138207 [19, 19531, 263071] e)) 3123938960767 [8221, 2968711] (n (n (n e 3123939996031 [19, 1284514801] e) 3124195016311 [19, 20553914581] e) 3124288608373 [19, 4111, 19999543] (n e 3124698518971 [19, 8191, 19531] e))) 3125048747263 [19, 2499943] (n (n (n (n e 3226074516151 [991, 1783, 228223] e) 3576659449837 [19, 94122617101] e) 3577333434937 [19, 37657, 2499943] (n e 3682397492953 [19, 96905197183] e)) 3696140193751 [19, 8191, 2968711] (n (n e 3705101606911 [452282911] e) 3705113143981 [991, 1783, 1048447] (n e 3719574668287 [1783, 7927] e)))) 3720027596863 [991, 228223] (n (n (n (n (n e 3828917354623 [131071, 228223] e) 3828952389631 [1783, 1048573] e) 3842514372607 [1783, 1052287] (n e 3843445505131 [1783, 2096893] e)) 3857762531551 [1783, 4111, 16447] (n (n (n e 3858916811527 [228223, 2113567] e) 4255013761951 [991, 8191, 16381] e) 4255256213503 [2077761823] (n e 4271353756441 [991, 4111, 524221] e))) 4271360835583 [4111, 7927] (n (n (n (n e 4272140091391 [7927, 16447] e) 4272391694371 [7927, 524287] e) 4288046843203 [4171251793] (n e 4288065115903 [65176087] e)) 4288065180667 [4171269631] (n (n e 4289629971427 [4172791801] e) 4396704431101 [2198352215551] (n e 4397207655391 [137412739231] e)))))) 4399808156983 [549976019623] (n (n (n (n (n (n (n e 4400226927001 [2200113463501] e) 4413344382973 [2206672191487] e) 4413475390591 [32887, 1048447] (n e 4413581042047 [8221, 4194271] e)) 4413596893183 [2104567] (n (n (n e 4413614587903 [33673207] e) 4413615767551 [8221] e) 4414149410311 [16447, 33548287] (n e 4414417928191 [16381] e))) 4414664321047 [263167, 2096893] (n (n (n (n e 4415217958903 [551902244863] e) 4415383660717 [19, 1783, 7927, 8221] e) 4417552113223 [1783, 309699391] (n e 4429761546367 [4111, 8418271] e)) 4446524956693 [2223262478347] (n (n e 4447487389087 [32887, 4226107] e) 4448299828507 [4327139911] (n e 4448972926927 [16381] e)))) 4449500263171 [16447, 263167] (n (n (n (n (n e 4464997198693 [4111, 543054877] e) 4465540125583 [1085977657] e) 4546030536301 [2273015268151] (n e 4546292992753 [19, 228223, 524221] e)) 4546873892863 [19, 29212543] (n (n (n e 4546885295377 [1783, 1275065983] e) 4562433148093 [19, 1783, 8191, 8221] e) 4562709584413 [19, 1783, 4111, 16381] (n e 4562955097537 [228223, 9996703] e))) 4562972808703 [19, 1783, 263071] (n (n (n (n e 4562975543263 [142592985727] e) 4564399749127 [228223, 2499967] e) 4581371528647 [1783, 321184207] (n e 4581371541883 [4456587103] e)) 4582205523331 [1783, 2499943] (n (n e 4582207336723 [19, 234600007] e) 4582483792573 [2291241896287] (n e 4890142312897 [7927, 8191, 37657] e))))) 4890252038431 [7927, 19278463] (n (n (n (n (n (n e 4891353813901 [37657, 64946143] e) 4908649733461 [7927, 309615853] e) 4908802168453 [19, 129179004433] (n e 4909972955863 [19, 7927, 4074991] e)) 5052828842317 [19, 991, 8191, 16381] (n (n (n e 5053445567383 [19, 991, 33548287] e) 5054332561933 [991, 2550117337] e) 5054332563913 [2527166281957] (n e 5054361259273 [19, 133009506823] e))) 5071607846911 [7927, 312397] (n (n (n (n e 5071619261791 [19, 7927, 1052287] e) 5071644388417 [19, 8191, 16294021] e) 5071817304373 [4111, 16381, 37657] (n e 5072262516823 [19, 991, 33673207] e)) 5072286128593 [7927, 16381, 19531] (n (n e 5072545817113 [7927, 319953691] e) 5072880353791 [991, 9997951] (n e 5073235686751 [991, 8191, 19531] e)))) 5073803844247 [19, 16447, 2029567] (n (n (n (n (n e 5073816343381 [991, 19531, 131071] e) 5074114813951 [619398781] e) 5074114833511 [19, 33382334431] (n e 5074114838521 [2537057419261] e)) 5090838736933 [4111, 619172797] (n (n (n e 5092053228727 [19, 7927, 4226107] e) 5092054417777 [7927, 321184207] e) 5092054433623 [636506804203] (n e 5092354580017 [991, 16447, 156217] e))) 5092436034271 [991, 160583881] (n (n (n (n e 5093283419857 [7927, 321261727] e) 5093293074943 [19, 7927] e) 5093365116583 [636670639573] (n e 5093674800127 [991, 19531] e)) 5093935599463 [19, 33512734207] (n (n e 5220759417343 [16381, 622477] e) 5221073145751 [622477, 1048447] (n e 5221364876173 [262111, 9960217] e))))))) 5222032426213 [19, 8191, 16777183] (n (n (n (n (n (n (n (n e 5222037684223 [159363943] e) 5222680100863 [39845887] e) 5224771898197 [19, 7927, 17345023] (n e 5224771928407 [19, 1783, 19278463] e)) 5225292248887 [37657, 17345023] (n (n (n e 5240209037311 [19, 8221, 16381] e) 5240509012351 [19, 8191, 263071] e) 5240674471807 [32887, 1244953] (n e 5241163733503 [19, 538770943] e))) 5241481362811 [19, 268353541] (n (n (n (n e 5241481382341 [2620740691171] e) 5241772703743 [156217] e) 5241852903421 [2620926451711] (n e 5242108657663 [1244953] e)) 5242121255803 [5099339743] (n (n (n e 5242165399423 [19531, 2096893] e) 5242752559711 [19, 16447, 524287] e) 5242760200063 [40959064063] (n e 5242762427911 [16447, 39845887] e)))) 5242769745943 [131071, 4999933] (n (n (n (n (n e 5260197510487 [19, 32887, 1052287] e) 5260327731583 [8221, 4998943] e) 5260730379781 [8191, 321128701] (n e 5261308814077 [622477, 4226107] e)) 5261370277081 [2630685138541] (n (n (n e 5261372653567 [8221, 19531] e) 5261622038527 [19, 263071] e) 5261961603103 [16447, 9997951] (n e 5262010540543 [4111, 2499967] e))) 5262012612607 [160583881] (n (n (n (n e 5262228382591 [156217, 263167] e) 5262579912103 [657822489013] e) 5262650137207 [657831267151] (n e 5262899509453 [2631449754727] e)) 5263239978943 [319992703] (n (n e 5263270523911 [263167, 2499967] e) 5263560015871 [2509861] (n e 5280250930477 [312397, 8451187] e))))) 5280251554243 [5136431473] (n (n (n (n (n (n e 5280910731493 [8221, 321184207] e) 5281904812627 [19531, 263071] e) 5282567382271 [4111, 19531] (n e 5282827855231 [19, 4111, 528391] e)) 5284120402423 [660515050303] (n (n (n e 5418550495153 [19, 8221, 17345023] e) 6001172558047 [37657, 4980127] e) 6001331922073 [19, 157929787423] (n e 6002065178623 [19, 9640447] e))) 6002065650583 [19, 991, 39845887] (n (n (n (n e 6023147676967 [19, 37657, 1052287] e) 6024982627231 [188280707101] e) 6025328469151 [19, 37657, 263167] (n e 6200787206143 [19, 622477] e)) 6201152035327 [19, 637453951] (n (n e 6201920566783 [19, 637532953] e) 6222727690033 [19, 16381, 9996703] (n e 6223083820297 [312397, 9960217] e)))) 6223455328543 [194482979017] (n (n (n (n (n e 6223860717223 [19, 4111, 9960217] e) 6224630565151 [19, 16447, 622477] e) 6224690322943 [19531, 622477] (n e 6224985377041 [19, 263167, 622477] e)) 6225840308221 [3112920154111] (n (n (n e 6245900672383 [19, 8221, 312397] e) 6247059096037 [19, 32887, 4998823] e) 6248199921511 [19, 41106578431] (n e 6248446269697 [19, 32887, 4999933] e))) 6272285791021 [8221, 381479491] (n (n (n (n e 6272727559621 [19531, 160583881] e) 7126392412681 [19, 37657, 4980127] e) 7153318899751 [19, 47061308551] (n e 7154666869873 [3577333434937] e)) 7154926005631 [19, 991, 2968711] (n (n e 7410203213311 [14473053151] e) 7410203230207 [1783, 7927] (n e 7420210020583 [927526252573] e)))))) 7420639199377 [19, 195279978931] (n (n (n (n (n (n (n e 7436435622661 [8221, 452282911] e) 7437340204927 [1783, 4111, 7927] e) 7439149336573 [3719574668287] (n e 7656980928511 [1783, 2096893] e)) 7656991883263 [1783, 8191] (n (n (n e 7657878071617 [228223, 16777183] e) 7717401863167 [1783, 16447] e) 7917066822271 [19, 3255372871] (n e 8267167736287 [991, 7927, 32887] e))) 8510027521921 [991, 4293656671] (n (n (n (n e 8511553568767 [991, 262111] e) 8516034950047 [19, 991, 1783, 7927] e) 8542723673983 [66740028703] (n e 8542758176767 [991, 4209151] e)) 8542759682047 [16294021] (n (n e 8542760206327 [1067845025791] e) 8545875525631 [4074991] (n e 8545877608447 [4172791801] e)))) 8545877614591 [1043197951] (n (n (n (n (n e 8572963096897 [7927, 540744487] e) 8574044597023 [4111, 65176087] e) 8576089648351 [268002801511] (n e 8577173495551 [130368031] e)) 8577173553121 [4111, 1043197951] (n (n (n e 8578196449741 [991, 8191, 528391] e) 8579257847791 [2086395391] e) 8609614578601 [991, 8221, 528391] (n e 8794949820703 [8191, 33554167] e))) 8795010891703 [1099376361463] (n (n (n (n e 8796067856383 [1048573] e) 8799100820647 [991, 1783, 622477] e) 8799577776511 [19, 3618247441] (n e 8799577778911 [274986805591] e)) 8825577347863 [16381, 67346143] (n (n e 8826112023583 [263071, 1048447] e) 8826946571647 [32887, 2096893] (n e 8827161829393 [131071, 33673207] e))))) 8827229437951 [4209151] (n (n (n (n (n (n e 8827967121031 [32887, 33554167] e) 8828287912063 [4111, 16777183] e) 8828305276927 [4111] (n e 8828829598207 [16447, 1048447] e)) 8829374758783 [68979490303] (n (n (n e 8830452758527 [4311744511] e) 8830767321433 [4415383660717] e) 8834651857951 [1783, 154841767] (n e 8858476186033 [8191, 540744487] e))) 8859250550911 [32887, 2104567] (n (n (n (n e 8859555717631 [4111, 4209151] e) 8861439493183 [538754833] e) 8861687554723 [8221, 1048573] (n e 8861712908287 [8221] e)) 8864913030943 [524287, 528391] (n (n e 8864946190327 [1108118273791] e) 8893354304137 [8221, 16447, 32887] (n e 8895788098303 [8221, 16447] e)))) 8896290798013 [67346143] (n (n (n (n (n e 8897106776611 [32887, 263167] e) 8897945853847 [1112243231731] e) 8928908287633 [8221, 543054877] (n e 8931080259391 [8221] e)) 8932166104951 [16904431] (n (n (n e 8934322472671 [279197577271] e) 9092643157063 [1783, 637453951] e) 9093730752037 [19, 239308704001] (n e 9125940008113 [19, 8221, 29212543] e))) 9126990146311 [228223, 4998943] (n (n (n (n e 9127089862783 [4111, 17345023] e) 9128711404177 [228223, 19999543] e) 9129275335681 [263167, 17345023] (n e 9161627583967 [19, 1783, 8451187] e)) 9162743085823 [19, 1783, 4111] (n (n e 9164968269823 [1783, 2509861] e) 9782637962353 [991, 37657, 131071] (n e 9818239417351 [991, 32887, 37657] e))))))))))
def cutPool (T : ℕ) := pool.filter (·≤T)
end JointSearch.Arm1783

namespace JointSearch.Arm1783

theorem edge_prime : ∀p,∀q∈arcs.get p,q.Prime ∧ q≠2 ∧ q≠257 ∧ q ≤ p ∧ q∣p+1 :=
  fun _ _ h => ArcTable.get_valid arcs (prime:=JointCasePools.childTest)
    (fun _ hq=>JointCasePools.child_prime hq) (by decide +kernel) h

theorem pool_eq : pool=JointOuterSound.kept (JointOuterInventory.data .present1783) := by decide +kernel

end JointSearch.Arm1783
end

namespace JointSearch
open Finset JointClosedCut

def euler (S : Finset ℕ) : ℚ := ∏ p∈S, mass p

def cutUpper (T : ℕ) (cap : ℚ) (S : Finset ℕ) : ℚ :=
  euler S * (B T)^S.card * cap

private theorem euler_nonneg (S : Finset ℕ) : 0 ≤ euler S :=
  prod_nonneg fun _ _ => by unfold mass; positivity

private theorem euler_mono {S U : Finset ℕ} (sub : S ⊆ U) : euler S ≤ euler U :=
  prod_le_prod_of_subset_of_one_le sub (fun _ _ => by unfold mass; positivity)
    (fun p _ _ => le_add_of_nonneg_right (by positivity))

private theorem upper_mono {T : ℕ} {cap : ℚ} {S U : Finset ℕ}
    (hT : 2 ≤ T) (hcap : 0 ≤ cap) (sub : S ⊆ U) :
    cutUpper T cap S ≤ cutUpper T cap U := by
  have unit : 1 ≤ B T := by
    have pos : (0:ℚ) < (T:ℚ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1 < T by omega)
    apply (le_div_iff₀ pos).mpr
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul (euler_mono sub)
    (pow_le_pow_right₀ unit (card_le_card sub)) (pow_nonneg (by linarith) _) (euler_nonneg U)) hcap

end JointSearch

/- Fixed-point integer upper bounds avoid multiplying large rational
denominators for every possible supplier in a terminal search box. -/
namespace JointSearch
open JointClosedCut Finset

def scale : ℕ := 2^112
def bump (n a b : ℕ) : ℕ := n*a/b + 1

private theorem bump_le {n a b : ℕ} (pos : 0 < b) :
    (n:ℚ)*a/b ≤ (bump n a b : ℚ) := by
  apply (div_le_iff₀ (by exact_mod_cast pos : (0:ℚ) < b)).mpr
  have h := (Nat.lt_mul_div_succ (n*a) pos).le
  exact_mod_cast (show n*a ≤ bump n a b * b by simpa [bump,Nat.mul_comm b] using h)

def rounded (T base : ℕ) : List ℕ → ℕ
  | [] => base
  | p::ps => bump (bump (rounded T base ps) (max 1 p + 1) (max 1 p)) (T+1) (T-1)

private theorem rounded_bound {T : ℕ} (ht : 2 ≤ T) (base : ℕ) (ps : List ℕ) :
    (base:ℚ)*(ps.map (fun p => mass p * B T)).prod ≤ (rounded T base ps : ℚ) := by
  induction ps with
  | nil => simp [rounded]
  | cons p ps ih =>
    have hp : 0 < max 1 p := by omega
    have hT : 0 < T-1 := by omega
    have qT : 0 < (T:ℚ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1 < T by omega)
    have m0 : 0 ≤ mass p := by dsimp [mass]; positivity
    have b0 : 0 ≤ B T := div_nonneg (by positivity) qT.le
    have mBound : mass p ≤ (((max 1 p:ℕ):ℚ)+1)/(max 1 p:ℕ) := by
      cases p with
      | zero => norm_num [mass]
      | succ v =>
        have h : max 1 (v+1)=v+1 := max_eq_right (by omega)
        have po : (0:ℚ) < (v+1:ℕ) := by exact_mod_cast Nat.succ_pos v
        simpa only [mass,h,add_div,div_self po.ne'] using (le_refl (1+1/((v+1:ℕ):ℚ)))
    have h1 := bump_le (n:=rounded T base ps) (a:=max 1 p+1) hp
    have h2 := bump_le (n:=bump (rounded T base ps) (max 1 p+1) (max 1 p)) (a:=T+1) hT
    simp only [Nat.cast_add,Nat.cast_one] at h1 h2
    rw [Nat.cast_sub (by omega : 1 ≤ T),Nat.cast_one] at h2
    simp only [rounded,List.map_cons,List.prod_cons]
    calc
      _ = ((base:ℚ)*(ps.map (fun p => mass p*B T)).prod)*mass p*B T := by ring
      _ ≤ (rounded T base ps : ℚ)*mass p*B T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ih m0) b0
      _ ≤ (rounded T base ps : ℚ)*((((max 1 p:ℕ):ℚ)+1)/(max 1 p:ℕ))*B T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mBound (by positivity)) b0
      _ ≤ (bump (rounded T base ps) (max 1 p+1) (max 1 p):ℚ)*B T := by
        apply mul_le_mul_of_nonneg_right _ b0
        simpa only [mul_div_assoc] using h1
      _ ≤ _ := by simpa only [B,mul_div_assoc] using h2

def fastUpper (T capNum capDen : ℕ) (U : Finset ℕ) : ℚ :=
  (rounded T (bump scale capNum capDen) (U.sort (·≤·)) : ℚ) / (scale:ℚ)

theorem fast_list_bound (T n d : ℕ) (hT : 2 ≤ T) (den : 0 < d) (ps : List ℕ) (nd : ps.Nodup) :
    cutUpper T ((n:ℚ)/d) ps.toFinset ≤ (rounded T (bump scale n d) ps : ℚ)/(scale:ℚ) := by
  classical
  have sc : (0:ℚ) < scale := by norm_num [scale]
  have eq : (ps.map (fun p => mass p*B T)).prod = euler ps.toFinset*(B T)^ps.toFinset.card := by
    have h := List.prod_toFinset (fun p => mass p*B T) nd
    simpa only [Finset.prod_mul_distrib,Finset.prod_const,euler] using h.symm
  have b0 : 0 ≤ B T := by
    apply div_nonneg (by positivity)
    have h : (1:ℚ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
    linarith
  have pos : 0 ≤ euler ps.toFinset*(B T)^ps.toFinset.card := by
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => by dsimp [JointClosedCut.mass]; positivity) (pow_nonneg b0 _)
  have init := bump_le (n:=scale) (a:=n) den
  have hh := mul_le_mul_of_nonneg_right init pos
  have rh := rounded_bound hT (bump scale n d) ps
  rw [eq] at rh
  change cutUpper T ((n:ℚ)/d) ps.toFinset ≤ (rounded T (bump scale n d) ps:ℚ)/(scale:ℚ)
  apply (le_div_iff₀ sc).mpr
  exact (show cutUpper T ((n:ℚ)/d) ps.toFinset * scale = (scale:ℚ)*n/d*(euler ps.toFinset*(B T)^ps.toFinset.card) by unfold cutUpper; ring).trans_le (hh.trans rh)

theorem fast_bound {T n d : ℕ} (hT : 2 ≤ T) (den : 0 < d) (U : Finset ℕ) :
    cutUpper T ((n:ℚ)/d) U ≤ fastUpper T n d U := by
  simpa only [Finset.sort_toFinset,fastUpper] using
    (fast_list_bound T n d hT den (U.sort (·≤·)) (U.sort_nodup (·≤·)))

end JointSearch

/- Enumerate compulsory placements before any search over optional labels. -/
namespace JointSearch
open Finset

def pairs : List (List ℕ) → List (Finset ℕ × Finset ℕ)
  | [] => [(∅,∅)]
  | g::gs =>
    let tail := pairs gs
    tail.map (fun p => (g.toFinset ∪ p.1,p.2)) ++
      tail.map (fun p => (p.1,g.toFinset ∪ p.2))

theorem pairs_complete {X : Bool → Finset ℕ} (gs : List (List ℕ))
    (assigned : ∀ g∈gs, ∃ s, ∀ p∈g,p∈X s) :
    ∃ pair∈pairs gs, pair.1 ⊆ X false ∧ pair.2 ⊆ X true := by
  induction gs with
  | nil => exact ⟨(∅,∅),by simp [pairs],empty_subset _,empty_subset _⟩
  | cons g gs ih =>
    obtain ⟨⟨a,b⟩,ht,ha,hb⟩ := ih (fun h hx => assigned h (List.mem_cons_of_mem g hx))
    obtain ⟨s,h⟩ := assigned g List.mem_cons_self
    have hg : g.toFinset ⊆ X s := fun p hp => h p (List.mem_toFinset.mp hp)
    cases s
    · exact ⟨(g.toFinset∪a,b),List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(a,b),ht,rfl⟩)),union_subset hg ha,hb⟩
    · exact ⟨(a,g.toFinset∪b),List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(a,b),ht,rfl⟩)),ha,union_subset hg hb⟩

def rowMasses (gs : List (List ℕ)) : List (ℚ × ℚ) :=
  (pairs gs).map (fun p => (euler p.1,euler p.2))

def ratio (d : ℕ) : ℚ := ((257^d : ℕ):ℚ)/((2^(Nat.log2 (257^d)) : ℕ):ℚ)
def radius : ℚ := 1/2^36

def plausible (rows : List (ℚ×ℚ)) (d : ℕ) : Bool :=
  let r := ratio d
  rows.any (fun p => decide (p.1 < r+radius ∧ p.2 < 2/r+radius))

theorem plausible_of_assignment (gs : List (List ℕ)) {rows : List (ℚ×ℚ)}
    (listed : rowMasses gs = rows) {X : Bool → Finset ℕ}
    (assigned : ∀ g∈gs, ∃ s, ∀ p∈g,p∈X s) {d : ℕ}
    (left : euler (X false) < ratio d+radius) (right : euler (X true) < 2/ratio d+radius) :
    plausible rows d = true := by
  obtain ⟨p,hp,ha,hb⟩ := pairs_complete gs assigned
  rw [←listed]
  apply List.any_eq_true.mpr
  refine ⟨(euler p.1,euler p.2),List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
  apply decide_eq_true
  have mon {a b : Finset ℕ} (sub : a⊆b) : euler a ≤ euler b :=
    prod_le_prod_of_subset_of_one_le sub (fun _ _ => by dsimp [JointClosedCut.mass]; positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  exact ⟨(mon ha).trans_lt left,(mon hb).trans_lt right⟩

end JointSearch

/- Integer-only mandatory-mass certificates. -/
namespace JointNatScreen
structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
def block (j : Nat) : Nat :=
  if j ≤ 177 then 0 else if j ≤ 355 then 1 else if j ≤ 533 then 2 else
  if j ≤ 711 then 3 else if j ≤ 888 then 4 else 5
def keep (rows : List Row) (j : Nat) : Bool :=
  let x : Nat := 257^j
  let y : Nat := 2^(8*j+block j)
  let scale : Nat := 68719476736
  rows.any fun z => decide (z.a*y*scale < z.b*(x*scale+y) ∧ z.c*x*scale < z.d*(2*y*scale+x))

def rows1783 : List Row := [⟨275951648768,138014931877,1,1⟩, ⟨67108864,33572107,4112,4111⟩, ⟨269484032,139268347,1024,991⟩, ⟨65536,33877,4210688,4074001⟩, ⟨134742016,77406019,2048,1783⟩, ⟨32768,18829,8421376,7329913⟩, ⟨131584,78109,2097152,1766953⟩, ⟨32,19,8623489024,7263943783⟩, ⟨8623489024,7263943783,32,19⟩, ⟨2097152,1766953,131584,78109⟩, ⟨8421376,7329913,32768,18829⟩, ⟨2048,1783,134742016,77406019⟩, ⟨4210688,4074001,65536,33877⟩, ⟨1024,991,269484032,139268347⟩, ⟨4112,4111,67108864,33572107⟩, ⟨1,1,275951648768,138014931877⟩]
def rem1783 : List Nat := [44, 320, 364, 569, 845, 889, 933]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table1783 : (List.range 1025).all (fun n => n == 0 || !(keep rows1783 n) || rem1783.contains n) = true := by
  decide +kernel
end JointNatScreen

/- Six dyadic blocks for 257^j/256^j. The endpoint growth argument follows
the checked RepeatedSource257 dyadic table. -/
namespace JointSearch

def block (j : ℕ) : ℕ :=
  if j ≤ 177 then 0 else if j ≤ 355 then 1 else if j ≤ 533 then 2 else
  if j ≤ 711 then 3 else if j ≤ 888 then 4 else 5

private theorem growMantissa {a b d : ℕ} (h:a*256^d ≤ b*257^d) (r : ℕ) :
    a*256^(d+r) ≤ b*257^(d+r) := by
  rw [pow_add,pow_add,←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)

private theorem log_block {l j u k : ℕ} (lo : l ≤ j) (hi : j ≤ u)
    (a : 2^k*256^l ≤ 1*257^l) (b : 1*257^u < 2^(k+1)*256^u) :
    (257^j).log2=8*j+k := by
  have low := growMantissa a (j-l)
  rw [show l+(j-l)=j by omega,one_mul] at low
  have high : 257^j < 2^(k+1)*256^j := by
    by_contra! no
    have h := growMantissa (show 2^(k+1)*256^j ≤ 1*257^j by simpa using no) (u-j)
    rw [show j+(u-j)=u by omega] at h
    exact (not_le_of_gt b) h
  apply (Nat.log2_eq_iff (by positivity)).mpr
  constructor
  · rw [pow_add,pow_mul]
    simpa [mul_comm] using low
  · rw [show 8*j+k+1=8*j+(k+1) by omega,pow_add,pow_mul]
    simpa [mul_comm] using high

theorem normalize_log {j : ℕ} (hi : j ≤ 1024) : (257^j).log2=8*j+block j := by
  unfold block
  split
  · exact log_block (l:=0) (u:=177) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  split
  · exact log_block (l:=178) (u:=355) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  split
  · exact log_block (l:=356) (u:=533) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  split
  · exact log_block (l:=534) (u:=711) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  split
  · exact log_block (l:=712) (u:=888) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  exact log_block (l:=889) (u:=1024) (by omega) (by omega) (by decide +kernel) (by decide +kernel)

end JointSearch

/- Integer cross-products for screening all normalized mantissas. -/
namespace JointSearch
abbrev MassRow := JointNatScreen.Row
def asRat (z : MassRow) : ℚ×ℚ := ((z.a:ℚ)/z.b,(z.c:ℚ)/z.d)
abbrev fastPlausible := JointNatScreen.keep

private theorem rowPass {z : MassRow} {j : ℕ} (hb : 0 < z.b) (hd : 0 < z.d)
    (h : (asRat z).1 < ratio j+radius ∧ (asRat z).2 < 2/ratio j+radius) :
    let x : ℕ := 257^j
    let y : ℕ := 2^(Nat.log2 x)
    let s : ℕ := 2^36
    z.a*y*s < z.b*(x*s+y) ∧ z.c*x*s < z.d*(2*y*s+x) := by
  let x := 257^j
  let y := 2^(Nat.log2 x)
  let s : ℕ := 2^36
  have xb : (0:ℚ) < x := by dsimp [x]; positivity
  have yb : (0:ℚ) < y := by dsimp [y]; positivity
  have sb : (0:ℚ) < s := by norm_num [s]
  have bp : (0:ℚ) < z.b := by exact_mod_cast hb
  have dp : (0:ℚ) < z.d := by exact_mod_cast hd
  change (z.a:ℚ)/z.b < (x:ℚ)/y+1/s ∧ (z.c:ℚ)/z.d < 2/((x:ℚ)/y)+1/s at h
  obtain ⟨h1,h2⟩ := h
  rw [div_div_eq_mul_div] at h2
  have u := mul_lt_mul_of_pos_right ((div_lt_iff₀ bp).mp h1) (mul_pos yb sb)
  have w := mul_lt_mul_of_pos_right ((div_lt_iff₀ dp).mp h2) (mul_pos xb sb)
  have eu : (((x:ℚ)/y+1/s)*z.b)*((y:ℚ)*s) = (z.b:ℚ)*(x*s+y) := by field_simp
  have ew : ((2*(y:ℚ)/x+1/s)*z.d)*((x:ℚ)*s) = (z.d:ℚ)*(2*y*s+x) := by field_simp
  rw [eu] at u
  rw [ew] at w
  change z.a*y*s < z.b*(x*s+y) ∧ z.c*x*s < z.d*(2*y*s+x)
  exact ⟨by exact_mod_cast (show (z.a:ℚ)*y*s < (z.b:ℚ)*(x*s+y) by simpa only [mul_assoc] using u),
         by exact_mod_cast (show (z.c:ℚ)*x*s < (z.d:ℚ)*(2*y*s+x) by simpa only [mul_assoc] using w)⟩

theorem fast_of_plausible (rows : List MassRow) {j : ℕ}
    (bound : j ≤ 1024) (pos : ∀ z∈rows, 0 < z.b ∧ 0 < z.d)
    (h : plausible (rows.map asRat) j=true) : fastPlausible rows j=true := by
  obtain ⟨p,hp,pass⟩ := List.any_eq_true.mp h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  have cr := rowPass (pos z hz).1 (pos z hz).2 (of_decide_eq_true pass)
  dsimp only at cr
  rw [normalize_log bound] at cr
  exact List.any_eq_true.mpr ⟨z,hz,decide_eq_true cr⟩

theorem finite_of_check {rows : List MassRow} {rest : List ℕ}
    (checked : (List.range 1025).all (fun n => n==0 || !(fastPlausible rows n) || rest.contains n) = true)
    {j : ℕ} (pos : 1 ≤ j) (bounded : j ≤ 1024) (ok : fastPlausible rows j=true) : j∈rest := by
  have pass := List.all_eq_true.mp checked j (List.mem_range.mpr (by omega))
  have nz : j≠0 := by omega
  simpa [nz,ok] using pass

end JointSearch

/- Exact compulsory-mass screening for the 1783 arm. -/
namespace JointSearch.Arm1783

def groups : List (List ℕ) := [[3, 5, 19], [7, 223, 1783], [31, 991], [4111]]
abbrev rows : List (ℚ×ℚ) := JointNatScreen.rows1783.map asRat
abbrev remaining : List ℕ := JointNatScreen.rem1783

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mass_rows : rowMasses groups = rows := by decide +kernel

theorem candidates {D : ℕ} (pos : 1 ≤ D) (le : D ≤ 1024) (ok : plausible rows D = true) : D∈remaining := by
  apply finite_of_check JointNatScreen.table1783 pos le
  apply fast_of_plausible _ le _ ok
  have all : JointNatScreen.rows1783.all (fun r=>decide (0 < r.b ∧ 0 < r.d)) = true := by decide +kernel
  exact fun z hz => of_decide_eq_true (List.all_eq_true.mp all z hz)

end JointSearch.Arm1783

/- A consecutive divisibility chain of compulsory labels lies on one side. -/
namespace JointSearch
open Finset

def linked : List ℕ → Bool
  | [] | [_] => true
  | a::b::cs => decide (a ∣ b+1) && linked (b::cs)

private theorem chain_mem {P T : Finset ℕ}
    (edge : ∀ p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T))
    (a : ℕ) (as : List ℕ) (chain : linked (a::as)=true)
    (mem : ∀ p∈a::as,p∈P) : ∀ p∈a::as, (p∈T ↔ a∈T) := by
  induction as generalizing a with
  | nil =>
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rfl
  | cons b bs ih =>
    simp only [linked,Bool.and_eq_true,decide_eq_true_eq] at chain
    have cb := edge b (mem b (by simp)) a (mem a (by simp)) chain.1
    have tail := ih b chain.2 (fun p hp => mem p (List.mem_cons_of_mem a hp))
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · rfl
    · exact (tail p h).trans cb

theorem component_assignment {P T : Finset ℕ} {g : List ℕ} (cut : ℕ)
    (link : linked g=true) (contained : ∀ p∈g, p∈P ∧ p ≤ cut)
    (edge : ∀ p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) :
    ∃ s : Bool,∀ p∈g,p∈((if s then T else P\T).filter fun p=>p ≤ cut) := by
  cases g with
  | nil => exact ⟨false,by simp⟩
  | cons a as =>
    have same := chain_mem edge a as link (fun p hp => (contained p hp).1)
    by_cases ha : a∈T
    · exact ⟨true,fun p hp => mem_filter.mpr ⟨(same p hp).mpr ha,(contained p hp).2⟩⟩
    · exact ⟨false,fun p hp => mem_filter.mpr ⟨mem_sdiff.mpr ⟨(contained p hp).1,
        fun h => ha ((same p hp).mp h)⟩,(contained p hp).2⟩⟩

end JointSearch

/- Orient the actual valuation-ten decomposition in the direction used by
the finite search. False denotes the side of mass near R. -/
namespace JointSearch
open Finset

def fibreSide (P T : Finset ℕ) (s : Bool) : Finset ℕ := if s then T else P\T

private theorem euler_eq_ratio {F : Finset ℕ} (pos : ∀p∈F,0 < p) :
    euler F = ∏p∈F, ((p:ℚ)+1)/(p:ℚ) := by
  apply prod_congr rfl
  intro p hp
  dsimp [JointClosedCut.mass]
  field_simp [show (p:ℚ)≠0 by exact_mod_cast (pos p hp).ne']

theorem orient_window {P : Finset ℕ} (h : RepeatedSource257.HasLayerTenWindow P)
    (pos : ∀p∈P,0 < p) :
    ∃ T⊆P, (∀s, Disjoint (fibreSide P T s) (fibreSide P T (!s))) ∧
      (∀s,fibreSide P T s⊆P) ∧
      (∀s p,p∈fibreSide P T s → ∀q∈P,q∣p+1 → q∈fibreSide P T s) ∧
      (∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) ∧
      ∃ D : ℕ, 1 ≤ D ∧ D ≤ 1024 ∧ ∀s : Bool,
        (if s then 2/ratio D-radius else ratio D-radius) < euler (fibreSide P T s) ∧
        euler (fibreSide P T s) < (if s then 2/ratio D+radius else ratio D+radius) := by
  obtain ⟨T,sub,edge,D,dl,du,loT,hiT,loC,hiC⟩ := h
  refine ⟨T,sub,?_,?_,?_,edge,D,dl,du,?_⟩
  · intro s
    cases s
    · exact Finset.sdiff_disjoint
    · exact Finset.disjoint_sdiff
  · intro s
    cases s <;> simp [fibreSide,sdiff_subset,sub]
  · intro s p hp q hq hd
    cases s
    · exact mem_sdiff.mpr ⟨hq,fun qT => (mem_sdiff.mp hp).2
        ((edge p (mem_sdiff.mp hp).1 q hq hd).mpr qT)⟩
    · exact (edge p (sub hp) q hq hd).mp hp
  · intro s
    have ct := euler_eq_ratio (F:=T) (fun p hp => pos p (sub hp))
    have cc := euler_eq_ratio (F:=P\T) (fun p hp => pos p (mem_sdiff.mp hp).1)
    cases s
    · simpa [fibreSide,ratio,radius,cc,Nat.cast_pow] using And.intro loC hiC
    · simpa [fibreSide,ratio,radius,ct,Nat.cast_pow] using And.intro loT hiT

end JointSearch

/- Search transitions on a literal inventory. The index in each label is
used only to read a previously certified reachability mask. -/
namespace JointListKernel
structure Label where
  index : Nat
  value : Nat
deriving DecidableEq, Repr

inductive MaskMap where
  | nil
  | node (left : MaskMap) (key value : Nat) (right : MaskMap)

def MaskMap.get (m : MaskMap) (p : Nat) : Nat :=
  match m with
  | .nil => 0
  | .node l k v r => if p < k then l.get p else if p=k then v else r.get p

structure Input where
  pool : List Label
  above : MaskMap
  clash : MaskMap
  cutoff : Nat
  capN : Nat
  capD : Nat
  low : Bool → Nat
  high : Bool → Nat

def scale : Nat := 2^112
def windowscale : Nat := 2^96
def bump (n a b : Nat) : Nat := n*a/b+1
def upperN (t base : Nat) : List Label → Nat
  | [] => base
  | p::ps => bump (bump (upperN t base ps) (max 1 p.value+1) (max 1 p.value)) (t+1) (t-1)
def productPair : List Nat → Nat × Nat
  | [] => (1,1)
  | p::ps => let (n,d) := productPair ps; ((if p=0 then 1 else p+1)*n,(max 1 p)*d)
def highHit (h : Nat) (must : List Nat) : Bool :=
  let (n,d):=productPair must
  decide (h*d ≤ n*windowscale)

structure State where
  must : Bool → List Nat
  may : Bool → List Label
def empty (l : List Label) : State := ⟨fun _=>[],fun _=>l⟩
def dropMask (m : Nat) (l : List Label) : List Label := l.filter fun p=> !m.testBit p.index
def ban (I : Input) (x : State) (s : Bool) (v : Nat) : State :=
  ⟨x.must,fun t=>if t=s then dropMask (I.above.get v) (x.may t) else x.may t⟩
def absent (I : Input) (x : State) (v : Nat) : State :=
  ⟨x.must,fun t=>dropMask (I.above.get v) (x.may t)⟩
def choose (I : Input) (x : State) (s : Bool) (v : Nat) : State :=
  ⟨fun t=>if t=s then (x.must t).insert v else x.must t,fun t=>
    let remaining:=dropMask (I.clash.get v) (x.may t)
    if t=s then remaining else dropMask (I.above.get v) remaining⟩

inductive Trace where
  | collision (s : Bool)
  | tooLarge (s : Bool)
  | tooSmall (s : Bool)
  | excludeOne (s : Bool) (v : Nat) (next : Trace)
  | split (v : Nat) (none left right : Trace)

def verify (I : Input) (x : State) : Trace → Bool
  | .collision s => (x.must s).any fun p => !(x.may s).any fun v=>v.value==p
  | .tooLarge s => highHit (I.high s) (x.must s)
  | .tooSmall s => decide (upperN I.cutoff (bump scale I.capN I.capD) (x.may s)*windowscale ≤ I.low s*scale)
  | .excludeOne s v k => highHit (I.high s) ((x.must s).insert v) && verify I (ban I x s v) k
  | .split v a b c =>
    verify I (absent I x v) a && verify I (choose I x false v) b && verify I (choose I x true v) c

inductive Cover where
  | close (k : Trace)
  | next (left right : Cover)
def cluster (I : Input) (s : Bool) (x : State) : List Nat → State
  | [] => x
  | v::vs => cluster I s (choose I x s v) vs
def cover (I : Input) (x : State) (groups : List (List Nat)) : Cover → Bool
  | .close k => verify I x k
  | .next l r =>
    match groups with
    | []=>false
    | g::gs=>cover I (cluster I false x g) gs l && cover I (cluster I true x g) gs r
end JointListKernel

namespace JointListKernel
open Finset

/-- The two actual small supports, with the meaning of each Boolean
test in the purely integer checker. -/
structure Realization (I : Input) where
  X : Bool → Finset ℕ
  disjoint : ∀s,Disjoint (X s) (X (!s))
  above : ∀s v p,p∈I.pool → (I.above.get v).testBit p.index=true → p.value∈X s → v∈X s
  clash : ∀s t v p,p∈I.pool → (I.clash.get v).testBit p.index=true → v∈X s → p.value∉X t
  lower : ∀s K,K.Nodup → (∀p∈K,p∈X s) → highHit (I.high s) K=false
  upper : ∀s U,(∀p∈X s,∃l∈U,l.value=p) →
    ¬(upperN I.cutoff (bump scale I.capN I.capD) U*windowscale ≤ I.low s*scale)

structure Fits {I : Input} (W : Realization I) (x : State) : Prop where
  must : ∀s,∀p∈x.must s,p∈W.X s
  nodup : ∀s,(x.must s).Nodup
  may : ∀s,∀p∈W.X s,∃l∈x.may s,l.value=p
  pool : ∀s,∀l∈x.may s,l∈I.pool

private theorem pmask {i : Nat} {L : List Label} {p : Label} :
    p∈dropMask i L ↔ p∈L ∧ i.testBit p.index=false := by simp [dropMask]

private theorem ban_fits {I : Input} {W : Realization I} {s v x} (fit : Fits W x)
    (no : v∉W.X s) : Fits W (ban I x s v) := by
  refine ⟨fit.must,fit.nodup,?_,?_⟩
  · intro t p hp
    obtain ⟨l,hl,eq⟩ := fit.may t p hp
    by_cases same : t=s
    · subst t
      refine ⟨l,?_,eq⟩
      simp only [ban,if_true,pmask]
      refine ⟨hl,Bool.eq_false_iff.mpr (fun b=>no (W.above s v l (fit.pool s l hl) b (eq.symm ▸ hp)))⟩
    · exact ⟨l,by simpa [ban,same] using hl,eq⟩
  · intro t l h
    by_cases same : t=s
    · exact fit.pool t l ((pmask.mp (by simpa [ban,same] using h : l∈dropMask (I.above.get v) (x.may t))).1)
    · exact fit.pool t l (by simpa [ban,same] using h)

private theorem absent_fits {I : Input} {W : Realization I} {v x} (fit : Fits W x)
    (no : ∀s,v∉W.X s) : Fits W (absent I x v) := by
  refine ⟨fit.must,fit.nodup,?_,fun t l hl=>fit.pool t l (pmask.mp hl).1⟩
  intro s p hp
  obtain ⟨l,hl,eq⟩ := fit.may s p hp
  exact ⟨l,pmask.mpr ⟨hl,Bool.eq_false_iff.mpr (fun b=>no s (W.above s v l (fit.pool s l hl) b (eq.symm ▸ hp)))⟩,eq⟩

private theorem choose_fits {I : Input} {W : Realization I} {s v x} (fit : Fits W x)
    (has : v∈W.X s) : Fits W (choose I x s v) := by
  constructor
  · intro t p h
    by_cases st : t=s
    · subst t
      rcases List.mem_insert_iff.mp (by simpa [choose] using h : p∈(x.must s).insert v) with rfl|h
      · exact has
      · exact fit.must s p h
    · exact fit.must t p (by simpa [choose,st] using h)
  · intro t
    by_cases st : t=s
    · subst t; simpa only [choose,if_true] using ((fit.nodup s).insert (a:=v))
    · simpa [choose,st] using fit.nodup t
  · intro t p hp
    obtain ⟨l,hl,eq⟩ := fit.may t p hp
    have pl : l∈I.pool := fit.pool t l hl
    have inX : l.value∈W.X t := eq.symm ▸ hp
    have safe : l∈dropMask (I.clash.get v) (x.may t) :=
      pmask.mpr ⟨hl,Bool.eq_false_iff.mpr (fun b=>W.clash s t v l pl b has inX)⟩
    refine ⟨l,?_,eq⟩
    by_cases st : t=s
    · simpa [choose,st] using safe
    · have opp : t= !s := by cases s <;> cases t <;> simp_all
      have no : v∉W.X t := opp.symm ▸ (Finset.disjoint_left.mp (W.disjoint s) has)
      simpa only [choose,if_neg st] using pmask.mpr ⟨safe,Bool.eq_false_iff.mpr
        (fun b=>no (W.above t v l pl b inX))⟩
  · intro t l h
    by_cases st : t=s
    · exact fit.pool t l (pmask.mp (by simpa only [choose,if_pos st] using h :
        l∈dropMask (I.clash.get v) (x.may t))).1
    · exact fit.pool t l (pmask.mp (pmask.mp (by simpa only [choose,if_neg st] using h :
        l∈dropMask (I.above.get v) (dropMask (I.clash.get v) (x.may t)))).1).1

theorem verify_false {I : Input} (W : Realization I) (k : Trace) {x : State} (fit : Fits W x)
    (ok : verify I x k=true) : False := by
  induction k generalizing x with
  | collision s =>
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp ok
    obtain ⟨l,hl,eq⟩ := fit.may s p (fit.must s p hp)
    have y : (x.may s).any (fun v=>v.value==p)=true :=
      List.any_eq_true.mpr ⟨l,hl,by simp [eq]⟩
    simp [y] at h
  | tooLarge s =>
    have no := W.lower s (x.must s) (fit.nodup s) (fit.must s)
    exact Bool.false_ne_true (no.symm.trans ok)
  | tooSmall s => exact W.upper s (x.may s) (fit.may s) (of_decide_eq_true ok)
  | excludeOne s v k ih =>
    simp only [verify,Bool.and_eq_true] at ok
    obtain ⟨big,rest⟩ := ok
    apply ih _ rest
    apply ban_fits fit
    intro has
    apply Bool.false_ne_true
    symm
    refine big.symm.trans (W.lower s _ (fit.nodup s).insert ?_)
    intro p h
    rcases List.mem_insert_iff.mp h with rfl|hp
    · exact has
    · exact fit.must s p hp
  | split v a b c ia ib ic =>
    simp only [verify,Bool.and_eq_true] at ok
    obtain ⟨⟨ra,rb⟩,rc⟩ := ok
    by_cases h0 : v∈W.X false
    · exact ib (choose_fits fit h0) rb
    by_cases h1 : v∈W.X true
    · exact ic (choose_fits fit h1) rc
    exact ia (absent_fits fit (fun s=>by cases s <;> assumption)) ra

private theorem cluster_fits {I : Input} {W : Realization I} {s x} (vs : List Nat)
    (fit : Fits W x) (assigned : ∀p∈vs,p∈W.X s) : Fits W (cluster I s x vs) := by
  induction vs generalizing x with
  | nil => exact fit
  | cons p ps ih =>
    exact ih (choose_fits fit (assigned p List.mem_cons_self))
      (fun q h=>assigned q (List.mem_cons_of_mem p h))

theorem cover_false {I : Input} (W : Realization I) (k : Cover) {x gs}
    (fit : Fits W x) (assigned : ∀g∈gs,∃s,∀p∈g,p∈W.X s) (ok : cover I x gs k=true) : False := by
  induction k generalizing x gs with
  | close k => exact verify_false W k fit (by simpa [cover] using ok)
  | next l r il ir =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [cover,Bool.and_eq_true] at ok
      obtain ⟨hl,hr⟩ := ok
      obtain ⟨s,h⟩ := assigned g List.mem_cons_self
      have rest := fun k (hh : k∈gs) => assigned k (List.mem_cons_of_mem g hh)
      cases s
      · exact il (cluster_fits g fit h) rest hl
      · exact ir (cluster_fits g fit h) rest hr
end JointListKernel

/- Exact integer comparisons for the bounded ordinary-prime search. -/
namespace JointListArithmetic
open Finset JointClosedCut JointListKernel
open JointSearch (euler cutUpper)

private theorem one_factor (p : ℕ) :
    ((if p=0 then 1 else p+1 : ℕ):ℚ) = mass p * ((max 1 p : ℕ):ℚ) := by
  cases p with
  | zero => norm_num [mass]
  | succ k =>
    have nn : 0 < k+1 := Nat.succ_pos _
    have ne : ((k+1:ℕ):ℚ)≠0 := by exact_mod_cast nn.ne'
    rw [if_neg nn.ne',max_eq_right nn,mass,add_mul,one_mul,div_mul_cancel₀ _ ne]
    push_cast; ring

private theorem pair_spec (K : List ℕ) : 0 < (productPair K).2 ∧
    ((productPair K).1:ℚ) = (K.map mass).prod*((productPair K).2:ℚ) := by
  induction K with
  | nil => simp [productPair]
  | cons p ps ih =>
    rcases eq : productPair ps with ⟨n,d⟩
    simp only [eq] at ih
    simp only [productPair,eq,List.map_cons,List.prod_cons,Nat.cast_mul]
    constructor
    · exact Nat.mul_pos (by omega) ih.1
    · rw [one_factor,ih.2]
      ring

theorem highHit_false {h : ℕ} {K : List ℕ} (nd : K.Nodup)
    (lt : euler K.toFinset < (h:ℚ)/(windowscale:ℚ)) : highHit h K=false := by
  rcases eq : productPair K with ⟨n,d⟩
  have pp := pair_spec K
  simp only [eq] at pp
  have wpos : (0:ℚ) < windowscale := by norm_num [windowscale]
  have dd : (0:ℚ) < d := by exact_mod_cast pp.1
  have lw := (lt_div_iff₀ wpos).mp lt
  have mass_eq : (K.map mass).prod=euler K.toFinset :=
    (List.prod_toFinset mass nd).symm
  have num : (n:ℚ)*(windowscale:ℚ) < (h:ℚ)*d := by
    calc
      _ = (euler K.toFinset * (windowscale:ℚ))*d := by rw [pp.2,mass_eq]; ring
      _ < _ := mul_lt_mul_of_pos_right lw dd
  have lt' : n*windowscale < h*d := by exact_mod_cast num
  simp [highHit,eq,Nat.not_le.mpr lt']

private theorem bump_mono {x y : ℕ} (le : x ≤ y) (a b : ℕ) :
    JointSearch.bump x a b ≤ JointSearch.bump y a b :=
  Nat.succ_le_succ (Nat.div_le_div_right (Nat.mul_le_mul_right a le))

private theorem bump_ge (x : ℕ) {a b : ℕ} (pos : 0 < b) (h : b ≤ a) :
    x ≤ JointSearch.bump x a b :=
  (Nat.le_div_iff_mul_le pos).mpr (Nat.mul_le_mul_left x h) |>.trans (Nat.le_succ _)

private theorem rounded_sub {xs ys : List ℕ} (h : xs.Sublist ys) (T base : ℕ) (hT : 2 ≤ T) :
    JointSearch.rounded T base xs ≤ JointSearch.rounded T base ys := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    exact ih.trans ((bump_ge _ (by omega : 0 < max 1 a) (Nat.le_succ _)).trans
      (bump_ge _ (by omega : 0 < T-1) (by omega : T-1 ≤ T+1)))
  | cons_cons a _ ih =>
    exact bump_mono (bump_mono ih (max 1 a+1) (max 1 a)) (T+1) (T-1)

private theorem same_round (T n : ℕ) (U : List Label) :
    JointSearch.rounded T n (U.map Label.value)=upperN T n U := by
  induction U with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,JointSearch.rounded,upperN,ih]; rfl

theorem cutUpper_le_upperN (T n d : ℕ) (hT : 2 ≤ T) (den : 0 < d) (U : List Label) :
    cutUpper T ((n:ℚ)/d) (U.map Label.value).toFinset ≤
      (upperN T (bump scale n d) U : ℚ)/(scale:ℚ) := by
  let ps := U.map Label.value
  have eq : ps.dedup.toFinset=ps.toFinset := by ext p; simp
  have left := JointSearch.fast_list_bound T n d hT den ps.dedup (List.nodup_dedup _)
  rw [eq] at left
  have middle := rounded_sub ps.dedup_sublist T (bump scale n d) hT
  have upper : JointSearch.rounded T (bump scale n d) ps.dedup ≤ upperN T (bump scale n d) U :=
    middle.trans_eq (same_round _ _ U)
  apply left.trans
  exact div_le_div_of_nonneg_right (by exact_mod_cast upper) (by positivity)

end JointListArithmetic

/- Transfer the integer certificate to a closed pair of sides in the
unitary Euler balance. The prime mask hypotheses are only needed for
labels in the finite inventory. -/
namespace JointSearch.ListEuler
open Finset JointListKernel

theorem reject {I : Input} {a e : ℕ} {P : Finset ℕ} {F : Bool→Finset ℕ}
    (pp : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (sub : ∀s,F s⊆P) (dis : ∀s,Disjoint (F s) (F (!s)))
    (closed : ∀s p,p∈F s → ∀q∈P,q∣p+1 → q∈F s)
    (ht : 2 ≤ I.cutoff) (den : 0 < I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀x∈L,I.cutoff < x) →
      (∀x∈L,∃k j:ℕ,1 ≤ k ∧ x+1=2^k*257^j) → (∏x∈L,JointClosedCut.B x) ≤ (I.capN:ℚ)/I.capD)
    (window : ∀s,(I.low s:ℚ)/windowscale < euler (F s) ∧ euler (F s) < (I.high s:ℚ)/windowscale)
    (groups : List (List ℕ)) (tree : Cover) (ok : JointListKernel.cover I (empty I.pool) groups tree=true)
    (assigned : ∀g∈groups,∃s,∀p∈g,p∈(F s).filter (·≤I.cutoff))
    (inventory : ∀p∈P,p ≤ I.cutoff → ∃l∈I.pool,l.value=p)
    (above : ∀s v l,l∈I.pool → (I.above.get v).testBit l.index=true →
      l.value∈(F s).filter (·≤I.cutoff) → v∈(F s).filter (·≤I.cutoff))
    (clash : ∀s t v l,l∈I.pool → (I.clash.get v).testBit l.index=true →
      v∈(F s).filter (·≤I.cutoff) → l.value∉(F t).filter (·≤I.cutoff))
    (high : ∀ {h : ℕ} {K : List ℕ},K.Nodup → euler K.toFinset < (h:ℚ)/windowscale → highHit h K=false)
    (rounding : ∀U : List Label, cutUpper I.cutoff ((I.capN:ℚ)/I.capD) (U.map Label.value).toFinset ≤
      (upperN I.cutoff (JointListKernel.bump JointListKernel.scale I.capN I.capD) U:ℚ)/JointListKernel.scale) : False := by
  let X := fun s=>(F s).filter (·≤I.cutoff)
  have upper (s : Bool) (U : List Label) (contains : ∀p∈X s,∃l∈U,l.value=p) :
      euler (F s) ≤ (upperN I.cutoff (JointListKernel.bump JointListKernel.scale I.capN I.capD) U:ℚ)/JointListKernel.scale := by
    have incl : X s ⊆ (U.map Label.value).toFinset := by
      intro p hp
      obtain ⟨l,hl,eq⟩ := contains p hp
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,hl,eq⟩)
    have cut := JointClosedCut.side_cut (a:=a) (e:=e) ht smooth pp bal (sub s) (closed s)
    exact cut.trans ((JointSearch.upper_mono ht (by positivity) incl).trans (rounding U))
  let W : Realization I :=
    { X := X
      disjoint := fun s=>Disjoint.mono (filter_subset _ _) (filter_subset _ _) (dis s)
      above := above
      clash := clash
      lower := fun s K nd contained=>high nd ((JointSearch.euler_mono (show K.toFinset⊆F s from
        fun p hp=>(mem_filter.mp (contained p (List.mem_toFinset.mp hp))).1)).trans_lt (window s).2)
      upper := by
        intro s U contained le
        have near := (window s).1.trans_le (upper s U contained)
        have sc : (0:ℚ) < JointListKernel.scale := by norm_num [JointListKernel.scale]
        have ws : (0:ℚ) < windowscale := by norm_num [windowscale]
        have neg := (div_lt_div_iff₀ ws sc).mp near
        exact (not_le_of_gt neg) (by exact_mod_cast le) }
  apply cover_false W tree _ assigned ok
  constructor
  · simp [empty]
  · simp [empty]
  · intro s p hp
    obtain ⟨pf,b⟩ := mem_filter.mp (show p∈X s from hp)
    exact inventory p (sub s pf) b
  · simp [empty]

end JointSearch.ListEuler

set_option maxRecDepth 90000 in
set_option maxHeartbeats 0 in
section
namespace JointListKernel



namespace Case1783
private abbrev n := MaskMap.node
private abbrev m0 := MaskMap.nil
def groups : List (List Nat) := [[3, 5, 19], [7, 223, 1783], [31, 991], [4111]]

def pool100000000 : List Label := (JointSearch.Arm1783.cutPool 100000000).zipIdx.map (fun x=>⟨x.2,x.1⟩)

def above100000000 : MaskMap := (n (n (n (n (n m0 3 28485843242886657032203 m0) 5 28485843242886657032202 m0) 7 14411518807586111652 (n (n m0 19 28485843242886657032200 m0) 31 886633792843397792336 m0)) 223 14411518807586111648 (n (n (n m0 991 886633792843397792320 m0) 1783 14411518807586111616 m0) 4111 7747971244120514791680 (n (n m0 7927 1152921504606847488 m0) 8191 9463181979216157611008 m0))) 8221 7747673892195898755072 (n (n (n (n m0 16381 18446744075991257088 m0) 16447 2305843077933178880 m0) 19531 18889484087301773475840 (n (n m0 32887 35184372121600 m0) 37657 65536 m0)) 131071 1217485111063853793280 (n (n (n m0 156217 70368744439808 m0) 228223 4611686018427912192 m0) 263167 4194304 (n (n m0 524287 72057594608353280 m0) 528391 67108864 m0))))

def clash100000000 : MaskMap := (n (n (n (n m0 3 0 m0) 5 0 (n m0 7 0 m0)) 19 0 (n (n m0 31 0 m0) 223 0 (n m0 991 0 m0))) 1783 0 (n (n (n m0 4111 0 m0) 7927 885480871338790944768 (n m0 8191 0 m0)) 16381 9444735235140166352896 (n (n m0 16447 0 m0) 19531 9596377170533148852224 m0)))

def pool10000000000000 : List Label := (JointSearch.Arm1783.cutPool 10000000000000).zipIdx.map (fun x=>⟨x.2,x.1⟩)

def above10000000000000 : MaskMap := (n (n (n (n (n (n m0 3 18927296337759486213004022168137245750879835785104411421414541611730931722082525465447027077431540847835353402323926594818230572695710576157829045440213058604616395795171884843089704928868020559596056131223609011099195042840060450447395802650510387782373463357185773470579409325530627604690272746847162519884416298657965662680526801577555087130390482627328679295208974008331 m0) 5 18927296337759486213004022168137245750879835785104411421414541611730931722082525465447027077431540847835353402323926594818230572695710576157829045440213058604616395795171884843089704928868020559596056131223609011099195042840060450447395802650510387782373463357185773470579409325530627604690272746847162519884416298657965662680526801577555087130390482627328679295208974008330 (n m0 7 4728357556570752018153541527989079976639280281149344604362790182051024599834417184834103478263817645759944971144690778254298745695208482880508527069738225785458922173243295652638548926906777731325016082630539716761621490744008272786412237870726011414748889901781957000495226280779335564711666567241262741442338053722107453297888586276300805030957000532454777084093743497380 m0)) 19 18927296337759486213004022168137245750879835785104411421414541611730931722082525465447027077431540847835353402323926594818230572695710576157829045440213058604616395795171884843089704928868020559596056131223609011099195042840060450447395802650510387782373463357185773470579409325530627604690272746847162519884416298657965662680526801577555087130390482627328679295208974008328 (n (n m0 31 14198938794414443318357304074156002539554320985499151513614681337773337037271917462279200048233566199014169239996745542848717944568136368319685561519491190876617624868390034971604639234186559771478340141816361125396888989178296765777375665431977142386821457309556769871996851876557607926433461329032410717354005945572886955466076678165626313439833272481195824995638335046224 m0) 223 4728357556570752018153541527989079976639280281149344604362790182051024599834417184834103478263817645759944971144690778254298745695208482880508527069738225785458922173243295652638548926906777731325016082630539716761621490744008272786412237870726011414748889901781957000495226280779335564711666567241262741442338053722107453297888586276300805030957000532454777084093743497376 (n m0 991 14198938794414443318357304074156002539554320985499151513614681337773337037271917462279200048233566199014169239996745542848717944568136368319685561519491190876617624868390034971604639234186559771478340141816361125396888989178296765777375665431977142386821457309556769871996851876557607926433461329032410717354005945572886955466076678165626313439833272481195824995638335046208 m0))) 1783 4728357556570752018153541527989079976639280281149344604362790182051024599834417184834103478263817645759944971144690778254298745695208482880508527069738225785458922173243295652638548926906777731325016082630539716761621490744008272786412237870726011414748889901781957000495226280779335564711666567241262741442338053722107453297888586276300805030957000532454777084093743497344 (n (n (n m0 4111 11372402620304706288913164446703128341846418542581367842362776147147114995010021077322735006912303136924344454928211383818743346758182902141403915380963232878123714115907935328032702035085328858554066042178689255083451721096543670101746417027183702026393128815279804046058612696224684548057367724571066612719176181151382668948353602122732253452183400597498309631305052358912 m0) 7927 4409545630695748750874931682589883016901113030985393822822808724009277925853205544908162576236598451766102079809852602216134893207221727211058482275057151736828806892949783943273774424170381257436408922510455572541301591587778073231911041771262041140185540390032335252941241425991097843524706975401799358831960171206563066361566424020089217294450686321338339033600 (n m0 8191 4766649812938214017015507529520066390309409147082630694719077632895568088607385121469820956553695298254498375212940159902396309299975290674533412937939321394707277001351935227630383999820644049745886938391411584771219989239505266797759107255458739700397783933851560079870642151184792804409502104228044654663648948855695636672799543820959372459390977912178605791516824576 m0)) 8221 611041451507221385456970014311266778359317639732841380530118496373344789222055865661460722774062527885708903736395198843816863698714948251673061014378472011784250341339991857574201502931300456477591275421827446115584690344182976479789069963303052598623904146545019852822237118387155235629536167186266398882436796317765531194714138670066638660367535609870016551900827092992 (n (n m0 16381 144439076937021960562647072908724706734886828886749409177974463769261831575251262625532616939740941606218821595446218328750657034803216367437058850949344131688703512885342247943355799991527026337562125492052842399564092242978054642148586657048146736719305874248940192674773304669547167970624837614490197101351029779759762057343035769846421185128621027215384867919368192 m0) 16447 147932695181512345867666378169089327259409646830380905489201422626142017296242423818809890704816237911296231826929991762831134186741312256881424221773468359043483134040643824991632462688114169674648239666951608644363169082621900066904636654917932180153870388637399163558573150816941898137479129952381700142366081688962620327182377744685361480189508642324566512178160476160 m0))) 19531 8815861481669575652942535745570750103351229595370746862175495984284240821619850285708517459208172312727019568105234607654355684287001107886667296702010471817364876449833190619711950735526575931179408854033580491527324831633448498742469613497112574385106784100649543352453321287579234264096547286966042454114691593768251305171397112382111086577547354713782866690048 (n (n (n (n m0 32887 9466040610833283987081176864894381625609584289939561822702125079337712385439640197431527180740232330718651530490021899537376068799294352523025674212291646674152794054070735275963488414967903665117683342611516431205824352106245322603306543290354723846333238011250672870066568244418347746477842644405670874517869305597918948266215069916383214580644942340721542588745402843136 m0) 131071 4732979593815704092085332137967170253909630085446141137237561631906034555641896152455737934554427023346474912557564525318949563826029328003115493451118925219902072605758088872551698257996880815965759908498205306396591859697943912682331478131467891207620428924393072082939019438422914328267427547045076262497050715013200363677741771981959912908003237410681276732308025638912 (n m0 228223 212614317688685122126033185712105527985877734252953621238728915603244962892856421147591848248924650542221839320984807669819409698444621509014289052238953558924351485689937965434809720351918656849541811509423573752786564173981636439687141551457814322527215311978460358767781110655019487980974308141350365626518076647560794214771530780524126991095295998038799067923245170688 m0)) 262111 4622050384501541335638536875443228662795328480074391011032784240028044846493102562018371686905970452682639834587365343431929899260213556726122933142261932683126842334055393009431589728492767115291148318917530448863040129039040125955802359896709770751330326958011183352592019270465593528489203523626072597462061757951433573351730650324403680922666708892353551265199816704 (n (n m0 263167 295883444145356465639405062017647844760721525847820908306292981858220736313833305319038038849889275736585627941212907684238891300341669419278804896439773116592174084433233953340823167348428426531250212399166853240448035251137766401130609532338776042287577098591082948506396847901786677284549709902469907145227252778259858603249954629458454968647026662392001267235660234752 m0) 524221 92041888515665660547603098982529244690833511498704335954081423150023957721200977767074220138105318214728610416505987621008364332462579796155001146004757068342946197978102920074280577327658010604220119786075414353406423415855055840360576144490063250249582156858298889108655611512618818137843156281142902425387008 m0)) 524287 9245511444722504308674026780963522424207052935338551518754321365063904771450102224288330138834803242438943440891408579889612612000681330315462198409614713271021496326167450799434759970762465806766964940139888133239466349604939843271749695774839953087965259787781845595141316131263334910680644563214866038014066858080518436493496966548123467415878165396842211019180736512 (n (n (n m0 528391 2312153622541442887764263235938989208350143469192402172098253296252907207761176604933455246788490078038416519322832125039189869988144776503481905262271075274865262841537647298285298719649518263671621927164023046120872535991917172223505508139775175174761453202811908653364363131902514977849704179291817816413674485609759936870654028306622248672531219359826679546377142272 m0) 622477 269038741506034290552355283607962802274012370628942096160893842020010639741360752021130129194159716114620950916904669533144735581648464477096540728010195631402215096074787758301885335277406353266933296757312658906398767657318758686885106266883786233856376548718530335733988949200501706487606893352210474544225833433149801828146792136615226362010242381456080896 (n m0 1048447 563972461884014334407344058012362908978492344664709019031570190747469756150663068892835648189223500820305584914841903096248281845209773847514603176306166476354625296329783156443447067157411951952545453120979379290448734624533979779869866870093638408094775248389490158216820116306063098109897308458902464745366274679788562687829489866514127569424610814605790281728 m0)) 1048573 282107701932794891140092619823514630174188202497593409495567365540906075226027837688797688757409624174598848332954853399106291261720074865458976084245116062025427525892414384013284959327241781721807710663528356996217553665412623641109738032049578042484556019687047569678775398542801312080023191693530412353101306355083105031060132633404309312309495007415117130235904 (n (n m0 1244953 13795219435657825031769121388526278507434672159072981221818286768919855854468881126877264284425609099831242623614683665117723154263668166105993145575779361975176832088554161238003087947082090539395629595270878590355225189403796821699230673604772175050462323255459259841746590716234013287397325397845048419718132778768696718422704128 m0) 2029567 1581273636020569266319718738366084619060338376534616274525322741526335309169984646760916604775448560280357530650599438836937453295712300466893047633817268006961017599846087331839230409672645237986815878702757418410808261316845113567439160384996358885274099951368367923729636961524394607871557580035710258224722640273145856 m0)))) 2096893 8609239730197370136319301620540207160342871062777201373981639610357227056118734487885256762058369486707335290724040356972665843664776601539589297328300944596971862163153057558203253950565729669559510264892729266543991344117271916777362416723423352441931956057677538870881811209293070531225714229498683269067242896680331700472126325907192799848430082235503214592 (n (n (n (n (n m0 2113567 14584619401180045478828524799761995014159642050797232692358487677327052608278648274124432705185010395604111849600364627848188529860303747936934957192531160721759124253273113223911218782016528730787430519565263210813203036940768120162795315746926779893359704153750185921313019583602740970063046292944308885452084616583160373182090176783974400 m0) 2499967 122344655043111265052981834452120139255683860088617249551377070224327680995819786379164606548674668862975984625541886336667844280090006348459938986766978848735487540177951551109340960333846536855663082956594956202878878206312970777099445166268280952325616535271786160854072140948175736343961215969890441589703115070905991890711103867602473217687552 (n m0 2509861 2366489796864789032480357565728828840233056568802089241264293763864980537644884517312813083465109386816789620345886115417170372025739473324843791780476526418938108104351790119414133536405980606797112024887343729659738871398534560928322199127081837627935333704055539556047891851261641952596724136954115633715566566540608351671830458153851694177782818495511308034710972661760 m0)) 4074991 8423881493688478533810200460505487444950630183199410207275141344690570548948076145106794991818290805759942586963801058808090670921053052736185449730822173064875320120603226227265248708880443414468233903014719219842740270236633774028750558406650701793072586172791650395295990412370857076659939818289910049877384994515514465350865301552258814690290000818339840 (n (n m0 4194271 68907547668231255891445423631273144737998566022313214159611888463961393499493753972041091536056494466330212555475478952932917600289635697977000950907217228818848755958231295562711351128518568962394810763425351780392834145403262599863316724790890677861789204353334466847989541030170453842117043648239317896275504424292741399022988317672001984571335020514579054592 m0) 4998823 30586163746423534736016196859602863404567906871720399525097698785750281887983046165346178550748888349308559845075159113538344205431636575084032930747938624726179045806488789051343802400592283729359898098850049682136394249717796231456318657874160801834751372624597779590127389203955668550339306703217293039648802672714884295919118686365746338988032 m0)) 4999933 122344654985695008255123379045354991123185777417619904336453440540476947144715064530415310406098800232690351878910910788129197211504023953582028798957350944401990520701008841008918750594513284343687414551665141934124295129550265424814660195070632909871066697398154522807430242539147788020702553104847488604921439503872122303172567688275993416433664 (n (n (n m0 16777183 137747835659103984283550773191876047747883579324573427313663310962996762376792192178475538957333322772997354637045360708314092436230057094239021557269252881798951121950152291531335493694640244530070699832057839044084933880817448916423388459697305946518607019340086568339712772208498512727017856286376161171136228635725919899453242522955811344918233545021094625280 m0) 16842751 2256860539307393105011327329377011038103787896235450685421418815999277883882438081974368784112381350304799488466416756995192793238688140489907745797985947560683096239755344582559742090016980840604738455035964769100882750079658994870947169416073694615533783726260918926703844266752235184972132997115440093786593000934287110524567243173499717005780055593021862947323904 (n m0 29326783 5954262829429611647380060634218533145425030026750509549825967711687797048224955787888157087447151129073766576998532529640738828578466037760 m0)) 33548287 193025830564743002686170353986874581026215923202230274047089051113702917651289306389647498067886796380345018449878165228607615240962827431309095044955882580003167495144942345826022884151450064627045177689572360896231584760206875976518575390832038487278064128581253530661673262882919794048198011829794946784341142798336 (n (n m0 33554167 68907547668231255891445423631273144737998566022313214159436332493759995461629564012002823860930973845827683619329087643050391260525456817945702183602582972766804382705057308654911145104893381517404820209750000043655003282054875766535476413171154962775574368290389986685548878017138446933068598276089183606566099193471901032747605787436887358025492683698378637312 m0) 67108351 1158154983371604642977687912286285249993648432335715173755462461285727537314807796167283940717620698029389479310698517058431696883485422145329501170534490513792543607962639845722587251755523609609366570934768618507453299251119745299731542131429598641707498770457743259123364772504444261975433812982373231410219279450112 m0))) 80311471 38067632857031246407630399952637454339360261162480498151827759644756725522781787432770508121782225488247429820805186274504494617540325302757321485334059624005892323886645601096817772027730117914429680697941642594245459374658236893109642652334929522645562952925666680758979269920437567488 (n (n (n (n m0 134742007 148701690847778306279806249814990056013126020165939445905577185931594065716040437354516831449615635058979872379019297305045683470244217781744951833412840480627329581831897836610955648184947701242485120473841664577951889464640476646599841421395465714730088744859285587776934977350926336 m0) 234600007 377003575316277553052632783947358479815640765734281611362288441560101396530857955835685848633641608981764089064654166450329125945107341151452940196685316152395575466226484249634363803584145524956463527047850511975147156347331276602274174569134884764451491841632427357521159100947888442406466923907379358564572200960 (n m0 269484013 51146728248377216718956089012931236753385031969422887335676427626502090568823039920051095192592252455482604439493126109519329118539280611526983024640 m0)) 1082142703 21267647932558653966460912964485513216 (n (n m0 2086395391 8407460672063354793978211765650700919716760129613618125846307039258174165645383603221427996697288170549985800308574994037394984028719073489056757942354810734918886783904259815253574039726529484920848922147988016915715236288606865213397082834051793432155850452563904149323231328545757832956775519341181377522806635602854147489801116175874758744874313603612672 m0) 2147477503 240240538521750407359077046256296219561976306993584113173692780504404210003815414654317126354570604187153728613910574803813846101321671784376366749012477108464934760902378358151078063576886452979551175590943117636252182904708928589687739879687560688922787840 m0)) 2147483647 22300745198530623141535718272648361505980416 (n (n (n m0 2164293631 297403381695556612559616435730963252384926211450204754968415675283001914314191112491549447057807972629713700434559842956929826401290072149987690080164518131733359119065413461011847135634358320403737499809817606489396690458252037858970685307481455284193020408260059932920311951455682560 m0) 4310955007 17822033662586700072817076584766762987864173856439687228824970773044043621908896041038721919208482030385321521771853153557377753640625083365222722183679003863383778987311298772093957771886592 (n m0 4311744511 2203965370417376079112624345094737341898230367417432309981854312499294808478943439282878020766213910180655477636091083236938870693224532611198926064989275820116416444371966975329508327448167638396640462379743138271004697567090385246657673841877650257676898637449902139801448014307600360125734434094665668010623921539528098825956540323468454428525980848034154545152 m0)) 4328587261 297403381695556612559612499629980112026252040331878891811154371863188131432080874709033662899231270117960004102761649672150824074600461839130104394109994077462843896672597640589250588726009529064607033143613299809126756040699475717638624105758252262996235198121888473664943908475371520 (n (n m0 5138790043 50216813883093446110686315385661331328818843555712276103168 m0) 7507656703 1606938044258990275541962092341162602522202993782792835301376 m0)))))

def clash10000000000000 : MaskMap := (n (n (n (n (n (n m0 3 0 m0) 5 0 m0) 7 0 (n (n m0 19 0 m0) 31 0 m0)) 223 0 (n (n (n m0 991 0 m0) 1783 0 m0) 4111 0 (n m0 8191 0 m0))) 8221 10761659197810734616818835360876059533522026704132778397429778429676704131427323634802031484874907066766200818116334543864897241393008393585403258098443669505990060820611436724357349815468751833246172950680025010742806468807990624899946934106393840714467042937309439998944810338283863835522507683322105727767197104751719364497816188639959701126401392010281712357843134611456 (n (n (n (n m0 16381 4622210736001192184740529402890559120988747888217484756440276740663872854408623735736381963659263381247485462600750525593803278635014964360939062768198496509882231410586347661361940655502955053031568274784030148262886032049364913495310642063016577958014323574689630998830132040620572927051689115943260560716409134839909182550436759947586392952564098979535605023009406976 m0) 16447 0 m0) 19531 18927296328943624731334517362308122892972888900270170184901334542755221539657542628465139787166793247609050249665774308441904712343338978567525325959699065673396567576116440574227585700611228349039188250581152690095472114648032950339466850556138420367761795553551469702360904542443652111280529978126410717727528208026516846528619621363221568329681255611829038032675664101376 (n (n m0 32887 1906371072177025458082424892920053745798522760282260054029384723741712722092172180522424866710318210969500651573735747886576389008834392451466676460850704045916704678509434864268394024255770521018023390785452230243843711581853792436980697226576697313183435183385270730148601026257327069878850824133021545890184752950884276243115223886470937971094408287399162277596500330496 m0) 131071 0 m0)) 262111 144599428436672681376970654076837727514080667008239683686293392867523242114282559451449269647724845571858540625578570343436428063776564344933370899105713745872448661950066709926751254201482472306655177510729922432003675359282272813252634580770305672111314504043643770083124497716430305840165745275316098920851824711304827331813323707094927682125783668451150659617558528 (n (n (n m0 263167 0 m0) 524221 4622050384501541335638536875443228662795328480074391011032692198139529180832554958919389157661279619171141130251411262008779875302492355748355858922123827364912113723638887021810581364160304535494993317771525691794697182841062023035728079319382112740726106838225107938238612847049738472648842947481582534211812175794575274462621994712891062104528865736072408362773381120 m0) 524287 0 (n m0 528391 0 m0)))) 622477 18927440776835885157481572753506456212884570994733423455878736776644958473226479327979871236140925183115782597402986284773380475050062731867709511115481621847796062423894266482705508346429484370475894654515277000187611032086197303538329296601353970516217681198674798062289887146107710110518242913422985890933419426157606334214385911171403918442362129373502070785990356975616 (n (n (n (n (n m0 1048447 4766649248965752133001173122176008377946500375850193416696131794280612381308951389552761422199576306497988174996022962687728430419126355736375048494903878148956197909890785980899747876897463305961070612015906517287682736257016789985633205410240502697572227176934927230898205022894252081033489341408649856261499688801081329999468764268296409494774867150369356805556932608 m0) 1048573 9245229337020571513782886688343698909576878747136053925344825797698363865374876196450641341146045832814768842043075625036213505709419610240596739433530468154959470898641558385050746685803138564985243132429224604882470132051274430648108586036807903509922775231762158547571637355864792109368564540023172507601713756774163353388465906415490063106565855901834795902016946176 m0) 2096893 555363222153816964271024756391822701818149473601931817657588551137112529094544334404950391427165131333598249624117862739275616001544997245975013878977865531757653434166630098885243813206846222282985942856086650023904743280416707863092504453370215055652843292331812619345938305096770027578671594229403781476299031783108230987357363540606934769576180732370018631680 (n (n m0 2113567 0 m0) 2499967 8815861481669575530597880702459485050369395143250607606491635895666991270242780061380836463388385933562413019430565744678371058745114771218823016612004123357425889682854341884224410557575024821838448520187043635864241875038492295863591407184141797285661617832368591026836786015793073410024406338790306110153475623877809715468282041476119195866443487111309648986112 m0)) 2509861 16560806540894697180523664602408416910646779216302322180150247847865951184437640948134213993966431461018563781978040479401060200669971102832985253659736532185678287690820094723675571392462039952798944106336265281439456171441525889519073603705138231228339852290461190583617816610345781602884257258939651432693769577106579557138402086282645012360124993096358624181554472370176 (n (n (n m0 4074991 14198938794414434894475810385677468729353860480011706563032754596003613288921309768053912985573823110233165790405705242284006547621040633285825275067695725734536168125475869831873630424723027815163386612044178135942945692277187508528203670998204635291789520944453032489975604693881385747795155519153795475983829504819941442164519742481421617579861829592013530330996586643968 m0) 4194271 4732979593746796544417100882075724830278356940708142571215248417746422667177934758956244180582385931810418418091234312763474084873096410402825857753141924268994865897211043213340481444413935225094572440215416141980885504479357216001236809693248801815902093423433736844523397328010350826101757460810685474478352700878624769700791287472133307917847004071544484298296918016000 m0) 4998823 18927377761133614070163768617185493739207137572279724816582937083193613980828470722141458816037079322301665867440695208174652467065502949631336379420014708480780570198842052723819044997070736598621828884666524584141011581717904956053608138498838948051168025331358467011001978825316050610352232649722636583057543486011398963009187483839715627634558310772507432146679407919104 (n m0 4999933 57416256797858455406765148132498082670997345214923629683850733851104721848749296142575868630285632746630975548538647068585982394877910187809627904333497019476942710100422209739333252511975668404929814268754583076762705352284784971197648042454549837873631638046641898409027948323258662865042952984781675567033869587538536179326342362300416 m0))) 16777183 9245511306974668649570042497412749232331005187454972194180894051400593808453339847496137960359264285105620667894053942844251903686588894085405104170593156001768614527216328849282468439426972112126720410069188301181627305520005962454300779351451493390659313269174826255054747791550562702182131836197009751637905686944289800767577067094880944460066820478608665998052556800 (n (n (n (n m0 16842751 0 m0) 67108351 4732979593815704092085332137967170253909630085446141136079406648534429912664208240169452684560778591010759738802102064033222026511221531835831552733498227190512593295059571814120001374511458670636258737963714792604048251735304066959744226375944281598253857989624453575485720187303169028535885415615477620789551944555457104554376999477515650932569424428308045322088746057728 m0) 134742007 2256860539307393105011327329377011038103787896235450685421418815999277883882438081825667093264603044024993238651426700982066773072748694584330559866391881844642658885238513132944107031037108461585441149990281298856664968334707161458106688788744112783635947115305270741756143024267114711130468419163550629146116354334445689129101528443410972146494467671971697520541696 (n m0 1082142703 295883444145356465639405062017647844760721525847820908306292981858220736313833305319038038849889275736585627941212907684238891300341669419278804896439773116592174084433233953340823167348428426531250212399166853240448035251137766401130609532338776042287577098591082948506396847901786677284549709902469907145227252778259858603249954629437187320714468008425540354271170527232 m0)) 2147477503 282107701932794891140092619823514630174188202497593409495567365540906075226027837688797688757409624174598848092714314877355883902643028609162756522268809068441314352199633879609074955511827127404681356092924169842488939754837819827263636710377793666117807007209939104744014496164443161001959614807077432801925715411965468778877227924475719624569615319854427670577152 (n (n (n m0 2147483647 0 m0) 2164293631 0 m0) 4310955007 144439076937021960562647072908724706734886828886749409177974463769261831575251262625532616939740941606218821595446218328750657034803216367437058850949344131688703512885342247943337977957864439637489308415468075636576228069121614954919761686275102693097396978207901470755564822639161846448852984460932819347710404696394539335159356765983037406141309728443290910147477504 (n m0 4311744511 0 m0)))))

def input364 : Input := ⟨pool100000000,above100000000,clash100000000,100000000,99999999,99999978,(fun s=>if s then 153341621603274393072387941864 else 81870814585373491470422059802),(fun s=>if s then 153341621605580236081601635817 else 81870814587679334479635753755)⟩

def trace364 : Cover := (.next (.close (.tooLarge false)) (.next (.close (.tooLarge false)) (.next (.next (.close (.tooLarge false)) (.close (.excludeOne false 7927 (.excludeOne false 8191 (.excludeOne false 16447 (.tooSmall false)))))) (.close (.tooLarge true)))))
theorem accepted364 : cover input364 (empty (pool100000000)) groups trace364=true := by decide +kernel

def input320 : Input := ⟨pool100000000,above100000000,clash100000000,100000000,99999999,99999978,(fun s=>if s then 91018360601107564769067677045 else 137930450379443931806157955261),(fun s=>if s then 91018360603413407778281370998 else 137930450381749774815371649214)⟩

def trace320 : Cover := (.next (.next (.close (.tooLarge false)) (.next (.next (.close (.excludeOne false 7927 (.excludeOne false 8191 (.excludeOne false 8221 (.split 8191 (.tooSmall true) (.collision false) (.excludeOne true 16381 (.excludeOne true 16447 (.tooSmall true)))))))) (.close (.tooLarge true))) (.close (.tooLarge true)))) (.close (.tooLarge true)))
theorem accepted320 : cover input320 (empty (pool100000000)) groups trace320=true := by decide +kernel

def input44 : Input := ⟨pool100000000,above100000000,clash100000000,100000000,99999999,99999978,(fun s=>if s then 133478287635404101028885901555 else 94054274241237174192284738774),(fun s=>if s then 133478287637709944038099595508 else 94054274243543017201498432727)⟩

def trace44 : Cover := (.next (.close (.tooLarge false)) (.next (.next (.next (.close (.tooLarge false)) (.close (.excludeOne true 8191 (.excludeOne true 8221 (.split 7927 (.split 8191 (.tooSmall false) (.split 16381 (.tooSmall false) (.excludeOne false 16447 (.tooSmall false)) (.collision true)) (.collision true)) (.excludeOne false 8191 (.tooSmall false)) (.collision true)))))) (.close (.tooLarge true))) (.close (.tooLarge true))))
theorem accepted44 : cover input44 (empty (pool100000000)) groups trace44=true := by decide +kernel

def input889 : Input := ⟨pool100000000,above100000000,clash100000000,100000000,99999999,99999978,(fun s=>if s then 158431698594423793028413519729 else 79240477643538977170989811962),(fun s=>if s then 158431698596729636037627213682 else 79240477645844820180203505915)⟩

def trace889 : Cover := (.next (.close (.tooLarge false)) (.next (.close (.tooLarge false)) (.next (.close (.tooLarge false)) (.next (.close (.tooLarge false)) (.close (.split 7927 (.split 8191 (.tooSmall false) (.excludeOne false 16381 (.excludeOne false 16447 (.tooSmall false))) (.excludeOne true 8221 (.excludeOne true 16381 (.excludeOne true 16447 (.excludeOne true 19531 (.excludeOne true 32887 (.excludeOne true 37657 (.excludeOne true 131071 (.excludeOne true 156217 (.tooSmall false)))))))))) (.collision false) (.excludeOne true 8191 (.excludeOne true 8221 (.excludeOne true 16447 (.excludeOne true 19531 (.excludeOne true 32887 (.excludeOne true 131071 (.excludeOne true 156217 (.excludeOne true 228223 (.excludeOne true 263167 (.excludeOne true 524287 (.excludeOne true 528391 (.split 8191 (.tooSmall false) (.excludeOne false 16381 (.excludeOne false 16447 (.tooSmall false))) (.collision true)))))))))))))))))))
theorem accepted889 : cover input889 (empty (pool100000000)) groups trace889=true := by decide +kernel

def input933 : Input := ⟨pool100000000,above100000000,clash100000000,100000000,99999999,99999978,(fun s=>if s then 133457543155179456303005751772 else 94068893924665476504685914621),(fun s=>if s then 133457543157485299312219445725 else 94068893926971319513899608574)⟩

def trace933 : Cover := (.next (.close (.tooLarge false)) (.next (.next (.next (.close (.split 7927 (.split 8191 (.tooSmall true) (.excludeOne false 8221 (.excludeOne false 16381 (.excludeOne false 16447 (.excludeOne false 32887 (.excludeOne false 131071 (.tooSmall true)))))) (.excludeOne true 16381 (.excludeOne true 16447 (.excludeOne true 19531 (.tooSmall true))))) (.excludeOne false 8191 (.excludeOne false 8221 (.excludeOne false 16447 (.excludeOne false 32887 (.excludeOne false 131071 (.excludeOne false 228223 (.excludeOne false 263167 (.split 8191 (.tooSmall true) (.collision false) (.excludeOne true 16381 (.excludeOne true 16447 (.excludeOne true 19531 (.tooSmall true)))))))))))) (.collision true))) (.close (.tooLarge true))) (.close (.tooLarge true))) (.close (.tooLarge true))))
theorem accepted933 : cover input933 (empty (pool100000000)) groups trace933=true := by decide +kernel

def input569 : Input := ⟨pool100000000,above100000000,clash100000000,100000000,99999999,99999978,(fun s=>if s then 137909013967942403218601035840 else 91032508385765801871960524992),(fun s=>if s then 137909013970248246227814729793 else 91032508388071644881174218945)⟩

def trace569 : Cover := (.next (.close (.tooLarge false)) (.next (.next (.close (.tooLarge false)) (.next (.close (.excludeOne false 8191 (.excludeOne false 8221 (.split 7927 (.split 8191 (.tooSmall true) (.collision false) (.split 16381 (.split 16447 (.tooSmall false) (.excludeOne false 32887 (.split 19531 (.tooSmall true) (.collision false) (.tooSmall true))) (.excludeOne true 19531 (.excludeOne true 37657 (.tooSmall false)))) (.collision false) (.excludeOne true 16447 (.excludeOne true 19531 (.excludeOne true 37657 (.tooSmall true)))))) (.collision false) (.excludeOne true 8191 (.split 16447 (.tooSmall false) (.excludeOne false 32887 (.tooSmall true)) (.excludeOne true 19531 (.tooSmall false)))))))) (.close (.tooLarge true)))) (.close (.tooLarge true))))
theorem accepted569 : cover input569 (empty (pool100000000)) groups trace569=true := by decide +kernel

def input845 : Input := ⟨pool10000000000000,above10000000000000,clash10000000000000,10000000000000,9999999999999,9999999999970,(fun s=>if s then 94039656829921731124579542765 else 133499035340125837587056108692),(fun s=>if s then 94039656832227574133793236718 else 133499035342431680596269802645)⟩

def trace845 : Cover := (.next (.next (.close (.tooLarge false)) (.next (.close (.tooLarge false)) (.next (.close (.excludeOne true 7927 (.excludeOne true 8191 (.split 8191 (.split 8221 (.tooSmall false) (.split 16447 (.tooSmall false) (.excludeOne false 19531 (.tooSmall false)) (.excludeOne true 131071 (.excludeOne true 228223 (.excludeOne true 263167 (.excludeOne true 524287 (.excludeOne true 528391 (.excludeOne true 2029567 (.excludeOne true 2113567 (.tooSmall false))))))))) (.collision true)) (.excludeOne false 8221 (.split 16381 (.split 16447 (.tooSmall true) (.excludeOne false 19531 (.tooSmall true)) (.excludeOne true 131071 (.excludeOne true 228223 (.excludeOne true 263167 (.excludeOne true 524287 (.excludeOne true 528391 (.excludeOne true 2029567 (.excludeOne true 2113567 (.split 19531 (.tooSmall false) (.split 32887 (.tooSmall false) (.split 131071 (.tooSmall false) (.split 262111 (.split 263167 (.tooSmall false) (.split 524287 (.tooSmall false) (.split 528391 (.tooSmall false) (.split 1048447 (.tooSmall false) (.split 1048573 (.tooSmall false) (.split 2096893 (.tooSmall false) (.split 2113567 (.tooSmall false) (.split 2499967 (.tooSmall false) (.excludeOne false 4194271 (.excludeOne false 4999933 (.tooSmall false))) (.collision true)) (.collision true)) (.collision true)) (.collision true)) (.collision true)) (.collision true)) (.collision true)) (.collision true)) (.split 263167 (.split 524221 (.tooSmall false) (.split 524287 (.tooSmall false) (.split 528391 (.tooSmall false) (.split 1048573 (.split 2113567 (.tooSmall false) (.split 2499967 (.tooSmall false) (.split 4074991 (.tooSmall true) (.collision false) (.split 4194271 (.tooSmall false) (.split 4999933 (.tooSmall false) (.split 16777183 (.tooSmall false) (.split 16842751 (.tooSmall false) (.excludeOne false 33554167 (.tooSmall false)) (.excludeOne true 29326783 (.tooSmall false))) (.collision true)) (.collision true)) (.collision true))) (.collision true)) (.collision true)) (.split 2113567 (.split 2499967 (.tooSmall false) (.excludeOne false 4194271 (.excludeOne false 4999933 (.tooSmall false))) (.collision true)) (.excludeOne false 2499967 (.excludeOne false 4194271 (.excludeOne false 16842751 (.split 4074991 (.tooSmall true) (.collision false) (.split 16842751 (.tooSmall true) (.collision false) (.excludeOne true 29326783 (.split 67108351 (.tooSmall false) (.excludeOne false 80311471 (.tooSmall false)) (.collision true)))))))) (.collision true)) (.collision true)) (.collision true)) (.collision true)) (.collision true)) (.split 524221 (.split 524287 (.tooSmall false) (.excludeOne false 528391 (.split 1048573 (.split 2113567 (.tooSmall false) (.split 2499967 (.tooSmall false) (.split 4074991 (.tooSmall true) (.collision false) (.split 4194271 (.tooSmall false) (.split 4999933 (.tooSmall false) (.split 16777183 (.tooSmall false) (.split 16842751 (.tooSmall false) (.excludeOne false 33554167 (.tooSmall false)) (.excludeOne true 29326783 (.tooSmall false))) (.collision true)) (.collision true)) (.collision true))) (.collision true)) (.collision true)) (.split 2113567 (.split 2499967 (.tooSmall false) (.excludeOne false 4194271 (.excludeOne false 4999933 (.tooSmall false))) (.collision true)) (.excludeOne false 2499967 (.excludeOne false 4194271 (.excludeOne false 16842751 (.split 4074991 (.tooSmall true) (.collision false) (.split 16842751 (.tooSmall true) (.collision false) (.excludeOne true 29326783 (.split 67108351 (.tooSmall false) (.excludeOne false 80311471 (.tooSmall false)) (.collision true)))))))) (.collision true)) (.collision true))) (.collision true)) (.excludeOne false 524287 (.excludeOne false 528391 (.tooSmall false))) (.collision true)) (.collision true)) (.collision true)) (.collision true)) (.collision true)) (.collision true)))))))))) (.excludeOne false 16447 (.excludeOne false 19531 (.split 16447 (.tooSmall true) (.collision false) (.excludeOne true 131071 (.excludeOne true 228223 (.excludeOne true 263167 (.excludeOne true 524287 (.excludeOne true 528391 (.excludeOne true 2029567 (.excludeOne true 2113567 (.split 32887 (.tooSmall false) (.split 131071 (.split 263167 (.tooSmall false) (.split 524287 (.split 528391 (.tooSmall false) (.split 622477 (.tooSmall false) (.tooSmall false) (.collision true)) (.collision true)) (.split 528391 (.split 622477 (.tooSmall false) (.split 1048573 (.tooSmall false) (.excludeOne false 1244953 (.split 2113567 (.tooSmall false) (.excludeOne false 16842751 (.tooSmall false)) (.collision true))) (.collision true)) (.collision true)) (.excludeOne false 622477 (.split 1048573 (.split 2113567 (.tooSmall false) (.split 2509861 (.tooSmall false) (.tooSmall false) (.collision true)) (.collision true)) (.excludeOne false 2113567 (.excludeOne false 2509861 (.split 4074991 (.tooSmall true) (.collision false) (.split 4998823 (.tooSmall false) (.excludeOne false 16842751 (.excludeOne false 33548287 (.split 16842751 (.tooSmall true) (.collision false) (.excludeOne true 29326783 (.split 134742007 (.tooSmall true) (.collision false) (.excludeOne true 234600007 (.excludeOne true 269484013 (.excludeOne true 2086395391 (.excludeOne true 2147483647 (.excludeOne true 2164293631 (.split 1082142703 (.tooSmall false) (.split 2147477503 (.split 2147483647 (.tooSmall false) (.split 2164293631 (.tooSmall false) (.split 4310955007 (.tooSmall false) (.split 4311744511 (.tooSmall false) (.tooSmall true) (.excludeOne true 7507656703 (.tooSmall false))) (.collision true)) (.collision true)) (.collision true)) (.split 2147483647 (.split 2164293631 (.tooSmall false) (.split 4310955007 (.tooSmall false) (.split 4311744511 (.tooSmall false) (.tooSmall true) (.excludeOne true 7507656703 (.tooSmall false))) (.collision true)) (.collision true)) (.split 2164293631 (.split 4310955007 (.tooSmall false) (.tooSmall false) (.collision true)) (.split 4310955007 (.split 4311744511 (.tooSmall true) (.excludeOne false 4328587261 (.excludeOne false 5138790043 (.tooSmall false))) (.excludeOne true 7507656703 (.tooSmall true))) (.excludeOne false 4311744511 (.excludeOne false 4328587261 (.excludeOne false 5138790043 (.split 4311744511 (.tooSmall true) (.collision false) (.excludeOne true 7507656703 (.tooSmall true)))))) (.collision true)) (.collision true)) (.collision true)) (.collision true)) (.collision true)))))))))))) (.collision true))))) (.collision true))) (.collision true)) (.collision true)) (.collision true)) (.excludeOne false 263167 (.excludeOne false 524287 (.excludeOne false 528391 (.excludeOne false 622477 (.split 2113567 (.tooSmall false) (.split 2509861 (.tooSmall false) (.split 4074991 (.tooSmall true) (.collision false) (.split 4194271 (.tooSmall false) (.excludeOne false 16842751 (.excludeOne false 33548287 (.excludeOne false 33554167 (.tooSmall false)))) (.collision true))) (.collision true)) (.collision true)))))) (.collision true)) (.collision true)))))))))))) (.collision true))) (.collision true))))) (.close (.tooLarge true))))) (.close (.tooLarge true)))
theorem accepted845 : cover input845 (empty (pool10000000000000)) groups trace845=true := by decide +kernel

end Case1783

end JointListKernel
end

/- Certification of individual ancestor and incompatible-parent bits over indexed prime labels. -/
namespace JointListedMask
open JointListKernel JointSearch

def Rows (ok : ℕ → ℕ → Bool) : MaskMap → Bool
  | .nil => true
  | .node l k m r => Rows ok l && ok k m && Rows ok r

theorem row_get {ok : ℕ → ℕ → Bool} {M : MaskMap} (good : Rows ok M=true)
    {v i : ℕ} (hit : (M.get v).testBit i=true) : ok v (M.get v)=true := by
  induction M with
  | nil => simp [MaskMap.get] at hit
  | node l k m r il ir =>
    simp only [Rows,Bool.and_eq_true] at good
    simp only [MaskMap.get] at hit ⊢
    by_cases lt : v < k
    · simp only [if_pos lt] at hit ⊢
      exact il good.1.1 hit
    · simp only [if_neg lt] at hit ⊢
      by_cases eq : v=k
      · subst v
        simpa using good.1.2
      · simp only [if_neg eq] at hit ⊢
        exact ir good.2 hit

def via (kids : ℕ→List ℕ) (idx : MaskMap) (m p : ℕ) :=
  (kids p).any fun c => decide (c < p) && m.testBit (idx.get c)

def aboveRow (pool : List Label) (kids : ℕ→List ℕ) (idx : MaskMap) (v m : ℕ) :=
  if m=0 then true else pool.all fun p => !(m.testBit p.index) ||
    (p.value==v || via kids idx m p.value)

def clashRow (pool : List Label) (kids : ℕ→List ℕ) (idx : MaskMap) (v m : ℕ) :=
  if m=0 then true else pool.all fun p => !(m.testBit p.index) ||
    ((p.value != v && (kids p.value).any (fun c => (kids v).contains c)) || via kids idx m p.value)

def indexed (pool : List Label) (idx : MaskMap) := pool.all fun p => idx.get p.value == p.index

private theorem step {kids idx m p} (h : via kids idx m p=true) :
    ∃c∈kids p,c < p ∧ m.testBit (idx.get c)=true := by
  obtain ⟨c,hc,hit⟩ := List.any_eq_true.mp h
  exact ⟨c,hc,by simpa only [Bool.and_eq_true,decide_eq_true_eq] using hit⟩

theorem above {pool : List Label} {kids : ℕ→List ℕ} {idx mask : MaskMap}
    (ix : indexed pool idx=true) (ok : Rows (aboveRow pool kids idx) mask=true) {X : Finset ℕ}
    (listed : ∀p∈X,p∈pool.map Label.value) (closed : ∀p∈X,∀c∈kids p,c∈X)
    {v : ℕ} {p : Label} (pm : p∈pool) (hp : p.value∈X) (hit : (mask.get v).testBit p.index=true) : v∈X := by
  generalize hn : p.value = n at hp
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have row := row_get ok hit
    have nz : mask.get v ≠ 0 := by intro z; simp [z] at hit
    rw [aboveRow,if_neg nz] at row
    have rule := List.all_eq_true.mp row p pm
    simp only [hit,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] at rule
    rcases rule with eq|link
    · simpa only [← eq,hn] using hp
    · obtain ⟨c,hc,lt,bit⟩ := step link
      have cx := closed n hp c (hn ▸ hc)
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp (listed c cx)
      have idq := beq_iff_eq.mp (List.all_eq_true.mp ix q hq)
      rw [←eq,idq] at bit
      exact ih c (hn ▸ lt) hq bit eq cx

theorem clash {pool : List Label} {kids : ℕ→List ℕ} {idx mask : MaskMap}
    (ix : indexed pool idx=true) (ok : Rows (clashRow pool kids idx) mask=true) {X Y : Finset ℕ}
    (listed : ∀p∈Y,p∈pool.map Label.value) (closed : ∀p∈Y,∀c∈kids p,c∈Y)
    (unique : ∀a∈X,∀b∈Y,∀c∈kids a,c∈kids b → a=b)
    {v : ℕ} {p : Label} (pm : p∈pool) (hv : v∈X) (hp : p.value∈Y)
    (hit : (mask.get v).testBit p.index=true) : False := by
  generalize hn : p.value = n at hp
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have row := row_get ok hit
    have nz : mask.get v ≠ 0 := by intro z; simp [z] at hit
    rw [clashRow,if_neg nz] at row
    have rule := List.all_eq_true.mp row p pm
    simp only [hit,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne] at rule
    rcases rule with ⟨ne,common⟩|link
    · obtain ⟨c,hc,cv⟩ := List.any_eq_true.mp common
      exact ne (unique v hv p.value (hn ▸ hp) c (List.contains_iff_mem.mp cv) hc).symm
    · obtain ⟨c,hc,lt,bit⟩ := step link
      have cy := closed n hp c (hn ▸ hc)
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp (listed c cy)
      have idq := beq_iff_eq.mp (List.all_eq_true.mp ix q hq)
      rw [←eq,idq] at bit
      exact ih c (hn ▸ lt) hq bit eq cy

end JointListedMask

set_option maxRecDepth 90000 in
set_option maxHeartbeats 0 in
section
/- Arithmetic certification of ancestry and competing suppliers for the two 1783 cutoffs. -/
namespace JointListed1783
open JointListKernel JointListKernel.Case1783 JointListedMask
private def midpoint (t : JointOuterSound.Tree) (start count : Nat) : MaskMap :=
  match t with
  | .empty => .nil
  | .node l key _ r =>
    let half:=count/2
    .node (midpoint l start half) key (start+half)
      (midpoint r (start+half+1) (count-half-1))
private def indexMap := midpoint (JointOuterInventory.data .present1783).allow 0 1240
abbrev children := JointSearch.Arm1783.arcs.get
private theorem consRow {f : ℕ→ℕ→Bool} {l r : MaskMap} {v m : ℕ} (hl : Rows f l=true) (hm : f v m=true) (hr : Rows f r=true) : Rows f (.node l v m r)=true := by simp only [Rows,hl,hm,hr,Bool.and_self]
theorem projected100000000 : (pool100000000.map Label.value) = JointSearch.Arm1783.cutPool 100000000 := by decide +kernel
theorem nodup100000000 : (pool100000000.map Label.value).Nodup := by
  have ord : (pool100000000.map Label.value).IsChain (·<·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp ord).imp (fun h => Nat.ne_of_lt h)
private theorem index100000000 : indexed pool100000000 indexMap = true := by decide +kernel
private theorem above100000000row8221 : aboveRow pool100000000 children indexMap 8221 7747673892195898755072=true := by decide +kernel
private theorem above100000000row223 : aboveRow pool100000000 children indexMap 223 14411518807586111648=true := by decide +kernel
private theorem above100000000row7 : aboveRow pool100000000 children indexMap 7 14411518807586111652=true := by decide +kernel
private theorem above100000000row5 : aboveRow pool100000000 children indexMap 5 28485843242886657032202=true := by decide +kernel
private theorem above100000000row3 : aboveRow pool100000000 children indexMap 3 28485843242886657032203=true := by decide +kernel
private theorem above100000000row31 : aboveRow pool100000000 children indexMap 31 886633792843397792336=true := by decide +kernel
private theorem above100000000row19 : aboveRow pool100000000 children indexMap 19 28485843242886657032200=true := by decide +kernel
private theorem above100000000row4111 : aboveRow pool100000000 children indexMap 4111 7747971244120514791680=true := by decide +kernel
private theorem above100000000row1783 : aboveRow pool100000000 children indexMap 1783 14411518807586111616=true := by decide +kernel
private theorem above100000000row991 : aboveRow pool100000000 children indexMap 991 886633792843397792320=true := by decide +kernel
private theorem above100000000row8191 : aboveRow pool100000000 children indexMap 8191 9463181979216157611008=true := by decide +kernel
private theorem above100000000row7927 : aboveRow pool100000000 children indexMap 7927 1152921504606847488=true := by decide +kernel
private theorem above100000000row131071 : aboveRow pool100000000 children indexMap 131071 1217485111063853793280=true := by decide +kernel
private theorem above100000000row19531 : aboveRow pool100000000 children indexMap 19531 18889484087301773475840=true := by decide +kernel
private theorem above100000000row16447 : aboveRow pool100000000 children indexMap 16447 2305843077933178880=true := by decide +kernel
private theorem above100000000row16381 : aboveRow pool100000000 children indexMap 16381 18446744075991257088=true := by decide +kernel
private theorem above100000000row37657 : aboveRow pool100000000 children indexMap 37657 65536=true := by decide +kernel
private theorem above100000000row32887 : aboveRow pool100000000 children indexMap 32887 35184372121600=true := by decide +kernel
private theorem above100000000row263167 : aboveRow pool100000000 children indexMap 263167 4194304=true := by decide +kernel
private theorem above100000000row228223 : aboveRow pool100000000 children indexMap 228223 4611686018427912192=true := by decide +kernel
private theorem above100000000row156217 : aboveRow pool100000000 children indexMap 156217 70368744439808=true := by decide +kernel
private theorem above100000000row528391 : aboveRow pool100000000 children indexMap 528391 67108864=true := by decide +kernel
private theorem above100000000row524287 : aboveRow pool100000000 children indexMap 524287 72057594608353280=true := by decide +kernel
private theorem aboveOK100000000 : Rows (aboveRow pool100000000 children indexMap) above100000000=true := (consRow (consRow (consRow (consRow (consRow rfl above100000000row3 rfl) above100000000row5 rfl) above100000000row7 (consRow (consRow rfl above100000000row19 rfl) above100000000row31 rfl)) above100000000row223 (consRow (consRow (consRow rfl above100000000row991 rfl) above100000000row1783 rfl) above100000000row4111 (consRow (consRow rfl above100000000row7927 rfl) above100000000row8191 rfl))) above100000000row8221 (consRow (consRow (consRow (consRow rfl above100000000row16381 rfl) above100000000row16447 rfl) above100000000row19531 (consRow (consRow rfl above100000000row32887 rfl) above100000000row37657 rfl)) above100000000row131071 (consRow (consRow (consRow rfl above100000000row156217 rfl) above100000000row228223 rfl) above100000000row263167 (consRow (consRow rfl above100000000row524287 rfl) above100000000row528391 rfl))))
theorem above100000000_sound {X : Finset ℕ} (listed : ∀p∈X,p∈pool100000000.map Label.value)
    (closed : ∀p∈X,∀c∈children p,c∈X) {v : ℕ} {p : Label} (pm : p∈pool100000000)
    (hp : p.value∈X) (hit : (above100000000.get v).testBit p.index=true) : v∈X :=
  JointListedMask.above index100000000 aboveOK100000000 listed closed pm hp hit
private theorem clash100000000row1783 : clashRow pool100000000 children indexMap 1783 0=true := by decide +kernel
private theorem clash100000000row19 : clashRow pool100000000 children indexMap 19 0=true := by decide +kernel
private theorem clash100000000row5 : clashRow pool100000000 children indexMap 5 0=true := by decide +kernel
private theorem clash100000000row3 : clashRow pool100000000 children indexMap 3 0=true := by decide +kernel
private theorem clash100000000row7 : clashRow pool100000000 children indexMap 7 0=true := by decide +kernel
private theorem clash100000000row223 : clashRow pool100000000 children indexMap 223 0=true := by decide +kernel
private theorem clash100000000row31 : clashRow pool100000000 children indexMap 31 0=true := by decide +kernel
private theorem clash100000000row991 : clashRow pool100000000 children indexMap 991 0=true := by decide +kernel
private theorem clash100000000row16381 : clashRow pool100000000 children indexMap 16381 9444735235140166352896=true := by decide +kernel
private theorem clash100000000row7927 : clashRow pool100000000 children indexMap 7927 885480871338790944768=true := by decide +kernel
private theorem clash100000000row4111 : clashRow pool100000000 children indexMap 4111 0=true := by decide +kernel
private theorem clash100000000row8191 : clashRow pool100000000 children indexMap 8191 0=true := by decide +kernel
private theorem clash100000000row19531 : clashRow pool100000000 children indexMap 19531 9596377170533148852224=true := by decide +kernel
private theorem clash100000000row16447 : clashRow pool100000000 children indexMap 16447 0=true := by decide +kernel
private theorem clashOK100000000 : Rows (clashRow pool100000000 children indexMap) clash100000000=true := (consRow (consRow (consRow (consRow rfl clash100000000row3 rfl) clash100000000row5 (consRow rfl clash100000000row7 rfl)) clash100000000row19 (consRow (consRow rfl clash100000000row31 rfl) clash100000000row223 (consRow rfl clash100000000row991 rfl))) clash100000000row1783 (consRow (consRow (consRow rfl clash100000000row4111 rfl) clash100000000row7927 (consRow rfl clash100000000row8191 rfl)) clash100000000row16381 (consRow (consRow rfl clash100000000row16447 rfl) clash100000000row19531 rfl)))
theorem clash100000000_sound {X Y : Finset ℕ} (listed : ∀p∈Y,p∈pool100000000.map Label.value)
    (closed : ∀p∈Y,∀c∈children p,c∈Y) (unique : ∀a∈X,∀b∈Y,∀c∈children a,c∈children b → a=b)
    {v : ℕ} {p : Label} (pm : p∈pool100000000) (hv : v∈X) (hp : p.value∈Y)
    (hit : (clash100000000.get v).testBit p.index=true) : False :=
  JointListedMask.clash index100000000 clashOK100000000 listed closed unique pm hv hp hit
theorem projected10000000000000 : (pool10000000000000.map Label.value) = JointSearch.Arm1783.cutPool 10000000000000 := by decide +kernel
theorem nodup10000000000000 : (pool10000000000000.map Label.value).Nodup := by
  have ord : (pool10000000000000.map Label.value).IsChain (·<·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp ord).imp (fun h => Nat.ne_of_lt h)
private theorem index10000000000000 : indexed pool10000000000000 indexMap = true := by decide +kernel
private theorem above10000000000000row2096893 : aboveRow pool10000000000000 children indexMap 2096893 8609239730197370136319301620540207160342871062777201373981639610357227056118734487885256762058369486707335290724040356972665843664776601539589297328300944596971862163153057558203253950565729669559510264892729266543991344117271916777362416723423352441931956057677538870881811209293070531225714229498683269067242896680331700472126325907192799848430082235503214592=true := by decide +kernel
private theorem above10000000000000row19531 : aboveRow pool10000000000000 children indexMap 19531 8815861481669575652942535745570750103351229595370746862175495984284240821619850285708517459208172312727019568105234607654355684287001107886667296702010471817364876449833190619711950735526575931179408854033580491527324831633448498742469613497112574385106784100649543352453321287579234264096547286966042454114691593768251305171397112382111086577547354713782866690048=true := by decide +kernel
private theorem above10000000000000row1783 : aboveRow pool10000000000000 children indexMap 1783 4728357556570752018153541527989079976639280281149344604362790182051024599834417184834103478263817645759944971144690778254298745695208482880508527069738225785458922173243295652638548926906777731325016082630539716761621490744008272786412237870726011414748889901781957000495226280779335564711666567241262741442338053722107453297888586276300805030957000532454777084093743497344=true := by decide +kernel
private theorem above10000000000000row19 : aboveRow pool10000000000000 children indexMap 19 18927296337759486213004022168137245750879835785104411421414541611730931722082525465447027077431540847835353402323926594818230572695710576157829045440213058604616395795171884843089704928868020559596056131223609011099195042840060450447395802650510387782373463357185773470579409325530627604690272746847162519884416298657965662680526801577555087130390482627328679295208974008328=true := by decide +kernel
private theorem above10000000000000row5 : aboveRow pool10000000000000 children indexMap 5 18927296337759486213004022168137245750879835785104411421414541611730931722082525465447027077431540847835353402323926594818230572695710576157829045440213058604616395795171884843089704928868020559596056131223609011099195042840060450447395802650510387782373463357185773470579409325530627604690272746847162519884416298657965662680526801577555087130390482627328679295208974008330=true := by decide +kernel
private theorem above10000000000000row3 : aboveRow pool10000000000000 children indexMap 3 18927296337759486213004022168137245750879835785104411421414541611730931722082525465447027077431540847835353402323926594818230572695710576157829045440213058604616395795171884843089704928868020559596056131223609011099195042840060450447395802650510387782373463357185773470579409325530627604690272746847162519884416298657965662680526801577555087130390482627328679295208974008331=true := by decide +kernel
private theorem above10000000000000row7 : aboveRow pool10000000000000 children indexMap 7 4728357556570752018153541527989079976639280281149344604362790182051024599834417184834103478263817645759944971144690778254298745695208482880508527069738225785458922173243295652638548926906777731325016082630539716761621490744008272786412237870726011414748889901781957000495226280779335564711666567241262741442338053722107453297888586276300805030957000532454777084093743497380=true := by decide +kernel
private theorem above10000000000000row223 : aboveRow pool10000000000000 children indexMap 223 4728357556570752018153541527989079976639280281149344604362790182051024599834417184834103478263817645759944971144690778254298745695208482880508527069738225785458922173243295652638548926906777731325016082630539716761621490744008272786412237870726011414748889901781957000495226280779335564711666567241262741442338053722107453297888586276300805030957000532454777084093743497376=true := by decide +kernel
private theorem above10000000000000row31 : aboveRow pool10000000000000 children indexMap 31 14198938794414443318357304074156002539554320985499151513614681337773337037271917462279200048233566199014169239996745542848717944568136368319685561519491190876617624868390034971604639234186559771478340141816361125396888989178296765777375665431977142386821457309556769871996851876557607926433461329032410717354005945572886955466076678165626313439833272481195824995638335046224=true := by decide +kernel
private theorem above10000000000000row991 : aboveRow pool10000000000000 children indexMap 991 14198938794414443318357304074156002539554320985499151513614681337773337037271917462279200048233566199014169239996745542848717944568136368319685561519491190876617624868390034971604639234186559771478340141816361125396888989178296765777375665431977142386821457309556769871996851876557607926433461329032410717354005945572886955466076678165626313439833272481195824995638335046208=true := by decide +kernel
private theorem above10000000000000row8221 : aboveRow pool10000000000000 children indexMap 8221 611041451507221385456970014311266778359317639732841380530118496373344789222055865661460722774062527885708903736395198843816863698714948251673061014378472011784250341339991857574201502931300456477591275421827446115584690344182976479789069963303052598623904146545019852822237118387155235629536167186266398882436796317765531194714138670066638660367535609870016551900827092992=true := by decide +kernel
private theorem above10000000000000row7927 : aboveRow pool10000000000000 children indexMap 7927 4409545630695748750874931682589883016901113030985393822822808724009277925853205544908162576236598451766102079809852602216134893207221727211058482275057151736828806892949783943273774424170381257436408922510455572541301591587778073231911041771262041140185540390032335252941241425991097843524706975401799358831960171206563066361566424020089217294450686321338339033600=true := by decide +kernel
private theorem above10000000000000row4111 : aboveRow pool10000000000000 children indexMap 4111 11372402620304706288913164446703128341846418542581367842362776147147114995010021077322735006912303136924344454928211383818743346758182902141403915380963232878123714115907935328032702035085328858554066042178689255083451721096543670101746417027183702026393128815279804046058612696224684548057367724571066612719176181151382668948353602122732253452183400597498309631305052358912=true := by decide +kernel
private theorem above10000000000000row8191 : aboveRow pool10000000000000 children indexMap 8191 4766649812938214017015507529520066390309409147082630694719077632895568088607385121469820956553695298254498375212940159902396309299975290674533412937939321394707277001351935227630383999820644049745886938391411584771219989239505266797759107255458739700397783933851560079870642151184792804409502104228044654663648948855695636672799543820959372459390977912178605791516824576=true := by decide +kernel
private theorem above10000000000000row16447 : aboveRow pool10000000000000 children indexMap 16447 147932695181512345867666378169089327259409646830380905489201422626142017296242423818809890704816237911296231826929991762831134186741312256881424221773468359043483134040643824991632462688114169674648239666951608644363169082621900066904636654917932180153870388637399163558573150816941898137479129952381700142366081688962620327182377744685361480189508642324566512178160476160=true := by decide +kernel
private theorem above10000000000000row16381 : aboveRow pool10000000000000 children indexMap 16381 144439076937021960562647072908724706734886828886749409177974463769261831575251262625532616939740941606218821595446218328750657034803216367437058850949344131688703512885342247943355799991527026337562125492052842399564092242978054642148586657048146736719305874248940192674773304669547167970624837614490197101351029779759762057343035769846421185128621027215384867919368192=true := by decide +kernel
private theorem above10000000000000row524287 : aboveRow pool10000000000000 children indexMap 524287 9245511444722504308674026780963522424207052935338551518754321365063904771450102224288330138834803242438943440891408579889612612000681330315462198409614713271021496326167450799434759970762465806766964940139888133239466349604939843271749695774839953087965259787781845595141316131263334910680644563214866038014066858080518436493496966548123467415878165396842211019180736512=true := by decide +kernel
private theorem above10000000000000row262111 : aboveRow pool10000000000000 children indexMap 262111 4622050384501541335638536875443228662795328480074391011032784240028044846493102562018371686905970452682639834587365343431929899260213556726122933142261932683126842334055393009431589728492767115291148318917530448863040129039040125955802359896709770751330326958011183352592019270465593528489203523626072597462061757951433573351730650324403680922666708892353551265199816704=true := by decide +kernel
private theorem above10000000000000row131071 : aboveRow pool10000000000000 children indexMap 131071 4732979593815704092085332137967170253909630085446141137237561631906034555641896152455737934554427023346474912557564525318949563826029328003115493451118925219902072605758088872551698257996880815965759908498205306396591859697943912682331478131467891207620428924393072082939019438422914328267427547045076262497050715013200363677741771981959912908003237410681276732308025638912=true := by decide +kernel
private theorem above10000000000000row32887 : aboveRow pool10000000000000 children indexMap 32887 9466040610833283987081176864894381625609584289939561822702125079337712385439640197431527180740232330718651530490021899537376068799294352523025674212291646674152794054070735275963488414967903665117683342611516431205824352106245322603306543290354723846333238011250672870066568244418347746477842644405670874517869305597918948266215069916383214580644942340721542588745402843136=true := by decide +kernel
private theorem above10000000000000row228223 : aboveRow pool10000000000000 children indexMap 228223 212614317688685122126033185712105527985877734252953621238728915603244962892856421147591848248924650542221839320984807669819409698444621509014289052238953558924351485689937965434809720351918656849541811509423573752786564173981636439687141551457814322527215311978460358767781110655019487980974308141350365626518076647560794214771530780524126991095295998038799067923245170688=true := by decide +kernel
private theorem above10000000000000row524221 : aboveRow pool10000000000000 children indexMap 524221 92041888515665660547603098982529244690833511498704335954081423150023957721200977767074220138105318214728610416505987621008364332462579796155001146004757068342946197978102920074280577327658010604220119786075414353406423415855055840360576144490063250249582156858298889108655611512618818137843156281142902425387008=true := by decide +kernel
private theorem above10000000000000row263167 : aboveRow pool10000000000000 children indexMap 263167 295883444145356465639405062017647844760721525847820908306292981858220736313833305319038038849889275736585627941212907684238891300341669419278804896439773116592174084433233953340823167348428426531250212399166853240448035251137766401130609532338776042287577098591082948506396847901786677284549709902469907145227252778259858603249954629458454968647026662392001267235660234752=true := by decide +kernel
private theorem above10000000000000row1048573 : aboveRow pool10000000000000 children indexMap 1048573 282107701932794891140092619823514630174188202497593409495567365540906075226027837688797688757409624174598848332954853399106291261720074865458976084245116062025427525892414384013284959327241781721807710663528356996217553665412623641109738032049578042484556019687047569678775398542801312080023191693530412353101306355083105031060132633404309312309495007415117130235904=true := by decide +kernel
private theorem above10000000000000row622477 : aboveRow pool10000000000000 children indexMap 622477 269038741506034290552355283607962802274012370628942096160893842020010639741360752021130129194159716114620950916904669533144735581648464477096540728010195631402215096074787758301885335277406353266933296757312658906398767657318758686885106266883786233856376548718530335733988949200501706487606893352210474544225833433149801828146792136615226362010242381456080896=true := by decide +kernel
private theorem above10000000000000row528391 : aboveRow pool10000000000000 children indexMap 528391 2312153622541442887764263235938989208350143469192402172098253296252907207761176604933455246788490078038416519322832125039189869988144776503481905262271075274865262841537647298285298719649518263671621927164023046120872535991917172223505508139775175174761453202811908653364363131902514977849704179291817816413674485609759936870654028306622248672531219359826679546377142272=true := by decide +kernel
private theorem above10000000000000row1048447 : aboveRow pool10000000000000 children indexMap 1048447 563972461884014334407344058012362908978492344664709019031570190747469756150663068892835648189223500820305584914841903096248281845209773847514603176306166476354625296329783156443447067157411951952545453120979379290448734624533979779869866870093638408094775248389490158216820116306063098109897308458902464745366274679788562687829489866514127569424610814605790281728=true := by decide +kernel
private theorem above10000000000000row2029567 : aboveRow pool10000000000000 children indexMap 2029567 1581273636020569266319718738366084619060338376534616274525322741526335309169984646760916604775448560280357530650599438836937453295712300466893047633817268006961017599846087331839230409672645237986815878702757418410808261316845113567439160384996358885274099951368367923729636961524394607871557580035710258224722640273145856=true := by decide +kernel
private theorem above10000000000000row1244953 : aboveRow pool10000000000000 children indexMap 1244953 13795219435657825031769121388526278507434672159072981221818286768919855854468881126877264284425609099831242623614683665117723154263668166105993145575779361975176832088554161238003087947082090539395629595270878590355225189403796821699230673604772175050462323255459259841746590716234013287397325397845048419718132778768696718422704128=true := by decide +kernel
private theorem above10000000000000row80311471 : aboveRow pool10000000000000 children indexMap 80311471 38067632857031246407630399952637454339360261162480498151827759644756725522781787432770508121782225488247429820805186274504494617540325302757321485334059624005892323886645601096817772027730117914429680697941642594245459374658236893109642652334929522645562952925666680758979269920437567488=true := by decide +kernel
private theorem above10000000000000row4999933 : aboveRow pool10000000000000 children indexMap 4999933 122344654985695008255123379045354991123185777417619904336453440540476947144715064530415310406098800232690351878910910788129197211504023953582028798957350944401990520701008841008918750594513284343687414551665141934124295129550265424814660195070632909871066697398154522807430242539147788020702553104847488604921439503872122303172567688275993416433664=true := by decide +kernel
private theorem above10000000000000row4074991 : aboveRow pool10000000000000 children indexMap 4074991 8423881493688478533810200460505487444950630183199410207275141344690570548948076145106794991818290805759942586963801058808090670921053052736185449730822173064875320120603226227265248708880443414468233903014719219842740270236633774028750558406650701793072586172791650395295990412370857076659939818289910049877384994515514465350865301552258814690290000818339840=true := by decide +kernel
private theorem above10000000000000row2499967 : aboveRow pool10000000000000 children indexMap 2499967 122344655043111265052981834452120139255683860088617249551377070224327680995819786379164606548674668862975984625541886336667844280090006348459938986766978848735487540177951551109340960333846536855663082956594956202878878206312970777099445166268280952325616535271786160854072140948175736343961215969890441589703115070905991890711103867602473217687552=true := by decide +kernel
private theorem above10000000000000row2113567 : aboveRow pool10000000000000 children indexMap 2113567 14584619401180045478828524799761995014159642050797232692358487677327052608278648274124432705185010395604111849600364627848188529860303747936934957192531160721759124253273113223911218782016528730787430519565263210813203036940768120162795315746926779893359704153750185921313019583602740970063046292944308885452084616583160373182090176783974400=true := by decide +kernel
private theorem above10000000000000row2509861 : aboveRow pool10000000000000 children indexMap 2509861 2366489796864789032480357565728828840233056568802089241264293763864980537644884517312813083465109386816789620345886115417170372025739473324843791780476526418938108104351790119414133536405980606797112024887343729659738871398534560928322199127081837627935333704055539556047891851261641952596724136954115633715566566540608351671830458153851694177782818495511308034710972661760=true := by decide +kernel
private theorem above10000000000000row4998823 : aboveRow pool10000000000000 children indexMap 4998823 30586163746423534736016196859602863404567906871720399525097698785750281887983046165346178550748888349308559845075159113538344205431636575084032930747938624726179045806488789051343802400592283729359898098850049682136394249717796231456318657874160801834751372624597779590127389203955668550339306703217293039648802672714884295919118686365746338988032=true := by decide +kernel
private theorem above10000000000000row4194271 : aboveRow pool10000000000000 children indexMap 4194271 68907547668231255891445423631273144737998566022313214159611888463961393499493753972041091536056494466330212555475478952932917600289635697977000950907217228818848755958231295562711351128518568962394810763425351780392834145403262599863316724790890677861789204353334466847989541030170453842117043648239317896275504424292741399022988317672001984571335020514579054592=true := by decide +kernel
private theorem above10000000000000row33548287 : aboveRow pool10000000000000 children indexMap 33548287 193025830564743002686170353986874581026215923202230274047089051113702917651289306389647498067886796380345018449878165228607615240962827431309095044955882580003167495144942345826022884151450064627045177689572360896231584760206875976518575390832038487278064128581253530661673262882919794048198011829794946784341142798336=true := by decide +kernel
private theorem above10000000000000row16842751 : aboveRow pool10000000000000 children indexMap 16842751 2256860539307393105011327329377011038103787896235450685421418815999277883882438081974368784112381350304799488466416756995192793238688140489907745797985947560683096239755344582559742090016980840604738455035964769100882750079658994870947169416073694615533783726260918926703844266752235184972132997115440093786593000934287110524567243173499717005780055593021862947323904=true := by decide +kernel
private theorem above10000000000000row16777183 : aboveRow pool10000000000000 children indexMap 16777183 137747835659103984283550773191876047747883579324573427313663310962996762376792192178475538957333322772997354637045360708314092436230057094239021557269252881798951121950152291531335493694640244530070699832057839044084933880817448916423388459697305946518607019340086568339712772208498512727017856286376161171136228635725919899453242522955811344918233545021094625280=true := by decide +kernel
private theorem above10000000000000row29326783 : aboveRow pool10000000000000 children indexMap 29326783 5954262829429611647380060634218533145425030026750509549825967711687797048224955787888157087447151129073766576998532529640738828578466037760=true := by decide +kernel
private theorem above10000000000000row67108351 : aboveRow pool10000000000000 children indexMap 67108351 1158154983371604642977687912286285249993648432335715173755462461285727537314807796167283940717620698029389479310698517058431696883485422145329501170534490513792543607962639845722587251755523609609366570934768618507453299251119745299731542131429598641707498770457743259123364772504444261975433812982373231410219279450112=true := by decide +kernel
private theorem above10000000000000row33554167 : aboveRow pool10000000000000 children indexMap 33554167 68907547668231255891445423631273144737998566022313214159436332493759995461629564012002823860930973845827683619329087643050391260525456817945702183602582972766804382705057308654911145104893381517404820209750000043655003282054875766535476413171154962775574368290389986685548878017138446933068598276089183606566099193471901032747605787436887358025492683698378637312=true := by decide +kernel
private theorem above10000000000000row2147483647 : aboveRow pool10000000000000 children indexMap 2147483647 22300745198530623141535718272648361505980416=true := by decide +kernel
private theorem above10000000000000row1082142703 : aboveRow pool10000000000000 children indexMap 1082142703 21267647932558653966460912964485513216=true := by decide +kernel
private theorem above10000000000000row234600007 : aboveRow pool10000000000000 children indexMap 234600007 377003575316277553052632783947358479815640765734281611362288441560101396530857955835685848633641608981764089064654166450329125945107341151452940196685316152395575466226484249634363803584145524956463527047850511975147156347331276602274174569134884764451491841632427357521159100947888442406466923907379358564572200960=true := by decide +kernel
private theorem above10000000000000row134742007 : aboveRow pool10000000000000 children indexMap 134742007 148701690847778306279806249814990056013126020165939445905577185931594065716040437354516831449615635058979872379019297305045683470244217781744951833412840480627329581831897836610955648184947701242485120473841664577951889464640476646599841421395465714730088744859285587776934977350926336=true := by decide +kernel
private theorem above10000000000000row269484013 : aboveRow pool10000000000000 children indexMap 269484013 51146728248377216718956089012931236753385031969422887335676427626502090568823039920051095192592252455482604439493126109519329118539280611526983024640=true := by decide +kernel
private theorem above10000000000000row2147477503 : aboveRow pool10000000000000 children indexMap 2147477503 240240538521750407359077046256296219561976306993584113173692780504404210003815414654317126354570604187153728613910574803813846101321671784376366749012477108464934760902378358151078063576886452979551175590943117636252182904708928589687739879687560688922787840=true := by decide +kernel
private theorem above10000000000000row2086395391 : aboveRow pool10000000000000 children indexMap 2086395391 8407460672063354793978211765650700919716760129613618125846307039258174165645383603221427996697288170549985800308574994037394984028719073489056757942354810734918886783904259815253574039726529484920848922147988016915715236288606865213397082834051793432155850452563904149323231328545757832956775519341181377522806635602854147489801116175874758744874313603612672=true := by decide +kernel
private theorem above10000000000000row4328587261 : aboveRow pool10000000000000 children indexMap 4328587261 297403381695556612559612499629980112026252040331878891811154371863188131432080874709033662899231270117960004102761649672150824074600461839130104394109994077462843896672597640589250588726009529064607033143613299809126756040699475717638624105758252262996235198121888473664943908475371520=true := by decide +kernel
private theorem above10000000000000row4310955007 : aboveRow pool10000000000000 children indexMap 4310955007 17822033662586700072817076584766762987864173856439687228824970773044043621908896041038721919208482030385321521771853153557377753640625083365222722183679003863383778987311298772093957771886592=true := by decide +kernel
private theorem above10000000000000row2164293631 : aboveRow pool10000000000000 children indexMap 2164293631 297403381695556612559616435730963252384926211450204754968415675283001914314191112491549447057807972629713700434559842956929826401290072149987690080164518131733359119065413461011847135634358320403737499809817606489396690458252037858970685307481455284193020408260059932920311951455682560=true := by decide +kernel
private theorem above10000000000000row4311744511 : aboveRow pool10000000000000 children indexMap 4311744511 2203965370417376079112624345094737341898230367417432309981854312499294808478943439282878020766213910180655477636091083236938870693224532611198926064989275820116416444371966975329508327448167638396640462379743138271004697567090385246657673841877650257676898637449902139801448014307600360125734434094665668010623921539528098825956540323468454428525980848034154545152=true := by decide +kernel
private theorem above10000000000000row7507656703 : aboveRow pool10000000000000 children indexMap 7507656703 1606938044258990275541962092341162602522202993782792835301376=true := by decide +kernel
private theorem above10000000000000row5138790043 : aboveRow pool10000000000000 children indexMap 5138790043 50216813883093446110686315385661331328818843555712276103168=true := by decide +kernel
private theorem aboveOK10000000000000 : Rows (aboveRow pool10000000000000 children indexMap) above10000000000000=true := (consRow (consRow (consRow (consRow (consRow (consRow rfl above10000000000000row3 rfl) above10000000000000row5 (consRow rfl above10000000000000row7 rfl)) above10000000000000row19 (consRow (consRow rfl above10000000000000row31 rfl) above10000000000000row223 (consRow rfl above10000000000000row991 rfl))) above10000000000000row1783 (consRow (consRow (consRow rfl above10000000000000row4111 rfl) above10000000000000row7927 (consRow rfl above10000000000000row8191 rfl)) above10000000000000row8221 (consRow (consRow rfl above10000000000000row16381 rfl) above10000000000000row16447 rfl))) above10000000000000row19531 (consRow (consRow (consRow (consRow rfl above10000000000000row32887 rfl) above10000000000000row131071 (consRow rfl above10000000000000row228223 rfl)) above10000000000000row262111 (consRow (consRow rfl above10000000000000row263167 rfl) above10000000000000row524221 rfl)) above10000000000000row524287 (consRow (consRow (consRow rfl above10000000000000row528391 rfl) above10000000000000row622477 (consRow rfl above10000000000000row1048447 rfl)) above10000000000000row1048573 (consRow (consRow rfl above10000000000000row1244953 rfl) above10000000000000row2029567 rfl)))) above10000000000000row2096893 (consRow (consRow (consRow (consRow (consRow rfl above10000000000000row2113567 rfl) above10000000000000row2499967 (consRow rfl above10000000000000row2509861 rfl)) above10000000000000row4074991 (consRow (consRow rfl above10000000000000row4194271 rfl) above10000000000000row4998823 rfl)) above10000000000000row4999933 (consRow (consRow (consRow rfl above10000000000000row16777183 rfl) above10000000000000row16842751 (consRow rfl above10000000000000row29326783 rfl)) above10000000000000row33548287 (consRow (consRow rfl above10000000000000row33554167 rfl) above10000000000000row67108351 rfl))) above10000000000000row80311471 (consRow (consRow (consRow (consRow rfl above10000000000000row134742007 rfl) above10000000000000row234600007 (consRow rfl above10000000000000row269484013 rfl)) above10000000000000row1082142703 (consRow (consRow rfl above10000000000000row2086395391 rfl) above10000000000000row2147477503 rfl)) above10000000000000row2147483647 (consRow (consRow (consRow rfl above10000000000000row2164293631 rfl) above10000000000000row4310955007 (consRow rfl above10000000000000row4311744511 rfl)) above10000000000000row4328587261 (consRow (consRow rfl above10000000000000row5138790043 rfl) above10000000000000row7507656703 rfl)))))
theorem above10000000000000_sound {X : Finset ℕ} (listed : ∀p∈X,p∈pool10000000000000.map Label.value)
    (closed : ∀p∈X,∀c∈children p,c∈X) {v : ℕ} {p : Label} (pm : p∈pool10000000000000)
    (hp : p.value∈X) (hit : (above10000000000000.get v).testBit p.index=true) : v∈X :=
  JointListedMask.above index10000000000000 aboveOK10000000000000 listed closed pm hp hit
private theorem clash10000000000000row622477 : clashRow pool10000000000000 children indexMap 622477 18927440776835885157481572753506456212884570994733423455878736776644958473226479327979871236140925183115782597402986284773380475050062731867709511115481621847796062423894266482705508346429484370475894654515277000187611032086197303538329296601353970516217681198674798062289887146107710110518242913422985890933419426157606334214385911171403918442362129373502070785990356975616=true := by decide +kernel
private theorem clash10000000000000row8221 : clashRow pool10000000000000 children indexMap 8221 10761659197810734616818835360876059533522026704132778397429778429676704131427323634802031484874907066766200818116334543864897241393008393585403258098443669505990060820611436724357349815468751833246172950680025010742806468807990624899946934106393840714467042937309439998944810338283863835522507683322105727767197104751719364497816188639959701126401392010281712357843134611456=true := by decide +kernel
private theorem clash10000000000000row223 : clashRow pool10000000000000 children indexMap 223 0=true := by decide +kernel
private theorem clash10000000000000row7 : clashRow pool10000000000000 children indexMap 7 0=true := by decide +kernel
private theorem clash10000000000000row5 : clashRow pool10000000000000 children indexMap 5 0=true := by decide +kernel
private theorem clash10000000000000row3 : clashRow pool10000000000000 children indexMap 3 0=true := by decide +kernel
private theorem clash10000000000000row31 : clashRow pool10000000000000 children indexMap 31 0=true := by decide +kernel
private theorem clash10000000000000row19 : clashRow pool10000000000000 children indexMap 19 0=true := by decide +kernel
private theorem clash10000000000000row4111 : clashRow pool10000000000000 children indexMap 4111 0=true := by decide +kernel
private theorem clash10000000000000row1783 : clashRow pool10000000000000 children indexMap 1783 0=true := by decide +kernel
private theorem clash10000000000000row991 : clashRow pool10000000000000 children indexMap 991 0=true := by decide +kernel
private theorem clash10000000000000row8191 : clashRow pool10000000000000 children indexMap 8191 0=true := by decide +kernel
private theorem clash10000000000000row262111 : clashRow pool10000000000000 children indexMap 262111 144599428436672681376970654076837727514080667008239683686293392867523242114282559451449269647724845571858540625578570343436428063776564344933370899105713745872448661950066709926751254201482472306655177510729922432003675359282272813252634580770305672111314504043643770083124497716430305840165745275316098920851824711304827331813323707094927682125783668451150659617558528=true := by decide +kernel
private theorem clash10000000000000row19531 : clashRow pool10000000000000 children indexMap 19531 18927296328943624731334517362308122892972888900270170184901334542755221539657542628465139787166793247609050249665774308441904712343338978567525325959699065673396567576116440574227585700611228349039188250581152690095472114648032950339466850556138420367761795553551469702360904542443652111280529978126410717727528208026516846528619621363221568329681255611829038032675664101376=true := by decide +kernel
private theorem clash10000000000000row16447 : clashRow pool10000000000000 children indexMap 16447 0=true := by decide +kernel
private theorem clash10000000000000row16381 : clashRow pool10000000000000 children indexMap 16381 4622210736001192184740529402890559120988747888217484756440276740663872854408623735736381963659263381247485462600750525593803278635014964360939062768198496509882231410586347661361940655502955053031568274784030148262886032049364913495310642063016577958014323574689630998830132040620572927051689115943260560716409134839909182550436759947586392952564098979535605023009406976=true := by decide +kernel
private theorem clash10000000000000row131071 : clashRow pool10000000000000 children indexMap 131071 0=true := by decide +kernel
private theorem clash10000000000000row32887 : clashRow pool10000000000000 children indexMap 32887 1906371072177025458082424892920053745798522760282260054029384723741712722092172180522424866710318210969500651573735747886576389008834392451466676460850704045916704678509434864268394024255770521018023390785452230243843711581853792436980697226576697313183435183385270730148601026257327069878850824133021545890184752950884276243115223886470937971094408287399162277596500330496=true := by decide +kernel
private theorem clash10000000000000row524287 : clashRow pool10000000000000 children indexMap 524287 0=true := by decide +kernel
private theorem clash10000000000000row524221 : clashRow pool10000000000000 children indexMap 524221 4622050384501541335638536875443228662795328480074391011032692198139529180832554958919389157661279619171141130251411262008779875302492355748355858922123827364912113723638887021810581364160304535494993317771525691794697182841062023035728079319382112740726106838225107938238612847049738472648842947481582534211812175794575274462621994712891062104528865736072408362773381120=true := by decide +kernel
private theorem clash10000000000000row263167 : clashRow pool10000000000000 children indexMap 263167 0=true := by decide +kernel
private theorem clash10000000000000row528391 : clashRow pool10000000000000 children indexMap 528391 0=true := by decide +kernel
private theorem clash10000000000000row16777183 : clashRow pool10000000000000 children indexMap 16777183 9245511306974668649570042497412749232331005187454972194180894051400593808453339847496137960359264285105620667894053942844251903686588894085405104170593156001768614527216328849282468439426972112126720410069188301181627305520005962454300779351451493390659313269174826255054747791550562702182131836197009751637905686944289800767577067094880944460066820478608665998052556800=true := by decide +kernel
private theorem clash10000000000000row2509861 : clashRow pool10000000000000 children indexMap 2509861 16560806540894697180523664602408416910646779216302322180150247847865951184437640948134213993966431461018563781978040479401060200669971102832985253659736532185678287690820094723675571392462039952798944106336265281439456171441525889519073603705138231228339852290461190583617816610345781602884257258939651432693769577106579557138402086282645012360124993096358624181554472370176=true := by decide +kernel
private theorem clash10000000000000row2096893 : clashRow pool10000000000000 children indexMap 2096893 555363222153816964271024756391822701818149473601931817657588551137112529094544334404950391427165131333598249624117862739275616001544997245975013878977865531757653434166630098885243813206846222282985942856086650023904743280416707863092504453370215055652843292331812619345938305096770027578671594229403781476299031783108230987357363540606934769576180732370018631680=true := by decide +kernel
private theorem clash10000000000000row1048573 : clashRow pool10000000000000 children indexMap 1048573 9245229337020571513782886688343698909576878747136053925344825797698363865374876196450641341146045832814768842043075625036213505709419610240596739433530468154959470898641558385050746685803138564985243132429224604882470132051274430648108586036807903509922775231762158547571637355864792109368564540023172507601713756774163353388465906415490063106565855901834795902016946176=true := by decide +kernel
private theorem clash10000000000000row1048447 : clashRow pool10000000000000 children indexMap 1048447 4766649248965752133001173122176008377946500375850193416696131794280612381308951389552761422199576306497988174996022962687728430419126355736375048494903878148956197909890785980899747876897463305961070612015906517287682736257016789985633205410240502697572227176934927230898205022894252081033489341408649856261499688801081329999468764268296409494774867150369356805556932608=true := by decide +kernel
private theorem clash10000000000000row2499967 : clashRow pool10000000000000 children indexMap 2499967 8815861481669575530597880702459485050369395143250607606491635895666991270242780061380836463388385933562413019430565744678371058745114771218823016612004123357425889682854341884224410557575024821838448520187043635864241875038492295863591407184141797285661617832368591026836786015793073410024406338790306110153475623877809715468282041476119195866443487111309648986112=true := by decide +kernel
private theorem clash10000000000000row2113567 : clashRow pool10000000000000 children indexMap 2113567 0=true := by decide +kernel
private theorem clash10000000000000row4998823 : clashRow pool10000000000000 children indexMap 4998823 18927377761133614070163768617185493739207137572279724816582937083193613980828470722141458816037079322301665867440695208174652467065502949631336379420014708480780570198842052723819044997070736598621828884666524584141011581717904956053608138498838948051168025331358467011001978825316050610352232649722636583057543486011398963009187483839715627634558310772507432146679407919104=true := by decide +kernel
private theorem clash10000000000000row4194271 : clashRow pool10000000000000 children indexMap 4194271 4732979593746796544417100882075724830278356940708142571215248417746422667177934758956244180582385931810418418091234312763474084873096410402825857753141924268994865897211043213340481444413935225094572440215416141980885504479357216001236809693248801815902093423433736844523397328010350826101757460810685474478352700878624769700791287472133307917847004071544484298296918016000=true := by decide +kernel
private theorem clash10000000000000row4074991 : clashRow pool10000000000000 children indexMap 4074991 14198938794414434894475810385677468729353860480011706563032754596003613288921309768053912985573823110233165790405705242284006547621040633285825275067695725734536168125475869831873630424723027815163386612044178135942945692277187508528203670998204635291789520944453032489975604693881385747795155519153795475983829504819941442164519742481421617579861829592013530330996586643968=true := by decide +kernel
private theorem clash10000000000000row4999933 : clashRow pool10000000000000 children indexMap 4999933 57416256797858455406765148132498082670997345214923629683850733851104721848749296142575868630285632746630975548538647068585982394877910187809627904333497019476942710100422209739333252511975668404929814268754583076762705352284784971197648042454549837873631638046641898409027948323258662865042952984781675567033869587538536179326342362300416=true := by decide +kernel
private theorem clash10000000000000row2147477503 : clashRow pool10000000000000 children indexMap 2147477503 282107701932794891140092619823514630174188202497593409495567365540906075226027837688797688757409624174598848092714314877355883902643028609162756522268809068441314352199633879609074955511827127404681356092924169842488939754837819827263636710377793666117807007209939104744014496164443161001959614807077432801925715411965468778877227924475719624569615319854427670577152=true := by decide +kernel
private theorem clash10000000000000row134742007 : clashRow pool10000000000000 children indexMap 134742007 2256860539307393105011327329377011038103787896235450685421418815999277883882438081825667093264603044024993238651426700982066773072748694584330559866391881844642658885238513132944107031037108461585441149990281298856664968334707161458106688788744112783635947115305270741756143024267114711130468419163550629146116354334445689129101528443410972146494467671971697520541696=true := by decide +kernel
private theorem clash10000000000000row67108351 : clashRow pool10000000000000 children indexMap 67108351 4732979593815704092085332137967170253909630085446141136079406648534429912664208240169452684560778591010759738802102064033222026511221531835831552733498227190512593295059571814120001374511458670636258737963714792604048251735304066959744226375944281598253857989624453575485720187303169028535885415615477620789551944555457104554376999477515650932569424428308045322088746057728=true := by decide +kernel
private theorem clash10000000000000row16842751 : clashRow pool10000000000000 children indexMap 16842751 0=true := by decide +kernel
private theorem clash10000000000000row1082142703 : clashRow pool10000000000000 children indexMap 1082142703 295883444145356465639405062017647844760721525847820908306292981858220736313833305319038038849889275736585627941212907684238891300341669419278804896439773116592174084433233953340823167348428426531250212399166853240448035251137766401130609532338776042287577098591082948506396847901786677284549709902469907145227252778259858603249954629437187320714468008425540354271170527232=true := by decide +kernel
private theorem clash10000000000000row4310955007 : clashRow pool10000000000000 children indexMap 4310955007 144439076937021960562647072908724706734886828886749409177974463769261831575251262625532616939740941606218821595446218328750657034803216367437058850949344131688703512885342247943337977957864439637489308415468075636576228069121614954919761686275102693097396978207901470755564822639161846448852984460932819347710404696394539335159356765983037406141309728443290910147477504=true := by decide +kernel
private theorem clash10000000000000row2164293631 : clashRow pool10000000000000 children indexMap 2164293631 0=true := by decide +kernel
private theorem clash10000000000000row2147483647 : clashRow pool10000000000000 children indexMap 2147483647 0=true := by decide +kernel
private theorem clash10000000000000row4311744511 : clashRow pool10000000000000 children indexMap 4311744511 0=true := by decide +kernel
private theorem clashOK10000000000000 : Rows (clashRow pool10000000000000 children indexMap) clash10000000000000=true := (consRow (consRow (consRow (consRow (consRow (consRow rfl clash10000000000000row3 rfl) clash10000000000000row5 rfl) clash10000000000000row7 (consRow (consRow rfl clash10000000000000row19 rfl) clash10000000000000row31 rfl)) clash10000000000000row223 (consRow (consRow (consRow rfl clash10000000000000row991 rfl) clash10000000000000row1783 rfl) clash10000000000000row4111 (consRow rfl clash10000000000000row8191 rfl))) clash10000000000000row8221 (consRow (consRow (consRow (consRow rfl clash10000000000000row16381 rfl) clash10000000000000row16447 rfl) clash10000000000000row19531 (consRow (consRow rfl clash10000000000000row32887 rfl) clash10000000000000row131071 rfl)) clash10000000000000row262111 (consRow (consRow (consRow rfl clash10000000000000row263167 rfl) clash10000000000000row524221 rfl) clash10000000000000row524287 (consRow rfl clash10000000000000row528391 rfl)))) clash10000000000000row622477 (consRow (consRow (consRow (consRow (consRow rfl clash10000000000000row1048447 rfl) clash10000000000000row1048573 rfl) clash10000000000000row2096893 (consRow (consRow rfl clash10000000000000row2113567 rfl) clash10000000000000row2499967 rfl)) clash10000000000000row2509861 (consRow (consRow (consRow rfl clash10000000000000row4074991 rfl) clash10000000000000row4194271 rfl) clash10000000000000row4998823 (consRow rfl clash10000000000000row4999933 rfl))) clash10000000000000row16777183 (consRow (consRow (consRow (consRow rfl clash10000000000000row16842751 rfl) clash10000000000000row67108351 rfl) clash10000000000000row134742007 (consRow rfl clash10000000000000row1082142703 rfl)) clash10000000000000row2147477503 (consRow (consRow (consRow rfl clash10000000000000row2147483647 rfl) clash10000000000000row2164293631 rfl) clash10000000000000row4310955007 (consRow rfl clash10000000000000row4311744511 rfl)))))
theorem clash10000000000000_sound {X Y : Finset ℕ} (listed : ∀p∈Y,p∈pool10000000000000.map Label.value)
    (closed : ∀p∈Y,∀c∈children p,c∈Y) (unique : ∀a∈X,∀b∈Y,∀c∈children a,c∈children b → a=b)
    {v : ℕ} {p : Label} (pm : p∈pool10000000000000) (hv : v∈X) (hp : p.value∈Y)
    (hit : (clash10000000000000.get v).testBit p.index=true) : False :=
  JointListedMask.clash index10000000000000 clashOK10000000000000 listed closed unique pm hv hp hit
end JointListed1783
end

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
section
/- Eliminate every surviving index of the 1783 branch from its integer balance. -/
namespace JointSearch.Arm1783
open Finset JointOuterInventory JointListKernel

private theorem chains : ∀g∈groups,linked g=true := by decide +kernel
private theorem inside : ∀g∈groups,∀p∈g,p∈mandatoryCore .present1783 ∧ p ≤ 5000 := by decide +kernel

private theorem widenIndex44 (s : Bool) :
    ((Case1783.input44.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 44-radius else ratio 44-radius) ∧
    (if s then 2/ratio 44+radius else ratio 44+radius) ≤ ((Case1783.input44.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 44 ≤ 1024)]
  cases s <;> decide +kernel

private theorem widenIndex320 (s : Bool) :
    ((Case1783.input320.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 320-radius else ratio 320-radius) ∧
    (if s then 2/ratio 320+radius else ratio 320+radius) ≤ ((Case1783.input320.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 320 ≤ 1024)]
  cases s <;> decide +kernel

private theorem widenIndex364 (s : Bool) :
    ((Case1783.input364.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 364-radius else ratio 364-radius) ∧
    (if s then 2/ratio 364+radius else ratio 364+radius) ≤ ((Case1783.input364.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 364 ≤ 1024)]
  cases s <;> decide +kernel

private theorem widenIndex569 (s : Bool) :
    ((Case1783.input569.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 569-radius else ratio 569-radius) ∧
    (if s then 2/ratio 569+radius else ratio 569+radius) ≤ ((Case1783.input569.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 569 ≤ 1024)]
  cases s <;> decide +kernel

private theorem widenIndex845 (s : Bool) :
    ((Case1783.input845.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 845-radius else ratio 845-radius) ∧
    (if s then 2/ratio 845+radius else ratio 845+radius) ≤ ((Case1783.input845.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 845 ≤ 1024)]
  cases s <;> decide +kernel

private theorem widenIndex889 (s : Bool) :
    ((Case1783.input889.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 889-radius else ratio 889-radius) ∧
    (if s then 2/ratio 889+radius else ratio 889+radius) ≤ ((Case1783.input889.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 889 ≤ 1024)]
  cases s <;> decide +kernel

private theorem widenIndex933 (s : Bool) :
    ((Case1783.input933.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 933-radius else ratio 933-radius) ∧
    (if s then 2/ratio 933+radius else ratio 933+radius) ≤ ((Case1783.input933.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 933 ≤ 1024)]
  cases s <;> decide +kernel

theorem no_integer_window {a e : ℕ} {P : Finset ℕ} (pp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (mandatory : mandatoryCore .present1783⊆P) : ¬RepeatedSource257.HasLayerTenWindow P := by
  intro h
  obtain ⟨T,_,disj,all,closed,edge,D,dl,du,window⟩ := orient_window h (fun p hp=>(pp p hp).1.pos)
  let F := fibreSide P T
  let X (t : ℕ) (s : Bool) := (F s).filter (·≤t)
  have assign (t : ℕ) (ht : 5000 ≤ t) : ∀g∈groups,∃s,∀p∈g,p∈X t s := by
    intro g hg
    exact component_assignment t (chains g hg) (fun p hp=>⟨mandatory (inside g hg p hp).1,
      (inside g hg p hp).2.trans ht⟩) edge
  have af : ∀g∈groups,∃s,∀p∈g,p∈F s := by
    intro g hg
    obtain ⟨s,hs⟩ := assign 5000 le_rfl g hg
    exact ⟨s,fun p hp=>(mem_filter.mp (hs p hp)).1⟩
  have ds := candidates dl du (plausible_of_assignment groups mass_rows af (window false).2 (window true).2)
  simp only [remaining,JointNatScreen.rem1783,List.mem_cons,List.not_mem_nil,or_false] at ds
  have inventory (t : ℕ) (ht : t ≤ (data .present1783).T) : ∀p∈P,p ≤ t → p∈cutPool t := by
    simpa only [cutPool,pool_eq,atCut] using balance_coverage .present1783 pp bal mandatory ht
  have ordinary : ∀p∈P,p.Prime ∧ p≠2 := fun p hp=>⟨(pp p hp).1,(pp p hp).2.1⟩
  have core (q : ℕ) (pr : q.Prime) (dv : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp (pr.dvd_of_dvd_pow dv))
  obtain ⟨shift,_,uniq,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts ordinary core bal
  have down (t : ℕ) (s : Bool) : ∀p∈X t s,∀c∈arcs.get p,c∈X t s := by
    intro p hp q hq
    obtain ⟨pf,cut⟩ := mem_filter.mp hp
    obtain ⟨pr,q2,q257,small,dv⟩ := edge_prime p q hq
    have qp := shift q pr q2 (by simpa using q257) p (all s pf) dv
    exact mem_filter.mpr ⟨closed s p pf q qp dv,small.trans cut⟩
  have unique (t : ℕ) (s r : Bool) : ∀v∈X t s,∀p∈X t r,∀c∈arcs.get v,c∈arcs.get p → v=p := by
    intro v hv p hp c hc hd
    obtain ⟨pr,c2,cz,_,cv⟩ := edge_prime v c hc
    exact uniq c pr c2 (by simpa using cz) v (all s (mem_filter.mp hv).1) p
      (all r (mem_filter.mp hp).1) cv (edge_prime p c hd).2.2.2.2
  have listed100000000 : ∀p∈P,p ≤ 100000000 → p∈Case1783.pool100000000.map Label.value := by
    rw [JointListed1783.projected100000000]
    exact inventory 100000000 (by decide)
  have ls100000000 (s : Bool) : ∀p∈X 100000000 s,p∈Case1783.pool100000000.map Label.value :=
    fun p hp=>listed100000000 p (all s (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have listed10000000000000 : ∀p∈P,p ≤ 10000000000000 → p∈Case1783.pool10000000000000.map Label.value := by
    rw [JointListed1783.projected10000000000000]
    exact inventory 10000000000000 (by decide)
  have ls10000000000000 (s : Bool) : ∀p∈X 10000000000000 s,p∈Case1783.pool10000000000000.map Label.value :=
    fun p hp=>listed10000000000000 p (all s (mem_filter.mp hp).1) (mem_filter.mp hp).2
  rcases ds with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply ListEuler.reject (I:=Case1783.input44) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case1783.trace44 Case1783.accepted44
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex44 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex44 s).2⟩
    · intro s v l hl hit here
      exact JointListed1783.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed1783.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case1783.input320) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case1783.trace320 Case1783.accepted320
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex320 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex320 s).2⟩
    · intro s v l hl hit here
      exact JointListed1783.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed1783.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case1783.input364) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case1783.trace364 Case1783.accepted364
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex364 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex364 s).2⟩
    · intro s v l hl hit here
      exact JointListed1783.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed1783.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case1783.input569) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case1783.trace569 Case1783.accepted569
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex569 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex569 s).2⟩
    · intro s v l hl hit here
      exact JointListed1783.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed1783.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case1783.input845) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_10000000000000 _ groups Case1783.trace845 Case1783.accepted845
      (assign 10000000000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed10000000000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex845 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex845 s).2⟩
    · intro s v l hl hit here
      exact JointListed1783.above10000000000000_sound (ls10000000000000 s) (down 10000000000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed1783.clash10000000000000_sound (ls10000000000000 r) (down 10000000000000 r) (unique 10000000000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case1783.input889) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case1783.trace889 Case1783.accepted889
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex889 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex889 s).2⟩
    · intro s v l hl hit here
      exact JointListed1783.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed1783.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case1783.input933) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case1783.trace933 Case1783.accepted933
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex933 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex933 s).2⟩
    · intro s v l hl hit here
      exact JointListed1783.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed1783.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
end JointSearch.Arm1783
end

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem split_1783_residue {e : ℕ} (h : e%2048=1024) :
    32 ≤ e ∧ e=1024*(2*(e/2048)+1) := by omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem Official1783Bound.of_no_window
    (kill : ∀ {a e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) →
      (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p) →
      JointOuterInventory.mandatoryCore .present1783⊆P → ¬RepeatedSource257.HasLayerTenWindow P) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2.H1 := by
  classical
  refine ⟨39,?_⟩
  intro n hn rep _ _ ha24 d3 d5 d7 d13 d19 d31 d37 d61 d127 d151 d223 d1783 gap _ residue
  by_cases small : padicValNat 2 n ≤ 39
  · exact small
  exfalso
  have a40 : 40 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact Nat.lt_of_not_ge small
  obtain ⟨zd,simple⟩ := simple_of_unique_repeated hn.2.ne' rep
  have zp : Nat.Prime 257 := by norm_num
  obtain ⟨pp,bal⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩)
    (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun p=>p∉({257}:Finset ℕ))
  have ordinary {p : ℕ} (pr : p.Prime) (p2 : p≠2) (pz : p≠257) (hd : p∣n) : p∈P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pr,hd,hn.2.ne'⟩⟩,by simpa using pz⟩
  have divides {p : ℕ} (hp : p∈P) : p∣n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)
  have req : Support1783.required⊆P := by
    intro p hp
    simp only [Support1783.required,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply ordinary (by norm_num) (by decide) (by decide) <;> assumption
  have nz607 : ¬607∣n := fun d=>by
    have := gap 607 (by norm_num) (by decide) (by decide) d (by decide)
    exact (by decide : ¬651 ≤ 607) this
  have banned : ∀q∈Support1783.forbidden,q∉P := by
    intro q hq hp
    have hd := divides hp
    have ne : q≠257 := by simpa using (mem_filter.mp hp).2
    simp only [Support1783.forbidden,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
  let u := 2*(n.factorization 257 / 2048)+1
  have hu : Odd u := ⟨n.factorization 257 / 2048,rfl⟩
  obtain ⟨e32,eu⟩ := split_1783_residue residue
  change n.factorization 257=1024*u at eu
  obtain ⟨h991,h4111⟩ := Support1783.forced (a:=n.factorization 2) (e:=n.factorization 257) (P:=P) pp bal ((by decide : 24 ≤ 40).trans a40) e32 req banned
  have core : JointOuterInventory.mandatoryCore .present1783 ⊆ P := by
    intro p hp
    have unpack : ∀q∈JointOuterInventory.mandatoryCore .present1783,
        q∈Support1783.required ∨ q=991 ∨ q=4111 := by decide +kernel
    rcases unpack p hp with h|rfl|rfl
    · exact req h
    · exact h991
    · exact h4111
  exact kill (a:=n.factorization 2) (e:=n.factorization 257) (P:=P) (fun p h=>⟨(pp p h).1,(pp p h).2,
    by simpa using (mem_filter.mp h).2⟩) bal core (RepeatedSource257.official_layer_ten hn rep a40 hu eu)

theorem source_solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2.H1 :=
  Official1783Bound.of_no_window JointSearch.Arm1783.no_integer_window

/-- The descendant adds only the final finite-set existence premise, which the
merged parent bound does not need. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H1_R1.H2 := by
  obtain ⟨A, hA⟩ := source_solution
  refine ⟨A, ?_⟩
  intro n hn rep hsq hS ha24 d3 d5 d7 d13 d19 d31 d37 d61 d127 d151 d223 d1783 gap hsmall residue extra
  exact hA n hn rep hsq hS ha24 d3 d5 d7 d13 d19 d31 d37 d61 d127 d151 d223 d1783 gap hsmall residue
