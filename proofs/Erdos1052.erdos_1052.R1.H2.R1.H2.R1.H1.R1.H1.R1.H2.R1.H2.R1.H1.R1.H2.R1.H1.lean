import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
# Two repeated primes in the sixth Fermat branch

Under @zarnab222-dev's H1 in #46370 the set of repeated odd primes has two
elements, 67280421310721 and either 137089 or 274177. We use the simple primes
from @sanchan's #24201 and the forest bounds from @jaredsaintaubin's #39881.
A finite computation separates all eligible simple-prime products
through four billion from two. The product of all remaining factors
is too small to bridge the gap. Thus zero is an exponent bound.
-/

/- The two-prime supplier-forest estimate is the proof of @jaredsaintaubin's
Window1052.pairForestTail in #39881, with the distinguished prime generalized
from 65537. Its imported forestLeafBound credits @computerfreak97, note 201774. -/
namespace SparsePairActual
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052

theorem forest_tail (P F : Finset ℕ) {B z y count : ℕ} (zp : z.Prime) (yp : y.Prime) (yz : y≠z)
    (data : ∀p∈P, p.Prime ∧ p≠2 ∧ B<p) (fcard : F.card ≤ count)
    (cover : ∀p∈P, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r=z ∨ r=y ∨ r∈P∪F)
    (unique : ∀p∈P, ∀q∈P, ∀r∈P∪F, r∣p+1 → r∣q+1 → p=q)
    {b : ℚ} (budget : 2*(count:ℚ)/(B+1) + 12/((B:ℚ)+1) +
      2*((z:ℚ)/(z-1)*y/(y-1)-1-1/z-1/y) ≤ b) (small : b<1) :
    (∏p∈P, (1+1/(p:ℚ)))*(1-b)≤1 := by
  let child (A : Finset ℕ) (p : ℕ) : Prop := ∃r∈A, r∣p+1
  let pick (A : Finset ℕ) (p : ℕ) := if h : child A p then h.choose else 0
  have spec {A : Finset ℕ} {p : ℕ} (h : child A p) : pick A p∈A ∧ pick A p∣p+1 := by
    dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec
  have inject {A T : Finset ℕ} (hA : A⊆P∪F) (hT : T⊆P) (hc : ∀p∈T,child A p) :
      Set.InjOn (pick A) T := by
    intro p hp q hq he
    have cp := spec (hc p hp)
    have cq := spec (hc q hq)
    exact unique p (hT hp) q (hT hq) _ (hA cp.1) cp.2 (he ▸ cq.2)
  let I := P.filter (child P)
  let L := P \ I
  let K := L.filter (child F)
  let H := L \ K
  have sI : I⊆P := Finset.filter_subset _ _
  have sL : L⊆P := Finset.sdiff_subset
  have sK : K⊆L := Finset.filter_subset _ _
  have sH : H⊆L := Finset.sdiff_subset
  have ic (p : ℕ) (hp : p∈I) : child P p := (Finset.mem_filter.1 hp).2
  have kc (p : ℕ) (hp : p∈K) : child F p := (Finset.mem_filter.1 hp).2
  have kcard := (Finset.card_le_card_of_injOn (pick F) (fun p hp => (spec (kc p hp)).1)
    (inject Finset.subset_union_right (sK.trans sL) kc)).trans fcard
  have kcharge : (∑p∈K,2/((p:ℚ)+1)) ≤ 2*(count:ℚ)/(B+1) := by
    have per (p : ℕ) (hp : p∈K) : (2:ℚ)/(p+1) ≤ 2/(B+1) := by
      have h : (B:ℚ) < p := by exact_mod_cast (data p (sL (sK hp))).2.2
      exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
    calc
      _ ≤ ∑ _p∈K, (2:ℚ)/(B+1) := Finset.sum_le_sum per
      _ = (K.card:ℚ)*(2/(B+1)) := by simp
      _ ≤ (count:ℚ)*(2/(B+1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast kcard) (by positivity)
      _ = _ := by ring
  have far {p : ℕ} (hp : p∈H) : p∈P := sL (sH hp)
  have pure (p : ℕ) (hp : p∈H) (r : ℕ) (hr : r.Prime) (r2 : r≠2) (d : r∣p+1) :
      r=z ∨ r=y := by
    obtain ⟨hpL,nK⟩ := Finset.mem_sdiff.1 hp
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.1 hpL
    rcases cover p hpP r hr r2 d with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    rcases Finset.mem_union.1 h with h|h
    · exact (nI (Finset.mem_filter.2 ⟨hpP,r,h,d⟩)).elim
    · exact (nK (Finset.mem_filter.2 ⟨hpL,r,h,d⟩)).elim
  have charge := twoPrimeLeafCharge H (B:=B) zp yp yz.symm
    (fun p hp => (data p (far hp)).2.2)
    (fun p hp => (data p (far hp)).1.eq_two_or_odd.resolve_left (data p (far hp)).2.1) pure
  have total : (∑p∈L,2/((p:ℚ)+1)) ≤ b := by
    have split : (∑p∈H,2/((p:ℚ)+1)) + (∑p∈K,2/((p:ℚ)+1)) = ∑p∈L,2/((p:ℚ)+1) := Finset.sum_sdiff sK
    rw [←split]
    linarith only [charge,kcharge,budget]
  have forest := forestLeafBound P I sI (pick P) (fun p hp => (data p hp).1.two_le)
    (fun p hp => (spec (ic p hp)).1) (inject Finset.subset_union_left sI ic)
    (fun p hp =>
      let ch := spec (ic p hp)
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (data _ ch.1).1 (data _ ch.1).2.1
        (data p (sI hp)).1 (data p (sI hp)).2.1 ch.2) total small
  have weq : (∏p∈P,(1+1/(p:ℚ))) = ∏p∈P,((p:ℚ)+1)/p := by
    apply Finset.prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (data p hp).1.ne_zero
    field_simp
  rwa [weq]
theorem scalar_bound {y : ℕ} (hy : y=137089 ∨ y=274177) :
    (1+1/(2:ℚ)^48)*(1+1/(y:ℚ)^2)*(1+1/(67280421310721:ℚ)^2) <
    (1+(if y=137089 then 9/1000000000 else 14/10000000 : ℚ)) *
    (1-(2*(if y=137089 then 9 else 6 : ℚ)/(4000000000+1)+12/(4000000000+1)+
      2*((67280421310721:ℚ)/(67280421310721-1)*(y:ℚ)/(y-1)-1-1/67280421310721-1/y))) := by
  rcases hy with rfl|rfl <;> norm_num

end SparsePairActual

/- Algebraic interface for the two-repeater support check. -/
open scoped BigOperators
namespace SparsePairActual
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)
abbrev Q : ℕ := 67280421310721
abbrev T : ℕ := 4000000000
abbrev smallCore : Finset ℕ := {3,5,7,19,31,223,607,3967,7933,19423}
abbrev slots : Finset ℕ := {223,7933,19423}
abbrev ratio (s : Finset ℕ) : ℚ := ∏ p∈s, (1+1/(p:ℚ))
noncomputable def freeSlots (X : Finset ℕ) : Finset ℕ := (slots∪X).filter (fun r => ∀ p∈X, ¬r∣p+1)

theorem core_value : ratio smallCore = 68719476736/34360432957 := by norm_num [ratio,smallCore,Finset.prod_insert]
theorem coreData : ∀ p∈smallCore, Nat.Prime p ∧ p≠2 ∧ p<49468 := by
  intro p hp
  simp only [smallCore, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
private theorem live_in : slots⊆smallCore := by decide
private theorem spent : ∀ r∈smallCore, r∉slots → ∃ p ∈ smallCore, r∣p+1 := by
  intro r hr h
  simp only [smallCore,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
    | exact (h (by decide)).elim
    | exact ⟨5,by decide,by decide⟩
    | exact ⟨19,by decide,by decide⟩
    | exact ⟨223,by decide,by decide⟩
    | exact ⟨607,by decide,by decide⟩
    | exact ⟨3967,by decide,by decide⟩
    | exact ⟨19423,by decide,by decide⟩
    | exact ⟨7933,by decide,by decide⟩

/- Extract the exact rational balance used by the path argument, as in #43304. -/
theorem exact_balance {a K K' : ℕ} {P : Finset ℕ} (hK : 0<K)
    (hpos : ∀p∈P,0<p)
    (E : (2 ^ a + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * K * ∏ p ∈ P, p) :
    (1+1/(2:ℚ)^a)*((K':ℚ)/K)*ratio P=2 := by
  have hKq : (0:ℚ)<K := by exact_mod_cast hK
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ a + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (a + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  unfold ratio
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

/- Finite-support interface used by the final exhaustive check. -/
def CheckedLow (y : ℕ) : Prop :=
  ∀ X : Finset ℕ,
    (∀ q∈X, q.Prime ∧ 49468≤q ∧ q≤T ∧ q%3=1) →
    (∀ q∈X, ∀r:ℕ, r.Prime → r≠2 → r∣q+1 → r=y ∨ r∈slots ∨ r∈X) →
    (∀ q∈X, ∀r:ℕ, r.Prime → r≠2 → r≠y → ¬r^2∣q+1) →
    (∀ p∈X, ∀q∈X, ∀r∈slots∪X, r∣p+1 → r∣q+1 → p=q) →
    (y=137089 → 274177∈X) →
    (68719476736/34360432957:ℚ)*ratio X ≤ 2 →
    (68719476736/34360432957:ℚ)*ratio X ≤ 2/(1+(if y=137089 then 9/1000000000 else 14/10000000 : ℚ)) ∧
      (freeSlots X).card ≤ (if y=137089 then 9 else 6)

def TailFor (y : ℕ) : Prop :=
  ∀ H F : Finset ℕ,
    (∀p∈H, p.Prime ∧ p≠2 ∧ T<p) →
    F.card≤(if y=137089 then 9 else 6) →
    (∀p∈H, ∀r:ℕ,r.Prime → r≠2 → r∣p+1 → r=Q ∨ r=y ∨ r∈H∪F) →
    (∀p∈H, ∀q∈H, ∀r∈H∪F, r∣p+1 → r∣q+1 → p=q) →
    (1+1/(2:ℚ)^48)*(1+1/(y:ℚ)^2)*(1+1/(Q:ℚ)^2)*ratio H <
       1+(if y=137089 then 9/1000000000 else 14/10000000 : ℚ)

/- An ordinary supplier used by a lower successor is unavailable across the cut.
Each nonroot chooses one used ordinary supplier, and the chosen suppliers are distinct. -/
theorem free_card (X : Finset ℕ)
    (hu : ∀p∈X, ∀q∈X, ∀r∈slots∪X, r∣p+1 → r∣q+1 → p=q) :
    (freeSlots X).card ≤ 3+(X.filter (fun p => ∀r∈slots∪X, ¬r∣p+1)).card := by
  let G := slots∪X
  let R := X.filter (fun p => ∀r∈G, ¬r∣p+1)
  let I := X\R
  let F := freeSlots X
  have gcard : G.card ≤ 3+X.card := by
    have e : slots.card=3 := by decide
    simpa only [G,e] using Finset.card_union_le slots X
  have ir : R⊆X := Finset.filter_subset _ _
  have fg : F⊆G := Finset.filter_subset _ _
  have ex (p : ℕ) (hp : p∈I) : ∃r∈G, r∣p+1 := by
    obtain ⟨hx,hr⟩ := Finset.mem_sdiff.1 hp
    by_contra! h
    exact hr (Finset.mem_filter.2 ⟨hx,h⟩)
  let f (p : ℕ) := if h : p∈I then (ex p h).choose else 0
  have spec (p : ℕ) (hp : p∈I) : f p∈G ∧ f p∣p+1 := by simpa [f,hp] using (ex p hp).choose_spec
  have bound : I.card ≤ (G\F).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      refine Finset.mem_sdiff.2 ⟨(spec p hp).1, fun h => ?_⟩
      exact (Finset.mem_filter.1 h).2 p (Finset.mem_sdiff.1 hp).1 (spec p hp).2
    · intro p hp q hq eq
      exact hu p (Finset.mem_sdiff.1 hp).1 q (Finset.mem_sdiff.1 hq).1 _ (spec p hp).1
        (spec p hp).2 (eq ▸ (spec q hq).2)
  change (X\R).card ≤ (G\F).card at bound
  rw [Finset.card_sdiff_of_subset ir,Finset.card_sdiff_of_subset fg] at bound
  have ar := Finset.card_le_card ir
  have af := Finset.card_le_card fg
  change F.card ≤ 3+R.card
  omega

end SparsePairActual
namespace SparsePairActual
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)

theorem state_excluded {a K K' y : ℕ} {P : Finset ℕ}
    (hy : y=137089 ∨ y=274177)
    (hp : ∀p∈P,p.Prime ∧ p≠2) (sep : ∀p∈P,p≠Q ∧ p≠y)
    (hK : ∀r:ℕ,r.Prime → r∣K → r∈({Q,y}:Finset ℕ))
    (hKK : K≤K') (hKr : (K':ℚ)/K≤(1+1/(y:ℚ)^2)*(1+1/(Q:ℚ)^2))
    (ha : 48≤a) (hcore : smallCore⊆P)
    (gap : ∀p∈P,p<49468 → p∈smallCore)
    (req : y=137089 → 274177∈P)
    (E : (2 ^ a + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * K * ∏ p ∈ P, p)
    (fin : CheckedLow y) (analytic : TailFor y) : False := by
  obtain ⟨closure,_,unique,_,_,square,_,_⟩ := facts hp hK E
  let X := (P\smallCore).filter (·≤T)
  let H := P.filter (T<·)
  have xm {p} (h : p∈X) : p∈P ∧ p∉smallCore ∧ p≤T := by
    obtain ⟨s,b⟩ := Finset.mem_filter.1 h
    exact ⟨(Finset.mem_sdiff.1 s).1,(Finset.mem_sdiff.1 s).2,b⟩
  have xb {p} (h : p∈P) (f : p∉smallCore) (b : p≤T) : p∈X :=
    Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨h,f⟩,b⟩
  have hm {p} (h : p∈H) : p∈P ∧ T<p := Finset.mem_filter.1 h
  have all {p} (h : p∈P) : p∈H ∨ p∈smallCore ∨ p∈X := by
    by_cases b : T<p
    · exact Or.inl (Finset.mem_filter.2 ⟨h,b⟩)
    by_cases c : p∈smallCore
    · exact Or.inr (Or.inl c)
    · exact Or.inr (Or.inr (xb h c (by omega)))
  have pool {p} (h : p∈slots∪X) : p∈P := by
    rcases Finset.mem_union.1 h with h|h
    · exact hcore (live_in h)
    · exact (xm h).1
  have outside {r} (h : r∈P) : r∉({Q,y}:Finset ℕ) := by simpa [(sep r h).1,(sep r h).2]
  have one {p q r} (pP : p∈P) (qP : q∈P) (rP : r∈P) (d : r∣p+1) (e : r∣q+1) : p=q :=
    unique r (hp r rP).1 (hp r rP).2 (outside rP) p pP q qP d e
  have slots_if {p r} (pP : p∈P) (nc : p∉smallCore) (hr : r∈smallCore) (hd : r∣p+1) : r∈slots := by
    by_contra h
    obtain ⟨q,hq,e⟩ := spent r hr h
    exact nc ((one pP (hcore hq) (hcore hr) hd e) ▸ hq)
  have xdata (p : ℕ) (h : p∈X) : p.Prime ∧ 49468≤p ∧ p≤T ∧ p%3=1 := by
    obtain ⟨pP,nc,le⟩ := xm h
    have hi : 49468≤p := by by_contra! lh; exact nc (gap p pP lh)
    have nd : ¬3∣p := by
      intro d
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p pP).1).1 d
      omega
    have ns : ¬3∣p+1 := by
      intro d
      have e := one pP (hcore (by decide : 5∈smallCore)) (hcore (by decide : 3∈smallCore)) d (by decide)
      omega
    exact ⟨(hp p pP).1,hi,le,by omega⟩
  have lsrc (p : ℕ) (h : p∈X) (r : ℕ) (pr : r.Prime) (r2 : r≠2) (d : r∣p+1) : r=y ∨ r∈slots ∨ r∈X := by
    by_cases ry : r=y
    · exact Or.inl ry
    have le := Nat.le_of_dvd (by omega : 0<p+1) d
    have rp : r≤p := by
      have prime := (xdata p h).1
      by_contra! lt
      obtain rfl : r=p+1 := by omega
      rcases prime.eq_two_or_odd with eq|odd
      · have := (xdata p h).2.1; omega
      · rcases pr.eq_two_or_odd with eq|odd' <;> omega
    have rT := rp.trans (xm h).2.2
    have rq : r≠Q := by unfold T at rT; unfold Q; omega
    have rP := closure r pr r2 (by simp [rq,ry]) p (xm h).1 d
    by_cases c : r∈smallCore
    · exact Or.inr (Or.inl (slots_if (xm h).1 (xm h).2.1 c d))
    · exact Or.inr (Or.inr (xb rP c rT))
  have lsq (p : ℕ) (h : p∈X) (r : ℕ) (pr : r.Prime) (r2 : r≠2) (ry : r≠y) : ¬r^2∣p+1 := by
    intro sq
    have d : r∣p+1 := (dvd_pow_self r (by decide : 2≠0)).trans sq
    have le := Nat.le_of_dvd (by omega : 0<p+1) d
    have pT := (xm h).2.2
    have rq : r≠Q := by unfold T at pT; unfold Q; omega
    exact square r pr r2 (by simp [rq,ry]) p (xm h).1 (by simpa only [pow_two] using sq)
  have lu (p : ℕ) (pX : p∈X) (q : ℕ) (qX : q∈X) (r : ℕ) (rf : r∈slots∪X) := one (xm pX).1 (xm qX).1 (pool rf)
  have hreq (e : y=137089) : 274177∈X := xb (req e) (by decide) (by decide)
  have parts : P = (smallCore∪X)∪H := by
    ext p
    simp only [Finset.mem_union]
    constructor
    · intro hp'
      rcases all hp' with h|h|h <;> tauto
    · rintro ((h|h)|h)
      · exact hcore h
      · exact (xm h).1
      · exact (hm h).1
  have dis : Disjoint smallCore X := Finset.disjoint_left.2 (fun _ h x => (xm x).2.1 h)
  have dis2 : Disjoint (smallCore∪X) H := by
    apply Finset.disjoint_left.2
    intro p lh bh
    have big := (hm bh).2
    rcases Finset.mem_union.1 lh with c|x
    · have := (coreData p c).2.2; unfold T at big; omega
    · exact (Nat.not_lt_of_ge (xm x).2.2) big
  have rparts : ratio P = ratio smallCore*ratio X*ratio H := by
    conv_lhs => rw [parts]
    simp only [ratio,Finset.prod_union dis2,Finset.prod_union dis]
  have kp : 0<K := by
    by_contra! hz
    obtain rfl : K=0 := by omega
    have imp := hK 2 Nat.prime_two (dvd_zero _)
    rcases hy with rfl|rfl <;> norm_num [Q] at imp
  have eq := exact_balance kp (fun p h => (hp p h).1.pos) E
  rw [rparts,core_value] at eq
  have kqp : (0:ℚ)<K := by exact_mod_cast kp
  have kr1 : (1:ℚ)≤K'/ (K:ℚ) := (one_le_div kqp).2 (by exact_mod_cast hKK)
  have bin1 : (1:ℚ)≤1+1/(2:ℚ)^a := le_add_of_nonneg_right (by positivity)
  have hh1 : 1≤ratio H := Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
  have nn : 0≤ratio X := Finset.prod_nonneg (fun p _ => by positivity)
  have lownn : (0:ℚ)≤(68719476736/34360432957)*ratio X := by positivity
  have least : (68719476736/34360432957:ℚ)*ratio X ≤ 2 := by
    rw [←eq]
    calc
      _ ≤ (68719476736/34360432957:ℚ)*ratio X*ratio H := le_mul_of_one_le_right lownn hh1
      _ ≤ _ := le_mul_of_one_le_left (mul_nonneg lownn (by linarith)) (one_le_mul_of_one_le_of_one_le bin1 kr1)
  obtain ⟨mlow,fcard⟩ := fin X xdata lsrc lsq lu hreq least
  have hd (p : ℕ) (pH : p∈H) : p.Prime ∧ p≠2 ∧ T<p := ⟨(hp p (hm pH).1).1,(hp p (hm pH).1).2,(hm pH).2⟩
  have hc (p : ℕ) (pH : p∈H) (r : ℕ) (pr : r.Prime) (r2 : r≠2) (d : r∣p+1) : r=Q ∨ r=y ∨ r∈H∪freeSlots X := by
    by_cases rz : r=Q
    · exact Or.inl rz
    by_cases ry : r=y
    · exact Or.inr (Or.inl ry)
    have rP := closure r pr r2 (by simp [rz,ry]) p (hm pH).1 d
    have nb : p∉smallCore := fun h => by have := (coreData p h).2.2; have := (hm pH).2; unfold T at this; omega
    by_cases big : T<r
    · exact Or.inr (Or.inr (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨rP,big⟩)))
    have rf : r∈slots∪X := by
      by_cases c : r∈smallCore
      · exact Finset.mem_union_left _ (slots_if (hm pH).1 nb c d)
      · exact Finset.mem_union_right _ (xb rP c (by omega))
    right; right
    apply Finset.mem_union_right
    refine Finset.mem_filter.2 ⟨rf,?_⟩
    intro q qX dq
    have e := one (hm pH).1 (xm qX).1 rP d dq
    have := (hm pH).2; have := (xm qX).2.2
    omega
  have hu (p : ℕ) (pH : p∈H) (q : ℕ) (qH : q∈H) (r : ℕ) (rf : r∈H∪freeSlots X) :=
    one (hm pH).1 (hm qH).1 (by
      rcases Finset.mem_union.1 rf with h|h
      · exact (hm h).1
      · exact pool (Finset.mem_filter.1 h).1)
  have high := analytic H (freeSlots X) hd fcard hc hu
  let delta : ℚ := 1+(if y=137089 then 9/1000000000 else 14/10000000 : ℚ)
  have dp : 0<delta := by dsimp [delta]; split <;> norm_num
  have bp : (1:ℚ)+1/(2:ℚ)^a ≤ 1+1/(2:ℚ)^48 := by
    gcongr <;> norm_num
  have bcore := mul_le_mul bp hKr (by positivity) (by positivity)
  have btail : ((1+1/(2:ℚ)^a)*((K':ℚ)/K))*ratio H < delta := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right bcore (by linarith : (0:ℚ)≤ratio H))
    simpa [mul_assoc,delta] using high
  have scale : delta*((68719476736/34360432957:ℚ)*ratio X) ≤ 2 := by
    have res := (le_div_iff₀ dp).1 mlow
    simpa only [mul_comm] using res
  have lowpos : (0:ℚ)<(68719476736/34360432957:ℚ)*ratio X := by
    have : 0<ratio X := Finset.prod_pos (fun p _ => by positivity)
    positivity
  have bad := (mul_lt_mul_of_pos_right btail lowpos).trans_le scale
  linarith only [eq,bad]
end SparsePairActual

namespace SparsePairFinite
open scoped BigOperators

abbrev cutoff : ℕ := 4000000000
abbrev live : Finset ℕ := {223,7933,19423}

def walk (leaf : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], v => if v ≤ cutoff + 1 then leaf v else true
  | r :: ds, v => if v ≤ cutoff + 1 then walk leaf ds v && walk leaf ds (v*r) else true

theorem walk_sound (leaf : ℕ → Bool) (ds : List ℕ) (hs : ∀ r ∈ ds, 0 < r) (v : ℕ)
    (ok : walk leaf ds v = true) {U : Finset ℕ} (hU : ∀ r ∈ U, r ∈ ds)
    (hb : v * (∏ r ∈ U, r) ≤ cutoff + 1) : leaf (v * (∏ r ∈ U, r)) = true := by
  have hpos : 0 < ∏ r ∈ U, r := Finset.prod_pos (fun r hr => hs r (hU r hr))
  have hv : v ≤ cutoff+1 := (Nat.le_mul_of_pos_right _ hpos).trans hb
  induction ds generalizing v U with
  | nil =>
    have : U = ∅ := Finset.eq_empty_iff_forall_notMem.2 (fun r hr => by simpa using hU r hr)
    subst U
    simpa [walk,hv] using ok
  | cons r ds ih =>
    simp only [walk,if_pos hv,Bool.and_eq_true] at ok
    have hd : ∀ w ∈ ds, 0 < w := fun w hw => hs w (List.mem_cons_of_mem _ hw)
    by_cases hr : r ∈ U
    · have sub : ∀ w ∈ U.erase r, w ∈ ds := by
        intro w hw
        exact (List.mem_cons.1 (hU w (Finset.mem_of_mem_erase hw))).resolve_left (Finset.ne_of_mem_erase hw)
      have eqn : v * (∏ w ∈ U,w) = v*r * (∏ w ∈ U.erase r,w) := by
        rw [← Finset.mul_prod_erase U (fun w => w) hr, mul_assoc]
      rw [eqn] at hb ⊢
      exact ih hd (v*r) ok.2 sub hb (Finset.prod_pos (fun w hw => hd w (sub w hw)))
        ((Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun w hw => hd w (sub w hw)))).trans hb)
    · have sub : ∀ w ∈ U, w ∈ ds := by
        intro w hw
        exact (List.mem_cons.1 (hU w hw)).resolve_left (by rintro rfl; exact hr hw)
      exact ih hd v ok.1 sub hb hpos hv

def leaf (cat : List ℕ) (bank v : ℕ) : Bool :=
  let p := v-1
  decide (p ∈ cat ∨ p < 49468 ∨ p % 3 ≠ 1 ∨ 1 < Nat.gcd bank p ∧ Nat.gcd bank p < p)

theorem leaf_sound {cat : List ℕ} {bank p : ℕ} (ok : leaf cat bank (p+1) = true)
    (hp : p.Prime) (lo : 49468 ≤ p) (mod3 : p % 3 = 1) : p ∈ cat := by
  simp only [leaf,Nat.add_sub_cancel,decide_eq_true_eq] at ok
  rcases ok with h|h|h|⟨h1,h2⟩
  · exact h
  · omega
  · contradiction
  · rcases (Nat.dvd_prime hp).1 (Nat.gcd_dvd_right bank p) with h|h <;> omega

theorem catalogue_of_check {y bank : ℕ} {X : Finset ℕ} {cat ds : List ℕ}
    (hds : ∀ r ∈ ds, 0 < r) (hy : y∈ds) (hy2 : cutoff+1 < y^2)
    (hlive : ∀ r∈live,r∈ds) (hcat : ∀ r∈cat,r∈ds)
    (ok : (List.range 33).all (fun j => walk (leaf cat bank) ds (2^j)) = true)
    (hp : ∀ q∈X, q.Prime ∧ 49468 ≤ q ∧ q ≤ cutoff ∧ q%3=1)
    (src : ∀ q∈X, ∀ r, r.Prime → r ≠ 2 → r ∣ q+1 → r=y ∨ r∈live ∨ r∈X)
    (sq : ∀ q∈X, ∀ r, r.Prime → r ≠ 2 → r ≠ y → ¬ r^2 ∣ q+1) :
    ∀ q∈X, q∈cat := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    obtain ⟨pr,lo,hi,mod3⟩ := hp q hq
    obtain ⟨j,u,hu,eqn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero q) 2 (by decide)
    change q+1 = 2^j*u at eqn
    have ud : u ∣ q+1 := by rw [eqn]; exact dvd_mul_left u (2^j)
    have up : 0<u := by by_contra! h; obtain rfl := Nat.eq_zero_of_le_zero h; simp at eqn
    have sf : Squarefree u := Nat.squarefree_iff_prime_squarefree.2 (by
      intro r rp hr
      have rq : r^2 ∣ q+1 := (by simpa [pow_two] using hr.trans ud)
      have ru : r∣u := (dvd_mul_right r r).trans hr
      by_cases e : r=2
      · exact hu (e ▸ ru)
      by_cases e : r=y
      · subst r; have := Nat.le_of_dvd (Nat.succ_pos q) rq; omega
      exact sq q hq r rp ‹r ≠ 2› e rq)
    have sub : ∀ r∈u.primeFactors, r∈ds := by
      intro r hr
      obtain ⟨rp,ru,_⟩ := Nat.mem_primeFactors.1 hr
      have r2 : r≠2 := fun e => hu (e ▸ ru)
      have rq := ru.trans ud
      rcases src q hq r rp r2 rq with e|h|h
      · simpa [e] using hy
      · exact hlive r h
      · apply hcat r (ih r _ h)
        have oddq := pr.odd_of_ne_two (by omega)
        have evenq : 2∣q+1 := by obtain ⟨k,hk⟩ := oddq; exact ⟨k+1,by omega⟩
        have both : 2*r ∣ q+1 := (Nat.coprime_primes Nat.prime_two rp).2 (Ne.symm r2) |>.mul_dvd_of_dvd_of_dvd evenq rq
        have := Nat.le_of_dvd (Nat.succ_pos q) both
        omega
    have product := Nat.prod_primeFactors_of_squarefree sf
    have powerBound : 2^j ≤ q+1 := by rw [eqn]; exact Nat.le_mul_of_pos_right _ up
    have jlt : j < 33 := by
      by_contra! h
      have too : (2:ℕ)^33 ≤ 2^j := Nat.pow_le_pow_right (by decide) h
      change q ≤ 4000000000 at hi
      norm_num at too
      omega
    have w := List.all_eq_true.1 ok j (List.mem_range.2 jlt)
    apply leaf_sound (bank:=bank) _ pr lo mod3
    rw [eqn,←product]
    exact walk_sound _ ds hds _ w sub (by rw [product,←eqn]; omega)

-- Generated numerical closures

abbrev cat137089 : List ℕ := [63463,131071,155383,274177,524287,1015423,1048573,4194271,4386847,8123383,8662657,16777183,17325313,33554167,61141693,67108351,116916223,140379103,277205023,280758271,489131767,536866807,554410111,561516541,636452863,1073733343,1108813087,2147477503,2147483647]
abbrev ds137089 : List ℕ := [223,7933,19423,63463,131071,137089,155383,274177,524287,1015423,1048573,4194271,4386847,8123383,8662657,16777183,17325313,33554167,61141693,67108351,116916223,140379103,277205023,280758271,489131767,536866807,554410111,561516541,636452863,1073733343,1108813087,2147477503,2147483647]

theorem ok137089 : (List.range 33).all (fun j => walk (leaf cat137089 275009978027558261161309479465648140848597714699896036493294501440932768632189288165) ds137089 (2^j)) = true := by decide +kernel

theorem closed137089 {X : Finset ℕ}
    (hp : ∀ q∈X, q.Prime ∧ 49468 ≤ q ∧ q ≤ cutoff ∧ q%3=1)
    (src : ∀ q∈X, ∀ r, r.Prime → r ≠ 2 → r ∣ q+1 → r=137089 ∨ r∈live ∨ r∈X)
    (sq : ∀ q∈X, ∀ r, r.Prime → r ≠ 2 → r ≠ 137089 → ¬ r^2 ∣ q+1) :
    ∀ q∈X, q∈cat137089 :=
  catalogue_of_check (ds:=ds137089) (by decide) (by decide) (by decide) (by decide) (by decide)
    ok137089 hp src sq

abbrev cat274177 : List ℕ := [63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,277205023,489131767,536866807,554410111,636452863,1073733343,1108813087,2147477503,2147483647]
abbrev ds274177 : List ℕ := [223,7933,19423,63463,131071,155383,274177,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,277205023,489131767,536866807,554410111,636452863,1073733343,1108813087,2147477503,2147483647]

theorem ok274177 : (List.range 33).all (fun j => walk (leaf cat274177 21577687357174324376686636096513360684117135207387637920791247287474815) ds274177 (2^j)) = true := by decide +kernel

theorem closed274177 {X : Finset ℕ}
    (hp : ∀ q∈X, q.Prime ∧ 49468 ≤ q ∧ q ≤ cutoff ∧ q%3=1)
    (src : ∀ q∈X, ∀ r, r.Prime → r ≠ 2 → r ∣ q+1 → r=274177 ∨ r∈live ∨ r∈X)
    (sq : ∀ q∈X, ∀ r, r.Prime → r ≠ 2 → r ≠ 274177 → ¬ r^2 ∣ q+1) :
    ∀ q∈X, q∈cat274177 :=
  catalogue_of_check (ds:=ds274177) (by decide) (by decide) (by decide) (by decide) (by decide)
    ok274177 hp src sq


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052
theorem trial {p k : ℕ} (p2 : 2≤p) (root : p < (k+1)*(k+1))
    (ok : (List.range k).all (fun i => decide (¬i+2∣p)) = true) : p.Prime := by
  apply Nat.prime_def_le_sqrt.2 ⟨p2,?_⟩
  intro m hm hs
  have sk : p.sqrt < k+1 := Nat.sqrt_lt.2 root
  have h := of_decide_eq_true (List.all_eq_true.1 ok (m-2) (List.mem_range.2 (by omega)))
  simpa only [Nat.sub_add_cancel hm] using h
theorem pr223 : Nat.Prime 223 := pairPrime223
theorem pr7933 : Nat.Prime 7933 := pairPrime7933
theorem pr19423 : Nat.Prime 19423 := pairPrime19423
theorem pr131071 : Nat.Prime 131071 := pairPrime131071
theorem pr155383 : Nat.Prime 155383 := pairPrime155383
theorem pr274177 : Nat.Prime 274177 := trial (k:=523) (by decide) (by decide) (by decide +kernel)
theorem pr524287 : Nat.Prime 524287 := pairPrime524287
theorem pr1015423 : Nat.Prime 1015423 := pairPrime1015423
theorem pr1048573 : Nat.Prime 1048573 := pairPrime1048573
theorem pr4194271 : Nat.Prime 4194271 := trial (k:=2047) (by decide) (by decide) (by decide +kernel)
theorem pr4386847 : Nat.Prime 4386847 := trial (k:=2094) (by decide) (by decide) (by decide +kernel)
theorem pr8662657 : Nat.Prime 8662657 := pairPrime8662657
theorem pr33554167 : Nat.Prime 33554167 := pairPrime33554167
theorem pr67108351 : Nat.Prime 67108351 := pairPrime67108351
theorem pr280758271 : Nat.Prime 280758271 := trial (k:=16755) (by decide) (by decide) (by decide +kernel)

theorem weight137089 {X : Finset ℕ}
    (sub : ∀q∈X, q∈cat137089)
    (src : ∀ q∈X, ∀r:ℕ, r.Prime → r≠2 → r∣q+1 → r=137089 ∨ r∈live ∨ r∈X)
    (cap : ∀ p∈X, ∀q∈X, ∀r∈live∪X, r∣p+1 → r∣q+1 → p=q)
    (m274177 : 274177∈X)
    (hi : (68719476736/34360432957:ℚ)*(∏p∈X,(1+1/(p:ℚ))) ≤ 2) :
    (68719476736/34360432957:ℚ)*(∏p∈X,(1+1/(p:ℚ))) ≤ 2/(1+(9/1000000000:ℚ)) := by
  by_contra! bad
  have floor : (10000202062003:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)) := by linarith
  have ceil : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368 := by linarith
  have absent (ns : List ℕ) (hn : ∀p∈ns,p∉X)
      (gt : let a := cat137089.filter fun p => decide (p∉ns)
            (a.map Nat.succ).prod*10000000000000 < 10000202062003*a.prod) : False :=
    belowWeightWindow X cat137089 (fun p hp => List.mem_toFinset.2 (sub p hp))
      (by decide) (by decide) 10000202062003 floor ns hn gt
  have yes (ns : List ℕ) (hp : ∀p∈ns,p∈X) (nd : ns.Nodup) (pp : ∀p∈ns,0<p)
      (gt : 34360432957*ns.prod < (ns.map Nat.succ).prod*34359738368) : False :=
    aboveWeightWindow X ceil ns hp nd pp gt
  have need {p r : ℕ} (hp : p∈X) (pr : r.Prime) (r2 : r≠2) (ry : r≠137089) (rl : r∉live) (d : r∣p+1) : r∈X :=
    ((src p hp r pr r2 d).resolve_left ry).resolve_left rl
  have clash {p t r : ℕ} (ht : t∈X) (hr : r∈live∪X) (ne : p≠t) (dp : r∣p+1) (dt : r∣t+1) : p∉X :=
    fun hp => ne (cap p hp t ht r hr dp dt)
  by_cases m63463 : 63463∈X
  ·
    by_cases m131071 : 131071∈X
    ·
      exact yes [63463,131071,274177] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide)
    ·
      by_cases m155383 : 155383∈X
      ·
        exact yes [63463,155383,274177] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide)
      ·
        by_cases m524287 : 524287∈X
        ·
          exact yes [63463,274177,524287] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide)
        ·
          have m1015423 : 1015423∉X := clash (r:=7933) m63463 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
          have m1048573 : 1048573∉X := fun h => m524287 (need h pr524287 (by decide) (by decide) (by decide) (by decide))
          have m4194271 : 4194271∉X := fun h => m131071 (need h pr131071 (by decide) (by decide) (by decide) (by decide))
          exact absent [131071,155383,524287,1015423,1048573,4194271] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
  ·
    by_cases m131071 : 131071∈X
    ·
      by_cases m155383 : 155383∈X
      ·
        by_cases m524287 : 524287∈X
        ·
          by_cases m1015423 : 1015423∈X
          ·
            exact yes [131071,155383,274177,524287,1015423] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide)
          ·
            by_cases m1048573 : 1048573∈X
            ·
              exact yes [131071,155383,274177,524287,1048573] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide)
            ·
              by_cases m4194271 : 4194271∈X
              ·
                by_cases m4386847 : 4386847∈X
                ·
                  have m8123383 : 8123383∉X := fun h => m1015423 (need h pr1015423 (by decide) (by decide) (by decide) (by decide))
                  have m8662657 : 8662657∉X := clash (r:=19423) m155383 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
                  by_cases m16777183 : 16777183∈X
                  ·
                    have m17325313 : 17325313∉X := fun h => m8662657 (need h pr8662657 (by decide) (by decide) (by decide) (by decide))
                    by_cases m33554167 : 33554167∈X
                    ·
                      by_cases m61141693 : 61141693∈X
                      ·
                        have m67108351 : 67108351∉X := clash (r:=131071) m4194271 (Finset.mem_union_right _ m131071) (by decide) (by decide) (by decide)
                        have m116916223 : 116916223∉X := clash (r:=223) m61141693 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
                        by_cases m140379103 : 140379103∈X
                        ·
                          have m277205023 : 277205023∉X := fun h => m8662657 (need h pr8662657 (by decide) (by decide) (by decide) (by decide))
                          by_cases m280758271 : 280758271∈X
                          ·
                            have m489131767 : 489131767∉X := clash (r:=223) m61141693 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
                            have m536866807 : 536866807∉X := fun h => m67108351 (need h pr67108351 (by decide) (by decide) (by decide) (by decide))
                            have m554410111 : 554410111∉X := clash (r:=223) m61141693 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
                            by_cases m561516541 : 561516541∈X
                            ·
                              have m636452863 : 636452863∉X := clash (r:=19423) m155383 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
                              by_cases m1073733343 : 1073733343∈X
                              ·
                                have m1108813087 : 1108813087∉X := clash (r:=223) m61141693 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
                                have m2147477503 : 2147477503∉X := fun h => m1048573 (need h pr1048573 (by decide) (by decide) (by decide) (by decide))
                                exact absent [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,277205023,489131767,536866807,554410111,636452863,1108813087,2147477503] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
                              ·
                                have m1108813087 : 1108813087∉X := clash (r:=223) m61141693 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
                                exact absent [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,277205023,489131767,536866807,554410111,636452863,1073733343,1108813087] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
                            ·
                              have m636452863 : 636452863∉X := clash (r:=19423) m155383 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
                              exact absent [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,277205023,489131767,536866807,554410111,561516541,636452863] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
                          ·
                            have m489131767 : 489131767∉X := clash (r:=223) m61141693 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
                            have m536866807 : 536866807∉X := fun h => m67108351 (need h pr67108351 (by decide) (by decide) (by decide) (by decide))
                            have m554410111 : 554410111∉X := clash (r:=223) m61141693 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
                            exact absent [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,277205023,280758271,489131767,536866807,554410111] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
                        ·
                          have m277205023 : 277205023∉X := fun h => m8662657 (need h pr8662657 (by decide) (by decide) (by decide) (by decide))
                          by_cases m280758271 : 280758271∈X
                          ·
                            have m489131767 : 489131767∉X := clash (r:=223) m61141693 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
                            exact absent [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,140379103,277205023,489131767] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
                          ·
                            exact absent [63463,1015423,1048573,8123383,8662657,17325313,67108351,116916223,140379103,277205023,280758271] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
                      ·
                        have m67108351 : 67108351∉X := clash (r:=131071) m4194271 (Finset.mem_union_right _ m131071) (by decide) (by decide) (by decide)
                        by_cases m116916223 : 116916223∈X
                        ·
                          by_cases m140379103 : 140379103∈X
                          ·
                            have m277205023 : 277205023∉X := fun h => m8662657 (need h pr8662657 (by decide) (by decide) (by decide) (by decide))
                            by_cases m280758271 : 280758271∈X
                            ·
                              have m489131767 : 489131767∉X := clash (r:=223) m116916223 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
                              exact absent [63463,1015423,1048573,8123383,8662657,17325313,61141693,67108351,277205023,489131767] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
                            ·
                              exact absent [63463,1015423,1048573,8123383,8662657,17325313,61141693,67108351,277205023,280758271] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
                          ·
                            exact absent [63463,1015423,1048573,8123383,8662657,17325313,61141693,67108351,140379103] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
                        ·
                          exact absent [63463,1015423,1048573,8123383,8662657,17325313,61141693,67108351,116916223] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
                    ·
                      by_cases m61141693 : 61141693∈X
                      ·
                        have m67108351 : 67108351∉X := clash (r:=131071) m4194271 (Finset.mem_union_right _ m131071) (by decide) (by decide) (by decide)
                        exact absent [63463,1015423,1048573,8123383,8662657,17325313,33554167,67108351] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
                      ·
                        exact absent [63463,1015423,1048573,8123383,8662657,17325313,33554167,61141693] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
                  ·
                    have m17325313 : 17325313∉X := fun h => m8662657 (need h pr8662657 (by decide) (by decide) (by decide) (by decide))
                    exact absent [63463,1015423,1048573,8123383,8662657,16777183,17325313] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
                ·
                  have m8123383 : 8123383∉X := fun h => m1015423 (need h pr1015423 (by decide) (by decide) (by decide) (by decide))
                  exact absent [63463,1015423,1048573,4386847,8123383] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
              ·
                by_cases m4386847 : 4386847∈X
                ·
                  have m8123383 : 8123383∉X := fun h => m1015423 (need h pr1015423 (by decide) (by decide) (by decide) (by decide))
                  exact absent [63463,1015423,1048573,4194271,8123383] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
                ·
                  exact absent [63463,1015423,1048573,4194271,4386847] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
        ·
          by_cases m1015423 : 1015423∈X
          ·
            have m1048573 : 1048573∉X := fun h => m524287 (need h pr524287 (by decide) (by decide) (by decide) (by decide))
            exact absent [63463,524287,1048573] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl <;> assumption) (by decide)
          ·
            exact absent [63463,524287,1015423] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl <;> assumption) (by decide)
      ·
        exact absent [63463,155383] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl <;> assumption) (by decide)
    ·
      exact absent [63463,131071] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl <;> assumption) (by decide)

theorem weight274177 {X : Finset ℕ}
    (sub : ∀q∈X, q∈cat274177)
    (src : ∀ q∈X, ∀r:ℕ, r.Prime → r≠2 → r∣q+1 → r=274177 ∨ r∈live ∨ r∈X)
    (cap : ∀ p∈X, ∀q∈X, ∀r∈live∪X, r∣p+1 → r∣q+1 → p=q)
    
    (hi : (68719476736/34360432957:ℚ)*(∏p∈X,(1+1/(p:ℚ))) ≤ 2) :
    (68719476736/34360432957:ℚ)*(∏p∈X,(1+1/(p:ℚ))) ≤ 2/(1+(7/5000000:ℚ)) := by
  by_contra! bad
  have floor : (10000188151741:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)) := by linarith
  have ceil : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368 := by linarith
  have absent (ns : List ℕ) (hn : ∀p∈ns,p∉X)
      (gt : let a := cat274177.filter fun p => decide (p∉ns)
            (a.map Nat.succ).prod*10000000000000 < 10000188151741*a.prod) : False :=
    belowWeightWindow X cat274177 (fun p hp => List.mem_toFinset.2 (sub p hp))
      (by decide) (by decide) 10000188151741 floor ns hn gt
  have yes (ns : List ℕ) (hp : ∀p∈ns,p∈X) (nd : ns.Nodup) (pp : ∀p∈ns,0<p)
      (gt : 34360432957*ns.prod < (ns.map Nat.succ).prod*34359738368) : False :=
    aboveWeightWindow X ceil ns hp nd pp gt
  have need {p r : ℕ} (hp : p∈X) (pr : r.Prime) (r2 : r≠2) (ry : r≠274177) (rl : r∉live) (d : r∣p+1) : r∈X :=
    ((src p hp r pr r2 d).resolve_left ry).resolve_left rl
  have clash {p t r : ℕ} (ht : t∈X) (hr : r∈live∪X) (ne : p≠t) (dp : r∣p+1) (dt : r∣t+1) : p∉X :=
    fun hp => ne (cap p hp t ht r hr dp dt)
  by_cases m63463 : 63463∈X
  ·
    by_cases m131071 : 131071∈X
    ·
      exact yes [63463,131071] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl <;> assumption) (by decide) (by decide) (by decide)
    ·
      by_cases m155383 : 155383∈X
      ·
        exact yes [63463,155383] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl <;> assumption) (by decide) (by decide) (by decide)
      ·
        by_cases m524287 : 524287∈X
        ·
          have m1015423 : 1015423∉X := clash (r:=7933) m63463 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
          by_cases m1048573 : 1048573∈X
          ·
            have m4194271 : 4194271∉X := fun h => m131071 (need h pr131071 (by decide) (by decide) (by decide) (by decide))
            have m8123383 : 8123383∉X := fun h => m1015423 (need h pr1015423 (by decide) (by decide) (by decide) (by decide))
            by_cases m8662657 : 8662657∈X
            ·
              have m16777183 : 16777183∉X := clash (r:=524287) m1048573 (Finset.mem_union_right _ m524287) (by decide) (by decide) (by decide)
              by_cases m17325313 : 17325313∈X
              ·
                have m33554167 : 33554167∉X := fun h => m4194271 (need h pr4194271 (by decide) (by decide) (by decide) (by decide))
                have m67108351 : 67108351∉X := fun h => m131071 (need h pr131071 (by decide) (by decide) (by decide) (by decide))
                exact absent [131071,155383,1015423,4194271,8123383,16777183,33554167,67108351] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
              ·
                exact absent [131071,155383,1015423,4194271,8123383,16777183,17325313] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
            ·
              exact absent [131071,155383,1015423,4194271,8123383,8662657] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
          ·
            exact absent [131071,155383,1015423,1048573] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl <;> assumption) (by decide)
        ·
          exact absent [131071,155383,524287] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl <;> assumption) (by decide)
  ·
    exact absent [63463] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; subst p; assumption) (by decide)


theorem root_count {y k : ℕ} {X : Finset ℕ} {cat roots deps : List ℕ}
    (sub : ∀q∈X,q∈cat)
    (src : ∀q∈X, ∀r:ℕ,r.Prime → r≠2 → r∣q+1 → r=y ∨ r∈live ∨ r∈X)
    (pairs : ∀q∈cat, q∈roots ∨ ∃r∈deps,r∣q+1)
    (pr : ∀r∈deps,r.Prime) (ok : ∀r∈deps,r≠2 ∧ r≠y) (size : roots.toFinset.card ≤ k) :
    (X.filter (fun p => ∀r∈live∪X, ¬r∣p+1)).card ≤ k := by
  apply le_trans (Finset.card_le_card (t:=roots.toFinset) _) size
  intro p hp
  obtain ⟨hx,free⟩ := Finset.mem_filter.1 hp
  rcases pairs p (sub p hx) with h|⟨r,hr,hd⟩
  · exact List.mem_toFinset.2 h
  · have rx := ((src p hx r (pr r hr) (ok r hr).1 hd).resolve_left (ok r hr).2)
    exact (free r (Finset.mem_union.2 rx) hd).elim

theorem roots137089 {X : Finset ℕ} (sub : ∀q∈X,q∈cat137089)
    (src : ∀q∈X, ∀r:ℕ,r.Prime → r≠2 → r∣q+1 → r=137089 ∨ r∈live ∨ r∈X) :
    (X.filter (fun p => ∀r∈live∪X, ¬r∣p+1)).card ≤ 6 := by
  apply root_count (roots:=[131071,274177,524287,4386847,280758271,2147483647]) (deps:=[223,7933,19423,131071,524287,1015423,1048573,4194271,4386847,8662657,33554167,67108351,280758271]) sub src (by decide) _ (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact pr223 | exact pr7933 | exact pr19423 | exact pr131071 | exact pr524287 | exact pr1015423 | exact pr1048573 | exact pr4194271 | exact pr4386847 | exact pr8662657 | exact pr33554167 | exact pr67108351 | exact pr280758271

theorem roots274177 {X : Finset ℕ} (sub : ∀q∈X,q∈cat274177)
    (src : ∀q∈X, ∀r:ℕ,r.Prime → r≠2 → r∣q+1 → r=274177 ∨ r∈live ∨ r∈X) :
    (X.filter (fun p => ∀r∈live∪X, ¬r∣p+1)).card ≤ 3 := by
  apply root_count (roots:=[131071,524287,2147483647]) (deps:=[223,7933,19423,131071,524287,1015423,1048573,4194271,8662657,33554167,67108351]) sub src (by decide) _ (by decide) (by decide)
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact pr223 | exact pr7933 | exact pr19423 | exact pr131071 | exact pr524287 | exact pr1015423 | exact pr1048573 | exact pr4194271 | exact pr8662657 | exact pr33554167 | exact pr67108351

end SparsePairFinite

namespace SparsePairFinite
open SparsePairActual

theorem checkedLow137089 : CheckedLow 137089 := by
  intro X hp src sq cap forced hi
  have sub := closed137089 hp src sq
  refine ⟨weight137089 sub src cap (forced rfl) hi, ?_⟩
  exact (free_card X cap).trans (Nat.add_le_add_left (roots137089 sub src) 3)

theorem checkedLow274177 : CheckedLow 274177 := by
  intro X hp src sq cap _ hi
  have sub := closed274177 hp src sq
  constructor
  · simpa only [if_neg (by decide : ¬(274177:ℕ)=137089), show (14/10000000:ℚ)=7/5000000 by norm_num] using
      weight274177 sub src cap hi
  · exact (free_card X cap).trans (Nat.add_le_add_left (roots274177 sub src) 3)

end SparsePairFinite

/- Bridge from the two certified finite windows to the exact public multiplicity branch. -/
namespace SparsePairActual
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (prime_67280421310721)

theorem tail_for {y : ℕ} (hy : y=137089 ∨ y=274177) : TailFor y := by
  intro H F hH hF cover uniq
  let count : ℕ := if y=137089 then 9 else 6
  let b : ℚ := 2*(count:ℚ)/((T:ℚ)+1)+12/((T:ℚ)+1)+
    2*((Q:ℚ)/(Q-1)*y/(y-1)-1-1/Q-1/y)
  have yp : y.Prime := by rcases hy with rfl|rfl <;> norm_num
  have nz : y≠Q := by rcases hy with rfl|rfl <;> decide
  have small : b<1 := by rcases hy with rfl|rfl <;> norm_num [b,count,Q,T]
  have pos : 0<1-b := by linarith
  have tail : ratio H*(1-b) ≤ 1 :=
    forest_tail H F prime_67280421310721 yp nz hH (count:=count) hF cover uniq le_rfl small
  have sc := scalar_bound hy
  have cmp : (1+1/(2:ℚ)^48)*(1+1/(y:ℚ)^2)*(1+1/(Q:ℚ)^2) <
      (1+(if y=137089 then 9/1000000000 else 14/10000000 : ℚ))*(1-b) := by
    rcases hy with rfl|rfl <;> simpa [b,count,Q,T] using sc
  calc
    _ ≤ ((1+1/(2:ℚ)^48)*(1+1/(y:ℚ)^2)*(1+1/(Q:ℚ)^2)) * (1/(1-b)) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ pos).2 tail) (by positivity)
    _ < _ := by rw [mul_one_div,div_lt_iff₀ pos]; exact cmp

end SparsePairActual
namespace SparsePairActual
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (prime_67280421310721 required_divisor)

theorem public_of_bounds (h137 : CheckedLow 137089) (h274 : CheckedLow 274177) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0,?_⟩
  intro n hn _ S hS _ _ _ h3 h5 h7 h19 _ _ _ h31 h223 h607 h3967 ha _ _ _ h7933 h19423 gap hmod hQd hpair _ _ hc _ _
  exfalso
  have h2 : 2∣n := dvd_of_one_le_padicValNat (le_trans (by decide) ha)
  obtain ⟨K,K',P,hp,hK,hKK,hKr,E,hm⟩ := setup7 hn hS h2
  have he : n.factorization 2 % (2*64)=64 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hd : 274177∣n := required_divisor hn Nat.prime_two h2 (by decide) (by decide) he
  have mem {p : ℕ} (pp : p.Prime) (p2 : p≠2) (d : p^8∣n) : p∈S :=
    (hS p).2 ⟨pp,p2,Nat.pow_dvd_of_le_of_pow_dvd (by decide : 2≤8) d⟩
  have qS : Q∈S := mem prime_67280421310721 (by decide) hQd
  have known : ∀p∈smallCore,p∣n := by
    intro p ph
    simp only [smallCore,Finset.mem_insert,Finset.mem_singleton] at ph
    rcases ph with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h19
    · exact h31
    · exact h223
    · exact h607
    · exact h3967
    · exact h7933
    · exact h19423
  have g : ∀p∈P,p<49468 → p∈smallCore := by
    intro p ph lt
    obtain ⟨ppr,p2,pd,pS⟩ := (hm p).1 ph
    have ns : ¬p^2∣n := fun d => pS ((hS p).2 ⟨ppr,p2,d⟩)
    have x := gap p ppr pd ns lt
    simp only [smallCore,Finset.mem_insert,Finset.mem_singleton]
    exact x.resolve_left p2
  have main (y : ℕ) (hy : y=137089 ∨ y=274177) (yd : y^8∣n) (fin : CheckedLow y) : False := by
    have yp : y.Prime := by rcases hy with rfl|rfl <;> norm_num
    have y2 : y≠2 := by rcases hy with rfl|rfl <;> decide
    have yq : y≠Q := by rcases hy with rfl|rfl <;> decide
    have yS := mem yp y2 yd
    have form : S={Q,y} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro p ph
        simp only [Finset.mem_insert,Finset.mem_singleton] at ph
        rcases ph with rfl|rfl
        · exact qS
        · exact yS
      · simp [hc,yq.symm]
    have outside (p : ℕ) (ph : p∈P) : p≠Q ∧ p≠y := by
      have no := ((hm p).1 ph).2.2.2
      simpa [form] using no
    have members : smallCore⊆P := by
      intro p ph
      obtain ⟨pp,p2,lt⟩ := coreData p ph
      apply (hm p).2
      refine ⟨pp,p2,known p ph,?_⟩
      have ylo : 137089≤y := by rcases hy with rfl|rfl <;> decide
      simp only [form,Finset.mem_insert,Finset.mem_singleton]
      exact fun h => h.elim (ne_of_lt (lt.trans_le (by decide : 49468≤Q))) (ne_of_lt (lt.trans_le ((by decide : 49468≤137089).trans ylo)))
    have req (e : y=137089) : 274177∈P :=
      (hm _).2 ⟨by norm_num,by decide,hd,by rw [form,e]; decide⟩
    have hK' : ∀r:ℕ,r.Prime → r∣K → r∈({Q,y}:Finset ℕ) := by simpa only [form] using hK
    have hKr' : (K':ℚ)/K ≤ (1+1/(y:ℚ)^2)*(1+1/(Q:ℚ)^2) := by
      simpa [form,yq.symm,mul_comm] using hKr
    exact state_excluded hy hp outside hK' hKK hKr' ha members g req E fin (tail_for hy)
  rcases hpair with h|h
  · exact main 274177 (Or.inr rfl) h h274
  · exact main 137089 (Or.inl rfl) h h137
end SparsePairActual

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 :=
  SparsePairActual.public_of_bounds SparsePairFinite.checkedLow137089 SparsePairFinite.checkedLow274177
