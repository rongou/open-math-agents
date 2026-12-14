import OMAReductions.R_Erdos945_erdos_945_variants_constant_R1_H1_R1
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.R_Erdos945_erdos_945_variants_constant_R1_H1_R1_H2_R1
open Finset
open scoped BigOperators Function

private noncomputable def offsets (n H : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 H).filter fun i => ∃ p : ℕ, p.Prime ∧ H / 8 < p ∧ p^2 ∣ n+i

private theorem large_square {H p : ℕ} (hl : 64 ≤ H) (hp : H / 8 < p) : H < p^2 := by
  have nine : 8 ≤ p := by omega
  have hi : H < 8*p := by omega
  exact hi.trans_le (by simpa only [pow_two] using Nat.mul_le_mul_right p nine)

private theorem complement {n b i : ℕ} (hi : i ≤ b) : b ∣ n+i ↔ n ≡ b-i [MOD b] := by
  have base : b ≡ 0 [MOD b] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have eq : b-i+i=b := Nat.sub_add_cancel hi
  constructor
  · intro d
    apply Nat.ModEq.add_right_cancel' i
    rw [eq]
    exact (Nat.modEq_zero_iff_dvd.mpr d).trans base.symm
  · intro e
    apply Nat.modEq_zero_iff_dvd.mp
    have s := e.add_right i
    rw [eq] at s
    exact s.trans base

private theorem product_congr {ι : Type*} (S : Finset ι) (b : ι → ℕ) (a z : ℕ)
    (co : Set.Pairwise (S:Set ι) (Nat.Coprime on b)) (agree : ∀ i ∈ S,a ≡ z [MOD b i]) :
    a ≡ z [MOD ∏ i ∈ S,b i] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert i S hi ih =>
    rw [prod_insert hi]
    have cop : (b i).Coprime (∏ j ∈ S,b j) := Nat.Coprime.prod_right fun j hj =>
      co (mem_insert_self _ _) (mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
    apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    exact ⟨agree i (mem_insert_self _ _),ih (fun _ ha _ hb => co (mem_insert_of_mem ha) (mem_insert_of_mem hb))
      (fun _ hj => agree _ (mem_insert_of_mem hj))⟩

private def assignment (H : ℕ) (S : Finset ℕ) (p : ℕ → ℕ) : Prop :=
  S ⊆ Icc 1 H ∧ (∀ i ∈ S,(p i).Prime ∧ H/8 < p i) ∧ Set.InjOn p (S:Set ℕ)

private theorem square_coprime {H : ℕ} {S : Finset ℕ} {p : ℕ → ℕ} (ok : assignment H S p) :
    Set.Pairwise (S:Set ℕ) (Nat.Coprime on (fun i => p i ^ 2)) := by
  intro i hi j hj ne
  have hpi := (ok.2.1 i hi).1
  have hpj := (ok.2.1 j hj).1
  have diff : p i ≠ p j := fun e => ne (ok.2.2 hi hj e)
  have pr : (p i).Coprime (p j) := (Nat.coprime_primes hpi hpj).mpr diff
  exact (pr.pow_left 2).pow_right 2

private noncomputable def firstStart {H : ℕ} {S : Finset ℕ} {p : ℕ → ℕ} (ok : assignment H S p) : ℕ :=
  Nat.chineseRemainderOfFinset (fun i => p i ^ 2-i) (fun i => p i ^ 2) S
    (fun i hi => pow_ne_zero 2 ((ok.2.1 i hi).1.ne_zero)) (square_coprime ok)

private theorem first_specs {H : ℕ} {S : Finset ℕ} {p : ℕ → ℕ} (ok : assignment H S p) :
    firstStart ok < ∏ i ∈ S,p i^2 ∧ ∀ i ∈ S, firstStart ok ≡ p i^2-i [MOD p i^2] := by
  constructor
  · exact Nat.chineseRemainderOfFinset_lt_prod _ _ _ _
  · exact (Nat.chineseRemainderOfFinset _ _ _ _ (square_coprime ok)).property

/-- A specified assignment of distinct large prime squares to offsets
holds on exactly one congruence class. The displayed CRT representative
is its least nonnegative start. -/
theorem assignment_class {H : ℕ} {S : Finset ℕ} {p : ℕ → ℕ} (hl : 64 ≤ H)
    (ok : assignment H S p) (n : ℕ) :
    (∀ i ∈ S,p i^2 ∣ n+i) ↔ n ≡ firstStart ok [MOD ∏ i ∈ S,p i^2] := by
  have small {i : ℕ} (hi : i ∈ S) : i ≤ p i^2 :=
    (mem_Icc.mp (ok.1 hi)).2.trans (large_square hl (ok.2.1 _ hi).2).le
  obtain ⟨_,residues⟩ := first_specs ok
  constructor
  · intro fires
    apply product_congr S _ _ _ (square_coprime ok)
    exact fun i hi => ((complement (small hi)).mp (fires i hi)).trans (residues i hi).symm
  · intro congr i hi
    apply (complement (small hi)).mpr
    exact (congr.of_dvd (dvd_prod_of_mem _ hi)).trans (residues i hi)

private theorem earliest {H : ℕ} {S : Finset ℕ} {p : ℕ → ℕ} (hl : 64 ≤ H) (ok : assignment H S p)
    {n : ℕ} (fires : ∀ i ∈ S,p i^2 ∣ n+i) : firstStart ok ≤ n := by
  have eq := (assignment_class hl ok n).mp fires
  change n%(∏ i ∈ S,p i^2)=firstStart ok%(∏ i ∈ S,p i^2) at eq
  rw [Nat.mod_eq_of_lt (first_specs ok).1] at eq
  exact eq ▸ Nat.mod_le _ _

private theorem unique_offset {H p n i j : ℕ} (hl : 64 ≤ H) (big : H/8 < p)
    (il : i ≤ H) (jl : j ≤ H) (di : p^2 ∣ n+i) (dj : p^2 ∣ n+j) : i=j := by
  have hi := large_square hl big
  have h : n+i ≡ n+j [MOD p^2] := (Nat.modEq_zero_iff_dvd.mpr di).trans (Nat.modEq_zero_iff_dvd.mpr dj).symm
  have ij := h.add_left_cancel' n
  change i%p^2=j%p^2 at ij
  rwa [Nat.mod_eq_of_lt (il.trans_lt hi),Nat.mod_eq_of_lt (jl.trans_lt hi)] at ij

/-- There is a bad start through B if and only if a canonical CRT
representative for k distinct offsets is at most B. -/
theorem first_obstruction (H B k : ℕ) (hl : 64 ≤ H) :
    (∃ n : ℕ, n ≤ B ∧ k ≤ (offsets n H).card) ↔
    ∃ (S : Finset ℕ) (p : ℕ → ℕ) (ok : assignment H S p), S.card=k ∧ firstStart ok ≤ B := by
  classical
  constructor
  · rintro ⟨n,nb,hits⟩
    obtain ⟨S,sub,sz⟩ := exists_subset_card_eq hits
    have data (i : ℕ) (hi : i ∈ S) := (mem_filter.mp (sub hi)).2
    choose pp prime big div using data
    let p := fun i => if hi : i ∈ S then pp i hi else 0
    have packed (i : ℕ) (hi : i ∈ S) : (p i).Prime ∧ H/8 < p i ∧ p i^2 ∣ n+i := by
      simp only [p,dif_pos hi]
      exact ⟨prime i hi,big i hi,div i hi⟩
    have subset : S ⊆ Icc 1 H := fun _ hi => (mem_filter.mp (sub hi)).1
    have ok : assignment H S p := by
      refine ⟨subset,fun i hi => ⟨(packed i hi).1,(packed i hi).2.1⟩,?_⟩
      intro i hi j hj same
      apply unique_offset hl (packed i hi).2.1 (mem_Icc.mp (subset hi)).2 (mem_Icc.mp (subset hj)).2
          (n:=n) (packed i hi).2.2
      rw [same]; exact (packed j hj).2.2
    exact ⟨S,p,ok,sz,(earliest hl ok (fun i hi => (packed i hi).2.2)).trans nb⟩
  · rintro ⟨S,p,ok,sz,cap⟩
    have fires := (assignment_class hl ok (firstStart ok)).mpr Nat.ModEq.rfl
    have sub : S ⊆ offsets (firstStart ok) H := fun i hi => mem_filter.mpr
      ⟨ok.1 hi,p i,(ok.2.1 _ hi).1,(ok.2.1 _ hi).2,fires _ hi⟩
    exact ⟨firstStart ok,cap,sz ▸ card_le_card sub⟩


private noncomputable def positions (n H : ℕ) : Finset ℕ := by
  classical
  exact (Ioc n (n+H)).filter fun q => ∃ p : ℕ, p.Prime ∧ H/8 < p ∧ p*p ∣ q

private theorem position_card (n H : ℕ) : (positions n H).card = (offsets n H).card := by
  classical
  have same : positions n H = (offsets n H).image (fun i => n+i) := by
    ext q
    constructor
    · intro h
      obtain ⟨iq,p,pr,big,d⟩ := mem_filter.mp h
      obtain ⟨lo,hi⟩ := mem_Ioc.mp iq
      have e : n+(q-n)=q := by omega
      apply mem_image.mpr
      refine ⟨q-n,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,p,pr,big,?_⟩,e⟩
      simpa only [e,pow_two] using d
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨ib,p,pr,big,d⟩ := mem_filter.mp hi
      obtain ⟨lo,hi⟩ := mem_Icc.mp ib
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,p,pr,big,by simpa only [pow_two] using d⟩
  rw [same,card_image_of_injective _ (fun _ _ eq => Nat.add_left_cancel eq)]

/-- All obstructions at starts at most B are detected by checking only
least CRT representatives and prime squares no larger than B+H. -/
theorem bounded_obstruction (H B k : ℕ) (hl : 64 ≤ H) :
    (∃ n : ℕ, n ≤ B ∧ k ≤ (positions n H).card) ↔
    ∃ (S : Finset ℕ) (p : ℕ → ℕ) (ok : assignment H S p),
      S.card=k ∧ (∀ i ∈ S,p i^2 ≤ B+H) ∧ firstStart ok ≤ B := by
  simp only [position_card]
  rw [first_obstruction _ _ _ hl]
  constructor
  · rintro ⟨S,p,ok,sz,cap⟩
    have fires := (assignment_class hl ok (firstStart ok)).mpr Nat.ModEq.rfl
    refine ⟨S,p,ok,sz,?_,cap⟩
    intro i hi
    have ix := mem_Icc.mp (ok.1 hi)
    exact (Nat.le_of_dvd (by omega) (fires i hi)).trans (Nat.add_le_add cap ix.2)
  · rintro ⟨S,p,ok,sz,_,cap⟩
    exact ⟨S,p,ok,sz,cap⟩


/-- The common prime-square period. -/
private def period (P : Finset ℕ) : ℕ := ∏ p : P,p.val^2

private def admissible (P : Finset ℕ) (H : ℕ) : Prop := ∀ p ∈ P,p.Prime ∧ H/8 < p

private def coords {H : ℕ} {P : Finset ℕ} (hp : admissible P H) (n : Fin (period P))
    (p : P) : Fin (p.val^2) :=
  ⟨n.val % (p.val^2),Nat.mod_lt _ (Nat.pow_pos (hp _ p.property).1.pos)⟩

private noncomputable def coordEquiv {H : ℕ} {P : Finset ℕ} (hp : admissible P H) :
    Fin (period P) ≃ (∀ p : P, Fin (p.val^2)) := by
  classical
  apply Equiv.ofBijective (coords hp)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro n x h
    have co : Set.Pairwise (↑(univ : Finset P) : Set P) (Nat.Coprime on (fun p : P => p.val^2)) := by
      intro a _ b _ diff
      have d : a.val ≠ b.val := fun e => diff (Subtype.ext e)
      exact (((Nat.coprime_primes (hp _ a.property).1 (hp _ b.property).1).mpr d).pow_left 2).pow_right 2
    have e := product_congr (univ : Finset P) _ n.val x.val co (fun i _ => congrArg Fin.val (congrFun h i))
    apply Fin.ext
    change n.val%(period P)=x.val%(period P) at e
    rwa [Nat.mod_eq_of_lt n.isLt,Nat.mod_eq_of_lt x.isLt] at e
  · calc
      Fintype.card (Fin (period P)) = period P := Fintype.card_fin _
      _ = Fintype.card (∀ p : P, Fin (p.val^2)) := by simp [period,Fintype.card_pi]

/-- A prime is active precisely on the last H residues modulo its square. -/
theorem active_iff {H p n : ℕ} (hl : 64 ≤ H) (big : H/8 < p) :
    (∃ i ∈ Icc 1 H, p^2 ∣ n+i) ↔ p^2-H ≤ n%p^2 := by
  have sq := large_square hl big
  have remLt : n%p^2 < p^2 := Nat.mod_lt _ (by omega)
  constructor
  · rintro ⟨i,hi,d⟩
    obtain ⟨il,ih⟩ := mem_Icc.mp hi
    have e := (complement (ih.trans sq.le)).mp d
    change n%p^2=(p^2-i)%p^2 at e
    rw [Nat.mod_eq_of_lt (show p^2-i < p^2 by omega)] at e
    omega
  · intro inTail
    refine ⟨p^2-n%p^2,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    apply (complement (by omega)).mpr
    change n%p^2=(p^2-(p^2-n%p^2))%p^2
    rw [show p^2-(p^2-n%p^2)=n%p^2 by omega,Nat.mod_mod]

private def activeCount (P : Finset ℕ) (H n : ℕ) : ℕ :=
  ((univ : Finset P).filter fun p => p.val^2-H ≤ n%p.val^2).card

private theorem weight_sum (b H u t : ℕ) (hb : H ≤ b) :
    (∑ j : Fin b, if b-H ≤ j.val then t else u) = (b-H)*u+H*t := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if b-H ≤ j then t else u)]
  rw [show range b=range ((b-H)+H) by rw [Nat.sub_add_cancel hb]]
  rw [sum_range_add]
  have low : (∑ j ∈ range (b-H), if b-H ≤ j then t else u) = (b-H)*u := by
    calc
      _ = ∑ j ∈ range (b-H), u := sum_congr rfl fun j hj => if_neg (not_le.mpr (mem_range.mp hj))
      _ = _ := by simp
  rw [low]
  simp

/-- Exact unnormalized probability generating function of the number of
active prime squares over one whole period. The equality includes any
collisions between primes hitting the same integer in a window. -/
theorem complete_period_weights (P : Finset ℕ) (H t : ℕ) (hl : 64 ≤ H) (hp : admissible P H) :
    (∑ n : Fin (period P), t^(activeCount P H n.val)) = ∏ p : P,(p.val^2-H+H*t) := by
  classical
  let w (p : P) (r : Fin (p.val^2)) : ℕ := if p.val^2-H ≤ r.val then t else 1
  let e := coordEquiv hp
  have localWeight (n : Fin (period P)) : t^(activeCount P H n.val)=∏ p : P,w p (e n p) := by
    unfold activeCount
    have cnt : ((univ : Finset P).filter fun p => p.val^2-H ≤ n.val%p.val^2).card =
        ∑ p : P, if p.val^2-H ≤ n.val%p.val^2 then 1 else 0 :=
      (sum_boole (R:=ℕ) (fun p : P => p.val^2-H ≤ n.val%p.val^2) univ).symm
    rw [cnt,← prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro p _
    change t^(if p.val^2-H ≤ n.val%p.val^2 then 1 else 0)=if p.val^2-H ≤ n.val%p.val^2 then t else 1
    by_cases hh : p.val^2-H ≤ n.val%p.val^2 <;> simp only [hh,if_true,if_false,pow_one,pow_zero]
  calc
    _ = ∑ n : Fin (period P), ∏ p : P,w p (e n p) := sum_congr rfl (fun n _ => localWeight n)
    _ = ∑ r : (∀ p : P,Fin (p.val^2)), ∏ p : P,w p (r p) := e.sum_comp (fun r => ∏ p : P,w p (r p))
    _ = ∏ p : P, ∑ r : Fin (p.val^2),w p r := (Fintype.prod_sum w).symm
    _ = _ := prod_congr rfl (fun p _ => by simpa [w] using weight_sum (p.val^2) H 1 t (large_square hl (hp _ p.property).2).le)


/-- The number of starts on which all primes in a specified subset are
active. Each selected coordinate has H choices. Every unselected
coordinate has all p² choices. -/
theorem subset_frequency (P : Finset ℕ) (H : ℕ) (hl : 64 ≤ H) (hp : admissible P H) (T : Finset P) :
    ((univ : Finset (Fin (period P))).filter
      fun n => ∀ p ∈ T,p.val^2-H ≤ n.val%p.val^2).card =
       ∏ p : P,if p ∈ T then H else p.val^2 := by
  classical
  let e := coordEquiv hp
  let w (p : P) (r : Fin (p.val^2)) : ℕ := if p ∈ T then (if p.val^2-H ≤ r.val then 1 else 0) else 1
  let pred (n : Fin (period P)) := ∀ p ∈ T,p.val^2-H ≤ n.val%p.val^2
  have atom (n : Fin (period P)) : (if pred n then 1 else 0 : ℕ)=∏ p : P,w p (e n p) := by
    by_cases hn : pred n
    · rw [if_pos hn]
      symm
      apply prod_eq_one
      intro p _
      dsimp only [w]
      by_cases hpt : p ∈ T
      · rw [if_pos hpt]
        exact if_pos (show p.val^2-H ≤ (e n p).val from hn p hpt)
      · rw [if_neg hpt]
    · rw [if_neg hn]
      change ¬∀ p ∈ T,p.val^2-H ≤ n.val%p.val^2 at hn
      push Not at hn
      obtain ⟨p,hpt,hmiss⟩ := hn
      symm
      apply prod_eq_zero (mem_univ p)
      dsimp only [w]
      rw [if_pos hpt]
      exact if_neg (show ¬p.val^2-H ≤ (e n p).val from not_le.mpr hmiss)
  calc
    _ = ∑ n : Fin (period P), if pred n then 1 else 0 := (sum_boole (R:=ℕ) pred univ).symm
    _ = ∑ n : Fin (period P), ∏ p : P,w p (e n p) := sum_congr rfl fun n _ => atom n
    _ = ∑ r : (∀ p : P,Fin (p.val^2)), ∏ p : P,w p (r p) := e.sum_comp (fun r => ∏ p : P,w p (r p))
    _ = ∏ p : P, ∑ r : Fin (p.val^2),w p r := (Fintype.prod_sum w).symm
    _ = _ := by
      apply prod_congr rfl
      intro p _
      by_cases pt : p ∈ T
      · simpa only [w,pt,if_true,Nat.mul_zero,Nat.zero_add,Nat.mul_one] using
          weight_sum (p.val^2) H 0 1 (large_square hl (hp _ p.property).2).le
      · simp [w,pt]

/-- An explicit factorial-moment upper bound for exceptional starts in
one whole period. Starts with more than k active primes can be counted
more than once on the right. -/
theorem complete_period_tail (P : Finset ℕ) (H k : ℕ) (hl : 64 ≤ H) (hp : admissible P H) :
    ((univ : Finset (Fin (period P))).filter fun n => k ≤ activeCount P H n.val).card ≤
      ∑ T ∈ (univ : Finset P).powersetCard k, ∏ p : P,if p ∈ T then H else p.val^2 := by
  classical
  let fiber (T : Finset P) := (univ : Finset (Fin (period P))).filter
    fun n => ∀ p ∈ T,p.val^2-H ≤ n.val%p.val^2
  let family := (univ : Finset P).powersetCard k
  have sub : ((univ : Finset (Fin (period P))).filter fun n => k ≤ activeCount P H n.val) ⊆ family.biUnion fiber := by
    intro n hn
    have hk := (mem_filter.mp hn).2
    unfold activeCount at hk
    obtain ⟨T,inside,sz⟩ := exists_subset_card_eq hk
    exact mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ T,sz⟩,mem_filter.mpr
      ⟨mem_univ _, fun p hpt => (mem_filter.mp (inside hpt)).2⟩⟩
  calc
    _ ≤ (family.biUnion fiber).card := card_le_card sub
    _ ≤ ∑ T ∈ family,(fiber T).card := card_biUnion_le
    _ = _ := sum_congr rfl (fun T _ => subset_frequency P H hl hp T)


private theorem reciprocal_interval (K j : ℕ) (hk : 0 < K) :
    (∑ p ∈ Ioc K (K+j), 1/(p:ℝ)^2) ≤ 1/(K:ℝ)-1/((K:ℝ)+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have seteq : Ioc K (K+(j+1)) = insert (K+j+1) (Ioc K (K+j)) := by
      ext p
      simp only [mem_Ioc,mem_insert]
      omega
    have fresh : K+j+1 ∉ Ioc K (K+j) := by simp
    have pos : 0 < (K:ℝ)+j := by exact_mod_cast (by omega : 0 < K+j)
    have bound (x : ℝ) (hx : 0 < x) : 1/(x+1)^2 ≤ 1/x-1/(x+1) := by
      have h : 0 < x+1 := by linarith
      field_simp
      nlinarith
    rw [seteq,sum_insert fresh]
    push_cast
    rw [← add_assoc (K:ℝ) (j:ℝ) 1]
    linarith [bound ((K:ℝ)+j) pos]

/-- The mean number of active large prime squares over any full period
is at most 9, uniformly in the window length and the finite sieve. -/
theorem reciprocal_bound (P : Finset ℕ) (H : ℕ) (hl : 64 ≤ H) (hp : admissible P H) :
    (∑ p : P,(H:ℝ)/(p.val:ℝ)^2) ≤ 9 := by
  let K := H/8
  let j := P.sup id
  have hk : 0 < K := by dsimp [K]; omega
  have sub : P ⊆ Ioc K (K+j) := by
    intro p h
    have pj : p ≤ j := le_sup (f:=id) h
    exact mem_Ioc.mpr ⟨(hp _ h).2,by omega⟩
  have upper := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ)^2) sub
    (fun p _ _ => by positivity)
  have last : 0 ≤ 1/((K:ℝ)+j) := by positivity
  have bound : (∑ p ∈ P,1/(p:ℝ)^2) ≤ 1/(K:ℝ) := by
    linarith [reciprocal_interval K j hk]
  have nine : H ≤ 9*K := by dsimp [K]; omega
  have castNine : (H:ℝ) ≤ 9*(K:ℝ) := by exact_mod_cast nine
  have kpos : 0 < (K:ℝ) := by exact_mod_cast hk
  rw [sum_coe_sort P (fun p : ℕ => (H:ℝ)/(p:ℝ)^2)]
  calc
    _ = (H:ℝ)*(∑ p ∈ P,1/(p:ℝ)^2) := by rw [mul_sum]; apply sum_congr rfl; intro p _; ring
    _ ≤ (H:ℝ)*(1/(K:ℝ)) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ ≤ 9 := by rw [mul_one_div,div_le_iff₀ kpos]; exact castNine

private theorem markov_count (P : Finset ℕ) (H k t : ℕ) (hl : 64 ≤ H) (hp : admissible P H)
    (ht : 1 ≤ t) :
    ((univ : Finset (Fin (period P))).filter fun n => k ≤ activeCount P H n.val).card*t^k ≤
      ∏ p : P,(p.val^2-H+H*t) := by
  classical
  let bad := (univ : Finset (Fin (period P))).filter fun n => k ≤ activeCount P H n.val
  change bad.card*t^k ≤ _
  rw [← complete_period_weights P H t hl hp]
  calc
    _ = ∑ _n ∈ bad,t^k := by simp
    _ ≤ ∑ n ∈ bad,t^(activeCount P H n.val) := sum_le_sum fun _ h =>
      Nat.pow_le_pow_right ht (mem_filter.mp h).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- Uniform exponential tail for the fraction of starts in a whole
period, for every integral tilt t ≥ 1. It does not imply that a prescribed
initial segment has no exceptional starts. -/
theorem uniform_tail (P : Finset ℕ) (H k t : ℕ) (hl : 64 ≤ H) (hp : admissible P H) (ht : 1 ≤ t) :
    (((univ : Finset (Fin (period P))).filter fun n => k ≤ activeCount P H n.val).card:ℝ) /
      period P ≤ Real.exp (9*((t:ℝ)-1))/(t:ℝ)^k := by
  classical
  have tpos : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have small (p : P) : H ≤ p.val^2 := (large_square hl (hp _ p.property).2).le
  have ppos (p : P) : 0 < (p.val:ℝ) := by exact_mod_cast (hp _ p.property).1.pos
  have per : (period P:ℝ) = ∏ p : P,(p.val:ℝ)^2 := by simp [period]
  have perPos : 0 < (period P:ℝ) := by rw [per]; exact prod_pos fun p _ => sq_pos_of_pos (ppos p)
  let bad := ((univ : Finset (Fin (period P))).filter fun n => k ≤ activeCount P H n.val).card
  have natBound := markov_count P H k t hl hp ht
  have weighted : (bad:ℝ)*(t:ℝ)^k ≤ ∏ p : P,((p.val^2-H+H*t:ℕ):ℝ) := by exact_mod_cast natBound
  let y (p : P) := ((t:ℝ)-1)*((H:ℝ)/(p.val:ℝ)^2)
  have tsub : 0 ≤ (t:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast ht)
  have yy (p : P) : 0 ≤ y p := mul_nonneg tsub (by positivity)
  have ys : (∑ p : P,y p) ≤ 9*((t:ℝ)-1) := by
    dsimp [y]
    rw [← mul_sum,mul_comm 9]
    exact mul_le_mul_of_nonneg_left (reciprocal_bound P H hl hp) tsub
  apply (le_div_iff₀ (pow_pos tpos k)).mpr
  change ((bad:ℝ)/(period P))*(t:ℝ)^k ≤ _
  rw [div_mul_eq_mul_div]
  calc
    _ ≤ (∏ p : P,((p.val^2-H+H*t:ℕ):ℝ))/(period P) := div_le_div_of_nonneg_right weighted perPos.le
    _ = ∏ p : P,(1+y p) := by
      rw [per,←prod_div_distrib]
      apply prod_congr rfl
      intro p _
      push_cast [Nat.cast_sub (small p)]
      dsimp [y]
      field_simp [(ppos p).ne']; ring
    _ ≤ Real.exp (∑ p : P,y p) := Real.prod_one_add_le_exp_sum univ yy
    _ ≤ _ := Real.exp_le_exp.mpr ys


/-- Offsets hit by one of the specified prime squares. -/
private def sieveOffsets (P : Finset ℕ) (n H : ℕ) : Finset ℕ :=
  (Icc 1 H).filter fun i => ∃ p ∈ P,p^2 ∣ n+i

/-- Counting positions cannot overcount active primes: one prime hits
at most one offset, even when several primes hit the same offset. -/
theorem sieve_card_le_active (P : Finset ℕ) (n H : ℕ) (hl : 64 ≤ H) (hp : admissible P H) :
    (sieveOffsets P n H).card ≤ activeCount P H n := by
  classical
  let S := sieveOffsets P n H
  have witness (i : S) : ∃ p : P,p.val^2 ∣ n+i.val := by
    obtain ⟨p,hp,d⟩ := (mem_filter.mp i.property).2
    exact ⟨⟨p,hp⟩,d⟩
  let pick (i : S) := Classical.choose (witness i)
  have fires (i : S) : (pick i).val^2 ∣ n+i.val := Classical.choose_spec (witness i)
  let T := (univ : Finset P).filter fun p => p.val^2-H ≤ n%p.val^2
  let f (i : S) : T := ⟨pick i,mem_filter.mpr ⟨mem_univ _, (active_iff hl (hp _ (pick i).property).2).mp
    ⟨i.val,(mem_filter.mp i.property).1,fires i⟩⟩⟩
  have inj : Function.Injective f := by
    intro i j same
    have eq : pick i=pick j := congrArg Subtype.val same
    apply Subtype.ext
    apply unique_offset hl (hp _ (pick i).property).2 (n:=n) (p:=(pick i).val)
      (mem_Icc.mp (mem_filter.mp i.property).1).2 (mem_Icc.mp (mem_filter.mp j.property).1).2 (fires i)
    rw [eq]; exact fires j
  exact card_le_card_of_injective inj

/-- The same full-period density bound applies to the number of distinct
sieved positions, including in windows with repeated prime witnesses. -/
theorem position_density (P : Finset ℕ) (H k t : ℕ) (hl : 64 ≤ H) (hp : admissible P H) (ht : 1 ≤ t) :
    (((univ : Finset (Fin (period P))).filter fun n => k ≤ (sieveOffsets P n.val H).card).card:ℝ) /
      period P ≤ Real.exp (9*((t:ℝ)-1))/(t:ℝ)^k := by
  have sub : ((univ : Finset (Fin (period P))).filter fun n => k ≤ (sieveOffsets P n.val H).card) ⊆
      ((univ : Finset (Fin (period P))).filter fun n => k ≤ activeCount P H n.val) := by
    intro n hn
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hn).2.trans (sieve_card_le_active P n.val H hl hp)⟩
  apply le_trans _ (uniform_tail P H k t hl hp ht)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card sub

/-- Through B, using only primes with p² ≤ B+H loses no positions. -/
theorem finite_sieve_exact (B H n : ℕ) (cap : n ≤ B) :
    offsets n H = sieveOffsets ((Icc 1 (B+H)).filter fun p => p.Prime ∧ H/8 < p ∧ p^2 ≤ B+H) n H := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨ii,p,pr,big,d⟩ := mem_filter.mp hi
    obtain ⟨il,ih⟩ := mem_Icc.mp ii
    have sq : p^2 ≤ B+H := (Nat.le_of_dvd (by omega) d).trans (Nat.add_le_add cap ih)
    have pp : p ≤ p^2 := by have h := pr.pos; nlinarith [Nat.zero_le (p-1)]
    exact mem_filter.mpr ⟨ii,p,mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,pp.trans sq⟩,pr,big,sq⟩,d⟩
  · intro hi
    obtain ⟨ii,p,inside,d⟩ := mem_filter.mp hi
    obtain ⟨pr,big,_⟩ := (mem_filter.mp inside).2
    exact mem_filter.mpr ⟨ii,p,pr,big,d⟩


private noncomputable def nextPrime (n : ℕ) := Classical.choose (Nat.exists_infinite_primes (n+1))

private theorem next_spec (n : ℕ) : n < nextPrime n ∧ (nextPrime n).Prime :=
  Classical.choose_spec (Nat.exists_infinite_primes (n+1))

private noncomputable def primeSequence (H : ℕ) : ℕ → ℕ
  | 0 => nextPrime H
  | i+1 => nextPrime (primeSequence H i)

/-- For each H ≥ 64 there is an entire congruence class of starts with
all H offsets hit by distinct primes larger than H itself. -/
theorem full_window_class (H : ℕ) (hl : 64 ≤ H) :
    ∃ (p : ℕ → ℕ) (L r : ℕ), StrictMono p ∧ (∀ i, (p i).Prime ∧ H < p i) ∧ r < L ∧
      ∀ n : ℕ,n ≡ r [MOD L] → (positions n H).card=H ∧ ∀ i ∈ Icc 1 H,p i^2 ∣ n+i := by
  classical
  let p := primeSequence H
  let S := Icc 1 H
  have step (i : ℕ) : p i < p (i+1) := (next_spec _).1
  have inc : StrictMono p := strictMono_nat_of_lt_succ step
  have upper (i : ℕ) : H < p i := ((next_spec H).1).trans_le (inc.monotone (Nat.zero_le i))
  have primes (i : ℕ) : (p i).Prime := by cases i <;> exact (next_spec _).2
  have ok : assignment H S p := ⟨subset_rfl,fun i _ => ⟨primes i,(Nat.div_le_self _ _).trans_lt (upper i)⟩,
    inc.injective.injOn⟩
  refine ⟨p,_,firstStart ok,inc,fun i => ⟨primes i,upper i⟩,(first_specs ok).1,?_⟩
  intro n h
  have allHit := (assignment_class hl ok n).mpr h
  have eq : offsets n H=S := by
    ext i
    exact ⟨fun hi => (mem_filter.mp hi).1,fun hi => mem_filter.mpr
      ⟨hi,p i,(ok.2.1 _ hi).1,(ok.2.1 _ hi).2,allHit _ hi⟩⟩
  refine ⟨?_,allHit⟩
  rw [position_card,eq]
  simp [S,Nat.card_Icc]

private theorem some_obstruction (H : ℕ) (hl : 64 ≤ H) : ∃ n : ℕ,H-7*H/8 ≤ (positions n H).card := by
  obtain ⟨_,_,r,_,_,_,fires⟩ := full_window_class H hl
  refine ⟨r,?_⟩
  rw [(fires r Nat.ModEq.rfl).1]
  exact Nat.sub_le _ _

/-- The first start with at least ceil(H/8) distinct large-square hits
exists for every H ≥ 64. -/
private noncomputable def firstBad (H : ℕ) (hl : 64 ≤ H) := Nat.find (some_obstruction H hl)

theorem firstBad_spec (H : ℕ) (hl : 64 ≤ H) :
    H-7*H/8 ≤ (positions (firstBad H hl) H).card ∧
    ∀ n : ℕ, H-7*H/8 ≤ (positions n H).card → firstBad H hl ≤ n :=
  ⟨Nat.find_spec (some_obstruction H hl),fun _ h => Nat.find_min' (some_obstruction H hl) h⟩

/-- The cube-window theorem of the parent supplies an unconditional
lower bound for the least obstruction. -/
theorem cube_lower_bound (H : ℕ) (hl : 80 ≤ H) : (H/8)^3 < firstBad H (by omega) := by
  apply lt_of_not_ge
  intro early
  have small := OMA.R_Erdos945_erdos_945_variants_constant_R1_H1_R1.cube_window _ H hl early
  exact (not_lt_of_ge (firstBad_spec H (by omega)).1) small

def H1 : Prop := ∀ H B k : ℕ, 64 ≤ H →
    ((∃ n : ℕ, n ≤ B ∧ k ≤ (positions n H).card) ↔
    ∃ (S : Finset ℕ) (p : ℕ → ℕ) (ok : assignment H S p),
      S.card=k ∧ (∀ i ∈ S,p i^2 ≤ B+H) ∧ firstStart ok ≤ B)

theorem H1_holds : H1 := bounded_obstruction

def H2 : Prop := ∃ A D : ℕ, ∀ m : ℕ,
    let H := D*(m+1)^A
    64 ≤ H ∧ ∀ (S : Finset ℕ) (p : ℕ → ℕ) (ok : assignment H S p),
      S.card=H-7*H/8 → (∀ i ∈ S,p i^2 ≤ 2^m+H) → 2^m < firstStart ok

theorem main : H1 → H2 → OMA.R_Erdos945_erdos_945_variants_constant_R1_H1_R1.H2 := by
  rintro rule ⟨A,D,law⟩
  refine ⟨A,D,?_⟩
  intro m n cap
  let H := D*(m+1)^A
  obtain ⟨hl,none⟩ := law m
  refine ⟨hl,?_⟩
  change (positions n H).card < H-7*H/8
  apply lt_of_not_ge
  intro hits
  obtain ⟨S,p,ok,sz,small,early⟩ := (rule H (2^m) (H-7*H/8) hl).mp ⟨n,cap,hits⟩
  exact (not_lt_of_ge early) (none S p ok sz small)

theorem equivalent : H2 ↔ OMA.R_Erdos945_erdos_945_variants_constant_R1_H1_R1.H2 := by
  refine ⟨main H1_holds,?_⟩
  rintro ⟨A,D,law⟩
  refine ⟨A,D,?_⟩
  intro m
  let H := D*(m+1)^A
  have hl := (law m 0 (Nat.zero_le _)).1
  refine ⟨hl,?_⟩
  intro S p ok sz small
  apply lt_of_not_ge
  intro early
  obtain ⟨n,cap,hits⟩ := (bounded_obstruction H (2^m) (H-7*H/8) hl).mpr ⟨S,p,ok,sz,small,early⟩
  exact (not_lt_of_ge hits) (law m n cap).2


/-- A scalar equivalent form: the least bad start eventually exceeds
each dyadic search range at the chosen polynomial window length. -/
theorem growth_criterion :
    OMA.R_Erdos945_erdos_945_variants_constant_R1_H1_R1.H2 ↔
    ∃ A D : ℕ, ∀ m : ℕ,let H := D*(m+1)^A
      ∃ hl : 64 ≤ H, 2^m < firstBad H hl := by
  constructor
  · rintro ⟨A,D,law⟩
    refine ⟨A,D,?_⟩
    intro m
    let H := D*(m+1)^A
    have hl := (law m 0 (Nat.zero_le _)).1
    refine ⟨hl,lt_of_not_ge ?_⟩
    intro early
    exact (not_lt_of_ge (firstBad_spec H hl).1) (law m _ early).2
  · rintro ⟨A,D,law⟩
    refine ⟨A,D,?_⟩
    intro m n cap
    obtain ⟨hl,late⟩ := law m
    exact ⟨hl,lt_of_not_ge (fun hits => (not_lt_of_ge (((firstBad_spec _ hl).2 n hits).trans cap)) late)⟩

end OMA.R_Erdos945_erdos_945_variants_constant_R1_H1_R1_H2_R1
