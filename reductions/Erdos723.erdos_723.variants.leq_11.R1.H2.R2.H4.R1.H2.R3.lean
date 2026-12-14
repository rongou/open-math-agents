import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1

-- Credit: @Baelfur

/-! A symmetric difference with two pencils represents the same weight-nineteen support using 25 or 29 lines. Counting selected one-, three-, and five-secants gives the three remaining configurations. -/


/- Toggle two support pencils in the canonical three-secant representation. -/
open Finset
namespace WeightNineteen
private abbrev X := Fin 111
private abbrev F := ZMod 2

set_option maxHeartbeats 600000 in
theorem localH2_iff_twoRepresentativeSizes :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1.H2 ↔
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧ ∃ a : X → F,
      (∀ p, (∑ l, a l * (if incidence l p then 1 else 0)) = if p ∈ S then 1 else 0) ∧
      (univ.filter fun l => a l ≠ 0).card ∈ ({25, 29} : Finset ℕ) ∧
      ∃ c ∈ S, ∃ e ∈ S, e ≠ c ∧ ∀ l,
        a l = (if k S l = 3 then 1 else 0) +
          (if incidence l c then 1 else 0) - (if incidence l e then 1 else 0) := by
  constructor <;> intro exc I rows cols rp cp <;> dsimp only
  · rintro ⟨S,prof,_⟩
    exact exc I rows cols rp cp ⟨S,prof⟩
  · rintro ⟨S,prof⟩
    let k l := (S.filter fun p => I l p = true).card
    let d p (j : ℕ) := (univ.filter fun l => k l = j ∧ I l p = true).card
    have mass : (∑ p ∈ S, d p 5) = 30 := by
      have expand (p) : d p 5 = ∑ l : X, (if k l = 5 ∧ I l p = true then 1 else 0 : ℕ) := by simp [d]
      simp_rw [expand]
      rw [sum_comm]
      have count (l : X) : (∑ p ∈ S, if k l = 5 ∧ I l p = true then 1 else 0 : ℕ) =
          if k l = 5 then 5 else 0 := by
        by_cases h : k l = 5
        · simp only [h,true_and,if_true,sum_boole,Nat.cast_id]
          exact h
        · simp [h]
      simp_rw [count]
      rw [sum_ite]
      simp [show (univ.filter fun l => k l = 5).card = 6 from prof.2.2.1.2.2]
    have find (x : X) : ∃ p ∈ S, p ≠ x ∧ d p 5 ≤ 1 := by
      by_contra! h
      have b := sum_le_sum (s := S) (f := fun p => if p = x then 0 else 2) (g := fun p => d p 5)
        (fun p hp => by by_cases e : p = x <;> simp [e] <;> have := h p hp e <;> omega)
      rw [sum_ite] at b
      simp [mass, filter_ne'] at b
      by_cases hx : x ∈ S <;> simp [card_erase_of_mem,erase_eq_of_notMem,hx,prof.1] at b
    have choosePair : ∃ c ∈ S, ∃ e ∈ S, e ≠ c ∧ d c 5 ≤ 1 ∧ d e 5 ≤ 1 ∧
        (d c 5 = 0 ∨ ∃ t, k t = 5 ∧ I t c = true ∧ I t e = true) := by
      by_cases zero : ∃ c ∈ S, d c 5 = 0
      · obtain ⟨c,hc,hz⟩ := zero
        obtain ⟨e,he,ne,be⟩ := find c
        exact ⟨c,hc,e,he,ne,by omega,be,Or.inl hz⟩
      let L := S.filter fun p => d p 5 = 1
      have lower := sum_le_sum (s := S) (f := fun p => if d p 5 = 1 then 1 else 2)
        (g := fun p => d p 5) (fun p hp => by
          have nz : d p 5 ≠ 0 := fun h => zero ⟨p,hp,h⟩
          split <;> omega)
      rw [sum_ite] at lower
      simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,mass] at lower
      have parts := card_filter_add_card_filter_not (s := S) (fun p => d p 5 = 1)
      have big : 8 ≤ L.card := by dsimp [L]; rw [prof.1] at parts; omega
      classical
      have witness (p : L) : ∃ t, k t = 5 ∧ I t p = true := by
        have h := (mem_filter.mp p.property).2
        obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (univ.filter fun t => k t = 5 ∧ I t p = true).card by change 0 < d p 5; omega)
        exact ⟨t,(mem_filter.mp ht).2⟩
      choose t ht using witness
      let T := univ.filter fun t => k t = 5
      let f (p : L) : T := ⟨t p, mem_filter.mpr ⟨mem_univ _, (ht p).1⟩⟩
      have ni : ¬ Function.Injective f := by
        intro inj
        have h := Fintype.card_le_of_injective f inj
        simp only [Fintype.card_coe] at h
        have six : T.card = 6 := prof.2.2.1.2.2
        omega
      simp only [Function.Injective,not_forall] at ni
      obtain ⟨p,q,same,diff⟩ := ni
      have neq : q.val ≠ p.val := fun he => diff (Subtype.ext he.symm)
      have te : t p = t q := congrArg Subtype.val same
      have hp := mem_filter.mp p.property
      have hq := mem_filter.mp q.property
      exact ⟨p,hp.1,q,hq.1,neq,hp.2.le,hq.2.le,Or.inr ⟨t p,(ht p).1,(ht p).2,te ▸ (ht q).2⟩⟩
    obtain ⟨c,hc,e,he,ne,bc,be,pair⟩ := choosePair
    let bit (l p : X) : F := if I l p then 1 else 0
    let a (l : X) : F := if k l = 3 then 1 else 0
    refine exc I rows cols rp cp ⟨S,prof,fun l => a l + bit l c - bit l e, ?_, ?_, c, hc, e, he, ne, fun _ => rfl⟩
    · intro p
      change (∑ l, (a l + bit l c - bit l e) * bit l p) = _
      simp_rw [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
      have pencil (q : X) : (∑ l, bit l q * bit l p) = 1 := by
        trans ∑ l : X, if I l q = true ∧ I l p = true then (1 : F) else 0
        · exact sum_congr rfl fun l _ => by cases h : I l q <;> cases g : I l p <;> simp [bit,h,g]
        by_cases eq : q = p
        · subst q
          simp [cols]
          decide
        obtain ⟨l,hit,unique⟩ := cp q p eq
        rw [sum_eq_single l]
        · simp [hit]
        · intro m _ ne
          exact if_neg (fun h => ne (unique m h))
        · simp
      rw [pencil,pencil,add_sub_cancel_right]
      trans (d p 3 : F)
      · simp only [d, ← sum_boole]
        exact sum_congr rfl fun l _ => by by_cases h : k l = 3 <;> simp [a,bit,h]
      have eq : d p 3 + 2 * d p 5 = if p ∈ S then 9 else 4 := prof.2.2.2 p
      have cast := congrArg (fun n : ℕ => (n : F)) eq
      by_cases h : p ∈ S <;> simpa [h,show (2:F)=0 by decide,show (9:F)=1 by decide,show (4:F)=0 by decide] using cast
    · obtain ⟨t,hit,unique⟩ := cp e c ne
      have common : (univ.filter fun l => I l e = true ∧ I l c = true) = {t} := by
        ext l
        simp only [mem_filter,mem_univ,true_and,mem_singleton]
        exact ⟨unique l, fun eq => eq ▸ hit⟩
      have bound (l : X) :
          (if a l + bit l c - bit l e ≠ 0 then 1 else 0 : ℕ) +
          2*(if k l = 3 ∧ I l c = true then 1 else 0) +
          2*(if k l = 3 ∧ I l e = true then 1 else 0) +
          (if k t = 3 then 0 else 2)*(if I l e = true ∧ I l c = true then 1 else 0) =
          (if k l = 3 then 1 else 0) + (if I l c then 1 else 0) + (if I l e then 1 else 0) +
          (if k t = 3 then 2 else 0)*(if I l e = true ∧ I l c = true then 1 else 0) := by
        by_cases both : I l e = true ∧ I l c = true
        · have eq := unique l both
          subst l
          by_cases h : k t = 3 <;> simp [a,bit,h,both.1,both.2] <;> decide
        by_cases h : k l = 3 <;> cases g : I l c <;> cases f : I l e <;> simp [a,bit,h,g,f] at both ⊢ <;> decide
      have b := sum_congr (s₁ := (univ : Finset X)) rfl fun l _ => bound l
      simp only [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,common,card_singleton,cols] at b
      change _ + 2*d c 3 + 2*d e 3 + _ = _ at b
      have dc : d c 3 + 2*d c 5 = 9 := by simpa [hc] using prof.2.2.2 c
      have de : d e 3 + 2*d e 5 = 9 := by simpa [he] using prof.2.2.2 e
      have three : (univ.filter fun l => k l = 3).card = 37 := prof.2.2.1.2.1
      rw [three] at b
      have small : (univ.filter fun l : X => a l + bit l c - bit l e ≠ 0).card ≤ 29 := by
        rcases pair with hz | ⟨u,hu,hc',he'⟩
        · split at b <;> omega
        · have eq := unique u ⟨he',hc'⟩
          subst u
          have nt : k t ≠ 3 := by omega
          simp only [if_neg nt, mul_one] at b
          omega
      let m := (univ.filter fun l : X => a l + bit l c - bit l e ≠ 0).card
      change m ∈ ({25, 29} : Finset ℕ)
      change m ≤ 29 at small
      change m + 2*d c 3 + 2*d e 3 + (if k t = 3 then 0 else 2)*1 =
        37 + 11 + 11 + (if k t = 3 then 2 else 0)*1 at b
      have join : k t = 3 ∨ 1 ≤ d c 5 := by
        rcases prof.2.1 t with one | three | five
        · have sub : ({c,e} : Finset X) ⊆ S.filter (fun p => I t p = true) := by
            intro p hp
            simp only [mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact mem_filter.mpr ⟨hc,hit.2⟩
            · exact mem_filter.mpr ⟨he,hit.1⟩
          have size := card_le_card sub
          change _ ≤ k t at size
          have two : ({c,e} : Finset X).card = 2 := by simp [Ne.symm ne]
          change k t = 1 at one
          rw [two, one] at size
          contradiction
        · exact Or.inl three
        · exact Or.inr (card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,five,hit.2⟩⟩)
      simp only [mem_insert, mem_singleton]
      by_cases ht : k t = 3 <;> simp only [ht, if_true, if_false, mul_one] at b <;> omega
end WeightNineteen


/- Count the five-secants selected by the two-pencil representative. -/
open Finset
namespace WeightNineteen



set_option maxHeartbeats 600000 in
theorem localH2_iff_sparseFive :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1.H2 ↔
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧ ∃ a : X → F,
      (∀ p, (∑ l, a l * (if incidence l p then 1 else 0)) = if p ∈ S then 1 else 0) ∧
      (univ.filter fun l => a l ≠ 0).card ∈ ({25, 29} : Finset ℕ) ∧
      (univ.filter fun l => a l ≠ 0 ∧ k S l = 5).card ≤ 1 ∧
      ∃ c ∈ S, ∃ e ∈ S, e ≠ c ∧ ∀ l,
        a l = (if k S l = 3 then 1 else 0) +
          (if incidence l c then 1 else 0) - (if incidence l e then 1 else 0) := by
  rw [localH2_iff_twoRepresentativeSizes]
  constructor <;> intro exc I rows cols rp cp <;> dsimp only
  · rintro ⟨S,prof,a,rep,size,_,pair⟩
    exact exc I rows cols rp cp ⟨S,prof,a,rep,size,pair⟩
  · rintro ⟨S,prof,a,rep,size,c,hc,e,he,ne,formula⟩
    refine exc I rows cols rp cp ⟨S,prof,a,rep,size,?_,c,hc,e,he,ne,formula⟩
    let k l := (S.filter fun p => I l p = true).card
    let d p (j : ℕ) := (univ.filter fun l => k l = j ∧ I l p = true).card
    let bit (l p : X) : F := if I l p then 1 else 0
    obtain ⟨t,hit,unique⟩ := cp e c ne
    have common : (univ.filter fun l => I l e = true ∧ I l c = true) = {t} := by
      ext l
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨unique l, fun eq => eq ▸ hit⟩
    have bound (l : X) :
        (if a l ≠ 0 then 1 else 0 : ℕ) +
        2*(if k l = 3 ∧ I l c = true then 1 else 0) +
        2*(if k l = 3 ∧ I l e = true then 1 else 0) +
        (if k t = 3 then 0 else 2)*(if I l e = true ∧ I l c = true then 1 else 0) =
        (if k l = 3 then 1 else 0) + (if I l c then 1 else 0) + (if I l e then 1 else 0) +
        (if k t = 3 then 2 else 0)*(if I l e = true ∧ I l c = true then 1 else 0) := by
      rw [formula]
      change (if ((if k l = 3 then 1 else 0 : F) + bit l c - bit l e) ≠ 0 then 1 else 0 : ℕ) + _ + _ + _ = _
      by_cases both : I l e = true ∧ I l c = true
      · have eq := unique l both
        subst l
        by_cases h : k t = 3 <;> simp [bit,h,both.1,both.2] <;> decide
      by_cases h : k l = 3 <;> cases g : I l c <;> cases f : I l e <;> simp [bit,h,g,f] at both ⊢ <;> decide
    have b := sum_congr (s₁ := (univ : Finset X)) rfl fun l _ => bound l
    simp only [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,common,card_singleton,cols] at b
    change _ + 2*d c 3 + 2*d e 3 + _ = _ at b
    have dc : d c 3 + 2*d c 5 = 9 := by simpa [hc] using prof.2.2.2 c
    have de : d e 3 + 2*d e 5 = 9 := by simpa [he] using prof.2.2.2 e
    have three : (univ.filter fun l => k l = 3).card = 37 := prof.2.2.1.2.1
    rw [three] at b
    have cnt (l : X) :
        (if a l ≠ 0 ∧ k l = 5 then 1 else 0 : ℕ) +
        (if k t = 5 then 2 else 0)*(if I l e = true ∧ I l c = true then 1 else 0) =
        (if k l = 5 ∧ I l c = true then 1 else 0) +
        (if k l = 5 ∧ I l e = true then 1 else 0) := by
      rw [formula]
      change (if ((if k l = 3 then 1 else 0 : F) + bit l c - bit l e) ≠ 0 ∧ k l = 5 then 1 else 0 : ℕ) + _ = _
      by_cases both : I l e = true ∧ I l c = true
      · have eq := unique l both
        subst l
        by_cases h : k t = 5
        · simp [bit,both.1,both.2,h]
        · simp [bit,both.1,both.2,h]
      by_cases h : k l = 5 <;> cases g : I l c <;> cases f : I l e <;> simp [bit,h,g,f] at both ⊢ <;> decide
    have v := sum_congr (s₁ := (univ : Finset X)) rfl fun l _ => cnt l
    simp only [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,common,card_singleton] at v
    change _ + _ = d c 5 + d e 5 at v
    change (univ.filter fun l => a l ≠ 0 ∧ k l = 5).card ≤ 1
    simp only [mem_insert,mem_singleton] at size
    have kj : k t = 3 ∨ k t = 5 := by
      rcases prof.2.1 t with one | h | h
      · have sub : ({c,e} : Finset X) ⊆ S.filter (fun p => I t p = true) := by
          intro p hp
          simp only [mem_insert,mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact mem_filter.mpr ⟨hc,hit.2⟩
          · exact mem_filter.mpr ⟨he,hit.1⟩
        have le := card_le_card sub
        have two : ({c,e} : Finset X).card = 2 := by simp [Ne.symm ne]
        rw [two,one] at le
        contradiction
      · exact Or.inl h
      · exact Or.inr h
    let m := (univ.filter fun l => a l ≠ 0).card
    let f := (univ.filter fun l => a l ≠ 0 ∧ k l = 5).card
    change m = 25 ∨ m = 29 at size
    change f ≤ 1
    have b' : m + 2*d c 3 + 2*d e 3 + (if k t = 3 then 0 else 2)*1 =
        37 + 11 + 11 + (if k t = 3 then 2 else 0)*1 := by
      convert b using 1
    have v' : f + (if k t = 5 then 2 else 0)*1 = d c 5 + d e 5 := by
      convert v using 1
    rcases kj with h | h <;> simp [h] at b' v' <;> omega
end WeightNineteen


/- Classify selected lines by their support intersections. -/
open Finset
namespace WeightNineteen



set_option maxHeartbeats 600000 in
theorem localH2_iff_centerTypes :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1.H2 ↔
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (Finset.univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (Finset.univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧ ∃ a : X → F,
      (∀ p, (∑ l, a l * (if incidence l p then 1 else 0)) = if p ∈ S then 1 else 0) ∧
      (univ.filter fun l => a l ≠ 0).card ∈ ({25, 29} : Finset ℕ) ∧
      (univ.filter fun l => a l ≠ 0 ∧ k S l = 5).card ≤ 1 ∧
      (let count (j : ℕ) := (univ.filter fun l => a l ≠ 0 ∧ k S l = j).card
       (count 1, count 3, count 5) ∈ ({(4,21,0), (5,23,1), (6,23,0)} : Finset (ℕ × ℕ × ℕ))) ∧
      ∃ c ∈ S, ∃ e ∈ S, e ≠ c ∧
        (∃ t, incidence t c = true ∧ incidence t e = true ∧
          ((k S t = 3 ∧ d S c 5 + d S e 5 ≤ 1) ∨
           (k S t = 5 ∧ d S c 5 = 1 ∧ d S e 5 = 1))) ∧ ∀ l,
        a l = (if k S l = 3 then 1 else 0) +
          (if incidence l c then 1 else 0) - (if incidence l e then 1 else 0) := by
  rw [localH2_iff_sparseFive]
  constructor <;> intro exc I rows cols rp cp <;> dsimp only
  · rintro ⟨S,prof,a,rep,size,five,_,c,hc,e,he,ne,_,formula⟩
    exact exc I rows cols rp cp ⟨S,prof,a,rep,size,five,c,hc,e,he,ne,formula⟩
  · rintro ⟨S,prof,a,rep,size,five,c,hc,e,he,ne,formula⟩
    let k l := (S.filter fun p => I l p = true).card
    let d p (j : ℕ) := (univ.filter fun l => k l = j ∧ I l p = true).card
    let bit (l p : X) : F := if I l p then 1 else 0
    obtain ⟨t,hit,unique⟩ := cp e c ne
    have common : (univ.filter fun l => I l e = true ∧ I l c = true) = {t} := by
      ext l
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨unique l, fun eq => eq ▸ hit⟩
    have bound (l : X) :
        (if a l ≠ 0 then 1 else 0 : ℕ) +
        2*(if k l = 3 ∧ I l c = true then 1 else 0) +
        2*(if k l = 3 ∧ I l e = true then 1 else 0) +
        (if k t = 3 then 0 else 2)*(if I l e = true ∧ I l c = true then 1 else 0) =
        (if k l = 3 then 1 else 0) + (if I l c then 1 else 0) + (if I l e then 1 else 0) +
        (if k t = 3 then 2 else 0)*(if I l e = true ∧ I l c = true then 1 else 0) := by
      rw [formula]
      change (if ((if k l = 3 then 1 else 0 : F) + bit l c - bit l e) ≠ 0 then 1 else 0 : ℕ) + _ + _ + _ = _
      by_cases both : I l e = true ∧ I l c = true
      · have eq := unique l both
        subst l
        by_cases h : k t = 3 <;> simp [bit,h,both.1,both.2] <;> decide
      by_cases h : k l = 3 <;> cases g : I l c <;> cases f : I l e <;> simp [bit,h,g,f] at both ⊢ <;> decide
    have b := sum_congr (s₁ := (univ : Finset X)) rfl fun l _ => bound l
    simp only [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,common,card_singleton,cols] at b
    change _ + 2*d c 3 + 2*d e 3 + _ = _ at b
    have dc : d c 3 + 2*d c 5 = 9 := by simpa [hc] using prof.2.2.2 c
    have de : d e 3 + 2*d e 5 = 9 := by simpa [he] using prof.2.2.2 e
    have three : (univ.filter fun l => k l = 3).card = 37 := prof.2.2.1.2.1
    rw [three] at b
    have cnt (l : X) :
        (if a l ≠ 0 ∧ k l = 5 then 1 else 0 : ℕ) +
        (if k t = 5 then 2 else 0)*(if I l e = true ∧ I l c = true then 1 else 0) =
        (if k l = 5 ∧ I l c = true then 1 else 0) +
        (if k l = 5 ∧ I l e = true then 1 else 0) := by
      rw [formula]
      change (if ((if k l = 3 then 1 else 0 : F) + bit l c - bit l e) ≠ 0 ∧ k l = 5 then 1 else 0 : ℕ) + _ = _
      by_cases both : I l e = true ∧ I l c = true
      · have eq := unique l both
        subst l
        by_cases h : k t = 5
        · simp [bit,both.1,both.2,h]
        · simp [bit,both.1,both.2,h]
      by_cases h : k l = 5 <;> cases g : I l c <;> cases f : I l e <;> simp [bit,h,g,f] at both ⊢ <;> decide
    have v := sum_congr (s₁ := (univ : Finset X)) rfl fun l _ => cnt l
    simp only [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,common,card_singleton] at v
    change _ + _ = d c 5 + d e 5 at v

    have allowed := size
    simp only [mem_insert,mem_singleton] at size
    have kj : k t = 3 ∨ k t = 5 := by
      rcases prof.2.1 t with one | h | h
      · have sub : ({c,e} : Finset X) ⊆ S.filter (fun p => I t p = true) := by
          intro p hp
          simp only [mem_insert,mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact mem_filter.mpr ⟨hc,hit.2⟩
          · exact mem_filter.mpr ⟨he,hit.1⟩
        have le := card_le_card sub
        have two : ({c,e} : Finset X).card = 2 := by simp [Ne.symm ne]
        rw [two,one] at le
        contradiction
      · exact Or.inl h
      · exact Or.inr h
    let m := (univ.filter fun l => a l ≠ 0).card
    let f := (univ.filter fun l => a l ≠ 0 ∧ k l = 5).card
    change m = 25 ∨ m = 29 at size

    have b' : m + 2*d c 3 + 2*d e 3 + (if k t = 3 then 0 else 2)*1 =
        37 + 11 + 11 + (if k t = 3 then 2 else 0)*1 := by
      convert b using 1
    have v' : f + (if k t = 5 then 2 else 0)*1 = d c 5 + d e 5 := by
      convert v using 1
    let count (j : ℕ) := (univ.filter fun l => a l ≠ 0 ∧ k l = j).card
    have per (l : X) :
        (if a l ≠ 0 then 1 else 0 : ℕ) + (if k l = 3 then 1 else 0) +
          2*(if I l e = true ∧ I l c = true then 1 else 0) =
        2*(if a l ≠ 0 ∧ k l = 3 then 1 else 0) + (if I l e then 1 else 0) +
          (if I l c then 1 else 0) := by
      rw [formula]
      by_cases h : k l = 3 <;> cases g : I l c <;> cases j : I l e <;>
        simp [k] at h ⊢ <;> simp [h,g,j] <;> decide
    have u := sum_congr (s₁ := (univ : Finset X)) rfl fun l _ => per l
    simp only [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,common,card_singleton,cols,three] at u
    change m + 37 + 2*1 = 2*count 3 + 11 + 11 at u
    have parts (l : X) : (if a l ≠ 0 then 1 else 0 : ℕ) =
        (if a l ≠ 0 ∧ k l = 1 then 1 else 0) + (if a l ≠ 0 ∧ k l = 3 then 1 else 0) +
        (if a l ≠ 0 ∧ k l = 5 then 1 else 0) := by
      have h : k l = 1 ∨ k l = 3 ∨ k l = 5 := prof.2.1 l
      rcases h with h|h|h <;> simp [h]
    have w := sum_congr (s₁ := (univ : Finset X)) rfl fun l _ => parts l
    simp only [sum_add_distrib,sum_boole,Nat.cast_id] at w
    change m = count 1 + count 3 + f at w
    refine exc I rows cols rp cp ⟨S,prof,a,rep,allowed,five,?census,c,hc,e,he,ne,?centers,formula⟩
    case centers =>
      refine ⟨t,hit.2,hit.1,?_⟩
      change (k t = 3 ∧ d c 5 + d e 5 ≤ 1) ∨ (k t = 5 ∧ d c 5 = 1 ∧ d e 5 = 1)
      rcases kj with h | h
      · left
        refine ⟨h,?_⟩
        simp [h] at b'
        omega
      · right
        have pos (p : X) (hp : I t p = true) : 0 < d p 5 :=
          card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,h,hp⟩⟩
        have pc := pos c hit.2
        have pe := pos e hit.1
        simp [h] at b'
        exact ⟨h,by omega,by omega⟩
    change (count 1, count 3, f) ∈ _
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    rcases kj with h | h <;> simp [h] at b' v' <;> omega
end WeightNineteen


namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R3

open Finset

def H1 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧ ∃ a : Fin 111 → ZMod 2,
      (∀ p, (∑ l, a l * (if incidence l p then 1 else 0)) = if p ∈ S then 1 else 0) ∧
      (let count (j : ℕ) := (univ.filter fun l => a l ≠ 0 ∧ k S l = j).card
       (count 1, count 3, count 5) = (4,21,0)) ∧
      ∃ c ∈ S, ∃ e ∈ S, e ≠ c ∧
        (∃ t, incidence t c = true ∧ incidence t e = true ∧
          ((k S t = 3 ∧ d S c 5 + d S e 5 ≤ 1) ∨
           (k S t = 5 ∧ d S c 5 = 1 ∧ d S e 5 = 1))) ∧ ∀ l,
        a l = (if k S l = 3 then 1 else 0) +
          (if incidence l c then 1 else 0) - (if incidence l e then 1 else 0)

def H2 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧ ∃ a : Fin 111 → ZMod 2,
      (∀ p, (∑ l, a l * (if incidence l p then 1 else 0)) = if p ∈ S then 1 else 0) ∧
      (let count (j : ℕ) := (univ.filter fun l => a l ≠ 0 ∧ k S l = j).card
       (count 1, count 3, count 5) = (5,23,1)) ∧
      ∃ c ∈ S, ∃ e ∈ S, e ≠ c ∧
        (∃ t, incidence t c = true ∧ incidence t e = true ∧
          ((k S t = 3 ∧ d S c 5 + d S e 5 ≤ 1) ∨
           (k S t = 5 ∧ d S c 5 = 1 ∧ d S e 5 = 1))) ∧ ∀ l,
        a l = (if k S l = 3 then 1 else 0) +
          (if incidence l c then 1 else 0) - (if incidence l e then 1 else 0)

def H3 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let k (S : Finset (Fin 111)) (l : Fin 111) := (S.filter fun p => incidence l p = true).card
    let n (S : Finset (Fin 111)) (j : Nat) := (univ.filter fun l => k S l = j).card
    let d (S : Finset (Fin 111)) (p : Fin 111) (j : Nat) :=
      (univ.filter fun l => k S l = j ∧ incidence l p = true).card
    let profile (S : Finset (Fin 111)) := S.card = 19 ∧
      (∀ l, k S l = 1 ∨ k S l = 3 ∨ k S l = 5) ∧
      (n S 1 = 68 ∧ n S 3 = 37 ∧ n S 5 = 6) ∧
      ∀ p, d S p 3 + 2*d S p 5 = if p∈S then 9 else 4
    ¬ ∃ S, profile S ∧ ∃ a : Fin 111 → ZMod 2,
      (∀ p, (∑ l, a l * (if incidence l p then 1 else 0)) = if p ∈ S then 1 else 0) ∧
      (let count (j : ℕ) := (univ.filter fun l => a l ≠ 0 ∧ k S l = j).card
       (count 1, count 3, count 5) = (6,23,0)) ∧
      ∃ c ∈ S, ∃ e ∈ S, e ≠ c ∧
        (∃ t, incidence t c = true ∧ incidence t e = true ∧
          ((k S t = 3 ∧ d S c 5 + d S e 5 ≤ 1) ∨
           (k S t = 5 ∧ d S c 5 = 1 ∧ d S e 5 = 1))) ∧ ∀ l,
        a l = (if k S l = 3 then 1 else 0) +
          (if incidence l c then 1 else 0) - (if incidence l e then 1 else 0)

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1.H2 := by
  intro first second third
  apply WeightNineteen.localH2_iff_centerTypes.mpr
  intro I rows cols rp cp
  dsimp only
  rintro ⟨S, prof, a, rep, _, _, counts, centers⟩
  simp only [mem_insert, mem_singleton] at counts
  rcases counts with h | h | h
  · exact first I rows cols rp cp ⟨S, prof, a, rep, h, centers⟩
  · exact second I rows cols rp cp ⟨S, prof, a, rep, h, centers⟩
  · exact third I rows cols rp cp ⟨S, prof, a, rep, h, centers⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R3
