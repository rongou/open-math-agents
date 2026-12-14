import OMAReductions.R_arxiv_2402_01471_R2_H4_R1_H2_R1_H3_R1
namespace H4Base11RootA
open List (flatMap filter map)
open Fin (divNat modNat)

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2
-- Lemma 13: two different increasing pairs with equal sums are nested.
private def nested_collision {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
   (p q : Fin k × Fin k) (hn : p ≠ q)
   (he : a p.1 + a p.2 = a q.1 + a q.2) :
   (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2) := by
 rcases lt_trichotomy p.1 q.1 with h | h | h
 · left
   refine ⟨h, ?_⟩
   have hh := hs h
   apply hs.lt_iff_lt.mp
   omega
 · have ht : p.2 = q.2 := hs.injective (by rw [h] at he; omega)
   exact False.elim (hn (Prod.ext h ht))
 · right
   refine ⟨h, ?_⟩
   have hh := hs h
   apply hs.lt_iff_lt.mp
   omega
private def adj (a : Fin 11 → ℕ) (hs : StrictMono a) :
   a 0 < a 1 ∧ a 1 < a 2 ∧ a 2 < a 3 ∧ a 3 < a 4 ∧ a 4 < a 5 ∧ a 5 < a 6 ∧ a 6 < a 7 ∧ a 7 < a 8 ∧ a 8 < a 9 ∧ a 9 < a 10 :=
 ⟨hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel)⟩
-- Lemma 15: primitive integer scaling, using an integral scale.
private def primitive_scale {k : ℕ} (a v : Fin k → ℕ) (d : ℕ)
   (hg : (Finset.univ.image a).gcd id = 1)
   (hv : ∀ i, a i = v i * d) : a = v := by
 have hd : d ∣ (Finset.univ.image a).gcd id := Finset.dvd_gcd_iff.mpr (by
   intro x hx
   obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
   change d ∣ a i
   rw [hv i]
   exact dvd_mul_left d (v i))
 rw [hg] at hd
 have hd := Nat.eq_one_of_dvd_one hd
 funext i
 rw [hv i, hd, Nat.mul_one]
private def terminal (a v : Fin 11 → ℕ) (d : ℕ)
   (hg : (Finset.univ.image a).gcd id = 1) (hl : 17 ≤ a 10)
   (hb : (restrictedSumset (Finset.univ.image a)).card < 26)
   (hv : ∀ i, a i = v i * d)
   (hc : v 10 < 17 ∨ 26 ≤ (restrictedSumset (Finset.univ.image v)).card):False:=by
 have he := primitive_scale a v d hg hv
 subst a
 rcases hc with hc | hc <;> omega


open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2
private def collision_auto {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
   (P : List (Fin k × Fin k)) (hn : P.Nodup) (hv : ∀ p ∈ P, p.1 < p.2)
   (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
   ∃ p ∈ P, ∃ q ∈ P, p.1 < q.1 ∧ q.2 < p.2 ∧
     a p.1+a p.2=a q.1+a q.2 := by
 have hcard : (restrictedSumset (Finset.univ.image a)).card < P.toFinset.card := by
   rwa [List.toFinset_card_of_nodup hn]
 obtain ⟨p, hp, q, hq, hne, he⟩ :=
   Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
     (f := fun p => a p.1 + a p.2) (by
       intro p hp
       have hp := List.mem_toFinset.mp hp
       exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨p.1, by simp, rfl⟩)
         (Finset.mem_image.mpr ⟨p.2, by simp, rfl⟩) (hs (hv p hp)).ne)
 have hp := List.mem_toFinset.mp hp
 have hq := List.mem_toFinset.mp hq
 rcases nested_collision a hs p q hne he with h | h
 · exact ⟨p,hp,q,hq,h.1,h.2,he⟩
 · exact ⟨q,hq,p,hp,h.1,h.2,he.symm⟩


open OMA.S_arxiv_2402_01471
private def decoded_injective {k : ℕ} :
   Function.Injective (fun p : Fin (k*k) => (p.divNat,p.modNat)) := by
 intro p q he
 have hd := congrArg (fun z : Fin k × Fin k => z.1.val) he
 have hm := congrArg (fun z : Fin k × Fin k => z.2.val) he
 change p.val/k=q.val/k at hd
 change p.val%k=q.val%k at hm
 apply Fin.ext
 have hp := Nat.mod_add_div p.val k
 have hq := Nat.mod_add_div q.val k
 rw [hd,hm] at hp
 omega
private def hit {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
   (P : List (Fin (k*k)))
   (hn : P.Nodup)
   (hv : ∀ p ∈ P, p.divNat < p.modNat)
   (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
   ∃ r ∈ P.flatMap (fun p =>
     (P.filter fun q => p.divNat < q.divNat ∧ q.modNat < p.modNat).map
       (fun q => (p.divNat,q.divNat,q.modNat,p.modNat))),
     a r.1+a r.2.2.2=a r.2.1+a r.2.2.1 := by
 obtain ⟨p,hp,q,hq,hi,hj,he⟩ := collision_auto a hs
   (P.map fun p => (p.divNat,p.modNat)) (List.Nodup.map decoded_injective hn) (by
     intro p hp
     obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
     exact hv q hq) (by simpa using hb)
 obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
 obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
 refine ⟨(u.divNat,v.divNat,v.modNat,u.modNat), ?_, he⟩
 apply List.mem_flatMap.mpr
 refine ⟨u,hu,List.mem_map.mpr ⟨v,?_,rfl⟩⟩
 exact List.mem_filter.mpr ⟨hv, by simpa using And.intro hi hj⟩



private def pair_count {k : ℕ} (a : Fin k → ℕ) (P : List (Fin (k*k)))
   (hv : ∀ p ∈ P, a p.divNat ≠ a p.modNat)
   (hn : (P.map fun p => a p.divNat+a p.modNat).Nodup) :
   P.length ≤ (restrictedSumset (Finset.univ.image a)).card := by
 have he : (P.map fun p => a p.divNat+a p.modNat).toFinset.card=P.length := by
   rw [List.toFinset_card_of_nodup hn,List.length_map]
 rw [← he]
 apply Finset.card_le_card
 intro s hs
 obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
 exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨p.divNat,by simp,rfl⟩)
   (Finset.mem_image.mpr ⟨p.modNat,by simp,rfl⟩) (hv p hp)
private def third_left (a : Fin 11 → ℕ) (hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
     0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
   a 0+a 3=a 1+a 2 := by
 obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 3 (by decide +kernel)
 have hpv : p.val ∈ Finset.Icc 1 1 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 have hqv : q.val ∈ Finset.Icc 2 2 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega
private def generation_left (a : Fin 11 → ℕ) (hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
     0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) :
   a 0+a 5=a 1+a 2 ∨ a 0+a 5=a 1+a 3 ∨ a 0+a 5=a 1+a 4 ∨ a 0+a 5=a 2+a 3 ∨ a 0+a 5=a 2+a 4 ∨ a 0+a 5=a 3+a 4 := by
 obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgl 5 (by decide +kernel)
 have hpv : p.val ∈ Finset.Icc 1 3 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 have hqv : q.val ∈ Finset.Icc 2 4 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega
private def third_right (a : Fin 11 → ℕ) (hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
     i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q) :
   a 7+a 10=a 8+a 9 := by
 obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 7 (by decide +kernel)
 have hpv : p.val ∈ Finset.Icc 8 8 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 have hqv : q.val ∈ Finset.Icc 9 9 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega
private def fourth_right (a : Fin 11 → ℕ) (hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
     i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q) :
   a 6+a 10=a 7+a 8 ∨ a 6+a 10=a 7+a 9 ∨ a 6+a 10=a 8+a 9 := by
 obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 6 (by decide +kernel)
 have hpv : p.val ∈ Finset.Icc 7 8 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 have hqv : q.val ∈ Finset.Icc 8 9 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega
private def generation_right (a : Fin 11 → ℕ) (hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
     i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q) :
   a 5+a 10=a 6+a 7 ∨ a 5+a 10=a 6+a 8 ∨ a 5+a 10=a 6+a 9 ∨ a 5+a 10=a 7+a 8 ∨ a 5+a 10=a 7+a 9 ∨ a 5+a 10=a 8+a 9 := by
 obtain ⟨p,q,hp,hpq,hqi,he⟩ := hgr 5 (by decide +kernel)
 have hpv : p.val ∈ Finset.Icc 6 8 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 have hqv : q.val ∈ Finset.Icc 7 9 := by
   simp only [Finset.mem_Icc]; change _ < _ at hqi; change _ < _ at hp; omega
 fin_cases p <;> fin_cases q <;> simp only [Fin.reduceFinMk] at hp hpq hqi he ⊢ <;> omega
private def mem_restricted {A : Finset ℕ} {s : ℕ} :
   s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
 simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter,
   Prod.exists]
 aesop
private def reflect_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
   (A.image (fun a => l - a)).card = A.card := by
 apply Finset.card_image_of_injOn
 intro a ha b hb he
 dsimp at he
 have := hA a ha
 have := hA b hb
 omega
private def restricted_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
   restrictedSumset (A.image (fun a => l - a)) =
     (restrictedSumset A).image (fun s => 2 * l - s) := by
 ext s
 constructor
 · intro hs
   obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
   obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
   obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
   have hxL := hA x hx
   have hyL := hA y hy
   exact Finset.mem_image.mpr ⟨x+y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
 · intro hs
   obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
   obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
   have haL := hA a ha
   have hbL := hA b hb
   exact mem_restricted.mpr ⟨l-a, Finset.mem_image.mpr ⟨a,ha,rfl⟩,
     l-b, Finset.mem_image.mpr ⟨b,hb,rfl⟩, by omega, by omega⟩
private def reflect_sum_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
   (restrictedSumset (A.image (fun a => l - a))).card = (restrictedSumset A).card := by
 rw [restricted_reflect A l hA]
 apply reflect_card
 intro s hs
 obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
 have := hA a ha
 have := hA b hb
 omega
private def reflect_gcd (A : Finset ℕ) (l : ℕ) (h0 : 0 ∈ A) (hl : l ∈ A)
   (hA : ∀ a ∈ A, a ≤ l) :
   (A.image (fun a => l-a)).gcd id = A.gcd id := by
 apply Nat.dvd_antisymm
 · apply Finset.dvd_gcd_iff.mpr
   intro a ha
   have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
   have haR : l-a ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨a,ha,rfl⟩
   have hdl := Finset.gcd_dvd hlR (f := id)
   have hda := Finset.gcd_dvd haR (f := id)
   have hh := Nat.dvd_sub hdl hda
   simpa only [id_eq, Nat.sub_sub_self (hA a ha)] using hh
 · apply Finset.dvd_gcd_iff.mpr
   intro a ha
   obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
   exact Nat.dvd_sub (Finset.gcd_dvd hl (f := id)) (Finset.gcd_dvd hb (f := id))
private def cases_of_mem {α : Type*} (p : α → Prop) (L : List α)
    (h : ∃ x ∈ L, p x) : L.foldr (fun x rest => p x ∨ rest) False := by
  revert h
  induction L with
  | nil => intro h; obtain ⟨x,hx,_⟩ := h; cases hx
  | cons x xs ih =>
    intro h
    rcases (List.exists_mem_cons_iff p x xs).mp h with hx | hx
    · exact Or.inl hx
    · exact Or.inr (ih hx)

private def nodupCertificate {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupCertificate xs

private def nodupCertificate_sound {α : Type*} [BEq α] [LawfulBEq α]
    (L : List α) (h : nodupCertificate L = true) : L.Nodup := by
  revert h
  induction L with
  | nil => intro h; exact List.nodup_nil
  | cons x xs ih =>
    intro h
    change (!xs.contains x && nodupCertificate xs) = true at h
    obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp h
    exact List.nodup_cons.mpr ⟨by simpa using hx, ih ht⟩

private def collision_explicit {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (P : List (Fin k × Fin k)) (R : List (Fin k × Fin k × Fin k × Fin k))
    (hn : nodupCertificate P = true)
    (hv : P.all (fun p => decide (p.1 < p.2)) = true)
    (hc : P.all (fun p => P.all (fun q =>
      !(decide (p.1 < q.1) && decide (q.2 < p.2)) || R.contains (p.1,q.1,q.2,p.2))) = true)
    (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
    R.foldr (fun r rest => (a r.1+a r.2.2.2=a r.2.1+a r.2.2.1) ∨ rest) False := by
  obtain ⟨p,hp,q,hq,hi,hj,he⟩ := collision_auto a hs P (nodupCertificate_sound P hn)
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp hv p hp)) hb
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hc p hp) q hq
  have hr : (p.1,q.1,q.2,p.2) ∈ R := by simpa [hi,hj] using hc
  exact cases_of_mem _ R ⟨(p.1,q.1,q.2,p.2),hr,he⟩

private def pair_bound {k : ℕ} (a : Fin k → ℕ) (P : List (Fin k × Fin k))
    (hv : ∀ p ∈ P, a p.1 ≠ a p.2)
    (hn : (P.map fun p => a p.1+a p.2).Nodup) :
    P.length ≤ (restrictedSumset (Finset.univ.image a)).card := by
  have he : (P.map fun p => a p.1+a p.2).toFinset.card=P.length := by
    rw [List.toFinset_card_of_nodup hn,List.length_map]
  rw [← he]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨p.1,by simp,rfl⟩)
    (Finset.mem_image.mpr ⟨p.2,by simp,rfl⟩) (hv p hp)

section Nodes
variable (a : Fin 11 → ℕ)
 (H : Unit → StrictMono a ∧ a 0=0 ∧ (Finset.univ.image a).gcd id=1 ∧
   17 ≤ a 10 ∧ (restrictedSumset (Finset.univ.image a)).card < 26 ∧
   (∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
     0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q) ∧ (∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
     i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q))
include H
private def mirror_context :
   ∃ b : Fin 11 → ℕ, (Unit → StrictMono b ∧ b 0=0 ∧ (Finset.univ.image b).gcd id=1 ∧
   17 ≤ b 10 ∧ (restrictedSumset (Finset.univ.image b)).card < 26 ∧
   (∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
     0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ b 0+b i=b p+b q) ∧ (∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
     i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ b i+b 10=b p+b q)) ∧ ∀ i : Fin 11, b i+a i.rev=a 10 := by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 let b : Fin 11 → ℕ := fun i => a 10-a i.rev
 have hm (i : Fin 11) : b i+a i.rev=a 10 := by
   apply Nat.sub_add_cancel
   exact hs.monotone (Fin.le_last _)
 have hsb : StrictMono b := by
   intro i j hij
   have hh := hs (Fin.rev_lt_rev.mpr hij)
   have hi := hm i
   have hj := hm j
   omega
 have hzb : b 0=0 := by
   have hh := hm 0
   change b 0+a 10=a 10 at hh
   omega
 have htb : b 10=a 10 := by
   have hh := hm 10
   change b 10+a 0=a 10 at hh
   omega
 have hA : Finset.univ.image b = (Finset.univ.image a).image (fun x => a 10-x) := by
   ext x
   simp only [Finset.mem_image, Finset.mem_univ, true_and]
   constructor
   · rintro ⟨i,rfl⟩
     exact ⟨a i.rev,⟨i.rev,rfl⟩,rfl⟩
   · rintro ⟨_,⟨i,rfl⟩,rfl⟩
     refine ⟨i.rev,?_⟩
     dsimp [b]
     rw [Fin.rev_rev]
 have hbound : ∀ x ∈ Finset.univ.image a, x ≤ a 10 := by
   intro x hx
   obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
   exact hs.monotone (Fin.le_last _)
 have hzero : 0 ∈ Finset.univ.image a :=
   Finset.mem_image.mpr ⟨0,Finset.mem_univ _,hz⟩
 have htop : a 10 ∈ Finset.univ.image a :=
   Finset.mem_image.mpr ⟨10,Finset.mem_univ _,rfl⟩
 have hgb : (Finset.univ.image b).gcd id=1 := by
   rw [hA,reflect_gcd _ _ hzero htop hbound,hg]
 have hbb : (restrictedSumset (Finset.univ.image b)).card < 26 := by
   rw [hA,reflect_sum_card _ _ hbound]
   exact hb
 have hglb : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
     0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ b 0+b i=b p+b q := by
   intro i hi
   have hir : i.rev.val+3 < 11 := by
     change 11-(i.val+1)+3 < 11
     omega
   obtain ⟨p,q,hip,hpq,hqt,he⟩ := hgr i.rev hir
   have hp := hm q.rev
   have hq := hm p.rev
   have hh := hm i
   simp only [Fin.rev_rev] at hp hq
   refine ⟨q.rev,p.rev,?_,?_,?_,?_⟩
   · change 0 < 11-(q.val+1)
     omega
   · change 11-(q.val+1) < 11-(p.val+1)
     omega
   · change 11-(p.val+1) < i.val
     change 11-(i.val+1) < p.val at hip
     have := i.isLt
     omega
   · omega
 have hgrb : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
     i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ b i+b 10=b p+b q := by
   intro i hi
   have hir : 3 ≤ i.rev.val := by
     change 3 ≤ 11-(i.val+1)
     omega
   obtain ⟨p,q,hp0,hpq,hqi,he⟩ := hgl i.rev hir
   have hp := hm q.rev
   have hq := hm p.rev
   have hh := hm i
   simp only [Fin.rev_rev] at hp hq
   refine ⟨q.rev,p.rev,?_,?_,?_,?_⟩
   · change i.val < 11-(q.val+1)
     change q.val < 11-(i.val+1) at hqi
     omega
   · change 11-(q.val+1) < 11-(p.val+1)
     have := p.isLt
     have := q.isLt
     omega
   · change 11-(p.val+1) < 10
     omega
   · omega
 exact ⟨b,(fun _ => ⟨hsb,hzb,hgb,by omega,hbb,hglb,hgrb⟩),hm⟩
set_option maxHeartbeats 1000000 in
private def n5(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4)(m:a 2+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,6,8,9,10,11] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n6(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4)(m:a 2+a 7=a 5+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,6,9,10,12,13] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n7(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4)(m:a 3+a 9=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,6,10,11,14,15] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n4(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(2,7),(1,6),(2,6),(3,7),(3,9),(3,6),(4,6),(3,8),(4,9),(5,6),(4,8),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(2,3,6,7),(2,4,6,7),(2,5,6,7),(3,4,6,7),(3,5,6,7),(3,4,6,9),(3,5,6,9),(3,4,8,9),(3,5,8,9),(3,6,8,9),(3,4,6,8),(3,5,6,8),(4,5,6,9),(4,5,8,9),(4,6,8,9),(4,5,6,8),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,b,d,e,f,g,j,k,he]
 · exact n5 a H b c d e f g j k he
 · exact n6 a H b c d e f g j k he
 · linarith only [h8,e,f,g,j,k,he]
 · exact n5 a H b c d e f g j k (by linarith only [b,f,he])
 · linarith only [h8,h9,c,e,f,g,j,k,he]
 · linarith only [h8,c,d,e,f,g,j,k,he]
 · exact n5 a H b c d e f g j k (by linarith only [b,d,e,f,g,j,k,he])
 · exact n6 a H b c d e f g j k (by linarith only [b,d,e,f,g,j,k,he])
 · exact n7 a H b c d e f g j k he
 · linarith only [h6,c,f,g,j,k,he]
 · linarith only [h8,c,d,e,f,g,j,k,he]
 · linarith only [h8,h9,c,d,e,f,g,j,k,he]
 · exact n5 a H b c d e f g j k (by linarith only [b,e,g,j,k,he])
 · exact n6 a H b c d e f g j k (by linarith only [b,d,e,f,g,j,k,he])
 · linarith only [h6,c,d,f,g,j,k,he]
 · exact n5 a H b c d e f g j k (by linarith only [b,d,e,f,g,j,k,he])
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n9(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 3+a 4)(m:a 4+a 9=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,7,10,12,13,15] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n8(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 3+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(0,6),(1,6),(3,6),(3,7),(2,6),(4,6),(4,7),(4,8),(4,9),(4,10),(5,6),(3,8),(5,9),(5,8),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(3,4,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,6,9),(4,5,8,9),(4,5,6,10),(4,5,9,10),(4,5,8,10),(4,7,9,10),(3,4,6,8),(3,4,7,8),(3,5,6,8),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,b,d,f,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,b,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
 · exact n9 a H b c d e f g j k (by linarith only [c,g,he])
 · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,b,d,f,g,j,k,he]
 · linarith only [h8,h9,b,d,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,b,c,f,g,j,k,he]
 · linarith only [h6,b,c,f,g,j,k,he]
 · linarith only [h6,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n10(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(3,8),(4,5),(3,7),(4,8),(4,7),(4,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(0,2,5,6),(0,3,5,6),(0,4,5,6),(1,2,5,6),(1,3,5,6),(1,4,5,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,8),(3,4,7,8),(3,4,5,7),(4,5,8,9),(4,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,b,e,g,k,he]
 · linarith only [h8,h9,b,d,e,g,j,k,he]
 · linarith only [h8,h9,b,d,e,g,j,k,he]
 · linarith only [h8,h9,b,d,e,g,j,k,he]
 · linarith only [h8,b,d,e,g,j,k,he]
 · linarith only [h8,h9,b,d,e,g,j,k,he]
 · linarith only [h8,h9,b,d,e,g,j,k,he]
 · linarith only [h8,e,g,k,he]
 · linarith only [h8,h9,b,d,e,g,k,he]
 · linarith only [h8,b,d,e,g,k,he]
 · linarith only [h5,b,c,d,g,k,he]
 · linarith only [h8,b,c,d,e,k,he]
 · linarith only [h5,b,d,k,he]
 · linarith only [h5,b,e,f,g,k,he]
 · linarith only [h5,b,e,f,g,k,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n11(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 2+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,4),(2,5),(3,5),(3,6),(3,8),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(3,7),(5,7),(5,9),(5,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(3,4,5,6),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,5,7,8),(4,5,7,8),(4,5,7,9),(4,5,8,9),(4,5,7,10),(4,5,9,10),(4,5,8,10),(4,6,9,10),(4,7,9,10),(3,4,5,7),(3,4,6,7),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n5 a H b c d e f g j (by linarith only [f,j,he]) k
 · linarith only [h8,h9,b,c,d,e,g,k,he]
 · linarith only [h8,h9,b,c,d,e,k,he]
 · exact n5 a H b c d e f g j (by linarith only [c,f,g,j,he]) k
 · linarith only [h8,b,c,e,f,k,he]
 · exact n5 a H b c d e f g j (by linarith only [c,d,f,g,j,he]) k
 · linarith only [h0,b,c,d,e,f,k,he]
 · exact n5 a H b c d e f g j (by linarith only [b,e,g,j,k,he]) k
 · linarith only [h8,h9,b,c,d,e,f,k,he]
 · exact n5 a H b c d e f g j (by linarith only [d,f,g,j,he]) k
 · linarith only [h0,b,d,e,f,k,he]
 · linarith only [h0,f,g,he]
 · linarith only [h0,b,d,f,g,k,he]
 · linarith only [h8,h9,b,d,e,g,k,he]
 · linarith only [h0,b,k,he]
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n13(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 5+a 9=a 6+a 8)(m:a 0+a 6=a 3+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,7,11,13,15,17] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · right; exact pair_count ![0,1,2,3,4,5,7,11,13,15,17] [1,2,3,4,5,6,7,8,9,10,16,17,18,19,20,21,28,32,39,43,54,65,76,86,87,98] (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 1000000 in
private def n14(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 5+a 9=a 6+a 8)(m:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h5.le
 apply terminal a ![0,2,4,6,8,10,11,13,14,15,16] (a 6-a 5) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,b,e,g,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n12(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(0,2,5,6),(1,2,5,6),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,5,8,10),(4,5,9,10),(4,7,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n5 a H b c d e f g j (by linarith only [d,f,j,he]) (by linarith only [b,d,e,g,k,he])
 · exact n13 a H b c d e f g j k (by linarith only [b,f,he])
 · exact n5 a H b c d e f g j (by linarith only [f,he]) (by linarith only [b,d,e,g,j,k,he])
 · exact n14 a H b c d e f g j k he
 · exact n5 a H b c d e f g j (by linarith only [c,f,g,j,he]) (by linarith only [b,c,d,e,g,k,he])
 · exact n5 a H b c d e f g j (by linarith only [d,f,j,k,he]) (by linarith only [b,d,e,f,g,k,he])
 · exact n14 a H b c d e f g j k (by linarith only [b,e,f,he])
 · exact n5 a H b c d e f g j (by linarith only [d,f,g,j,he]) (by linarith only [b,d,e,f,g,k,he])
 · linarith only [h4,h8,e,k,he]
 · linarith only [h5,e,k,he]
 · linarith only [h5,e,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n3(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(0,2,5,6),(1,2,5,6),(2,3,6,7),(2,4,6,7),(3,4,6,7),(4,5,7,8),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · exact n4 a H b c d e f g j (by linarith only [d,f,j,he])
 · exact n8 a H b c d e f g j (by linarith only [b,f,he])
 · exact n4 a H b c d e f g j (by linarith only [f,he])
 · exact n10 a H b c d e f g j he
 · exact n11 a H b c d e f g j he
 · exact n10 a H b c d e f g j (by linarith only [b,d,he])
 · exact n4 a H b c d e f g j (by linarith only [c,d,f,g,j,he])
 · exact n12 a H b c d e f g j he
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n40(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,8),(0,3),(0,4),(1,8),(0,5),(0,6),(2,8),(0,7),(1,7),(3,8),(2,7),(2,9),(4,8),(3,9),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,7,8),(0,2,7,8),(1,2,7,8),(2,3,8,9),(2,4,8,9),(3,4,8,9),(4,5,9,10),(4,6,9,10),(4,7,9,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,c,d,f,g,j,k,he]
 · linarith only [h8,h9,c,d,f,g,j,k,he]
 · linarith only [h8,c,f,g,k,he]
 · linarith only [h7,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,d,f,g,j,k,he]
 · linarith only [h7,c,f,g,j,k,he]
 · linarith only [h8,d,f,g,j,k,he]
 · linarith only [h8,h9,d,f,g,j,k,he]
 · linarith only [h8,h9,d,e,f,g,j,k,he]
 · linarith only [h8,g,he]
 · linarith only [h8,h9,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n42(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 2+a 8=a 3+a 7)(m:a 2+a 6=a 4+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,7,9,10,11,12] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n41(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 2+a 8=a 3+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,9),(5,6),(4,8),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,9),(4,5,8,9),(4,5,6,8),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,c,g,k,he]
 · exact n42 a H b c d e f g j k he
 · linarith only [h8,b,c,d,g,k,he]
 · linarith only [h8,h9,b,c,d,e,g,k,he]
 · linarith only [h8,b,c,d,e,k,he]
 · exact n42 a H b c d e f g j k (by linarith only [b,e,f,g,he])
 · linarith only [h8,b,c,e,f,k,he]
 · linarith only [h8,h9,b,e,f,k,he]
 · exact n42 a H b c d e f g j k (by linarith only [c,d,f,g,k,he])
 · linarith only [h5,b,e,f,g,k,he]
 · linarith only [h8,g,he]
 · linarith only [h8,h9,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n43(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 3+a 9=a 4+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,10),(5,7),(4,9),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(2,3,5,6),(2,3,5,7),(2,3,6,7),(2,4,6,7),(3,4,6,7),(4,5,7,8),(4,5,7,10),(4,5,9,10),(4,6,9,10),(4,7,9,10),(4,5,7,9),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h7,b,c,d,g,k,he]
 · linarith only [h8,h9,b,d,e,g,k,he]
 · linarith only [h7,b,c,d,e,k,he]
 · exact n42 a H b c d e f g j (by linarith only [c,e,k,he]) (by linarith only [e,g,he])
 · linarith only [h7,c,e,k,he]
 · exact n42 a H b c d e f g j (by linarith only [b,f,he]) (by linarith only [b,c,f,g,k,he])
 · linarith only [h7,c,d,f,k,he]
 · exact n42 a H b c d e f g j (by linarith only [b,c,f,he]) (by linarith only [b,f,g,k,he])
 · linarith only [h0,d,f,g,k,he]
 · linarith only [h8,h9,d,e,f,g,k,he]
 · linarith only [h7,d,f,k,he]
 · linarith only [h8,g,he]
 · linarith only [h8,h9,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n39(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(1,7),(0,5),(1,5),(2,6),(2,7),(2,8),(3,7),(3,8),(4,8),(4,9),(4,10),(3,9),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(1,2,6,7),(2,3,7,8),(4,5,9,10),(4,6,9,10),(4,7,9,10),(3,4,8,9),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n40 a H b c d e f g j (by linarith only [d,f,j,he])
 · exact n40 a H b c d e f g j (by linarith only [e,f,g,he])
 · exact n41 a H b c d e f g j he
 · exact n41 a H b c d e f g j (by linarith only [b,c,f,he])
 · linarith only [h4,h8,g,he]
 · linarith only [h4,h5,h8,e,he]
 · exact n43 a H b c d e f g j he
 · linarith only [h8,g,he]
 · linarith only [h8,h9,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n53(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 7)(j:a 1+a 4=a 2+a 3)(k:a 1+a 6=a 3+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(1,7),(1,9),(0,5),(0,6),(2,7),(2,9),(1,6),(2,6),(3,7),(3,9),(2,8),(3,8),(4,7),(4,9),(4,8),(4,10),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(1,2,6,7),(1,2,7,9),(1,2,6,9),(1,3,7,9),(1,2,8,9),(1,3,8,9),(1,4,7,9),(1,4,8,9),(1,5,8,9),(1,6,8,9),(2,3,7,9),(2,3,8,9),(2,4,7,9),(2,4,8,9),(2,5,8,9),(2,6,8,9),(3,4,7,9),(3,4,8,9),(3,5,8,9),(3,6,8,9),(2,3,7,8),(2,4,7,8),(3,4,7,8),(4,5,8,9),(4,6,8,9),(4,5,8,10),(4,5,9,10),(4,6,8,10),(4,6,9,10),(4,7,9,10),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h7,b,e,f,g,k,he]
 · linarith only [h7,b,c,f,g,k,he]
 · linarith only [h8,b,e,f,g,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h7,b,c,f,g,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h7,c,d,f,g,j,k,he]
 · linarith only [h7,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h7,b,c,f,g,j,k,he]
 · linarith only [h7,b,c,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h6,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h6,b,e,f,g,j,k,he]
 · linarith only [h7,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h7,b,d,f,g,j,k,he]
 · linarith only [h6,b,c,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h7,c,g,he]
 · linarith only [h7,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n54(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 7)(j:a 1+a 4=a 2+a 3)(k:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,8),(2,5),(3,5),(2,7),(3,8),(4,5),(3,7),(4,8),(4,7),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,3,5,6),(1,4,5,6),(2,3,5,6),(2,4,5,6),(2,3,5,8),(2,4,5,8),(2,3,7,8),(2,4,7,8),(2,3,5,7),(2,4,5,7),(3,4,5,8),(3,4,7,8),(3,4,5,7),(4,5,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h7,b,d,e,g,j,k,he]
 · linarith only [h8,b,c,d,e,g,j,k,he]
 · linarith only [h8,h9,b,c,d,e,g,j,k,he]
 · linarith only [h7,e,g,k,he]
 · linarith only [h8,b,c,d,e,g,k,he]
 · linarith only [h8,h9,c,g,k,he]
 · linarith only [h7,b,d,e,g,k,he]
 · linarith only [h8,c,e,k,he]
 · linarith only [h8,h9,b,c,d,e,k,he]
 · linarith only [h5,k,he]
 · linarith only [h7,b,d,e,g,k,he]
 · linarith only [h8,h9,b,c,d,g,k,he]
 · linarith only [h8,b,c,d,e,k,he]
 · linarith only [h5,b,d,k,he]
 · linarith only [h7,b,c,e,f,k,he]
 · linarith only [h8,h9,b,c,e,f,g,k,he]
 · linarith only [h7,c,g,he]
 · linarith only [h7,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n56(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 7)(j:a 1+a 4=a 2+a 3)(k:a 3+a 8=a 4+a 7)(m:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,8,10,11,12,13] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n55(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 7)(j:a 1+a 4=a 2+a 3)(k:a 3+a 8=a 4+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(4,9),(5,6),(4,8),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,6,7),(4,5,6,9),(4,5,8,9),(4,6,8,9),(4,5,6,8),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,b,d,e,g,k,he]
 · linarith only [h8,b,c,d,g,k,he]
 · linarith only [h6,e,g,k,he]
 · linarith only [h8,c,d,e,f,k,he]
 · linarith only [h8,h9,d,e,f,k,he]
 · exact n56 a H b c d e f g j k he
 · linarith only [h0,c,d,f,g,k,he]
 · linarith only [h6,d,f,k,he]
 · linarith only [h7,c,g,he]
 · linarith only [h7,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n57(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 7)(j:a 1+a 4=a 2+a 3)(k:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,10),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(2,3,5,6),(3,4,6,7),(4,5,7,8),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,8,10),(4,6,9,10),(4,7,9,10),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h7,b,c,f,g,k,he]
 · linarith only [h7,c,d,e,f,k,he]
 · exact n56 a H b c d e f g j (by linarith only [d,f,he]) k
 · linarith only [h7,c,k,he]
 · linarith only [h7,c,k,he]
 · exact n56 a H b c d e f g j (by linarith only [c,d,f,he]) k
 · linarith only [h6,c,e,g,k,he]
 · linarith only [h8,h9,c,g,k,he]
 · linarith only [h8,h9,c,e,g,k,he]
 · linarith only [h7,c,g,he]
 · linarith only [h7,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n52(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 7)(j:a 1+a 4=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n53 a H b c d e f g j (by linarith only [b,f,he])
 · exact n54 a H b c d e f g j he
 · exact n55 a H b c d e f g j he
 · exact n57 a H b c d e f g j he
 · linarith only [h4,h9,c,g,he]
 · linarith only [h7,c,g,he]
 · linarith only [h7,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n66(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 2+a 6=a 3+a 4)(k:a 1+a 6=a 2+a 5)(m:a 2+a 8=a 4+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h1.le
 apply terminal a ![0,2,3,5,7,8,9,11,12,13,14] (a 2-a 1) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n65(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 2+a 6=a 3+a 4)(k:a 1+a 6=a 2+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(2,8),(2,6),(3,5),(3,6),(3,7),(3,8),(4,5),(4,7),(4,8),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,4,5),(2,3,5,8),(2,3,6,8),(2,3,7,8),(2,4,5,8),(2,4,7,8),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,7),(3,4,5,8),(3,4,7,8),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h5,b,j,he]
 · linarith only [h6,c,d,f,g,j,k,he]
 · linarith only [h8,c,d,e,f,g,j,k,he]
 · linarith only [h0,b,c,d,f,g,j,k,he]
 · exact n66 a H b c d e f g j k he
 · linarith only [h0,b,c,d,f,g,j,k,he]
 · linarith only [h0,b,d,f,j,k,he]
 · linarith only [h0,b,d,f,j,k,he]
 · linarith only [h0,b,d,f,j,k,he]
 · linarith only [h8,b,e,f,g,j,k,he]
 · linarith only [h6,b,c,f,g,j,k,he]
 · linarith only [h0,b,c,d,f,g,j,k,he]
 · exact n66 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n67(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 2+a 6=a 3+a 4)(k:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,6),(1,6),(1,7),(0,5),(1,5),(2,7),(2,8),(2,9),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(2,3,7,8),(2,4,7,8),(2,3,7,9),(2,3,8,9),(2,4,7,9),(2,4,8,9),(2,5,8,9),(3,4,7,8),(3,4,7,9),(3,4,8,9),(3,5,8,9),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h4,b,j,he]
 · linarith only [h4,c,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · exact n66 a H b c d e f g j (by linarith only [c,d,f,g,j,k,he]) (by linarith only [b,c,d,e,k,he])
 · linarith only [h4,j,k,he]
 · linarith only [h4,b,c,d,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h4,b,c,d,g,j,he]
 · exact n66 a H b c d e f g j (by linarith only [b,c,f,g,j,k,he]) (by linarith only [b,c,d,e,k,he])
 · linarith only [h4,b,d,j,k,he]
 · linarith only [h4,b,d,j,k,he]
 · exact n66 a H b c d e f g j (by linarith only [d,f,k,he]) (by linarith only [b,c,d,e,g,he,j,k])
 · linarith only [h5,e,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n64(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 2+a 6=a 3+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(3,5),(3,6),(3,7),(3,8),(4,7),(4,8),(5,7),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,3,5,6),(0,1,4,5),(2,3,5,6),(3,4,7,8),(3,5,7,8),(4,5,7,8),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · exact n65 a H b c d e f g j he
 · linarith only [h1,d,f,j,he]
 · linarith only [h5,b,j,he]
 · linarith only [h4,j,he]
 · linarith only [h4,b,c,d,g,j,he]
 · linarith only [h4,b,c,d,g,j,he]
 · exact n65 a H b c d e f g j (by linarith only [c,d,f,g,he])
 · exact n67 a H b c d e f g j he
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n70(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 2+a 6=a 3+a 5)(k:a 2+a 7=a 4+a 6)(m:a 0+a 7=a 2+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,3,4,5,7,8,10,11,12,13] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,b,d,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n69(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 2+a 6=a 3+a 5)(k:a 2+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,7),(3,6),(2,7),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,4,7),(0,1,5,7),(0,2,5,7),(0,1,6,7),(0,2,6,7),(0,3,6,7),(0,1,4,5),(1,2,5,6),(2,3,6,7),(4,5,7,8),(4,5,7,9),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h4,h8,b,d,e,g,j,k,he]
 · linarith only [h0,b,d,j,k,he]
 · exact n70 a H b c d e f g j k he
 · linarith only [h0,b,d,k,he]
 · exact n5 a H b c d e (by linarith only [b,f,k,he]) g (by linarith only [b,k,he]) (by linarith only [b,d,f,j]) k
 · linarith only [h1,d,k,he]
 · exact n5 a H b c d e he g (by linarith only [f,he]) (by linarith only [b,d,f,j]) k
 · exact n5 a H b c d e (by linarith only [b,d,f,j,he]) g (by linarith only [b,d,j,he]) (by linarith only [b,d,f,j]) k
 · linarith only [h0,d,k,he]
 · exact n5 a H b c d e (by linarith only [b,c,g,j,he]) g (by linarith only [b,c,f,g,j,he]) (by linarith only [b,d,f,j]) k
 · exact n70 a H b c d e f g j k (by linarith only [b,c,d,e,f,j,he])
 · exact n5 a H b c d e (by linarith only [d,e,g,j,k,he]) g (by linarith only [d,e,f,g,j,k,he]) (by linarith only [b,d,f,j]) k
 · linarith only [h0,d,g,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n68(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 2+a 6=a 3+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(2,7),(1,6),(2,6),(3,7),(3,6),(4,6),(4,7),(4,8),(5,7),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,4,5),(2,3,6,7),(2,4,6,7),(1,2,5,6),(3,4,6,7),(4,5,7,8),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | hfalse
 · exact n4 a H b c d e he g (by linarith only [f,he]) (by linarith only [b,d,f,j])
 · linarith only [h8,e,g,j,he]
 · exact n69 a H b c d e f g j he
 · exact n4 a H b c d e (by linarith only [b,d,f,j,he]) g (by linarith only [b,d,j,he]) (by linarith only [b,d,f,j])
 · linarith only [h8,b,d,e,g,j,he]
 · exact n4 a H b c d e (by linarith only [b,c,g,j,he]) g (by linarith only [b,c,f,g,j,he]) (by linarith only [b,d,f,j])
 · exact n69 a H b c d e f g j (by linarith only [b,d,e,g,j,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n72(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 3+a 7=a 4+a 6)(k:a 4+a 8=a 5+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,8),(3,4),(3,5),(3,6),(4,5),(3,7),(4,7),(3,8),(4,8),(5,9),(5,8),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(2,3,4,8),(2,3,5,8),(2,3,6,8),(2,4,5,8),(2,3,7,8),(2,4,7,8),(3,4,5,6),(3,4,5,7),(3,4,5,8),(3,4,7,8),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,c,d,e,f,j,k,he]
 · linarith only [h8,b,c,d,e,j,k,he]
 · linarith only [h4,b,c,d,g,j,k,he]
 · linarith only [h5,b,c,d,g,j,he]
 · linarith only [h7,b,d,j,he]
 · exact n66 a H b c d e f g (by linarith only [j,k,he]) (by linarith only [c,d,f,g,k]) he
 · linarith only [h8,b,c,d,e,j,he]
 · linarith only [h8,h9,b,c,d,e,j,he]
 · linarith only [h8,e,g,j,he]
 · linarith only [h5,j,he]
 · linarith only [h5,c,g,j,he]
 · linarith only [h8,c,e,j,he]
 · exact n66 a H b c d e f g (by linarith only [b,c,d,e,j,k,he]) (by linarith only [c,d,f,g,k]) (by linarith only [b,c,d,e,j,he])
 · linarith only [h5,e,g,he]
 · linarith only [h7,c,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n73(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 3+a 7=a 4+a 6)(k:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(0,8),(3,5),(2,7),(3,8),(2,8),(3,7),(3,9),(4,8),(5,7),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(0,3,5,6),(1,3,5,6),(2,3,5,6),(0,1,6,8),(0,1,5,8),(0,2,6,8),(0,3,5,8),(0,2,7,8),(0,3,7,8),(0,5,7,8),(2,3,5,7),(3,5,7,8),(2,3,5,8),(2,3,7,8),(2,5,7,8),(3,4,8,9),(3,5,7,9),(3,5,8,9),(4,5,7,8),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,d,e,g,j,k,he]
 · linarith only [h4,h5,h8,b,d,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,b,d,e,g,j,k,he]
 · linarith only [h7,d,j,he]
 · linarith only [h5,c,d,g,j,he]
 · exact n66 a H b c d e f g (by linarith only [b,c,d,e,f,j,k,he]) (by linarith only [c,d,g,j,he]) (by linarith only [b,c,d,e,j,k])
 · linarith only [h1,b,c,d,e,j,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h4,h5,h8,b,c,d,e,f,g,j,he]
 · linarith only [h4,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h5,b,d,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h5,b,c,d,g,j,he]
 · linarith only [h0,b,c,d,e,g,j,k,he]
 · linarith only [h4,h5,h8,b,c,d,e,g,j,he]
 · linarith only [h7,c,e,j,he]
 · linarith only [h4,c,e,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · exact n66 a H b c d e f g (by linarith only [b,c,d,e,j,k,he]) (by linarith only [c,d,f,g,he]) (by linarith only [b,c,d,e,j,k])
 · linarith only [h5,e,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n71(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 3+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(0,5),(1,5),(3,4),(3,5),(3,6),(3,8),(4,5),(3,7),(4,7),(4,8),(5,7),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(0,3,4,6),(0,3,5,6),(0,4,5,6),(1,3,4,6),(1,3,5,6),(1,4,5,6),(0,3,4,5),(1,3,4,5),(3,4,5,6),(3,4,5,8),(3,4,7,8),(3,5,7,8),(3,4,5,7),(4,5,7,8),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,d,e,g,j,he]
 · linarith only [h8,h9,b,d,e,f,g,j,he]
 · linarith only [h4,h5,h8,b,d,e,f,g,j,he]
 · linarith only [h4,h8,h9,b,d,e,f,g,j,he]
 · linarith only [h8,b,e,f,g,j,he]
 · linarith only [h4,h8,b,e,f,g,j,he]
 · linarith only [h4,h5,h8,b,e,f,g,j,he]
 · linarith only [h0,b,d,f,he]
 · linarith only [h3,b,f,he]
 · linarith only [h8,e,g,j,he]
 · linarith only [h5,c,g,j,he]
 · linarith only [h8,c,e,j,he]
 · linarith only [h4,h8,c,e,j,he]
 · linarith only [h5,j,he]
 · exact n72 a H b c d e f g j he
 · exact n73 a H b c d e f g j he
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n75(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 4+a 8=a 5+a 7)(k:a 4+a 9=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,4),(1,7),(0,5),(1,5),(1,6),(2,6),(2,7),(2,8),(3,7),(3,8),(3,9),(3,10),(4,8),(4,9),(4,10),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,4,6),(0,1,5,6),(1,2,6,7),(0,1,4,5),(2,3,7,8),(3,4,8,9),(3,4,8,10),(3,4,9,10),(3,7,9,10),(4,7,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n66 a H b c d e f g (by linarith only [b,he]) (by linarith only [c,d,f,g,j]) (by linarith only [b,c,d,e,j,k,he])
 · exact n5 a H b c d e (by linarith only [c,g,j,he]) g (by linarith only [c,f,g,j,he]) (by linarith only [d,f,he]) (by linarith only [b,d,e,g,j,k,he])
 · linarith only [h1,c,d,e,f,g,j,k,he]
 · exact n5 a H b c d e he g (by linarith only [f,he]) (by linarith only [c,d,f,g,j,he]) (by linarith only [b,c,d,e,g,he,j,k])
 · exact n5 a H b c d e (by linarith only [b,j,he]) g (by linarith only [b,f,j,he]) (by linarith only [b,c,d,f,g,he]) (by linarith only [b,c,d,e,g,he,j,k])
 · exact n5 a H b c d e (by linarith only [c,d,g,k,he]) g (by linarith only [c,d,f,g,k,he]) (by linarith only [f,j,k,he]) (by linarith only [b,d,e,g,j,k,he])
 · exact n66 a H b c d e f g (by linarith only [b,c,d,k,he]) (by linarith only [c,d,f,g,j]) (by linarith only [b,c,d,e,j,k,he])
 · exact n5 a H b c d e (by linarith only [c,d,j,he]) g (by linarith only [c,d,f,j,he]) (by linarith only [f,g,he]) (by linarith only [b,d,e,g,j,k,he])
 · linarith only [h3,h4,h8,e,j,k,he]
 · linarith only [h4,c,e,g,j,k,he]
 · linarith only [h4,c,e,g,j,k,he]
 · linarith only [h4,c,e,g,k,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n77(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 4+a 8=a 5+a 7)(k:a 4+a 9=a 6+a 8)(m:a 0+a 6=a 1+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h1.le
 apply terminal a ![0,2,3,5,7,8,9,12,13,15,16] (a 2-a 1) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,c,d,f,g,j,m]
   · dsimp; linarith only [hz,hscale,c,d,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n76(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 4+a 8=a 5+a 7)(k:a 4+a 9=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,4),(1,7),(0,5),(1,5),(1,6),(2,6),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(5,9),(5,8),(4,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,4,6),(0,1,5,6),(1,2,6,7),(0,1,4,5),(2,3,7,8),(3,4,8,9),(3,5,8,9),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · exact n77 a H b c d e f g j k he
 · exact n6 a H b c d e (by linarith only [c,g,j,he]) g (by linarith only [c,f,g,j,he]) (by linarith only [d,f,he]) (by linarith only [b,d,e,g,k,he])
 · linarith only [h1,c,d,e,f,g,j,k,he]
 · exact n6 a H b c d e he g (by linarith only [f,he]) (by linarith only [c,d,f,g,j,he]) (by linarith only [b,c,d,e,g,he,j,k])
 · exact n6 a H b c d e (by linarith only [b,j,he]) g (by linarith only [b,f,j,he]) (by linarith only [b,c,d,f,g,he]) (by linarith only [b,c,d,e,g,k,he])
 · exact n77 a H b c d e f g j k (by linarith only [d,k,he])
 · exact n6 a H b c d e (by linarith only [c,d,g,j,k,he]) g (by linarith only [c,d,f,g,j,k,he]) (by linarith only [f,k,he]) (by linarith only [b,d,e,g,k,he])
 · linarith only [h4,c,g,j,k,he]
 · linarith only [h4,c,e,g,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n74(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 4+a 8=a 5+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,9),(5,6),(5,7),(5,9),(5,8),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(3,4,5,6),(4,5,6,7),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,6,8,9),(5,6,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n4 a H b c d e (by linarith only [f,he]) g he (by linarith only [c,d,f,g,j,he])
 · exact n4 a H b c d e (by linarith only [b,he]) g (by linarith only [b,f,he]) (by linarith only [b,c,d,f,g,j,he])
 · exact n4 a H b c d e (by linarith only [c,d,g,j,he]) g (by linarith only [c,d,f,g,j,he]) (by linarith only [f,he])
 · linarith only [h8,c,e,j,he]
 · linarith only [h8,h9,e,j,he]
 · linarith only [h8,j,he]
 · exact n75 a H b c d e f g j (by linarith only [c,g,he])
 · exact n76 a H b c d e f g j he
 · exact n75 a H b c d e f g j (by linarith only [j,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n79(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 5+a 9=a 6+a 8)(k:a 4+a 10=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(1,8),(0,5),(1,5),(2,5),(2,6),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,2,5,8),(1,2,6,8),(1,2,7,8),(1,3,7,8),(0,1,4,5),(2,3,7,8),(3,4,8,9),(3,5,8,9),(4,5,8,9),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,c,d,f,g,j,k,he]
 · linarith only [h1,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,f,j,k,he]
 · linarith only [h3,h9,b,f,j,k,he]
 · exact n14 a H b c d e he g (by linarith only [f,he]) j (by linarith only [b,c,e,g,k,he])
 · exact n70 a H b c d e f g (by linarith only [c,g,he]) (by linarith only [b,c,d,e,g,j,he]) (by linarith only [b,c,d,e,f,g,k,he])
 · exact n70 a H b c d e f g (by linarith only [b,d,j,he]) (by linarith only [b,d,e,g,j,he]) (by linarith only [c,e,f,g,j,k,he])
 · linarith only [h3,h9,c,g,k,he]
 · linarith only [h4,c,g,j,k,he]
 · linarith only [h5,e,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n78(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(2,7),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(0,1,4,5),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,5,8,10),(4,5,9,10),(4,7,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n75 a H b c d e f g (by linarith only [c,d,f,g,he]) (by linarith only [c,d,f,g,j,he])
 · exact n12 a H b c d e he g (by linarith only [f,he]) j
 · exact n73 a H b c d e f g (by linarith only [b,d,he]) j
 · exact n69 a H b c d e f g (by linarith only [b,c,d,g,he]) (by linarith only [b,c,d,e,g,he,j])
 · exact n75 a H b c d e f g (by linarith only [c,g,j,he]) (by linarith only [c,g,he])
 · exact n79 a H b c d e f g j (by linarith only [c,g,he])
 · exact n75 a H b c d e f g (by linarith only [c,he]) (by linarith only [c,j,he])
 · linarith only [h4,h8,e,j,he]
 · linarith only [h5,e,j,he]
 · linarith only [h5,e,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n63(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,9),(5,8),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(2,3,4,6),(2,3,5,6),(3,4,6,7),(4,5,7,8),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · exact n3 a H b c d e (by linarith only [f,he]) g he
 · exact n3 a H b c d e (by linarith only [b,he]) g (by linarith only [b,f,he])
 · exact n64 a H b c d e f g he
 · exact n68 a H b c d e f g he
 · exact n71 a H b c d e f g he
 · exact n74 a H b c d e f g he
 · exact n78 a H b c d e f g he
 · linarith only [h5,e,g,he]
 · linarith only [h7,c,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n89(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8)(k:a 4+a 8=a 5+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(1,7),(0,5),(1,5),(2,5),(2,6),(2,7),(3,7),(3,8),(3,9),(2,8),(4,8),(4,9),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,2,5,7),(1,2,6,7),(0,1,4,5),(3,4,8,9),(2,3,7,8),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h7,c,d,f,g,j,he]
 · linarith only [h1,c,d,e,f,g,j,k,he]
 · linarith only [h7,c,d,e,f,j,he]
 · exact n42 a H b c d e he g (by linarith only [f,he]) (by linarith only [b,k,he]) (by linarith only [b,c,d,g,j,k,he])
 · exact n42 a H b c d e (by linarith only [d,j,he]) g (by linarith only [d,f,j,he]) (by linarith only [b,d,j,k,he]) (by linarith only [b,c,d,g,j,k,he])
 · exact n42 a H b c d e (by linarith only [b,k,he]) g (by linarith only [b,f,k,he]) he (by linarith only [b,c,d,g,j,k,he])
 · linarith only [h4,g,j,he]
 · linarith only [h4,c,e,g,j,k,he]
 · linarith only [h4,e,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n648(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 7+a 8)(j:a 0+a 6=a 3+a 4)(k:a 1+a 6=a 2+a 5):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n89 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z2,z3,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z4,z5,z8,z9]) (by linarith only [b,c,d,e,f,g,j,k,z4,z5,z7,z8])
set_option maxHeartbeats 1000000 in
private def n639(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 5+a 9=a 6+a 8)(k:a 0+a 6=a 3+a 4):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n41 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z2,z3,z7,z8])
set_option maxHeartbeats 1000000 in
private def n647(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 7+a 8)(j:a 0+a 6=a 3+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(0,5),(2,5),(2,7),(1,5),(2,6),(3,6),(3,7),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,6,7),(3,4,8,9),(3,5,8,9),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · exact n648 a H b c d e f g j he
 · linarith only [h1,d,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h1,f,he]
 · exact n639 a H b c d e f (by linarith only [e,f,j,he]) (by linarith only [e,g]) j
 · linarith only [h1,b,d,e,f,g,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h1,b,e,f,g,j,he]
 · exact n639 a H b c d e f he (by linarith only [e,g]) j
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n87(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 3+a 8=a 4+a 7)(k:a 2+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(2,6),(4,6),(4,7),(4,8),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(3,4,6,7),(2,3,4,6),(2,3,5,6),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · exact n42 a H b c d e (by linarith only [f,he]) g he (by linarith only [b,d,j]) (by linarith only [e,g,k])
 · exact n42 a H b c d e (by linarith only [b,he]) g (by linarith only [b,f,he]) (by linarith only [b,d,j]) (by linarith only [e,g,k])
 · linarith only [h0,b,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,d,e,g,k,he]
 · exact n42 a H b c d e (by linarith only [d,j,he]) g (by linarith only [d,f,j,he]) (by linarith only [b,d,j]) (by linarith only [e,g,k])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,b,e,g,j,k,he]
 · linarith only [h7,c,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n650(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 7=a 2+a 6)(k:a 4+a 8=a 5+a 6):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n87 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z2,z3,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z3,z4,z7,z8]) (by linarith only [b,c,d,e,f,g,j,k,z2,z4,z6,z7])
set_option maxHeartbeats 1000000 in
private def n635(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 6=a 2+a 5)(k:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n43 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z3,z4,z8,z9])
set_option maxHeartbeats 1000000 in
private def n649(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 7=a 2+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,4),(3,6),(3,7),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(2,3,4,6),(3,4,6,7),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,d,he]
 · linarith only [h1,b,f,he]
 · linarith only [h8,h9,b,f,g,j,he]
 · linarith only [h0,d,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,f,j,he]
 · exact n650 a H b c d e f g j he
 · linarith only [h0,c,e,f,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · exact n635 a H b c d e f (by linarith only [c,he]) (by linarith only [c,e,j,he]) (by linarith only [c,g,he])
 · exact n635 a H b c d e f (by linarith only [g,he]) (by linarith only [e,g,j,he]) he
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n86(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 3+a 8=a 4+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,7),(3,4),(3,5),(3,6),(3,7),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(2,3,4,7),(2,3,5,7),(2,3,6,7),(2,4,5,7),(2,4,6,7),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,4,5,9),(3,4,6,9),(3,4,7,9),(3,4,8,9),(4,5,9,10),(4,6,9,10),(4,7,9,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h4,h5,h8,b,c,d,e,j,he]
 · linarith only [h8,h9,b,c,d,e,g,j,he]
 · linarith only [h8,b,c,d,e,j,he]
 · linarith only [h8,b,c,d,e,g,j,he]
 · exact n87 a H b c d e f g j he
 · linarith only [h8,c,g,j,he]
 · linarith only [h8,h9,c,e,g,j,he]
 · linarith only [h8,c,e,j,he]
 · linarith only [h8,h9,e,g,j,he]
 · linarith only [h8,h9,e,j,he]
 · linarith only [h8,j,he]
 · exact n87 a H b c d e f g j (by linarith only [b,c,d,e,he,j])
 · exact n41 a H b c d e (by linarith only [c,d,j,he]) g (by linarith only [c,d,f,j,he]) (by linarith only [b,d,j])
 · linarith only [h4,h8,g,he]
 · linarith only [h4,h5,h8,e,he]
 · linarith only [h8,g,he]
 · linarith only [h8,h9,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n651(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 7+a 8)(j:a 2+a 8=a 3+a 7):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n86 v J (by linarith only [b,c,d,e,f,g,j,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,z6,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z2,z3,z5]) (by linarith only [b,c,d,e,f,g,j,z5,z6,z8,z10]) (by linarith only [b,c,d,e,f,g,j,z3,z4,z7,z8])
set_option maxHeartbeats 1000000 in
private def n82(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5)(k:a 2+a 8=a 3+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,8),(4,7),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,b,c,d,g,j,k,he]
 · linarith only [h8,c,d,f,g,j,k,he]
 · linarith only [h8,b,c,d,g,k,he]
 · linarith only [h8,h9,b,c,d,e,g,k,he]
 · linarith only [h8,b,c,d,e,k,he]
 · linarith only [h8,c,d,f,g,j,he]
 · linarith only [h8,h9,c,d,f,g,j,he]
 · linarith only [h8,c,g,he]
 · linarith only [h7,c,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n83(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5)(k:a 3+a 9=a 4+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,8),(4,7),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h7,c,g,j,k,he]
 · linarith only [h7,b,c,f,g,j,k,he]
 · linarith only [h7,c,g,k,he]
 · linarith only [h8,h9,e,g,k,he]
 · linarith only [h7,c,e,k,he]
 · linarith only [h8,c,d,f,g,j,he]
 · linarith only [h8,h9,c,d,f,g,j,he]
 · linarith only [h8,c,g,he]
 · linarith only [h7,c,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n81(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,8),(0,5),(1,5),(1,6),(1,7),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(1,2,7,8),(1,3,7,8),(0,1,4,5),(2,3,7,8),(3,4,8,9),(3,5,8,9),(4,5,8,9),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,c,g,j,he]
 · linarith only [h3,h8,b,c,d,g,j,he]
 · exact n40 a H b c d e he g (by linarith only [f,he]) (by linarith only [j,he])
 · exact n82 a H b c d e f g j he
 · exact n83 a H b c d e f g j he
 · linarith only [h3,h9,d,f,g,j,he]
 · linarith only [h7,c,d,f,g,j,he]
 · linarith only [h8,g,he]
 · linarith only [h8,h9,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n652(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 7+a 8)(j:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n81 v J (by linarith only [b,c,d,e,f,g,j,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,z6,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z2,z3,z5]) (by linarith only [b,c,d,e,f,g,j,z5,z6,z8,z10]) (by linarith only [b,c,d,e,f,g,j,z1,z2,z5,z6])
set_option maxHeartbeats 1000000 in
private def n638(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 6+a 9)(j:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n39 v J (by linarith only [b,c,d,e,f,g,j,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,z6,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,z5,z6,z8,z10]) (by linarith only [b,c,d,e,f,g,j,z1,z2,z3,z4])
set_option maxHeartbeats 1000000 in
private def n646(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 2+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 4)(g:a 5+a 10=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(1,3),(1,4),(1,6),(1,7),(0,4),(0,5),(2,6),(2,7),(2,8),(1,5),(3,7),(3,8),(4,8),(4,9),(5,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,3,6),(0,1,4,6),(0,1,5,6),(1,2,6,7),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,7,8),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,he]
 · exact n647 a H b c d e f g (by linarith only [b,f,he])
 · exact n649 a H b c d e f g he
 · linarith only [h1,d,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,he]
 · linarith only [h1,f,he]
 · exact n651 a H b c d e f g he
 · exact n652 a H b c d e f g he
 · exact n638 a H b c d e f he (by linarith only [e,g])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n80(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n646 v J (by linarith only [b,c,d,e,f,g,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,z0,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,z0,z2,z4,z5]) (by linarith only [b,c,d,e,f,g,z5,z7,z8,z10])
set_option maxHeartbeats 1000000 in
private def n91(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 7)(j:a 3+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,2),(0,6),(0,3),(0,4),(0,5),(1,5),(2,6),(2,8),(3,4),(3,5),(3,6),(3,8),(4,5),(3,7),(4,7),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(0,3,4,6),(0,3,5,6),(0,4,5,6),(0,3,4,5),(1,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(2,3,4,8),(2,3,5,8),(2,3,6,8),(2,4,5,8),(2,3,7,8),(2,4,7,8),(2,5,7,8),(3,4,5,6),(3,4,5,8),(3,4,7,8),(3,5,7,8),(3,4,5,7),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h7,d,e,g,j,he]
 · linarith only [h8,b,c,d,e,f,g,j,he]
 · linarith only [h4,h8,b,c,d,e,f,g,j,he]
 · linarith only [h4,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h0,b,d,f,he]
 · linarith only [h3,b,f,he]
 · linarith only [h4,h9,b,c,d,e,g,j,he]
 · linarith only [h7,b,d,e,g,j,he]
 · linarith only [h8,b,c,d,e,g,j,he]
 · linarith only [h4,h5,h9,b,c,d,j,he]
 · linarith only [h8,h9,b,c,d,g,j,he]
 · linarith only [h7,b,d,j,he]
 · linarith only [h7,b,d,e,g,j,he]
 · linarith only [h8,b,c,d,e,j,he]
 · linarith only [h8,h9,b,c,d,e,j,he]
 · linarith only [h4,h8,h9,b,c,d,e,j,he]
 · linarith only [h7,e,g,j,he]
 · linarith only [h8,h9,c,g,j,he]
 · linarith only [h8,c,e,j,he]
 · linarith only [h4,h8,c,e,j,he]
 · linarith only [h5,j,he]
 · linarith only [h7,c,g,he]
 · linarith only [h7,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n93(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 7)(j:a 4+a 9=a 5+a 8)(k:a 4+a 8=a 5+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(1,7),(0,5),(1,5),(2,5),(2,6),(2,7),(3,7),(3,8),(4,7),(4,8),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,2,5,7),(1,2,6,7),(0,1,4,5),(3,4,7,8),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h7,c,d,f,g,j,he]
 · linarith only [h1,c,d,e,f,g,j,k,he]
 · linarith only [h7,c,d,e,f,j,he]
 · exact n56 a H b c d e he g (by linarith only [f,he]) (by linarith only [d,k,he]) j
 · exact n56 a H b c d e (by linarith only [d,k,he]) g (by linarith only [d,f,k,he]) he j
 · linarith only [h7,c,g,he]
 · linarith only [h7,g,he]
 · linarith only [h4,g,j,k,he]
 · linarith only [h4,c,e,g,j,k,he]
 · linarith only [h4,e,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n92(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 7)(j:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(0,5),(1,5),(2,5),(2,6),(3,6),(4,6),(4,7),(4,8),(4,10),(5,6),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,8,10),(4,6,9,10),(4,7,9,10),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h7,c,d,f,g,j,he]
 · linarith only [h7,c,e,j,he]
 · linarith only [h7,c,e,j,he]
 · exact n93 a H b c d e f g j he
 · linarith only [h8,h9,c,e,j,he]
 · linarith only [h7,c,j,he]
 · linarith only [h7,c,j,he]
 · exact n93 a H b c d e f g j (by linarith only [c,he])
 · linarith only [h6,c,e,g,j,he]
 · linarith only [h8,h9,c,g,j,he]
 · linarith only [h8,h9,c,e,g,j,he]
 · linarith only [h7,c,g,he]
 · linarith only [h7,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n90(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,9),(7,10),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(3,4,6,7),(4,5,8,9),(4,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10),(5,7,9,10),(6,7,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n52 a H b c d e (by linarith only [f,he]) g he
 · exact n52 a H b c d e (by linarith only [b,he]) g (by linarith only [b,f,he])
 · exact n91 a H b c d e f g he
 · exact n92 a H b c d e f g he
 · linarith only [h4,h9,c,g,he]
 · linarith only [h7,c,g,he]
 · linarith only [h7,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n62(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 8)(f:a 0+a 5=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := generation_right a hgr
 clear hg hb
 rcases h with he | he | he | he | he | he
 · exact n90 a H b c d e f he
 · exact n80 a H b c d e f he
 · exact n63 a H b c d e f he
 · linarith only [h5,e,he]
 · linarith only [h5,h8,e,he]
 · linarith only [h5,h6,c,he]
set_option maxHeartbeats 1000000 in
private def n151(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4)(m:a 0+a 9=a 4+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,6,7,8,9,10] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,m]
   · dsimp; linarith only [hz,hscale,b,d,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n159(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 3+a 4)(m:a 2+a 9=a 4+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,7,9,11,13,15] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n163(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 5+a 9=a 6+a 8)(m:a 3+a 9=a 4+a 7):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n159 v J (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,m,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,m,z5,z6,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z3,z4,z6]) (by linarith only [b,c,d,e,f,g,j,k,m,z2,z4,z8,z9])
set_option maxHeartbeats 1000000 in
private def n162(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(0,2,5,6),(1,2,5,6),(2,3,6,7),(3,4,7,8),(3,4,7,9),(3,4,8,9),(3,5,8,9),(4,5,8,9),(4,5,8,10),(4,5,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n151 a H b c d e f g j (by linarith only [d,f,j,he]) (by linarith only [b,c,d,e,g,j,k,he])
 · exact n159 a H b c d e f g j (by linarith only [b,f,he]) (by linarith only [b,j,k,he])
 · exact n151 a H b c d e f g j (by linarith only [f,he]) (by linarith only [b,c,d,e,g,j,k,he])
 · exact n151 a H b c d e f g j (by linarith only [b,d,e,f,g,j,he]) (by linarith only [b,c,d,e,g,j,k,he])
 · exact n151 a H b c d e f g j (by linarith only [c,f,g,j,he]) (by linarith only [b,c,d,e,g,j,k,he])
 · exact n163 a H b c d e f g j k he
 · exact n151 a H b c d e f g j (by linarith only [f,j,k,he]) (by linarith only [b,c,d,e,g,j,k,he])
 · exact n159 a H b c d e f g j (by linarith only [b,f,j,k,he]) (by linarith only [b,f,he])
 · exact n151 a H b c d e f g j (by linarith only [d,f,j,k,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n163 a H b c d e f g j k (by linarith only [c,d,f,he])
 · exact n151 a H b c d e f g j (by linarith only [d,f,g,j,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n152(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4)(m:a 0+a 9=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,6,7,8,10,11] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,d,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n170(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 5=a 2+a 3)(k:a 2+a 6=a 3+a 5)(m:a 1+a 10=a 4+a 6):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n152 v J (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,m,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,m,z5,z6,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z2,z4,z6]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z4,z6,z9])
set_option maxHeartbeats 1000000 in
private def n165(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 5+a 9=a 7+a 8)(m:a 0+a 6=a 3+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,7,9,11,15,17] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · right; exact pair_count ![0,1,2,3,4,5,7,9,11,15,17] [1,2,3,4,5,6,7,8,9,10,16,17,18,19,20,21,30,32,41,43,54,65,76,87,98,109] (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 1000000 in
private def n181(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 5=a 2+a 3)(k:a 5+a 9=a 6+a 8)(m:a 2+a 7=a 3+a 5):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n165 v J (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,m,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,m,z5,z6,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z5,z7,z8,z9]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z3,z4,z6])
set_option maxHeartbeats 1000000 in
private def n167(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 5+a 9=a 7+a 8)(m:a 4+a 9=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h5.le
 apply terminal a ![0,2,4,6,8,10,11,12,13,15,16] (a 6-a 5) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,c,e,f,g,k,m]
   · dsimp; linarith only [hz,hscale,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n179(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 5=a 2+a 3)(k:a 3+a 8=a 5+a 7)(m:a 3+a 9=a 6+a 7):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n167 v J (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,m,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,m,z5,z6,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z5,z7,z8,z9]) (by linarith only [b,c,d,e,f,g,j,k,m,z4,z6,z7,z9])
set_option maxHeartbeats 1000000 in
private def n180(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 5=a 2+a 3)(k:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,4),(2,6),(2,7),(2,5),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,4,5),(2,3,5,6),(2,3,5,7),(2,3,6,7),(2,4,6,7),(3,4,6,7),(3,4,6,8),(3,4,7,8),(4,5,8,9),(4,5,8,10),(4,5,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,d,j,he]
 · exact n170 a H b c d e f g j he (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n181 a H b c d e f g j k he
 · exact n170 a H b c d e f g j (by linarith only [e,g,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n179 a H b c d e f g j (by linarith only [b,c,e,f,he]) (by linarith only [b,c,e,f,k,he])
 · exact n170 a H b c d e f g j (by linarith only [b,d,e,g,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n181 a H b c d e f g j k (by linarith only [b,c,d,g,he])
 · exact n170 a H b c d e f g j (by linarith only [b,c,d,g,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n170 a H b c d e f g j (by linarith only [b,f,k,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n181 a H b c d e f g j k (by linarith only [b,e,f,k,he])
 · exact n170 a H b c d e f g j (by linarith only [b,f,g,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n153(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4)(m:a 0+a 9=a 5+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,6,7,8,11,12] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n154(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4)(m:a 0+a 9=a 5+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,6,7,8,12,13] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n155(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4)(m:a 0+a 9=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,6,7,8,13,14] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n156(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4)(m:a 0+a 9=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,6,7,8,14,15] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n157(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4)(m:a 0+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,6,7,8,15,16] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n150(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,9),(0,3),(0,4),(1,9),(0,5),(0,6),(2,9),(0,7),(0,8),(3,9),(1,8),(2,8),(4,9),(3,8),(4,8),(5,9),(5,8),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,8,9),(0,2,8,9),(0,3,8,9),(0,4,8,9),(0,5,8,9),(0,6,8,9),(0,7,8,9),(1,2,8,9),(1,3,8,9),(1,4,8,9),(1,5,8,9),(1,6,8,9),(1,7,8,9),(2,3,8,9),(2,4,8,9),(2,5,8,9),(2,6,8,9),(2,7,8,9),(3,4,8,9),(3,5,8,9),(3,6,8,9),(3,7,8,9),(4,5,8,9),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n151 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n152 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n153 a H b c d e f g j k (by linarith only [c,d,e,f,g,j,k,he])
 · exact n154 a H b c d e f g j k (by linarith only [c,d,f,g,j,k,he])
 · exact n155 a H b c d e f g j k (by linarith only [c,g,he])
 · exact n156 a H b c d e f g j k he
 · exact n157 a H b c d e f g j k he
 · exact n151 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n152 a H b c d e f g j k (by linarith only [c,d,e,f,g,j,k,he])
 · exact n153 a H b c d e f g j k (by linarith only [c,d,e,f,g,j,k,he])
 · exact n154 a H b c d e f g j k (by linarith only [c,d,f,g,j,k,he])
 · exact n155 a H b c d e f g j k (by linarith only [c,d,f,g,j,k,he])
 · exact n156 a H b c d e f g j k (by linarith only [d,e,f,g,j,k,he])
 · exact n151 a H b c d e f g j k (by linarith only [c,d,e,f,g,j,k,he])
 · exact n152 a H b c d e f g j k (by linarith only [c,d,e,f,g,j,k,he])
 · exact n153 a H b c d e f g j k (by linarith only [c,d,e,f,g,j,k,he])
 · exact n154 a H b c d e f g j k (by linarith only [c,d,f,g,j,k,he])
 · exact n155 a H b c d e f g j k (by linarith only [c,d,e,f,g,j,k,he])
 · exact n151 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n152 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n153 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n154 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n151 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n152 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n153 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n151 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n152 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n151 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n193(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 2+a 6=a 3+a 5)(k:a 3+a 9=a 5+a 7):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n150 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z0,z2,z4,z6])
set_option maxHeartbeats 1000000 in
private def n160(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 3+a 4)(m:a 2+a 9=a 5+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,7,9,11,12,14] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n161(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 3+a 4)(m:a 2+a 9=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,7,9,11,14,16] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n158(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 3+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(2,9),(0,6),(1,6),(1,7),(3,9),(0,7),(2,7),(2,8),(4,8),(4,9),(4,10),(1,8),(3,8),(5,9),(5,8),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(2,4,8,9),(2,3,8,9),(2,5,8,9),(0,1,5,6),(3,4,8,9),(3,5,8,9),(0,1,5,7),(0,1,6,7),(4,5,8,9),(4,5,9,10),(4,5,8,10),(1,2,7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n159 a H b c d e f g j k he
 · exact n160 a H b c d e f g j k (by linarith only [b,c,f,g,j,k,he])
 · exact n161 a H b c d e f g j k (by linarith only [c,g,he])
 · linarith only [h0,b,d,f,j,k,he]
 · exact n160 a H b c d e f g j k (by linarith only [c,d,f,g,j,k,he])
 · exact n159 a H b c d e f g j k (by linarith only [b,f,he])
 · linarith only [h0,b,d,e,f,g,j,k,he]
 · linarith only [h0,b,d,e,f,g,j,k,he]
 · exact n160 a H b c d e f g j k (by linarith only [c,f,g,j,k,he])
 · linarith only [h0,b,d,f,g,j,k,he]
 · linarith only [h8,h9,b,d,f,g,j,k,he]
 · linarith only [h0,b,c,f,g,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n208(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 5+a 9=a 6+a 8)(k:a 3+a 8=a 4+a 6):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n158 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z0,z3,z4,z6])
set_option maxHeartbeats 1000000 in
private def n207(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 9)(j:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,5,6),(3,4,6,7),(3,4,6,8),(3,4,7,8),(4,5,8,9),(4,5,8,10),(4,5,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n162 a H b c d e f g he j
 · exact n180 a H b c d e f g he j
 · exact n162 a H b c d e f g (by linarith only [d,f,he]) j
 · exact n193 a H b c d e f g he (by linarith only [b,c,d,f,g,j,he])
 · exact n193 a H b c d e f g (by linarith only [b,d,e,g,he]) (by linarith only [c,d,e,f,g,j,he])
 · exact n208 a H b c d e f g j he
 · exact n193 a H b c d e f g (by linarith only [b,c,d,g,he]) (by linarith only [c,d,f,g,j,he])
 · exact n193 a H b c d e f g (by linarith only [b,f,j,he]) (by linarith only [c,d,f,g,j,he])
 · exact n208 a H b c d e f g j (by linarith only [c,d,e,f,g,j,he])
 · exact n193 a H b c d e f g (by linarith only [b,f,g,he]) (by linarith only [c,d,f,g,j,he])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n218(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4)(m:a 0+a 7=a 3+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,6,8,10,11,13] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n226(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 4=a 2+a 3)(k:a 4+a 8=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(2,6),(2,7),(2,8),(2,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,6),(4,7),(4,9),(4,8),(5,9),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(2,3,6,7),(2,4,6,7),(2,3,6,8),(2,3,7,8),(2,4,6,8),(2,4,7,8),(3,4,6,7),(3,4,6,8),(3,4,7,8),(3,4,6,9),(3,4,7,9),(3,4,8,9),(3,4,6,10),(3,4,7,10),(3,4,9,10),(3,4,8,10),(3,5,9,10),(4,5,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h5,b,c,e,f,k,he]
 · exact n218 a H b c d e f g j (by linarith only [b,c,e,j,k,he]) (by linarith only [b,c,d,e,f,j,k,he])
 · linarith only [h8,h9,b,f,g,k,he]
 · linarith only [h5,b,f,k,he]
 · linarith only [h5,b,c,d,e,f,k,he]
 · exact n218 a H b c d e f g j (by linarith only [b,j,k,he]) (by linarith only [b,c,d,e,f,j,k,he])
 · linarith only [h5,c,d,e,f,k,he]
 · linarith only [h8,h9,d,f,g,k,he]
 · linarith only [h5,d,f,k,he]
 · linarith only [h8,h9,d,f,g,k,he]
 · linarith only [h5,d,e,f,g,k,he]
 · exact n218 a H b c d e f g j (by linarith only [e,f,g,j,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
 · linarith only [h8,h9,d,f,g,k,he]
 · linarith only [h8,h9,d,e,f,g,k,he]
 · linarith only [h5,c,d,f,k,he]
 · linarith only [h5,c,d,e,f,g,k,he]
 · exact n218 a H b c d e f g j (by linarith only [c,f,j,k,he]) (by linarith only [b,c,d,e,f,j,k,he])
 · linarith only [h5,c,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n293(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 2+a 6=a 3+a 4)(k:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n226 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z4,z6,z7,z8])
set_option maxHeartbeats 1000000 in
private def n221(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 3+a 4)(m:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,7,8,9,11,12] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n224(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 4=a 2+a 3)(k:a 2+a 7=a 3+a 6)(m:a 1+a 6=a 4+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,8,9,10,13,14] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n223(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 4=a 2+a 3)(k:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,9),(2,5),(3,5),(2,7),(3,9),(4,5),(2,8),(3,8),(4,8),(5,8),(4,9),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,3,5,6),(1,4,5,6),(2,3,5,6),(2,4,5,6),(2,3,5,9),(2,4,5,9),(2,3,8,9),(2,4,8,9),(2,5,8,9),(2,3,5,7),(2,4,5,7),(3,4,5,9),(3,4,8,9),(3,5,8,9),(2,3,5,8),(2,4,5,8),(3,4,5,8),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n151 a H b c d e f (by linarith only [b,d,e,j,k,he]) j (by linarith only [f,he]) (by linarith only [b,c,g,j,k,he])
 · exact n221 a H b c d e f g j (by linarith only [f,he]) k
 · exact n224 a H b c d e f g j k he
 · exact n151 a H b c d e f (by linarith only [e,k,he]) j (by linarith only [b,d,f,j,he]) (by linarith only [b,c,d,g,j,k,he])
 · exact n221 a H b c d e f g j (by linarith only [f,j,he]) k
 · linarith only [h8,h9,c,e,g,k,he]
 · linarith only [h5,b,c,d,g,k,he]
 · exact n151 a H b c d e f (by linarith only [g,k,he]) j (by linarith only [b,d,e,f,g,j,he]) (by linarith only [b,c,d,e,g,j,k,he])
 · exact n221 a H b c d e f g j (by linarith only [e,f,g,j,he]) k
 · exact n224 a H b c d e f g j k (by linarith only [d,e,f,g,j,he])
 · linarith only [h5,k,he]
 · exact n151 a H b c d e f (by linarith only [b,d,e,k,he]) j (by linarith only [f,j,k,he]) (by linarith only [b,c,g,j,he])
 · linarith only [h8,h9,b,c,d,e,g,k,he]
 · exact n151 a H b c d e f (by linarith only [b,d,g,k,he]) j (by linarith only [e,f,g,j,he]) (by linarith only [b,c,e,g,j,k,he])
 · exact n221 a H b c d e f g j (by linarith only [b,e,f,g,j,he]) k
 · linarith only [h8,h9,c,e,g,k,he]
 · linarith only [h5,b,c,d,e,k,he]
 · linarith only [h8,h9,b,c,d,e,g,k,he]
 · exact n151 a H b c d e f (by linarith only [b,f,g,k,he]) j (by linarith only [d,e,f,g,j,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n151 a H b c d e f he j (by linarith only [b,d,e,f,j,k,he]) (by linarith only [b,c,d,e,g,j,k,he])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n300(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 2+a 6=a 3+a 5)(k:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n223 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z2,z3,z6,z7])
set_option maxHeartbeats 1000000 in
private def n225(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 4=a 2+a 3)(k:a 2+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(2,5),(3,5),(3,6),(4,5),(2,7),(4,7),(4,8),(4,9),(4,10),(3,7),(3,8),(5,8),(3,9),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(3,4,5,6),(2,3,5,7),(2,3,6,7),(2,4,5,7),(4,5,8,9),(4,5,8,10),(4,5,9,10),(4,6,9,10),(3,4,5,7),(3,4,5,8),(3,4,7,8),(3,4,5,9),(3,4,7,9),(3,4,8,9),(3,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n218 a H b c d e f g j (by linarith only [f,j,he]) (by linarith only [d,j,k,he])
 · linarith only [h8,h9,b,d,e,g,k,he]
 · linarith only [h0,d,k,he]
 · linarith only [h5,k,he]
 · exact n218 a H b c d e f g j (by linarith only [d,e,f,g,j,he]) (by linarith only [e,f,g,j,k,he])
 · linarith only [h8,h9,b,d,e,f,k,he]
 · linarith only [h0,b,d,e,f,k,he]
 · exact n218 a H b c d e f g j (by linarith only [b,e,j,k,he]) (by linarith only [b,d,e,f,j,k,he])
 · linarith only [h8,h9,b,d,e,g,k,he]
 · linarith only [h8,h9,b,c,d,e,g,k,he]
 · linarith only [h0,b,c,e,k,he]
 · linarith only [h8,h9,b,c,d,e,g,k,he]
 · linarith only [h8,h9,b,c,d,e,k,he]
 · exact n218 a H b c d e f g j (by linarith only [e,f,g,j,he]) (by linarith only [d,e,g,j,k,he])
 · exact n159 a H b c d e f (by linarith only [b,f,g,k,he]) j (by linarith only [b,e,f,g,j,he]) (by linarith only [b,f,he])
 · exact n159 a H b c d e f he j (by linarith only [e,f,j,k,he]) (by linarith only [g,k,he])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n310(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 5+a 9=a 6+a 8)(k:a 3+a 8=a 4+a 6):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n225 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z2,z4,z6,z7])
set_option maxHeartbeats 1000000 in
private def n219(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4)(m:a 0+a 7=a 4+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,6,9,12,13,16] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n217(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(0,4),(1,7),(0,5),(0,6),(2,7),(1,6),(2,6),(3,7),(3,8),(3,6),(4,7),(4,8),(4,10),(5,7),(4,9),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,6,7),(0,2,6,7),(0,3,6,7),(1,2,6,7),(1,3,6,7),(2,3,6,7),(3,4,7,8),(3,5,7,8),(4,5,7,8),(4,5,7,10),(4,5,9,10),(4,6,9,10),(4,5,7,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n151 a H b c d e f (by linarith only [d,e,f,j,k,he]) j k (by linarith only [b,c,f,g,j,k,he])
 · exact n218 a H b c d e f g j k (by linarith only [b,d,f,j,k,he])
 · exact n219 a H b c d e f g j k (by linarith only [f,j,k,he])
 · exact n151 a H b c d e f (by linarith only [e,f,k,he]) j k (by linarith only [b,c,d,f,g,j,k,he])
 · exact n218 a H b c d e f g j k (by linarith only [d,f,j,k,he])
 · exact n151 a H b c d e f (by linarith only [b,d,e,f,j,k,he]) j k (by linarith only [b,c,f,g,j,k,he])
 · exact n151 a H b c d e f (by linarith only [c,f,j,k,he]) j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n218 a H b c d e f g j k (by linarith only [b,c,d,e,k,he])
 · exact n151 a H b c d e f (by linarith only [c,d,f,j,k,he]) j k (by linarith only [b,c,e,g,j,k,he])
 · linarith only [h6,c,d,e,f,g,j,k,he]
 · exact n151 a H b c d e f (by linarith only [d,f,j,k,he]) j k (by linarith only [b,c,e,g,j,k,he])
 · exact n218 a H b c d e f g j k (by linarith only [b,d,e,f,j,k,he])
 · linarith only [h6,c,d,f,g,j,k,he]
 · exact n151 a H b c d e f he j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n305(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 4+a 8=a 5+a 7)(k:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n217 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z0,z2,z4,z6])
set_option maxHeartbeats 1000000 in
private def n296(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 2+a 6=a 3+a 5)(k:a 1+a 7=a 2+a 5)(m:a 4+a 9=a 5+a 7):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n221 v J (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,m,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,m,z5,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z3,z4,z6]) (by linarith only [b,c,d,e,f,g,j,k,m,z2,z3,z6,z7])
set_option maxHeartbeats 1000000 in
private def n311(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 5+a 9=a 6+a 8)(k:a 4+a 10=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,3,5,6),(0,1,4,5),(2,3,5,6),(2,3,5,7),(2,3,6,7),(3,4,7,8),(3,4,7,9),(3,4,8,9),(4,5,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,c,d,f,g,j,k,he]
 · linarith only [h3,h9,b,c,f,g,j,k,he]
 · exact n163 a H b c d e he g (by linarith only [f,he]) j (by linarith only [d,g,k,he])
 · exact n296 a H b c d e f g he (by linarith only [c,d,e,f,g,j,k]) (by linarith only [g,k])
 · exact n163 a H b c d e (by linarith only [b,c,e,g,j,k,he]) g (by linarith only [b,c,e,f,g,j,k,he]) j (by linarith only [b,c,d,e,j,he])
 · exact n296 a H b c d e f g (by linarith only [e,g,he]) (by linarith only [c,d,e,f,g,j,k]) (by linarith only [g,k])
 · exact n296 a H b c d e f g (by linarith only [b,c,d,g,he]) (by linarith only [c,d,e,f,g,j,k]) (by linarith only [g,k])
 · exact n163 a H b c d e (by linarith only [d,g,k,he]) g (by linarith only [d,f,g,k,he]) j he
 · exact n296 a H b c d e f g (by linarith only [b,d,j,he]) (by linarith only [c,d,e,f,g,j,k]) (by linarith only [g,k])
 · linarith only [h4,c,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n309(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(2,3,4,6),(2,3,5,6),(3,4,6,7),(3,4,6,8),(3,4,7,8),(4,5,8,9),(4,5,8,10),(4,5,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n162 a H b c d e (by linarith only [f,he]) g he j
 · exact n162 a H b c d e (by linarith only [b,he]) g (by linarith only [b,f,he]) j
 · exact n293 a H b c d e f g he (by linarith only [e,g,j])
 · exact n300 a H b c d e f g he j
 · exact n300 a H b c d e f g (by linarith only [b,d,e,g,he]) j
 · exact n310 a H b c d e f g j he
 · exact n300 a H b c d e f g (by linarith only [b,c,d,g,he]) j
 · exact n305 a H b c d e f g (by linarith only [c,g,j,he]) j
 · exact n311 a H b c d e f g j (by linarith only [c,g,he])
 · exact n305 a H b c d e f g (by linarith only [c,he]) j
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n216(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 4=a 2+a 3):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n309 v J (by linarith only [b,c,d,e,f,g,j,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z2,z3,z5]) (by linarith only [b,c,d,e,f,g,j,z5,z6,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z5,z6,z8,z9])
set_option maxHeartbeats 1000000 in
private def n229(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 5=a 2+a 3)(k:a 2+a 6=a 3+a 5)(m:a 2+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,3,4,5,6,7,9,11,12,14] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n230(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 5=a 2+a 3)(k:a 2+a 6=a 3+a 5)(m:a 4+a 10=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h6.le
 apply terminal a ![0,2,6,8,10,12,14,15,16,18,19] (a 7-a 6) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,c,e,f,g,m]
   · dsimp; linarith only [hz,hscale,c,d,e,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · right; exact pair_count ![0,2,6,8,10,12,14,15,16,18,19] [1,2,3,4,5,6,7,8,9,10,18,20,21,30,31,32,40,42,43,53,54,64,65,75,76,87] (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 1000000 in
private def n228(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 5=a 2+a 3)(k:a 2+a 6=a 3+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(1,6),(2,7),(2,5),(2,6),(3,7),(3,6),(4,6),(4,7),(4,8),(4,10),(5,7),(4,9),(6,7),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(2,3,6,7),(2,4,6,7),(3,4,6,7),(4,5,7,8),(4,6,7,8),(4,5,7,10),(4,6,7,10),(4,5,9,10),(4,6,9,10),(4,5,7,9),(4,6,7,9),(5,6,7,9),(5,6,7,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,b,d,f,j,k,he]
 · exact n170 a H b c d e f (by linarith only [e,k,he]) j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact n229 a H b c d e f g j k he
 · exact n170 a H b c d e f (by linarith only [b,d,e,k,he]) j k (by linarith only [c,d,e,f,g,j,k,he])
 · exact n170 a H b c d e f (by linarith only [b,c,f,k,he]) j k (by linarith only [c,d,e,f,g,j,k,he])
 · exact n229 a H b c d e f g j k (by linarith only [c,d,e,f,k,he])
 · linarith only [h6,b,c,e,f,g,k,he]
 · exact n230 a H b c d e f g j k he
 · exact n170 a H b c d e f (by linarith only [b,f,k,he]) j k (by linarith only [c,d,e,f,g,j,k,he])
 · exact n229 a H b c d e f g j k (by linarith only [d,e,f,k,he])
 · linarith only [h6,b,c,f,g,k,he]
 · exact n170 a H b c d e f (by linarith only [b,c,e,f,g,k,he]) j k (by linarith only [c,d,e,f,g,j,k,he])
 · linarith only [h6,c,g,he]
 · linarith only [h6,c,e,g,he]
 · exact n170 a H b c d e f he j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n232(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 5=a 2+a 3)(k:a 3+a 7=a 4+a 6)(m:a 1+a 7=a 3+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,3,4,5,6,8,9,10,12,13] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n233(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 5=a 2+a 3)(k:a 3+a 7=a 4+a 6)(m:a 2+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,3,4,5,6,9,10,11,14,15] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n231(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 5=a 2+a 3)(k:a 3+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,7),(1,5),(2,4),(2,6),(2,9),(2,5),(3,5),(2,7),(3,9),(2,8),(3,8),(4,8),(5,8),(4,9),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,4,7),(1,2,6,7),(1,2,5,7),(1,3,5,7),(1,2,4,5),(2,3,5,6),(2,3,5,9),(2,3,8,9),(2,4,8,9),(2,5,8,9),(2,3,5,7),(3,4,8,9),(3,5,8,9),(2,3,5,8),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h5,j,k,he]
 · linarith only [h0,f,j,k,he]
 · exact n170 a H b c d e f (by linarith only [d,e,f,j,k,he]) j (by linarith only [b,f,j,k,he]) (by linarith only [b,c,d,e,g,k,he])
 · exact n232 a H b c d e f g j k he
 · linarith only [h0,d,j,he]
 · exact n170 a H b c d e f (by linarith only [b,d,e,k,he]) j he (by linarith only [c,d,e,f,g,j,k,he])
 · linarith only [h8,h9,b,c,d,e,g,k,he]
 · exact n170 a H b c d e f (by linarith only [b,d,g,k,he]) j (by linarith only [e,g,he]) (by linarith only [c,d,e,f,j,k,he])
 · exact n232 a H b c d e f g j k (by linarith only [d,e,f,g,j,k,he])
 · exact n233 a H b c d e f g j k he
 · linarith only [h5,b,d,k,he]
 · exact n170 a H b c d e f (by linarith only [g,k,he]) j (by linarith only [b,d,e,g,he]) (by linarith only [b,c,d,e,f,j,k,he])
 · exact n232 a H b c d e f g j k (by linarith only [b,d,e,g,j,k,he])
 · linarith only [h8,h9,b,c,d,e,g,k,he]
 · exact n170 a H b c d e f (by linarith only [d,f,g,k,he]) j (by linarith only [b,e,f,g,he]) (by linarith only [b,c,d,e,j,k,he])
 · exact n170 a H b c d e f he j (by linarith only [b,d,e,k,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n234(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 5=a 2+a 3)(k:a 4+a 9=a 5+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(0,5),(1,6),(1,8),(1,5),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7),(6,7),(6,8),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(0,1,5,6),(0,2,4,6),(0,2,5,6),(0,3,5,6),(0,2,4,5),(1,2,4,6),(1,2,5,6),(1,3,5,6),(1,2,4,8),(1,2,6,8),(1,2,5,8),(1,3,5,8),(1,3,6,8),(1,3,7,8),(1,4,6,8),(1,4,7,8),(1,5,6,8),(1,5,7,8),(1,6,7,8),(1,2,4,5),(2,3,5,6),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,c,f,g,k,he]
 · linarith only [h8,h9,c,d,e,f,g,j,k,he]
 · linarith only [h8,h9,c,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,d,j,he]
 · linarith only [h6,c,d,f,g,j,k,he]
 · linarith only [h8,h9,c,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h7,c,d,f,g,j,k,he]
 · linarith only [h5,c,d,e,f,g,j,k,he]
 · linarith only [h8,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,e,f,j,k,he]
 · linarith only [h8,h9,b,c,d,f,j,k,he]
 · linarith only [h8,h9,b,c,d,e,f,j,k,he]
 · linarith only [h8,h9,b,c,d,f,j,k,he]
 · linarith only [h8,h9,b,c,d,e,f,j,k,he]
 · linarith only [h8,h9,b,c,d,f,j,k,he]
 · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,d,j,he]
 · linarith only [h6,b,c,f,g,k,he]
 · linarith only [h5,c,d,f,g,k,he]
 · linarith only [h8,h9,c,d,e,f,k,he]
 · linarith only [h5,c,g,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n235(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 5=a 2+a 3)(k:a 4+a 8=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,4),(2,5),(3,5),(3,7),(3,8),(4,5),(4,6),(4,7),(4,9),(5,6),(5,7),(5,8),(4,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,4,5),(3,4,5,7),(3,4,6,7),(3,5,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,5,6,8),(3,5,7,8),(4,5,6,7),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,5,6,8),(4,5,7,8),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,d,j,he]
 · linarith only [h5,c,d,e,f,k,he]
 · linarith only [h5,c,d,e,f,k,he]
 · exact n229 a H b c d e f g j (by linarith only [b,c,d,e,k,he]) (by linarith only [b,f,he])
 · linarith only [h8,h9,d,e,f,g,k,he]
 · linarith only [h8,h9,d,f,g,k,he]
 · linarith only [h5,d,f,k,he]
 · linarith only [h5,c,d,e,f,k,he]
 · exact n229 a H b c d e f g j (by linarith only [b,d,k,he]) (by linarith only [b,c,e,f,he])
 · linarith only [h5,c,e,k,he]
 · linarith only [h8,h9,g,k,he]
 · linarith only [h5,e,g,k,he]
 · exact n229 a H b c d e f g j (by linarith only [b,e,f,g,he]) (by linarith only [b,c,d,f,g,k,he])
 · linarith only [h8,h9,g,k,he]
 · linarith only [h5,k,he]
 · linarith only [h4,c,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n227(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 5=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8),(6,7),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,4,5),(2,3,5,6),(3,4,6,7),(4,5,7,8),(4,6,7,8),(4,5,7,9),(4,5,8,9),(4,6,7,9),(5,6,7,8),(5,6,7,9),(5,6,7,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,d,j,he]
 · exact n228 a H b c d e f g j he
 · exact n231 a H b c d e f g j he
 · exact n231 a H b c d e f g j (by linarith only [c,d,e,f,he])
 · exact n235 a H b c d e f g j he
 · exact n234 a H b c d e f g j he
 · exact n228 a H b c d e f g j (by linarith only [b,e,f,g,he])
 · exact n231 a H b c d e f g j (by linarith only [c,d,f,g,he])
 · exact n180 a H b c d e f (by linarith only [c,he]) j (by linarith only [e,g])
 · linarith only [h6,c,g,he]
 · linarith only [h6,c,e,g,he]
 · exact n180 a H b c d e f he j (by linarith only [e,g])
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n238(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 5)(k:a 2+a 7=a 4+a 6)(m:a 0+a 7=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,5,6,7,8,9,11,13,14,16] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n239(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 5)(k:a 2+a 7=a 4+a 6)(m:a 0+a 7=a 2+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,4,5,6,7,8,10,12,13,15] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n237(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 5)(k:a 2+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,6),(2,7),(4,7),(3,7),(3,8),(5,8),(4,8),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(0,1,3,7),(0,1,4,7),(0,1,5,7),(0,1,6,7),(0,2,3,7),(0,2,4,7),(0,2,5,7),(0,2,6,7),(0,3,6,7),(1,2,3,4),(1,2,3,5),(1,2,4,5),(1,2,3,6),(1,2,4,6),(1,2,5,6),(2,3,6,7),(3,4,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,b,d,f,j,k,he]
 · linarith only [h0,b,d,f,j,k,he]
 · linarith only [h6,b,j,he]
 · linarith only [h0,b,d,k,he]
 · exact n238 a H b c d e f g j k he
 · exact n239 a H b c d e f g j k he
 · exact n229 a H b c d e f g (by linarith only [b,f,j,k,he]) j k
 · exact n218 a H b c d e f g (by linarith only [b,k,he]) (by linarith only [d,f,j,k,he]) (by linarith only [j,he])
 · linarith only [h1,d,k,he]
 · exact n218 a H b c d e f g he (by linarith only [b,d,f,j,he]) (by linarith only [b,j,k,he])
 · exact n229 a H b c d e f g he j k
 · exact n218 a H b c d e f g (by linarith only [d,f,he]) (by linarith only [b,j,he]) (by linarith only [b,d,f,j,k,he])
 · exact n239 a H b c d e f g j k (by linarith only [b,k,he])
 · exact n229 a H b c d e f g (by linarith only [b,d,j,he]) j k
 · exact n218 a H b c d e f g (by linarith only [b,d,j,he]) (by linarith only [f,he]) (by linarith only [d,k,he])
 · linarith only [h0,d,k,he]
 · linarith only [h0,b,c,e,k,he]
 · linarith only [h0,d,e,g,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n236(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,7),(2,5),(2,6),(3,7),(3,6),(4,6),(4,7),(4,8),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,6,7),(2,4,6,7),(3,4,6,7),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n217 a H b c d e f g he (by linarith only [b,d,f,j,he])
 · exact n228 a H b c d e f g he j
 · exact n217 a H b c d e f g (by linarith only [d,f,he]) (by linarith only [b,j,he])
 · exact n193 a H b c d e f (by linarith only [e,j,he]) j (by linarith only [b,c,d,f,g,j,he])
 · exact n237 a H b c d e f g j he
 · exact n193 a H b c d e f (by linarith only [b,d,e,j,he]) j (by linarith only [b,c,f,g,j,he])
 · exact n193 a H b c d e f (by linarith only [b,c,f,j,he]) j (by linarith only [b,d,e,g,j,he])
 · exact n237 a H b c d e f g j (by linarith only [c,d,e,f,j,he])
 · exact n193 a H b c d e f (by linarith only [c,he]) j (by linarith only [b,d,e,f,g,j,he])
 · exact n193 a H b c d e f (by linarith only [g,he]) j (by linarith only [b,c,d,e,f,g,he,j])
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n242(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 3+a 7=a 4+a 6)(k:a 2+a 6=a 4+a 5)(m:a 0+a 6=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,4,5,6,7,9,10,11,13,14] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n243(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 3+a 7=a 4+a 6)(k:a 2+a 6=a 4+a 5)(m:a 1+a 6=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,5,6,7,8,10,11,12,14,15] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,k,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n241(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 3+a 7=a 4+a 6)(k:a 2+a 6=a 4+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(0,5),(1,5),(1,6),(2,3),(2,4),(2,5),(3,5),(3,6),(2,6),(3,7),(3,8),(4,8),(3,9),(4,9),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(0,2,3,6),(0,2,4,6),(0,2,5,6),(0,3,5,6),(0,2,3,4),(0,2,3,5),(0,2,4,5),(1,2,3,5),(1,2,4,5),(1,2,3,6),(1,2,4,6),(1,2,5,6),(1,3,5,6),(2,3,5,6),(3,4,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,b,d,k,he]
 · exact n242 a H b c d e f g j k he
 · exact n232 a H b c d e f g (by linarith only [b,k,he]) j (by linarith only [b,d,f,j,he])
 · exact n221 a H b c d e f g (by linarith only [b,k,he]) (by linarith only [b,f,he]) (by linarith only [b,d,j])
 · linarith only [h1,d,k,he]
 · linarith only [h1,d,he]
 · exact n221 a H b c d e f g (by linarith only [f,he]) (by linarith only [k,he]) (by linarith only [b,d,j])
 · linarith only [h1,f,he]
 · exact n232 a H b c d e f g he j (by linarith only [d,f,j,k,he])
 · exact n221 a H b c d e f g (by linarith only [d,f,he]) (by linarith only [d,k,he]) (by linarith only [b,d,j])
 · exact n243 a H b c d e f g j k he
 · exact n242 a H b c d e f g j k (by linarith only [d,he])
 · exact n232 a H b c d e f g (by linarith only [b,f,k,he]) j (by linarith only [b,d,j,he])
 · exact n221 a H b c d e f g (by linarith only [k,he]) (by linarith only [f,he]) (by linarith only [b,d,j])
 · linarith only [h0,d,k,he]
 · linarith only [h0,b,e,g,k,he]
 · linarith only [h0,b,e,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n240(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 3+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,9),(4,5),(3,7),(3,8),(4,8),(5,8),(4,9),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,9),(3,4,8,9),(3,5,8,9),(3,4,5,7),(3,4,5,8),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n223 a H b c d e f g he (by linarith only [b,d,j])
 · exact n231 a H b c d e f g he j
 · exact n223 a H b c d e f g (by linarith only [d,f,he]) (by linarith only [b,d,j])
 · exact n193 a H b c d e f (by linarith only [b,d,e,j,he]) he (by linarith only [b,c,f,g,j,he])
 · exact n241 a H b c d e f g j he
 · exact n193 a H b c d e f (by linarith only [e,j,he]) (by linarith only [b,d,he]) (by linarith only [c,d,f,g,j,he])
 · linarith only [h8,h9,c,e,g,j,he]
 · exact n193 a H b c d e f (by linarith only [g,j,he]) (by linarith only [b,d,e,g,he]) (by linarith only [c,d,e,f,j,he])
 · exact n241 a H b c d e f g j (by linarith only [b,e,f,g,he])
 · linarith only [h5,j,he]
 · linarith only [h8,h9,c,e,g,j,he]
 · exact n193 a H b c d e f (by linarith only [d,f,g,j,he]) (by linarith only [b,e,f,g,he]) (by linarith only [c,e,j,he])
 · exact n193 a H b c d e f he (by linarith only [b,d,e,j,he]) (by linarith only [c,d,e,f,g,j,he])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n244(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8)(j:a 4+a 8=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(2,3),(2,4),(2,5),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,9),(5,6),(5,7),(5,8),(4,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,5,6,7),(3,4,5,8),(3,4,6,8),(3,4,7,8),(3,5,6,8),(3,5,7,8),(4,5,6,7),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,5,6,8),(4,5,7,8),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n237 a H b c d e f g (by linarith only [b,d,he]) (by linarith only [b,c,e,f,j,he])
 · linarith only [h5,c,d,e,f,j,he]
 · linarith only [h5,c,d,e,f,j,he]
 · exact n237 a H b c d e f g (by linarith only [b,c,d,e,j,he]) (by linarith only [b,f,he])
 · linarith only [h8,h9,d,e,f,g,j,he]
 · linarith only [h8,h9,d,f,g,j,he]
 · linarith only [h5,d,f,j,he]
 · linarith only [h5,c,d,e,f,j,he]
 · exact n237 a H b c d e f g (by linarith only [b,d,j,he]) (by linarith only [b,c,e,f,he])
 · linarith only [h5,c,e,j,he]
 · linarith only [h8,h9,g,j,he]
 · linarith only [h5,e,g,j,he]
 · exact n237 a H b c d e f g (by linarith only [b,e,f,g,he]) (by linarith only [b,c,d,f,g,j,he])
 · linarith only [h8,h9,g,j,he]
 · linarith only [h5,j,he]
 · linarith only [h4,c,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n215(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,5,6),(3,4,6,7),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · exact n216 a H b c d e f g he
 · exact n227 a H b c d e f g he
 · exact n216 a H b c d e f g (by linarith only [d,f,he])
 · exact n236 a H b c d e f g he
 · exact n240 a H b c d e f g he
 · exact n240 a H b c d e f g (by linarith only [c,d,e,f,he])
 · exact n244 a H b c d e f g he
 · exact n207 a H b c d e f (by linarith only [c,he]) (by linarith only [e,g])
 · exact n207 a H b c d e f (by linarith only [g,he]) (by linarith only [e,g])
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n248(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4)(m:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h6.le
 apply terminal a ![0,2,4,6,8,10,12,13,14,15,16] (a 7-a 6) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n247(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 2+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(0,4),(1,7),(0,5),(0,6),(2,7),(1,6),(2,6),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
   [(0,1,6,7),(0,2,6,7),(0,3,6,7),(0,4,6,7),(0,5,6,7),(1,2,6,7),(1,3,6,7),(1,4,6,7),(1,5,6,7),(2,3,6,7),(2,4,6,7),(2,5,6,7),(3,4,6,7),(3,5,6,7),(4,5,6,7),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,d,e,f,g,j,k,he]
 · linarith only [h8,h9,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,e,f,g,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,b,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,d,e,f,g,j,k,he]
 · linarith only [h8,e,f,g,j,k,he]
 · linarith only [h8,h9,d,e,f,g,j,k,he]
 · linarith only [h8,d,e,f,g,j,k,he]
 · linarith only [h8,c,g,he]
 · exact n248 a H b c d e f g j k he
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n250(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 1+a 7=a 2+a 6)(m:a 1+a 6=a 3+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,7,8,9,10,11] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n251(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 1+a 7=a 2+a 6)(m:a 1+a 6=a 4+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,8,9,10,12,13] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n249(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 1+a 7=a 2+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(3,9),(4,5),(3,7),(4,9),(3,8),(4,8),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,3,5,6),(1,4,5,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,9),(3,4,8,9),(3,5,8,9),(3,7,8,9),(3,4,5,7),(4,5,8,9),(4,7,8,9),(3,4,5,8),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,e,g,k,he]
 · exact n250 a H b c d e f g j k he
 · exact n251 a H b c d e f g j k he
 · linarith only [h8,b,d,e,g,j,k,he]
 · exact n250 a H b c d e f g j k (by linarith only [j,he])
 · linarith only [h8,e,g,j,k,he]
 · linarith only [h5,c,g,j,k,he]
 · exact n250 a H b c d e f g j k (by linarith only [b,d,e,g,k,he])
 · exact n251 a H b c d e f g j k (by linarith only [b,e,f,g,k,he])
 · linarith only [h0,d,e,f,g,j,k,he]
 · linarith only [h5,j,k,he]
 · exact n250 a H b c d e f g j k (by linarith only [b,e,f,g,k,he])
 · linarith only [h0,d,e,f,g,j,k,he]
 · linarith only [h8,h9,c,g,j,k,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n250 a H b c d e f g j k (by linarith only [b,d,e,g,j,k,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n252(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 3+a 9=a 4+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,10),(5,7),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,3,5,6),(2,3,5,6),(3,4,6,7),(4,5,7,8),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,9,10),(4,7,8,10),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,e,g,j,k,he]
 · exact n250 a H b c d e f g j (by linarith only [b,d,e,g,k,he]) he
 · linarith only [h6,b,d,e,g,k,he]
 · exact n250 a H b c d e f g j (by linarith only [j,he]) (by linarith only [b,d,e,g,j,k,he])
 · exact n250 a H b c d e f g j (by linarith only [c,d,e,f,j,he]) (by linarith only [b,c,f,g,j,k,he])
 · linarith only [h6,c,d,e,f,k,he]
 · linarith only [h6,d,e,f,k,he]
 · exact n250 a H b c d e f g j (by linarith only [d,e,f,j,he]) (by linarith only [b,f,g,j,k,he])
 · linarith only [h0,d,f,g,k,he]
 · linarith only [h5,d,e,f,k,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n250 a H b c d e f g j (by linarith only [j,k,he]) (by linarith only [b,d,e,g,j,k,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n253(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3)(k:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(0,2,5,6),(1,2,5,6),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,5,8,10),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n248 a H b c d e f g j (by linarith only [d,f,j,he]) k
 · exact n250 a H b c d e f g j (by linarith only [d,e,g,j,k,he]) (by linarith only [b,he])
 · exact n248 a H b c d e f g j (by linarith only [f,he]) k
 · exact n250 a H b c d e f g j (by linarith only [b,d,j,he]) (by linarith only [b,d,e,g,j,k,he])
 · exact n250 a H b c d e f g j (by linarith only [c,e,j,he]) (by linarith only [b,c,d,e,g,j,k,he])
 · exact n250 a H b c d e f g j (by linarith only [d,f,j,k,he]) (by linarith only [b,d,e,f,g,j,k,he])
 · exact n248 a H b c d e f g j (by linarith only [d,f,g,j,he]) k
 · exact n250 a H b c d e f g j (by linarith only [d,e,f,j,he]) (by linarith only [b,d,e,f,g,j,k,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h5,e,g,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n246(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 8)(j:a 1+a 4=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(1,7),(0,5),(1,5),(2,6),(2,7),(2,8),(3,7),(3,8),(4,8),(4,9),(4,10),(3,9),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(1,2,6,7),(2,3,7,8),(4,7,8,9),(4,5,9,10),(4,6,9,10),(4,7,8,10),(3,4,8,9),(3,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n247 a H b c d e f g j (by linarith only [d,f,j,he])
 · exact n249 a H b c d e f g j he
 · exact n249 a H b c d e f g j (by linarith only [b,c,d,e,j,he])
 · linarith only [h4,h9,e,g,he]
 · exact n249 a H b c d e f g j (by linarith only [d,e,f,j,he])
 · linarith only [h4,h8,g,he]
 · linarith only [h4,h9,e,g,he]
 · exact n252 a H b c d e f g j he
 · linarith only [h4,h9,d,e,f,g,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n253 a H b c d e f g j he
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n269(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 7)(j:a 1+a 4=a 2+a 3)(k:a 1+a 6=a 3+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,4),(1,7),(1,8),(0,5),(0,6),(2,7),(2,8),(1,6),(2,6),(3,7),(3,8),(3,6),(3,9),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,8),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,6,7),(1,3,6,7),(1,2,7,8),(1,2,6,8),(1,3,7,8),(1,3,6,8),(1,4,7,8),(2,3,6,7),(2,3,7,8),(2,3,6,8),(2,4,7,8),(3,4,7,8),(3,4,7,9),(3,4,8,9),(3,5,8,9),(3,6,8,9),(3,7,8,9),(4,5,8,9),(4,6,8,9),(4,7,8,9),(4,5,8,10),(4,5,9,10),(4,6,8,10),(4,7,8,10),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,7,8,10),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,h9,b,c,e,f,g,k,he]
 · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,f,g,k,he]
 · linarith only [h8,b,e,f,g,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,c,d,e,f,g,j,k,he]
 · linarith only [h8,h9,d,f,g,j,k,he]
 · linarith only [h8,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,f,g,j,k,he]
 · linarith only [h6,b,e,f,g,j,k,he]
 · linarith only [h6,b,c,e,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h6,b,c,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h6,b,c,d,e,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,f,g,j,k,he]
 · linarith only [h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n271(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 7)(j:a 1+a 4=a 2+a 3)(k:a 2+a 7=a 3+a 6)(m:a 1+a 6=a 4+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,2,3,4,5,8,9,10,11,12] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j]
   · dsimp; linarith only [hz,hscale,b,d,f,j,m]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,d,e,f,g,j,m]
   · dsimp; linarith only [hz,hscale,b,d,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n270(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 7)(j:a 1+a 4=a 2+a 3)(k:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(4,5),(4,6),(4,9),(4,7),(4,8),(5,8),(5,9),(5,10),(6,8),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,3,5,6),(1,4,5,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,8,9),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,h9,b,c,d,e,g,j,k,he]
 · linarith only [h8,b,c,d,e,g,j,k,he]
 · exact n271 a H b c d e f g j k he
 · linarith only [h8,h9,c,e,g,k,he]
 · linarith only [h8,b,c,d,e,g,k,he]
 · linarith only [h8,h9,b,c,d,e,g,k,he]
 · exact n271 a H b c d e f g j k (by linarith only [b,c,d,e,f,g,he,j,k])
 · linarith only [h0,b,c,e,f,g,k,he]
 · linarith only [h0,b,c,e,f,g,k,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,h9,c,g,he]
 · linarith only [h6,c,e,g,he]
 · exact n271 a H b c d e f g j k (by linarith only [b,c,d,e,g,j,k,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n272(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 7)(j:a 1+a 4=a 2+a 3)(k:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,10),(5,7),(5,8),(5,9),(5,10),(6,8),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(2,3,5,6),(3,4,6,7),(4,5,7,8),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,8,10),(4,6,9,10),(4,7,8,10),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,b,c,e,f,g,k,he]
 · exact n271 a H b c d e f g j (by linarith only [b,d,he]) (by linarith only [b,c,e,f,g,j,k,he])
 · exact n271 a H b c d e f g j (by linarith only [b,c,e,f,he]) (by linarith only [b,c,d,f,g,j,k,he])
 · linarith only [h6,c,e,k,he]
 · linarith only [h6,e,k,he]
 · exact n271 a H b c d e f g j (by linarith only [b,e,f,he]) (by linarith only [b,c,d,f,g,j,k,he])
 · linarith only [h8,h9,c,g,k,he]
 · linarith only [h8,h9,c,g,k,he]
 · linarith only [h5,e,k,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,h9,c,g,he]
 · linarith only [h6,c,e,g,he]
 · exact n271 a H b c d e f g j (by linarith only [b,f,k,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n274(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 7)(j:a 1+a 4=a 2+a 3)(k:a 6+a 9=a 7+a 8)(m:a 0+a 6=a 2+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h6.le
 apply terminal a ![0,3,6,9,12,15,18,19,20,21,22] (a 7-a 6) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · right; exact pair_count ![0,3,6,9,12,15,18,19,20,21,22] [1,2,3,4,5,6,7,8,9,10,19,20,21,30,31,32,41,42,43,52,53,54,63,64,65,74] (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 1000000 in
private def n273(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 7)(j:a 1+a 4=a 2+a 3)(k:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(1,7),(0,5),(1,5),(2,6),(2,7),(2,8),(3,7),(3,8),(4,8),(4,9),(4,10),(3,9),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(1,2,6,7),(2,3,7,8),(4,6,8,9),(4,5,9,10),(4,6,8,10),(4,6,9,10),(3,4,8,9),(3,6,8,9),(5,6,8,9),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n274 a H b c d e f g j k (by linarith only [d,f,j,he])
 · exact n271 a H b c d e f g j (by linarith only [b,d,j,he]) (by linarith only [b,c,d,e,g,j,k,he])
 · exact n271 a H b c d e f g j (by linarith only [c,e,he]) (by linarith only [b,c,d,e,g,j,k,he])
 · linarith only [h4,h8,c,e,g,k,he]
 · exact n271 a H b c d e f g j (by linarith only [b,e,f,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h4,h8,c,e,g,k,he]
 · exact n271 a H b c d e f g j (by linarith only [b,d,k,he]) (by linarith only [b,c,d,e,g,j,k,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h5,c,e,g,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n268(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 1+a 4)(g:a 5+a 10=a 6+a 7)(j:a 1+a 4=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,8),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n269 a H b c d e f g j (by linarith only [b,f,he])
 · exact n270 a H b c d e f g j he
 · exact n270 a H b c d e f g j (by linarith only [b,c,d,e,he])
 · exact n272 a H b c d e f g j he
 · linarith only [h4,h9,c,g,he]
 · linarith only [h4,h9,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,h9,c,g,he]
 · linarith only [h6,c,e,g,he]
 · exact n273 a H b c d e f g j he
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n286(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n215 v J (by linarith only [b,c,d,e,f,g,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,z5,z7,z8,z10])
set_option maxHeartbeats 1000000 in
private def n289(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 9)(j:a 2+a 6=a 3+a 4)(k:a 2+a 7=a 3+a 5)(m:a 3+a 10=a 5+a 7):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n218 v J (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,m,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,m,z5,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z2,z4,z6]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z3,z5,z7])
set_option maxHeartbeats 1000000 in
private def n319(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 4)(k:a 1+a 6=a 2+a 5)(m:a 0+a 7=a 2+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h1.le
 apply terminal a ![0,2,3,5,7,8,9,11,13,14,16] (a 2-a 1) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k]
   · dsimp; linarith only [hz,hscale,b,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n318(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 4)(k:a 1+a 6=a 2+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(0,4),(0,6),(1,7),(1,8),(0,5),(1,5),(1,6),(2,7),(2,8),(2,9),(3,8),(3,9),(4,8),(4,10),(4,9),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,5,7),(0,1,6,7),(0,1,5,6),(1,2,7,8),(2,3,8,9),(2,4,8,9),(3,4,8,9),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n289 a H b c d e f (by linarith only [b,d,e,f,j,k,he]) j (by linarith only [b,he]) (by linarith only [b,c,d,e,g,j,he])
 · exact n319 a H b c d e f g j k (by linarith only [k,he])
 · linarith only [h0,b,d,f,j,k,he]
 · exact n289 a H b c d e f (by linarith only [c,k,he]) j (by linarith only [c,d,e,f,j,he]) (by linarith only [b,c,d,e,f,g,j,he])
 · linarith only [h0,b,d,e,f,g,j,k,he]
 · linarith only [h0,b,d,e,f,g,j,k,he]
 · linarith only [h0,b,d,e,f,g,j,k,he]
 · exact n289 a H b c d e f (by linarith only [d,f,k,he]) j (by linarith only [e,j,he]) (by linarith only [b,c,d,e,g,j,he])
 · exact n319 a H b c d e f g j k (by linarith only [b,e,j,k,he])
 · exact n289 a H b c d e f he j (by linarith only [d,e,f,j,k,he]) (by linarith only [b,c,d,e,f,g,he,j,k])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n320(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 4)(k:a 3+a 7=a 4+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(2,8),(2,6),(2,7),(3,6),(3,8),(3,7),(4,6),(4,7),(4,8),(5,8),(4,9),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,4,5),(2,3,6,8),(2,3,7,8),(2,4,6,8),(2,4,7,8),(2,3,6,7),(2,4,6,7),(3,4,6,8),(3,4,7,8),(3,4,6,7),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h5,b,j,he]
 · exact n289 a H b c d e f (by linarith only [b,c,d,k,he]) j (by linarith only [b,d,k]) (by linarith only [b,c,d,e,g,j,k])
 · linarith only [h5,b,c,d,e,k,he]
 · linarith only [h5,b,c,d,e,k,he]
 · linarith only [h8,h9,b,c,d,g,k,he]
 · linarith only [h5,b,d,k,he]
 · linarith only [h8,h9,b,d,e,g,k,he]
 · exact n289 a H b c d e f (by linarith only [c,k,he]) j (by linarith only [b,d,k]) (by linarith only [b,c,d,e,g,j,k])
 · linarith only [h5,c,e,k,he]
 · linarith only [h5,k,he]
 · exact n289 a H b c d e f (by linarith only [b,d,g,j,k,he]) j (by linarith only [b,d,k]) (by linarith only [b,c,d,e,g,j,k])
 · exact n289 a H b c d e f he j (by linarith only [b,d,k]) (by linarith only [b,c,d,e,g,j,k])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n321(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 4)(k:a 3+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(2,6),(3,5),(3,6),(4,5),(4,6),(4,7),(4,9),(5,6),(5,7),(5,8),(4,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,4,5),(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,6,7),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,5,6,8),(4,5,7,8),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h5,b,j,he]
 · linarith only [h4,j,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h4,b,d,j,he]
 · linarith only [h5,b,d,j,k,he]
 · linarith only [h8,h9,b,c,d,e,g,j,k,he]
 · linarith only [h5,b,c,d,g,j,k,he]
 · exact n319 a H b c d e f g j (by linarith only [d,e,f,g,he]) (by linarith only [e,f,g,k,he])
 · linarith only [h8,h9,b,c,d,e,g,j,k,he]
 · linarith only [h5,b,c,d,e,j,k,he]
 · linarith only [h4,b,d,e,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n317(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 4):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,3,5,6),(1,4,5,6),(0,1,4,5),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,7),(3,4,6,7),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n318 a H b c d e f g j he
 · linarith only [h1,d,f,j,he]
 · linarith only [h4,h8,b,d,e,f,g,j,he]
 · linarith only [h5,b,j,he]
 · linarith only [h4,j,he]
 · linarith only [h4,h8,b,d,e,g,j,he]
 · linarith only [h4,b,d,j,he]
 · exact n320 a H b c d e f g j he
 · exact n321 a H b c d e f g j he
 · exact n318 a H b c d e f g j (by linarith only [d,e,f,g,he])
 · exact n293 a H b c d e f he j (by linarith only [g,he])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n323(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 5)(k:a 4+a 10=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(2,7),(1,6),(2,6),(3,7),(3,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,4,5),(2,3,6,7),(2,5,6,7),(1,2,5,6),(3,5,6,7),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8),(5,6,7,9),(5,6,7,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,b,g,j,k,he]
 · exact n296 a H b c d e f (by linarith only [e,j,he]) j (by linarith only [d,f,g,k]) (by linarith only [c,k])
 · linarith only [h0,b,d,g,j,k,he]
 · linarith only [h6,d,f,g,k,he]
 · linarith only [h0,b,d,g,j,k,he]
 · linarith only [h5,g,k,he]
 · exact n296 a H b c d e f (by linarith only [c,g,k,he]) j (by linarith only [d,f,g,k]) (by linarith only [c,k])
 · linarith only [h8,c,k,he]
 · linarith only [h5,c,e,g,k,he]
 · exact n296 a H b c d e f (by linarith only [c,he]) j (by linarith only [d,f,g,k]) (by linarith only [c,k])
 · linarith only [h6,c,g,he]
 · linarith only [h6,c,e,g,he]
 · exact n296 a H b c d e f he j (by linarith only [d,f,g,k]) (by linarith only [c,k])
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n325(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 5)(k:a 4+a 10=a 6+a 8)(m:a 2+a 10=a 5+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h1.le
 apply terminal a ![0,2,3,5,7,8,10,11,12,14,15] (a 2-a 1) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n326(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 5)(k:a 4+a 10=a 6+a 8)(m:a 2+a 10=a 6+a 7):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n325 v J (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,m,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,m,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z0,z2,z3,z5]) (by linarith only [b,c,d,e,f,g,j,k,m,z5,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z2,z3,z5,z6]) (by linarith only [b,c,d,e,f,g,j,k,m,z4,z6,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,m,z2,z5,z6,z10])
set_option maxHeartbeats 1000000 in
private def n324(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 5)(k:a 4+a 10=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(2,7),(2,10),(1,6),(2,6),(3,7),(3,8),(3,6),(4,7),(4,8),(5,8),(4,9),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,4,5),(2,3,6,7),(2,3,7,10),(2,3,8,10),(2,3,6,10),(2,4,7,10),(2,4,8,10),(2,5,8,10),(2,4,9,10),(2,5,9,10),(2,6,9,10),(1,2,5,6),(3,4,7,8),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n151 a H b c d e he (by linarith only [b,e,g,j,k,he]) (by linarith only [f,he]) (by linarith only [b,d,f,j]) (by linarith only [b,c,d,f,g,j,k,he])
 · exact n151 a H b c d e (by linarith only [b,g,k,he]) (by linarith only [e,j,he]) (by linarith only [b,f,g,k,he]) (by linarith only [b,d,f,j]) (by linarith only [b,c,d,f,j,k,he])
 · linarith only [h6,c,e,g,j,he]
 · linarith only [h6,g,j,he]
 · linarith only [h6,c,e,g,j,he]
 · exact n325 a H b c d e f g j k (by linarith only [g,k,he])
 · exact n151 a H b c d e (by linarith only [d,j,k,he]) (by linarith only [b,d,e,g,j,he]) (by linarith only [d,f,j,k,he]) (by linarith only [b,d,f,j]) (by linarith only [b,c,d,f,g,j,k,he])
 · linarith only [h0,d,j,k,he]
 · exact n326 a H b c d e f g j k (by linarith only [c,k,he])
 · linarith only [h0,b,d,e,g,k,he]
 · linarith only [h0,b,d,e,g,j,k,he]
 · exact n151 a H b c d e (by linarith only [b,d,f,j,he]) (by linarith only [d,e,f,g,k,he]) (by linarith only [b,d,j,he]) (by linarith only [b,d,f,j]) (by linarith only [b,c,d,f,g,j,k,he])
 · exact n151 a H b c d e (by linarith only [c,d,e,g,k,he]) (by linarith only [b,c,d,j,he]) (by linarith only [c,d,e,f,g,k,he]) (by linarith only [b,d,f,j]) (by linarith only [b,d,e,f,j,k,he])
 · exact n151 a H b c d e (by linarith only [b,e,g,j,he]) (by linarith only [k,he]) (by linarith only [b,e,f,g,j,he]) (by linarith only [b,d,f,j]) (by linarith only [b,c,d,e,f,j,k,he])
 · exact n151 a H b c d e (by linarith only [b,e,g,j,k,he]) he (by linarith only [b,e,f,g,j,k,he]) (by linarith only [b,d,f,j]) (by linarith only [b,c,d,e,f,j,k,he])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n327(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 5)(k:a 4+a 10=a 6+a 9):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n320 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z2,z3,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,k,z2,z3,z4,z6]) (by linarith only [b,c,d,e,f,g,j,k,z3,z4,z5,z7])
set_option maxHeartbeats 1000000 in
private def n322(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 2+a 6=a 3+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(2,7),(1,6),(2,6),(3,7),(3,8),(3,6),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,4,5),(2,3,6,7),(1,2,5,6),(3,4,7,8),(4,5,8,9),(4,5,8,10),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · exact n217 a H b c d e he g (by linarith only [f,he]) (by linarith only [b,d,f,j])
 · exact n300 a H b c d e f (by linarith only [e,j,he]) j (by linarith only [e,g])
 · exact n217 a H b c d e (by linarith only [b,d,f,j,he]) g (by linarith only [b,d,j,he]) (by linarith only [b,d,f,j])
 · exact n300 a H b c d e f (by linarith only [b,c,d,j,he]) j (by linarith only [e,g])
 · exact n217 a H b c d e (by linarith only [b,e,g,j,he]) g (by linarith only [b,e,f,g,j,he]) (by linarith only [b,d,f,j])
 · exact n323 a H b c d e f g j he
 · exact n324 a H b c d e f g j (by linarith only [e,g,he])
 · exact n327 a H b c d e f g j he
 · exact n300 a H b c d e f he j (by linarith only [e,g])
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n330(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 3+a 7=a 4+a 6)(k:a 4+a 8=a 5+a 6)(m:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,3,4,5,7,9,10,11,13,14] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,c,d,e,f,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,j,k]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n329(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 3+a 7=a 4+a 6)(k:a 4+a 8=a 5+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,9),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(3,4,5,6),(4,5,6,7),(4,5,6,9),(4,5,7,9),(4,5,8,9),(4,6,7,9),(4,6,8,9),(4,7,8,9),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h0,c,d,e,f,j,k,he]
 · linarith only [h0,b,c,d,e,j,k,he]
 · exact n296 a H b c d e f (by linarith only [e,j,he]) (by linarith only [b,d,he]) (by linarith only [c,d,e,f,j,k,he]) (by linarith only [e,g,j,k,he])
 · linarith only [h4,c,e,k,he]
 · linarith only [h5,e,g,k,he]
 · exact n296 a H b c d e f (by linarith only [g,k,he]) (by linarith only [b,d,e,g,j,k,he]) (by linarith only [c,d,f,g,he]) he
 · exact n330 a H b c d e f g j k he
 · linarith only [h4,c,e,g,k,he]
 · linarith only [h4,e,g,he]
 · linarith only [h4,c,e,g,k,he]
 · exact n296 a H b c d e f (by linarith only [c,he]) (by linarith only [b,c,d,e,j,he]) (by linarith only [d,f,k,he]) (by linarith only [c,g,k,he])
 · exact n296 a H b c d e f (by linarith only [g,he]) (by linarith only [b,d,e,g,j,he]) (by linarith only [c,d,f,g,k,he]) (by linarith only [k,he])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n328(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 3+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · exact n223 a H b c d e (by linarith only [f,he]) g he (by linarith only [b,d,j])
 · exact n223 a H b c d e (by linarith only [b,he]) g (by linarith only [b,f,he]) (by linarith only [b,d,j])
 · exact n300 a H b c d e f (by linarith only [e,j,he]) (by linarith only [b,d,he]) (by linarith only [e,g])
 · exact n223 a H b c d e (by linarith only [d,j,he]) g (by linarith only [d,f,j,he]) (by linarith only [b,d,j])
 · exact n329 a H b c d e f g j he
 · exact n223 a H b c d e (by linarith only [c,d,e,j,he]) g (by linarith only [c,d,e,f,j,he]) (by linarith only [b,d,j])
 · exact n321 a H b c d e f g (by linarith only [b,c,d,e,he,j]) j
 · exact n300 a H b c d e f (by linarith only [c,he]) (by linarith only [b,c,d,e,j,he]) (by linarith only [e,g])
 · exact n300 a H b c d e f (by linarith only [g,he]) (by linarith only [b,d,e,g,j,he]) (by linarith only [e,g])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n331(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 4+a 8=a 5+a 7):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n322 v J (by linarith only [b,c,d,e,f,g,j,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z2,z3,z5]) (by linarith only [b,c,d,e,f,g,j,z5,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,z2,z3,z5,z6])
set_option maxHeartbeats 1000000 in
private def n333(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8)(j:a 4+a 8=a 6+a 7):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n317 v J (by linarith only [b,c,d,e,f,g,j,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z2,z3,z5]) (by linarith only [b,c,d,e,f,g,j,z5,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,z2,z3,z4,z6])
set_option maxHeartbeats 1000000 in
private def n316(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(2,3,4,6),(2,3,5,6),(3,4,6,7),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · exact n216 a H b c d e (by linarith only [f,he]) g he
 · exact n216 a H b c d e (by linarith only [b,he]) g (by linarith only [b,f,he])
 · exact n317 a H b c d e f g he
 · exact n322 a H b c d e f g he
 · exact n328 a H b c d e f g he
 · exact n331 a H b c d e f g he
 · exact n333 a H b c d e f g he
 · exact n309 a H b c d e f (by linarith only [c,he]) (by linarith only [e,g])
 · exact n309 a H b c d e f (by linarith only [g,he]) (by linarith only [e,g])
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n338(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5)(k:a 1+a 8=a 2+a 6)(m:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,3,4,5,7,9,10,11,12,13] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,b,c,e,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n337(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5)(k:a 1+a 8=a 2+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,7),(0,5),(1,5),(1,6),(2,6),(2,7),(3,6),(3,7),(3,8),(3,9),(3,10),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,6,7),(1,3,6,7),(0,1,4,5),(2,3,6,7),(3,4,8,9),(3,4,8,10),(3,4,9,10),(3,5,9,10),(3,6,9,10),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,c,e,k,he]
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · exact n248 a H b c d e he g (by linarith only [f,he]) (by linarith only [j,he]) (by linarith only [c,g,j,k])
 · exact n338 a H b c d e f g j k he
 · exact n338 a H b c d e f g j k (by linarith only [b,c,d,g,j,k,he])
 · exact n248 a H b c d e (by linarith only [f,g,j,he]) g (by linarith only [g,j,he]) (by linarith only [f,g,he]) (by linarith only [c,g,j,k])
 · exact n338 a H b c d e f g j k (by linarith only [b,d,e,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h3,h8,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,e,f,k,he]
 · linarith only [h1,c,d,e,f,j,k,he]
 · linarith only [h1,c,e,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n339(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5)(k:a 2+a 8=a 3+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,b,c,d,g,j,k,he]
 · linarith only [h8,c,d,f,g,j,k,he]
 · linarith only [h8,b,c,d,g,k,he]
 · linarith only [h8,d,e,f,g,j,he]
 · exact n338 a H b c d e f g j (by linarith only [d,f,he]) (by linarith only [c,e,k])
 · linarith only [h8,c,d,f,g,j,he]
 · linarith only [h8,h9,c,d,f,g,j,he]
 · linarith only [h8,c,g,he]
 · exact n338 a H b c d e f g j (by linarith only [c,g,j,he]) (by linarith only [c,e,k])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n340(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5)(k:a 3+a 9=a 4+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(3,4,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(4,6,7,8),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,e,g,j,k,he]
 · linarith only [h6,b,e,f,g,j,k,he]
 · linarith only [h6,e,g,k,he]
 · linarith only [h8,d,e,f,g,j,he]
 · exact n338 a H b c d e f g j (by linarith only [d,f,he]) (by linarith only [b,c,f,g,j,k,he])
 · linarith only [h8,c,d,f,g,j,he]
 · linarith only [h8,h9,c,d,f,g,j,he]
 · linarith only [h8,c,g,he]
 · exact n338 a H b c d e f g j (by linarith only [c,g,j,he]) (by linarith only [b,d,k,he])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n336(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 1+a 6=a 2+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,7),(1,8),(0,5),(1,5),(1,6),(2,6),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,6,7),(1,2,6,8),(1,2,7,8),(1,3,7,8),(2,3,7,8),(3,4,8,9),(3,5,8,9),(3,7,8,9),(4,5,8,9),(4,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,e,g,j,he]
 · exact n337 a H b c d e f g j he
 · linarith only [h8,c,g,j,he]
 · linarith only [h3,h8,b,c,d,g,j,he]
 · exact n339 a H b c d e f g j he
 · exact n340 a H b c d e f g j he
 · linarith only [h3,h9,d,f,g,j,he]
 · linarith only [h3,h4,h9,e,g,he]
 · linarith only [h6,d,e,f,g,j,he]
 · linarith only [h8,h9,d,e,f,g,j,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n337 a H b c d e f g j (by linarith only [c,g,j,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n342(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 2+a 7=a 3+a 6)(k:a 2+a 6=a 4+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(0,6),(3,5),(3,6),(2,6),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,3,5,6),(0,1,4,5),(0,1,4,6),(0,1,5,6),(0,2,5,6),(0,3,5,6),(2,3,5,6),(4,5,6,7),(4,5,6,8),(4,5,7,8),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n338 a H b c d e f g he (by linarith only [b,c,d,e,j,k,he]) j
 · exact n250 a H b c d e (by linarith only [f,k,he]) g (by linarith only [k,he]) (by linarith only [b,d,j,k,he]) he
 · exact n250 a H b c d e he g (by linarith only [f,he]) (by linarith only [b,d,f,j,he]) (by linarith only [f,k,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h0,b,d,k,he]
 · exact n250 a H b c d e (by linarith only [b,f,k,he]) g (by linarith only [b,k,he]) (by linarith only [d,j,k,he]) (by linarith only [b,he])
 · linarith only [h1,d,k,he]
 · linarith only [h0,d,k,he]
 · exact n250 a H b c d e (by linarith only [b,j,he]) g (by linarith only [b,f,j,he]) (by linarith only [d,f,he]) (by linarith only [b,f,j,k,he])
 · exact n338 a H b c d e f g (by linarith only [b,c,e,f,j,k,he]) (by linarith only [d,f,he]) j
 · exact n250 a H b c d e (by linarith only [b,c,e,j,he]) g (by linarith only [b,c,e,f,j,he]) (by linarith only [c,d,e,f,he]) (by linarith only [b,c,e,f,j,k,he])
 · linarith only [h0,d,e,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n341(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 2+a 7=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,9),(4,5),(3,7),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,9),(3,4,7,9),(3,4,8,9),(3,7,8,9),(3,4,5,7),(4,7,8,9),(4,5,9,10),(4,6,9,10),(4,7,8,10),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n249 a H b c d e (by linarith only [b,he]) g (by linarith only [b,f,he]) (by linarith only [d,f,j,he])
 · linarith only [h4,h8,e,g,j,he]
 · linarith only [h8,e,g,j,he]
 · exact n342 a H b c d e f g j he
 · linarith only [h8,b,d,e,g,j,he]
 · linarith only [h5,b,c,d,g,j,he]
 · linarith only [h8,b,c,d,e,j,he]
 · exact n342 a H b c d e f g j (by linarith only [e,g,j,he])
 · linarith only [h4,h9,b,d,e,g,j,he]
 · linarith only [h5,b,d,j,he]
 · linarith only [h4,h9,e,g,he]
 · exact n249 a H b c d e (by linarith only [b,e,j,he]) g (by linarith only [b,e,f,j,he]) (by linarith only [d,e,f,he])
 · linarith only [h4,h8,g,he]
 · linarith only [h4,h9,e,g,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n342 a H b c d e f g j (by linarith only [b,d,e,g,j,he])
 · linarith only [h8,e,he]
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n345(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8)(k:a 1+a 7=a 2+a 6)(m:a 2+a 8=a 3+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h1.le
 apply terminal a ![0,2,3,5,7,8,10,11,12,13,14] (a 2-a 1) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,b,c,e,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,k,m]
   · dsimp; linarith only [hz,hscale,b,c,e,f,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n344(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8)(k:a 1+a 7=a 2+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(3,9),(3,10),(4,8),(4,9),(4,10),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(0,1,4,5),(2,3,6,7),(2,3,6,8),(2,3,7,8),(3,4,8,9),(3,4,8,10),(3,4,9,10),(3,6,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,d,e,f,g,j,he]
 · exact n250 a H b c d e he g (by linarith only [f,he]) k (by linarith only [b,e,g,j,k,he])
 · exact n250 a H b c d e (by linarith only [b,d,f,k,he]) g (by linarith only [b,d,k,he]) k (by linarith only [d,e,f,g,j,he])
 · exact n345 a H b c d e f g j k he
 · exact n250 a H b c d e (by linarith only [b,c,d,e,f,k,he]) g (by linarith only [b,c,d,e,k,he]) k (by linarith only [c,d,f,g,j,he])
 · exact n250 a H b c d e (by linarith only [d,j,he]) g (by linarith only [d,f,j,he]) k (by linarith only [b,d,e,g,k,he])
 · exact n345 a H b c d e f g j k (by linarith only [b,c,d,f,j,k,he])
 · exact n250 a H b c d e (by linarith only [e,f,k,he]) g (by linarith only [e,k,he]) k (by linarith only [b,f,g,j,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h1,d,f,g,j,he]
 · linarith only [h1,d,f,g,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n346(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8)(k:a 2+a 8=a 3+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,10),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
   [(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,6,7),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,6,7,10),(4,6,8,10),(4,6,9,10),(4,7,8,10),(4,7,9,10),(5,6,7,8),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n250 a H b c d e (by linarith only [b,he]) g (by linarith only [b,f,he]) (by linarith only [c,d,e,f,k,he]) (by linarith only [c,d,f,g,j,k])
 · linarith only [h4,c,g,j,k,he]
 · linarith only [h4,c,g,j,k,he]
 · exact n250 a H b c d e (by linarith only [c,d,g,j,k,he]) g (by linarith only [c,d,f,g,j,k,he]) (by linarith only [b,c,d,e,f,g,he,j,k]) (by linarith only [c,d,f,g,j,k])
 · linarith only [h4,b,c,d,g,j,k,he]
 · exact n250 a H b c d e (by linarith only [b,c,e,k,he]) g (by linarith only [b,c,e,f,k,he]) (by linarith only [d,f,he]) (by linarith only [c,d,f,g,j,k])
 · linarith only [h6,c,e,j,he]
 · linarith only [h6,c,e,j,he]
 · linarith only [h6,e,j,he]
 · exact n250 a H b c d e (by linarith only [b,g,k,he]) g (by linarith only [b,f,g,k,he]) (by linarith only [c,d,e,f,g,he]) (by linarith only [c,d,f,g,j,k])
 · linarith only [h4,g,he]
 · linarith only [h4,g,j,he]
 · linarith only [h5,e,j,he]
 · linarith only [h8,h9,e,g,j,he]
 · linarith only [h8,c,g,he]
 · exact n250 a H b c d e (by linarith only [b,c,e,j,k,he]) g (by linarith only [b,c,e,f,j,k,he]) (by linarith only [d,f,j,he]) (by linarith only [c,d,f,g,j,k])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n343(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(1,7),(0,5),(1,5),(2,5),(2,6),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(4,10),(4,9),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(1,2,5,7),(1,2,6,7),(2,3,7,8),(3,4,8,9),(3,7,8,9),(4,5,9,10),(4,6,9,10),(4,7,8,10),(4,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,d,e,f,g,j,he]
 · linarith only [h6,d,e,f,g,j,he]
 · exact n344 a H b c d e f g j he
 · exact n346 a H b c d e f g j he
 · exact n252 a H b c d e (by linarith only [d,j,he]) g (by linarith only [d,f,j,he]) he
 · linarith only [h3,h4,h9,e,g,he]
 · exact n344 a H b c d e f g j (by linarith only [d,e,f,he])
 · linarith only [h4,g,j,he]
 · linarith only [h5,e,j,he]
 · linarith only [h8,h9,e,g,j,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n344 a H b c d e f g j (by linarith only [d,f,j,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n347(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8)(j:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(2,7),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(0,1,4,5),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,5,8,10),(4,5,9,10),(4,6,9,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | hfalse
 · exact n337 a H b c d e f g he (by linarith only [c,g,j,he])
 · exact n253 a H b c d e he g (by linarith only [f,he]) j
 · exact n342 a H b c d e f g he (by linarith only [b,d,e,g,j,he])
 · exact n342 a H b c d e f g (by linarith only [b,c,d,e,he]) (by linarith only [b,c,d,e,g,he,j])
 · exact n344 a H b c d e f g he (by linarith only [d,f,j,he])
 · exact n337 a H b c d e f g (by linarith only [d,f,g,he]) (by linarith only [c,d,f,j,he])
 · exact n344 a H b c d e f g (by linarith only [e,j,he]) (by linarith only [d,e,f,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,he]
 · linarith only [h5,e,g,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n335(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(2,7),(3,6),(3,7),(3,8),(4,7),(4,8),(4,9),(5,8),(5,9),(5,10),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(0,1,4,5),(2,3,6,7),(3,4,7,8),(4,5,8,9),(4,7,8,9),(5,7,8,9),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n336 a H b c d e f g he
 · exact n246 a H b c d e he g (by linarith only [f,he])
 · exact n341 a H b c d e f g he
 · exact n341 a H b c d e f g (by linarith only [b,c,d,e,he])
 · exact n343 a H b c d e f g he
 · linarith only [h4,h9,e,g,he]
 · linarith only [h6,e,g,he]
 · linarith only [h8,g,he]
 · linarith only [h6,g,he]
 · exact n347 a H b c d e f g he
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n350(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 7)(j:a 3+a 7=a 4+a 6)(k:a 3+a 9=a 4+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,6,7),(5,6,7,8),(5,6,7,9),(5,6,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n271 a H b c d e (by linarith only [f,he]) g he (by linarith only [b,d,j]) (by linarith only [b,c,d,e,g,j,k,he])
 · exact n271 a H b c d e (by linarith only [b,he]) g (by linarith only [b,f,he]) (by linarith only [b,d,j]) (by linarith only [b,c,d,e,f,g,he,j,k])
 · linarith only [h4,h8,b,c,d,e,g,j,k,he]
 · linarith only [h0,b,c,d,e,g,j,k,he]
 · linarith only [h0,b,c,d,e,g,j,k,he]
 · linarith only [h3,c,e,g,j,k,he]
 · exact n271 a H b c d e (by linarith only [d,j,he]) g (by linarith only [d,f,j,he]) (by linarith only [b,d,j]) (by linarith only [b,c,e,f,g,he,j,k])
 · linarith only [h3,e,g,j,k,he]
 · linarith only [h6,e,g,he]
 · linarith only [h6,c,e,g,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n349(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 7)(j:a 3+a 7=a 4+a 6):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,6),(3,4),(3,5),(3,6),(3,9),(4,5),(3,7),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,8),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,9),(3,4,7,9),(3,4,8,9),(3,6,8,9),(3,7,8,9),(3,4,5,7),(4,6,8,9),(4,7,8,9),(4,5,9,10),(4,6,8,10),(4,6,9,10),(4,7,8,10),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h4,h8,h9,b,c,d,e,g,j,he]
 · linarith only [h8,h9,b,c,d,e,g,j,he]
 · linarith only [h8,b,c,d,e,g,j,he]
 · linarith only [h8,h9,c,e,g,j,he]
 · linarith only [h8,h9,c,g,j,he]
 · linarith only [h8,c,e,j,he]
 · exact n350 a H b c d e f g j he
 · linarith only [h4,h9,c,e,g,j,he]
 · linarith only [h4,h9,c,e,g,j,he]
 · linarith only [h5,j,he]
 · linarith only [h4,h9,c,g,he]
 · linarith only [h4,h9,c,e,g,he]
 · exact n270 a H b c d e (by linarith only [d,e,j,he]) g (by linarith only [d,e,f,j,he]) (by linarith only [b,d,j])
 · linarith only [h4,h9,c,g,he]
 · linarith only [h4,h8,h9,c,g,he]
 · linarith only [h4,h9,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,h9,c,g,he]
 · linarith only [h6,c,e,g,he]
 · exact n350 a H b c d e f g j (by linarith only [j,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n352(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 7)(j:a 4+a 9=a 5+a 8)(k:a 2+a 8=a 3+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(4,10),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(7,8),(7,9),(7,10),(8,10),(9,10)]
   [(2,3,4,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,6,7),(4,5,6,10),(4,5,7,10),(4,5,8,10),(4,5,9,10),(4,6,7,10),(4,6,8,10),(4,6,9,10),(4,7,8,10),(4,7,9,10),(5,6,7,8),(5,6,7,9),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h8,h9,g,j,k,he]
 · linarith only [h8,h9,g,k,he]
 · linarith only [h4,b,c,d,g,j,k,he]
 · linarith only [h8,h9,b,d,g,k,he]
 · exact n271 a H b c d e (by linarith only [b,c,e,k,he]) g (by linarith only [b,c,e,f,k,he]) (by linarith only [c,e,k]) (by linarith only [b,c,d,f,g,j,k])
 · linarith only [h6,c,e,j,he]
 · linarith only [h6,c,e,j,he]
 · linarith only [h6,e,j,he]
 · exact n271 a H b c d e (by linarith only [b,c,k,he]) g (by linarith only [b,c,f,k,he]) (by linarith only [c,e,k]) (by linarith only [b,c,d,f,g,j,k])
 · linarith only [h4,g,he]
 · linarith only [h8,h9,c,g,j,he]
 · linarith only [h8,h9,c,g,j,he]
 · linarith only [h5,e,j,he]
 · linarith only [h8,h9,c,e,g,j,he]
 · linarith only [h8,h9,g,he]
 · linarith only [h6,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · exact n271 a H b c d e (by linarith only [b,c,e,j,k,he]) g (by linarith only [b,c,e,f,j,k,he]) (by linarith only [c,e,k]) (by linarith only [b,c,d,f,g,j,k])
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n354(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 7)(j:a 4+a 9=a 5+a 8)(k:a 4+a 10=a 5+a 9)(m:a 3+a 10=a 5+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h1.le
 apply terminal a ![0,2,3,5,7,8,11,12,13,14,15] (a 2-a 1) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale,c,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,c,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n353(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 7)(j:a 4+a 9=a 5+a 8)(k:a 4+a 10=a 5+a 9):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(2,7),(3,6),(3,7),(3,8),(3,9),(3,10),(4,8),(4,9),(4,10),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(0,1,4,5),(2,3,6,7),(3,4,8,9),(3,6,8,9),(3,4,8,10),(3,4,9,10),(3,6,8,10),(3,6,9,10),(4,6,8,9),(4,6,8,10),(4,6,9,10),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,c,d,e,f,g,j,he]
 · exact n271 a H b c d e he g (by linarith only [f,he]) (by linarith only [b,e,k,he]) (by linarith only [b,c,d,f,g,j,k,he])
 · exact n271 a H b c d e (by linarith only [b,e,k,he]) g (by linarith only [b,e,f,k,he]) he (by linarith only [b,c,d,e,f,g,j,he])
 · exact n271 a H b c d e (by linarith only [d,j,he]) g (by linarith only [d,f,j,he]) (by linarith only [b,d,e,j,k,he]) (by linarith only [b,c,f,g,j,k,he])
 · linarith only [h3,h8,c,g,j,k,he]
 · exact n354 a H b c d e f g j k (by linarith only [c,k,he])
 · exact n271 a H b c d e (by linarith only [d,k,he]) g (by linarith only [d,f,k,he]) (by linarith only [b,d,e,he]) (by linarith only [b,c,f,g,j,he])
 · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,b,c,d,e,f,g,j,k,he]
 · linarith only [h3,h8,c,g,j,k,he]
 · linarith only [h4,c,g,k,he]
 · linarith only [h4,c,g,k,he]
 · linarith only [h4,c,g,j,k,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h4,c,g,j,k,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n351(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 7)(j:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(0,5),(1,5),(2,5),(2,6),(2,7),(2,8),(3,7),(3,8),(3,9),(4,8),(4,10),(4,9),(5,9),(5,10),(6,8),(6,9),(7,8),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,5,6),(2,3,7,8),(3,4,8,9),(3,6,8,9),(3,7,8,9),(4,5,9,10),(4,6,8,10),(4,6,9,10),(4,7,8,10),(4,6,8,9),(4,7,8,9),(5,6,8,9),(5,7,8,9),(5,6,8,10),(5,6,9,10),(5,7,8,10),(6,7,8,9),(6,7,8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h6,c,d,e,f,g,j,he]
 · exact n352 a H b c d e f g j he
 · exact n272 a H b c d e (by linarith only [d,j,he]) g (by linarith only [d,f,j,he]) j
 · linarith only [h3,h4,h9,c,g,he]
 · linarith only [h3,h4,h9,c,e,g,he]
 · exact n353 a H b c d e f g j he
 · linarith only [h8,h9,c,g,j,he]
 · linarith only [h8,h9,c,g,j,he]
 · linarith only [h5,e,j,he]
 · linarith only [h5,j,he]
 · linarith only [h8,h9,c,e,g,j,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h8,h9,c,g,he]
 · linarith only [h6,c,e,g,he]
 · exact n353 a H b c d e f g j (by linarith only [e,j,he])
 · linarith only [h8,e,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n451(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 3+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 4=a 2+a 3)(k:a 0+a 6=a 1+a 5):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n353 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z2,z3,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z7,z10]) (by linarith only [b,c,d,e,f,g,j,k,z4,z5,z8,z9]) (by linarith only [b,c,d,e,f,g,j,k,z4,z5,z9,z10])
set_option maxHeartbeats 1000000 in
private def n453(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 3+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 4=a 2+a 3)(k:a 1+a 7=a 2+a 6):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n350 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z2,z3,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z7,z10]) (by linarith only [b,c,d,e,f,g,j,k,z3,z4,z6,z7]) (by linarith only [b,c,d,e,f,g,j,k,z3,z4,z8,z9])
set_option maxHeartbeats 1000000 in
private def n357(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 7)(j:a 6+a 9=a 7+a 8)(k:a 1+a 6=a 2+a 5)(m:a 3+a 9=a 4+a 8):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have hscale := Nat.sub_add_cancel h0.le
 apply terminal a ![0,1,4,5,6,9,12,13,14,15,16] (a 1-a 0) hg hl hb
 · intro i; fin_cases i
   · dsimp; linarith only [hz]
   · dsimp; linarith only [hz,hscale]
   · dsimp; linarith only [hz,hscale,c,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
   · dsimp; linarith only [hz,hscale,b,c,d,e,f,g,j,k,m]
 · left; decide +kernel
set_option maxHeartbeats 1000000 in
private def n356(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 7)(j:a 6+a 9=a 7+a 8)(k:a 1+a 6=a 2+a 5):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,7),(1,8),(0,5),(1,5),(1,6),(2,6),(3,6),(3,7),(3,8),(3,9),(4,8),(4,9),(4,10),(5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,10),(8,10),(9,10)]
   [(1,2,6,7),(1,3,6,7),(1,2,6,8),(1,3,6,8),(1,3,7,8),(3,4,8,9),(3,5,8,9),(3,6,8,9),(4,5,8,9),(4,6,8,9),(4,5,8,10),(4,5,9,10),(4,6,8,10),(4,6,9,10),(5,6,8,9),(5,6,8,10),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · linarith only [h1,c,e,g,j,k,he]
 · linarith only [h3,h9,b,c,d,g,j,k,he]
 · linarith only [h1,c,e,g,j,k,he]
 · linarith only [h3,h9,b,d,g,j,k,he]
 · linarith only [h3,h9,b,d,e,g,j,k,he]
 · exact n357 a H b c d e f g j k he
 · linarith only [h3,h9,c,d,f,g,k,he]
 · linarith only [h3,h4,h8,c,e,g,j,he]
 · linarith only [h1,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,e,f,g,j,k,he]
 · linarith only [h1,c,d,e,f,g,j,k,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h5,c,e,g,j,he]
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n454(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 3+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 4=a 2+a 3)(k:a 4+a 9=a 5+a 8):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n356 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z2,z3,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z7,z10]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z8,z9]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z5,z6])
set_option maxHeartbeats 1000000 in
private def n435(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 3+a 4)(g:a 5+a 10=a 6+a 9)(j:a 1+a 4=a 2+a 3)(k:a 5+a 9=a 6+a 8):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n273 v J (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,k,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,k,z0,z1,z4,z5]) (by linarith only [b,c,d,e,f,g,j,k,z5,z6,z7,z10]) (by linarith only [b,c,d,e,f,g,j,k,z1,z2,z3,z4]) (by linarith only [b,c,d,e,f,g,j,k,z6,z7,z8,z9])
set_option maxHeartbeats 1000000 in
private def n450(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 3+a 4)(g:a 5+a 10=a 7+a 8)(j:a 1+a 4=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,5),(1,6),(1,7),(1,4),(2,4),(2,6),(2,7),(2,8),(0,5),(3,7),(3,8),(4,8),(4,9),(5,8),(5,9),(6,9),(5,10),(6,10),(7,10),(8,10),(9,10)]
   [(0,1,5,6),(0,1,4,6),(0,2,4,6),(1,2,4,5),(1,2,4,6),(1,2,4,7),(1,2,6,7),(2,3,7,8),(0,1,4,5),(0,2,4,5),(4,5,8,9),(5,6,9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n451 a H b c d e f g j he
 · linarith only [h4,h8,b,d,e,f,g,j,he]
 · linarith only [h4,h8,b,d,e,f,g,j,he]
 · linarith only [h0,b,f,he]
 · linarith only [h4,h8,b,d,e,f,g,j,he]
 · linarith only [h4,h8,h9,b,d,f,g,j,he]
 · exact n453 a H b c d e f g j he
 · exact n453 a H b c d e f g j (by linarith only [b,c,d,e,j,he])
 · linarith only [h0,b,d,f,j,he]
 · linarith only [h0,b,f,he]
 · exact n454 a H b c d e f g j he
 · exact n435 a H b c d e f he j (by linarith only [e,g])
 · exact hfalse
set_option maxHeartbeats 1000000 in
private def n355(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 7)(j:a 6+a 9=a 7+a 8):False:=by
 obtain ⟨v,J,hm⟩ := mirror_context a H
 have z0 : v 0+a 10=a 10 := hm 0
 have z1 : v 1+a 9=a 10 := hm 1
 have z2 : v 2+a 8=a 10 := hm 2
 have z3 : v 3+a 7=a 10 := hm 3
 have z4 : v 4+a 6=a 10 := hm 4
 have z5 : v 5+a 5=a 10 := hm 5
 have z6 : v 6+a 4=a 10 := hm 6
 have z7 : v 7+a 3=a 10 := hm 7
 have z8 : v 8+a 2=a 10 := hm 8
 have z9 : v 9+a 1=a 10 := hm 9
 have z10 : v 10+a 0=a 10 := hm 10
 exact n450 v J (by linarith only [b,c,d,e,f,g,j,z0,z1,z2,z3]) (by linarith only [b,c,d,e,f,g,j,z7,z8,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z1,z3,z4]) (by linarith only [b,c,d,e,f,g,j,z6,z7,z9,z10]) (by linarith only [b,c,d,e,f,g,j,z0,z3,z4,z5]) (by linarith only [b,c,d,e,f,g,j,z5,z7,z8,z10]) (by linarith only [b,c,d,e,f,g,j,z1,z2,z3,z4])
set_option maxHeartbeats 1000000 in
private def n348(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3)(g:a 5+a 10=a 6+a 7):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9),(8,10),(9,10)]
   [(1,2,3,4),(2,3,4,5),(3,4,6,7),(4,6,7,8),(4,5,8,9),(4,6,7,9),(4,6,8,9),(4,7,8,9),(5,6,7,8),(5,6,7,9),(5,6,8,9),(5,7,8,9),(6,7,8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
 clear hg hb
 rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he | hfalse
 · exact n268 a H b c d e (by linarith only [f,he]) g he
 · exact n268 a H b c d e (by linarith only [b,he]) g (by linarith only [b,f,he])
 · exact n349 a H b c d e f g he
 · linarith only [h4,h8,h9,g,he]
 · exact n351 a H b c d e f g he
 · linarith only [h4,h9,g,he]
 · linarith only [h4,h9,c,g,he]
 · linarith only [h4,h9,c,e,g,he]
 · linarith only [h8,h9,g,he]
 · linarith only [h6,e,g,he]
 · linarith only [h6,c,e,g,he]
 · linarith only [h6,c,e,g,he]
 · exact n355 a H b c d e f g he
 · exact hfalse

set_option maxHeartbeats 1000000 in
private def n285(b:a 0+a 3=a 1+a 2)(c:a 7+a 10=a 8+a 9)(d:a 0+a 4=a 1+a 3)(e:a 6+a 10=a 7+a 9)(f:a 0+a 5=a 2+a 3):False:=by
 obtain ⟨hs,hz,hg,hl,hb,hgl,hgr⟩ := H ()
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := adj a hs
 have h := generation_right a hgr
 clear hg hb
 rcases h with he | he | he | he | he | he
 · exact n348 a H b c d e f he
 · exact n335 a H b c d e f he
 · exact n286 a H b c d e f he
 · exact n316 a H b c d e f he
 · linarith only [h5,e,he]
 · linarith only [h5,h6,c,he]
end Nodes
theorem cover11RootA_branch2 (a : Fin 11 → ℕ) (hs : StrictMono a) (hz : a 0=0)
   (hg : (Finset.univ.image a).gcd id=1) (hl : 17 ≤ a 10)
   (hgl : ∀ i : Fin 11, 3 ≤ i.val → ∃ p q : Fin 11,
     0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0+a i=a p+a q)
   (hgr : ∀ i : Fin 11, i.val+3 < 11 → ∃ p q : Fin 11,
     i.val < p.val ∧ p.val < q.val ∧ q.val < 10 ∧ a i+a 10=a p+a q)
   (hroot : a 0+a 4=a 1+a 3)
   (hbranch : a 0+a 5=a 2+a 3) :
   26 ≤ (restrictedSumset (Finset.univ.image a)).card  := by
 by_contra hn
 have hb : (restrictedSumset (Finset.univ.image a)).card < 26 := Nat.lt_of_not_ge hn
 have H (_ : Unit) := And.intro hs (And.intro hz (And.intro hg (And.intro hl (And.intro hb (And.intro hgl hgr)))))
 have ht := third_left a hgl
 have hr := third_right a hgr
 rcases fourth_right a hgr with h | h | h
 · exact n62 a H ht hr hroot h hbranch
 · exact n285 a H ht hr hroot h hbranch
 · have h67 := hs (show (6 : Fin 11) < 7 by decide)
   linarith only [hr,h,h67]

end H4Base11RootA

theorem OMA.solution : OMA.R_arxiv_2402_01471_R2_H4_R1_H2_R1_H3_R1.H2 := by
  intro a hs hz hg hl hgl hgr hr hb
  exact H4Base11RootA.cover11RootA_branch2 a hs hz hg hl hgl hgr hr hb
