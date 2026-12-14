import OMAReductions.R_arxiv_2402_01471_R2_H4_R1_H2_R1

namespace H4Cover

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2

-- Lemma 13: two different increasing pairs with equal sums are nested.
def nested_collision {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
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

def adjacent (a : Fin 8 → ℕ) (hs : StrictMono a) :
    a 0 < a 1 ∧ a 1 < a 2 ∧ a 2 < a 3 ∧ a 3 < a 4 ∧
    a 4 < a 5 ∧ a 5 < a 6 ∧ a 6 < a 7 :=
  ⟨hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel),
    hs (by decide +kernel), hs (by decide +kernel), hs (by decide +kernel)⟩

-- Lemma 15: primitive integer scaling, sufficient for all k = 8 rays.
def primitive_scale {k : ℕ} (a v : Fin k → ℕ) (d : ℕ)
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

def terminal (a v : Fin 8 → ℕ) (d : ℕ)
    (hg : (Finset.univ.image a).gcd id = 1) (hl : 11 ≤ a 7)
    (hb : (restrictedSumset (Finset.univ.image a)).card < 17)
    (hv : ∀ i, a i = v i * d)
    (hc : v 7 < 11 ∨ 17 ≤ (restrictedSumset (Finset.univ.image v)).card) : False := by
  have he := primitive_scale a v d hg hv
  subst a
  rcases hc with hc | hc <;> omega

end H4Cover

namespace H4Cover
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2
def collision_auto {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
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

end H4Cover

namespace H4Cover
open OMA.S_arxiv_2402_01471

def collision_filtered {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (P : List (Fin (k*k)))
    (hn : (P.map fun p => (p.divNat, p.modNat)).Nodup)
    (hv : ∀ p ∈ P, p.divNat < p.modNat)
    (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
    ∃ r ∈ P.flatMap (fun p =>
      (P.filter fun q => p.divNat < q.divNat ∧ q.modNat < p.modNat).map
        (fun q => (p.divNat,q.divNat,q.modNat,p.modNat))),
      a r.1+a r.2.2.2=a r.2.1+a r.2.2.1 := by
  obtain ⟨p,hp,q,hq,hi,hj,he⟩ := collision_auto a hs
    (P.map fun p => (p.divNat,p.modNat)) hn (by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact hv q hq) (by simpa using hb)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
  refine ⟨(u.divNat,v.divNat,v.modNat,u.modNat), ?_, he⟩
  apply List.mem_flatMap.mpr
  refine ⟨u,hu,List.mem_map.mpr ⟨v,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨hv, by simpa using And.intro hi hj⟩

end H4Cover

namespace H4Cover

-- Lemma 13 in gap coordinates, once the interval sums are supplied.
def gap_collision (ai aj ah ax left right : ℤ)
    (hl : left = aj-ai) (hr : right = ax-ah) :
    ai+ax=aj+ah ↔ right-left=0 := by omega

def gap_interval_collision (a : ℕ → ℤ) (i j h t : ℕ)
    (hij : i ≤ j) (hht : h ≤ t) :
    a i+a t=a j+a h ↔
      (∑ q ∈ Finset.Ico h t, (a (q+1)-a q)) -
        (∑ q ∈ Finset.Ico i j, (a (q+1)-a q)) = 0 := by
  rw [Finset.sum_Ico_sub a hht, Finset.sum_Ico_sub a hij]
  omega

-- The four distinct indices can be labelled by four-element subsets.
def candidate_count : ((Finset.range 8).powersetCard 4).card = 70 := by decide +kernel

def common_divisor_gaps (a : ℕ → ℕ) (k d : ℕ) (hz : a 0 = 0)
    (ha : ∀ i, i < k → a i ≤ a (i+1)) :
    (∀ i, i ≤ k → d ∣ a i) ↔ (∀ i, i < k → d ∣ a (i+1)-a i) := by
  constructor
  · intro h i hi
    exact Nat.dvd_sub (h (i+1) (by omega)) (h i (by omega))
  · intro h i
    induction i with
    | zero => simp [hz]
    | succ i ih =>
      intro hi
      have hp := ih (by omega)
      have hd := Nat.dvd_add hp (h i (by omega))
      have he : a i+(a (i+1)-a i) = a (i+1) := by
        have := ha i (by omega)
        omega
      rwa [he] at hd

def gap_gcd (a : ℕ → ℕ) (k : ℕ) (hz : a 0 = 0)
    (ha : ∀ i, i < k → a i ≤ a (i+1)) :
    ((Finset.range (k+1)).image a).gcd id =
      (Finset.range k).gcd (fun i => a (i+1)-a i) := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd_iff.mpr
    intro i hi
    have hi := Finset.mem_range.mp hi
    exact Nat.dvd_sub
      (Finset.gcd_dvd (Finset.mem_image.mpr ⟨i+1, Finset.mem_range.mpr (by omega), rfl⟩)
        (f := id))
      (Finset.gcd_dvd (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
        (f := id))
  · apply Finset.dvd_gcd_iff.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have h := (common_divisor_gaps a k
      ((Finset.range k).gcd (fun i => a (i+1)-a i)) hz ha).mpr
      (fun j hj => Finset.gcd_dvd (Finset.mem_range.mpr hj))
    exact h i (by have := Finset.mem_range.mp hi; omega)

-- Lemma 14: well-founded replay of the cover rule.
def cover_induction {V : Type*} (height : V → ℕ) (I : V → Prop)
    (step : ∀ u, I u → ∃ v, height v < height u ∧ I v) : ∀ u, ¬ I u := by
  have h : ∀ n, ∀ u, height u = n → ¬ I u := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu hi
      obtain ⟨v,hv,hvi⟩ := step u hi
      exact ih (height v) (by omega) v rfl hvi
  exact fun u => h (height u) u rfl

-- Lemma 15: an integer linear witness preserves every annihilated row.
def linear_witness {d m : ℕ} (g v : Fin d → ℤ)
    (r : Fin m → Fin d → ℤ) (z : Fin m → ℤ) (D : ℤ) (hD : 0 < D)
    (hc : ∀ j, D*v j = ∑ i, z i*r i j)
    (hr : ∀ i, ∑ j, r i j*g j = 0) : ∑ j, v j*g j = 0 := by
  have h : D*(∑ j, v j*g j) = 0 := by
    calc
      D*(∑ j, v j*g j) = ∑ j, (D*v j)*g j := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ j, (∑ i, z i*r i j)*g j := by simp_rw [hc]
      _ = ∑ i, z i*(∑ j, r i j*g j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp [hr]
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hD)

def positive_rejection {d : ℕ} (g v : Fin d → ℤ)
    (hg : ∀ i, 0 < g i) (hv : ∀ i, 0 ≤ v i) (hp : ∃ i, 0 < v i)
    (hz : ∑ i, v i*g i = 0) : False := by
  have h : 0 < ∑ i, v i*g i := by
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (hv i) (hg i).le
    · obtain ⟨i,hi⟩ := hp
      exact ⟨i, Finset.mem_univ i, mul_pos hi (hg i)⟩
  omega

end H4Cover

namespace H4Cover
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2
private def collision_explicit {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (P : List (Fin k × Fin k)) (R : List (Fin k × Fin k × Fin k × Fin k))
    (hn : P.Nodup) (hv : ∀ p ∈ P, p.1 < p.2)
    (hc : P.all (fun p => P.all (fun q =>
      decide ((p.1 < q.1 ∧ q.2 < p.2) → (p.1,q.1,q.2,p.2) ∈ R))) = true)
    (hb : (restrictedSumset (Finset.univ.image a)).card < P.length) :
    ∃ r ∈ R, a r.1+a r.2.2.2=a r.2.1+a r.2.2.1 := by
  obtain ⟨p,hp,q,hq,hi,hj,he⟩ := collision_auto a hs P hn hv hb
  have hc := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hc p hp) q hq)
  exact ⟨(p.1,q.1,q.2,p.2),hc ⟨hi,hj⟩,he⟩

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
variable (a : Fin 8 → ℕ) (hs : StrictMono a) (hz : a 0=0)
  (hg : (Finset.univ.image a).gcd id=1) (hl : 11 ≤ a 7)
  (hb : (restrictedSumset (Finset.univ.image a)).card < 17)
include hs hz hg hl hb

def n6 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) (e46 : a 1+a 6=a 3+a 4) (e49 : a 1+a 7=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,7] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e39,e46,e49]
  · left; decide +kernel

def n7 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) (e46 : a 1+a 6=a 3+a 4) (e52 : a 1+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,8] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e39,e46,e52]
  · left; decide +kernel

def n8 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) (e46 : a 1+a 6=a 3+a 4) (e53 : a 1+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e39,e46,e53]
  · left; decide +kernel

def n9 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) (e46 : a 1+a 6=a 3+a 4) (e54 : a 1+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,6,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e39,e46,e54]
  · left; decide +kernel

def n5 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) (e46 : a 1+a 6=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,7),(0,5),(0,6),(2,7),(1,6),(2,6),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,6,7),(1,3,6,7),(1,4,6,7),(1,5,6,7),(2,3,6,7),(2,4,6,7),(2,5,6,7),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  · exact n6 a hs hz hg hl hb e35 e0 e5 e39 e46 (by linarith only [e39,e46,he])
  · exact n7 a hs hz hg hl hb e35 e0 e5 e39 e46 (by linarith only [e0,e5,e39,e46,he])
  · exact n8 a hs hz hg hl hb e35 e0 e5 e39 e46 he
  · exact n9 a hs hz hg hl hb e35 e0 e5 e39 e46 he
  · exact n6 a hs hz hg hl hb e35 e0 e5 e39 e46 (by linarith only [e0,e35,e39,e46,e5,he])
  · exact n7 a hs hz hg hl hb e35 e0 e5 e39 e46 (by linarith only [e0,e35,e39,e46,e5,he])
  · exact n8 a hs hz hg hl hb e35 e0 e5 e39 e46 (by linarith only [e39,he])
  · exact n6 a hs hz hg hl hb e35 e0 e5 e39 e46 (by linarith only [e35,e39,e46,he])
  · exact n7 a hs hz hg hl hb e35 e0 e5 e39 e46 (by linarith only [e46,he])
  · exact n6 a hs hz hg hl hb e35 e0 e5 e39 e46 (by linarith only [e46,he])

def n11 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) (e48 : a 1+a 6=a 3+a 5) (e60 : a 2+a 7=a 3+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,7,8] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e39,e48,e60]
  · left; decide +kernel

def n12 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) (e48 : a 1+a 6=a 3+a 5) (e63 : a 2+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,7,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e39,e48,e63]
  · left; decide +kernel

def n13 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) (e48 : a 1+a 6=a 3+a 5) (e64 : a 2+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,7,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e39,e48,e64]
  · left; decide +kernel

def n10 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) (e48 : a 1+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(2,7),(0,6),(1,6),(3,6),(3,7),(2,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(2,3,6,7),(2,4,6,7),(2,5,6,7),(0,1,5,6),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n11 a hs hz hg hl hb e35 e0 e5 e39 e48 he
  · exact n12 a hs hz hg hl hb e35 e0 e5 e39 e48 he
  · exact n13 a hs hz hg hl hb e35 e0 e5 e39 e48 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e39,e48,he]
  · exact n11 a hs hz hg hl hb e35 e0 e5 e39 e48 (by linarith only [e0,e5,he])
  · exact n12 a hs hz hg hl hb e35 e0 e5 e39 e48 (by linarith only [e35,e0,e5,e39,he])
  · exact n11 a hs hz hg hl hb e35 e0 e5 e39 e48 (by linarith only [e35,e0,e5,e39,he])

def n15 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e28 : a 0+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e39,e67,e28]
  · left; decide +kernel

def n16 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e31 : a 0+a 6=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e39,e67,e31]
  · left; decide +kernel

def n14 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,5,6),(0,2,5,6),(0,3,5,6),(0,4,5,6),(1,2,5,6),(1,3,5,6),(1,4,5,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  · exact n6 a hs hz hg hl hb e35 e0 e5 e39 (by linarith only [e0,e39,he]) (by linarith only [e35,e0,e67,he])
  · exact n11 a hs hz hg hl hb e35 e0 e5 e39 (by linarith only [e0,he]) (by linarith only [e0,e5,e67])
  · exact n15 a hs hz hg hl hb e35 e0 e5 e39 e67 he
  · exact n16 a hs hz hg hl hb e35 e0 e5 e39 e67 he
  · exact n6 a hs hz hg hl hb e35 e0 e5 e39 (by linarith only [e35,e0,e5,e39,he]) (by linarith only [e0,e5,e67,he])
  · exact n11 a hs hz hg hl hb e35 e0 e5 e39 he (by linarith only [e0,e5,e67])
  · exact n15 a hs hz hg hl hb e35 e0 e5 e39 e67 (by linarith only [e5,he])
  · exact n6 a hs hz hg hl hb e35 e0 e5 e39 (by linarith only [e39,he]) (by linarith only [e35,e67,he])
  · exact n11 a hs hz hg hl hb e35 e0 e5 e39 (by linarith only [e35,he]) (by linarith only [e0,e5,e67])
  · exact n6 a hs hz hg hl hb e35 e0 e5 e39 (by linarith only [e0,e5,e39,he]) (by linarith only [e35,e0,e5,e67,he])

def n18 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) (e51 : a 1+a 6=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,5,8,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e39,e68,e51]
  · left; decide +kernel

def n17 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,5,6),(1,3,5,6),(1,4,5,6),(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n7 a hs hz hg hl hb e35 e0 e5 e39 (by linarith only [e35,e0,e5,e39,he]) (by linarith only [e0,e35,e39,e5,e68,he])
  · exact n12 a hs hz hg hl hb e35 e0 e5 e39 he (by linarith only [e0,e35,e39,e5,e68])
  · exact n18 a hs hz hg hl hb e35 e0 e5 e39 e68 he
  · exact n7 a hs hz hg hl hb e35 e0 e5 e39 (by linarith only [e39,he]) (by linarith only [e39,e68,he])
  · exact n12 a hs hz hg hl hb e35 e0 e5 e39 (by linarith only [e35,he]) (by linarith only [e0,e35,e39,e5,e68])
  · exact n7 a hs hz hg hl hb e35 e0 e5 e39 (by linarith only [e0,e5,e39,he]) (by linarith only [e0,e5,e39,e68,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e39,e68,he]

def n4 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e39 : a 1+a 5=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,6),(0,5),(1,5),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,5,6),(1,3,5,6),(2,3,5,6),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · exact n5 a hs hz hg hl hb e35 e0 e5 e39 (by linarith only [e0,e35,e39,e5,he])
  · exact n10 a hs hz hg hl hb e35 e0 e5 e39 he
  · exact n5 a hs hz hg hl hb e35 e0 e5 e39 (by linarith only [e39,he])
  · exact n14 a hs hz hg hl hb e35 e0 e5 e39 he
  · exact n17 a hs hz hg hl hb e35 e0 e5 e39 he
  · exact n14 a hs hz hg hl hb e35 e0 e5 e39 (by linarith only [e35,e39,he])

def n21 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e45 : a 1+a 5=a 3+a 4) (e62 : a 2+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,7,8] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e58,e45,e62]
  · left; decide +kernel

def n22 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e45 : a 1+a 5=a 3+a 4) (e63 : a 2+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,7,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e58,e45,e63]
  · left; decide +kernel

def n23 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e45 : a 1+a 5=a 3+a 4) (e64 : a 2+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,7,11] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e58,e45,e64]
  · right; exact pair_bound ![0,1,2,3,4,6,7,11] [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,6),(1,7),(2,6),(2,7),(3,6),(3,7),(4,7),(5,7),(6,7)] (by decide +kernel) (by decide +kernel)

def n24 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e45 : a 1+a 5=a 3+a 4) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,7,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e58,e45,e68]
  · left; decide +kernel

def n20 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e45 : a 1+a 5=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(1,6),(2,7),(1,5),(2,6),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,4,5),(2,3,6,7),(2,4,6,7),(2,5,6,7),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e58,e45,he]
  · exact n21 a hs hz hg hl hb e35 e0 e5 e58 e45 (by linarith only [e0,e5,e58,he])
  · exact n22 a hs hz hg hl hb e35 e0 e5 e58 e45 he
  · exact n23 a hs hz hg hl hb e35 e0 e5 e58 e45 he
  · exact n21 a hs hz hg hl hb e35 e0 e5 e58 e45 (by linarith only [e58,he])
  · exact n24 a hs hz hg hl hb e35 e0 e5 e58 e45 he
  · exact n22 a hs hz hg hl hb e35 e0 e5 e58 e45 (by linarith only [e35,e45,he])

def n26 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e25 : a 0+a 5=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,7,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e58,e67,e25]
  · left; decide +kernel

def n25 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,5),(0,3),(0,4),(1,5),(1,4),(2,4),(2,5),(3,4),(3,5),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,4,5),(0,2,4,5),(0,3,4,5),(1,2,4,5),(1,3,4,5),(2,3,4,5),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n6 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e5,he]) (by linarith only [e35,e5,e58,he]) (by linarith only [e35,e58,e67])
  · exact n21 a hs hz hg hl hb e35 e0 e5 e58 (by linarith only [e0,he]) (by linarith only [e58,e67])
  · exact n26 a hs hz hg hl hb e35 e0 e5 e58 e67 he
  · exact n6 a hs hz hg hl hb e35 e0 e5 he (by linarith only [e58,he]) (by linarith only [e35,e58,e67])
  · exact n21 a hs hz hg hl hb e35 e0 e5 e58 he (by linarith only [e58,e67])
  · exact n6 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e0,e5,he]) (by linarith only [e35,e0,e5,e58,he]) (by linarith only [e35,e58,e67])
  · exact n6 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e67,he]) (by linarith only [e35,e58,e67,he]) (by linarith only [e35,e58,e67])

def n27 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,7),(1,4),(2,4),(1,6),(2,7),(3,4),(2,6),(3,6),(4,6),(4,7),(3,7),(5,7),(6,7)]
    [(1,2,4,7),(1,3,4,7),(1,2,6,7),(1,3,6,7),(1,4,6,7),(1,2,4,6),(1,3,4,6),(2,3,4,7),(2,3,6,7),(2,4,6,7),(2,3,4,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e58,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e58,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e58,e68,he]
  · exact n7 a hs hz hg hl hb e35 e0 e5 (by linarith only [e0,e5,e68,he]) (by linarith only [e0,e5,e58,e68,he]) (by linarith only [e0,e5,e58,he])
  · exact n24 a hs hz hg hl hb e35 e0 e5 e58 (by linarith only [e68,he]) e68
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e58,e68,he]
  · exact n7 a hs hz hg hl hb e35 e0 e5 (by linarith only [e58,he]) he (by linarith only [e68,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e58,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e58,e68,he]
  · exact n7 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e0,e5,e68,he]) (by linarith only [e0,e35,e5,e58,e68,he]) (by linarith only [e0,e35,e5,e58,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e58,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e58,e68,he]

def n28 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,5),(1,4),(2,4),(2,5),(2,7),(3,4),(2,6),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(1,2,4,5),(1,3,4,5),(2,3,4,5),(2,3,4,7),(2,3,6,7),(2,4,6,7),(2,3,4,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n6 a hs hz hg hl hb e35 e0 e5 he (by linarith only [e58,he]) (by linarith only [e58,e69,he])
  · exact n22 a hs hz hg hl hb e35 e0 e5 e58 he (by linarith only [e35,e69,he])
  · exact n6 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e0,e5,he]) (by linarith only [e35,e0,e5,e58,he]) (by linarith only [e0,e35,e5,e58,e69,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e58,e69,he]
  · exact n6 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e0,e5,e69,he]) (by linarith only [e0,e35,e5,e58,e69,he]) (by linarith only [e0,e35,e5,e58,he])
  · exact n22 a hs hz hg hl hb e35 e0 e5 e58 (by linarith only [e35,e69,he]) he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e58,e69,he]
  · exact n6 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e69,he]) (by linarith only [e35,e58,e69,he]) (by linarith only [e35,e58,he])

def n19 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,5),(1,4),(2,4),(2,5),(3,4),(3,5),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,4,5),(1,3,4,5),(2,3,4,5),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · exact n5 a hs hz hg hl hb e35 e0 e5 he (by linarith only [e58,he])
  · exact n20 a hs hz hg hl hb e35 e0 e5 e58 he
  · exact n5 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e0,e5,he]) (by linarith only [e0,e35,e5,e58,he])
  · exact n25 a hs hz hg hl hb e35 e0 e5 e58 he
  · exact n27 a hs hz hg hl hb e35 e0 e5 e58 he
  · exact n28 a hs hz hg hl hb e35 e0 e5 e58 he

def n31 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e61 : a 2+a 6=a 4+a 5) (e67 : a 3+a 7=a 4+a 6) (e45 : a 1+a 5=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e61,e67,e45]
  · left; decide +kernel

def n30 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e61 : a 2+a 6=a 4+a 5) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,5),(1,4),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,4,5),(1,3,4,5),(2,3,4,5),(3,4,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n11 a hs hz hg hl hb e35 e0 e5 he (by linarith only [e35,e61]) (by linarith only [e0,e5,e67])
  · exact n31 a hs hz hg hl hb e35 e0 e5 e61 e67 he
  · exact n11 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e0,e5,he]) (by linarith only [e35,e61]) (by linarith only [e0,e5,e67])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e61,e67,he]
  · exact n11 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e67,he]) (by linarith only [e35,e61]) (by linarith only [e0,e5,e67])

def n32 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e61 : a 2+a 6=a 4+a 5) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(2,4),(2,5),(2,7),(3,4),(3,5),(3,6),(2,6),(4,6),(4,7),(3,7),(5,7),(6,7)]
    [(2,3,4,5),(2,3,4,7),(2,3,5,7),(2,3,6,7),(2,4,6,7),(2,3,4,6),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n12 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e0,e5,he]) (by linarith only [e35,e61]) (by linarith only [e68,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e61,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e61,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e61,e68,he]
  · exact n12 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e0,e5,e68,he]) (by linarith only [e35,e61]) he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e61,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e61,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e61,e68,he]

def n34 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e61 : a 2+a 6=a 4+a 5) (e69 : a 4+a 7=a 5+a 6) (e63 : a 2+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,4,6,8,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e5,e61,e69,e63]
  · left; decide +kernel

def n33 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e61 : a 2+a 6=a 4+a 5) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(2,4),(2,5),(2,7),(3,4),(3,5),(3,6),(3,7),(2,6),(4,6),(4,7),(5,7),(6,7)]
    [(2,3,4,5),(2,3,4,7),(2,3,5,7),(2,3,6,7),(2,4,6,7),(3,4,6,7),(2,3,4,6),(2,3,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n11 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e0,e5,he]) (by linarith only [e35,e61]) (by linarith only [e69,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e61,e69,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e61,e69,he]
  · exact n11 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e0,e5,e69,he]) (by linarith only [e35,e61]) he
  · exact n34 a hs hz hg hl hb e35 e0 e5 e61 e69 he
  · exact n11 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e69,he]) (by linarith only [e35,e61]) (by linarith only [e0,e5,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e61,e69,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e61,e69,he]

def n29 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e61 : a 2+a 6=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(2,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(2,3,4,5),(3,4,6,7),(3,5,6,7),(2,3,4,6),(2,3,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · exact n10 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e0,e5,he]) (by linarith only [e35,e61])
  · exact n30 a hs hz hg hl hb e35 e0 e5 e61 he
  · exact n32 a hs hz hg hl hb e35 e0 e5 e61 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e61,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e61,he]
  · exact n33 a hs hz hg hl hb e35 e0 e5 e61 he

def n36 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e69 : a 4+a 7=a 5+a 6) (e19 : a 0+a 5=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(2,5),(2,6),(1,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,4,5),(2,3,5,6),(2,4,5,6),(3,4,5,6),(3,4,5,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e69,e19,he]
  · exact n22 a hs hz hg hl hb e35 e0 e5 he (by linarith only [e0,e19]) (by linarith only [e35,e0,e69,e19])
  · exact n34 a hs hz hg hl hb e35 e0 e5 he e69 (by linarith only [e35,e0,e69,e19])
  · exact n22 a hs hz hg hl hb e35 e0 e5 (by linarith only [e0,e5,he]) (by linarith only [e0,e19]) (by linarith only [e35,e0,e69,e19])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e69,e19,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e5,e69,e19,he]

def n35 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,5),(0,3),(0,4),(1,5),(1,4),(2,4),(2,5),(2,6),(3,5),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,4,5),(0,2,4,5),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n14 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e5,he]) (by linarith only [e5,e69,he])
  · exact n36 a hs hz hg hl hb e35 e0 e5 e69 he
  · exact n14 a hs hz hg hl hb e35 e0 e5 he (by linarith only [e35,e69,he])
  · exact n28 a hs hz hg hl hb e35 e0 e5 he e69
  · exact n14 a hs hz hg hl hb e35 e0 e5 (by linarith only [e35,e69,he]) he

def n3 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,5),(1,4),(2,4),(2,5),(2,6),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,4,5),(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n4 a hs hz hg hl hb e35 e0 e5 he
  · exact n19 a hs hz hg hl hb e35 e0 e5 he
  · exact n29 a hs hz hg hl hb e35 e0 e5 he
  · exact n19 a hs hz hg hl hb e35 e0 e5 (by linarith only [e0,e5,he])
  · exact n35 a hs hz hg hl hb e35 e0 e5 he

def n40 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e55 : a 2+a 5=a 3+a 4) (e58 : a 2+a 6=a 3+a 5) (e69 : a 4+a 7=a 5+a 6) (e66 : a 3+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,6,7,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e55,e58,e69,e66]
  · left; decide +kernel

def n39 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e55 : a 2+a 5=a 3+a 4) (e58 : a 2+a 6=a 3+a 5) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,5),(1,4),(2,4),(2,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n6 a hs hz hg hl hb e35 e0 he (by linarith only [e35,e0,e55,he]) (by linarith only [e35,e0,e55,e58,he]) (by linarith only [e0,e35,e55,e58,e69,he])
  · exact n6 a hs hz hg hl hb e35 e0 (by linarith only [e35,e0,e55,he]) he (by linarith only [e58,he]) (by linarith only [e58,e69,he])
  · exact n6 a hs hz hg hl hb e35 e0 (by linarith only [e0,e58,he]) (by linarith only [e35,e55,e58,he]) (by linarith only [e35,e55,he]) (by linarith only [e35,e55,e69,he])
  · exact n40 a hs hz hg hl hb e35 e0 e55 e58 e69 he
  · exact n6 a hs hz hg hl hb e35 e0 (by linarith only [e0,e55,e69,he]) (by linarith only [e35,e69,he]) (by linarith only [e35,e58,e69,he]) (by linarith only [e35,e58,he])

def n38 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e55 : a 2+a 5=a 3+a 4) (e58 : a 2+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,5),(1,4),(2,4),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(3,4,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n5 a hs hz hg hl hb e35 e0 he (by linarith only [e35,e0,e55,he]) (by linarith only [e0,e35,e55,e58,he])
  · exact n5 a hs hz hg hl hb e35 e0 (by linarith only [e35,e0,e55,he]) he (by linarith only [e58,he])
  · exact n5 a hs hz hg hl hb e35 e0 (by linarith only [e0,e58,he]) (by linarith only [e35,e55,e58,he]) (by linarith only [e35,e55,he])
  · exact n39 a hs hz hg hl hb e35 e0 e55 e58 he

def n41 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,5),(1,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n14 a hs hz hg hl hb e35 e0 he (by linarith only [e35,e0,e55,he]) (by linarith only [e0,e55,e69,he])
  · exact n14 a hs hz hg hl hb e35 e0 (by linarith only [e35,e0,e55,he]) he (by linarith only [e35,e69,he])
  · exact n39 a hs hz hg hl hb e35 e0 e55 he e69
  · exact n14 a hs hz hg hl hb e35 e0 (by linarith only [e0,e55,e69,he]) (by linarith only [e35,e69,he]) he

def n37 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e55 : a 2+a 5=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,5),(1,4),(2,4),(2,6),(2,5),(3,5),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(2,3,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n4 a hs hz hg hl hb e35 e0 he (by linarith only [e0,e35,e55,he])
  · exact n4 a hs hz hg hl hb e35 e0 (by linarith only [e0,e35,e55,he]) he
  · exact n38 a hs hz hg hl hb e35 e0 e55 he
  · exact n41 a hs hz hg hl hb e35 e0 e55 he

def n45 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e6 : a 0+a 5=a 1+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,5,6,7,8,9] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e65,e39,e67,e6]
  · left; decide +kernel

def n44 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,5),(0,3),(1,3),(1,4),(1,5),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,3,4,5),(1,3,4,5),(2,3,4,5),(2,3,4,6),(2,3,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n6 a hs hz hg hl hb e35 e0 he e39 (by linarith only [e0,e65,e39,he]) (by linarith only [e35,e0,e65,e67,he])
  · exact n45 a hs hz hg hl hb e35 e0 e65 e39 e67 he
  · exact n6 a hs hz hg hl hb e35 e0 (by linarith only [e35,e39,he]) e39 (by linarith only [e35,e0,e65,he]) (by linarith only [e0,e35,e39,e65,e67,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e65,e39,e67,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e65,e39,e67,he]
  · exact n6 a hs hz hg hl hb e35 e0 (by linarith only [e35,e0,e39,he]) e39 (by linarith only [e35,e65,he]) (by linarith only [e35,e39,e65,e67,he])
  · exact n45 a hs hz hg hl hb e35 e0 e65 e39 e67 (by linarith only [e0,e65,he])
  · exact n6 a hs hz hg hl hb e35 e0 (by linarith only [e0,e65,he]) e39 (by linarith only [e39,he]) (by linarith only [e35,e67,he])

def n47 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) (e49 : a 1+a 7=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,5,6,7,8,10] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e65,e39,e68,e49]
  · left; decide +kernel

def n46 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,7),(1,4),(1,5),(1,6),(2,6),(3,5),(3,6),(4,6),(4,7),(3,7),(5,7),(6,7)]
    [(0,1,3,4),(1,2,6,7),(1,3,5,7),(1,3,6,7),(1,4,6,7),(1,3,5,6),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n7 a hs hz hg hl hb e35 e0 he e39 (by linarith only [e0,e65,e39,he]) (by linarith only [e0,e65,e39,e68,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e65,e39,e68,he]
  · exact n47 a hs hz hg hl hb e35 e0 e65 e39 e68 he
  · exact n7 a hs hz hg hl hb e35 e0 (by linarith only [e0,e39,e68,he]) e39 (by linarith only [e65,e68,he]) (by linarith only [e65,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e65,e39,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e65,e39,e68,he]
  · exact n7 a hs hz hg hl hb e35 e0 (by linarith only [e0,e65,he]) e39 (by linarith only [e39,he]) (by linarith only [e39,e68,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e65,e39,e68,he]

def n43 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,3,4),(2,3,4,5),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n5 a hs hz hg hl hb e35 e0 he e39 (by linarith only [e0,e65,e39,he])
  · exact n5 a hs hz hg hl hb e35 e0 (by linarith only [e35,e0,e39,he]) e39 (by linarith only [e35,e65,he])
  · exact n44 a hs hz hg hl hb e35 e0 e65 e39 he
  · exact n46 a hs hz hg hl hb e35 e0 e65 e39 he
  · exact n44 a hs hz hg hl hb e35 e0 e65 e39 (by linarith only [e35,e39,he])

def n48 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e65 : a 3+a 6=a 4+a 5) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,5),(1,4),(2,4),(2,5),(2,6),(3,5),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n28 a hs hz hg hl hb e35 e0 he (by linarith only [e0,e65,he]) e69
  · exact n44 a hs hz hg hl hb e35 e0 e65 he (by linarith only [e35,e69,he])
  · exact n28 a hs hz hg hl hb e35 e0 (by linarith only [e0,e65,he]) he e69
  · exact n44 a hs hz hg hl hb e35 e0 e65 (by linarith only [e35,e69,he]) he

def n42 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e65 : a 3+a 6=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,5),(1,4),(2,4),(2,5),(2,6),(3,5),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(2,3,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n19 a hs hz hg hl hb e35 e0 he (by linarith only [e0,e65,he])
  · exact n43 a hs hz hg hl hb e35 e0 e65 he
  · exact n19 a hs hz hg hl hb e35 e0 (by linarith only [e0,e65,he]) he
  · exact n48 a hs hz hg hl hb e35 e0 e65 he

def n52 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) (e39 : a 1+a 5=a 2+a 4) (e6 : a 0+a 5=a 1+a 3) (e62 : a 2+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,5,6,7,9,10] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e0,e69,e39,e6,e62]
  · left; decide +kernel

def n51 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) (e39 : a 1+a 5=a 2+a 4) (e6 : a 0+a 5=a 1+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(2,4),(2,5),(2,7),(3,4),(3,5),(3,6),(4,5),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(2,3,4,5),(2,3,4,7),(2,3,5,7),(2,3,6,7),(2,4,5,7),(3,4,5,6),(3,4,5,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e69,e39,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e69,e39,e6,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e69,e39,e6,he]
  · exact n45 a hs hz hg hl hb e35 e0 (by linarith only [e0,e69,e6,he]) e39 (by linarith only [e35,e39,e69]) e6
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e69,e39,e6,he]
  · exact n52 a hs hz hg hl hb e35 e0 e69 e39 e6 he
  · exact n45 a hs hz hg hl hb e35 e0 he e39 (by linarith only [e35,e39,e69]) e6
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e69,e39,e6,he]

def n50 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) (e39 : a 1+a 5=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,5),(0,3),(1,3),(1,4),(1,5),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,3,4,5),(1,3,4,5),(2,3,4,5),(3,4,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n14 a hs hz hg hl hb e35 e0 he e39 (by linarith only [e35,e39,e69])
  · exact n51 a hs hz hg hl hb e35 e0 e69 e39 he
  · exact n14 a hs hz hg hl hb e35 e0 (by linarith only [e35,e39,he]) e39 (by linarith only [e35,e39,e69])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e69,e39,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e69,e39,he]
  · exact n14 a hs hz hg hl hb e35 e0 (by linarith only [e35,e0,e39,he]) e39 (by linarith only [e35,e39,e69])
  · exact n44 a hs hz hg hl hb e35 e0 he e39 (by linarith only [e35,e39,e69])

def n54 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e66 : a 3+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,5),(1,4),(1,6),(2,7),(3,4),(2,6),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(1,3,4,5),(1,3,4,6),(2,3,4,7),(2,3,6,7),(2,4,6,7),(2,3,4,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e69,e58,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e69,e58,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e69,e58,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e69,e58,e66,he]
  · exact n40 a hs hz hg hl hb e35 e0 (by linarith only [e69,he]) e58 e69 e66
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e69,e58,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e69,e58,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e0,e69,e58,e66,he]

def n55 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,5),(0,3),(1,3),(1,4),(1,5),(2,5),(1,6),(2,6),(3,6),(2,7),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(0,1,3,5),(0,1,4,5),(1,2,5,6),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n6 a hs hz hg hl hb e35 e0 he (by linarith only [e35,e67,e69]) (by linarith only [e35,e58,e67,e69]) (by linarith only [e35,e58,e67])
  · exact n52 a hs hz hg hl hb e35 e0 e69 (by linarith only [e35,e67,e69]) he (by linarith only [e58,e67])
  · exact n6 a hs hz hg hl hb e35 e0 (by linarith only [e69,e67,he]) (by linarith only [e35,e67,e69]) (by linarith only [e35,e58,e67,e69]) (by linarith only [e35,e58,e67])
  · exact n6 a hs hz hg hl hb e35 e0 (by linarith only [e35,e0,e58,he]) (by linarith only [e35,e67,e69]) (by linarith only [e35,e58,e67,e69]) (by linarith only [e35,e58,e67])
  · exact n6 a hs hz hg hl hb e35 e0 (by linarith only [e0,e67,he]) (by linarith only [e35,e67,e69]) (by linarith only [e35,e58,e67,e69]) (by linarith only [e35,e58,e67])

def n53 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(2,3,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n28 a hs hz hg hl hb e35 e0 he e58 e69
  · exact n39 a hs hz hg hl hb e35 e0 he e58 e69
  · exact n28 a hs hz hg hl hb e35 e0 (by linarith only [e0,e58,he]) e58 e69
  · exact n54 a hs hz hg hl hb e35 e0 e69 e58 he
  · exact n55 a hs hz hg hl hb e35 e0 e69 e58 he

def n49 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,5),(1,4),(2,4),(2,5),(2,6),(3,5),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n35 a hs hz hg hl hb e35 e0 he e69
  · exact n50 a hs hz hg hl hb e35 e0 e69 he
  · exact n53 a hs hz hg hl hb e35 e0 e69 he
  · exact n50 a hs hz hg hl hb e35 e0 e69 (by linarith only [e35,e69,he])

def n2 (e35 : a 1+a 4=a 2+a 3) (e0 : a 0+a 3=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,3,4),(2,3,4,5),(3,4,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n3 a hs hz hg hl hb e35 e0 he
  · exact n37 a hs hz hg hl hb e35 e0 he
  · exact n42 a hs hz hg hl hb e35 e0 he
  · exact n49 a hs hz hg hl hb e35 e0 he

def n60 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) (e1 : a 0+a 4=a 1+a 2) (e62 : a 2+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,4,5,6,7,8] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e55,e39,e58,e1,e62]
  · left; decide +kernel

def n61 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) (e1 : a 0+a 4=a 1+a 2) (e63 : a 2+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,4,5,6,7,9] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e55,e39,e58,e1,e63]
  · left; decide +kernel

def n62 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) (e1 : a 0+a 4=a 1+a 2) (e64 : a 2+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,4,5,6,7,10] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e55,e39,e58,e1,e64]
  · left; decide +kernel

def n59 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(2,7),(1,6),(2,6),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,5,6),(2,3,6,7),(2,4,6,7),(2,5,6,7),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e55,e39,e58,e1,he]
  · exact n60 a hs hz hg hl hb e35 e55 e39 e58 e1 (by linarith only [e35,e39,e55,e58,he])
  · exact n61 a hs hz hg hl hb e35 e55 e39 e58 e1 he
  · exact n62 a hs hz hg hl hb e35 e55 e39 e58 e1 he
  · exact n60 a hs hz hg hl hb e35 e55 e39 e58 e1 (by linarith only [e58,he])
  · exact n61 a hs hz hg hl hb e35 e55 e39 e58 e1 (by linarith only [e55,he])
  · exact n60 a hs hz hg hl hb e35 e55 e39 e58 e1 (by linarith only [e35,e39,e58,he])

def n64 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e2 : a 0+a 5=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,3,4,5,6,7,8,9] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e55,e39,e58,e67,e2]
  · left; decide +kernel

def n65 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e3 : a 0+a 6=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,4,5,6,7,8,9,10] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e55,e39,e58,e67,e3]
  · left; decide +kernel

def n63 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,7),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,1,2,5),(0,1,3,5),(0,1,4,5),(0,1,2,6),(0,1,3,6),(0,1,4,6),(0,1,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  · exact n6 a hs hz hg hl hb e35 he (by linarith only [e35,e55,e39,he]) e39 (by linarith only [e39,e58]) (by linarith only [e35,e58,e67])
  · exact n60 a hs hz hg hl hb e35 e55 e39 e58 he (by linarith only [e58,e67])
  · exact n6 a hs hz hg hl hb e35 (by linarith only [e35,e55,e39,he]) he e39 (by linarith only [e39,e58]) (by linarith only [e35,e58,e67])
  · exact n64 a hs hz hg hl hb e35 e55 e39 e58 e67 he
  · exact n60 a hs hz hg hl hb e35 e55 e39 e58 (by linarith only [e55,he]) (by linarith only [e58,e67])
  · exact n6 a hs hz hg hl hb e35 (by linarith only [e55,he]) (by linarith only [e35,e39,he]) e39 (by linarith only [e39,e58]) (by linarith only [e35,e58,e67])
  · exact n65 a hs hz hg hl hb e35 e55 e39 e58 e67 he
  · exact n64 a hs hz hg hl hb e35 e55 e39 e58 e67 (by linarith only [e58,he])
  · exact n60 a hs hz hg hl hb e35 e55 e39 e58 (by linarith only [e35,e39,e58,he]) (by linarith only [e58,e67])
  · exact n6 a hs hz hg hl hb e35 (by linarith only [e58,he]) (by linarith only [e35,e55,e39,e58,he]) e39 (by linarith only [e39,e58]) (by linarith only [e35,e58,e67])

def n67 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) (e68 : a 3+a 7=a 5+a 6) (e2 : a 0+a 5=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,3,4,5,6,7,8,10] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e55,e39,e58,e68,e2]
  · left; decide +kernel

def n66 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(1,6),(2,6),(1,7),(2,7),(4,7),(3,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,1,2,5),(0,1,3,5),(0,1,4,5),(1,2,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n7 a hs hz hg hl hb e35 he (by linarith only [e35,e55,e39,he]) e39 (by linarith only [e39,e58]) (by linarith only [e39,e58,e68])
  · exact n61 a hs hz hg hl hb e35 e55 e39 e58 he (by linarith only [e55,e68])
  · exact n7 a hs hz hg hl hb e35 (by linarith only [e35,e55,e39,he]) he e39 (by linarith only [e39,e58]) (by linarith only [e39,e58,e68])
  · exact n67 a hs hz hg hl hb e35 e55 e39 e58 e68 he
  · exact n61 a hs hz hg hl hb e35 e55 e39 e58 (by linarith only [e55,he]) (by linarith only [e55,e68])
  · exact n7 a hs hz hg hl hb e35 (by linarith only [e55,he]) (by linarith only [e35,e39,he]) e39 (by linarith only [e39,e58]) (by linarith only [e39,e58,e68])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e55,e39,e58,e68,he]

def n58 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(1,6),(2,6),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · exact n5 a hs hz hg hl hb e35 he (by linarith only [e35,e55,e39,he]) e39 (by linarith only [e39,e58])
  · exact n59 a hs hz hg hl hb e35 e55 e39 e58 he
  · exact n5 a hs hz hg hl hb e35 (by linarith only [e35,e55,e39,he]) he e39 (by linarith only [e39,e58])
  · exact n63 a hs hz hg hl hb e35 e55 e39 e58 he
  · exact n66 a hs hz hg hl hb e35 e55 e39 e58 he
  · exact n63 a hs hz hg hl hb e35 e55 e39 e58 (by linarith only [e35,e39,he])

def n70 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e1 : a 0+a 4=a 1+a 2) (e48 : a 1+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,4,5,6,8,9] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e55,e39,e67,e1,e48]
  · left; decide +kernel

def n71 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e1 : a 0+a 4=a 1+a 2) (e51 : a 1+a 6=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,4,5,6,9,10] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e55,e39,e67,e1,e51]
  · left; decide +kernel

def n69 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),(1,4),(1,5),(2,6),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,4,5),(1,2,5,6),(1,3,5,6),(1,4,5,6),(2,3,5,6),(2,4,5,6),(3,4,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e55,e39,e67,e1,he]
  · exact n60 a hs hz hg hl hb e35 e55 e39 (by linarith only [e55,e39,he]) e1 (by linarith only [e55,e39,e67,he])
  · exact n70 a hs hz hg hl hb e35 e55 e39 e67 e1 he
  · exact n71 a hs hz hg hl hb e35 e55 e39 e67 e1 he
  · exact n60 a hs hz hg hl hb e35 e55 e39 he e1 (by linarith only [e67,he])
  · exact n70 a hs hz hg hl hb e35 e55 e39 e67 e1 (by linarith only [e35,he])
  · exact n60 a hs hz hg hl hb e35 e55 e39 (by linarith only [e35,e55,e39,he]) e1 (by linarith only [e35,e39,e55,e67,he])

def n73 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e61 : a 2+a 6=a 4+a 5) (e2 : a 0+a 5=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,3,4,5,6,7,9,10] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e55,e39,e67,e61,e2]
  · left; decide +kernel

def n72 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e61 : a 2+a 6=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,5),(1,6),(2,7),(2,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,1,2,5),(0,1,3,5),(0,1,4,5),(1,2,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n11 a hs hz hg hl hb e35 he (by linarith only [e35,e55,e39,he]) e39 (by linarith only [e35,e61]) (by linarith only [e35,e39,e55,e67])
  · exact n70 a hs hz hg hl hb e35 e55 e39 e67 he (by linarith only [e35,e61])
  · exact n11 a hs hz hg hl hb e35 (by linarith only [e35,e55,e39,he]) he e39 (by linarith only [e35,e61]) (by linarith only [e35,e39,e55,e67])
  · exact n73 a hs hz hg hl hb e35 e55 e39 e67 e61 he
  · exact n70 a hs hz hg hl hb e35 e55 e39 e67 (by linarith only [e55,he]) (by linarith only [e35,e61])
  · exact n11 a hs hz hg hl hb e35 (by linarith only [e55,he]) (by linarith only [e35,e39,he]) e39 (by linarith only [e35,e61]) (by linarith only [e35,e39,e55,e67])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e55,e39,e67,e61,he]

def n68 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(2,6),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(2,3,5,6),(2,4,5,6),(3,4,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · exact n14 a hs hz hg hl hb e35 he (by linarith only [e35,e55,e39,he]) e39 e67
  · exact n69 a hs hz hg hl hb e35 e55 e39 e67 he
  · exact n14 a hs hz hg hl hb e35 (by linarith only [e35,e55,e39,he]) he e39 e67
  · exact n63 a hs hz hg hl hb e35 e55 e39 he e67
  · exact n72 a hs hz hg hl hb e35 e55 e39 e67 he
  · exact n63 a hs hz hg hl hb e35 e55 e39 (by linarith only [e35,e55,e39,he]) e67

def n76 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) (e61 : a 2+a 6=a 4+a 5) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,4,5,6,8,10] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e55,e39,e68,e61,e1]
  · left; decide +kernel

def n75 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) (e61 : a 2+a 6=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(2,5),(1,6),(3,6),(2,6),(2,7),(4,7),(3,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(1,2,5,6),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n12 a hs hz hg hl hb e35 he (by linarith only [e35,e55,e39,he]) e39 (by linarith only [e35,e61]) (by linarith only [e55,e68])
  · exact n76 a hs hz hg hl hb e35 e55 e39 e68 e61 he
  · exact n12 a hs hz hg hl hb e35 (by linarith only [e35,e55,e39,he]) he e39 (by linarith only [e35,e61]) (by linarith only [e55,e68])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e55,e39,e68,e61,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e55,e39,e68,e61,he]

def n74 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,6),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n17 a hs hz hg hl hb e35 he (by linarith only [e35,e55,e39,he]) e39 e68
  · exact n66 a hs hz hg hl hb e35 e55 e39 he e68
  · exact n75 a hs hz hg hl hb e35 e55 e39 e68 he
  · exact n66 a hs hz hg hl hb e35 e55 e39 (by linarith only [e35,e55,e39,he]) e68
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e55,e39,e68,he]

def n57 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e39 : a 1+a 5=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(2,3,5,6),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n4 a hs hz hg hl hb e35 he (by linarith only [e35,e39,e55,he]) e39
  · exact n58 a hs hz hg hl hb e35 e55 e39 he
  · exact n68 a hs hz hg hl hb e35 e55 e39 he
  · exact n74 a hs hz hg hl hb e35 e55 e39 he
  · exact n68 a hs hz hg hl hb e35 e55 e39 (by linarith only [e35,e39,he])

def n79 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,5),(1,4),(2,4),(2,6),(2,5),(3,5),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n6 a hs hz hg hl hb e35 e0 he (by linarith only [e35,e55,e0,he]) (by linarith only [e35,e55,e65]) (by linarith only [e35,e55,e65,e69])
  · exact n6 a hs hz hg hl hb e35 e0 (by linarith only [e35,e55,e0,he]) he (by linarith only [e35,e55,e65]) (by linarith only [e35,e55,e65,e69])
  · exact n6 a hs hz hg hl hb e35 e0 (by linarith only [e65,e0,he]) (by linarith only [e35,e55,e65,he]) (by linarith only [e35,e55,e65]) (by linarith only [e35,e55,e65,e69])
  · exact n6 a hs hz hg hl hb e35 e0 (by linarith only [e55,e0,e69,he]) (by linarith only [e35,e69,he]) (by linarith only [e35,e55,e65]) (by linarith only [e35,e55,e65,e69])

def n78 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,5),(1,4),(2,4),(2,6),(2,5),(3,5),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(2,3,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n5 a hs hz hg hl hb e35 e0 he (by linarith only [e35,e55,e0,he]) (by linarith only [e35,e55,e65])
  · exact n5 a hs hz hg hl hb e35 e0 (by linarith only [e35,e55,e0,he]) he (by linarith only [e35,e55,e65])
  · exact n5 a hs hz hg hl hb e35 e0 (by linarith only [e65,e0,he]) (by linarith only [e35,e55,e65,he]) (by linarith only [e35,e55,e65])
  · exact n79 a hs hz hg hl hb e35 e55 e65 e0 he

def n80 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(1,4),(2,4),(2,6),(2,5),(3,5),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n79 a hs hz hg hl hb e35 e55 e65 he e69
  · exact n63 a hs hz hg hl hb e35 e55 he (by linarith only [e35,e55,e65,he]) (by linarith only [e35,e69,he])
  · exact n63 a hs hz hg hl hb e35 e55 (by linarith only [e35,e55,e65,he]) he (by linarith only [e55,e65,e69,he])
  · exact n63 a hs hz hg hl hb e35 e55 (by linarith only [e35,e69,he]) (by linarith only [e55,e65,e69,he]) he

def n77 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(1,4),(2,4),(2,6),(2,5),(3,5),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(2,3,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n78 a hs hz hg hl hb e35 e55 e65 he
  · exact n58 a hs hz hg hl hb e35 e55 he (by linarith only [e35,e55,e65,he])
  · exact n58 a hs hz hg hl hb e35 e55 (by linarith only [e35,e55,e65,he]) he
  · exact n80 a hs hz hg hl hb e35 e55 e65 he

def n84 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e66 : a 3+a 7=a 4+a 5) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h2.le
  apply terminal a ![0,3,5,6,8,9,10,11] (a 3-a 2) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e55,e69,e58,e66,e1]
  · right; exact pair_bound ![0,3,5,6,8,9,10,11] [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,5),(1,6),(1,7),(2,6),(2,7),(3,7),(4,6),(4,7),(5,7),(6,7)] (by decide +kernel) (by decide +kernel)

def n85 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e66 : a 3+a 7=a 4+a 5) (e5 : a 0+a 4=a 1+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h2.le
  apply terminal a ![0,2,4,5,7,8,9,10] (a 3-a 2) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e55,e69,e58,e66,e5]
  · left; decide +kernel

def n83 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e66 : a 3+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(1,4),(1,6),(2,5),(2,6),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(1,2,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n40 a hs hz hg hl hb e35 he e55 e58 e69 e66
  · exact n84 a hs hz hg hl hb e35 e55 e69 e58 e66 he
  · exact n85 a hs hz hg hl hb e35 e55 e69 e58 e66 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e55,e69,e58,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e55,e69,e58,e66,he]

def n82 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(1,4),(2,4),(2,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n39 a hs hz hg hl hb e35 he e55 e58 e69
  · exact n63 a hs hz hg hl hb e35 e55 he e58 (by linarith only [e35,e69,he])
  · exact n63 a hs hz hg hl hb e35 e55 (by linarith only [e35,e55,e58,he]) e58 (by linarith only [e55,e58,e69,he])
  · exact n83 a hs hz hg hl hb e35 e55 e69 e58 he
  · exact n63 a hs hz hg hl hb e35 e55 (by linarith only [e35,e69,he]) e58 he

def n81 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(1,4),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n41 a hs hz hg hl hb e35 he e55 e69
  · exact n68 a hs hz hg hl hb e35 e55 he (by linarith only [e35,e69,he])
  · exact n82 a hs hz hg hl hb e35 e55 e69 he
  · exact n68 a hs hz hg hl hb e35 e55 (by linarith only [e35,e69,he]) he

def n56 (e35 : a 1+a 4=a 2+a 3) (e55 : a 2+a 5=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(1,4),(2,4),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(3,4,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n37 a hs hz hg hl hb e35 he e55
  · exact n57 a hs hz hg hl hb e35 e55 he
  · exact n77 a hs hz hg hl hb e35 e55 he
  · exact n81 a hs hz hg hl hb e35 e55 he

def n90 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e1 : a 0+a 4=a 1+a 2) (e56 : a 2+a 6=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,3,4,6,7,8,9,10] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e65,e39,e67,e1,e56]
  · left; decide +kernel

def n89 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,5),(0,4),(1,3),(1,4),(1,5),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,3,5),(0,1,4,5),(0,3,4,5),(0,1,3,4),(1,3,4,5),(2,3,4,5),(2,3,4,6),(2,3,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n60 a hs hz hg hl hb e35 (by linarith only [e1,he]) e39 (by linarith only [e35,e65,e39,e1,he]) e1 (by linarith only [e1,e35,e39,e65,e67,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e39,e67,e1,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e39,e67,e1,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e39,e67,e1,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e39,e67,e1,he]
  · exact n60 a hs hz hg hl hb e35 he e39 (by linarith only [e35,e65,e39,he]) e1 (by linarith only [e35,e39,e65,e67,he])
  · exact n90 a hs hz hg hl hb e35 e65 e39 e67 e1 he
  · exact n60 a hs hz hg hl hb e35 (by linarith only [e35,e65,e39,he]) e39 he e1 (by linarith only [e67,he])

def n92 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e5 : a 0+a 4=a 1+a 3) (e56 : a 2+a 6=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,4,5,6,7,8] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e65,e39,e67,e5,e56]
  · left; decide +kernel

def n93 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e5 : a 0+a 4=a 1+a 3) (e57 : a 2+a 7=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,5,6,7,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e65,e39,e67,e5,e57]
  · left; decide +kernel

def n91 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e5 : a 0+a 4=a 1+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(2,3,4,5),(2,3,4,6),(2,3,5,6),(2,3,4,7),(2,3,5,7),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n6 a hs hz hg hl hb e35 he e5 e39 (by linarith only [e65,e39,e5,he]) (by linarith only [e35,e65,e67,e5,he])
  · exact n6 a hs hz hg hl hb e35 (by linarith only [e35,e39,e5,he]) e5 e39 (by linarith only [e35,e65,he]) (by linarith only [e35,e39,e65,e67,he])
  · exact n92 a hs hz hg hl hb e35 e65 e39 e67 e5 he
  · exact n6 a hs hz hg hl hb e35 (by linarith only [e65,e5,he]) e5 e39 (by linarith only [e39,he]) (by linarith only [e35,e67,he])
  · exact n93 a hs hz hg hl hb e35 e65 e39 e67 e5 he
  · exact n92 a hs hz hg hl hb e35 e65 e39 e67 e5 (by linarith only [e35,e39,e67,he])
  · exact n6 a hs hz hg hl hb e35 (by linarith only [e67,e5,he]) e5 e39 (by linarith only [e65,e39,e67,he]) (by linarith only [e35,e65,he])

def n95 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e56 : a 2+a 6=a 3+a 4) (e2 : a 0+a 5=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,4,5,7,8,9,10,11] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e65,e39,e67,e56,e2]
  · right; exact pair_bound ![0,4,5,7,8,9,10,11] [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,5),(1,6),(1,7),(2,7),(3,6),(3,7),(4,7),(5,7),(6,7)] (by decide +kernel) (by decide +kernel)

def n94 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e56 : a 2+a 6=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(1,6),(2,6),(2,7),(3,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,1,2,5),(0,1,3,5),(0,1,4,5),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n45 a hs hz hg hl hb e35 he e65 e39 e67 (by linarith only [e65,e56,he])
  · exact n90 a hs hz hg hl hb e35 e65 e39 e67 he e56
  · exact n92 a hs hz hg hl hb e35 e65 e39 e67 he e56
  · exact n95 a hs hz hg hl hb e35 e65 e39 e67 e56 he
  · exact n45 a hs hz hg hl hb e35 (by linarith only [e65,e56,he]) e65 e39 e67 he
  · exact n92 a hs hz hg hl hb e35 e65 e39 e67 (by linarith only [e35,e39,he]) e56
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e39,e67,e56,he]

def n88 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(2,3,4,5),(2,3,4,6),(2,3,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · exact n44 a hs hz hg hl hb e35 he e65 e39 e67
  · exact n89 a hs hz hg hl hb e35 e65 e39 e67 he
  · exact n91 a hs hz hg hl hb e35 e65 e39 e67 he
  · exact n63 a hs hz hg hl hb e35 he e39 (by linarith only [e35,e65,e39,he]) e67
  · exact n94 a hs hz hg hl hb e35 e65 e39 e67 he
  · exact n63 a hs hz hg hl hb e35 (by linarith only [e35,e65,e39,he]) e39 he e67

def n98 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) (e56 : a 2+a 6=a 3+a 4) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,3,4,6,7,8,9,11] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e65,e39,e68,e56,e1]
  · right; exact pair_bound ![0,3,4,6,7,8,9,11] [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,6),(1,7),(2,6),(2,7),(3,7),(4,6),(4,7),(5,7),(6,7)] (by decide +kernel) (by decide +kernel)

def n99 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) (e56 : a 2+a 6=a 3+a 4) (e5 : a 0+a 4=a 1+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,4,5,6,7,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e65,e39,e68,e56,e5]
  · left; decide +kernel

def n97 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) (e56 : a 2+a 6=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(2,3,4,5),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n47 a hs hz hg hl hb e35 he e65 e39 e68 (by linarith only [e35,e68,e56])
  · exact n98 a hs hz hg hl hb e35 e65 e39 e68 e56 he
  · exact n99 a hs hz hg hl hb e35 e65 e39 e68 e56 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e39,e68,e56,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e39,e68,e56,he]

def n96 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,6),(4,7),(3,7),(5,7),(6,7)]
    [(0,1,2,3),(2,3,4,5),(2,3,4,6),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n46 a hs hz hg hl hb e35 he e65 e39 e68
  · exact n66 a hs hz hg hl hb e35 he e39 (by linarith only [e35,e65,e39,he]) e68
  · exact n97 a hs hz hg hl hb e35 e65 e39 e68 he
  · exact n66 a hs hz hg hl hb e35 (by linarith only [e35,e65,e39,he]) e39 he e68
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e39,e68,he]

def n87 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(2,3,4,5),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n43 a hs hz hg hl hb e35 he e65 e39
  · exact n58 a hs hz hg hl hb e35 he e39 (by linarith only [e35,e39,e65,he])
  · exact n88 a hs hz hg hl hb e35 e65 e39 he
  · exact n96 a hs hz hg hl hb e35 e65 e39 he
  · exact n88 a hs hz hg hl hb e35 e65 e39 (by linarith only [e35,e39,he])

def n103 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e45 : a 1+a 5=a 3+a 4) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,4,5,7,8,9] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e65,e58,e67,e45,e1]
  · left; decide +kernel

def n102 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e45 : a 1+a 5=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,4),(2,5),(1,5),(2,6),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(1,2,4,5),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n21 a hs hz hg hl hb e35 he (by linarith only [e65,e58,he]) e58 e45 (by linarith only [e58,e67])
  · exact n103 a hs hz hg hl hb e35 e65 e58 e67 e45 he
  · exact n21 a hs hz hg hl hb e35 (by linarith only [e65,e58,he]) he e58 e45 (by linarith only [e58,e67])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e58,e67,e45,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e58,e67,e45,he]

def n101 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(1,4),(2,4),(2,5),(3,4),(3,5),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(1,3,4,5),(2,3,4,5),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n25 a hs hz hg hl hb e35 he (by linarith only [e65,e58,he]) e58 e67
  · exact n63 a hs hz hg hl hb e35 (by linarith only [e35,e65,e58,he]) he e58 e67
  · exact n102 a hs hz hg hl hb e35 e65 e58 e67 he
  · exact n63 a hs hz hg hl hb e35 he (by linarith only [e35,e65,e58,he]) e58 e67
  · exact n63 a hs hz hg hl hb e35 (by linarith only [e58,e65,e67,he]) (by linarith only [e35,e67,he]) e58 e67

def n104 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,4),(2,5),(2,7),(3,4),(2,6),(3,6),(4,6),(4,7),(3,7),(5,7),(6,7)]
    [(0,1,2,3),(2,3,4,5),(2,3,4,7),(2,3,6,7),(2,4,6,7),(2,3,4,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n27 a hs hz hg hl hb e35 he (by linarith only [e65,e58,he]) e58 e68
  · exact n66 a hs hz hg hl hb e35 he (by linarith only [e35,e65,e58,he]) e58 e68
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e58,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e58,e68,he]
  · exact n66 a hs hz hg hl hb e35 (by linarith only [e68,he]) (by linarith only [e35,e58,e65,e68,he]) e58 e68
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e58,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e58,e68,he]

def n107 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e69 : a 4+a 7=a 5+a 6) (e63 : a 2+a 7=a 4+a 6) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,4,5,7,8,10] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e65,e58,e69,e63,e1]
  · left; decide +kernel

def n106 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e69 : a 4+a 7=a 5+a 6) (e63 : a 2+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,4),(2,5),(1,5),(2,6),(3,7),(3,6),(2,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(1,2,4,5),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n22 a hs hz hg hl hb e35 he (by linarith only [e65,e58,he]) e58 (by linarith only [e35,e69,e63]) e63
  · exact n107 a hs hz hg hl hb e35 e65 e58 e69 e63 he
  · exact n22 a hs hz hg hl hb e35 (by linarith only [e65,e58,he]) he e58 (by linarith only [e35,e69,e63]) e63
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e58,e69,e63,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e58,e69,e63,he]

def n105 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,4),(2,5),(2,7),(3,4),(2,6),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(2,3,4,5),(2,3,4,7),(2,3,6,7),(2,4,6,7),(2,3,4,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n28 a hs hz hg hl hb e35 he (by linarith only [e65,e58,he]) e58 e69
  · exact n63 a hs hz hg hl hb e35 he (by linarith only [e35,e65,e58,he]) e58 (by linarith only [e58,e65,e69,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e58,e69,he]
  · exact n63 a hs hz hg hl hb e35 (by linarith only [e69,he]) (by linarith only [e35,e58,e65,e69,he]) e58 (by linarith only [e58,e65,he])
  · exact n106 a hs hz hg hl hb e35 e65 e58 e69 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e65,e58,e69,he]
  · exact n63 a hs hz hg hl hb e35 (by linarith only [e58,e65,e69,he]) (by linarith only [e35,e69,he]) e58 he

def n100 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(2,3,4,5),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n19 a hs hz hg hl hb e35 he (by linarith only [e65,e58,he]) e58
  · exact n58 a hs hz hg hl hb e35 he (by linarith only [e35,e58,e65,he]) e58
  · exact n101 a hs hz hg hl hb e35 e65 e58 he
  · exact n104 a hs hz hg hl hb e35 e65 e58 he
  · exact n105 a hs hz hg hl hb e35 e65 e58 he

def n108 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(1,4),(2,4),(2,5),(2,6),(3,5),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n48 a hs hz hg hl hb e35 he e65 e69
  · exact n88 a hs hz hg hl hb e35 e65 he (by linarith only [e35,e69,he])
  · exact n105 a hs hz hg hl hb e35 e65 he e69
  · exact n88 a hs hz hg hl hb e35 e65 (by linarith only [e35,e69,he]) he

def n86 (e35 : a 1+a 4=a 2+a 3) (e65 : a 3+a 6=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(1,4),(2,4),(2,5),(2,6),(3,5),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(2,3,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n42 a hs hz hg hl hb e35 he e65
  · exact n87 a hs hz hg hl hb e35 e65 he
  · exact n100 a hs hz hg hl hb e35 e65 he
  · exact n108 a hs hz hg hl hb e35 e65 he

def n111 (e35 : a 1+a 4=a 2+a 3) (e69 : a 4+a 7=a 5+a 6) (e39 : a 1+a 5=a 2+a 4) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,5),(0,4),(1,3),(1,4),(1,5),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,5),(0,1,4,5),(0,3,4,5),(0,1,3,4),(1,3,4,5),(2,3,4,5),(3,4,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n69 a hs hz hg hl hb e35 (by linarith only [e1,he]) e39 (by linarith only [e35,e39,e69]) e1
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e39,e1,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e39,e1,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e39,e1,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e39,e1,he]
  · exact n69 a hs hz hg hl hb e35 he e39 (by linarith only [e35,e39,e69]) e1
  · exact n89 a hs hz hg hl hb e35 he e39 (by linarith only [e35,e39,e69]) e1

def n114 (e35 : a 1+a 4=a 2+a 3) (e69 : a 4+a 7=a 5+a 6) (e39 : a 1+a 5=a 2+a 4) (e5 : a 0+a 4=a 1+a 3) (e22 : a 0+a 6=a 2+a 5) (e46 : a 1+a 6=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,4,5,6,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e35,e69,e39,e5,e22,e46]
  · left; decide +kernel

def n113 (e35 : a 1+a 4=a 2+a 3) (e69 : a 4+a 7=a 5+a 6) (e39 : a 1+a 5=a 2+a 4) (e5 : a 0+a 4=a 1+a 3) (e22 : a 0+a 6=a 2+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,6),(1,4),(1,5),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,5,6),(1,3,4,6),(1,3,5,6),(1,4,5,6),(1,3,4,5),(2,3,4,5),(3,4,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n11 a hs hz hg hl hb e35 he e5 e39 (by linarith only [e22,he]) (by linarith only [e35,e69,e39,e5,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e39,e5,e22,he]
  · exact n114 a hs hz hg hl hb e35 e69 e39 e5 e22 he
  · exact n11 a hs hz hg hl hb e35 (by linarith only [e22,he]) e5 e39 he (by linarith only [e22,e35,e39,e5,e69,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e39,e5,e22,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e39,e5,e22,he]
  · exact n11 a hs hz hg hl hb e35 (by linarith only [e35,e39,e5,he]) e5 e39 (by linarith only [e35,e39,e5,e22,he]) (by linarith only [e69,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e39,e5,e22,he]

def n112 (e35 : a 1+a 4=a 2+a 3) (e69 : a 4+a 7=a 5+a 6) (e39 : a 1+a 5=a 2+a 4) (e5 : a 0+a 4=a 1+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,6),(1,2),(0,4),(1,6),(0,5),(1,5),(2,5),(2,6),(2,7),(3,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,6),(0,1,5,6),(0,2,5,6),(0,1,2,4),(1,2,5,6),(0,1,2,5),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n14 a hs hz hg hl hb e35 he e5 e39 (by linarith only [e35,e39,e69])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e39,e5,he]
  · exact n91 a hs hz hg hl hb e35 (by linarith only [e5,he]) e39 (by linarith only [e35,e39,e69]) e5
  · exact n113 a hs hz hg hl hb e35 e69 e39 e5 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e39,e5,he]
  · exact n91 a hs hz hg hl hb e35 (by linarith only [e35,he]) e39 (by linarith only [e35,e39,e69]) e5
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e39,e5,he]
  · exact n14 a hs hz hg hl hb e35 (by linarith only [e35,e39,e5,e69,he]) e5 e39 (by linarith only [e35,e39,e69])

def n110 (e35 : a 1+a 4=a 2+a 3) (e69 : a 4+a 7=a 5+a 6) (e39 : a 1+a 5=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(2,3,4,5),(3,4,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n50 a hs hz hg hl hb e35 he e69 e39
  · exact n111 a hs hz hg hl hb e35 e69 e39 he
  · exact n112 a hs hz hg hl hb e35 e69 e39 he
  · exact n68 a hs hz hg hl hb e35 he e39 (by linarith only [e35,e39,e69])
  · exact n88 a hs hz hg hl hb e35 he e39 (by linarith only [e35,e39,e69])

def n116 (e35 : a 1+a 4=a 2+a 3) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e66 : a 3+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,5),(1,4),(2,4),(2,5),(2,7),(3,4),(2,6),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(1,2,4,5),(1,3,4,5),(2,3,4,5),(2,3,4,7),(2,3,6,7),(2,4,6,7),(2,3,4,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e58,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e58,e66,he]
  · exact n83 a hs hz hg hl hb e35 he e69 e58 e66
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e58,e66,he]
  · exact n83 a hs hz hg hl hb e35 (by linarith only [e69,he]) e69 e58 e66
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e58,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e58,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e58,e66,he]

def n118 (e35 : a 1+a 4=a 2+a 3) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,5),(0,4),(1,3),(1,4),(1,5),(2,5),(1,6),(2,6),(3,6),(2,7),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,3,5),(0,1,4,5),(0,1,3,4),(1,2,5,6),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n60 a hs hz hg hl hb e35 (by linarith only [e1,he]) (by linarith only [e35,e67,e69]) e58 e1 (by linarith only [e58,e67])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e58,e67,e1,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e58,e67,e1,he]
  · exact n60 a hs hz hg hl hb e35 (by linarith only [e35,e58,e67,e69,he]) (by linarith only [e35,e67,e69]) e58 e1 (by linarith only [e58,e67])
  · exact n60 a hs hz hg hl hb e35 (by linarith only [e69,he]) (by linarith only [e35,e67,e69]) e58 e1 (by linarith only [e58,e67])

def n119 (e35 : a 1+a 4=a 2+a 3) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e5 : a 0+a 4=a 1+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,6),(1,2),(0,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6),(2,7),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,6),(0,1,5,6),(0,2,5,6),(0,1,2,4),(0,1,2,5),(1,2,5,6),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n6 a hs hz hg hl hb e35 he e5 (by linarith only [e35,e67,e69]) (by linarith only [e35,e58,e67,e69]) (by linarith only [e35,e58,e67])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e58,e67,e5,he]
  · exact n6 a hs hz hg hl hb e35 (by linarith only [e58,he]) e5 (by linarith only [e35,e67,e69]) (by linarith only [e35,e58,e67,e69]) (by linarith only [e35,e58,e67])
  · exact n114 a hs hz hg hl hb e35 e69 (by linarith only [e35,e67,e69]) e5 he (by linarith only [e35,e58,e67,e69])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e58,e67,e5,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e35,e69,e58,e67,e5,he]
  · exact n6 a hs hz hg hl hb e35 (by linarith only [e35,e58,e5,he]) e5 (by linarith only [e35,e67,e69]) (by linarith only [e35,e58,e67,e69]) (by linarith only [e35,e58,e67])
  · exact n6 a hs hz hg hl hb e35 (by linarith only [e67,e5,he]) e5 (by linarith only [e35,e67,e69]) (by linarith only [e35,e58,e67,e69]) (by linarith only [e35,e58,e67])

def n117 (e35 : a 1+a 4=a 2+a 3) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(2,5),(1,6),(2,6),(3,6),(2,7),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(1,2,5,6),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n55 a hs hz hg hl hb e35 he e69 e58 e67
  · exact n118 a hs hz hg hl hb e35 e69 e58 e67 he
  · exact n119 a hs hz hg hl hb e35 e69 e58 e67 he
  · exact n63 a hs hz hg hl hb e35 (by linarith only [e35,e58,e67,e69,he]) (by linarith only [e35,e67,e69]) e58 e67
  · exact n63 a hs hz hg hl hb e35 (by linarith only [e69,he]) (by linarith only [e35,e67,e69]) e58 e67

def n115 (e35 : a 1+a 4=a 2+a 3) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(2,3,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n53 a hs hz hg hl hb e35 he e69 e58
  · exact n82 a hs hz hg hl hb e35 he e69 e58
  · exact n105 a hs hz hg hl hb e35 he e58 e69
  · exact n116 a hs hz hg hl hb e35 e69 e58 he
  · exact n117 a hs hz hg hl hb e35 e69 e58 he

def n109 (e35 : a 1+a 4=a 2+a 3) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,5),(1,4),(2,4),(2,5),(2,6),(3,5),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n49 a hs hz hg hl hb e35 he e69
  · exact n110 a hs hz hg hl hb e35 e69 he
  · exact n115 a hs hz hg hl hb e35 e69 he
  · exact n110 a hs hz hg hl hb e35 e69 (by linarith only [e35,e69,he])

def n1 (e35 : a 1+a 4=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(2,3,4,5),(3,4,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n2 a hs hz hg hl hb e35 he
  · exact n56 a hs hz hg hl hb e35 he
  · exact n86 a hs hz hg hl hb e35 he
  · exact n109 a hs hz hg hl hb e35 he

def n125 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e36 : a 1+a 5=a 2+a 3) (e62 : a 2+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,8] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e0,e5,e58,e36,e62]
  · left; decide +kernel

def n126 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e36 : a 1+a 5=a 2+a 3) (e63 : a 2+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e0,e5,e58,e36,e63]
  · left; decide +kernel

def n127 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e36 : a 1+a 5=a 2+a 3) (e64 : a 2+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,7,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e0,e5,e58,e36,e64]
  · left; decide +kernel

def n124 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e36 : a 1+a 5=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,5),(1,6),(2,7),(2,5),(2,6),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,5,6),(2,3,6,7),(2,4,6,7),(2,5,6,7),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e58,e36,he]
  · exact n125 a hs hz hg hl hb e55 e0 e5 e58 e36 (by linarith only [e0,e5,e58,he])
  · exact n126 a hs hz hg hl hb e55 e0 e5 e58 e36 he
  · exact n127 a hs hz hg hl hb e55 e0 e5 e58 e36 he
  · exact n125 a hs hz hg hl hb e55 e0 e5 e58 e36 (by linarith only [e58,he])
  · exact n126 a hs hz hg hl hb e55 e0 e5 e58 e36 (by linarith only [e55,he])
  · exact n125 a hs hz hg hl hb e55 e0 e5 e58 e36 (by linarith only [e0,e5,e55,e58,he])

def n129 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e37 : a 1+a 6=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e0,e5,e58,e67,e37]
  · left; decide +kernel

def n130 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e38 : a 1+a 7=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,5,6,7,8,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e0,e5,e58,e67,e38]
  · left; decide +kernel

def n128 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,7),(4,7),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,5),(1,2,4,5),(1,2,3,6),(1,2,4,6),(1,2,5,6),(1,2,3,7),(1,2,4,7),(1,2,5,7),(1,2,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  · exact n6 a hs hz hg hl hb he e0 e5 (by linarith only [e55,e0,e5,he]) (by linarith only [e55,e0,e5,e58,he]) (by linarith only [e58,e67,he])
  · exact n125 a hs hz hg hl hb e55 e0 e5 e58 he (by linarith only [e58,e67])
  · exact n6 a hs hz hg hl hb (by linarith only [e55,e0,e5,he]) e0 e5 he (by linarith only [e58,he]) (by linarith only [e0,e5,e55,e58,e67,he])
  · exact n129 a hs hz hg hl hb e55 e0 e5 e58 e67 he
  · exact n125 a hs hz hg hl hb e55 e0 e5 e58 (by linarith only [e0,e5,e58,he]) (by linarith only [e58,e67])
  · exact n6 a hs hz hg hl hb (by linarith only [e0,e5,e58,he]) e0 e5 (by linarith only [e55,e58,he]) (by linarith only [e55,he]) (by linarith only [e0,e5,e67,he])
  · exact n130 a hs hz hg hl hb e55 e0 e5 e58 e67 he
  · exact n129 a hs hz hg hl hb e55 e0 e5 e58 e67 (by linarith only [e67,he])
  · exact n125 a hs hz hg hl hb e55 e0 e5 e58 (by linarith only [e55,e58,e67,he]) (by linarith only [e58,e67])
  · exact n6 a hs hz hg hl hb (by linarith only [e67,he]) e0 e5 (by linarith only [e55,e0,e5,e67,he]) (by linarith only [e0,e5,e55,e58,e67,he]) (by linarith only [e58,he])

def n132 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e68 : a 3+a 7=a 5+a 6) (e37 : a 1+a 6=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,8,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e0,e5,e58,e68,e37]
  · left; decide +kernel

def n131 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,6),(2,7),(4,7),(3,7),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,5),(1,2,4,5),(1,2,3,6),(1,2,4,6),(1,2,5,6),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n7 a hs hz hg hl hb he e0 e5 (by linarith only [e55,e0,e5,he]) (by linarith only [e55,e0,e5,e58,he]) (by linarith only [e0,e5,e55,e58,e68,he])
  · exact n126 a hs hz hg hl hb e55 e0 e5 e58 he (by linarith only [e55,e68])
  · exact n7 a hs hz hg hl hb (by linarith only [e55,e0,e5,he]) e0 e5 he (by linarith only [e58,he]) (by linarith only [e58,e68,he])
  · exact n132 a hs hz hg hl hb e55 e0 e5 e58 e68 he
  · exact n126 a hs hz hg hl hb e55 e0 e5 e58 (by linarith only [e0,e5,e58,he]) (by linarith only [e55,e68])
  · exact n7 a hs hz hg hl hb (by linarith only [e0,e5,e58,he]) e0 e5 (by linarith only [e55,e58,he]) (by linarith only [e55,he]) (by linarith only [e55,e68,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e58,e68,he]

def n123 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e58 : a 2+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(2,6),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,5),(1,2,4,5),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · exact n5 a hs hz hg hl hb he e0 e5 (by linarith only [e55,e0,e5,he]) (by linarith only [e0,e5,e55,e58,he])
  · exact n124 a hs hz hg hl hb e55 e0 e5 e58 he
  · exact n5 a hs hz hg hl hb (by linarith only [e55,e0,e5,he]) e0 e5 he (by linarith only [e58,he])
  · exact n128 a hs hz hg hl hb e55 e0 e5 e58 he
  · exact n131 a hs hz hg hl hb e55 e0 e5 e58 he
  · exact n128 a hs hz hg hl hb e55 e0 e5 e58 (by linarith only [e55,e0,e5,he])

def n135 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e61 : a 2+a 6=a 4+a 5) (e67 : a 3+a 7=a 4+a 6) (e17 : a 0+a 6=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,4,5,6,7,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e0,e5,e61,e67,e17]
  · left; decide +kernel

def n136 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e61 : a 2+a 6=a 4+a 5) (e67 : a 3+a 7=a 4+a 6) (e20 : a 0+a 6=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e0,e5,e61,e67,e20]
  · left; decide +kernel

def n134 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e61 : a 2+a 6=a 4+a 5) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,6),(0,3),(0,4),(0,5),(1,5),(2,3),(2,4),(2,5),(3,5),(3,6),(2,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,5,6),(0,2,3,6),(0,2,4,6),(0,2,5,6),(0,3,5,6),(0,2,3,4),(0,2,3,5),(0,2,4,5),(1,2,3,5),(1,2,4,5),(2,3,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e61,e67,he]
  · exact n135 a hs hz hg hl hb e55 e0 e5 e61 e67 he
  · exact n136 a hs hz hg hl hb e55 e0 e5 e61 e67 he
  · exact n11 a hs hz hg hl hb (by linarith only [e0,e61,he]) e0 e5 (by linarith only [e55,e5,e61,he]) (by linarith only [e0,he]) (by linarith only [e0,e5,e67])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e61,e67,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e61,e67,he]
  · exact n11 a hs hz hg hl hb (by linarith only [e55,e0,he]) e0 e5 (by linarith only [e5,he]) (by linarith only [e55,e0,e61,he]) (by linarith only [e0,e5,e67])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e61,e67,he]
  · exact n136 a hs hz hg hl hb e55 e0 e5 e61 e67 (by linarith only [e0,e61,he])
  · exact n11 a hs hz hg hl hb (by linarith only [e55,e0,e5,he]) e0 e5 he (by linarith only [e55,e0,e5,e61,he]) (by linarith only [e0,e5,e67])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e61,e67,he]

def n138 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e61 : a 2+a 6=a 4+a 5) (e68 : a 3+a 7=a 5+a 6) (e36 : a 1+a 5=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,8,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e0,e5,e61,e68,e36]
  · left; decide +kernel

def n137 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e61 : a 2+a 6=a 4+a 5) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(3,6),(2,6),(4,6),(4,7),(3,7),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n12 a hs hz hg hl hb he e0 e5 (by linarith only [e55,e0,e5,he]) (by linarith only [e61,he]) (by linarith only [e55,e68])
  · exact n138 a hs hz hg hl hb e55 e0 e5 e61 e68 he
  · exact n12 a hs hz hg hl hb (by linarith only [e55,e0,e5,he]) e0 e5 he (by linarith only [e55,e0,e5,e61,he]) (by linarith only [e55,e68])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e61,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e61,e68,he]

def n133 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e61 : a 2+a 6=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(3,5),(3,6),(3,7),(2,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,3,4),(3,4,6,7),(3,5,6,7),(2,3,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n10 a hs hz hg hl hb he e0 e5 (by linarith only [e55,e0,e5,he]) (by linarith only [e61,he])
  · exact n134 a hs hz hg hl hb e55 e0 e5 e61 he
  · exact n137 a hs hz hg hl hb e55 e0 e5 e61 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e61,he]
  · exact n134 a hs hz hg hl hb e55 e0 e5 e61 (by linarith only [e55,e0,e5,he])

def n141 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e69 : a 4+a 7=a 5+a 6) (e36 : a 1+a 5=a 2+a 3) (e52 : a 1+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,6,9,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e0,e5,e69,e36,e52]
  · left; decide +kernel

def n140 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e69 : a 4+a 7=a 5+a 6) (e36 : a 1+a 5=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,7),(1,5),(2,4),(2,6),(2,5),(3,5),(2,7),(4,5),(3,7),(4,7),(5,7),(6,7)]
    [(1,2,4,7),(1,2,6,7),(1,2,5,7),(1,3,5,7),(1,4,5,7),(1,2,4,5),(2,3,5,6),(2,4,5,6),(2,3,5,7),(2,4,5,7),(3,4,5,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e69,e36,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e69,e36,he]
  · exact n125 a hs hz hg hl hb e55 e0 e5 (by linarith only [e0,e5,e69,e36,he]) e36 (by linarith only [e55,e36,he])
  · exact n136 a hs hz hg hl hb e55 e0 e5 (by linarith only [e69,e36,he]) (by linarith only [e0,e5,e55,e69]) (by linarith only [e0,e69,he])
  · exact n141 a hs hz hg hl hb e55 e0 e5 e69 e36 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e69,e36,he]
  · exact n125 a hs hz hg hl hb e55 e0 e5 he e36 (by linarith only [e0,e5,e55,e69,he])
  · exact n136 a hs hz hg hl hb e55 e0 e5 he (by linarith only [e0,e5,e55,e69]) (by linarith only [e0,e36,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e69,e36,he]
  · exact n125 a hs hz hg hl hb e55 e0 e5 (by linarith only [e0,e5,e55,e69,he]) e36 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e5,e69,e36,he]

def n139 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,5,6),(2,4,5,6),(3,4,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · exact n14 a hs hz hg hl hb he e0 e5 (by linarith only [e55,e0,e5,he]) (by linarith only [e0,e5,e55,e69])
  · exact n140 a hs hz hg hl hb e55 e0 e5 e69 he
  · exact n14 a hs hz hg hl hb (by linarith only [e55,e0,e5,he]) e0 e5 he (by linarith only [e0,e5,e55,e69])
  · exact n128 a hs hz hg hl hb e55 e0 e5 he (by linarith only [e0,e5,e55,e69])
  · exact n134 a hs hz hg hl hb e55 e0 e5 he (by linarith only [e0,e5,e55,e69])
  · exact n128 a hs hz hg hl hb e55 e0 e5 (by linarith only [e0,e5,he]) (by linarith only [e0,e5,e55,e69])

def n122 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,3,4),(2,3,5,6),(2,4,5,6),(3,4,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n4 a hs hz hg hl hb he e0 e5 (by linarith only [e0,e5,e55,he])
  · exact n123 a hs hz hg hl hb e55 e0 e5 he
  · exact n133 a hs hz hg hl hb e55 e0 e5 he
  · exact n123 a hs hz hg hl hb e55 e0 e5 (by linarith only [e0,e5,he])
  · exact n139 a hs hz hg hl hb e55 e0 e5 he

def n145 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) (e15 : a 0+a 4=a 2+a 3) (e66 : a 3+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,8] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e0,e39,e58,e15,e66]
  · left; decide +kernel

def n146 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) (e15 : a 0+a 4=a 2+a 3) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e0,e39,e58,e15,e67]
  · left; decide +kernel

def n147 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) (e15 : a 0+a 4=a 2+a 3) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,7,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e0,e39,e58,e15,e68]
  · left; decide +kernel

def n144 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) (e15 : a 0+a 4=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(1,5),(2,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,3,4),(3,4,5,6),(3,4,5,7),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e58,e15,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e58,e15,he]
  · exact n145 a hs hz hg hl hb e55 e0 e39 e58 e15 he
  · exact n146 a hs hz hg hl hb e55 e0 e39 e58 e15 he
  · exact n147 a hs hz hg hl hb e55 e0 e39 e58 e15 he
  · exact n145 a hs hz hg hl hb e55 e0 e39 e58 e15 (by linarith only [e0,e39,e58,e15,he])

def n148 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(0,2,3,4),(1,2,3,4),(3,4,5,6),(3,4,5,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · exact n6 a hs hz hg hl hb (by linarith only [e55,e0,e39,he]) e0 he e39 (by linarith only [e39,e58]) (by linarith only [e39,e58,e69])
  · exact n145 a hs hz hg hl hb e55 e0 e39 e58 he (by linarith only [e0,e39,e58,e69,he])
  · exact n6 a hs hz hg hl hb he e0 (by linarith only [e55,e0,e39,he]) e39 (by linarith only [e39,e58]) (by linarith only [e39,e58,e69])
  · exact n6 a hs hz hg hl hb (by linarith only [e55,e39,e58,he]) e0 (by linarith only [e0,e58,he]) e39 (by linarith only [e39,e58]) (by linarith only [e39,e58,e69])
  · exact n145 a hs hz hg hl hb e55 e0 e39 e58 (by linarith only [e0,e39,e58,e69,he]) he
  · exact n6 a hs hz hg hl hb (by linarith only [e39,e69,he]) e0 (by linarith only [e55,e0,e69,he]) e39 (by linarith only [e39,e58]) (by linarith only [e39,e58,e69])

def n143 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e58 : a 2+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,3,4),(0,2,3,4),(1,2,3,4),(3,4,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n5 a hs hz hg hl hb (by linarith only [e55,e0,e39,he]) e0 he e39 (by linarith only [e39,e58])
  · exact n144 a hs hz hg hl hb e55 e0 e39 e58 he
  · exact n5 a hs hz hg hl hb he e0 (by linarith only [e55,e0,e39,he]) e39 (by linarith only [e39,e58])
  · exact n5 a hs hz hg hl hb (by linarith only [e39,e55,e58,he]) e0 (by linarith only [e0,e58,he]) e39 (by linarith only [e39,e58])
  · exact n148 a hs hz hg hl hb e55 e0 e39 e58 he

def n150 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e46 : a 1+a 6=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,7),(2,3),(1,5),(1,6),(2,6),(3,6),(2,7),(3,7),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,7),(1,2,6,7),(1,3,6,7),(1,5,6,7),(1,2,3,5),(1,2,3,6),(2,3,6,7),(2,5,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he
  · exact n6 a hs hz hg hl hb he e0 (by linarith only [e55,e0,e39,he]) e39 e46 (by linarith only [e39,e67,e46,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e67,e46,he]
  · exact n6 a hs hz hg hl hb (by linarith only [e67,he]) e0 (by linarith only [e55,e0,e39,e67,he]) e39 e46 (by linarith only [e39,e46,he])
  · exact n146 a hs hz hg hl hb e55 e0 e39 (by linarith only [e39,e46]) (by linarith only [e0,e67,he]) e67
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e67,e46,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e67,e46,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e67,e46,he]
  · exact n6 a hs hz hg hl hb (by linarith only [e55,e39,e67,he]) e0 (by linarith only [e0,e67,he]) e39 e46 (by linarith only [e55,e46,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e67,e46,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e67,e46,he]
  · exact n6 a hs hz hg hl hb (by linarith only [e39,e67,he]) e0 (by linarith only [e55,e0,e67,he]) e39 e46 (by linarith only [e46,he])

def n149 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(2,3),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,6),(1,2,5,6),(1,2,3,5),(2,3,6,7),(2,5,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n14 a hs hz hg hl hb he e0 (by linarith only [e55,e0,e39,he]) e39 e67
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e67,he]
  · exact n150 a hs hz hg hl hb e55 e0 e39 e67 (by linarith only [e55,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e67,he]
  · exact n14 a hs hz hg hl hb (by linarith only [e39,e55,e67,he]) e0 (by linarith only [e0,e67,he]) e39 e67
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e67,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e67,he]
  · exact n14 a hs hz hg hl hb (by linarith only [e39,e67,he]) e0 (by linarith only [e0,e55,e67,he]) e39 e67

def n152 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) (e46 : a 1+a 6=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,7),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,3,7),(0,1,4,7),(0,2,3,7),(0,2,4,7),(0,2,5,7),(0,3,5,7),(0,3,6,7),(0,4,5,7),(0,4,6,7),(0,5,6,7),(1,2,3,4),(3,4,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,e46,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,e46,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,e46,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,e46,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,e46,he]
  · exact n7 a hs hz hg hl hb (by linarith only [e0,e39,e46,e55,e68,he]) e0 (by linarith only [e68,e46,he]) e39 e46 (by linarith only [e68,e46])
  · exact n147 a hs hz hg hl hb e55 e0 e39 (by linarith only [e39,e46]) (by linarith only [e55,e68,he]) e68
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,e46,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,e46,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,e46,he]
  · exact n7 a hs hz hg hl hb he e0 (by linarith only [e55,e0,e39,he]) e39 e46 (by linarith only [e68,e46])
  · exact n7 a hs hz hg hl hb (by linarith only [e55,e46,he]) e0 (by linarith only [e0,e39,e46,he]) e39 e46 (by linarith only [e68,e46])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,e46,he]

def n151 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(1,7),(2,3),(1,5),(2,6),(2,5),(3,6),(2,7),(4,7),(3,7),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,6),(1,2,5,6),(1,2,3,7),(1,2,6,7),(1,2,5,7),(1,3,6,7),(1,2,3,5),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he
  · exact n17 a hs hz hg hl hb he e0 (by linarith only [e55,e0,e39,he]) e39 e68
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,he]
  · exact n152 a hs hz hg hl hb e55 e0 e39 e68 (by linarith only [e55,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,he]
  · exact n17 a hs hz hg hl hb (by linarith only [e55,e68,he]) e0 (by linarith only [e0,e39,e68,he]) e39 e68
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e68,he]

def n155 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e69 : a 4+a 7=a 5+a 6) (e48 : a 1+a 6=a 3+a 5) (e15 : a 0+a 4=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,6,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e0,e39,e69,e48,e15]
  · left; decide +kernel

def n154 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e69 : a 4+a 7=a 5+a 6) (e48 : a 1+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(0,2,3,4),(1,2,3,4),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n11 a hs hz hg hl hb (by linarith only [e55,e0,e39,he]) e0 he e39 e48 (by linarith only [e55,e69])
  · exact n155 a hs hz hg hl hb e55 e0 e39 e69 e48 he
  · exact n11 a hs hz hg hl hb he e0 (by linarith only [e55,e0,e39,he]) e39 e48 (by linarith only [e55,e69])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e69,e48,he]
  · exact n11 a hs hz hg hl hb (by linarith only [e39,e69,he]) e0 (by linarith only [e55,e0,e69,he]) e39 e48 (by linarith only [e55,e69])

def n153 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(2,3),(1,5),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,6),(1,2,5,6),(1,3,5,6),(1,2,3,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n14 a hs hz hg hl hb he e0 (by linarith only [e55,e0,e39,he]) e39 (by linarith only [e39,e69,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e69,he]
  · exact n148 a hs hz hg hl hb e55 e0 e39 (by linarith only [e55,e39,he]) e69
  · exact n154 a hs hz hg hl hb e55 e0 e39 e69 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e39,e69,he]
  · exact n148 a hs hz hg hl hb e55 e0 e39 he e69
  · exact n14 a hs hz hg hl hb (by linarith only [e39,e69,he]) e0 (by linarith only [e0,e55,e69,he]) e39 he

def n142 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,3,4),(2,3,5,6),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n4 a hs hz hg hl hb he e0 (by linarith only [e0,e39,e55,he]) e39
  · exact n143 a hs hz hg hl hb e55 e0 e39 he
  · exact n149 a hs hz hg hl hb e55 e0 e39 he
  · exact n151 a hs hz hg hl hb e55 e0 e39 he
  · exact n153 a hs hz hg hl hb e55 e0 e39 he

def n158 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(2,3),(1,5),(2,6),(2,7),(2,5),(3,6),(3,7),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,6),(1,2,5,6),(1,2,3,5),(2,3,6,7),(2,5,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n6 a hs hz hg hl hb he e0 (by linarith only [e55,e0,e39,he]) e39 (by linarith only [e55,e65,he]) (by linarith only [e39,e55,e65,e67,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e65,e39,e67,he]
  · exact n6 a hs hz hg hl hb (by linarith only [e65,he]) e0 (by linarith only [e55,e0,e65,e39,he]) e39 (by linarith only [e55,he]) (by linarith only [e39,e55,e65,e67,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e65,e39,e67,he]
  · exact n6 a hs hz hg hl hb (by linarith only [e55,e39,e67,he]) e0 (by linarith only [e0,e67,he]) e39 (by linarith only [e65,e39,e67,he]) (by linarith only [e39,e55,e65,e67,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e65,e39,e67,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e65,e39,e67,he]
  · exact n6 a hs hz hg hl hb (by linarith only [e39,e67,he]) e0 (by linarith only [e55,e0,e67,he]) e39 (by linarith only [e39,e55,e65,e67,he]) (by linarith only [e39,e55,e65,e67,he])

def n159 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(1,7),(2,3),(1,5),(2,6),(2,5),(3,6),(2,7),(4,7),(3,7),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,6),(1,2,5,6),(1,2,3,7),(1,2,6,7),(1,2,5,7),(1,3,6,7),(1,2,3,5),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he
  · exact n7 a hs hz hg hl hb he e0 (by linarith only [e55,e0,e39,he]) e39 (by linarith only [e55,e65,he]) (by linarith only [e55,e65,e68,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e65,e39,e68,he]
  · exact n7 a hs hz hg hl hb (by linarith only [e65,he]) e0 (by linarith only [e55,e0,e65,e39,he]) e39 (by linarith only [e55,he]) (by linarith only [e55,e68,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e65,e39,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e65,e39,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e65,e39,e68,he]
  · exact n7 a hs hz hg hl hb (by linarith only [e55,e68,he]) e0 (by linarith only [e0,e39,e68,he]) e39 (by linarith only [e65,e68,he]) (by linarith only [e65,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e65,e39,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e65,e39,e68,he]

def n160 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(2,3),(1,5),(2,6),(2,5),(3,5),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,6),(1,2,5,6),(1,3,5,6),(1,2,3,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n6 a hs hz hg hl hb he e0 (by linarith only [e55,e0,e39,he]) e39 (by linarith only [e55,e65,he]) (by linarith only [e55,e65,e69,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e65,e39,e69,he]
  · exact n6 a hs hz hg hl hb (by linarith only [e65,he]) e0 (by linarith only [e55,e0,e65,e39,he]) e39 (by linarith only [e55,he]) (by linarith only [e55,e69,he])
  · exact n155 a hs hz hg hl hb e55 e0 e39 e69 he (by linarith only [e0,e65,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e65,e39,e69,he]
  · exact n6 a hs hz hg hl hb (by linarith only [e55,e65,e39,he]) e0 (by linarith only [e0,e65,he]) e39 (by linarith only [e39,he]) (by linarith only [e39,e69,he])
  · exact n6 a hs hz hg hl hb (by linarith only [e39,e69,he]) e0 (by linarith only [e55,e0,e69,he]) e39 (by linarith only [e39,e55,e65,e69,he]) (by linarith only [e39,e55,e65,e69,he])

def n157 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e65 : a 3+a 6=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,6),(2,5),(3,5),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,3,4),(2,3,5,6),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n5 a hs hz hg hl hb he e0 (by linarith only [e55,e0,e39,he]) e39 (by linarith only [e55,e65,he])
  · exact n5 a hs hz hg hl hb (by linarith only [e39,e55,e65,he]) e0 (by linarith only [e0,e65,he]) e39 (by linarith only [e39,he])
  · exact n158 a hs hz hg hl hb e55 e0 e65 e39 he
  · exact n159 a hs hz hg hl hb e55 e0 e65 e39 he
  · exact n160 a hs hz hg hl hb e55 e0 e65 e39 he

def n161 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e65 : a 3+a 6=a 4+a 5) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(1,5),(2,4),(2,6),(2,5),(3,5),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n128 a hs hz hg hl hb e55 e0 he (by linarith only [e0,e65,he]) (by linarith only [e55,e0,e69,he])
  · exact n160 a hs hz hg hl hb e55 e0 e65 he e69
  · exact n128 a hs hz hg hl hb e55 e0 (by linarith only [e0,e65,he]) he (by linarith only [e55,e65,e69,he])
  · exact n128 a hs hz hg hl hb e55 e0 (by linarith only [e55,e0,e69,he]) (by linarith only [e55,e65,e69,he]) he

def n156 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e65 : a 3+a 6=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(1,5),(2,4),(2,6),(2,5),(3,5),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(2,3,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n123 a hs hz hg hl hb e55 e0 he (by linarith only [e0,e65,he])
  · exact n157 a hs hz hg hl hb e55 e0 e65 he
  · exact n123 a hs hz hg hl hb e55 e0 (by linarith only [e0,e65,he]) he
  · exact n161 a hs hz hg hl hb e55 e0 e65 he

def n164 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e66 : a 3+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(1,2,4,6),(1,2,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e69,e58,e66,he]
  · exact n145 a hs hz hg hl hb e55 e0 he e58 (by linarith only [e0,e69,e58,e66,he]) e66
  · exact n40 a hs hz hg hl hb (by linarith only [e69,e66,he]) e0 e55 e58 e69 e66
  · exact n145 a hs hz hg hl hb e55 e0 (by linarith only [e55,e58,he]) e58 (by linarith only [e55,e0,e69,e66,he]) e66
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e0,e69,e58,e66,he]

def n163 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n128 a hs hz hg hl hb e55 e0 he e58 (by linarith only [e55,e0,e69,he])
  · exact n148 a hs hz hg hl hb e55 e0 he e58 e69
  · exact n128 a hs hz hg hl hb e55 e0 (by linarith only [e0,e58,he]) e58 (by linarith only [e55,e58,e69,he])
  · exact n164 a hs hz hg hl hb e55 e0 e69 e58 he
  · exact n128 a hs hz hg hl hb e55 e0 (by linarith only [e55,e0,e69,he]) e58 he

def n162 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(1,5),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n139 a hs hz hg hl hb e55 e0 he e69
  · exact n153 a hs hz hg hl hb e55 e0 he e69
  · exact n163 a hs hz hg hl hb e55 e0 e69 he
  · exact n139 a hs hz hg hl hb e55 e0 (by linarith only [e0,e55,e69,he]) e69

def n121 (e55 : a 2+a 5=a 3+a 4) (e0 : a 0+a 3=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(3,4,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n122 a hs hz hg hl hb e55 e0 he
  · exact n142 a hs hz hg hl hb e55 e0 he
  · exact n156 a hs hz hg hl hb e55 e0 he
  · exact n162 a hs hz hg hl hb e55 e0 he

def n169 (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e1 : a 0+a 4=a 1+a 2) (e36 : a 1+a 5=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h2.le
  apply terminal a ![0,2,4,5,6,7,8,9] (a 3-a 2) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e65,e58,e67,e1,e36]
  · left; decide +kernel

def n170 (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e1 : a 0+a 4=a 1+a 2) (e37 : a 1+a 6=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h2.le
  apply terminal a ![0,2,5,6,7,8,9,10] (a 3-a 2) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e65,e58,e67,e1,e37]
  · left; decide +kernel

def n168 (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(2,7),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,3,4),(1,2,3,5),(1,2,4,5),(1,2,3,6),(1,2,4,6),(1,2,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e65,e58,e67,e1,he]
  · exact n60 a hs hz hg hl hb he e55 (by linarith only [e55,e65,e58,he]) e58 e1 (by linarith only [e58,e67])
  · exact n169 a hs hz hg hl hb e55 e65 e58 e67 e1 he
  · exact n60 a hs hz hg hl hb (by linarith only [e55,e65,e58,he]) e55 he e58 e1 (by linarith only [e58,e67])
  · exact n170 a hs hz hg hl hb e55 e65 e58 e67 e1 he
  · exact n169 a hs hz hg hl hb e55 e65 e58 e67 e1 (by linarith only [e65,he])
  · exact n60 a hs hz hg hl hb (by linarith only [e65,he]) e55 (by linarith only [e55,e58,he]) e58 e1 (by linarith only [e58,e67])

def n172 (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e40 : a 1+a 6=a 2+a 4) (e2 : a 0+a 5=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h2.le
  apply terminal a ![0,3,5,6,7,8,9,10] (a 3-a 2) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e65,e58,e67,e40,e2]
  · left; decide +kernel

def n171 (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e40 : a 1+a 6=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,6),(2,7),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,1,2,5),(0,1,3,5),(0,1,4,5),(1,2,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n125 a hs hz hg hl hb e55 he (by linarith only [e65,e58,he]) e58 (by linarith only [e65,e40]) (by linarith only [e58,e67])
  · exact n169 a hs hz hg hl hb e55 e65 e58 e67 he (by linarith only [e65,e40])
  · exact n125 a hs hz hg hl hb e55 (by linarith only [e65,e58,he]) he e58 (by linarith only [e65,e40]) (by linarith only [e58,e67])
  · exact n172 a hs hz hg hl hb e55 e65 e58 e67 e40 he
  · exact n169 a hs hz hg hl hb e55 e65 e58 e67 (by linarith only [e55,he]) (by linarith only [e65,e40])
  · exact n125 a hs hz hg hl hb e55 (by linarith only [e55,he]) (by linarith only [e55,e65,e58,he]) e58 (by linarith only [e65,e40]) (by linarith only [e58,e67])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e65,e58,e67,e40,he]

def n167 (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(2,7),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(1,2,4,5),(1,2,4,6),(1,2,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · exact n128 a hs hz hg hl hb e55 he (by linarith only [e65,e58,he]) e58 e67
  · exact n168 a hs hz hg hl hb e55 e65 e58 e67 he
  · exact n128 a hs hz hg hl hb e55 (by linarith only [e65,e58,he]) he e58 e67
  · exact n63 a hs hz hg hl hb (by linarith only [e55,e65,e58,he]) e55 he e58 e67
  · exact n171 a hs hz hg hl hb e55 e65 e58 e67 he
  · exact n63 a hs hz hg hl hb (by linarith only [e65,he]) e55 (by linarith only [e55,e58,he]) e58 e67

def n175 (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e68 : a 3+a 7=a 5+a 6) (e40 : a 1+a 6=a 2+a 4) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h2.le
  apply terminal a ![0,2,4,5,6,7,8,10] (a 3-a 2) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e65,e58,e68,e40,e1]
  · left; decide +kernel

def n174 (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e68 : a 3+a 7=a 5+a 6) (e40 : a 1+a 6=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(1,6),(2,5),(2,6),(3,6),(2,7),(4,7),(3,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(1,2,5,6),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n126 a hs hz hg hl hb e55 he (by linarith only [e65,e58,he]) e58 (by linarith only [e65,e40]) (by linarith only [e55,e68])
  · exact n175 a hs hz hg hl hb e55 e65 e58 e68 e40 he
  · exact n126 a hs hz hg hl hb e55 (by linarith only [e65,e58,he]) he e58 (by linarith only [e65,e40]) (by linarith only [e55,e68])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e65,e58,e68,e40,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e65,e58,e68,e40,he]

def n173 (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(3,6),(2,7),(4,7),(3,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(1,2,4,6),(1,2,5,6),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n131 a hs hz hg hl hb e55 he (by linarith only [e65,e58,he]) e58 e68
  · exact n66 a hs hz hg hl hb (by linarith only [e55,e65,e58,he]) e55 he e58 e68
  · exact n174 a hs hz hg hl hb e55 e65 e58 e68 he
  · exact n66 a hs hz hg hl hb (by linarith only [e65,he]) e55 (by linarith only [e55,e58,he]) e58 e68
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e65,e58,e68,he]

def n166 (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e58 : a 2+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(2,6),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n123 a hs hz hg hl hb e55 he (by linarith only [e65,e58,he]) e58
  · exact n58 a hs hz hg hl hb (by linarith only [e55,e58,e65,he]) e55 he e58
  · exact n167 a hs hz hg hl hb e55 e65 e58 he
  · exact n173 a hs hz hg hl hb e55 e65 e58 he
  · exact n167 a hs hz hg hl hb e55 e65 e58 (by linarith only [e55,e58,e65,he])

def n177 (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e69 : a 4+a 7=a 5+a 6) (e39 : a 1+a 5=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,4),(2,6),(2,5),(3,5),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,3,4),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n160 a hs hz hg hl hb e55 he e65 e39 e69
  · exact n63 a hs hz hg hl hb he e55 e39 (by linarith only [e55,e65,e39,he]) (by linarith only [e69,e39,he])
  · exact n63 a hs hz hg hl hb (by linarith only [e55,e65,e39,he]) e55 e39 he (by linarith only [e55,e65,e69,he])
  · exact n63 a hs hz hg hl hb (by linarith only [e69,e39,he]) e55 e39 (by linarith only [e55,e65,e69,he]) he

def n176 (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,4),(2,6),(2,5),(3,5),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n161 a hs hz hg hl hb e55 he e65 e69
  · exact n177 a hs hz hg hl hb e55 e65 e69 he
  · exact n167 a hs hz hg hl hb e55 e65 he (by linarith only [e55,e65,e69,he])
  · exact n167 a hs hz hg hl hb e55 e65 (by linarith only [e55,e65,e69,he]) he

def n165 (e55 : a 2+a 5=a 3+a 4) (e65 : a 3+a 6=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(1,2,3,4),(2,3,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n156 a hs hz hg hl hb e55 he e65
  · exact n77 a hs hz hg hl hb he e55 e65
  · exact n166 a hs hz hg hl hb e55 e65 he
  · exact n176 a hs hz hg hl hb e55 e65 he

def n182 (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e39 : a 1+a 5=a 2+a 4) (e66 : a 3+a 7=a 4+a 5) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,3,4,5,7,8,9,10] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e69,e58,e39,e66,e1]
  · left; decide +kernel

def n183 (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e39 : a 1+a 5=a 2+a 4) (e66 : a 3+a 7=a 4+a 5) (e5 : a 0+a 4=a 1+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,4,6,7,8,9] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e69,e58,e39,e66,e5]
  · left; decide +kernel

def n181 (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e39 : a 1+a 5=a 2+a 4) (e66 : a 3+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,2,3,4),(1,2,3,4),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · exact n145 a hs hz hg hl hb e55 he e39 e58 (by linarith only [e69,e58,e39,e66,he]) e66
  · exact n182 a hs hz hg hl hb e55 e69 e58 e39 e66 he
  · exact n183 a hs hz hg hl hb e55 e69 e58 e39 e66 he
  · exact n145 a hs hz hg hl hb e55 (by linarith only [e69,e58,e39,e66,he]) e39 e58 he e66
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e69,e58,e39,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e69,e58,e39,e66,he]

def n180 (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e39 : a 1+a 5=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,3,4),(3,4,5,6),(3,4,5,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n148 a hs hz hg hl hb e55 he e39 e58 e69
  · exact n63 a hs hz hg hl hb he e55 e39 e58 (by linarith only [e69,e39,he])
  · exact n63 a hs hz hg hl hb (by linarith only [e55,e58,e39,he]) e55 e39 e58 (by linarith only [e55,e58,e69,he])
  · exact n181 a hs hz hg hl hb e55 e69 e58 e39 he
  · exact n63 a hs hz hg hl hb (by linarith only [e69,e39,he]) e55 e39 e58 he

def n184 (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) (e66 : a 3+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(1,2,4,6),(1,2,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n164 a hs hz hg hl hb e55 he e69 e58 e66
  · exact n181 a hs hz hg hl hb e55 e69 e58 he e66
  · exact n83 a hs hz hg hl hb (by linarith only [e69,e66,he]) e55 e69 e58 e66
  · exact n181 a hs hz hg hl hb e55 e69 e58 (by linarith only [e55,e58,he]) e66
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e69,e58,e66,he]

def n179 (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n163 a hs hz hg hl hb e55 he e69 e58
  · exact n180 a hs hz hg hl hb e55 e69 e58 he
  · exact n167 a hs hz hg hl hb e55 he e58 (by linarith only [e55,e58,e69,he])
  · exact n184 a hs hz hg hl hb e55 e69 e58 he
  · exact n167 a hs hz hg hl hb e55 (by linarith only [e55,e58,e69,he]) e58 he

def n188 (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) (e67 : a 3+a 7=a 4+a 6) (e61 : a 2+a 6=a 4+a 5) (e1 : a 0+a 4=a 1+a 2) (e36 : a 1+a 5=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h2.le
  apply terminal a ![0,2,4,5,6,7,9,10] (a 3-a 2) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e55,e69,e67,e61,e1,e36]
  · left; decide +kernel

def n187 (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) (e67 : a 3+a 7=a 4+a 6) (e61 : a 2+a 6=a 4+a 5) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(3,6),(2,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e69,e67,e61,e1,he]
  · exact n70 a hs hz hg hl hb he e55 (by linarith only [e69,e67,he]) e67 e1 (by linarith only [e61,he])
  · exact n188 a hs hz hg hl hb e55 e69 e67 e61 e1 he
  · exact n70 a hs hz hg hl hb (by linarith only [e69,e67,he]) e55 he e67 e1 (by linarith only [e69,e67,e61,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e69,e67,e61,e1,he]

def n186 (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) (e67 : a 3+a 7=a 4+a 6) (e61 : a 2+a 6=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5),(3,6),(2,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(1,2,4,5),(2,3,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n134 a hs hz hg hl hb e55 he (by linarith only [e55,e67,e69,he]) e61 e67
  · exact n187 a hs hz hg hl hb e55 e69 e67 e61 he
  · exact n134 a hs hz hg hl hb e55 (by linarith only [e55,e67,e69,he]) he e61 e67
  · exact n72 a hs hz hg hl hb (by linarith only [e69,e67,he]) e55 he e67 e61
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e55,e69,e67,e61,he]

def n185 (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,3,4),(2,3,5,6),(2,4,5,6),(3,4,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n139 a hs hz hg hl hb e55 he (by linarith only [e55,e67,e69,he]) e69
  · exact n68 a hs hz hg hl hb he e55 (by linarith only [e69,e67,he]) e67
  · exact n167 a hs hz hg hl hb e55 (by linarith only [e55,e67,e69,he]) he e67
  · exact n186 a hs hz hg hl hb e55 e69 e67 he
  · exact n167 a hs hz hg hl hb e55 he (by linarith only [e55,e67,e69,he]) e67

def n178 (e55 : a 2+a 5=a 3+a 4) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,3,4),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n162 a hs hz hg hl hb e55 he e69
  · exact n81 a hs hz hg hl hb he e55 e69
  · exact n179 a hs hz hg hl hb e55 e69 he
  · exact n185 a hs hz hg hl hb e55 e69 he

def n120 (e55 : a 2+a 5=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(1,2,3,4),(3,4,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n121 a hs hz hg hl hb e55 he
  · exact n56 a hs hz hg hl hb he e55
  · exact n165 a hs hz hg hl hb e55 he
  · exact n178 a hs hz hg hl hb e55 he

def n194 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e67 : a 3+a 7=a 4+a 6) (e43 : a 1+a 7=a 2+a 5) (e46 : a 1+a 6=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,7,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e65,e0,e5,e67,e43,e46]
  · left; decide +kernel

def n193 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e67 : a 3+a 7=a 4+a 6) (e43 : a 1+a 7=a 2+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(2,3),(2,4),(2,5),(3,4),(2,6),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,6),(1,2,4,6),(1,2,5,6),(1,3,4,6),(2,3,4,5),(2,3,4,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e67,e43,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e67,e43,he]
  · exact n125 a hs hz hg hl hb (by linarith only [e0,e5,e67,e43,he]) e0 e5 (by linarith only [e0,e5,e65]) (by linarith only [e65,he]) (by linarith only [e0,e5,e65,e67])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e67,e43,he]
  · exact n194 a hs hz hg hl hb e65 e0 e5 e67 e43 he
  · exact n125 a hs hz hg hl hb he e0 e5 (by linarith only [e0,e5,e65]) (by linarith only [e0,e43,e5,e65,e67,he]) (by linarith only [e0,e5,e65,e67])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e67,e43,he]
  · exact n125 a hs hz hg hl hb (by linarith only [e0,e5,e67,he]) e0 e5 (by linarith only [e0,e5,e65]) (by linarith only [e65,e43,he]) (by linarith only [e0,e5,e65,e67])

def n192 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,5),(0,3),(0,4),(1,4),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(3,7),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,4,5),(1,2,5,6),(1,2,5,7),(1,2,6,7),(1,5,6,7),(2,5,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n128 a hs hz hg hl hb (by linarith only [e0,he]) e0 e5 (by linarith only [e0,e5,e65]) e67
  · exact n25 a hs hz hg hl hb (by linarith only [e65,he]) e0 e5 (by linarith only [e0,e5,e65]) e67
  · exact n193 a hs hz hg hl hb e65 e0 e5 e67 he
  · exact n25 a hs hz hg hl hb (by linarith only [e67,he]) e0 e5 (by linarith only [e0,e5,e65]) e67
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e67,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e67,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e67,he]
  · exact n128 a hs hz hg hl hb (by linarith only [e0,e5,e67,he]) e0 e5 (by linarith only [e0,e5,e65]) e67

def n195 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(2,7),(3,4),(2,6),(3,6),(4,6),(4,7),(3,7),(5,7),(6,7)]
    [(1,2,3,4),(2,3,4,5),(2,3,4,7),(2,3,6,7),(2,4,6,7),(2,3,4,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n27 a hs hz hg hl hb he e0 e5 (by linarith only [e0,e5,e65]) e68
  · exact n131 a hs hz hg hl hb he e0 e5 (by linarith only [e0,e5,e65]) e68
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e68,he]
  · exact n131 a hs hz hg hl hb (by linarith only [e68,he]) e0 e5 (by linarith only [e0,e5,e65]) e68
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e68,he]

def n198 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e69 : a 4+a 7=a 5+a 6) (e63 : a 2+a 7=a 4+a 6) (e16 : a 0+a 5=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,4,5,7,8,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e65,e0,e5,e69,e63,e16]
  · left; decide +kernel

def n197 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e69 : a 4+a 7=a 5+a 6) (e63 : a 2+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,5),(0,3),(0,4),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,4,5),(0,2,3,5),(0,2,4,5),(0,3,4,5),(0,2,3,4),(1,2,3,4),(2,3,4,5),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e69,e63,he]
  · exact n198 a hs hz hg hl hb e65 e0 e5 e69 e63 he
  · exact n22 a hs hz hg hl hb (by linarith only [e0,e69,e63,he]) e0 e5 (by linarith only [e0,e5,e65]) (by linarith only [e0,he]) e63
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e69,e63,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e69,e63,he]
  · exact n22 a hs hz hg hl hb he e0 e5 (by linarith only [e0,e5,e65]) (by linarith only [e69,e63,he]) e63
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e69,e63,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e69,e63,he]

def n196 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(2,7),(3,4),(2,6),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(1,2,3,4),(2,3,4,5),(2,3,4,7),(2,3,6,7),(2,4,6,7),(2,3,4,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · exact n28 a hs hz hg hl hb he e0 e5 (by linarith only [e0,e5,e65]) e69
  · exact n128 a hs hz hg hl hb he e0 e5 (by linarith only [e0,e5,e65]) (by linarith only [e0,e5,e69,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e69,he]
  · exact n128 a hs hz hg hl hb (by linarith only [e69,he]) e0 e5 (by linarith only [e0,e5,e65]) (by linarith only [e0,e5,he])
  · exact n197 a hs hz hg hl hb e65 e0 e5 e69 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e5,e69,he]
  · exact n128 a hs hz hg hl hb (by linarith only [e0,e5,e69,he]) e0 e5 (by linarith only [e0,e5,e65]) he

def n191 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,3,4),(2,3,4,5),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n19 a hs hz hg hl hb he e0 e5 (by linarith only [e0,e5,e65])
  · exact n123 a hs hz hg hl hb he e0 e5 (by linarith only [e0,e5,e65])
  · exact n192 a hs hz hg hl hb e65 e0 e5 he
  · exact n195 a hs hz hg hl hb e65 e0 e5 he
  · exact n196 a hs hz hg hl hb e65 e0 e5 he

def n201 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) (e62 : a 2+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,7),(0,5),(1,5),(2,5),(1,6),(2,6),(2,7),(3,7),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,5,7),(1,2,6,7),(1,5,6,7),(0,1,4,5),(1,2,5,6),(2,5,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n194 a hs hz hg hl hb e65 e0 (by linarith only [e0,e62,e65,e67]) e67 he (by linarith only [e39,e67,e62])
  · exact n6 a hs hz hg hl hb (by linarith only [e67,he]) e0 (by linarith only [e0,e62,e65,e67]) e39 (by linarith only [e39,e67,e62]) (by linarith only [e67,e62,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e67,e62,he]
  · exact n6 a hs hz hg hl hb (by linarith only [e0,e39,e62,e65,e67,he]) e0 (by linarith only [e0,e62,e65,e67]) e39 (by linarith only [e39,e67,e62]) (by linarith only [e0,e39,e62,e65,e67,he])
  · exact n6 a hs hz hg hl hb (by linarith only [e65,he]) e0 (by linarith only [e0,e62,e65,e67]) e39 (by linarith only [e39,e67,e62]) (by linarith only [e65,e62,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e67,e62,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e67,e62,he]
  · exact n6 a hs hz hg hl hb (by linarith only [e39,e67,he]) e0 (by linarith only [e0,e62,e65,e67]) e39 (by linarith only [e39,e67,e62]) (by linarith only [e39,e67,e62,he])

def n200 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(2,3),(1,5),(2,5),(2,6),(2,7),(3,6),(3,7),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,6),(1,2,5,6),(1,2,3,5),(2,3,6,7),(2,5,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · exact n44 a hs hz hg hl hb he e0 e65 e39 e67
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e67,he]
  · exact n44 a hs hz hg hl hb (by linarith only [e65,he]) e0 e65 e39 e67
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e67,he]
  · exact n201 a hs hz hg hl hb e65 e0 e39 e67 (by linarith only [e65,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e67,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e67,he]
  · exact n44 a hs hz hg hl hb (by linarith only [e39,e67,he]) e0 e65 e39 e67

def n203 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) (e52 : a 1+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(2,7),(1,6),(2,6),(3,6),(4,6),(4,7),(3,7),(5,7),(6,7)]
    [(0,1,4,5),(2,3,6,7),(2,4,6,7),(1,2,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n7 a hs hz hg hl hb (by linarith only [e65,e0,e68,e52,he]) e0 (by linarith only [e0,e39,e52,e65,e68]) e39 (by linarith only [e68,e52]) e52
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e68,e52,he]
  · exact n7 a hs hz hg hl hb (by linarith only [e65,e52,he]) e0 (by linarith only [e0,e39,e52,e65,e68]) e39 (by linarith only [e68,e52]) e52
  · exact n7 a hs hz hg hl hb (by linarith only [e65,he]) e0 (by linarith only [e0,e39,e52,e65,e68]) e39 (by linarith only [e68,e52]) e52
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e68,e52,he]

def n202 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e68 : a 3+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(1,7),(2,3),(1,5),(2,5),(2,6),(3,6),(4,6),(4,7),(3,7),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,6),(1,2,5,6),(1,2,3,7),(1,2,5,7),(1,2,6,7),(1,3,6,7),(1,4,6,7),(1,2,3,5),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he | he | he
  · exact n46 a hs hz hg hl hb he e0 e65 e39 e68
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e68,he]
  · exact n46 a hs hz hg hl hb (by linarith only [e65,he]) e0 e65 e39 e68
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e68,he]
  · exact n203 a hs hz hg hl hb e65 e0 e39 e68 (by linarith only [e65,he])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e68,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e68,he]

def n205 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e69 : a 4+a 7=a 5+a 6) (e56 : a 2+a 6=a 3+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(0,5),(1,6),(2,3),(1,5),(2,5),(2,6),(2,7),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(0,2,3,4),(0,2,3,5),(1,2,3,6),(1,2,5,6),(1,2,3,5),(2,3,6,7),(2,4,6,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e69,e56,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e69,e56,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e69,e56,he]
  · exact n45 a hs hz hg hl hb (by linarith only [e65,he]) e0 e65 e39 (by linarith only [e39,e65,e69,he]) (by linarith only [e65,e0,e56])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e69,e56,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e69,e56,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e39,e69,e56,he]
  · exact n45 a hs hz hg hl hb (by linarith only [e39,e69,he]) e0 e65 e39 he (by linarith only [e65,e0,e56])

def n206 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e69 : a 4+a 7=a 5+a 6) (e58 : a 2+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(1,5),(2,5),(2,7),(1,6),(2,6),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,4,5),(2,3,6,7),(2,4,6,7),(1,2,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n6 a hs hz hg hl hb (by linarith only [e65,e0,e39,e58,he]) e0 (by linarith only [e65,e0,e58]) e39 (by linarith only [e39,e58]) (by linarith only [e39,e69,e58])
  · exact n6 a hs hz hg hl hb (by linarith only [e39,e58,e65,e69,he]) e0 (by linarith only [e65,e0,e58]) e39 (by linarith only [e39,e58]) (by linarith only [e39,e69,e58])
  · exact n198 a hs hz hg hl hb e65 e0 (by linarith only [e65,e0,e58]) e69 he (by linarith only [e65,e0,e39,e58])
  · exact n6 a hs hz hg hl hb (by linarith only [e65,he]) e0 (by linarith only [e65,e0,e58]) e39 (by linarith only [e39,e58]) (by linarith only [e39,e69,e58])
  · exact n6 a hs hz hg hl hb (by linarith only [e39,e69,he]) e0 (by linarith only [e65,e0,e58]) e39 (by linarith only [e39,e58]) (by linarith only [e39,e69,e58])

def n204 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(1,2,3,4),(2,3,4,5),(2,3,4,6),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n44 a hs hz hg hl hb he e0 e65 e39 (by linarith only [e39,e69,he])
  · exact n160 a hs hz hg hl hb he e0 e65 e39 e69
  · exact n205 a hs hz hg hl hb e65 e0 e39 e69 he
  · exact n206 a hs hz hg hl hb e65 e0 e39 e69 he
  · exact n44 a hs hz hg hl hb (by linarith only [e39,e69,he]) e0 e65 e39 he

def n199 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,7),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,3,4),(2,3,4,5),(3,4,6,7),(3,5,6,7),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n43 a hs hz hg hl hb he e0 e65 e39
  · exact n157 a hs hz hg hl hb he e0 e65 e39
  · exact n200 a hs hz hg hl hb e65 e0 e39 he
  · exact n202 a hs hz hg hl hb e65 e0 e39 he
  · exact n204 a hs hz hg hl hb e65 e0 e39 he

def n210 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) (e67 : a 3+a 7=a 4+a 6) (e59 : a 2+a 7=a 3+a 5) (e36 : a 1+a 5=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h3.le
  apply terminal a ![0,2,4,6,7,8,9,10] (a 4-a 3) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e65,e0,e69,e67,e59,e36]
  · left; decide +kernel

def n209 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) (e67 : a 3+a 7=a 4+a 6) (e59 : a 2+a 7=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(2,6),(2,7),(3,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(0,2,3,4),(1,2,3,4),(1,2,3,5),(1,2,4,5),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e69,e67,e59,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e69,e67,e59,he]
  · exact n45 a hs hz hg hl hb he e0 e65 (by linarith only [e69,e67,he]) e67 (by linarith only [e65,e0,e69,e59])
  · exact n210 a hs hz hg hl hb e65 e0 e69 e67 e59 he
  · exact n45 a hs hz hg hl hb (by linarith only [e69,e67,he]) e0 e65 he e67 (by linarith only [e65,e0,e69,e59])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e0,e69,e67,e59,he]

def n208 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(1,5),(2,4),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(2,3,5,6),(2,3,5,7),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n128 a hs hz hg hl hb (by linarith only [e0,e69,e67,he]) e0 he (by linarith only [e65,e0,he]) e67
  · exact n44 a hs hz hg hl hb (by linarith only [e69,e67,he]) e0 e65 he e67
  · exact n128 a hs hz hg hl hb (by linarith only [e65,e67,e69,he]) e0 (by linarith only [e65,e0,he]) he e67
  · exact n209 a hs hz hg hl hb e65 e0 e69 e67 he
  · exact n128 a hs hz hg hl hb (by linarith only [e69,he]) e0 (by linarith only [e0,e67,he]) (by linarith only [e65,e67,he]) e67

def n207 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(1,5),(2,4),(2,5),(2,6),(3,5),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n196 a hs hz hg hl hb e65 e0 he e69
  · exact n204 a hs hz hg hl hb e65 e0 he e69
  · exact n196 a hs hz hg hl hb e65 e0 (by linarith only [e65,e0,he]) e69
  · exact n208 a hs hz hg hl hb e65 e0 e69 he

def n190 (e65 : a 3+a 6=a 4+a 5) (e0 : a 0+a 3=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(1,5),(2,4),(2,5),(2,6),(3,5),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(2,3,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n191 a hs hz hg hl hb e65 e0 he
  · exact n199 a hs hz hg hl hb e65 e0 he
  · exact n191 a hs hz hg hl hb e65 e0 (by linarith only [e0,e65,he])
  · exact n207 a hs hz hg hl hb e65 e0 he

def n215 (e65 : a 3+a 6=a 4+a 5) (e69 : a 4+a 7=a 5+a 6) (e67 : a 3+a 7=a 4+a 6) (e59 : a 2+a 7=a 3+a 5) (e40 : a 1+a 6=a 2+a 4) (e1 : a 0+a 4=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h3.le
  apply terminal a ![0,3,5,7,8,9,10,11] (a 4-a 3) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e65,e69,e67,e59,e40,e1]
  · right; exact pair_bound ![0,3,5,7,8,9,10,11] [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,5),(1,6),(1,7),(2,6),(2,7),(3,6),(3,7),(4,7),(5,7),(6,7)] (by decide +kernel) (by decide +kernel)

def n216 (e65 : a 3+a 6=a 4+a 5) (e69 : a 4+a 7=a 5+a 6) (e67 : a 3+a 7=a 4+a 6) (e59 : a 2+a 7=a 3+a 5) (e40 : a 1+a 6=a 2+a 4) (e5 : a 0+a 4=a 1+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,3,5,6,7,8,9] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e65,e69,e67,e59,e40,e5]
  · left; decide +kernel

def n214 (e65 : a 3+a 6=a 4+a 5) (e69 : a 4+a 7=a 5+a 6) (e67 : a 3+a 7=a 4+a 6) (e59 : a 2+a 7=a 3+a 5) (e40 : a 1+a 6=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),(3,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(0,1,2,4),(0,1,3,4),(1,2,5,6),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n210 a hs hz hg hl hb e65 he e69 e67 e59 (by linarith only [e65,e40])
  · exact n215 a hs hz hg hl hb e65 e69 e67 e59 e40 he
  · exact n216 a hs hz hg hl hb e65 e69 e67 e59 e40 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e69,e67,e59,e40,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e69,e67,e59,e40,he]

def n213 (e65 : a 3+a 6=a 4+a 5) (e69 : a 4+a 7=a 5+a 6) (e67 : a 3+a 7=a 4+a 6) (e59 : a 2+a 7=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(2,7),(3,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,4,5),(1,2,4,6),(1,2,5,6),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n209 a hs hz hg hl hb e65 he e69 e67 e59
  · exact n94 a hs hz hg hl hb (by linarith only [e69,e67,he]) e65 he e67 (by linarith only [e69,e59])
  · exact n214 a hs hz hg hl hb e65 e69 e67 e59 he
  · exact n94 a hs hz hg hl hb (by linarith only [e65,he]) e65 (by linarith only [e65,e69,e67,he]) e67 (by linarith only [e69,e59])
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e65,e69,e67,e59,he]

def n212 (e65 : a 3+a 6=a 4+a 5) (e69 : a 4+a 7=a 5+a 6) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n208 a hs hz hg hl hb e65 he e69 e67
  · exact n88 a hs hz hg hl hb he e65 (by linarith only [e69,e67,he]) e67
  · exact n167 a hs hz hg hl hb (by linarith only [e65,e67,e69,he]) e65 he e67
  · exact n213 a hs hz hg hl hb e65 e69 e67 he
  · exact n167 a hs hz hg hl hb (by linarith only [e69,he]) e65 (by linarith only [e65,e67,he]) e67

def n211 (e65 : a 3+a 6=a 4+a 5) (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,7),(3,6),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,3,4),(2,3,4,5),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n207 a hs hz hg hl hb e65 he e69
  · exact n108 a hs hz hg hl hb he e65 e69
  · exact n176 a hs hz hg hl hb he e65 e69
  · exact n212 a hs hz hg hl hb e65 e69 he

def n189 (e65 : a 3+a 6=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(0,1,2,3),(1,2,3,4),(2,3,4,5),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n190 a hs hz hg hl hb e65 he
  · exact n86 a hs hz hg hl hb he e65
  · exact n165 a hs hz hg hl hb he e65
  · exact n211 a hs hz hg hl hb e65 he

def n222 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e66 : a 3+a 7=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) (e42 : a 1+a 6=a 2+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h1.le
  apply terminal a ![0,2,3,5,7,8,9,10] (a 2-a 1) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e69,e0,e5,e66,e39,e42]
  · left; decide +kernel

def n221 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e66 : a 3+a 7=a 4+a 5) (e39 : a 1+a 5=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(0,4),(1,4),(1,6),(0,5),(1,5),(2,5),(2,6),(2,7),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(1,2,5,6),(0,1,4,5),(2,3,6,7),(2,4,6,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n222 a hs hz hg hl hb e69 e0 e5 e66 e39 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e5,e66,e39,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e5,e66,e39,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e5,e66,e39,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e5,e66,e39,he]

def n220 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) (e66 : a 3+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,5),(0,3),(0,4),(1,4),(1,5),(2,4),(2,5),(2,6),(3,5),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,4,5),(0,2,4,5),(1,2,4,5),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e5,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e5,e66,he]
  · exact n221 a hs hz hg hl hb e69 e0 e5 e66 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e5,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e5,e66,he]

def n219 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e5 : a 0+a 4=a 1+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(1,2,3,4),(2,3,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n35 a hs hz hg hl hb he e0 e5 e69
  · exact n139 a hs hz hg hl hb he e0 e5 e69
  · exact n196 a hs hz hg hl hb he e0 e5 e69
  · exact n220 a hs hz hg hl hb e69 e0 e5 he
  · exact n139 a hs hz hg hl hb (by linarith only [e0,e5,e69,he]) e0 e5 e69

def n225 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e66 : a 3+a 7=a 4+a 5) (e42 : a 1+a 6=a 2+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(1,2,3,4),(2,3,4,5),(2,3,4,6),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e39,e66,e42,he]
  · exact n145 a hs hz hg hl hb he e0 e39 (by linarith only [e39,e42,he]) (by linarith only [e69,e0,e66,e42,he]) e66
  · exact n222 a hs hz hg hl hb e69 e0 (by linarith only [e69,e0,e66,he]) e66 e39 e42
  · exact n145 a hs hz hg hl hb (by linarith only [e39,e42,he]) e0 e39 he (by linarith only [e69,e0,e39,e66,he]) e66
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e39,e66,e42,he]

def n226 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e66 : a 3+a 7=a 4+a 5) (e60 : a 2+a 7=a 3+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(2,3),(2,4),(2,6),(2,5),(3,5),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(0,2,3,4),(1,2,3,4),(2,3,5,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e39,e66,e60,he]
  · exact n145 a hs hz hg hl hb (by linarith only [e69,e60]) e0 e39 (by linarith only [e69,e0,e39,e66,he]) he e66
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e39,e66,e60,he]
  · exact n145 a hs hz hg hl hb (by linarith only [e69,e60]) e0 e39 he (by linarith only [e69,e0,e39,e66,he]) e66
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e39,e66,e60,he]

def n224 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) (e66 : a 3+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(2,3),(1,5),(2,5),(2,6),(2,7),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(1,2,3,4),(1,2,3,6),(1,2,5,6),(1,2,3,5),(2,3,6,7),(2,4,6,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e39,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e39,e66,he]
  · exact n225 a hs hz hg hl hb e69 e0 e39 e66 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e39,e66,he]
  · exact n226 a hs hz hg hl hb e69 e0 e39 e66 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e39,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e39,e66,he]

def n223 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e39 : a 1+a 5=a 2+a 4) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(1,2,3,4),(2,3,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n50 a hs hz hg hl hb he e0 e69 e39
  · exact n153 a hs hz hg hl hb he e0 e39 e69
  · exact n204 a hs hz hg hl hb he e0 e39 e69
  · exact n224 a hs hz hg hl hb e69 e0 e39 he
  · exact n50 a hs hz hg hl hb (by linarith only [e39,e69,he]) e0 e69 e39

def n229 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e58 : a 2+a 6=a 3+a 5) (e66 : a 3+a 7=a 4+a 5) (e42 : a 1+a 6=a 2+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(2,7),(3,4),(2,6),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(1,2,3,4),(2,3,4,5),(2,3,4,7),(2,3,6,7),(2,4,6,7),(2,3,4,6),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e58,e66,e42,he]
  · exact n145 a hs hz hg hl hb he e0 (by linarith only [e58,e42,he]) e58 (by linarith only [e69,e0,e66,e42,he]) e66
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e58,e66,e42,he]
  · exact n145 a hs hz hg hl hb (by linarith only [e69,he]) e0 (by linarith only [e69,e58,e42,he]) e58 (by linarith only [e0,e66,e42,he]) e66
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e58,e66,e42,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e58,e66,e42,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e58,e66,e42,he]

def n228 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e58 : a 2+a 6=a 3+a 5) (e66 : a 3+a 7=a 4+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(1,5),(1,6),(2,5),(2,7),(2,6),(3,6),(3,7),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(1,2,5,6),(2,3,6,7),(2,4,6,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e58,e66,he]
  · exact n229 a hs hz hg hl hb e69 e0 e58 e66 he
  · exact n164 a hs hz hg hl hb (by linarith only [e69,he]) e0 e69 e58 e66
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e58,e66,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e58,e66,he]

def n232 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e15 : a 0+a 4=a 2+a 3) (e42 : a 1+a 6=a 2+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have hscale := Nat.sub_add_cancel h0.le
  apply terminal a ![0,1,2,3,5,7,8,10] (a 1-a 0) hg hl hb
  · intro i; fin_cases i <;> dsimp <;> linarith only [hz,hscale,e69,e0,e58,e67,e15,e42]
  · left; decide +kernel

def n231 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) (e15 : a 0+a 4=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(1,6),(0,4),(0,5),(2,5),(1,5),(2,6),(3,6),(2,7),(3,7),(4,7),(5,7),(6,7)]
    [(1,2,5,6),(0,1,3,4),(0,1,3,5),(0,1,4,5),(2,3,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n232 a hs hz hg hl hb e69 e0 e58 e67 e15 he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e58,e67,e15,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e58,e67,e15,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e58,e67,e15,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e58,e67,e15,he]

def n230 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e58 : a 2+a 6=a 3+a 5) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6),(5,7),(6,7)]
    [(0,1,3,4),(0,2,3,4),(1,2,3,4),(2,3,4,5),(3,4,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n128 a hs hz hg hl hb (by linarith only [e69,e0,e67,he]) e0 he e58 e67
  · exact n231 a hs hz hg hl hb e69 e0 e58 e67 he
  · exact n55 a hs hz hg hl hb he e0 e69 e58 e67
  · exact n128 a hs hz hg hl hb he e0 (by linarith only [e69,e0,e67,he]) e58 e67
  · exact n128 a hs hz hg hl hb (by linarith only [e58,e67,e69,he]) e0 (by linarith only [e0,e58,he]) e58 e67

def n227 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e58 : a 2+a 6=a 3+a 5) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(1,2,3,4),(2,3,4,5),(3,4,5,6),(3,4,5,7),(3,4,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n53 a hs hz hg hl hb he e0 e69 e58
  · exact n163 a hs hz hg hl hb he e0 e69 e58
  · exact n196 a hs hz hg hl hb he e0 (by linarith only [e0,e58,he]) e69
  · exact n228 a hs hz hg hl hb e69 e0 e58 he
  · exact n230 a hs hz hg hl hb e69 e0 e58 he

def n234 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e67 : a 3+a 7=a 4+a 6) (e15 : a 0+a 4=a 2+a 3) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,3),(1,4),(0,4),(2,4),(2,5),(2,6),(2,7),(1,5),(3,5),(3,6),(3,7),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(2,3,5,6),(2,3,5,7),(2,3,6,7),(1,2,4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e67,e15,he]
  · exact n231 a hs hz hg hl hb e69 e0 he e67 e15
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e67,e15,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e67,e15,he]
  · linarith only [h0,h1,h2,h3,h4,h5,h6,e69,e0,e67,e15,he]

def n233 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) (e67 : a 3+a 7=a 4+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(0,2,3,4),(1,2,3,4),(2,3,4,5),(3,4,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he | he
  · exact n139 a hs hz hg hl hb (by linarith only [e0,e67,e69,he]) e0 he e69
  · exact n234 a hs hz hg hl hb e69 e0 e67 he
  · exact n50 a hs hz hg hl hb he e0 e69 (by linarith only [e67,e69,he])
  · exact n139 a hs hz hg hl hb he e0 (by linarith only [e0,e67,e69,he]) e69
  · exact n208 a hs hz hg hl hb he e0 e69 e67

def n218 (e69 : a 4+a 7=a 5+a 6) (e0 : a 0+a 3=a 1+a 2) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,4),(0,3),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5),(3,6),(3,7),(2,6),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,3,4),(1,2,4,5),(3,4,6,7),(2,3,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n219 a hs hz hg hl hb e69 e0 he
  · exact n223 a hs hz hg hl hb e69 e0 he
  · exact n233 a hs hz hg hl hb e69 e0 he
  · exact n227 a hs hz hg hl hb e69 e0 he

def n217 (e69 : a 4+a 7=a 5+a 6) : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(0,3),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(5,7),(6,7)]
    [(0,1,2,3),(1,2,3,4),(2,3,4,5),(3,4,5,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n218 a hs hz hg hl hb e69 he
  · exact n109 a hs hz hg hl hb he e69
  · exact n178 a hs hz hg hl hb he e69
  · exact n211 a hs hz hg hl hb he e69

def n0 : False := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := adjacent a hs
  have h := collision_explicit a hs [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
    [(1,2,3,4),(2,3,4,5),(3,4,5,6),(4,5,6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) hb
  simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false] at h
  rcases h with he | he | he | he
  · exact n1 a hs hz hg hl hb he
  · exact n120 a hs hz hg hl hb he
  · exact n189 a hs hz hg hl hb he
  · exact n217 a hs hz hg hl hb he

end Nodes
end H4Cover

namespace H4Cover
open OMA.S_arxiv_2402_01471

-- Proposition 16 at n = 8, with its stronger diameter threshold 11.
theorem proposition16_base8 (A : Finset ℕ) (l : ℕ) (hc : A.card = 8)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hg : A.gcd id = 1) (hlarge : 11 ≤ l) :
    17 ≤ (restrictedSumset A).card := by
  let a : Fin 8 → ℕ := A.orderEmbOfFin hc
  have hs : StrictMono a := (A.orderEmbOfFin hc).strictMono
  have hmem (x : ℕ) : x ∈ A ↔ ∃ i, a i = x := by
    exact (Set.ext_iff.mp (A.range_orderEmbOfFin hc) x).symm
  have hA : Finset.univ.image a = A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact (hmem x).symm
  obtain ⟨i, hi⟩ := (hmem 0).mp h0
  have hz : a 0 = 0 := by
    have := hs.monotone (Fin.zero_le i)
    omega
  obtain ⟨j, hj⟩ := (hmem l).mp hl
  have ht : 11 ≤ a 7 := by
    have hm := hs.monotone (Fin.le_last j)
    change a j ≤ a 7 at hm
    omega
  by_contra hb
  exact n0 a hs hz (by rwa [hA]) ht (by rw [hA]; omega)

-- Corollary 17 at k = 8, in the requested H4 form.
theorem base8 (A : Finset ℕ) (l : ℕ) (hc : A.card = 8)
    (h0 : 0 ∈ A) (hl : l ∈ A) (_hb : ∀ a ∈ A, a ≤ l)
    (hg : A.gcd id = 1) (hlarge : 2 * 8 ≤ l + 2)
    (_hsecond : ∃ a ∈ A, a ≠ l ∧ 2 * 8 ≤ a + 4) :
    3 * 8 - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card := by
  exact proposition16_base8 A l hc h0 hl hg (by omega)

end H4Cover

theorem OMA.solution : OMA.R_arxiv_2402_01471_R2_H4_R1_H2_R1.H1 := by
  intro A l hc h0 hl hg ht
  exact H4Cover.proposition16_base8 A l hc h0 hl hg ht
