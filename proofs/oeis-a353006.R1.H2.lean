import OMAReductions.R_oeis_a353006_R1

open Finset
namespace Progressions

def cover (P : Finset ℕ) (T : ℕ → ℕ) : Finset ℕ :=
  P.biUnion fun p => (Icc 1 (T p)).filter (fun n => p ∣ n)

noncomputable def dens (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1 : ℝ) / p
noncomputable def mass (P : Finset ℕ) (T : ℕ → ℕ) : ℝ :=
  ∑ p ∈ P, (T p : ℝ) / p

noncomputable def err₂ (P : Finset ℕ) (T : ℕ → ℕ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, if p*q ≤ min (T p) (T q) then (1 : ℝ) else 0

noncomputable def err₃ (P : Finset ℕ) (T : ℕ → ℕ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P,
    if p*q*r ≤ min (min (T p) (T q)) (T r) then (1 : ℝ) else 0

end Progressions

namespace Progressions

noncomputable def first (P : Finset ℕ) (F : ℕ → Finset ℕ) : ℝ :=
  ∑ p ∈ P, ((F p).card : ℝ)

noncomputable def second (P : Finset ℕ) (F : ℕ → Finset ℕ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, if p ≠ q then ((F p ∩ F q).card : ℝ) else 0

noncomputable def third (P : Finset ℕ) (F : ℕ → Finset ℕ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, if p ≠ q ∧ p ≠ r ∧ q ≠ r then
    ((F p ∩ F q ∩ F r).card : ℝ) else 0

end Progressions

open Finset
namespace Progressions

def seg (Y X d : ℕ) := (Ioc Y X).filter (fun n => d ∣ n)
def blue (A : Finset ℕ) := A.filter (fun n => 3 ∣ n)
def red (A : Finset ℕ) := A.filter (fun n => ¬ 3 ∣ n)

theorem partition_count (A : Finset ℕ) : (blue A).card + (red A).card = A.card := by
  exact card_filter_add_card_filter_not (s := A) (fun n => 3 ∣ n)

theorem seg_inter {p q : ℕ} (h : Nat.Coprime p q) (Y X Z : ℕ) :
    seg Y X p ∩ seg Y Z q = seg Y (min X Z) (p*q) := by
  ext x
  simp only [seg,mem_inter,mem_filter,mem_Ioc,le_min_iff]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,⟨⟨_,e⟩,f⟩⟩ => ⟨⟨a,b,e⟩,h.mul_dvd_of_dvd_of_dvd c f⟩,
    fun ⟨⟨a,b,e⟩,g⟩ => ⟨⟨⟨a,b⟩,dvd_of_mul_right_dvd g⟩,⟨⟨a,e⟩,dvd_of_mul_left_dvd g⟩⟩⟩

theorem seg_zero (X p : ℕ) : (seg 0 X p).card = X / p := by
  rw [← Nat.card_multiples]
  symm
  apply card_bij (fun n _ => n+1)
  · intro n hn
    simp only [mem_filter,mem_range] at hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hn.1⟩,hn.2⟩
  · intro n _ m _ h
    omega
  · intro n hn
    simp only [seg,mem_filter,mem_Ioc] at hn
    refine ⟨n-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
    rw [Nat.sub_add_cancel hn.1.1]; exact hn.2

theorem seg_count {Y X : ℕ} (h : Y ≤ X) (p : ℕ) :
    (seg Y X p).card = X / p - Y / p := by
  have eq : seg Y X p = seg 0 X p \ seg 0 Y p := by
    ext n
    simp only [seg,mem_sdiff,mem_filter,mem_Ioc]
    grind
  have sub : seg 0 Y p ⊆ seg 0 X p :=
    fun n hn => by
      simp only [seg,mem_filter,mem_Ioc] at hn ⊢
      exact ⟨⟨hn.1.1,hn.1.2.trans h⟩,hn.2⟩
  rw [eq,card_sdiff_of_subset sub,seg_zero,seg_zero]

theorem blue_seg {p : ℕ} (hp : Nat.Coprime p 3) (Y X : ℕ) :
    blue (seg Y X p) = seg Y X (p*3) := by
  ext x
  simp only [blue,seg,mem_filter]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,hp.mul_dvd_of_dvd_of_dvd b c⟩,
    fun ⟨a,b⟩ => ⟨⟨a,dvd_of_mul_right_dvd b⟩,dvd_of_mul_left_dvd b⟩⟩

theorem floor_bound (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / d ∧ (x : ℝ) / d ≤ ((x / d : ℕ) : ℝ) + 1 := by
  have p : 0 < (d : ℝ) := by positivity
  rw [le_div_iff₀ p,div_le_iff₀ p,add_mul,one_mul]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self x d,by exact_mod_cast (Nat.lt_div_mul_add hd).le⟩

theorem difference {Y X : ℕ} (h : Y ≤ X) (d : ℕ) :
    ((seg Y X d).card : ℝ) = ((X / d : ℕ) : ℝ) - ((Y / d : ℕ) : ℝ) := by
  rw [seg_count h,Nat.cast_sub (Nat.div_le_div_right h)]

theorem blue_bounds {Y X d : ℕ} (h : Y ≤ X) (hd : 0 < d) (hc : Nat.Coprime d 3) :
    let z := ((X : ℝ)-Y)/d/3
    ((blue (seg Y X d)).card : ℝ) ≤ z + 1 ∧
    z ≤ ((blue (seg Y X d)).card : ℝ) + 1 := by
  dsimp only
  have ez : ((X:ℝ)-Y)/d/3 = ((X:ℝ)-Y)/((d*3:ℕ):ℝ) := by push_cast; ring
  rw [blue_seg hc,difference h,ez,sub_div]
  have a := floor_bound X (d*3) (by omega)
  have b := floor_bound Y (d*3) (by omega)
  constructor <;> linarith

noncomputable def score (A : Finset ℕ) : ℝ := (A.card:ℝ) - 2.001 * (blue A).card

theorem blue_inter (A B : Finset ℕ) : blue A ∩ blue B = blue (A ∩ B) := by
  ext x
  simp [blue]
  tauto

end Progressions

open Finset
namespace Progressions

private noncomputable def bInd (x : ℕ) (s : Finset ℕ) : ℝ :=
  if x ∈ s then 1 else 0

private theorem bCount {s u : Finset ℕ} (h : s ⊆ u) :
    ∑ x ∈ u, bInd x s = (s.card : ℝ) := by
  calc
    _ = ∑ x ∈ s, bInd x s := (sum_subset h (by
      intro x _ hn
      simp [bInd, hn])).symm
    _ = ∑ _x ∈ s, (1 : ℝ) := sum_congr rfl (fun x hx => by simp [bInd, hx])
    _ = _ := by simp

private theorem bInter (x : ℕ) (s t : Finset ℕ) :
    bInd x (s ∩ t) = bInd x s * bInd x t := by
  by_cases h : x ∈ s <;> simp [bInd, h]

private theorem bPair (P : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p, g p = 0 ∨ g p = 1) :
    (∑ p ∈ P, ∑ q ∈ P, if p ≠ q then g p * g q else 0) =
      (∑ p ∈ P, g p) * ((∑ p ∈ P, g p) - 1) := by
  rw [sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have h : (∑ q ∈ P, if p ≠ q then g p * g q else 0) =
      ∑ q ∈ P, (g p * g q - if p = q then g p else 0) := by
    refine sum_congr rfl fun q _ => ?_
    by_cases he : p = q
    · subst q
      rcases hg p with h|h <;> simp [h]
    · simp [he]
  rw [h, sum_sub_distrib, ← mul_sum, mul_sub, mul_one]
  simp [hp]

private theorem bTriple (P : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p, g p = 0 ∨ g p = 1) :
    (∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P,
      if p ≠ q ∧ p ≠ r ∧ q ≠ r then g p * g q * g r else 0) =
      (∑ p ∈ P, g p) * ((∑ p ∈ P, g p) - 1) * ((∑ p ∈ P, g p) - 2) := by
  rw [← bPair P g hg, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_mul]
  refine sum_congr rfl fun q hq => ?_
  by_cases he : p = q
  · simp [he]
  rw [if_pos he]
  have h : (∑ r ∈ P, if p ≠ q ∧ p ≠ r ∧ q ≠ r then g p * g q * g r else 0) =
      ∑ r ∈ P, (g p * g q * g r - (if p = r then g p * g q else 0) -
        (if q = r then g p * g q else 0)) := by
    refine sum_congr rfl fun r _ => ?_
    by_cases hpr : p = r
    · subst r
      rcases hg p with h|h <;> simp [h, Ne.symm he]
    by_cases hqr : q = r
    · subst r
      rcases hg q with h|h <;> simp [h, he]
    simp [he, hpr, hqr]
  rw [h, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
  simp [hp, hq]
  ring

private noncomputable def bDeg (P : Finset ℕ) (F : ℕ → Finset ℕ) (x : ℕ) : ℝ :=
  ∑ p ∈ P, bInd x (F p)

private theorem bVal (F : ℕ → Finset ℕ) (x p : ℕ) :
    bInd x (F p) = 0 ∨ bInd x (F p) = 1 := by
  by_cases h : x ∈ F p <;> simp [bInd,h]

private theorem bSub {P : Finset ℕ} {F : ℕ → Finset ℕ} {p : ℕ} (hp : p ∈ P) :
    F p ⊆ P.biUnion F := fun _ h => mem_biUnion.mpr ⟨p,hp,h⟩

private theorem bFirst (P : Finset ℕ) (F : ℕ → Finset ℕ) :
    first P F = ∑ x ∈ P.biUnion F, bDeg P F x := by
  unfold first bDeg
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun p hp => (bCount (bSub hp)).symm

private theorem bSecond (P : Finset ℕ) (F : ℕ → Finset ℕ) :
    second P F = ∑ x ∈ P.biUnion F, bDeg P F x * (bDeg P F x - 1) := by
  unfold second bDeg
  have h (x : ℕ) := (bPair P (fun p => bInd x (F p)) (bVal F x)).symm
  simp_rw [h]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases he : p = q
  · simp [he]
  have hs : F p ∩ F q ⊆ P.biUnion F := fun _ h' => bSub hp (mem_inter.mp h').1
  simp only [if_pos he, ← bInter]
  exact (bCount hs).symm

private theorem bThird (P : Finset ℕ) (F : ℕ → Finset ℕ) :
    third P F = ∑ x ∈ P.biUnion F, bDeg P F x * (bDeg P F x - 1) * (bDeg P F x - 2) := by
  unfold third bDeg
  have h (x : ℕ) := (bTriple P (fun p => bInd x (F p)) (bVal F x)).symm
  simp_rw [h]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  by_cases he : p ≠ q ∧ p ≠ r ∧ q ≠ r
  · have hs : F p ∩ F q ∩ F r ⊆ P.biUnion F :=
      fun _ h' => bSub hp (mem_inter.mp (mem_inter.mp h').1).1
    simp only [if_pos he, ← bInter]
    exact (bCount hs).symm
  · simp only [if_neg he, sum_const_zero]

private theorem bPoint {P : Finset ℕ} {F : ℕ → Finset ℕ} {x : ℕ}
    (hx : x ∈ P.biUnion F) :
    let k := bDeg P F x
    k - k*(k-1)/2 ≤ 1 ∧ 1 ≤ k - k*(k-1)/2 + k*(k-1)*(k-2)/6 ∧
      3/4*k - k*(k-1)/4 ≤ 1 := by
  let S := P.filter (fun p => x ∈ F p)
  have h : bDeg P F x = (S.card : ℝ) := by
    unfold bDeg bInd
    rw [← sum_filter]
    simp [S]
  have hs : S.Nonempty := by
    obtain ⟨p,hp,hx'⟩ := mem_biUnion.mp hx
    exact ⟨p,mem_filter.mpr ⟨hp,hx'⟩⟩
  have hp := card_pos.mpr hs
  dsimp only
  rw [h]
  by_cases h1 : S.card = 1
  · rw [h1]; norm_num
  by_cases h2 : S.card = 2
  · rw [h2]; norm_num
  have hu : 3 ≤ (S.card : ℝ) := by exact_mod_cast (show 3 ≤ S.card by omega)
  have hv := mul_nonneg (show (0:ℝ) ≤ S.card - 1 by linarith)
    (show (0:ℝ) ≤ S.card - 2 by linarith)
  have hw := mul_nonneg hv (show (0:ℝ) ≤ S.card - 3 by linarith)
  refine ⟨?_,?_,?_⟩
  · linarith
  · linarith
  · linarith [sq_nonneg ((S.card : ℝ) - 2)]

theorem bonf (P : Finset ℕ) (F : ℕ → Finset ℕ) :
    first P F - second P F / 2 ≤ ((P.biUnion F).card : ℝ) ∧
    ((P.biUnion F).card : ℝ) ≤ first P F - second P F / 2 + third P F / 6 ∧
    3 / 4 * first P F - second P F / 4 ≤ ((P.biUnion F).card : ℝ) := by
  have hc : ((P.biUnion F).card : ℝ) = ∑ _x ∈ P.biUnion F, (1 : ℝ) := by simp
  rw [bFirst, bSecond, bThird, hc]
  refine ⟨?_,?_,?_⟩
  · rw [Finset.sum_div, ← sum_sub_distrib]
    exact sum_le_sum fun _ hx => (bPoint hx).1
  · rw [Finset.sum_div, Finset.sum_div, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_le_sum fun _ hx => (bPoint hx).2.1
  · rw [mul_sum, Finset.sum_div, ← sum_sub_distrib]
    exact sum_le_sum fun _ hx => (bPoint hx).2.2

end Progressions

open Finset
namespace Progressions

theorem triple (R : Finset ℕ) (T : ℕ → ℕ) (Y : ℕ)
    (hp : ∀ p ∈ R, Nat.Prime p ∧ p ≠ 3 ∧ p ∣ T p ∧ Y < T p) :
    third R (fun p => blue (seg Y (T p) p)) ≤
      mass R (fun p => T p - Y) * dens R * dens R / 3 + err₃ R T := by
  unfold third mass dens err₃
  rw [sum_mul, sum_mul, Finset.sum_div, ← sum_add_distrib]
  refine sum_le_sum fun p hp' => ?_
  rw [mul_sum, Finset.sum_div, ← sum_add_distrib]
  refine sum_le_sum fun q hq' => ?_
  rw [mul_right_comm _ (∑ p ∈ R, (1:ℝ)/p) _]
  rw [mul_sum, Finset.sum_div, ← sum_add_distrib]
  refine sum_le_sum fun r hr' => ?_
  dsimp only
  obtain ⟨pp,p3,_,yp⟩ := hp p hp'
  obtain ⟨pq,q3,_,yq⟩ := hp q hq'
  obtain ⟨pr,r3,_,yr⟩ := hp r hr'
  split
  · rename_i h
    have cp := (Nat.coprime_primes pp pq).mpr h.1
    have cr := ((Nat.coprime_primes pp pr).mpr h.2.1).mul_left
      ((Nat.coprime_primes pq pr).mpr h.2.2)
    have c3 := (((Nat.coprime_primes pp Nat.prime_three).mpr p3).mul_left
      ((Nat.coprime_primes pq Nat.prime_three).mpr q3)).mul_left
      ((Nat.coprime_primes pr Nat.prime_three).mpr r3)
    rw [blue_inter, blue_inter, seg_inter cp, seg_inter cr]
    have hy : Y ≤ min (min (T p) (T q)) (T r) := by omega
    split
    · have hd := Nat.mul_pos (Nat.mul_pos pp.pos pq.pos) pr.pos
      refine (blue_bounds hy hd c3).1.trans (add_le_add ?_ le_rfl)
      rw [Nat.cast_sub yp.le, Nat.cast_mul, Nat.cast_mul, ← div_div, ← div_div,
        one_div (q:ℝ), one_div (r:ℝ), ← div_eq_mul_inv, ← div_eq_mul_inv]
      gcongr
      exact (min_le_left _ _).trans (min_le_left _ _)
    · rename_i hn
      have e : seg Y (min (min (T p) (T q)) (T r)) (p*q*r) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hx,hdiv⟩ := mem_filter.mp hx
        obtain ⟨h1,h2⟩ := mem_Ioc.mp hx
        exact hn ((Nat.le_of_dvd (by omega) hdiv).trans h2)
      rw [e, show blue ∅ = ∅ by simp [blue], card_empty, Nat.cast_zero]
      positivity
  · split <;> positivity

end Progressions

open Finset
namespace Progressions

private theorem tailFirst (R : Finset ℕ) (T : ℕ → ℕ) (Y : ℕ)
    (hp : ∀ p ∈ R, Nat.Prime p ∧ p ≠ 3 ∧ p ∣ T p ∧ Y < T p) :
    0.333 * mass R (fun p => T p - Y) - 3 * ((R.filter (fun p => p ≤ Y)).card : ℝ) ≤
    first R (fun p => seg Y (T p) p) - 2.001 * first R (fun p => blue (seg Y (T p) p)) := by
  have hcard : ((R.filter (fun p => p ≤ Y)).card : ℝ) =
      ∑ p ∈ R, if p ≤ Y then (1:ℝ) else 0 :=
    (sum_boole (R := ℝ) (fun p => p ≤ Y) R).symm
  unfold mass first
  rw [hcard, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun p h => ?_
  dsimp only
  obtain ⟨hprime,hne,hd,hY⟩ := hp p h
  have hpos := hprime.pos
  have hc := (Nat.coprime_primes hprime (show Nat.Prime 3 by decide)).mpr hne
  have hb := (blue_bounds hY.le hpos hc).1
  have hdv : ((T p / p : ℕ) : ℝ) = (T p : ℝ) / p := by
    rw [eq_div_iff (by positivity : (p:ℝ) ≠ 0)]
    exact_mod_cast Nat.div_mul_cancel hd
  rw [Nat.cast_sub hY.le, difference hY.le, hdv, sub_div]
  by_cases hy : p ≤ Y
  · rw [if_pos hy]
    rw [sub_div] at hb
    linarith only [hb,(floor_bound Y p hpos).1]
  · have hlt : Y < p := by omega
    have hlt' : Y < p * 3 := by omega
    rw [if_neg hy, Nat.div_eq_of_lt hlt, blue_seg hc, difference hY.le,
      Nat.div_eq_of_lt hlt',Nat.cast_zero]
    have e : (T p : ℝ) / ((p*3:ℕ):ℝ) = (T p : ℝ)/p/3 := by push_cast; ring
    have hfloor := (floor_bound (T p) (p*3) (by omega)).1
    rw [e] at hfloor
    have hypos : (0:ℝ) ≤ Y/(p:ℝ) := by positivity
    linarith only [hfloor,hypos]

private theorem tailPairOne {Y X d : ℕ} (hy : Y ≤ X) (hd : 0 < d)
    (hc : Nat.Coprime d 3) :
    ((seg Y X d).card : ℝ) - 2.001 * ((blue (seg Y X d)).card : ℝ) ≤
      ((X:ℝ)-Y)/d/3 + 4 * (if d ≤ X then (1:ℝ) else 0) := by
  have hn : 0 ≤ ((blue (seg Y X d)).card : ℝ) := Nat.cast_nonneg _
  by_cases hx : d ≤ X
  · have hb := (blue_bounds hy hd hc).2
    rw [if_pos hx, difference hy]
    rw [sub_div] at hb ⊢
    linarith only [hb,hn,(floor_bound X d hd).1,(floor_bound Y d hd).2]
  · have h0 : ((seg Y X d).card : ℝ) = 0 := by
      rw [seg_count hy,Nat.div_eq_of_lt (show X < d by omega)]
      simp
    have hpos : 0 ≤ ((X:ℝ)-Y)/d/3 :=
      div_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hy)) (Nat.cast_nonneg _))
        (by norm_num)
    rw [if_neg hx, h0]
    linarith only [hn,hpos]

private theorem tailSecond (R : Finset ℕ) (T : ℕ → ℕ) (Y : ℕ)
    (hp : ∀ p ∈ R, Nat.Prime p ∧ p ≠ 3 ∧ p ∣ T p ∧ Y < T p) :
    second R (fun p => seg Y (T p) p) - 2.001 * second R (fun p => blue (seg Y (T p) p)) ≤
    mass R (fun p => T p - Y) * dens R / 3 + 4 * err₂ R T := by
  unfold second mass dens err₂
  rw [mul_sum, ← sum_sub_distrib, sum_mul, Finset.sum_div, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p h => ?_
  rw [mul_sum, ← sum_sub_distrib, mul_sum, Finset.sum_div, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q h' => ?_
  obtain ⟨hpp,hp3,_,hYp⟩ := hp p h
  obtain ⟨hqq,hq3,_,hYq⟩ := hp q h'
  by_cases hne : p ≠ q
  · have hc := (Nat.coprime_primes hpp hqq).mpr hne
    have h3 : Nat.Prime 3 := by decide
    have hcop : Nat.Coprime (p*q) 3 :=
      ((Nat.coprime_primes hpp h3).mpr hp3).mul_left ((Nat.coprime_primes hqq h3).mpr hq3)
    rw [if_pos hne, if_pos hne, blue_inter, seg_inter hc]
    refine (tailPairOne (le_min hYp.le hYq.le) (Nat.mul_pos hpp.pos hqq.pos) hcop).trans ?_
    refine add_le_add ?_ le_rfl
    rw [Nat.cast_mul, Nat.cast_sub hYp.le, ← div_div, one_div, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right
          (sub_le_sub (by exact_mod_cast min_le_left (T p) (T q)) le_rfl)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by norm_num)
  · rw [if_neg hne, if_neg hne, mul_zero, sub_zero]
    split <;> positivity

theorem tail (R : Finset ℕ) (T : ℕ → ℕ) (Y : ℕ)
    (hp : ∀ p ∈ R, Nat.Prime p ∧ p ≠ 3 ∧ p ∣ T p ∧ Y < T p) (hd : dens R ≤ 11/10) :
    score (R.biUnion fun p => seg Y (T p) p) ≥
      0.01 * mass R (fun p => T p - Y) - 3 * ((R.filter (fun p => p ≤ Y)).card : ℝ) -
      2 * (err₂ R T + err₃ R T) := by
  have hblue : blue (R.biUnion fun p => seg Y (T p) p) =
      R.biUnion fun p => blue (seg Y (T p) p) := by
    ext x
    simp only [blue,mem_filter,mem_biUnion]
    exact ⟨fun ⟨⟨p,hp',hx⟩,h⟩ => ⟨p,hp',hx,h⟩,
      fun ⟨p,hp',hx,h⟩ => ⟨⟨p,hp',hx⟩,h⟩⟩
  rw [score,hblue]
  have hA := (bonf R (fun p => seg Y (T p) p)).1
  have hB := (bonf R (fun p => blue (seg Y (T p) p))).2.1
  have hM : 0 ≤ mass R (fun p => T p - Y) := by
    unfold mass
    exact sum_nonneg fun _ _ => by positivity
  have hD : 0 ≤ dens R := by
    unfold dens
    exact sum_nonneg fun _ _ => by positivity
  have hE : 0 ≤ err₃ R T := by
    unfold err₃
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      split <;> norm_num
  have hMD := mul_le_mul_of_nonneg_left hd hM
  have hMDD := mul_le_mul_of_nonneg_left hd (mul_nonneg hM hD)
  linarith only [hA,hB,tailFirst R T Y hp,tailSecond R T Y hp,triple R T Y hp,
    hM,hE,hMD,hMDD]

end Progressions

open Finset

namespace Progressions

-- In a segment starting at zero the blue count is exactly floor(Y/(3d)).
private theorem head_red {d : ℕ} (Y : ℕ) (hd : 0 < d) (hc : Nat.Coprime d 3) :
    2/3 * (Y : ℝ) * (1/d) ≤ ((red (seg 0 Y d)).card : ℝ) + 1 ∧
    ((red (seg 0 Y d)).card : ℝ) ≤
      2/3 * (Y : ℝ) * (1/d) + (if d ≤ Y then 1 else 0) := by
  have he : ((blue (seg 0 Y d)).card : ℝ) + (red (seg 0 Y d)).card =
      (seg 0 Y d).card := by exact_mod_cast partition_count (seg 0 Y d)
  rw [blue_seg hc, seg_zero, seg_zero] at he
  have e : (Y : ℝ) / ((d*3 : ℕ) : ℝ) = (Y : ℝ) / d / 3 := by push_cast; ring
  have a := floor_bound Y d hd
  have b := floor_bound Y (d*3) (by omega)
  rw [e] at b
  rw [show 2/3 * (Y : ℝ) * (1/d) = 2/3 * ((Y : ℝ)/d) by ring]
  constructor
  · linarith
  · split
    · linarith
    · have hz : Y / d = 0 := Nat.div_eq_of_lt (by omega)
      rw [hz, Nat.cast_zero] at he
      have h0 : (0 : ℝ) ≤ (Y : ℝ)/d := by positivity
      have h1 : (0 : ℝ) ≤ ((Y / (d*3) : ℕ) : ℝ) := by positivity
      linarith

private theorem head_first (S : Finset ℕ) (T : ℕ → ℕ) (Y : ℕ) (hy : 0 < Y)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 3 ∧ p ∣ T p) (ht : ∀ p ∈ S, Y ≤ T p) :
    2/3 * (Y : ℝ) * dens S ≤ first S (fun p => red (seg 0 Y p)) +
      ((S.filter (fun p => p ≤ 10001*Y)).card : ℝ) +
      0.0001 * mass S (fun p => T p - Y) := by
  unfold dens first mass
  rw [← sum_boole (R := ℝ) (fun p => p ≤ 10001*Y) S,
    mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p h => ?_
  obtain ⟨hpr, hne, hd⟩ := hp p h
  split
  · have hc := (Nat.coprime_primes hpr Nat.prime_three).mpr hne
    exact (head_red Y hpr.pos hc).1.trans (le_add_of_nonneg_right (by positivity))
  · have hpt := Nat.le_of_dvd (hy.trans_le (ht p h)) hd
    have hl : (10000 : ℝ) * Y ≤ ((T p - Y : ℕ) : ℝ) := by
      exact_mod_cast (show 10000*Y ≤ T p - Y by omega)
    have hl' : 2/3 * (Y : ℝ) ≤ 0.0001 * ((T p - Y : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) Y]
    have hq := div_le_div_of_nonneg_right hl' (Nat.cast_nonneg (α := ℝ) p)
    rw [mul_div_assoc (0.0001 : ℝ)] at hq
    rw [← mul_div_assoc, mul_one]
    exact hq.trans (le_add_of_nonneg_left (by positivity))

private theorem head_second (S : Finset ℕ) (Y : ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 3) :
    second S (fun p => red (seg 0 Y p)) ≤
      2/3 * (Y : ℝ) * dens S * dens S + err₂ S (fun _ => Y) := by
  have he : 2/3 * (Y : ℝ) * dens S * dens S =
      ∑ p ∈ S, ∑ q ∈ S, 2/3 * (Y : ℝ) * (1/p) * (1/q) := by
    unfold dens
    rw [mul_sum S _ (2/3 * (Y : ℝ)), sum_mul]
    simp_rw [mul_sum]
  rw [he]
  unfold second err₂
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hpS => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hqS => ?_
  simp only [min_self]
  by_cases hne : p ≠ q
  · obtain ⟨pp, hp3⟩ := hp p hpS
    obtain ⟨pq, hq3⟩ := hp q hqS
    have hc := (Nat.coprime_primes pp pq).mpr hne
    have hc3 : Nat.Coprime (p*q) 3 :=
      ((Nat.coprime_primes pp Nat.prime_three).mpr hp3).mul_left
        ((Nat.coprime_primes pq Nat.prime_three).mpr hq3)
    have hr : red (seg 0 Y p) ∩ red (seg 0 Y q) = red (seg 0 Y (p*q)) := by
      have e : red (seg 0 Y p) ∩ red (seg 0 Y q) = red (seg 0 Y p ∩ seg 0 Y q) := by
        apply Finset.ext
        intro n
        simp only [red, mem_filter, mem_inter]
        tauto
      rw [e, seg_inter hc, min_self]
    rw [if_pos hne, hr, show 2/3 * (Y : ℝ) * (1/p) * (1/q) =
      2/3 * (Y : ℝ) * (1/((p*q : ℕ) : ℝ)) by push_cast; ring]
    exact (head_red Y (Nat.mul_pos pp.pos pq.pos) hc3).2
  · rw [if_neg hne]
    split <;> positivity

theorem head_bound (P S : Finset ℕ) (T : ℕ → ℕ) (Y : ℕ) (hy : 0 < Y)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 3 ∧ p ∣ T p) (hs : S ⊆ P)
    (ht : ∀ p ∈ S, Y ≤ T p) (hl : 11/10 ≤ dens S) (hu : dens S ≤ 8/5) :
    score ((cover P T).filter (fun n => n ≤ Y)) ≥
      0.01 * Y - ((S.filter (fun p => p ≤ 10001*Y)).card : ℝ) -
      0.0001 * mass S (fun p => T p - Y) - err₂ S (fun _ => Y) := by
  let A := (cover P T).filter (fun n => n ≤ Y)
  let F := fun p => red (seg 0 Y p)
  have hsub : S.biUnion F ⊆ red A := by
    intro n hn
    obtain ⟨p, hps, hn'⟩ := mem_biUnion.mp hn
    obtain ⟨hn', hn3⟩ := mem_filter.mp hn'
    obtain ⟨hn', hd⟩ := mem_filter.mp hn'
    obtain ⟨h0, hY⟩ := mem_Ioc.mp hn'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨p, hs hps,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨h0,hY.trans (ht p hps)⟩, hd⟩⟩, hY⟩, hn3⟩
  have hred : ((S.biUnion F).card : ℝ) ≤ (red A).card := by
    exact_mod_cast card_le_card hsub
  have hblue : ((blue A).card : ℝ) ≤ (Y : ℝ)/3 := by
    have sub : blue A ⊆ seg 0 Y 3 := by
      intro n hn
      obtain ⟨ha, h3⟩ := mem_filter.mp hn
      obtain ⟨hm, hY⟩ := mem_filter.mp ha
      obtain ⟨p, _, hpm⟩ := mem_biUnion.mp hm
      exact mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨(mem_Icc.mp (mem_filter.mp hpm).1).1, hY⟩, h3⟩
    have le := card_le_card sub
    rw [seg_zero] at le
    exact (Nat.cast_le.mpr le).trans (floor_bound Y 3 (by decide)).1
  have hpart : ((blue A).card : ℝ) + (red A).card = A.card := by
    exact_mod_cast partition_count A
  have h1 := head_first S T Y hy (fun p h => hp p (hs h)) ht
  have h2 := head_second S Y (fun p h => ⟨(hp p (hs h)).1, (hp p (hs h)).2.1⟩)
  have h3 := (bonf S F).2.2
  have hY : (0 : ℝ) ≤ Y := by positivity
  have hd := mul_nonneg hY (sub_nonneg.mpr hl)
  have hd' := mul_nonneg hd (sub_nonneg.mpr hu)
  have hm : 0 ≤ mass S (fun p => T p - Y) := by
    unfold mass
    exact sum_nonneg fun _ _ => by positivity
  have he : 0 ≤ err₂ S (fun _ => Y) := by
    unfold err₂
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  have hc : (0 : ℝ) ≤ (S.filter (fun p => p ≤ 10001*Y)).card := by positivity
  change (A.card : ℝ) - 2.001 * (blue A).card ≥ _
  unfold F at h3 hred
  linarith only [hred, hblue, hpart, h1, h2, h3, hY, hd, hd', hm, he, hc]

end Progressions

open Finset

namespace Progressions

-- Stopping at the first crossing costs at most one reciprocal prime.
private theorem bounded_subsum (R : Finset ℕ) (hp : ∀ p ∈ R, Nat.Prime p)
    (hr : 11/10 ≤ dens R) :
    ∃ S : Finset ℕ, S ⊆ R ∧ 11/10 ≤ dens S ∧ dens S ≤ 8/5 := by
  induction R using Finset.induction_on with
  | empty => norm_num [dens] at hr
  | @insert p R hpr ih =>
    by_cases h : 11/10 ≤ dens R
    · obtain ⟨S, hs, hlo, hhi⟩ := ih (fun q hq => hp q (mem_insert_of_mem hq)) h
      exact ⟨S, hs.trans (subset_insert _ _), hlo, hhi⟩
    · have h2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (hp p (mem_insert_self _ _)).two_le
      have half : (1 : ℝ) / p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
      have he : dens (insert p R) = 1 / (p : ℝ) + dens R := by
        unfold dens
        exact sum_insert hpr
      exact ⟨insert p R, Finset.Subset.refl _, hr, by linarith⟩

theorem cutoff (P : Finset ℕ) (T : ℕ → ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    ∃ Y : ℕ, dens (P.filter (fun p => Y < T p)) ≤ 11/10 ∧
      (Y = 0 ∨ ∃ S : Finset ℕ, S ⊆ P ∧ (∀ p ∈ S, Y ≤ T p) ∧
        11/10 ≤ dens S ∧ dens S ≤ 8/5) := by
  classical
  have hex : ∃ Y : ℕ, dens (P.filter (fun p => Y < T p)) ≤ 11/10 := by
    refine ⟨P.sup T, ?_⟩
    have h0 : (P.filter fun p => P.sup T < T p) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p h
      obtain ⟨hm, hlt⟩ := mem_filter.mp h
      exact hlt.not_ge (Finset.le_sup (f := T) hm)
    rw [h0]
    norm_num [dens]
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  by_cases h0 : Nat.find hex = 0
  · exact Or.inl h0
  right
  let m := Nat.find hex - 1
  have hm : m < Nat.find hex := by unfold m; omega
  have hc : Nat.find hex = m + 1 := by unfold m; omega
  have hl : 11/10 ≤ dens (P.filter (fun p => m < T p)) :=
    (lt_of_not_ge (Nat.find_min hex hm)).le
  obtain ⟨S, hs, hlo, hhi⟩ := bounded_subsum (P.filter (fun p => m < T p))
    (fun p h => hp p (mem_filter.mp h).1) hl
  refine ⟨S, hs.trans (filter_subset _ _), ?_, hlo, hhi⟩
  intro p h
  rw [hc]
  exact (mem_filter.mp (hs h)).2

end Progressions

open Filter Finset

namespace Progressions

private theorem prime_cutoff {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → (Nat.primeCounting n : ℝ) ≤ δ * n := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop ((Real.log 4 + 1) / δ))
  have hc := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  apply eventually_atTop.1
  filter_upwards [hlog, hc, eventually_ge_atTop 2] with n hn h hn2
  change (Real.log 4 + 1) / δ ≤ Real.log (n : ℝ) at hn
  rw [Nat.floor_natCast] at h
  refine h.trans ?_
  have hpos : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  rw [div_le_iff₀ (Real.log_pos hpos)]
  have ht := (div_le_iff₀ hd).mp hn
  linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) n)]

private theorem prime_card {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {S : Finset ℕ} (hs : S ⊆ P) {X : ℕ} (hx : ∀ p ∈ S, p ≤ X) :
    (S.card : ℝ) ≤ Nat.primeCounting X := by
  have h : S ⊆ Nat.primesLE X := fun p h =>
    Nat.mem_primesLE.mpr ⟨hx p h, hp p (hs h)⟩
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact_mod_cast card_le_card h

theorem small_count (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Finset ℕ) (X : ℕ), (∀ p ∈ P, Nat.Prime p) →
      (((P.filter fun p => p ≤ X).card : ℕ) : ℝ) ≤ ε * X + C := by
  obtain ⟨K,hK⟩ := prime_cutoff he
  refine ⟨K, Nat.cast_nonneg _, fun P X hp => ?_⟩
  by_cases h : K ≤ X
  · exact (prime_card hp (filter_subset _ _) (X := X) (fun _ hx => (mem_filter.mp hx).2)).trans
      ((hK X h).trans (le_add_of_nonneg_right (by positivity)))
  · have hsub : (P.filter fun p => p ≤ X) ⊆ range K :=
      fun _ hx => mem_range.mpr ((mem_filter.mp hx).2.trans_lt (lt_of_not_ge h))
    have hc := card_le_card hsub
    rw [card_range] at hc
    exact (show (((P.filter fun p => p ≤ X).card : ℕ) : ℝ) ≤ K by exact_mod_cast hc).trans
      (le_add_of_nonneg_left (by positivity))

private noncomputable def largePrime (K m X p : ℕ) : ℝ :=
  if K ≤ p ∧ m*p ≤ X then 1 else 0

private theorem largePrime_sum {δ : ℝ} (hd : 0 < δ) {K : ℕ}
    (hK : ∀ n : ℕ, K ≤ n → (Nat.primeCounting n : ℝ) ≤ δ * n)
    {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) {m : ℕ} (hm : 0 < m) (X : ℕ) :
    ∑ p ∈ P, largePrime K m X p ≤ δ * ((X : ℝ) / m) := by
  let S := P.filter fun p => K ≤ p ∧ m*p ≤ X
  have hx : ∀ p ∈ S, p ≤ X / m := by
    intro p h
    exact (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact (mem_filter.mp h).2.2)
  have he : ∑ p ∈ P, largePrime K m X p = (S.card : ℝ) := by
    simpa only [largePrime, S] using
      (sum_boole (R := ℝ) (fun p => K ≤ p ∧ m*p ≤ X) P)
  rw [he]
  rcases S.eq_empty_or_nonempty with e | ⟨p,hpS⟩
  · rw [e,card_empty,Nat.cast_zero]
    positivity
  refine (prime_card hp (filter_subset _ _) hx).trans
    ((hK _ ((mem_filter.mp hpS).2.1.trans (hx p hpS))).trans ?_)
  apply mul_le_mul_of_nonneg_left _ hd.le
  rw [le_div_iff₀ (by exact_mod_cast hm : 0 < (m : ℝ))]
  exact_mod_cast Nat.div_mul_le_self X m

private theorem rotate_sum (P : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, f q r p) = ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, f p q r := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

-- Rotate any prime above the cutoff into the last coordinate. All tuples
-- entirely below the cutoff contribute a constant independent of P and T.
theorem errors (ε : ℝ) (he : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Finset ℕ) (T : ℕ → ℕ), (∀ p ∈ P, Nat.Prime p) →
      dens P ≤ 2 → err₂ P T + err₃ P T ≤ ε * mass P T + C := by
  let δ := ε / 8
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK⟩ := prime_cutoff hd
  refine ⟨(K : ℝ)^2 + (K : ℝ)^3, by positivity, fun P T hp hden => ?_⟩
  let s : ℕ → ℝ := fun p => if p < K then 1 else 0
  let f : ℕ → ℕ → ℝ := fun p q => largePrime K p (T p) q
  let g : ℕ → ℕ → ℕ → ℝ := fun p q r => largePrime K (p*q) (T p) r
  have hs (p : ℕ) : 0 ≤ s p := by unfold s; split <;> norm_num
  have hf (p q : ℕ) : 0 ≤ f p q := by unfold f largePrime; split <;> norm_num
  have hg (p q r : ℕ) : 0 ≤ g p q r := by unfold g largePrime; split <;> norm_num
  have hS : ∑ p ∈ P, s p ≤ (K : ℝ) := by
    change (∑ p ∈ P, if p < K then (1 : ℝ) else 0) ≤ _
    rw [sum_boole]
    have sub : (P.filter fun p => p < K) ⊆ range K :=
      fun _ h => mem_range.mpr (mem_filter.mp h).2
    have hc := card_le_card sub
    rw [card_range] at hc
    exact_mod_cast hc
  have hS0 : 0 ≤ ∑ p ∈ P, s p := sum_nonneg fun _ _ => hs _
  have hF : (∑ p ∈ P, ∑ q ∈ P, f p q) ≤ δ * mass P T := by
    rw [mass, mul_sum]
    exact sum_le_sum fun p h => largePrime_sum hd hK hp (hp p h).pos (T p)
  have hM : 0 ≤ mass P T := by unfold mass; exact sum_nonneg fun _ _ => by positivity
  have hG : (∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, g p q r) ≤ δ * mass P T * 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hden (mul_nonneg hd.le hM))
    rw [mass,mul_sum,dens,sum_mul_sum]
    refine sum_le_sum fun p h => sum_le_sum fun q hq => ?_
    refine (largePrime_sum hd hK hp (Nat.mul_pos (hp p h).pos (hp q hq).pos) (T p)).trans ?_
    rw [Nat.cast_mul, div_mul_eq_div_div, mul_one_div, mul_div_assoc]
  have h2 : err₂ P T ≤ (K : ℝ)^2 + δ * mass P T + δ * mass P T := by
    calc
      err₂ P T ≤ ∑ p ∈ P, ∑ q ∈ P, (s p * s q + f p q + f q p) := by
        refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
        have h0 := mul_nonneg (hs p) (hs q)
        have h1 := hf p q
        have h2 := hf q p
        split
        · rename_i h
          obtain ⟨hpt,hqt⟩ := le_min_iff.mp h
          by_cases hp' : K ≤ p
          · have heq : f q p = 1 := if_pos ⟨hp',by rwa [mul_comm]⟩
            linarith
          by_cases hq' : K ≤ q
          · have heq : f p q = 1 := if_pos ⟨hq',hpt⟩
            linarith
          have hsp : s p = 1 := if_pos (lt_of_not_ge hp')
          have hsq : s q = 1 := if_pos (lt_of_not_ge hq')
          rw [hsp,hsq]; linarith
        · exact add_nonneg (add_nonneg h0 h1) h2
      _ ≤ _ := by
        simp only [sum_add_distrib]
        have hs2 := pow_le_pow_left₀ hS0 hS 2
        rw [sq (∑ p ∈ P, s p),sum_mul_sum] at hs2
        have hr : (∑ p ∈ P, ∑ q ∈ P, f q p) = (∑ p ∈ P, ∑ q ∈ P, f p q) := sum_comm
        exact add_le_add (add_le_add hs2 hF) (hr.le.trans hF)
  have h3 : err₃ P T ≤ (K : ℝ)^3 + δ * mass P T * 2 +
      δ * mass P T * 2 + δ * mass P T * 2 := by
    calc
      err₃ P T ≤ ∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P,
          (s p * s q * s r + g p q r + g q r p + g r p q) := by
        refine sum_le_sum fun p _ => sum_le_sum fun q _ => sum_le_sum fun r _ => ?_
        have h0 := mul_nonneg (mul_nonneg (hs p) (hs q)) (hs r)
        have h1 := hg p q r
        have h2' := hg q r p
        have h3' := hg r p q
        split
        · rename_i h
          obtain ⟨hpq,hrt⟩ := le_min_iff.mp h
          obtain ⟨hpt,hqt⟩ := le_min_iff.mp hpq
          by_cases hp' : K ≤ p
          · have heq : g q r p = 1 := if_pos ⟨hp',by rw [show q*r*p=p*q*r by ring]; exact hqt⟩
            linarith
          by_cases hq' : K ≤ q
          · have heq : g r p q = 1 := if_pos ⟨hq',by rw [show r*p*q=p*q*r by ring]; exact hrt⟩
            linarith
          by_cases hr' : K ≤ r
          · have heq : g p q r = 1 := if_pos ⟨hr',hpt⟩
            linarith
          have hsp : s p = 1 := if_pos (lt_of_not_ge hp')
          have hsq : s q = 1 := if_pos (lt_of_not_ge hq')
          have hsr : s r = 1 := if_pos (lt_of_not_ge hr')
          rw [hsp,hsq,hsr]; linarith
        · exact add_nonneg (add_nonneg (add_nonneg h0 h1) h2') h3'
      _ ≤ _ := by
        simp only [sum_add_distrib]
        have hs3 := pow_le_pow_left₀ hS0 hS 3
        rw [pow_succ,sq (∑ p ∈ P, s p),sum_mul_sum] at hs3
        simp only [sum_mul] at hs3
        simp only [mul_sum] at hs3
        have hr := (rotate_sum P g).le.trans hG
        have hr' := (rotate_sum P (fun p q r => g q r p)).le.trans hr
        exact add_le_add (add_le_add (add_le_add hs3 hG) hr) hr'
  unfold δ at h2 h3
  linarith only [h2,h3]

end Progressions

open Finset

namespace Progressions

private theorem score_split (P : Finset ℕ) (T : ℕ → ℕ) (Y : ℕ) :
    score (cover P T) = score ((cover P T).filter fun n => n ≤ Y) +
      score ((P.filter fun p => Y < T p).biUnion fun p => seg Y (T p) p) := by
  have eq : ((P.filter fun p => Y < T p).biUnion fun p => seg Y (T p) p) =
      (cover P T).filter (fun n => ¬ n ≤ Y) := by
    ext n
    simp only [cover, seg, mem_biUnion, mem_filter, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨p,⟨hp,_⟩,⟨hl,hh⟩,hd⟩
      exact ⟨⟨p,hp,⟨by omega,hh⟩,hd⟩,by omega⟩
    · rintro ⟨⟨p,hp,⟨_,hh⟩,hd⟩,hl⟩
      exact ⟨p,⟨hp,by omega⟩,⟨by omega,hh⟩,hd⟩
  rw [eq]
  generalize cover P T = A
  have commute (f : ℕ → Prop) [DecidablePred f] :
      blue (A.filter f) = (blue A).filter f := by
    ext n
    simp only [blue, mem_filter]; tauto
  unfold score
  rw [commute,commute]
  have ha := card_filter_add_card_filter_not (s := A) (fun n => n ≤ Y)
  have hb := card_filter_add_card_filter_not (s := blue A) (fun n => n ≤ Y)
  rw [← ha,← hb,Nat.cast_add,Nat.cast_add]
  ring

private theorem mass_part (P S : Finset ℕ) (T : ℕ → ℕ) (Y : ℕ) (hs : S ⊆ P) :
    mass S (fun p => T p - Y) ≤ mass (P.filter fun p => Y < T p) (fun p => T p - Y) := by
  unfold mass
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)) ?_
  apply le_of_eq
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro p hp hn
  have h : T p ≤ Y := le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
  simp [Nat.sub_eq_zero_of_le h]

private theorem mass_split (R : Finset ℕ) (T : ℕ → ℕ) (Y : ℕ) (hd : dens R ≤ 2) :
    mass R T ≤ mass R (fun p => T p - Y) + 2 * Y := by
  have h : mass R T ≤ mass R (fun p => T p - Y) + (Y:ℝ) * dens R := by
    unfold mass dens
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [mul_one_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show T p ≤ T p - Y + Y by omega))
      (Nat.cast_nonneg _)
  linarith only [h,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) Y)]

theorem dominance : ∃ C : ℕ, ∀ (P : Finset ℕ) (T : ℕ → ℕ),
    (∀ p ∈ P, Nat.Prime p ∧ p ≠ 3 ∧ p ∣ T p) →
    1001 * ((cover P T).filter (fun n => 3 ∣ n)).card ≤
      1000 * ((cover P T).filter (fun n => ¬ 3 ∣ n)).card + C := by
  obtain ⟨C,hC,hcount⟩ := small_count 0.0000001 (by norm_num)
  obtain ⟨D,hD,herr⟩ := errors 0.0000001 (by norm_num)
  obtain ⟨B,hB⟩ := exists_nat_gt (1000 * (4*C + 3*D))
  refine ⟨B,fun P T hp => ?_⟩
  obtain ⟨Y,hd,hcut⟩ := cutoff P T (fun p h => (hp p h).1)
  let R := P.filter fun p => Y < T p
  have hR : ∀ p ∈ R, Nat.Prime p ∧ p ≠ 3 ∧ p ∣ T p ∧ Y < T p := by
    intro p h
    obtain ⟨hpP,hy⟩ := mem_filter.mp h
    obtain ⟨h1,h2,h3⟩ := hp p hpP
    exact ⟨h1,h2,h3,hy⟩
  have hrp : ∀ p ∈ R, Nat.Prime p := fun p h => (hR p h).1
  have hr2 : dens R ≤ 2 := hd.trans (by norm_num)
  let M := mass R (fun p => T p - Y)
  have hm : 0 ≤ M := by unfold M mass; exact sum_nonneg fun _ _ => by positivity
  have hy : 0 ≤ (Y:ℝ) := Nat.cast_nonneg _
  have ht : score (R.biUnion fun p => seg Y (T p) p) ≥
      0.009 * M - 0.001 * Y - 3*C - 2*D := by
    unfold M at hm ⊢
    linarith only [tail R T Y hR hd, hcount R Y hrp, herr R T hrp hr2,
      mass_split R T Y hr2,hm,hy]
  have hh : score ((cover P T).filter fun n => n ≤ Y) ≥
      0.008 * Y - C - 0.0001 * M - D := by
    by_cases h0 : Y = 0
    · have he : ((cover P T).filter fun n => n ≤ Y) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro n hn
        obtain ⟨hc,hnY⟩ := mem_filter.mp hn
        obtain ⟨p,_,h⟩ := mem_biUnion.mp hc
        have h1 := (mem_Icc.mp (mem_filter.mp h).1).1
        omega
      rw [he,h0]
      norm_num [score,blue]
      linarith only [hC,hD,hm]
    obtain ⟨S,hs,hts,hl,hu⟩ := hcut.resolve_left h0
    have hsp : ∀ p ∈ S, Nat.Prime p := fun p h => (hp p (hs h)).1
    have hc := hcount S (10001*Y) hsp
    push_cast at hc
    have he := herr S (fun _ => Y) hsp (hu.trans (by norm_num))
    have h3 : 0 ≤ err₃ S (fun _ => Y) := by
      unfold err₃
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
        split <;> norm_num
    have hes : mass S (fun _ => Y) ≤ 2 * (Y:ℝ) := by
      have heq : mass S (fun _ => Y) = (Y:ℝ) * dens S := by
        simp only [mass,dens,mul_sum,mul_one_div]
      linarith only [heq,mul_le_mul_of_nonneg_left hu hy,hy]
    have hsm : mass S (fun p => T p - Y) ≤ M := mass_part P S T Y hs
    linarith only [head_bound P S T Y (Nat.pos_of_ne_zero h0) hp hs hts hl hu,
      hc,he,h3,hes,hsm,hy]
  have total : score (cover P T) ≥ -(4*C + 3*D) := by
    rw [score_split P T Y]
    change score ((cover P T).filter fun n => n ≤ Y) +
      score (R.biUnion fun p => seg Y (T p) p) ≥ _
    linarith only [hh,ht,hm,hy]
  let A := cover P T
  have ha : ((blue A).card : ℝ) + (red A).card = A.card := by
    exact_mod_cast partition_count A
  have h : 1001 * ((blue A).card : ℝ) ≤ 1000 * ((red A).card : ℝ) + B := by
    change score A ≥ _ at total
    unfold score at total
    linarith only [ha,total,hB]
  exact_mod_cast h

end Progressions

namespace Progressions

open OMA.S_oeis_a353006 OMA.R_oeis_a353006_R1 Finset

-- Prefix and recurrence identities adapted from vick33's reduction R1.
private theorem append_step (n : ℕ) : pre (n+1) = pre n ++ [a n] := rfl

private theorem length_step (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [append_step, ih]

private theorem index_before {x n : ℕ} (h : x ∈ pre n) : ∃ k < n, a k = x := by
  induction n with
  | zero => simp [pre] at h
  | succ n ih =>
    rw [append_step, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨k,hk,he⟩ := ih h
      exact ⟨k, by omega, he⟩
    · exact ⟨n, by omega, h.symm⟩

private noncomputable def trigger (n : ℕ) :=
  (a (n+1) + a n) * Nat.dist (a (n+1)) (a n)

private theorem greedy_rule (n : ℕ) :
    a (n+2) = sInf {m : ℕ | 0 < m ∧ m ∉ pre (n+2) ∧ 1 < Nat.gcd m (trigger n)} := by
  have h0 : pre (n+2) ≠ [] := by
    intro h
    simpa [h] using length_step (n+2)
  have h1 : pre (n+2) ≠ [1] := by
    intro h
    have := length_step (n+2)
    rw [h] at this
    simp at this
  have hl : (pre (n+2)).getLastD 0 = a (n+1) := by
    rw [show n+2=(n+1)+1 by omega, append_step, List.getLastD_concat]
  have hp : (pre (n+2)).dropLast.getLastD 0 = a n := by
    rw [show n+2=(n+1)+1 by omega, append_step, List.dropLast_concat,
      append_step, List.getLastD_concat]
  change OMA.S_oeis_a353006.next (pre (n+2)) = _
  rw [OMA.S_oeis_a353006.next, if_neg h0, if_neg h1, hl, hp]
  rfl

-- An active prime witnessing this choice certifies a whole initial
-- segment of its positive multiples in the prefix through n+2.
private theorem segment_witness (n : ℕ) (h : ¬ (3 ∣ a (n+1) ↔ 3 ∣ a n)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ p ∣ a (n+2) ∧
      ∀ m : ℕ, 0 < m → m ≤ a (n+2) → p ∣ m → ∃ k ≤ n+2, a k = m := by
  let S := {m : ℕ | 0 < m ∧ m ∉ pre (n+2) ∧ 1 < Nat.gcd m (trigger n)}
  have he : a (n+2) = sInf S := greedy_rule n
  have hs : S.Nonempty := by
    by_contra empty
    have hz := Set.not_nonempty_iff_eq_empty.mp empty
    have ha := (pos_fresh (n+2)).1
    rw [he, hz, Nat.sInf_empty] at ha
    exact lt_irrefl _ ha
  have hm : a (n+2) ∈ S := he.symm ▸ Nat.sInf_mem hs
  have hg : 1 < Nat.gcd (a (n+2)) (trigger n) := hm.2.2
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hg.ne'
  have ht : p ∣ trigger n := dvd_trans hd (Nat.gcd_dvd_right _ _)
  have h3 : p ≠ 3 := by
    rintro rfl
    have hsquare := (dvd_trigger_iff 3 (a (n+1)) (a n)).mp ht
    apply h
    change a (n+1)^2 % 3 = a n^2 % 3 at hsquare
    rw [Nat.pow_mod, Nat.pow_mod (a n)] at hsquare
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    have hx : a (n+1)%3 = 0 ∨ a (n+1)%3 = 1 ∨ a (n+1)%3 = 2 := by omega
    have hy : a n%3 = 0 ∨ a n%3 = 1 ∨ a n%3 = 2 := by omega
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
      simp [hx,hy] at hsquare ⊢
  refine ⟨p, hp, h3, dvd_trans hd (Nat.gcd_dvd_left _ _), ?_⟩
  intro m hm0 hle hdiv
  rcases hle.eq_or_lt with heq | hlt
  · exact ⟨n+2, le_rfl, heq.symm⟩
  have hpre : m ∈ pre (n+2) := by
    by_contra hf
    have hmS : m ∈ S := ⟨hm0, hf, hp.one_lt.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm0) (Nat.dvd_gcd hdiv ht))⟩
    exact hlt.not_ge (he.trans_le (Nat.sInf_le hmS))
  obtain ⟨k,hk,heq⟩ := index_before hpre
  exact ⟨k,hk.le,heq⟩

-- Pick the divisible term of each consecutive pair. Only these terms
-- need witnesses. All other members of their segments fit in the prefix.
private theorem recur_three : H2 := by
  classical
  intro N
  by_contra absent
  have halt (n : ℕ) (hn : N ≤ n) : ¬ (3 ∣ a (n+1) ↔ 3 ∣ a n) :=
    fun h => absent ⟨n, hn, h⟩
  obtain ⟨C, hC⟩ := dominance
  let M := 1000 * (N+2) + C + 1
  let j (k : ℕ) := if 3 ∣ a (N+2*k+2) then N+2*k else N+2*k+1
  have jbounds (k : ℕ) : N+2*k ≤ j k ∧ j k ≤ N+2*k+1 := by
    unfold j
    split <;> omega
  let f (k : ℕ) := a (j k+2)
  have hd (k : ℕ) : 3 ∣ f k := by
    unfold f j
    split
    · assumption
    · rename_i h
      by_contra h'
      exact halt (N+2*k+2) (by omega) (iff_of_false h' h)
  have hinj : Function.Injective f := by
    intro k l e
    have eq : j k+2 = j l+2 := sequence_injective e
    have := jbounds k
    have := jbounds l
    omega
  choose q hq using fun k => segment_witness (j k)
    (halt _ (by have := jbounds k; omega))
  let P := (range M).image q
  let I (p : ℕ) := (range M).filter fun k => q k = p
  let T (p : ℕ) := (I p).sup f
  have top (p : ℕ) (hp : p ∈ P) : ∃ k < M, q k = p ∧ f k = T p := by
    obtain ⟨k,hk,hkp⟩ := mem_image.mp hp
    have hI : (I p).Nonempty := ⟨k, mem_filter.mpr ⟨hk,hkp⟩⟩
    obtain ⟨l,hl,he⟩ := Finset.sup_mem_of_nonempty (f := f) hI
    obtain ⟨hlM,hlp⟩ := mem_filter.mp hl
    exact ⟨l,mem_range.mp hlM,hlp,he⟩
  have valid (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 3 ∧ p ∣ T p := by
    obtain ⟨k,_,hkp,he⟩ := top p hp
    rw [← he, ← hkp]
    exact ⟨(hq k).1,(hq k).2.1,(hq k).2.2.1⟩
  have hsmall : (cover P T).card ≤ N+2+2*M := by
    have hs : cover P T ⊆ (range (N+2+2*M)).image a := by
      intro m hm
      obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hm
      obtain ⟨hmt,hpm⟩ := mem_filter.mp hm
      obtain ⟨hm0,hle⟩ := mem_Icc.mp hmt
      obtain ⟨k,hk,hkp,he⟩ := top p hp
      obtain ⟨r,hr,her⟩ := (hq k).2.2.2 m hm0 (hle.trans_eq he.symm)
        (by rw [hkp]; exact hpm)
      have := jbounds k
      exact mem_image.mpr ⟨r,mem_range.mpr (by omega),her⟩
    exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)
  have hlarge : M ≤ ((cover P T).filter (fun m => 3 ∣ m)).card := by
    rw [← card_range M]
    refine card_le_card_of_injOn f ?_ hinj.injOn
    intro k hk
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨q k, mem_image_of_mem q hk,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨(pos_fresh _).1, ?_⟩, (hq k).2.2.1⟩⟩, hd k⟩
    exact Finset.le_sup (f := f) (show k ∈ I (q k) from mem_filter.mpr ⟨hk,rfl⟩)
  have htotal := Finset.card_filter_add_card_filter_not (s := cover P T) (fun m => 3 ∣ m)
  have hbalance := hC P T valid
  unfold M at hlarge hsmall
  omega

end Progressions

theorem OMA.solution : OMA.R_oeis_a353006_R1.H2 := by
  exact Progressions.recur_three
