import OMAReductions.R_oeis_a279143_R2

/-!
Reduction of oeis-a279143.R2.H2. Credit: @jq-Qin.

The six residues in the parent reduction come from the earlier work of
@sjortiz and @i-qedaudit. We isolate three off-axis inputs to a 24-cell
region. The inner sites alternate with period two and the cross centred at
(7,0) uses period three. A dark cell stays dark if any one neighbour is on.
This is why no values of the other exterior cells are required.
-/

namespace OMA.R_oeis_a279143_R2_H2_R1

open OMA.S_oeis_a279143
open OMA.R_oeis_a279143_R2

def H1 : Prop := ∀ t : ℕ, 18 ≤ t → t % 6 = 2 → cell 137 t 6 2 = true

def H2 : Prop := ∀ t : ℕ, 18 ≤ t → t % 6 = 5 → cell 137 t 7 3 = true

def H3 : Prop := ∀ t : ℕ, 18 ≤ t → t % 3 = 2 → cell 137 t 9 1 = true

lemma swap (n : ℕ) (x y : ℤ) : cell 137 n x y = cell 137 n y x := by
  induction n generalizing x y with
  | zero => simp only [cell, and_comm]
  | succ n ih =>
    simp only [cell]
    rw [ih x y, ih (x+1) y, ih (x-1) y, ih x (y+1), ih x (y-1)]
    ac_rfl

lemma reflect (t : ℕ) (x : ℤ) : cell 137 t x (-1) = cell 137 t x 1 := by
  rw [swap, mirrorX, swap t 1]

lemma update (n : ℕ) (x y : ℤ) {c r l u d v : Bool}
    (hc : cell 137 n x y = c)
    (hr : cell 137 n (x+1) y = r) (hl : cell 137 n (x-1) y = l)
    (hu : cell 137 n x (y+1) = u) (hd : cell 137 n x (y-1) = d)
    (hv : (137:ℕ).testBit (c.toNat + 2 * (r.toNat + l.toNat + u.toNat + d.toNat)) = v) :
    cell 137 (n+1) x y = v := by
  simp only [cell, hc, hr, hl, hu, hd, hv]

lemma staysDark (n : ℕ) (x y : ℤ)
    (hc : cell 137 n x y = false)
    (hlit : cell 137 n (x+1) y = true ∨ cell 137 n (x-1) y = true ∨
      cell 137 n x (y+1) = true ∨ cell 137 n x (y-1) = true) :
    cell 137 (n+1) x y = false := by
  simp only [cell, hc]
  generalize cell 137 n (x+1) y = r at *
  generalize cell 137 n (x-1) y = l at *
  generalize cell 137 n x (y+1) = u at *
  generalize cell 137 n x (y-1) = d at *
  cases r <;> cases l <;> cases u <;> cases d <;> first | rfl | simp at hlit

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
lemma start :
    cell 137 18 0 0 = decide (18 % 2 = 0) ∧
    cell 137 18 1 0 = false ∧
    cell 137 18 2 0 = decide (18 % 2 = 0) ∧
    cell 137 18 3 0 = false ∧
    cell 137 18 4 0 = decide (18 % 2 = 0) ∧
    cell 137 18 5 0 = false ∧
    cell 137 18 6 0 = decide (18 % 3 ≠ 2) ∧
    cell 137 18 7 0 = decide (18 % 3 = 0) ∧
    cell 137 18 8 0 = decide (18 % 3 ≠ 2) ∧
    cell 137 18 9 0 = false ∧
    cell 137 18 1 1 = decide (18 % 2 = 1) ∧
    cell 137 18 2 1 = false ∧
    cell 137 18 3 1 = decide (18 % 2 = 1) ∧
    cell 137 18 4 1 = false ∧
    cell 137 18 5 1 = decide (18 % 2 = 1) ∧
    cell 137 18 6 1 = false ∧
    cell 137 18 7 1 = decide (18 % 3 ≠ 2) ∧
    cell 137 18 8 1 = false ∧
    cell 137 18 3 2 = false ∧
    cell 137 18 4 2 = decide (18 % 2 = 0) ∧
    cell 137 18 5 2 = false ∧
    cell 137 18 7 2 = false ∧
    cell 137 18 3 3 = decide (18 % 2 = 1) ∧
    cell 137 18 4 3 = false := by

  -- Each number packs the nonnegative quadrant of a time slice.
  -- Row y starts at bit 28*y. At time t we need just x+y+t ≤ 27.
  let slices : List ℕ := [
    1,
    1412006995134516590288408736216628474405012476547211491557987484758399860655966531507766058383370755738563135559858568625551112401751562723109187677889328444313055146689981161187807990938879626041914601064683664511598588,
    72057594037927941,
    19595533461626521297255353551656060695565670878126755698994502851695285470467557557946531565420549777214497482733781672314275940107613542860836959273581176559268156959908462905006951070679890472881618928,
    5192296858534827700588090367148053,
    271942655361380754248314860927694123987142666961185850912831358401556900862111009724943638330160036415052114449255905474976346138210791287548829515129837463270860315706717676119185686464,
    374144419156711173021627648535134048331634759958613,
    3773962466998858542703771680844245295193587860243881344957541634798593733508984128867997353137254074249175495620307882693237380997385589617765395856006550769928039825152,
    26959946667150640168811434243730803695264812300487734646805165506909,
    52374250311666128192330689217818336034149071803787697034736925910650053493773129593305933310521604319181690568771999196544967283663544889291129305431060,
    1942668892225729205719195443443973786495685873606722261413611152415707733089088177473,
    726838732418662705652294259398270793089816752362369199642382260531550358222616834134505912381180997683896978257980851009188456556523548,
    139984046386112765102509034761257404460945061865005359863745432949603463745256781967887594344878708181,
    10086913661430349887042290403288190448247187732131398798186946684280247145539796442342840367569431506883114916871422272,
    139984047429075184985765968826746188624697423657326214392558962434228924208625714546483201604136735765,
    7770675583376927465302323041037124771678676150296022433722025947998793926870357246400,
    521481211884297330310451301951996252673157178162559838365452183922670774203499808438725119317,
    1942668906699740225583987138238914162223580480775563729364765804625982375042851275776,
    26959946968451524963949798685065883515118200684318657306922202431957]
  let b (t : ℕ) (x y : ℤ) : Bool :=
    (slices.getD t 0).testBit (x.natAbs + 28*y.natAbs)
  have init : ∀ x : ℕ, x < 28 → ∀ y : ℕ, y < 28-x →
      decide ((x : ℤ) = 0 ∧ (y : ℤ) = 0) = b 0 x y := by
    unfold b slices
    decide +kernel
  have step : ∀ t : ℕ, t < 18 → ∀ x : ℕ, x < 27-t → ∀ y : ℕ, y < 27-t-x →
      (137:ℕ).testBit ((b t x y).toNat + 2 * ((b t (x+1) y).toNat +
        (b t ((x:ℤ)-1) y).toNat + (b t x (y+1)).toNat + (b t x ((y:ℤ)-1)).toNat)) =
      b (t+1) x y := by
    unfold b slices
    decide +kernel
  have grid (t : ℕ) (ht : t ≤ 18) (x y : ℕ) (hxy : x+y+t ≤ 27) :
      cell 137 t x y = b t x y := by
    induction t generalizing x y with
    | zero => exact init x (by omega) y (by omega)
    | succ t ih =>
      have prev (i j : ℤ) (h : i.natAbs + j.natAbs + t ≤ 27) :
          cell 137 t i j = b t i j := by
        have hc := ih (by omega) i.natAbs j.natAbs h
        simp only [b, Int.natAbs_natCast] at hc
        rw [Int.natCast_natAbs, Int.natCast_natAbs] at hc
        have refl (a k : ℤ) : cell 137 t |a| k = cell 137 t a k := by
          rcases le_total 0 a with ha | ha
          · rw [abs_of_nonneg ha]
          rw [abs_of_nonpos ha, mirrorX]
        rw [refl, swap, refl, swap] at hc
        exact hc
      exact update t x y (prev _ _ (by omega)) (prev _ _ (by omega)) (prev _ _ (by omega))
        (prev _ _ (by omega)) (prev _ _ (by omega)) (step t (by omega) x (by omega) y (by omega))
  refine ⟨(grid 18 (by decide) 0 0 (by decide)).trans ?_,
    (grid 18 (by decide) 1 0 (by decide)).trans ?_,
    (grid 18 (by decide) 2 0 (by decide)).trans ?_,
    (grid 18 (by decide) 3 0 (by decide)).trans ?_,
    (grid 18 (by decide) 4 0 (by decide)).trans ?_,
    (grid 18 (by decide) 5 0 (by decide)).trans ?_,
    (grid 18 (by decide) 6 0 (by decide)).trans ?_,
    (grid 18 (by decide) 7 0 (by decide)).trans ?_,
    (grid 18 (by decide) 8 0 (by decide)).trans ?_,
    (grid 18 (by decide) 9 0 (by decide)).trans ?_,
    (grid 18 (by decide) 1 1 (by decide)).trans ?_,
    (grid 18 (by decide) 2 1 (by decide)).trans ?_,
    (grid 18 (by decide) 3 1 (by decide)).trans ?_,
    (grid 18 (by decide) 4 1 (by decide)).trans ?_,
    (grid 18 (by decide) 5 1 (by decide)).trans ?_,
    (grid 18 (by decide) 6 1 (by decide)).trans ?_,
    (grid 18 (by decide) 7 1 (by decide)).trans ?_,
    (grid 18 (by decide) 8 1 (by decide)).trans ?_,
    (grid 18 (by decide) 3 2 (by decide)).trans ?_,
    (grid 18 (by decide) 4 2 (by decide)).trans ?_,
    (grid 18 (by decide) 5 2 (by decide)).trans ?_,
    (grid 18 (by decide) 7 2 (by decide)).trans ?_,
    (grid 18 (by decide) 3 3 (by decide)).trans ?_,
    (grid 18 (by decide) 4 3 (by decide)).trans ?_⟩
  all_goals unfold b slices
  all_goals decide +kernel


set_option maxHeartbeats 2400000 in
lemma orbit (u : H1) (v : H2) (w : H3) (n : ℕ) (hn : 18 ≤ n) :
    cell 137 n 0 0 = decide (n % 2 = 0) ∧
    cell 137 n 1 0 = false ∧
    cell 137 n 2 0 = decide (n % 2 = 0) ∧
    cell 137 n 3 0 = false ∧
    cell 137 n 4 0 = decide (n % 2 = 0) ∧
    cell 137 n 5 0 = false ∧
    cell 137 n 6 0 = decide (n % 3 ≠ 2) ∧
    cell 137 n 7 0 = decide (n % 3 = 0) ∧
    cell 137 n 8 0 = decide (n % 3 ≠ 2) ∧
    cell 137 n 9 0 = false ∧
    cell 137 n 1 1 = decide (n % 2 = 1) ∧
    cell 137 n 2 1 = false ∧
    cell 137 n 3 1 = decide (n % 2 = 1) ∧
    cell 137 n 4 1 = false ∧
    cell 137 n 5 1 = decide (n % 2 = 1) ∧
    cell 137 n 6 1 = false ∧
    cell 137 n 7 1 = decide (n % 3 ≠ 2) ∧
    cell 137 n 8 1 = false ∧
    cell 137 n 3 2 = false ∧
    cell 137 n 4 2 = decide (n % 2 = 0) ∧
    cell 137 n 5 2 = false ∧
    cell 137 n 7 2 = false ∧
    cell 137 n 3 3 = decide (n % 2 = 1) ∧
    cell 137 n 4 3 = false := by
  induction n, hn using Nat.le_induction with
  | base => exact start
  | succ n hn ih =>
    obtain ⟨h00, h10, h20, h30, h40, h50, h60, h70, h80, h90, h11, h21, h31, h41, h51, h61, h71, h81, h32, h42, h52, h72, h33, h43⟩ := ih
    have a0 := (swap n 0 1).trans h10
    have a1 := (swap n 1 2).trans h21
    have a2 := (swap n 2 3).trans h32
    have a3 := (swap n 3 4).trans h43
    have n0 := (mirrorX n 1 0).trans h10
    have m0 := (reflect n 0).trans a0
    have m2 := (reflect n 2).trans h21
    have m4 := (reflect n 4).trans h41
    have m6 := (reflect n 6).trans h61
    have m7 := (reflect n 7).trans h71
    have m8 := (reflect n 8).trans h81
    have par : (n % 2 = 0 ∧ (n+1) % 2 = 1) ∨ (n % 2 = 1 ∧ (n+1) % 2 = 0) := by omega
    have tri : (n % 3 = 0 ∧ (n+1) % 3 = 1) ∨ (n % 3 = 1 ∧ (n+1) % 3 = 2) ∨
        (n % 3 = 2 ∧ (n+1) % 3 = 0) := by omega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · refine update n 0 0 h00 h10 n0 a0 m0 ?_
      rcases par with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark n 1 0 h10 ?_
      by_cases b0 : n % 2 = 0
      · exact Or.inr (Or.inl (h00.trans (decide_eq_true (b0))))
      exact Or.inr (Or.inr (Or.inl (h11.trans (decide_eq_true (by omega)))))
    · refine update n 2 0 h20 h30 h10 h21 m2 ?_
      rcases par with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark n 3 0 h30 ?_
      by_cases b0 : n % 2 = 0
      · exact Or.inr (Or.inl (h20.trans (decide_eq_true (b0))))
      exact Or.inr (Or.inr (Or.inl (h31.trans (decide_eq_true (by omega)))))
    · refine update n 4 0 h40 h50 h30 h41 m4 ?_
      rcases par with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark n 5 0 h50 ?_
      by_cases b0 : n % 2 = 0
      · exact Or.inr (Or.inl (h40.trans (decide_eq_true (b0))))
      exact Or.inr (Or.inr (Or.inl (h51.trans (decide_eq_true (by omega)))))
    · refine update n 6 0 h60 h70 h50 h61 m6 ?_
      rcases tri with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine update n 7 0 h70 h80 h60 h71 m7 ?_
      rcases tri with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine update n 8 0 h80 h90 h70 h81 m8 ?_
      rcases tri with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark n 9 0 h90 ?_
      by_cases b0 : n % 3 ≠ 2
      · exact Or.inr (Or.inl (h80.trans (decide_eq_true (b0))))
      exact Or.inr (Or.inr (Or.inl (w n hn (by omega))))
    · refine update n 1 1 h11 h21 a0 a1 h10 ?_
      rcases par with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark n 2 1 h21 ?_
      by_cases b0 : n % 2 = 0
      · exact Or.inr (Or.inr (Or.inr (h20.trans (decide_eq_true (b0)))))
      exact Or.inr (Or.inl (h11.trans (decide_eq_true (by omega))))
    · refine update n 3 1 h31 h41 h21 h32 h30 ?_
      rcases par with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark n 4 1 h41 ?_
      by_cases b0 : n % 2 = 0
      · exact Or.inr (Or.inr (Or.inr (h40.trans (decide_eq_true (b0)))))
      exact Or.inr (Or.inl (h31.trans (decide_eq_true (by omega))))
    · refine update n 5 1 h51 h61 h41 h52 h50 ?_
      rcases par with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark n 6 1 h61 ?_
      by_cases b0 : n % 3 ≠ 2
      · exact Or.inr (Or.inr (Or.inr (h60.trans (decide_eq_true (b0)))))
      by_cases b1 : n % 2 = 1
      · exact Or.inr (Or.inl (h51.trans (decide_eq_true (b1))))
      exact Or.inr (Or.inr (Or.inl (u n hn (by omega))))
    · refine update n 7 1 h71 h81 h61 h72 h70 ?_
      rcases tri with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark n 8 1 h81 ?_
      by_cases b0 : n % 3 ≠ 2
      · exact Or.inr (Or.inr (Or.inr (h80.trans (decide_eq_true (b0)))))
      exact Or.inl (w n hn (by omega))
    · refine staysDark n 3 2 h32 ?_
      by_cases b0 : n % 2 = 0
      · exact Or.inl (h42.trans (decide_eq_true (b0)))
      exact Or.inr (Or.inr (Or.inr (h31.trans (decide_eq_true (by omega)))))
    · refine update n 4 2 h42 h52 h32 h43 h41 ?_
      rcases par with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark n 5 2 h52 ?_
      by_cases b0 : n % 2 = 0
      · exact Or.inr (Or.inl (h42.trans (decide_eq_true (b0))))
      exact Or.inr (Or.inr (Or.inr (h51.trans (decide_eq_true (by omega)))))
    · refine staysDark n 7 2 h72 ?_
      by_cases b0 : n % 3 ≠ 2
      · exact Or.inr (Or.inr (Or.inr (h71.trans (decide_eq_true (b0)))))
      by_cases b1 : n % 6 = 2
      · exact Or.inr (Or.inl (u n hn (b1)))
      exact Or.inr (Or.inr (Or.inl (v n hn (by omega))))
    · refine update n 3 3 h33 h43 a2 a3 h32 ?_
      rcases par with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark n 4 3 h43 ?_
      by_cases b0 : n % 2 = 0
      · exact Or.inr (Or.inr (Or.inr (h42.trans (decide_eq_true (b0)))))
      exact Or.inr (Or.inl (h33.trans (decide_eq_true (by omega))))


lemma lowBits (n : ℕ) (hn : 18 ≤ n) :
    a n % 1024 = (∑ i ∈ Finset.range 10,
      if cell 137 n (i : ℤ) 0 then (2 : ℤ) ^ i else 0) % 1024 := by
  let f (i : ℕ) : ℤ := if cell 137 n (i : ℤ) 0 then (2 : ℤ) ^ i else 0
  have h : a n = ∑ i ∈ Finset.range (n+1), f i := by
    unfold a
    rw [← Finset.sum_range_reflect (fun k : ℕ =>
      if cell 137 n ((k : ℤ) - n) 0 then (2 : ℤ) ^ (n - k) else 0) (n+1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp [f]
    simp only [show n - (n - i) = i by omega,
      show ((n - i : ℕ) : ℤ) - n = -(i : ℤ) by omega, mirrorX]
  have hd : (1024 : ℤ) ∣ ∑ i ∈ Finset.Ico 10 (n+1), f i := by
    apply Finset.dvd_sum
    intro i hi
    dsimp [f]
    split
    · exact pow_dvd_pow (2 : ℤ) (Finset.mem_Ico.mp hi).1
    · exact dvd_zero _
  rw [h, ← Finset.sum_range_add_sum_Ico f (show 10 ≤ n + 1 by omega), Int.add_emod,
    Int.emod_eq_zero_of_dvd hd, add_zero, Int.emod_emod]

lemma word (u : H1) (v : H2) (w : H3) (n : ℕ) (hn : 18 ≤ n) :
    a n % 1024 = ([469, 320, 21, 448, 341, 0] : List ℤ).getD (n % 6) 0 := by
  obtain ⟨h00, h10, h20, h30, h40, h50, h60, h70, h80, h90, _⟩ := orbit u v w n hn
  rw [lowBits n hn]
  norm_num [Finset.sum_range_succ, h00, h10, h20, h30, h40, h50, h60, h70, h80, h90]
  have phases :
      (n % 6 = 0 ∧ n % 3 = 0 ∧ n % 2 = 0) ∨
      (n % 6 = 1 ∧ n % 3 = 1 ∧ n % 2 = 1) ∨
      (n % 6 = 2 ∧ n % 3 = 2 ∧ n % 2 = 0) ∨
      (n % 6 = 3 ∧ n % 3 = 0 ∧ n % 2 = 1) ∨
      (n % 6 = 4 ∧ n % 3 = 1 ∧ n % 2 = 0) ∨
      (n % 6 = 5 ∧ n % 3 = 2 ∧ n % 2 = 1) := by omega
  rcases phases with ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ <;>
    rw [p, q, r] <;> decide

theorem main : H1 → H2 → H3 → OMA.R_oeis_a279143_R2.H2 := by
  intro u v w t ht
  rw [word u v w (t+8) (by omega),
    ← Int.emod_emod_of_dvd (a t) (by norm_num : (4 : ℤ) ∣ 1024),
    word u v w t (by omega)]
  have phases :
      (t % 6 = 0 ∧ (t+8) % 6 = 2) ∨
      (t % 6 = 1 ∧ (t+8) % 6 = 3) ∨
      (t % 6 = 2 ∧ (t+8) % 6 = 4) ∨
      (t % 6 = 3 ∧ (t+8) % 6 = 5) ∨
      (t % 6 = 4 ∧ (t+8) % 6 = 0) ∨
      (t % 6 = 5 ∧ (t+8) % 6 = 1) := by omega
  rcases phases with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ <;>
    rw [p, q] <;> decide

end OMA.R_oeis_a279143_R2_H2_R1
