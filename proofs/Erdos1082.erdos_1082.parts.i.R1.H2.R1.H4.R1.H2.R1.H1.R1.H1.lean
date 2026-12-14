import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H4_R1_H2_R1_H1_R1

/-!
# The 142 three-color base patterns

Minimize the base-three encoding over permutations of vertices and colors. For a partial assignment whose code is not minimal, a specified pair of permutations already gives a smaller code. The other branches end in one of 142 representatives.
-/

namespace Erdos1082Ten

open EuclideanGeometry

def colorCode (c : Fin 10 → Fin 3) : ℕ :=
  (c 0).val*19683+(c 1).val*6561+(c 2).val*2187+(c 3).val*729+(c 4).val*243+
  (c 5).val*81+(c 6).val*27+(c 7).val*9+(c 8).val*3+(c 9).val*1

def slot : Fin 5 → Fin 5 → Fin 10 :=
  ![![0,0,1,2,3],![0,0,4,5,6],![1,4,0,7,8],![2,5,7,0,9],![3,6,8,9,0]]

def permColors (c : Fin 10 → Fin 3) (p : Fin 5 → Fin 5) (s : Fin 3 → Fin 3) : Fin 10 → Fin 3 :=
  ![s (c (slot (p 0) (p 1))),s (c (slot (p 0) (p 2))),s (c (slot (p 0) (p 3))),
    s (c (slot (p 0) (p 4))),s (c (slot (p 1) (p 2))),s (c (slot (p 1) (p 3))),
    s (c (slot (p 1) (p 4))),s (c (slot (p 2) (p 3))),s (c (slot (p 2) (p 4))),
    s (c (slot (p 3) (p 4)))]

def minimalColor (c : Fin 10 → Fin 3) :=
  ∀ (p : Fin 5 → Fin 5) (s : Fin 3 → Fin 3),
    Function.Injective p → Function.Injective s → colorCode c ≤ colorCode (permColors c p s)

def baseCodes : List ℕ := [3440,3197,3233,3074,835,3072,3203,157,123,401,824,834,853,3194,3231,0,1,4,5,13,14,31,32,36,37,38,40,41,44,45,46,49,50,53,120,121,122,124,125,132,133,151,156,364,365,368,377,400,761,764,765,766,767,770,773,774,775,776,779,782,792,793,794,796,797,800,822,823,825,826,827,836,849,851,852,854,855,857,858,860,861,862,863,879,880,881,882,883,885,886,887,888,889,890,912,913,939,941,942,943,969,970,1062,1064,1070,1071,1072,1073,1075,1076,1079,1100,1106,1124,1125,1126,1127,1129,1130,1152,1153,1155,1157,1158,1159,1185,1212,1213,1395,1396,3048,3050,3075,3195,3206,3234,3236,3237,3399,3437,3801,3961]

lemma slot_symm (i j : Fin 5) : slot i j = slot j i := by decide +revert

lemma perm_slot (c : Fin 10 → Fin 3) (p : Fin 5 → Fin 5) (s : Fin 3 → Fin 3) (i j : Fin 5) (h : i ≠ j) :
    permColors c p s (slot i j) = s (c (slot (p i) (p j))) := by
  fin_cases i <;> fin_cases j <;>
    first | exact False.elim (h rfl) | rfl | exact congrArg (fun k => s (c k)) (slot_symm _ _)

lemma lookup_sym (k : Fin 5 → Fin 5 → Fin 3) (hs : ∀ i j, k i j = k j i) (i j : Fin 5) (h : i ≠ j) :
    (![k 0 1,k 0 2,k 0 3,k 0 4,k 1 2,k 1 3,k 1 4,k 2 3,k 2 4,k 3 4] : Fin 10 → Fin 3) (slot i j) = k i j := by
  fin_cases i <;> fin_cases j <;> first | exact False.elim (h rfl) | rfl | exact hs _ _

def realizes (B : Finset ℝ²) (D : Finset ℝ) (c : Fin 10 → Fin 3) :=
  ∃ (v : Fin 5 ≃ B) (r : Fin 3 ≃ D), ∀ i j : Fin 5, i ≠ j →
    (r (c (slot i j))).1 = dist (v i).1 (v j).1

lemma minimal_realization (B : Finset ℝ²) (D : Finset ℝ) (hB : B.card = 5) (hD : D.card = 3)
    (hBD : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dist x y ∈ D) : ∃ c, realizes B D c ∧ minimalColor c := by
  classical
  let V := (B.equivFinOfCardEq hB).symm
  let R := (D.equivFinOfCardEq hD).symm
  let k (i j : Fin 5) := if h : i ≠ j then R.symm ⟨dist (V i).1 (V j).1, hBD _ (V i).2 _ (V j).2
    (fun he => h (V.injective (Subtype.ext he)))⟩ else 0
  have sym (i j : Fin 5) : k i j = k j i := by
    by_cases he : i = j
    · subst j; rfl
    · have hf : j ≠ i := Ne.symm he
      simp only [k, dif_pos he, dif_pos hf]
      exact congrArg R.symm (Subtype.ext (dist_comm ..))
  let c₀ : Fin 10 → Fin 3 := ![k 0 1,k 0 2,k 0 3,k 0 4,k 1 2,k 1 3,k 1 4,k 2 3,k 2 4,k 3 4]
  let L := Finset.univ.filter (realizes B D)
  have h₀ : realizes B D c₀ := ⟨V, R, fun i j hij => by
    dsimp only [c₀]; rw [lookup_sym k sym i j hij]; simp [k, hij]⟩
  obtain ⟨c, hc, hm⟩ := Finset.exists_min_image L colorCode ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  have hreal := (Finset.mem_filter.mp hc).2
  refine ⟨c, hreal, fun p s hp hs => hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)⟩
  let P : Fin 5 ≃ Fin 5 := Equiv.ofBijective p ⟨hp, Finite.injective_iff_surjective.mp hp⟩
  let S : Fin 3 ≃ Fin 3 := Equiv.ofBijective s ⟨hs, Finite.injective_iff_surjective.mp hs⟩
  obtain ⟨v, r, hr⟩ := hreal
  refine ⟨P.trans v, S.symm.trans r, fun i j hij => ?_⟩
  rw [perm_slot _ _ _ _ _ hij]
  change (r (S.symm (S (c (slot (p i) (p j)))))).1 = dist (v (p i)).1 (v (p j)).1
  rw [S.symm_apply_apply]
  exact hr _ _ (fun he => hij (hp he))

def edges5 : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

lemma unmatch_edges {B : Finset ℝ²} {T : Finset ℝ} (p : Fin 5 ≃ B) (r : Fin 3 ≃ T) (c : Fin 10 → Fin 3)
    (h : ∀ i j : Fin 5, i ≠ j → (r (c (slot i j))).1 = dist (p i).1 (p j).1) :
    ∀ k, dist (p (edges5 k).1).1 (p (edges5 k).2).1 = (r (c k)).1 := by
  intro k; fin_cases k <;> exact (h _ _ (by decide)).symm

def ops : List ((Fin 5 → Fin 5) × (Fin 3 → Fin 3)) := [
  (![0,2,1,3,4],![0,1,2]), (![0,2,1,4,3],![0,2,1]), (![0,1,3,2,4],![0,1,2]),
  (![1,0,3,2,4],![0,1,2]), (![0,1,2,4,3],![0,1,2]), (![0,1,3,2,4],![0,2,1]),
  (![0,3,4,1,2],![1,0,2]), (![3,0,1,2,4],![2,0,1]), (![4,1,2,0,3],![2,0,1]),
  (![4,2,3,1,0],![2,1,0]), (![1,0,2,4,3],![0,1,2]), (![1,0,3,2,4],![0,2,1]),
  (![3,4,2,1,0],![1,2,0]), (![1,0,2,4,3],![0,2,1]), (![0,2,1,4,3],![0,1,2]),
  (![2,1,3,4,0],![1,0,2]), (![3,1,2,0,4],![2,1,0]), (![1,2,3,4,0],![1,0,2]),
  (![4,0,1,3,2],![1,2,0]), (![0,4,3,1,2],![0,2,1]), (![1,0,4,3,2],![0,2,1]),
  (![0,4,3,1,2],![1,0,2]), (![1,4,2,3,0],![1,0,2]), (![0,2,1,3,4],![0,2,1]),
  (![4,0,2,3,1],![1,0,2]), (![0,3,4,2,1],![1,0,2]), (![4,1,3,0,2],![2,0,1]),
  (![3,2,4,1,0],![1,2,0]), (![3,2,4,1,0],![2,1,0]), (![2,4,1,3,0],![2,0,1]),
  (![4,0,1,2,3],![1,0,2]), (![1,2,3,4,0],![2,0,1]), (![2,1,0,4,3],![0,2,1]),
  (![3,1,2,0,4],![0,1,2]), (![3,1,2,4,0],![1,0,2]), (![4,1,3,0,2],![1,0,2])]

lemma ops_inj_i (i : Fin 36) :
    Function.Injective (ops[i.1]).1 ∧ Function.Injective (ops[i.1]).2 := by
  fin_cases i <;> decide +kernel

lemma ops_inj : ∀ o ∈ ops, Function.Injective o.1 ∧ Function.Injective o.2 := by
  intro o ho
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
  exact ops_inj_i ⟨k, hk⟩

structure FastOp where
  e0 : ℕ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ
  e4 : ℕ
  e5 : ℕ
  e6 : ℕ
  e7 : ℕ
  e8 : ℕ
  e9 : ℕ
  s0 : ℕ
  s1 : ℕ
  s2 : ℕ

def toFast (o : (Fin 5 → Fin 5) × (Fin 3 → Fin 3)) : FastOp :=
  ⟨(slot (o.1 0) (o.1 1)).1, (slot (o.1 0) (o.1 2)).1, (slot (o.1 0) (o.1 3)).1,
   (slot (o.1 0) (o.1 4)).1, (slot (o.1 1) (o.1 2)).1, (slot (o.1 1) (o.1 3)).1,
   (slot (o.1 1) (o.1 4)).1, (slot (o.1 2) (o.1 3)).1, (slot (o.1 2) (o.1 4)).1,
   (slot (o.1 3) (o.1 4)).1, (o.2 0).1, (o.2 1).1, (o.2 2).1⟩

def fastOps : List FastOp := ops.map toFast

def getD (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : ℕ) : ℕ → ℕ
  | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | 4 => d4
  | 5 => d5 | 6 => d6 | 7 => d7 | 8 => d8 | _ => d9

def mapC (s0 s1 s2 : ℕ) : ℕ → ℕ
  | 0 => s0 | 1 => s1 | _ => s2

def checkOp (n d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : ℕ) (o : FastOp) : Bool :=
  let g := getD d0 d1 d2 d3 d4 d5 d6 d7 d8 d9
  let f := mapC o.s0 o.s1 o.s2
  f (g o.e0) == 0 && f (g o.e1) == 0 &&
    Nat.blt ((((((((f (g o.e2) * 3 + f (g o.e3)) * 3 + f (g o.e4)) * 3 + f (g o.e5)) * 3 +
      f (g o.e6)) * 3 + f (g o.e7)) * 3 + f (g o.e8)) * 3 + f (g o.e9))) n

lemma getD_val (c : Fin 10 → Fin 3) (k : Fin 10) :
    getD (c 0).1 (c 1).1 (c 2).1 (c 3).1 (c 4).1 (c 5).1 (c 6).1 (c 7).1 (c 8).1 (c 9).1 k.1 = (c k).1 := by
  fin_cases k <;> rfl

lemma mapC_val (s : Fin 3 → Fin 3) (x : Fin 3) :
    mapC (s 0).1 (s 1).1 (s 2).1 x.1 = (s x).1 := by
  fin_cases x <;> rfl

lemma checkOp_sound (c : Fin 10 → Fin 3) (hc0 : (c 0).1 = 0) (hc1 : (c 1).1 = 0)
    (o : (Fin 5 → Fin 5) × (Fin 3 → Fin 3))
    (h : checkOp (colorCode c) 0 0 (c 2).1 (c 3).1 (c 4).1 (c 5).1 (c 6).1 (c 7).1 (c 8).1 (c 9).1 (toFast o) = true) :
    colorCode (permColors c o.1 o.2) < colorCode c := by
  have h : checkOp (colorCode c) (c 0).1 (c 1).1 (c 2).1 (c 3).1 (c 4).1 (c 5).1 (c 6).1 (c 7).1 (c 8).1 (c 9).1 (toFast o) = true := by
    rw [hc0, hc1]; exact h
  simp only [checkOp, toFast, getD_val, mapC_val, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  rcases h with ⟨⟨h0, h1⟩, hlt⟩
  simp only [colorCode, permColors, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlt ⊢
  omega

def checkMin (n : ℕ) : Bool :=
  let d9 := n % 3; let q8 := n / 3
  let d8 := q8 % 3; let q7 := q8 / 3
  let d7 := q7 % 3; let q6 := q7 / 3
  let d6 := q6 % 3; let q5 := q6 / 3
  let d5 := q5 % 3; let q4 := q5 / 3
  let d4 := q4 % 3; let q3 := q4 / 3
  let d3 := q3 % 3; let d2 := q3 / 3
  fastOps.any (checkOp n 0 0 d2 d3 d4 d5 d6 d7 d8 d9) || baseCodes.any (· == n)

def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => checkMin lo && checkRange (lo + 1) m

lemma checkRange_sound : ∀ m lo n, checkRange lo m = true → lo ≤ n → n < lo + m →
    checkMin n = true
  | 0, _, _, _, h1, h2 => by omega
  | m + 1, lo, n, hc, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at hc
    by_cases h : n = lo
    · exact h ▸ hc.1
    · exact checkRange_sound m (lo + 1) n hc.2 (by omega) (by omega)

lemma m0 (k : Fin 27) : checkRange (27 * k.1) 27 = true := by fin_cases k <;> decide +kernel
lemma m1 (k : Fin 27) : checkRange (729 + 27 * k.1) 27 = true := by fin_cases k <;> decide +kernel
lemma m2 (k : Fin 27) : checkRange (1458 + 27 * k.1) 27 = true := by fin_cases k <;> decide +kernel
lemma m3 (k : Fin 27) : checkRange (2187 + 27 * k.1) 27 = true := by fin_cases k <;> decide +kernel
lemma m4 (k : Fin 27) : checkRange (2916 + 27 * k.1) 27 = true := by fin_cases k <;> decide +kernel
lemma m5 (k : Fin 27) : checkRange (3645 + 27 * k.1) 27 = true := by fin_cases k <;> decide +kernel

lemma all_min3 (n : ℕ) (hn : n < 4374) : checkMin n = true := by
  have hq : n / 729 < 6 := by omega
  let r : Fin 27 := ⟨(n % 729) / 27, by omega⟩
  have hr : r.1 = (n % 729) / 27 := rfl
  match hm : n / 729 with
  | 0 => exact checkRange_sound 27 (27 * r.1) n (m0 r) (by omega) (by omega)
  | 1 => exact checkRange_sound 27 (729 + 27 * r.1) n (m1 r) (by omega) (by omega)
  | 2 => exact checkRange_sound 27 (1458 + 27 * r.1) n (m2 r) (by omega) (by omega)
  | 3 => exact checkRange_sound 27 (2187 + 27 * r.1) n (m3 r) (by omega) (by omega)
  | 4 => exact checkRange_sound 27 (2916 + 27 * r.1) n (m4 r) (by omega) (by omega)
  | 5 => exact checkRange_sound 27 (3645 + 27 * r.1) n (m5 r) (by omega) (by omega)
  | _ + 6 => omega

lemma code_lt (c : Fin 10 → Fin 3) (h : minimalColor c) :
    (c 0).1 = 0 ∧ (c 1).1 = 0 ∧ colorCode c < 4374 := by
  have hi : ∀ i : Fin 10, (c i).val < 3 := fun i => (c i).isLt
  have h0 : c 0 = 0 := by
    match e : c 0 with
    | 0 => rfl
    | 1 =>
      have hh := h ![0,1,2,3,4] ![1,0,2] (by decide) (by decide)
      simp [colorCode, permColors, slot, e] at hh; omega
    | 2 =>
      have hh := h ![0,1,2,3,4] ![2,1,0] (by decide) (by decide)
      simp [colorCode, permColors, slot, e] at hh; omega
  have h1 : c 1 = 0 := by
    match e1 : c 1 with
    | 0 => rfl
    | 1 =>
      match e2 : c 2 with
      | 0 =>
        have hh := h ![0,1,3,2,4] ![0,1,2] (by decide) (by decide)
        simp [colorCode, permColors, slot, h0, e1, e2] at hh; omega
      | 1 =>
        have hh := h ![0,2,1,3,4] ![1,0,2] (by decide) (by decide)
        simp [colorCode, permColors, slot, h0, e1, e2] at hh; omega
      | 2 =>
        match e3 : c 3 with
        | 0 =>
          have hh := h ![0,1,2,4,3] ![0,1,2] (by decide) (by decide)
          simp [colorCode, permColors, slot, h0, e1, e2, e3] at hh; omega
        | 1 =>
          have hh := h ![0,1,2,4,3] ![0,1,2] (by decide) (by decide)
          simp [colorCode, permColors, slot, h0, e1, e2, e3] at hh; omega
        | 2 =>
          have hh := h ![0,1,3,2,4] ![0,2,1] (by decide) (by decide)
          simp [colorCode, permColors, slot, h0, e1, e2, e3] at hh; omega
    | 2 =>
      have hh := h ![0,1,2,3,4] ![0,2,1] (by decide) (by decide)
      simp [colorCode, permColors, slot, h0, e1] at hh; omega
  have h2 : (c 2).val < 2 := by
    match e2 : c 2 with
    | 0 => decide
    | 1 => decide
    | 2 =>
      have hh := h ![0,1,2,3,4] ![0,2,1] (by decide) (by decide)
      simp [colorCode, permColors, slot, h0, h1, e2] at hh; omega
  have := hi 3; have := hi 4; have := hi 5; have := hi 6
  have := hi 7; have := hi 8; have := hi 9
  refine ⟨by rw [h0]; rfl, by rw [h1]; rfl, ?_⟩
  simp [colorCode, h0, h1]; omega

lemma orbit_empty (c : Fin 10 → Fin 3) (h : minimalColor c) : colorCode c ∈ baseCodes := by
  obtain ⟨hc0, hc1, hlt⟩ := code_lt c h
  have hc := all_min3 (colorCode c) hlt
  have hi : ∀ i : Fin 10, (c i).1 < 3 := fun i => (c i).isLt
  have h2 := hi 2; have h3 := hi 3; have h4 := hi 4; have h5 := hi 5
  have h6 := hi 6; have h7 := hi 7; have h8 := hi 8; have h9 := hi 9
  have hd : ∀ d, d = colorCode c →
      d % 3 = (c 9).1 ∧ (d / 3) % 3 = (c 8).1 ∧ (d / 3 / 3) % 3 = (c 7).1 ∧
      (d / 3 / 3 / 3) % 3 = (c 6).1 ∧ (d / 3 / 3 / 3 / 3) % 3 = (c 5).1 ∧
      (d / 3 / 3 / 3 / 3 / 3) % 3 = (c 4).1 ∧ (d / 3 / 3 / 3 / 3 / 3 / 3) % 3 = (c 3).1 ∧
      d / 3 / 3 / 3 / 3 / 3 / 3 / 3 = (c 2).1 := by
    rintro _ rfl; dsimp only [colorCode]; omega
  obtain ⟨e9, e8, e7, e6, e5, e4, e3, e2⟩ := hd _ rfl
  simp only [checkMin, e9, e8, e7, e6, e5, e4, e3, e2, fastOps,
    Bool.or_eq_true, List.any_eq_true, List.mem_map, beq_iff_eq] at hc
  rcases hc with ⟨_, ⟨o, ho, rfl⟩, hck⟩ | ⟨x, hx, rfl⟩
  · exact absurd (h o.1 o.2 (ops_inj o ho).1 (ops_inj o ho).2) (not_le.mpr (checkOp_sound c hc0 hc1 o hck))
  · exact hx

end Erdos1082Ten

open Erdos1082Ten EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  classical
  intro B _ hB hD
  have hg (x : ℝ²) (hx : x ∈ B) (y : ℝ²) (hy : y ∈ B) (hne : x ≠ y) : dist x y ∈ distanceSet B :=
    OMA.R_Erdos1082_erdos_1082_parts_i_R1.dist_mem hx hy hne
  obtain ⟨c, ⟨p, r, hc⟩, hm⟩ := minimal_realization B (distanceSet B) hB hD hg
  exact ⟨p, r, c, unmatch_edges p r c hc, orbit_empty c hm⟩
