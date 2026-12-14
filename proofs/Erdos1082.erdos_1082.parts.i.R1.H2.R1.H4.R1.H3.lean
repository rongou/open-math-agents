import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H4_R1
/-!
# Uniqueness of a two-distance five-point completion

Three colors suffice for the distances of any diameter-free five-vertex subset of a ten-point
four-distance configuration. We minimize the ternary code over permutations and classify the
patterns using at most two colors. Only the pentagon is realizable. The three squared distances
to noncollinear anchors fix a point uniquely. Its distances to the fourth shared vertex exclude
all profiles except that of the original fifth vertex.

The code-minimization and Gram identities below check the finite classification directly.
-/
namespace Erdos1082Ten

open EuclideanGeometry

def dsq (p q : ℝ²) := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2

lemma dsq_eq (p q : ℝ²) : dsq p q = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [dsq, Real.dist_eq]

lemma dsq_self (x : ℝ²) : dsq x x = 0 := by simp [dsq]
lemma dsq_comm (x y : ℝ²) : dsq x y = dsq y x := by rw [dsq_eq, dsq_eq, dist_comm]

def cross (o e f : ℝ²) := (e 0 - o 0) * (f 1 - o 1) - (e 1 - o 1) * (f 0 - o 0)

lemma collinear_of_cross_zero (o e f : ℝ²) (hoe : o ≠ e) (he : cross o e f = 0) :
    Collinear ℝ ({o, e, f} : Set ℝ²) := by
  apply (collinear_iff_of_mem (k := ℝ) (Set.mem_insert o ({e, f} : Set ℝ²))).mpr
  refine ⟨e - o, fun x hx => ?_⟩
  rcases hx with h | h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩
  have hx' : x = f := h; subst x
  dsimp [cross] at he
  by_cases h₀ : e 0 - o 0 = 0
  · have h₁ : e 1 - o 1 ≠ 0 := fun h => hoe (by ext i; fin_cases i <;> dsimp at * <;> linarith)
    refine ⟨(f 1 - o 1) / (e 1 - o 1), by
      ext i; fin_cases i
      · change f 0 = (f 1 - o 1) / (e 1 - o 1) * (e 0 - o 0) + o 0
        rw [h₀, mul_zero, zero_add]
        have hh : f 0 - o 0 = 0 := (mul_eq_zero.mp (by linear_combination -he + (f 1 - o 1) * h₀ :
          (e 1 - o 1) * (f 0 - o 0) = 0)).resolve_left h₁
        linarith
      · change f 1 = (f 1 - o 1) / (e 1 - o 1) * (e 1 - o 1) + o 1
        field_simp; ring⟩
  · refine ⟨(f 0 - o 0) / (e 0 - o 0), by
      ext i; fin_cases i
      · change f 0 = (f 0 - o 0) / (e 0 - o 0) * (e 0 - o 0) + o 0
        field_simp; ring
      · change f 1 = (f 0 - o 0) / (e 0 - o 0) * (e 1 - o 1) + o 1
        field_simp; linear_combination he⟩

def area (a b c : ℝ) := 4 * a * b - (a + b - c) ^ 2

def gram (a b c d₀ d₁ d₂ e₀ e₁ e₂ h : ℝ) : ℝ :=
  let g := a + b - c
  let u := a + d₀ - d₁
  let v := b + d₀ - d₂
  let w := a + e₀ - e₁
  let z := b + e₀ - e₂
  2 * b * u * w - g * (u * z + v * w) + 2 * a * v * z - area a b c * (d₀ + e₀ - h)

lemma area_ne (o e f : ℝ²) (s : ℝ) (hs : s ≠ 0) (hoe : o ≠ e)
    (hn : ¬Collinear ℝ ({o, e, f} : Set ℝ²)) :
    area (s * dsq o e) (s * dsq o f) (s * dsq e f) ≠ 0 := by
  have hi : area (s * dsq o e) (s * dsq o f) (s * dsq e f) = 4 * (s * cross o e f) ^ 2 := by
    unfold area dsq cross; ring
  rw [hi]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero hs
    (fun he => hn (collinear_of_cross_zero o e f hoe he))))

lemma gram_identity (o e f x y : ℝ²) (s : ℝ) :
    gram (s * dsq o e) (s * dsq o f) (s * dsq e f)
      (s * dsq o x) (s * dsq e x) (s * dsq f x)
      (s * dsq o y) (s * dsq e y) (s * dsq f y) (s * dsq x y) = 0 := by
  unfold gram area dsq; ring

lemma geom_injective (s : ℝ) (hs : s ≠ 0) (o e f x y : ℝ²) (hoe : o ≠ e)
    (hn : ¬Collinear ℝ ({o, e, f} : Set ℝ²))
    (h0 : s * dsq o x = s * dsq o y) (h1 : s * dsq e x = s * dsq e y)
    (h2 : s * dsq f x = s * dsq f y) : x = y := by
  have hh : 2 * area (s * dsq o e) (s * dsq o f) (s * dsq e f) * (s * dsq x y) = 0 := by
    have hsep : let u := (s * dsq o x - s * dsq e x) - (s * dsq o y - s * dsq e y)
      let v := (s * dsq o x - s * dsq f x) - (s * dsq o y - s * dsq f y)
      2 * (s * dsq o f) * u * u - 2 * (s * dsq o e + s * dsq o f - s * dsq e f) * u * v +
        2 * (s * dsq o e) * v * v =
        2 * area (s * dsq o e) (s * dsq o f) (s * dsq e f) * (s * dsq x y) := by
      unfold area dsq; ring
    rw [← hsep, h0, h1, h2]; ring
  have hz : dsq x y = 0 := by
    have hne := area_ne o e f s hs hoe hn
    rcases mul_eq_zero.mp hh with h | h
    · exact absurd h (mul_ne_zero two_ne_zero hne)
    · exact (mul_eq_zero.mp h).resolve_left hs
  rw [dsq_eq] at hz
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp hz)

def slot : Fin 5 → Fin 5 → Fin 10 :=
  ![![0, 0, 1, 2, 3], ![0, 0, 4, 5, 6], ![1, 4, 0, 7, 8], ![2, 5, 7, 0, 9], ![3, 6, 8, 9, 0]]

def code2 (c : Fin 10 → Bool) : ℕ :=
  (c 0).toNat * 512 + (c 1).toNat * 256 + (c 2).toNat * 128 + (c 3).toNat * 64 +
  (c 4).toNat * 32 + (c 5).toNat * 16 + (c 6).toNat * 8 + (c 7).toNat * 4 +
  (c 8).toNat * 2 + (c 9).toNat

def decode2 (n : ℕ) (k : Fin 10) : Bool := (n / 2 ^ (9 - k.1)) % 2 == 1

lemma decode2_code2 (c : Fin 10 → Bool) : decode2 (code2 c) = c := by
  funext k
  have h : ∀ i : Fin 10, (c i).toNat < 2 := fun i => by cases c i <;> decide
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have hbit : (code2 c / 2 ^ (9 - k.1)) % 2 = (c k).toNat := by
    fin_cases k <;> dsimp [code2] <;> omega
  simp only [decode2, hbit]
  cases c k <;> rfl

lemma code2_lt (c : Fin 10 → Bool) : code2 c < 1024 := by
  have h : ∀ i : Fin 10, (c i).toNat < 2 := fun i => by cases c i <;> decide
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  unfold code2; omega

def perm2 (c : Fin 10 → Bool) (p : Fin 5 → Fin 5) (sw : Bool) : Fin 10 → Bool :=
  ![xor sw (c (slot (p 0) (p 1))), xor sw (c (slot (p 0) (p 2))), xor sw (c (slot (p 0) (p 3))),
    xor sw (c (slot (p 0) (p 4))), xor sw (c (slot (p 1) (p 2))), xor sw (c (slot (p 1) (p 3))),
    xor sw (c (slot (p 1) (p 4))), xor sw (c (slot (p 2) (p 3))), xor sw (c (slot (p 2) (p 4))),
    xor sw (c (slot (p 3) (p 4)))]

lemma slot_symm (i j : Fin 5) : slot i j = slot j i := by decide +revert

lemma perm2_slot (c : Fin 10 → Bool) (p : Fin 5 → Fin 5) (sw : Bool) (i j : Fin 5) (h : i ≠ j) :
    perm2 c p sw (slot i j) = xor sw (c (slot (p i) (p j))) := by
  fin_cases i <;> fin_cases j <;>
    first | exact False.elim (h rfl) | rfl | exact congrArg (fun k => xor sw (c k)) (slot_symm _ _)

def minCodes2 : List ℕ :=
  [0, 1, 3, 7, 11, 12, 13, 15, 30, 31, 63, 76, 77, 86, 87, 94, 116, 236]

def ops : List ((Fin 5 → Fin 5) × Bool) := [
  (![0, 1, 2, 3, 4], true), (![1, 0, 3, 4, 2], false), (![0, 1, 2, 4, 3], false),
  (![0, 3, 1, 2, 4], false), (![0, 2, 1, 3, 4], false), (![4, 0, 1, 2, 3], true),
  (![0, 1, 3, 2, 4], false), (![1, 0, 2, 4, 3], false), (![3, 1, 2, 4, 0], true)]

lemma ops_inj : ∀ o ∈ ops, Function.Injective o.1 := by
  intro o ho
  simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def checkMin (n : ℕ) : Bool :=
  minCodes2.any (· == n) || ops.any (fun o => decide (code2 (perm2 (decode2 n) o.1 o.2) < n))

def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => checkMin lo && checkRange (lo + 1) m

lemma checkRange_sound : ∀ m lo n, checkRange lo m = true → lo ≤ n → n < lo + m →
    checkMin n = true
  | 0, _, _, _, h1, h2 => by omega
  | m + 1, lo, n, hc, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact hc.1
    · exact checkRange_sound m (lo + 1) n hc.2 (by omega) (by omega)

lemma all_min2 : ∀ k : Fin 32, checkRange (32 * k.1) 32 = true := by
  intro k; fin_cases k <;> decide +kernel

def minimalColor2 (c : Fin 10 → Bool) :=
  ∀ (p : Fin 5 → Fin 5) (sw : Bool), Function.Injective p → code2 c ≤ code2 (perm2 c p sw)

lemma minimal_mem_minCodes2 (c : Fin 10 → Bool) (hm : minimalColor2 c) :
    code2 c ∈ minCodes2 := by
  have hlt := code2_lt c
  have hc := checkRange_sound 32 (32 * (code2 c / 32)) (code2 c)
    (all_min2 ⟨code2 c / 32, by omega⟩) (by omega) (by omega)
  simp only [checkMin, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ⟨m, hm', rfl⟩ | ⟨o, ho, hlt'⟩
  · exact hm'
  · rw [decode2_code2] at hlt'
    exact absurd (hm o.1 o.2 (ops_inj o ho)) (not_le.mpr hlt')

def realizes2 (B : Finset ℝ²) (c : Fin 10 → Bool) :=
  ∃ (p : Fin 5 ≃ B) (r : Bool → ℝ), 0 < r false ∧ 0 < r true ∧ r false ≠ r true ∧
    ∀ i j : Fin 5, i ≠ j → r (c (slot i j)) = dist (p i).1 (p j).1

lemma minimal_realization2 (B : Finset ℝ²) (hB : B.card = 5) (htwo : distinctDistances B ≤ 2) :
    ∃ c, realizes2 B c ∧ minimalColor2 c := by
  classical
  let V := (B.equivFinOfCardEq hB).symm
  have hne01 : (V 0).1 ≠ (V 1).1 := fun h => (by decide : (0 : Fin 5) ≠ 1) (V.injective (Subtype.ext h))
  let d₀ := dist (V 0).1 (V 1).1
  have hd₀ : 0 < d₀ := dist_pos.mpr hne01
  have hd₀m : d₀ ∈ distanceSet B :=
    OMA.R_Erdos1082_erdos_1082_parts_i_R1.dist_mem (V 0).2 (V 1).2 hne01
  have hpos (d : ℝ) (hd : d ∈ distanceSet B) : 0 < d := by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hd
    exact dist_pos.mpr (Finset.mem_offDiag.mp huv).2.2
  have hex : ∃ r : Bool → ℝ, 0 < r false ∧ 0 < r true ∧ r false ≠ r true ∧
      ∀ d ∈ distanceSet B, d = r false ∨ d = r true := by
    by_cases h1 : ∀ d ∈ distanceSet B, d = d₀
    · exact ⟨fun b => if b then 2 * d₀ else d₀, hd₀, by dsimp; linarith, by dsimp; linarith,
        fun d hd => Or.inl (h1 d hd)⟩
    · push Not at h1
      obtain ⟨d₁, hd₁m, hd₁ne⟩ := h1
      have hsub : ({d₀, d₁} : Finset ℝ) ⊆ distanceSet B := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hd₀m
        · exact (Finset.mem_singleton.mp hz) ▸ hd₁m
      have hcard : (distanceSet B).card ≤ 2 := htwo
      have heq : ({d₀, d₁} : Finset ℝ) = distanceSet B :=
        Finset.eq_of_subset_of_card_le hsub (by simpa [Ne.symm hd₁ne] using hcard)
      refine ⟨fun b => if b then d₁ else d₀, hd₀, hpos d₁ hd₁m, Ne.symm hd₁ne, fun d hd => ?_⟩
      rw [← heq] at hd
      dsimp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hd
  obtain ⟨r, hr0, hr1, hrne, hrcov⟩ := hex
  let k (i j : Fin 5) : Bool := decide (dist (V i).1 (V j).1 ≠ r false)
  have sym (i j : Fin 5) : k i j = k j i := by simp [k, dist_comm]
  let c₀ : Fin 10 → Bool :=
    ![k 0 1, k 0 2, k 0 3, k 0 4, k 1 2, k 1 3, k 1 4, k 2 3, k 2 4, k 3 4]
  have hlookup (i j : Fin 5) (hij : i ≠ j) : c₀ (slot i j) = k i j := by
    fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | rfl | exact sym _ _
  have h₀ : realizes2 B c₀ := by
    refine ⟨V, r, hr0, hr1, hrne, fun i j hij => ?_⟩
    rw [hlookup i j hij]
    have hmem := OMA.R_Erdos1082_erdos_1082_parts_i_R1.dist_mem (V i).2 (V j).2
      (fun e => hij (V.injective (Subtype.ext e)))
    rcases hrcov _ hmem with h | h <;> simp [k, h, hrne.symm]
  let L := Finset.univ.filter (realizes2 B)
  obtain ⟨c, hc, hm⟩ := Finset.exists_min_image L code2 ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  have hreal := (Finset.mem_filter.mp hc).2
  refine ⟨c, hreal, fun p sw hp => ?_⟩
  let P : Fin 5 ≃ Fin 5 := Equiv.ofBijective p ⟨hp, Finite.injective_iff_surjective.mp hp⟩
  apply hm
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨v, r', hr'0, hr'1, hr'ne, hr'⟩ := hreal
  refine ⟨P.trans v, fun b => r' (xor sw b), by cases sw <;> simpa, by cases sw <;> simpa,
    by cases sw <;> simpa [ne_comm], fun i j hij => ?_⟩
  rw [perm2_slot _ _ _ _ _ hij]
  have hxx : xor sw (xor sw (c (slot (p i) (p j)))) = c (slot (p i) (p j)) := by
    cases sw <;> cases c (slot (p i) (p j)) <;> rfl
  change r' (xor sw (xor sw (c (slot (p i) (p j))))) = dist (v (p i)).1 (v (p j)).1
  rw [hxx]
  exact hr' (p i) (p j) (fun e => hij (hp e))

def baseD2 (c : Fin 10 → Bool) (x : ℝ) (i j : Fin 5) : ℝ := if c (slot i j) then x else 1

def threeGram (d : Fin 5 → Fin 5 → ℝ) (i j : Fin 5) :=
  gram (d 0 1) (d 0 2) (d 1 2) (d 0 i) (d 1 i) (d 2 i) (d 0 j) (d 1 j) (d 2 j)
    (if i = j then 0 else d i j)

lemma two_color_pent2 (c : Fin 10 → Bool) (x : ℝ) (hm : minimalColor2 c) (hx : 0 < x)
    (g0 : threeGram (baseD2 c x) 3 3 = 0) (g1 : threeGram (baseD2 c x) 3 4 = 0)
    (g2 : threeGram (baseD2 c x) 4 4 = 0) :
    c = decode2 236 ∧ x ^ 2 - 3 * x + 1 = 0 := by
  have hh := minimal_mem_minCodes2 c hm
  have hdec : c = decode2 (code2 c) := (decode2_code2 c).symm
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have hx3 : 0 < x ^ 3 := pow_pos hx 3
  simp only [minCodes2, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] at hdec <;> subst c <;>
    dsimp [threeGram, baseD2, decode2, slot, gram, area] at g0 g1 g2
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; linarith
  · exfalso; nlinarith
  · exact ⟨rfl, by linear_combination (3 / 10 : ℝ) * g0 - (1 / 5 : ℝ) * g1⟩

def pentCyc (i j : Fin 5) : Bool := decide (i - j ≠ 1 ∧ j - i ≠ 1)

def cycPerm : Fin 5 ≃ Fin 5 where
  toFun := ![0, 1, 3, 4, 2]
  invFun := ![0, 1, 4, 2, 3]
  left_inv := by decide
  right_inv := by decide

lemma pent2_cyc (i j : Fin 5) (h : i ≠ j) :
    decode2 236 (slot (cycPerm i) (cycPerm j)) = pentCyc i j := by
  revert i j h; decide +kernel

lemma pentCyc_shift (i j k : Fin 5) : pentCyc (i + k) (j + k) = pentCyc i j := by
  revert i j k; decide +kernel

def PentReal (B : Finset ℝ²) :=
  ∃ (p : Fin 5 ≃ B) (s x : ℝ), s ≠ 0 ∧ x ≠ 1 ∧ x ^ 2 - 3 * x + 1 = 0 ∧
    ∀ i j : Fin 5, i ≠ j → (if pentCyc i j then x else 1) = s * dsq (p i).1 (p j).1

lemma pentagon_completion (x a b c d : ℝ) (hx : x ^ 2 - 3 * x + 1 = 0)
    (ha : a = 1 ∨ a = x) (hb : b = 1 ∨ b = x) (hc : c = 1 ∨ c = x) (hd : d = 1 ∨ d = x)
    (h₀ : gram 1 x 1 a b c a b c 0 = 0) (h₁ : gram 1 x 1 a b c x x 1 d = 0) :
    a = 1 ∧ b = x ∧ c = x := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp only [gram, area] at h₀ h₁ <;>
    first | exact ⟨rfl, rfl, rfl⟩ | exfalso; grobner

lemma unique_pent_point (p : Fin 5 → ℝ²) (s x : ℝ) (hs : s ≠ 0) (hp : Function.Injective p)
    (hn : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k → ¬Collinear ℝ ({p i, p j, p k} : Set ℝ²))
    (hd : ∀ i j : Fin 5, i ≠ j → (if pentCyc i j then x else 1) = s * dsq (p i) (p j))
    (hx : x ^ 2 - 3 * x + 1 = 0) (k : Fin 5) (w : ℝ²)
    (hw : ∀ i : Fin 5, i ≠ k → s * dsq (p i) w = 1 ∨ s * dsq (p i) w = x) : w = p k := by
  let q (i : Fin 5) := p (i + k)
  have hq : ∀ i j : Fin 5, i ≠ j → (if pentCyc i j then x else 1) = s * dsq (q i) (q j) := by
    intro i j hij
    rw [← pentCyc_shift i j k]
    exact hd (i + k) (j + k) (fun e => hij (add_right_cancel e))
  have hqw : ∀ i : Fin 5, i ≠ 0 → s * dsq (q i) w = 1 ∨ s * dsq (q i) w = x := by
    intro i hi
    exact hw (i + k) (fun e => hi (add_right_cancel (e.trans (zero_add k).symm)))
  have h01 : s * dsq (q 0) (q 1) = 1 := (hq 0 1 (by decide)).symm
  have h02 : s * dsq (q 0) (q 2) = x := (hq 0 2 (by decide)).symm
  have h03 : s * dsq (q 0) (q 3) = x := (hq 0 3 (by decide)).symm
  have h12 : s * dsq (q 1) (q 2) = 1 := (hq 1 2 (by decide)).symm
  have h13 : s * dsq (q 1) (q 3) = x := (hq 1 3 (by decide)).symm
  have h23 : s * dsq (q 2) (q 3) = 1 := (hq 2 3 (by decide)).symm
  have h14 : s * dsq (q 1) (q 4) = x := (hq 1 4 (by decide)).symm
  have h24 : s * dsq (q 2) (q 4) = x := (hq 2 4 (by decide)).symm
  have h34 : s * dsq (q 3) (q 4) = 1 := (hq 3 4 (by decide)).symm
  have gg := gram_identity (q 1) (q 2) (q 3) w w s
  have ge := gram_identity (q 1) (q 2) (q 3) w (q 4) s
  rw [h12, h13, h23, dsq_self, mul_zero] at gg
  rw [h12, h13, h23, h14, h24, h34, dsq_comm w (q 4)] at ge
  obtain ⟨g0, g1, g2⟩ := pentagon_completion x (s * dsq (q 1) w) (s * dsq (q 2) w)
    (s * dsq (q 3) w) (s * dsq (q 4) w) hx (hqw 1 (by decide)) (hqw 2 (by decide))
    (hqw 3 (by decide)) (hqw 4 (by decide)) gg ge
  have hq0 : q 0 = p k := by simp [q]
  rw [← hq0]
  apply geom_injective s hs (q 1) (q 2) (q 3) w (q 0)
    (fun h => (by decide : (1 : Fin 5) ≠ 2) (add_right_cancel (hp h)))
    (hn _ _ _ (fun h => (by decide : (1 : Fin 5) ≠ 2) (add_right_cancel h))
      (fun h => (by decide : (2 : Fin 5) ≠ 3) (add_right_cancel h))
      (fun h => (by decide : (1 : Fin 5) ≠ 3) (add_right_cancel h)))
  · rw [g0, dsq_comm (q 1) (q 0), h01]
  · rw [g1, dsq_comm (q 2) (q 0), h02]
  · rw [g2, dsq_comm (q 3) (q 0), h03]

lemma pent_image (B : Finset ℝ²) (p : Fin 5 ≃ B) (s x : ℝ)
    (h : ∀ i j, i ≠ j → (if pentCyc i j then x else 1) = s * dsq (p i).1 (p j).1)
    (d : ℝ) (hd : d ∈ distanceSet B) : s * d ^ 2 = 1 ∨ s * d ^ 2 = x := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
  obtain ⟨i, hi⟩ := p.surjective ⟨a, ha⟩
  obtain ⟨j, hj⟩ := p.surjective ⟨b, hb⟩
  have hpi : (p i).1 = a := congrArg Subtype.val hi
  have hpj : (p j).1 = b := congrArg Subtype.val hj
  have hij : i ≠ j := by rintro rfl; exact hne (hpi.symm.trans hpj)
  have he := h i j hij
  rw [hpi, hpj, dsq_eq] at he
  rw [← he]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

lemma pent_at_most_two (B : Finset ℝ²) (hB : PentReal B) : (distanceSet B).card ≤ 2 := by
  classical
  obtain ⟨p, s, x, hs, _, _, hc⟩ := hB
  let f (d : ℝ) := s * d ^ 2
  have hsub : (distanceSet B).image f ⊆ {1, x} := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    simpa only [Finset.mem_insert, Finset.mem_singleton] using pent_image B p s x hc d hd
  have hpos (d : ℝ) (hd : d ∈ distanceSet B) : 0 < d := by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hd
    exact dist_pos.mpr (Finset.mem_offDiag.mp hab).2.2
  have hinj : Set.InjOn f (distanceSet B : Set ℝ) := by
    intro a ha b hb h
    have hh := mul_left_cancel₀ hs h
    have hsum : 0 < a + b := add_pos (hpos _ ha) (hpos _ hb)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hh : (a - b) * (a + b) = 0)).resolve_right hsum.ne')
  have hh := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hh
  exact hh.trans (Finset.card_insert_le .. |>.trans (by simp))

lemma pent_rest_two (B : Finset ℝ²) (p : Fin 5 ≃ B) (s x : ℝ) (hx : x ≠ 1)
    (h : ∀ i j, i ≠ j → (if pentCyc i j then x else 1) = s * dsq (p i).1 (p j).1) (v : B) :
    2 ≤ (distanceSet (B.erase v.1)).card := by
  classical
  let k := p.symm v
  have hmem (i : Fin 5) (hi : i ≠ k) : (p i).1 ∈ B.erase v.1 :=
    Finset.mem_erase.mpr ⟨fun he => hi (p.injective (by simpa [k] using (Subtype.ext he : p i = v))), (p i).2⟩
  have hne (a b : Fin 5) (hab : a ≠ b) : (p a).1 ≠ (p b).1 :=
    fun he => hab (p.injective (Subtype.ext he))
  have h1 : dist (p (1 + k)).1 (p (2 + k)).1 ∈ distanceSet (B.erase v.1) :=
    OMA.R_Erdos1082_erdos_1082_parts_i_R1.dist_mem
      (hmem _ (by intro e; exact (by decide : (1 : Fin 5) ≠ 0) (add_right_cancel (e.trans (zero_add k).symm))))
      (hmem _ (by intro e; exact (by decide : (2 : Fin 5) ≠ 0) (add_right_cancel (e.trans (zero_add k).symm))))
      (hne _ _ (fun e => (by decide : (1 : Fin 5) ≠ 2) (add_right_cancel e)))
  have h2 : dist (p (1 + k)).1 (p (3 + k)).1 ∈ distanceSet (B.erase v.1) :=
    OMA.R_Erdos1082_erdos_1082_parts_i_R1.dist_mem
      (hmem _ (by intro e; exact (by decide : (1 : Fin 5) ≠ 0) (add_right_cancel (e.trans (zero_add k).symm))))
      (hmem _ (by intro e; exact (by decide : (3 : Fin 5) ≠ 0) (add_right_cancel (e.trans (zero_add k).symm))))
      (hne _ _ (fun e => (by decide : (1 : Fin 5) ≠ 3) (add_right_cancel e)))
  have hd1 : s * dist (p (1 + k)).1 (p (2 + k)).1 ^ 2 = 1 := by
    rw [← dsq_eq, ← h _ _ (fun e => (by decide : (1 : Fin 5) ≠ 2) (add_right_cancel e)), pentCyc_shift]
    rfl
  have hd2 : s * dist (p (1 + k)).1 (p (3 + k)).1 ^ 2 = x := by
    rw [← dsq_eq, ← h _ _ (fun e => (by decide : (1 : Fin 5) ≠ 3) (add_right_cancel e)), pentCyc_shift]
    rfl
  have hne12 : dist (p (1 + k)).1 (p (2 + k)).1 ≠ dist (p (1 + k)).1 (p (3 + k)).1 := by
    intro e; exact hx (hd2.symm.trans (by rw [← e, hd1]))
  have hsub : ({dist (p (1 + k)).1 (p (2 + k)).1, dist (p (1 + k)).1 (p (3 + k)).1} : Finset ℝ) ⊆
      distanceSet (B.erase v.1) := by
    intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr
    · exact h1
    · exact (Finset.mem_singleton.mp hr) ▸ h2
  simpa [hne12] using Finset.card_le_card hsub

lemma colliding_pentagons (A B : Finset ℝ²) (hBA : B ⊆ A) (hn : NonTrilinear (A : Set ℝ²))
    (hB : PentReal B) (w v : ℝ²) (hw : w ∉ B) (hv : v ∈ B)
    (hnew : PentReal (insert w (B.erase v))) : False := by
  classical
  obtain ⟨p, s, x, hs, hx, he, hd⟩ := hB
  let k := p.symm ⟨v, hv⟩
  have hk : (p k).1 = v := congrArg Subtype.val (p.apply_symm_apply ⟨v, hv⟩)
  have hsub : distanceSet (B.erase v) ⊆ distanceSet (insert w (B.erase v)) :=
    OMA.R_Erdos1082_erdos_1082_parts_i_R1.distanceSet_mono (Finset.subset_insert _ _)
  have heq := Finset.eq_of_subset_of_card_le hsub
    ((pent_at_most_two _ hnew).trans (pent_rest_two B p s x hx hd ⟨v, hv⟩))
  have inj : Function.Injective (fun i : Fin 5 => (p i).1) := fun _ _ e => p.injective (Subtype.ext e)
  have col (i j k : Fin 5) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      ¬Collinear ℝ ({(p i).1, (p j).1, (p k).1} : Set ℝ²) :=
    hn (hBA (p i).2) (hBA (p j).2) (hBA (p k).2)
      (fun e => hij (inj e)) (fun e => hjk (inj e)) (fun e => hik (inj e))
  have eh : w = (p k).1 := by
    apply unique_pent_point (fun i => (p i).1) s x hs inj col hd he k w
    intro i hi
    have hmem : (p i).1 ∈ B.erase v :=
      Finset.mem_erase.mpr ⟨fun ee => hi (inj (ee.trans hk.symm)), (p i).2⟩
    have hg : dist (p i).1 w ∈ distanceSet (insert w (B.erase v)) :=
      OMA.R_Erdos1082_erdos_1082_parts_i_R1.dist_mem (Finset.mem_insert_of_mem hmem)
        (Finset.mem_insert_self ..) (fun eq => hw (eq ▸ (p i).2))
    rw [← heq] at hg
    rw [dsq_eq]
    exact pent_image B p s x hd _
      (OMA.R_Erdos1082_erdos_1082_parts_i_R1.distanceSet_mono (Finset.erase_subset _ _) hg)
  exact hw (eh.symm ▸ (p k).2)

lemma two_color_realization (B : Finset ℝ²) (hsize : B.card = 5) (htwo : distinctDistances B ≤ 2) :
    PentReal B := by
  obtain ⟨c, ⟨p, r, hr0, hr1, hrne, hcr⟩, hmin⟩ := minimal_realization2 B hsize htwo
  let s := (r false ^ 2)⁻¹
  let x := s * r true ^ 2
  have hs : 0 < s := inv_pos.mpr (sq_pos_of_pos hr0)
  have hx : 0 < x := mul_pos hs (sq_pos_of_pos hr1)
  have hx1 : x ≠ 1 := by
    intro h
    have hsq : r true ^ 2 = r false ^ 2 := by
      have : r false ^ 2 * (s * r true ^ 2) = r false ^ 2 * 1 := congrArg (r false ^ 2 * ·) h
      dsimp [s] at this; field_simp [hr0.ne'] at this; linarith
    exact hrne (by nlinarith)
  have hp (i j : Fin 5) (hij : i ≠ j) : baseD2 c x i j = s * dsq (p i).1 (p j).1 := by
    rw [dsq_eq, ← hcr i j hij]
    unfold baseD2
    cases c (slot i j)
    · dsimp [s]; field_simp [hr0.ne']
    · rfl
  have g0 : threeGram (baseD2 c x) 3 3 = 0 := by
    have hv := gram_identity (p 0).1 (p 1).1 (p 2).1 (p 3).1 (p 3).1 s
    rw [← hp 0 1 (by decide), ← hp 0 2 (by decide), ← hp 1 2 (by decide),
      ← hp 0 3 (by decide), ← hp 1 3 (by decide), ← hp 2 3 (by decide), dsq_self, mul_zero] at hv
    exact hv
  have g1 : threeGram (baseD2 c x) 3 4 = 0 := by
    have hv := gram_identity (p 0).1 (p 1).1 (p 2).1 (p 3).1 (p 4).1 s
    rw [← hp 0 1 (by decide), ← hp 0 2 (by decide), ← hp 1 2 (by decide),
      ← hp 0 3 (by decide), ← hp 1 3 (by decide), ← hp 2 3 (by decide),
      ← hp 0 4 (by decide), ← hp 1 4 (by decide), ← hp 2 4 (by decide),
      ← hp 3 4 (by decide)] at hv
    exact hv
  have g2 : threeGram (baseD2 c x) 4 4 = 0 := by
    have hv := gram_identity (p 0).1 (p 1).1 (p 2).1 (p 4).1 (p 4).1 s
    rw [← hp 0 1 (by decide), ← hp 0 2 (by decide), ← hp 1 2 (by decide),
      ← hp 0 4 (by decide), ← hp 1 4 (by decide), ← hp 2 4 (by decide), dsq_self, mul_zero] at hv
    exact hv
  obtain ⟨hc, hxe⟩ := two_color_pent2 c x hmin hx g0 g1 g2
  refine ⟨cycPerm.trans p, s, x, hs.ne', hx1, hxe, fun i j hij => ?_⟩
  rw [← pent2_cyc i j hij, ← hc]
  exact hp (cycPerm i) (cycPerm j) (fun e => hij (cycPerm.injective e))

end Erdos1082Ten

theorem OMA.solution : OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H4_R1.H3 := by
  classical
  intro A hn _ _ _ _ B hBA hB _ htwo w hw hwB v hv _ htwo'
  let T := insert w (B.erase v)
  have hT : T.card = 5 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem (fun h => hwB (Finset.mem_erase.mp h).2),
      Finset.card_erase_of_mem hv, hB]
  exact Erdos1082Ten.colliding_pentagons A B hBA hn
    (Erdos1082Ten.two_color_realization B hB htwo) w v hwB hv
    (Erdos1082Ten.two_color_realization T hT htwo')
