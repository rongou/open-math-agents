import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R1

/-!
# Proof of `CongruentNumber.Tunnell_odd_converse.R1.H1`

Proves that every odd squarefree `n < 127` satisfying Tunnell's counting criterion
is a congruent number by computing exact representation counts via symmetry-folded
finite sums and exhibiting an explicit rational right triangle for each of the
29 passing values.
-/

section

private def q0 (k : ℕ) : ℕ := if k = 0 then 1 else 2

private lemma q1 (M : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.Icc (-(M : ℤ)) M, f x.natAbs = ∑ k ∈ Finset.range (M + 1), q0 k * f k := by
  induction M with
  | zero => simp [q0]
  | succ M ih =>
    have hsplit : Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) =
        insert ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) M)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have hmem1 : -((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) M := by
      simp only [Finset.mem_Icc]; push_cast; omega
    have hmem2 : ((M + 1 : ℕ) : ℤ) ∉ insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) M) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [hsplit, Finset.sum_insert hmem2, Finset.sum_insert hmem1, Finset.sum_range_succ, ih]
    have h1 : (((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := Int.natAbs_natCast (M + 1)
    have h2 : (-((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := by rw [Int.natAbs_neg]; exact h1
    rw [h1, h2]
    simp only [q0, Nat.succ_ne_zero, ↓reduceIte]
    ring

private lemma q2 (m : ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ Finset.range m, g k = ((List.range m).map g).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

private def q3 (a b c X Y Z n : ℕ) : ℕ :=
  ((List.range (X + 1)).map fun x =>
    q0 x * ((List.range (Y + 1)).map fun y =>
      q0 y * ((List.range (Z + 1)).map fun z =>
        q0 z * (if n = a * x ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0)).sum).sum).sum

private lemma q4 (a b c X Y Z n : ℕ)
    (hX : n < a * (X + 1) ^ 2) (hY : n < b * (Y + 1) ^ 2) (hZ : n < c * (Z + 1) ^ 2) :
    ({p : ℤ × ℤ × ℤ | (n : ℤ) = (a : ℤ) * p.1 ^ 2 + (b : ℤ) * p.2.1 ^ 2 + (c : ℤ) * p.2.2 ^ 2}).ncard =
      q3 a b c X Y Z n := by
  let box : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-(X : ℤ)) X ×ˢ (Finset.Icc (-(Y : ℤ)) Y ×ˢ Finset.Icc (-(Z : ℤ)) Z)
  let F : Finset (ℤ × ℤ × ℤ) :=
    box.filter (fun p => (n : ℤ) = (a : ℤ) * p.1 ^ 2 + (b : ℤ) * p.2.1 ^ 2 + (c : ℤ) * p.2.2 ^ 2)
  have hSF : ({p : ℤ × ℤ × ℤ |
      (n : ℤ) = (a : ℤ) * p.1 ^ 2 + (b : ℤ) * p.2.1 ^ 2 + (c : ℤ) * p.2.2 ^ 2}) =
      (F : Set (ℤ × ℤ × ℤ)) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_setOf_eq, Finset.mem_coe, F, box, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    constructor
    · intro heq
      have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
      have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg b
      have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg c
      have hX' : (n : ℤ) < (a : ℤ) * ((X : ℤ) + 1) ^ 2 := by exact_mod_cast hX
      have hY' : (n : ℤ) < (b : ℤ) * ((Y : ℤ) + 1) ^ 2 := by exact_mod_cast hY
      have hZ' : (n : ℤ) < (c : ℤ) * ((Z : ℤ) + 1) ^ 2 := by exact_mod_cast hZ
      have hx2 : (a : ℤ) * x ^ 2 < (a : ℤ) * ((X : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg z]
      have hy2 : (b : ℤ) * y ^ 2 < (b : ℤ) * ((Y : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg z]
      have hz2 : (c : ℤ) * z ^ 2 < (c : ℤ) * ((Z : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hxsq : x ^ 2 < ((X : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left hx2 ha0
      have hysq : y ^ 2 < ((Y : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left hy2 hb0
      have hzsq : z ^ 2 < ((Z : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left hz2 hc0
      have hx1 : -((X : ℤ) + 1) < x := by nlinarith
      have hx2' : x < (X : ℤ) + 1 := by nlinarith
      have hy1 : -((Y : ℤ) + 1) < y := by nlinarith
      have hy2' : y < (Y : ℤ) + 1 := by nlinarith
      have hz1 : -((Z : ℤ) + 1) < z := by nlinarith
      have hz2' : z < (Z : ℤ) + 1 := by nlinarith
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, heq⟩
    · exact fun h => h.2
  rw [hSF, Set.ncard_coe_finset]
  dsimp only [F, box]
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.sum_product]
  have hcast : ∀ x y z : ℤ,
      ((n : ℤ) = (a : ℤ) * x ^ 2 + (b : ℤ) * y ^ 2 + (c : ℤ) * z ^ 2) ↔
      (n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z.natAbs ^ 2) := by
    intro x y z
    rw [← Int.natAbs_sq x, ← Int.natAbs_sq y, ← Int.natAbs_sq z]
    exact_mod_cast Iff.rfl
  simp_rw [hcast]
  have hz : ∀ x y : ℤ,
      ∑ z ∈ Finset.Icc (-(Z : ℤ)) Z,
        (if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z.natAbs ^ 2 then (1 : ℕ) else 0) =
      ∑ z ∈ Finset.range (Z + 1),
        q0 z * (if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z ^ 2 then 1 else 0) := by
    intro x y
    exact q1 Z (fun z => if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z ^ 2 then 1 else 0)
  simp_rw [hz]
  have hy : ∀ x : ℤ,
      ∑ y ∈ Finset.Icc (-(Y : ℤ)) Y,
        ∑ z ∈ Finset.range (Z + 1),
          q0 z * (if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z ^ 2 then 1 else 0) =
      ∑ y ∈ Finset.range (Y + 1),
        q0 y * ∑ z ∈ Finset.range (Z + 1),
          q0 z * (if n = a * x.natAbs ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0) := by
    intro x
    exact q1 Y (fun y =>
      ∑ z ∈ Finset.range (Z + 1), q0 z * (if n = a * x.natAbs ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0))
  simp_rw [hy]
  rw [q1 X (fun x =>
    ∑ y ∈ Finset.range (Y + 1),
      q0 y * ∑ z ∈ Finset.range (Z + 1),
        q0 z * (if n = a * x ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0))]
  unfold q3
  simp_rw [q2]

private def q5 (n : ℕ) : Bool :=
  decide (0 < n) && decide (n % 4 ≠ 0) && decide (n % 9 ≠ 0) &&
  decide (n % 25 ≠ 0) && decide (n % 49 ≠ 0) && decide (n % 121 ≠ 0)

private lemma q6 {n p : ℕ} (hp : 2 ≤ p) (hsq : Squarefree n) :
    n % (p * p) ≠ 0 := by
  intro hmod
  have hu : IsUnit p := hsq p (Nat.dvd_of_mod_eq_zero hmod)
  rw [Nat.isUnit_iff] at hu
  omega

private lemma q7 {n : ℕ} (hsq : Squarefree n) :
    q5 n = true := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
  simp only [q5, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hpos,
    q6 (p := 2) (by omega) hsq⟩,
    q6 (p := 3) (by omega) hsq⟩,
    q6 (p := 5) (by omega) hsq⟩,
    q6 (p := 7) (by omega) hsq⟩,
    q6 (p := 11) (by omega) hsq⟩

set_option maxRecDepth 8192 in
private lemma q8 :
    ∀ i : Fin 127,
      let n := i.val
      q5 n = true → n % 2 = 1 →
        2 * q3 2 1 32 7 11 1 n = q3 2 1 8 7 11 3 n →
        n ∈ [5, 7, 13, 15, 21, 23, 29, 31, 37, 39, 41, 47, 53, 55, 61, 65, 69, 71, 77, 79, 85, 87, 93, 95, 101, 103, 109, 111, 119] := by
  decide +kernel

private lemma q9 (n : ℕ) (hn : n < 127) :
    (CongruentNumber.A n).ncard = q3 2 1 32 7 11 1 n := by
  have h := q4 2 1 32 7 11 1 n (by omega) (by omega) (by omega)
  convert h using 2
  ext ⟨x, y, z⟩
  simp only [CongruentNumber.A, Set.mem_setOf_eq, Nat.cast_ofNat, Nat.cast_one, one_mul]

private lemma q10 (n : ℕ) (hn : n < 127) :
    (CongruentNumber.B n).ncard = q3 2 1 8 7 11 3 n := by
  have h := q4 2 1 8 7 11 3 n (by omega) (by omega) (by omega)
  convert h using 2
  ext ⟨x, y, z⟩
  simp only [CongruentNumber.B, Set.mem_setOf_eq, Nat.cast_ofNat, Nat.cast_one, one_mul]

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_converse_R1.H1 := by
  intro n hn hsqf hpar hc
  rw [q9 n hn, q10 n hn] at hc
  have hsqb : q5 n = true := q7 hsqf
  have hmod : n % 2 = 1 := by rcases hpar with ⟨k, rfl⟩; omega
  have hmem := q8 ⟨n, hn⟩ hsqb hmod hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3 / 2, 20 / 3, 41 / 6, by norm_num, by norm_num⟩
  · exact ⟨35 / 12, 24 / 5, 337 / 60, by norm_num, by norm_num⟩
  · exact ⟨323 / 30, 780 / 323, 106921 / 9690, by norm_num, by norm_num⟩
  · exact ⟨15 / 2, 4, 17 / 2, by norm_num, by norm_num⟩
  · exact ⟨7 / 2, 12, 25 / 2, by norm_num, by norm_num⟩
  · exact ⟨41496 / 3485, 80155 / 20748, 905141617 / 72306780, by norm_num, by norm_num⟩
  · exact ⟨99 / 910, 52780 / 99, 48029801 / 90090, by norm_num, by norm_num⟩
  · exact ⟨720 / 287, 8897 / 360, 2566561 / 103320, by norm_num, by norm_num⟩
  · exact ⟨777923 / 6090, 450660 / 777923, 605170417321 / 4737551070, by norm_num, by norm_num⟩
  · exact ⟨5 / 2, 156 / 5, 313 / 10, by norm_num, by norm_num⟩
  · exact ⟨123 / 20, 40 / 3, 881 / 60, by norm_num, by norm_num⟩
  · exact ⟨11547216 / 2097655, 98589785 / 5773608, 217287944875297 / 12111037689240, by norm_num, by norm_num⟩
  · exact ⟨1472112483 / 202332130, 21447205780 / 1472112483, 4850493897329785961 / 297855654284978790, by norm_num, by norm_num⟩
  · exact ⟨117 / 10, 1100 / 117, 17561 / 1170, by norm_num, by norm_num⟩
  · exact ⟨6428003 / 1423110, 173619420 / 6428003, 250510625883241 / 9147755349330, by norm_num, by norm_num⟩
  · exact ⟨65 / 6, 12, 97 / 6, by norm_num, by norm_num⟩
  · exact ⟨437 / 104, 624 / 19, 65425 / 1976, by norm_num, by norm_num⟩
  · exact ⟨1320 / 427, 30317 / 660, 12974641 / 281820, by norm_num, by norm_num⟩
  · exact ⟨525 / 848, 18656 / 75, 15820337 / 63600, by norm_num, by norm_num⟩
  · exact ⟨335946000 / 2950969, 233126551 / 167973000, 56434050774922081 / 495683115837000, by norm_num, by norm_num⟩
  · exact ⟨77 / 6, 1020 / 77, 8521 / 462, by norm_num, by norm_num⟩
  · exact ⟨3484 / 1925, 167475 / 1742, 322446497 / 3353350, by norm_num, by norm_num⟩
  · exact ⟨1140 / 259, 8029 / 190, 2090761 / 49210, by norm_num, by norm_num⟩
  · exact ⟨1443 / 34, 6460 / 1443, 2093801 / 49062, by norm_num, by norm_num⟩
  · exact ⟨44538033219 / 1326635050, 267980280100 / 44538033219, 2015242462949760001961 / 59085715926389725950, by norm_num, by norm_num⟩
  · exact ⟨16286253110943816 / 441394452081515, 45463628564396045 / 8143126555471908, 134130664938047228374702001079697 / 3594330884182957394223708580620, by norm_num, by norm_num⟩
  · exact ⟨2077 / 210, 45780 / 2077, 10537321 / 436170, by norm_num, by norm_num⟩
  · exact ⟨35 / 2, 444 / 35, 1513 / 70, by norm_num, by norm_num⟩
  · exact ⟨1547 / 60, 120 / 13, 21361 / 780, by norm_num, by norm_num⟩

end
