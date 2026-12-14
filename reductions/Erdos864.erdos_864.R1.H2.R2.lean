import OMAReductions.R_Erdos864_erdos_864_R1

/-!
# Erdős 864: a signed test on the difference graph

Author: Ethan
Credit: @Ethant35

For distinct shifts i and j put d = dist i j. Colour their edge by +1
if d is witnessed by two reflected pairs, −1 if d is missing, and zero
otherwise. The exceptional-sum condition implies that the overlap of
the two translates is exactly one plus the edge colour. This exact
identity permits signed coefficients.

H1 is proved below for arbitrary finite sets and real coefficients.
For a set of k marks violating the desired bound, we first prove that
for every q with 2 m² k q ≤ N, q positive, some prefix q, 2q, …, uq
with k < u < 2mk has more than (u+2k)/3 repeated gaps in excess of
missing gaps. In particular all steps with 24 m⁴ q² ≤ N are tested.

H2 asks only about maximum-cardinality examples passing this obstruction.
It allows deleting a small fraction of the marks, then seeks coefficients of total mass one
with small squared norm and a bound on the signed edge sum relative to
the size of the translated support. No interval assumption is needed
on the shifts. The last estimate is the unresolved part.
-/

namespace OMA.R_Erdos864_erdos_864_R1_H2_R2

open Finset
open scoped Pointwise Classical

/-- Cauchy–Schwarz on a real linear combination of translates. -/
def H1 : Prop :=
  ∀ (A T : Finset ℕ) (w : ℕ → ℝ), ∑ i ∈ T, w i = 1 →
    (A.card : ℝ)^2 ≤ ((A + T).card : ℝ) *
      ∑ i ∈ T, ∑ j ∈ T, w i * w j *
        ((A.filter (fun a => a + Nat.dist i j ∈ A)).card : ℝ)

/-- A signed kernel test involving only the marked edges, support and
dispersion. It suffices to find one test for one large subset. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    (∀ C : Finset ℕ, C ⊆ Icc 1 N →
      (∃ s : ℕ, ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C,
        a ≤ b → c ≤ d → a+b = c+d → (a,b) ≠ (c,d) → a+b = s) → C.card ≤ A.card) →
    ∀ s : ℕ, (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a+b = c+d → (a,b) ≠ (c,d) → a+b = s) →
    (∀ q : ℕ, 0 < q → 2*m^2*A.card*q ≤ N →
      ∃ u : ℕ, A.card < u ∧ u < 2*m*A.card ∧
        4*u + 2*A.card < 3 * (∑ j ∈ range u,
          (A.filter (fun a => a + q*(j+1) ∈ A)).card)) →
    ∃ B : Finset ℕ, B ⊆ A ∧ 2*m*A.card ≤ (2*m+1)*B.card ∧
    ∃ (T : Finset ℕ) (w : ℕ → ℝ), ∑ i ∈ T, w i = 1 ∧
      (B + T).card ≤ 2*N ∧
      6*(m : ℝ)*B.card*(∑ i ∈ T, (w i)^2) ≤ 1 ∧
      let edge := fun i j : ℕ =>
        let d := Nat.dist i j
        if i = j then (0 : ℝ)
        else if ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a+d ∈ B ∧ b+d ∈ B ∧ s = a+b+d then 1
        else if ∃ a ∈ B, a+d ∈ B then 0 else -1
      3*(m : ℝ)*(B + T).card*(1 + ∑ i ∈ T, ∑ j ∈ T, w i * w j * edge i j) ≤
        (4*(m : ℝ)+1)*N

section Details

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos864.erdos_864.R3.lean#L64-L75 (via LTS Wiki)
private lemma pair_eq_or_swap_of_minmax_eq {i₁ i₂ j₁ j₂ : ℕ}
    (h1 : min i₁ i₂ = min j₁ j₂) (h2 : max i₁ i₂ = max j₁ j₂) :
    (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁) := by
  rcases le_total i₁ i₂ with hi | hi <;> rcases le_total j₁ j₂ with hj | hj
  · simp only [min_eq_left hi, max_eq_right hi, min_eq_left hj, max_eq_right hj] at h1 h2
    exact Or.inl ⟨h1, h2⟩
  · simp only [min_eq_left hi, max_eq_right hi, min_eq_right hj, max_eq_left hj] at h1 h2
    exact Or.inr ⟨h1, h2⟩
  · simp only [min_eq_right hi, max_eq_left hi, min_eq_left hj, max_eq_right hj] at h1 h2
    exact Or.inr ⟨h2, h1⟩
  · simp only [min_eq_right hi, max_eq_left hi, min_eq_right hj, max_eq_left hj] at h1 h2
    exact Or.inl ⟨h2, h1⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos864.erdos_864.R3.lean#L80-L84 (via LTS Wiki)
private lemma min_add_max_nat (u v : ℕ) : min u v + max u v = u + v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos864.erdos_864.R3.lean#L86-L89 (via LTS Wiki)
private lemma min_mem {A : Finset ℕ} {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) : min u v ∈ A := by
  rcases min_cases u v with ⟨e, _⟩ | ⟨e, _⟩
  · rwa [e]
  · rwa [e]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos864.erdos_864.R3.lean#L91-L94 (via LTS Wiki)
private lemma max_mem {A : Finset ℕ} {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) : max u v ∈ A := by
  rcases max_cases u v with ⟨e, _⟩ | ⟨e, _⟩
  · rwa [e]
  · rwa [e]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos864.erdos_864.R3.lean#L97-L115 (via LTS Wiki)
private lemma pair_sum_eq (A : Finset ℕ) (s : ℕ)
    (hcol : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s)
    (h : ℕ) (hh : 0 < h) {x : ℕ} (hx : x ∈ A) (hxh : x + h ∈ A)
    {y : ℕ} (hy : y ∈ A) (hyh : y + h ∈ A) (hxy : x ≠ y) :
    s = x + y + h := by
  have hne : (min x (y + h), max x (y + h)) ≠ (min y (x + h), max y (x + h)) := by
    intro heq
    have h1 : min x (y + h) = min y (x + h) := congrArg Prod.fst heq
    have h2 : max x (y + h) = max y (x + h) := congrArg Prod.snd heq
    rcases pair_eq_or_swap_of_minmax_eq h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hxy e1
    · omega
  have hs := hcol (min x (y + h)) (min_mem hx hyh) (max x (y + h)) (max_mem hx hyh)
    (min y (x + h)) (min_mem hy hxh) (max y (x + h)) (max_mem hy hxh)
    min_le_max min_le_max
    (by rw [min_add_max_nat, min_add_max_nat]; omega) hne
  have hsum : min x (y + h) + max x (y + h) = x + (y + h) := min_add_max_nat _ _
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos864.erdos_864.R3.lean#L134-L147 (via LTS Wiki)
theorem filter_card_le_two (A : Finset ℕ) (s : ℕ)
    (hcol : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s)
    (h : ℕ) (hh : 0 < h) :
    (A.filter (fun x => x + h ∈ A)).card ≤ 2 := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hcon
  simp only [Finset.mem_filter] at hx hy hz
  have h1 : s = x + y + h := pair_sum_eq A s hcol h hh hx.1 hx.2 hy.1 hy.2 hxy
  have h2 : s = x + z + h := pair_sum_eq A s hcol h hh hx.1 hx.2 hz.1 hz.2 hxz
  have hyz' : y = z := by omega
  exact hyz hyz'

/-- Positive and negative edge contributions are both exact. In particular,
a negative coefficient cannot reverse an unaccounted inequality. -/
lemma gap_colour (A : Finset ℕ) (s : ℕ)
    (hcol : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a+b = c+d → (a,b) ≠ (c,d) → a+b = s)
    (i j : ℕ) :
    let d := Nat.dist i j
    let colour := if i = j then (0 : ℝ)
      else if ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a+d ∈ A ∧ b+d ∈ A ∧ s = a+b+d then 1
      else if ∃ a ∈ A, a+d ∈ A then 0 else -1
    ((A.filter (fun a => a+d ∈ A)).card : ℝ) =
      1 + colour + if i = j then ((A.card : ℝ)-1) else 0 := by
  intro d colour
  by_cases hij : i = j
  · subst j
    simp [colour, d]
  have hd : 0 < d := by dsimp [d, Nat.dist]; omega
  have bound := filter_card_le_two A s hcol d hd
  let G := A.filter (fun a => a+d ∈ A)
  have twice : 1 < G.card ↔
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a+d ∈ A ∧ b+d ∈ A ∧ s = a+b+d := by
    rw [one_lt_card]
    simp only [G, mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, hne⟩
      exact ⟨a, ha, b, hb, hne, ha', hb',
        pair_sum_eq A s hcol d hd ha ha' hb hb' hne⟩
    · rintro ⟨a,ha,b,hb,hne,ha',hb',_⟩
      exact ⟨a, ⟨ha,ha'⟩, b, ⟨hb,hb'⟩, hne⟩
  have once : 0 < G.card ↔ ∃ a ∈ A, a+d ∈ A := by
    simp [card_pos, Finset.Nonempty, G]
  dsimp only [colour]
  simp only [if_neg hij, ← twice, ← once]
  change (G.card : ℝ) = _
  change G.card ≤ 2 at bound
  split_ifs
  · rw [show G.card = 2 by omega]; norm_num
  · rw [show G.card = 1 by omega]; norm_num
  · rw [show G.card = 0 by omega]; norm_num

/-- The overlap count is independent of the common translation. -/
lemma translate_overlap (A : Finset ℕ) (i j : ℕ) :
    (A.image (· + i) ∩ A.image (· + j)).card =
      (A.filter (fun a => a + Nat.dist i j ∈ A)).card := by
  wlog h : i ≤ j generalizing i j
  · rw [inter_comm, Nat.dist_comm]
    exact this j i (le_of_not_ge h)
  have he : A.image (· + i) ∩ A.image (· + j) =
      (A.filter (fun a => a + Nat.dist i j ∈ A)).image (· + j) := by
    ext x
    simp only [mem_inter, mem_image, mem_filter, Nat.dist_eq_sub_of_le h]
    constructor
    · rintro ⟨⟨a, ha, he⟩, b, hb, he'⟩
      refine ⟨b, ⟨hb, ?_⟩, he'⟩
      rwa [show b + (j-i) = a by omega]
    · rintro ⟨b, ⟨hb, hd⟩, he⟩
      exact ⟨⟨b + (j-i), hd, by omega⟩, b, hb, he⟩
  rw [he, card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]

theorem signed_translate_bound : H1 := by
  intro A T w hw
  let S := A + T
  let U := fun i : ℕ => A.image (· + i)
  let F := fun i z : ℕ => if z ∈ U i then (1 : ℝ) else 0
  let V := fun z : ℕ => ∑ i ∈ T, w i * F i z
  have sub (i : ℕ) (hi : i ∈ T) : U i ⊆ S := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_add.mpr ⟨a, ha, i, hi, rfl⟩
  have mass (i : ℕ) (hi : i ∈ T) : ∑ z ∈ S, F i z = A.card := by
    have h : S.filter (· ∈ U i) = U i := by
      ext z
      exact mem_filter.trans (and_iff_right_of_imp (fun hz => sub i hi hz))
    dsimp only [F]
    rw [sum_boole, h, card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
  have overlap (i j : ℕ) (hi : i ∈ T) :
      ∑ z ∈ S, F i z * F j z =
        ((A.filter (fun a => a + Nat.dist i j ∈ A)).card : ℝ) := by
    have h : S.filter (· ∈ U i ∩ U j) = U i ∩ U j := by
      ext z
      exact mem_filter.trans (and_iff_right_of_imp (fun hz => sub i hi (mem_inter.mp hz).1))
    calc
      _ = ∑ z ∈ S, if z ∈ U i ∩ U j then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun z _ => ?_
        simp only [F, mem_inter]
        split_ifs <;> simp_all only [and_self, one_mul, zero_mul, mul_zero, and_false,
          false_and, not_true_eq_false]
      _ = _ := by rw [sum_boole, h]; exact_mod_cast translate_overlap A i j
  have hmass : ∑ z ∈ S, V z = (A.card : ℝ) := by
    dsimp only [V]
    rw [sum_comm]
    calc
      _ = ∑ i ∈ T, w i * A.card := sum_congr rfl fun i hi => by
        rw [← mul_sum, mass i hi]
      _ = _ := by rw [← sum_mul, hw, one_mul]
  have hsquare : ∑ z ∈ S, (V z)^2 =
      ∑ i ∈ T, ∑ j ∈ T, w i * w j *
        ((A.filter (fun a => a + Nat.dist i j ∈ A)).card : ℝ) := by
    simp only [V, sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← overlap i j hi, mul_sum]
    exact sum_congr rfl fun z _ => mul_mul_mul_comm _ _ _ _
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) V
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hmass,
    hsquare] using hcs

/-- A finite estimate in terms of a signed graph and the squared norm.
There is no positivity restriction on the coefficients. -/
theorem graph_bound (hcs : H1) (B T : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∑ i ∈ T, w i = 1) (edge : ℕ → ℕ → ℝ)
    (he : ∀ i j : ℕ, ((B.filter (fun a => a + Nat.dist i j ∈ B)).card : ℝ) =
      1 + edge i j + if i = j then ((B.card : ℝ)-1) else 0) :
    (B.card : ℝ)^2 ≤ ((B + T).card : ℝ) *
      (1 + (∑ i ∈ T, ∑ j ∈ T, w i * w j * edge i j) +
        (B.card - 1 : ℝ) * ∑ i ∈ T, (w i)^2) := by
  refine (hcs B T w hw).trans_eq ?_
  have hv : (∑ i ∈ T, ∑ j ∈ T, w i * w j) = 1 := by
    rw [← sum_mul_sum, hw, mul_one]
  have hd : (∑ i ∈ T, ∑ j ∈ T,
      w i * w j * (if i = j then (B.card - 1 : ℝ) else 0)) =
      (B.card - 1 : ℝ) * ∑ i ∈ T, (w i)^2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [mul_ite, mul_zero, sum_ite_eq_of_mem _ _ _ hi]
    ring
  simp only [he, mul_add, mul_one, sum_add_distrib, hv, hd]

/-- Uniform coefficients recover an integer form of the translate bound. -/
lemma unweighted_energy (hcs : H1) (A T : Finset ℕ) (ht : 0 < T.card) :
    A.card^2 * T.card^2 ≤ (A + T).card *
      ∑ i ∈ T, ∑ j ∈ T, (A.filter (fun a => a + Nat.dist i j ∈ A)).card := by
  have ht' : (0 : ℝ) < T.card := by positivity
  have hw : ∑ _i ∈ T, ((T.card : ℝ)⁻¹) = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ ht'.ne']
  have h := hcs A T (fun _ => (T.card : ℝ)⁻¹) hw
  simp only [← mul_sum] at h
  rw [← sq, inv_pow, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h
  exact_mod_cast h

/-- The two sides of any row of an arithmetic progression are prefixes
of the same list of difference counts. -/
lemma progression_row (f : ℕ → ℕ) {q t i k r : ℕ} (hi : i < t)
    (h0 : f 0 = k)
    (h : ∀ u : ℕ, u < t → 3 * (∑ j ∈ range u, f (q*(j+1))) ≤ 4*u+r) :
    3 * (∑ j ∈ range t, f (Nat.dist (q*i) (q*j))) ≤ 3*k + 4*(t-1) + 2*r := by
  let u := t - i - 1
  have ht : t = i+(u+1) := by dsimp [u]; omega
  have hL : ∑ j ∈ range i, f (q * Nat.dist i j) =
      ∑ j ∈ range i, f (q*(j+1)) := by
    rw [← sum_range_reflect (fun j => f (q*(j+1)))]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le this.le]
    rw [show i-1-j+1 = i-j by omega]
  simp only [Nat.dist_mul_left]
  rw [ht, sum_range_add, hL, sum_range_succ']
  simp only [Nat.dist_eq_sub_of_le (Nat.le_add_right i _), Nat.add_sub_cancel_left,
    mul_zero, h0]
  have h1 := h i hi
  have h2 := h u (by omega)
  omega

/-- A finite step-q bound, valid with an additive tolerance r on every
prefix. No hypothesis about repeated sums is needed in this lemma. -/
theorem progression_bound (hcs : H1) {N t q r : ℕ} (A : Finset ℕ)
    (ha : A ⊆ Icc 1 N) (ht : 0 < t) (hq : 0 < q)
    (h : ∀ u : ℕ, u < t →
      3 * (∑ j ∈ range u, (A.filter (fun a => a + q*(j+1) ∈ A)).card) ≤ 4*u+r) :
    3*t*A.card^2 ≤ (N+q*t)*(3*A.card + 4*(t-1) + 2*r) := by
  let T := (range t).image (q*·)
  let f := fun d : ℕ => (A.filter (fun a => a+d ∈ A)).card
  let R := 3*A.card + 4*(t-1) + 2*r
  have hinj : Function.Injective (q*·) := fun _ _ h' => Nat.mul_left_cancel hq h'
  have hc : T.card = t := by rw [show T = _ from rfl, card_image_of_injective _ hinj, card_range]
  have h0 : f 0 = A.card := by simp [f]
  have hrow (x : ℕ) (hx : x ∈ T) : 3 * (∑ y ∈ T, f (Nat.dist x y)) ≤ R := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    dsimp only [T]
    rw [sum_image hinj.injOn]
    exact progression_row f (mem_range.mp hi) h0 h
  have he : 3 * (∑ x ∈ T, ∑ y ∈ T, f (Nat.dist x y)) ≤ t*R := by
    rw [mul_sum]
    simpa only [hc, smul_eq_mul] using
      (sum_le_card_nsmul T (fun x => 3 * (∑ y ∈ T, f (Nat.dist x y))) R hrow)
  have hs : (A+T).card ≤ N+q*t := by
    have hh : A+T ⊆ Icc 1 (N+q*t) := by
      intro z hz
      obtain ⟨a, ha', x, hx, rfl⟩ := mem_add.mp hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hl, hu⟩ := mem_Icc.mp (ha ha')
      exact mem_Icc.mpr ⟨hl.trans (Nat.le_add_right _ _),
        Nat.add_le_add hu (Nat.mul_le_mul_left _ (mem_range.mp hi).le)⟩
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hh
  have hu := unweighted_energy hcs A T (hc ▸ ht)
  rw [hc] at hu
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ = 3*(A.card^2*t^2) := by ring
    _ ≤ 3*((A+T).card * (∑ x ∈ T, ∑ y ∈ T, f (Nat.dist x y))) :=
      Nat.mul_le_mul_left 3 hu
    _ = (A+T).card * (3 * (∑ x ∈ T, ∑ y ∈ T, f (Nat.dist x y))) := by ring
    _ ≤ (N+q*t)*(t*R) := Nat.mul_le_mul hs he
    _ = _ := by dsimp [R]; ring

/-- A violation forces excessive difference counts on every sufficiently
short arithmetic progression. The prefix length must exceed the number
of marks. Singleton gaps contribute one and missing gaps contribute zero. -/
theorem progression_obstruction (hcs : H1) {m N : ℕ} (hm : 1 ≤ m)
    (A : Finset ℕ) (ha : A ⊆ Icc 1 N) (s : ℕ)
    (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a+b = c+d → (a,b) ≠ (c,d) → a+b = s)
    (hbad : 4*(m+1)^2*N < 3*m^2*A.card^2) :
    ∀ q : ℕ, 0 < q → 2*m^2*A.card*q ≤ N →
    ∃ u : ℕ, A.card < u ∧ u < 2*m*A.card ∧
      4*u + 2*A.card < 3 * (∑ j ∈ range u,
        (A.filter (fun a => a + q*(j+1) ∈ A)).card) := by
  intro q hq hlimit
  have hk : 0 < A.card := by
    by_contra! h
    rw [show A.card = 0 by omega] at hbad
    simp at hbad
  let t := 2*m*A.card
  have ht : 0 < t := by dsimp [t]; positivity
  by_contra! hno
  have hsmall (u : ℕ) (hu : u < t) :
      3 * (∑ j ∈ range u, (A.filter (fun a => a + q*(j+1) ∈ A)).card) ≤
      4*u + 2*A.card := by
    by_cases hx : A.card < u
    · exact hno u hx hu
    have h2 : ∑ j ∈ range u, (A.filter (fun a => a + q*(j+1) ∈ A)).card ≤ u*2 := by
      simpa only [card_range, smul_eq_mul] using
        (sum_le_card_nsmul (range u) (fun j => (A.filter (fun a => a + q*(j+1) ∈ A)).card)
          2 (fun j _ => filter_card_le_two A s hs (q*(j+1)) (by positivity)))
    omega
  have hbound := progression_bound hcs A ha ht hq hsmall
  have hspan : m*(N+q*t) ≤ (m+1)*N := by
    rw [mul_add, add_mul, one_mul, show m*(q*t) = 2*m^2*A.card*q by dsimp [t]; ring]
    omega
  have he : m*(3*A.card + 4*(t-1) + 2*(2*A.card)) ≤ 4*(m+1)*t := by
    calc
      _ ≤ m*(4*t+7*A.card) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 4*(m+1)*t := by dsimp [t]; nlinarith
  apply hbad.not_ge
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ = m^2 * (3*t*A.card^2) := by ring
    _ ≤ m^2 * ((N+q*t)*(3*A.card + 4*(t-1) + 2*(2*A.card))) :=
      Nat.mul_le_mul_left _ hbound
    _ = (m*(N+q*t)) * (m*(3*A.card + 4*(t-1) + 2*(2*A.card))) := by ring
    _ ≤ ((m+1)*N) * (4*(m+1)*t) := Nat.mul_le_mul hspan he
    _ = _ := by ring

/-- For fixed m the available steps grow at least on the scale √N.
This follows already from the elementary translate estimate. -/
theorem allowed_steps (hcs : H1) {N m q : ℕ} (A : Finset ℕ) (ha : A ⊆ Icc 1 N)
    (s : ℕ) (hs : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a+b = c+d → (a,b) ≠ (c,d) → a+b = s)
    (hq : 24*m^4*q^2 ≤ N) : 2*m^2*A.card*q ≤ N := by
  have hk : A.card ≤ N := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card ha
  by_cases hn : N = 0
  · simp [show A.card = 0 by omega]
  have hn' := Nat.pos_of_ne_zero hn
  have hsquare : A.card^2 ≤ 6*N := by
    have hU := unweighted_energy hcs A (range N) (by simpa using hn')
    have hunion : (A+range N).card ≤ 2*N := by
      have h : A+range N ⊆ range (2*N) := by
        intro x hx
        obtain ⟨a,ha',j,hj,rfl⟩ := mem_add.mp hx
        have := (mem_Icc.mp (ha ha')).2
        have := mem_range.mp hj
        exact mem_range.mpr (by omega)
      simpa only [card_range] using card_le_card h
    have hrow (i : ℕ) : (∑ j ∈ range N,
        (A.filter (fun a => a + Nat.dist i j ∈ A)).card) ≤ 3*N := by
      calc
        _ ≤ ∑ j ∈ range N, (2 + if i = j then N else 0) := by
          refine sum_le_sum fun j hj => ?_
          split_ifs with hij
          · subst j
            simpa using hk.trans (Nat.le_add_left N 2)
          · have hd : 0 < Nat.dist i j := by unfold Nat.dist; omega
            exact filter_card_le_two A s hs _ hd
        _ ≤ 3*N := by
          rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_ite_eq]
          split_ifs <;> omega
    have he := sum_le_card_nsmul (range N) _ (3*N) (fun i _ => hrow i)
    rw [card_range, smul_eq_mul] at he
    rw [card_range] at hU
    apply Nat.le_of_mul_le_mul_right _ (show 0 < N^2 by positivity)
    exact hU.trans ((Nat.mul_le_mul hunion he).trans_eq (by ring))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = 4*m^4*q^2*A.card^2 := by ring
    _ ≤ 4*m^4*q^2*(6*N) := Nat.mul_le_mul_left _ hsquare
    _ = (24*m^4*q^2)*N := by ring
    _ ≤ N*N := Nat.mul_le_mul_right _ hq
    _ = _ := by ring

private lemma certificate_arithmetic {m N a b u e v : ℝ}
    (hm : 1 ≤ m) (hn : 0 ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (htrim : 2*m*a ≤ (2*m+1)*b) (hs : u ≤ 2*N)
    (hnorm : 6*m*b*v ≤ 1) (hscore : 3*m*u*(1+e) ≤ (4*m+1)*N)
    (hbound : b^2 ≤ u*(1+e+(b-1)*v)) :
    3*m^2*a^2 ≤ 4*(m+1)^2*N := by
  have hm0 : 0 < m := by linarith
  have hcost : 3*m*u*((b-1)*v) ≤ N := by
    calc
      _ ≤ 3*m*u*(b*v) := by gcongr; linarith
      _ ≤ 3*m*(2*N)*(b*v) := by gcongr
      _ = (6*m*b*v)*N := by ring
      _ ≤ 1*N := mul_le_mul_of_nonneg_right hnorm hn
      _ = N := one_mul _
  have hB : 3*m*b^2 ≤ (4*m+2)*N := by
    calc
      _ ≤ 3*m*(u*(1+e+(b-1)*v)) := by gcongr
      _ = 3*m*u*(1+e) + 3*m*u*((b-1)*v) := by ring
      _ ≤ (4*m+1)*N + N := add_le_add hscore hcost
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show 0 < 4*m by positivity)
  calc
    _ = 3*m*(2*m*a)^2 := by ring
    _ ≤ 3*m*((2*m+1)*b)^2 := by gcongr
    _ = (2*m+1)^2*(3*m*b^2) := by ring
    _ ≤ (2*m+1)^2*((4*m+2)*N) := by gcongr
    _ = ((2*m+1)^2*(4*m+2))*N := by ring
    _ ≤ (4*m*(4*(m+1)^2))*N := by
      apply mul_le_mul_of_nonneg_right _ hn
      nlinarith
    _ = _ := by ring

end Details

theorem main : H1 → H2 → OMA.R_Erdos864_erdos_864_R1.H2 := by
  intro hcs ht m hm
  obtain ⟨N₀, hN₀⟩ := ht m hm
  refine ⟨N₀, ?_⟩
  intro N hN A hsub hcol
  let P := fun C : Finset ℕ => ∃ s : ℕ, ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C,
      a ≤ b → c ≤ d → a+b = c+d → (a,b) ≠ (c,d) → a+b = s
  let F := (Icc 1 N).powerset.filter P
  have hA : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr hsub, hcol⟩
  obtain ⟨C, hC, hmax⟩ := F.exists_max_image Finset.card ⟨A, hA⟩
  have hAC := hmax A hA
  obtain ⟨hC', s, hs⟩ := mem_filter.mp hC
  have hmC (D : Finset ℕ) (hd : D ⊆ Icc 1 N) (hp : P D) : D.card ≤ C.card :=
    hmax D (mem_filter.mpr ⟨mem_powerset.mpr hd, hp⟩)
  by_cases hdone : 3*m^2*C.card^2 ≤ 4*(m+1)^2*N
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hAC 2)).trans hdone
  have hforce := progression_obstruction hcs hm C (mem_powerset.mp hC') s hs (lt_of_not_ge hdone)
  obtain ⟨B,hB,htrim,T,w,hw,hu,hv,he⟩ :=
    hN₀ N hN C (mem_powerset.mp hC') hmC s hs hforce
  have hb : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      a ≤ b → c ≤ d → a+b = c+d → (a,b) ≠ (c,d) → a+b = s :=
    fun a ha b hb c hc d hd => hs a (hB ha) b (hB hb) c (hB hc) d (hB hd)
  let edge := fun i j : ℕ =>
    let d := Nat.dist i j
    if i = j then (0 : ℝ)
    else if ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a+d ∈ B ∧ b+d ∈ B ∧ s = a+b+d then 1
    else if ∃ a ∈ B, a+d ∈ B then 0 else -1
  have bound := graph_bound hcs B T w hw edge (gap_colour B s hb)
  have htrim' : 2*m*A.card ≤ (2*m+1)*B.card :=
    (Nat.mul_le_mul_left _ hAC).trans htrim
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hresult : 3*(m : ℝ)^2*A.card^2 ≤ 4*((m : ℝ)+1)^2*N := by
    exact certificate_arithmetic (u := ((B + T).card : ℝ)) (b := (B.card : ℝ))
      (e := ∑ i ∈ T, ∑ j ∈ T, w i * w j * edge i j) (v := ∑ i ∈ T, (w i)^2)
      hm' (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast htrim') (by exact_mod_cast hu) hv he bound
  exact_mod_cast hresult

end OMA.R_Erdos864_erdos_864_R1_H2_R2
