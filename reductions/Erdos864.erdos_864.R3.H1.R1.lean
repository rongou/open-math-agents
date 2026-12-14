import OMAReductions.R_Erdos864_erdos_864_R3

/-!
# Weighted translates for the dense reflected case of Erdős 864

The starting point is the arbitrary shift argument in the discussion of
https://github.com/1337isnot1337/solved-conjectures/issues/1120
(arithmetic support and reflected-core capacity). We allow a separate
natural weight for every mark and charge each output position only the
maximum over incoming marks of their squared weights, with a factor
of two on each reflected mark before taking the maximum.

Write k for the size of A and p for the number of marks paired at sum s.
H1 is proved here as H1_proved. It implies the desired inequality for
N ≥ 32 m⁴ whenever 1000p ≤ 457k or the sum lies outside (N/3, 5N/3).
For unit weights it bounds k² by (1 + k/|T|)(|A+T| + |P+T|), where
T is any nonempty shift set and P is the set of paired marks.

H2 concerns the mixed case in which every choice of shifts and weights
has large cost. H3 concerns ordinary Sidon sets of one parity avoiding
x+y+z=u. To see the connection, take the distances between paired marks.
A relation of that form would equate a sum below s with a cross sum.
Using H3 at twice the precision absorbs a centre mark and a fraction
at most 1/(4(m+1)) of unpaired marks. Even shifts and division by two
also settle the case where the distances miss any interval [u,v) of
length at least N/3 in [0,N). Thus H3 only needs the sets without
such a gap.
-/

-- Reduction Erdos864.erdos_864.R3.H1.R1 of step Erdos864.erdos_864.R3.H1
-- Credit: @Eloitor

namespace OMA.R_Erdos864_erdos_864_R3_H1_R1

open Finset
open scoped Pointwise

/-- Count a pair of overlapping translates by its lower endpoint. -/
lemma shifted_inter (B : Finset ℕ) {i j : ℕ} (h : i < j) :
    (B.image (· + i) ∩ B.image (· + j)).card =
      (B.filter fun x => x + (j-i) ∈ B).card := by
  symm
  apply card_bij (fun x _ => x + j)
  · intro x hx
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_image.mpr ⟨_, hx', by omega⟩, mem_image.mpr ⟨x, hx, rfl⟩⟩
  · intro x _ y _ hxy
    omega
  · intro z hz
    obtain ⟨hi, hj⟩ := mem_inter.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    obtain ⟨y, hy, he⟩ := mem_image.mp hi
    have e : x + (j-i) = y := by omega
    exact ⟨x, mem_filter.mpr ⟨hx, e.symm ▸ hy⟩, rfl⟩

lemma translate_subset {B T S : Finset ℕ} (hs : B + T ⊆ S) {i : ℕ} (hi : i ∈ T) :
    B.image (· + i) ⊆ S := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  exact hs (mem_add.mpr ⟨x, hx, i, hi, rfl⟩)

lemma second_moment (B T S : Finset ℕ) (hs : B + T ⊆ S) :
    (∑ z ∈ S, (∑ i ∈ T, if z ∈ B.image (· + i) then 1 else 0)^2) =
      ∑ i ∈ T, ∑ j ∈ T, (B.image (· + i) ∩ B.image (· + j)).card := by
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem, inter_eq_right.mpr (translate_subset hs hi), sum_ite_mem]
  simp

/-- Subtract half the second moment of the reflected subset. Each nonzero
difference now costs at most one, even when it occurs twice. -/
lemma energy_bound (A P T : Finset ℕ) (hP : P ⊆ A)
    (hd : ∀ d : ℕ, 0 < d → 2*(A.filter fun a => a+d ∈ A).card ≤
      2+(P.filter fun a => a+d ∈ P).card) :
    2 * (∑ z ∈ A + T, (∑ i ∈ T, if z ∈ A.image (· + i) then 1 else 0)^2) ≤
      2*T.card*(T.card+A.card) +
      ∑ z ∈ A + T, (∑ i ∈ T, if z ∈ P.image (· + i) then 1 else 0)^2 := by
  rw [second_moment A T _ (Subset.refl _), second_moment P T _ (add_subset_add hP (Subset.refl _))]
  have off (i j : ℕ) (h : i < j) :
      2*(A.image (· + i) ∩ A.image (· + j)).card ≤
      2+(P.image (· + i) ∩ P.image (· + j)).card := by
    rw [shifted_inter A h, shifted_inter P h]
    exact hd _ (by omega)
  calc
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, (2 + (if i = j then 2*A.card else 0) +
        (P.image (· + i) ∩ P.image (· + j)).card) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rcases lt_trichotomy i j with hij | rfl | hij
      · simpa only [if_neg hij.ne, add_zero] using off i j hij
      · rw [if_pos rfl, inter_self, card_image_of_injective _ (fun _ _ he => Nat.add_right_cancel he)]
        omega
      · rw [if_neg hij.ne', add_zero, inter_comm, inter_comm (P.image (· + i))]
        exact off j i hij
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, sum_const, smul_eq_mul]
      rw [show (∑ i ∈ T, if i ∈ T then 2*A.card else 0) = T.card * (2*A.card) by
        simp]
      ring

lemma weighted_mass (A T : Finset ℕ) (w : ℕ → ℕ) :
    (∑ z ∈ A + T, ∑ i ∈ T, if z ∈ A.image (· + i) then w (z-i) else 0) =
      T.card * ∑ a ∈ A, w a := by
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ T, ∑ a ∈ A, w a := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_ite_mem, inter_eq_right.mpr (translate_subset (Subset.refl (A + T)) hi),
        sum_image (fun _ _ _ _ he => Nat.add_right_cancel he)]
      simp
    _ = _ := by simp

lemma local_cost (T : Finset ℕ) (r v p : ℕ → ℕ) (D : ℕ)
    (h : ∀ i ∈ T, ∀ j ∈ T, 2*r i*r j + D*p i*p j ≤ 2*D*v i*v j) :
    2 * (∑ i ∈ T, r i)^2 + D * (∑ i ∈ T, p i)^2 ≤ 2*D*(∑ i ∈ T, v i)^2 := by
  have hh := sum_le_sum (s := T) fun i hi => sum_le_sum (s := T) (h i hi)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at hh
  simpa only [sq, mul_assoc] using hh

lemma image_cost {B : Finset ℕ} {z i : ℕ} {f : ℕ → ℕ} {D : ℕ}
    (h : ∀ a ∈ B, a+i = z → f a ≤ D) (hz : z ∈ B.image (· + i)) :
    f (z-i) ≤ D := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
  simpa using h a ha rfl

/-- At each position, the product of two weights costs at most D. If both
marks are reflected the same product costs at most D/2. -/
lemma point_bound (A P T : Finset ℕ) (hP : P ⊆ A) (w D : ℕ → ℕ)
    (hw : ∀ a ∈ A, ∀ i ∈ T, (w a)^2 ≤ D (a+i))
    (hp : ∀ a ∈ P, ∀ i ∈ T, 2*(w a)^2 ≤ D (a+i)) (z : ℕ) :
    2 * (∑ i ∈ T, if z ∈ A.image (· + i) then w (z-i) else 0)^2 +
      D z * (∑ i ∈ T, if z ∈ P.image (· + i) then 1 else 0)^2 ≤
      2 * D z * (∑ i ∈ T, if z ∈ A.image (· + i) then 1 else 0)^2 := by
  have ha (i : ℕ) (hi : i ∈ T) (hz : z ∈ A.image (· + i)) : (w (z-i))^2 ≤ D z :=
    image_cost (f := fun a => (w a)^2) (fun a h e => e ▸ hw a h i hi) hz
  have hb (i : ℕ) (hi : i ∈ T) (hz : z ∈ P.image (· + i)) : 2*(w (z-i))^2 ≤ D z :=
    image_cost (f := fun a => 2*(w a)^2) (fun a h e => e ▸ hp a h i hi) hz
  apply local_cost
  intro i hi j hj
  by_cases ei : z ∈ A.image (· + i)
  · by_cases ej : z ∈ A.image (· + j)
    · rw [if_pos ei, if_pos ej, if_pos ei, if_pos ej]
      have h := two_mul_le_add_sq (w (z-i)) (w (z-j))
      by_cases pi : z ∈ P.image (· + i)
      · by_cases pj : z ∈ P.image (· + j)
        · rw [if_pos pi, if_pos pj]
          linarith only [h, hb i hi pi, hb j hj pj]
        · rw [if_neg pj]
          linarith only [h, ha i hi ei, ha j hj ej]
      · rw [if_neg pi]
        linarith only [h, ha i hi ei, ha j hj ej]
    · have nj : z ∉ P.image (· + j) := fun h => ej (image_mono _ hP h)
      simp [ej, nj]
  · have ni : z ∉ P.image (· + i) := fun h => ei (image_mono _ hP h)
    simp [ei, ni]

/-- A version of Cauchy-Schwarz with a correction term on both sides.
All arithmetic, including the subtraction, is over natural numbers. -/
lemma corrected_cs (S : Finset ℕ) (r v p D : ℕ → ℕ) (E : ℕ)
    (hp : ∀ z ∈ S, p z ≤ v z)
    (he : 2*(∑ z ∈ S, (v z)^2) ≤ 2*E + ∑ z ∈ S, (p z)^2)
    (hr : ∀ z ∈ S, 2*(r z)^2 + D z * (p z)^2 ≤ 2*D z*(v z)^2) :
    (∑ z ∈ S, r z)^2 ≤ (∑ z ∈ S, D z) * E := by
  let g := fun z => 2*(v z)^2 - (p z)^2
  have hg (z : ℕ) (hz : z ∈ S) : g z + (p z)^2 = 2*(v z)^2 := by
    have := Nat.pow_le_pow_left (hp z hz) 2
    exact Nat.sub_add_cancel (by omega)
  have hsum : (∑ z ∈ S, g z) ≤ 2*E := by
    have h := sum_congr (s₁ := S) rfl hg
    rw [sum_add_distrib, ← mul_sum] at h
    omega
  have hlocal (z : ℕ) (hz : z ∈ S) : (2*r z)^2 ≤ (2*D z)*g z := by
    have h := congrArg (fun x => D z * x) (hg z hz)
    linarith only [h, hr z hz]
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun z => 2*r z) (f := fun z => 2*D z) (g := g)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) hlocal
  rw [← mul_sum, ← mul_sum] at hcs
  have h := hcs.trans (Nat.mul_le_mul_left _ hsum)
  linarith only [h]

/-- Finite weighted expansion inequality. This step is proved below.
It needs only the indicated difference counts, with no bound on the diameter. -/
def H1 : Prop :=
  ∀ (A P T : Finset ℕ), P ⊆ A →
    (∀ d : ℕ, 0 < d → 2*(A.filter fun a => a+d ∈ A).card ≤
      2+(P.filter fun a => a+d ∈ P).card) →
    ∀ w D : ℕ → ℕ,
    (∀ a ∈ A, ∀ i ∈ T, (w a)^2 ≤ D (a+i)) →
    (∀ a ∈ P, ∀ i ∈ T, 2*(w a)^2 ≤ D (a+i)) →
    (T.card * ∑ a ∈ A, w a)^2 ≤ (∑ z ∈ A + T, D z) * (T.card * (T.card + A.card))

theorem H1_proved : H1 := by
  intro A P T hP hd w D hw hp
  rw [← weighted_mass A T w]
  have h := energy_bound A P T hP hd
  rw [mul_assoc 2 T.card] at h
  refine corrected_cs _ _ _ _ _ _ ?_ h (fun z _ => point_bound A P T hP w D hw hp z)
  intro z _
  refine sum_le_sum fun i _ => ?_
  by_cases hz : z ∈ P.image (· + i)
  · simp [hz, show z ∈ A.image (· + i) from image_mono _ hP hz]
  · simp [hz]

lemma reflected_differences (A : Finset ℕ) (s : ℕ)
    (hc : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s) :
    let P := A.filter (fun a => s-a ∈ A)
    ∀ d : ℕ, 0 < d → 2*(A.filter fun a => a+d ∈ A).card ≤
      2+(P.filter fun a => a+d ∈ P).card := by
  intro P d hd
  have h := OMA.R_Erdos864_erdos_864_R3.filter_card_le_two A s hc d hd
  by_cases hsmall : (A.filter fun a => a+d ∈ A).card ≤ 1
  · omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (lt_of_not_ge hsmall)
  obtain ⟨hxa, hxd⟩ := mem_filter.mp hx
  obtain ⟨hya, hyd⟩ := mem_filter.mp hy
  obtain ⟨h₁,h₂,h₃,h₄⟩ :=
    OMA.R_Erdos864_erdos_864_R3.two_pairs A s hc d hd x hxa hxd y hya hyd hxy
  have hbig : 1 < (P.filter fun a => a+d ∈ P).card :=
    one_lt_card.mpr ⟨x, mem_filter.mpr ⟨h₁,h₂⟩, y, mem_filter.mpr ⟨h₃,h₄⟩, hxy⟩
  omega

/-- The unweighted specialization counts the translated core twice. -/
lemma expansion_bound (hf : H1) (A P T : Finset ℕ) (hP : P ⊆ A)
    (hd : ∀ d : ℕ, 0 < d → 2*(A.filter fun a => a+d ∈ A).card ≤
      2+(P.filter fun a => a+d ∈ P).card) :
    (T.card * A.card)^2 ≤ ((A+T).card + (P+T).card) * (T.card * (T.card + A.card)) := by
  let D := fun z => 1 + if z ∈ P+T then 1 else 0
  have hw : ∀ a ∈ A, ∀ i ∈ T, (1:ℕ)^2 ≤ D (a+i) := by
    intro a _ i _
    simp [D]
  have hp : ∀ a ∈ P, ∀ i ∈ T, 2*(1:ℕ)^2 ≤ D (a+i) := by
    intro a ha i hi
    have hm : a+i ∈ P+T := mem_add.mpr ⟨a,ha,i,hi,rfl⟩
    simp [D, hm]
  have h := hf A P T hP hd (fun _ => 1) D hw hp
  have hd' : (∑ z ∈ A + T, D z) = (A+T).card + (P+T).card := by
    unfold D
    rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr (add_subset_add hP (Subset.refl T))]
    simp
  rw [hd'] at h
  simpa using h

lemma translate_card (A : Finset ℕ) (b N t : ℕ)
    (h : ∀ a ∈ A, b ≤ a ∧ a ≤ N) :
    (A + range t).card ≤ N - b + t := by
  have hs : A + range t ⊆ Ico b (N+t) := by
    intro z hz
    obtain ⟨a, ha, i, hi, rfl⟩ := mem_add.mp hz
    obtain ⟨hl,hu⟩ := h a ha
    have := mem_range.mp hi
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have := card_le_card hs
  rw [Nat.card_Ico] at this
  omega

lemma short_window (hf : H1) (A P : Finset ℕ) (hP : P ⊆ A)
    (hd : ∀ d : ℕ, 0 < d → 2*(A.filter fun a => a+d ∈ A).card ≤
      2+(P.filter fun a => a+d ∈ P).card)
    (m N : ℕ) (hN : 32*m^4 ≤ N) (ha : A ⊆ Icc 1 N) (hk : 0 < A.card) :
    2*m^2*A.card ≤ N := by
  have h := expansion_bound hf A P (range A.card) hP hd
  rw [card_range] at h
  have hka : A.card ≤ N := by simpa using card_le_card ha
  have hA := translate_card A 0 N A.card (fun a h => ⟨by omega, (mem_Icc.mp (ha h)).2⟩)
  have hsub := card_le_card (add_subset_add hP (Subset.refl (range A.card)))
  have hs : (A + range A.card).card + (P + range A.card).card ≤ 4*N := by omega
  have hsq : A.card^2 ≤ 8*N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < A.card^2 by positivity)
    have h' := h.trans (Nat.mul_le_mul_right _ hs)
    linarith only [h']
  have hsq' : (2*m^2*A.card)^2 ≤ N^2 := by
    linarith only [Nat.mul_le_mul_left (4*m^4) hsq, Nat.mul_le_mul_right N hN]
  exact (Nat.pow_le_pow_iff_left two_ne_zero).mp hsq'

lemma sharp_of_cost {k t m N L M C : ℕ}
    (hm : 1 ≤ m) (hk : 0 < k) (ht : m*k ≤ t) (hL : 0 < L)
    (hmass : L*k ≤ M) (hcost : 3*m*C ≤ 4*(m+1)*N*L^2)
    (he : (t*M)^2 ≤ C*(t*(t+k))) :
    3*m^2*k^2 ≤ 4*(m+1)^2*N := by
  have ht' : 0 < t := lt_of_lt_of_le (Nat.mul_pos hm hk) ht
  have hm' := Nat.pow_le_pow_left (Nat.mul_le_mul_left t hmass) 2
  have htk : m*(t+k) ≤ (m+1)*t := by linarith only [ht]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (t*L)^2 by positivity)
  have hc := Nat.mul_le_mul hcost htk
  linarith only [Nat.mul_le_mul_left (3*m^2) (hm'.trans he), Nat.mul_le_mul_left t hc]

/-- The rational weight 7071/10000 lies just below the inverse square
root of two. It extends the range 5p ≤ 2k of the parent reduction. -/
lemma moderate_core (hf : H1) (A P : Finset ℕ) (hP : P ⊆ A)
    (hd : ∀ d : ℕ, 0 < d → 2*(A.filter fun a => a+d ∈ A).card ≤
      2+(P.filter fun a => a+d ∈ P).card)
    (m N : ℕ) (hm : 1 ≤ m) (ha : A ⊆ Icc 1 N) (hk : 0 < A.card)
    (hshort : 2*m^2*A.card ≤ N) (hc : 1000*P.card ≤ 457*A.card) :
    3*m^2*A.card^2 ≤ 4*(m+1)^2*N := by
  let w := fun a => if a ∈ P then 7071 else 10000
  let T := range (m*A.card)
  have he := hf A P T hP hd w (fun _ => 100000000)
    (by intro a _ i _; unfold w; split <;> norm_num)
    (by intro a ha' i _; simp [w, ha'])
  have ht : T.card = m*A.card := card_range _
  refine sharp_of_cost hm hk ht.ge (show 0 < 8661 by decide) ?_ ?_ he
  · have eq : (∑ a ∈ A, w a) + 2929*P.card = 10000*A.card := by
      have hh : (∑ a ∈ A, if a ∈ P then 2929 else 0) = 2929*P.card := by
        rw [sum_ite_mem, inter_eq_right.mpr hP, sum_const, smul_eq_mul, mul_comm]
      rw [← hh, ← sum_add_distrib]
      calc
        _ = ∑ _a ∈ A, 10000 := by
          refine sum_congr rfl fun a _ => ?_
          unfold w
          split <;> norm_num
        _ = _ := by simp [mul_comm]
    omega
  · rw [sum_const, smul_eq_mul]
    have hb := translate_card A 0 N (m*A.card) (fun a h => ⟨by omega, (mem_Icc.mp (ha h)).2⟩)
    rw [Nat.sub_zero] at hb
    unfold T
    linarith only [Nat.mul_le_mul_left m hb, hshort, Nat.zero_le (m*N), Nat.zero_le N]

/-- At either end of the range of sums the reflected marks lie in an
interval of length at most N/3. No condition on their proportion is needed. -/
lemma outer_sum (hf : H1) (A : Finset ℕ) (m N s : ℕ) (hm : 1 ≤ m)
    (ha : A ⊆ Icc 1 N) (hk : 0 < A.card) (hshort : 2*m^2*A.card ≤ N)
    (hs : 3*s ≤ N ∨ 5*N ≤ 3*s)
    (hc : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s) :
    3*m^2*A.card^2 ≤ 4*(m+1)^2*N := by
  let P := A.filter (fun a => s-a ∈ A)
  let t := m*A.card
  have hb : 3*(P + range t).card ≤ N + 3*t := by
    rcases hs with hl | hu
    · have h := translate_card P 0 s t (by
        intro a h
        have := (mem_Icc.mp (ha (mem_filter.mp h).2)).1
        omega)
      omega
    · have h := translate_card P (s-N) N t (by
        intro a h
        obtain ⟨h₁,h₂⟩ := mem_filter.mp h
        have := (mem_Icc.mp (ha h₂)).2
        exact ⟨by omega, (mem_Icc.mp (ha h₁)).2⟩)
      omega
  have hA := translate_card A 0 N t (fun a h => ⟨by omega, (mem_Icc.mp (ha h)).2⟩)
  rw [Nat.sub_zero] at hA
  have he := expansion_bound hf A P (range t) (filter_subset _ A) (reflected_differences A s hc)
  rw [card_range] at he
  refine sharp_of_cost hm hk (le_refl t) (show 0 < 1 by decide) (by simp) ?_ he
  have hmt : 2*m*t ≤ N := by unfold t; linarith only [hshort]
  linarith only [Nat.mul_le_mul_left m hb, Nat.mul_le_mul_left m hA, hmt, Nat.zero_le N]

/-- The mixed case has a large core, many unpaired marks, a central sum and
large expansion for every weighting and every sufficiently large shift set.
In particular, taking unit weights forces the sum of the sizes of the two
translated sets to exceed 4(m+1)N/(3m). -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    ∀ s : ℕ, N < 3*s → 3*s < 5*N →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s) →
    let P := A.filter (fun a => s-a ∈ A)
    457*A.card < 1000*P.card → A.card < 4*(m+1)*(A.card-P.card) →
    (∀ T : Finset ℕ, m*A.card ≤ T.card → ∀ w D : ℕ → ℕ,
      (∀ a ∈ A, ∀ i ∈ T, (w a)^2 ≤ D (a+i)) →
      (∀ a ∈ P, ∀ i ∈ T, 2*(w a)^2 ≤ D (a+i)) →
      ∀ L : ℕ, 0 < L → L*A.card ≤ ∑ a ∈ A, w a →
      4*(m+1)*N*L^2 < 3*m*(∑ z ∈ A + T, D z)) →
    3*m^2*A.card^2 ≤ 4*(m+1)^2*N

/-- For the nearly symmetric case it suffices to study ordinary Sidon sets
of one parity meeting every interval of length at least N/3 in [0,N)
and having no relation x + y + z = u, repetitions allowed. -/
def H3 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ B : Finset ℕ, B ⊆ Icc 1 (N-1) →
    (∀ x ∈ B, ∀ y ∈ B, x % 2 = y % 2) →
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B,
      x ≤ y → z ≤ u → x+y = z+u → (x,y) = (z,u)) →
    (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B, x+y+z ≠ u) →
    (∀ u v : ℕ, v ≤ N → N ≤ 3*(v-u) → ∃ x ∈ B, x ∈ Ico u v) →
    3*m^2*B.card^2 ≤ (m+1)^2*N

/-- Each reflected pair contributes its positive distance. If a centre
mark is present, it contributes no distance and accounts for the one. -/
lemma distance_set (A : Finset ℕ) (N s : ℕ) (ha : A ⊆ Icc 1 N)
    (hc : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s) :
    let P := A.filter (fun a => s-a ∈ A)
    ∃ B : Finset ℕ, P.card ≤ 2*B.card+1 ∧ B ⊆ Icc 1 (N-1) ∧
      (∀ x ∈ B, ∀ y ∈ B, x % 2 = y % 2) ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B,
        x ≤ y → z ≤ u → x+y = z+u → (x,y) = (z,u)) ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B, x+y+z ≠ u) := by
  intro P
  let L := P.filter (fun a => 2*a < s)
  let B := L.image (fun a => s-2*a)
  have spec (a : ℕ) (h : a ∈ L) : a ∈ A ∧ s-a ∈ A ∧ 2*a < s := by
    obtain ⟨hp, hl⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2, hl⟩
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · have hsub : P ⊆ (L ∪ L.image (fun a => s-a)) ∪ {s/2} := by
      intro a h
      obtain ⟨hx,hy⟩ := mem_filter.mp h
      have := (mem_Icc.mp (ha hy)).1
      rcases lt_trichotomy (2*a) s with hl | he | hu
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,hl⟩))
      · exact mem_union_right _ (mem_singleton.mpr (by omega))
      · have eq : s-(s-a) = a := by omega
        have h' : s-a ∈ P := mem_filter.mpr ⟨hy, by rwa [eq]⟩
        have h'' : s-a ∈ L := mem_filter.mpr ⟨h', by omega⟩
        exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,h'',eq⟩))
    have hb : B.card = L.card := by
      refine card_image_of_injOn ?_
      intro a ha' b hb' he
      have hl := (spec a ha').2.2
      have hr := (spec b hb').2.2
      change s-2*a = s-2*b at he
      omega
    rw [hb]
    apply (card_le_card hsub).trans
    apply (card_union_le _ _).trans
    rw [card_singleton]
    have hi : (L.image (fun a => s-a)).card ≤ L.card := card_image_le
    have := card_union_le L (L.image (fun a => s-a))
    omega
  · intro x hx
    obtain ⟨a, h, rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂,hl⟩ := spec a h
    have hlo := (mem_Icc.mp (ha h₁)).1
    have hhi := (mem_Icc.mp (ha h₂)).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x hx y hy
    obtain ⟨a, h, rfl⟩ := mem_image.mp hx
    obtain ⟨b, h', rfl⟩ := mem_image.mp hy
    have hla := (spec a h).2.2
    have hlb := (spec b h').2.2
    omega
  · intro x hx y hy z hz u hu
    obtain ⟨a, h₁, rfl⟩ := mem_image.mp hx
    obtain ⟨b, h₂, rfl⟩ := mem_image.mp hy
    obtain ⟨c, h₃, rfl⟩ := mem_image.mp hz
    obtain ⟨d, h₄, rfl⟩ := mem_image.mp hu
    obtain ⟨ha',_,la⟩ := spec a h₁
    obtain ⟨hb',_,lb⟩ := spec b h₂
    obtain ⟨hc',_,lc⟩ := spec c h₃
    obtain ⟨hd',_,ld⟩ := spec d h₄
    intro hxy hzu he
    have eq : (b,a) = (d,c) := by
      by_contra hn
      have := hc b hb' a ha' d hd' c hc' (by omega) (by omega) (by omega) hn
      omega
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl
  · intro x hx y hy z hz u hu
    obtain ⟨a, h₁, rfl⟩ := mem_image.mp hx
    obtain ⟨b, h₂, rfl⟩ := mem_image.mp hy
    obtain ⟨c, h₃, rfl⟩ := mem_image.mp hz
    obtain ⟨d, h₄, rfl⟩ := mem_image.mp hu
    obtain ⟨ha',_,la⟩ := spec a h₁
    obtain ⟨hb',_,lb⟩ := spec b h₂
    obtain ⟨_,hc',lc⟩ := spec c h₃
    obtain ⟨hd',_,ld⟩ := spec d h₄
    intro he
    rcases le_total a b with hab | hba
    · have := hc a ha' b hb' d hd' (s-c) hc' hab (by omega) (by omega)
        (fun h => by have := (Prod.mk.inj h).2; omega)
      omega
    · have := hc b hb' a ha' d hd' (s-c) hc' hba (by omega) (by omega)
        (fun h => by have := (Prod.mk.inj h).2; omega)
      omega

/-- For ordinary Sidon sets the correction term disappears. -/
lemma sidon_differences (B : Finset ℕ)
    (hs : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B,
      x ≤ y → z ≤ u → x+y = z+u → (x,y) = (z,u)) :
    ∀ d : ℕ, 0 < d → 2*(B.filter fun a => a+d ∈ B).card ≤
      2+((∅ : Finset ℕ).filter fun a => a+d ∈ (∅ : Finset ℕ)).card := by
  intro d hd
  suffices (B.filter fun a => a+d ∈ B).card ≤ 1 by omega
  by_contra ht
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (lt_of_not_ge ht)
  obtain ⟨hx,hxd⟩ := mem_filter.mp hx
  obtain ⟨hy,hyd⟩ := mem_filter.mp hy
  have he (a b : ℕ) (ha : a ∈ B) (had : a+d ∈ B) (hb : b ∈ B) (hbd : b+d ∈ B)
      (hab : a < b) : False := by
    rcases le_total (a+d) b with h | h
    · have h' := hs a ha _ hbd _ had b hb (by omega) h (by omega)
      have := (Prod.mk.inj h').1
      omega
    · have h' := hs a ha _ hbd b hb _ had (by omega) h (by omega)
      have := (Prod.mk.inj h').1
      omega
  rcases hxy.lt_or_gt with h | h
  · exact he x y hx hxd hy hyd h
  · exact he y x hy hyd hx hxd h

/-- Even translates preserve parity. Halving therefore loses no marks
and a missing interval gives a saving in the size of the support. -/
lemma gap_support (B : Finset ℕ) (N t u v : ℕ) (hB : B ⊆ Icc 1 (N-1))
    (hpar : ∀ x ∈ B, ∀ y ∈ B, x % 2 = y % 2)
    (hv : v ≤ N) (huv : N ≤ 3*(v-u)) (hgap : ∀ x ∈ B, x ∉ Ico u v)
    (hN : 0 < N) (ht : 0 < t) :
    3*(B + (range t).image (fun i => 2*i)).card ≤ N + 12*t := by
  let S := B + (range t).image (fun i => 2*i)
  have spec (z : ℕ) (hz : z ∈ S) : ∃ a ∈ B, ∃ i < t, a+2*i = z := by
    obtain ⟨a,ha,j,hj,rfl⟩ := mem_add.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ⟨a,ha,i,mem_range.mp hi,rfl⟩
  have hi : Set.InjOn (fun z : ℕ => z/2) S := by
    intro x hx y hy he
    change x/2 = y/2 at he
    obtain ⟨a,ha,i,_,rfl⟩ := spec x hx
    obtain ⟨b,hb,j,_,rfl⟩ := spec y hy
    have := hpar a ha b hb
    omega
  have hsub : S.image (fun z => z/2) ⊆ range (u/2+t) ∪ Ico (v/2) (N/2+t) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨a,ha,i,hi,rfl⟩ := spec x hx
    have h := hgap a ha
    rw [mem_Ico] at h
    have := (mem_Icc.mp (hB ha)).2
    rw [mem_union, mem_range, mem_Ico]
    omega
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injOn hi, card_range, Nat.card_Ico] at h
  change 3*S.card ≤ _
  omega

/-- Large gaps in a one-parity Sidon set already imply the sharp bound.
In particular the lower construction with a gap at the origin is covered. -/
lemma gap_bound (hf : H1) (m N : ℕ) (hm : 1 ≤ m) (hN : 32*(3*m)^4 ≤ N)
    (B : Finset ℕ) (hB : B ⊆ Icc 1 (N-1))
    (hpar : ∀ x ∈ B, ∀ y ∈ B, x % 2 = y % 2)
    (hs : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ u ∈ B,
      x ≤ y → z ≤ u → x+y = z+u → (x,y) = (z,u))
    (u v : ℕ) (hv : v ≤ N) (huv : N ≤ 3*(v-u)) (hgap : ∀ x ∈ B, x ∉ Ico u v) :
    3*m^2*B.card^2 ≤ (m+1)^2*N := by
  by_cases hb : B.card = 0
  · simp [hb]
  have hk := Nat.pos_of_ne_zero hb
  have ht := Nat.mul_pos hm hk
  let t := m*B.card
  let T := (range t).image (fun i => 2*i)
  have hcard : T.card = t := by
    unfold T
    rw [card_image_of_injective _ (fun i j h => by omega), card_range]
  have hd := sidon_differences B hs
  have hsub : B ⊆ Icc 1 N := by
    intro x hx
    have := mem_Icc.mp (hB hx)
    exact mem_Icc.mpr ⟨this.1,by omega⟩
  have hw := short_window hf B ∅ (empty_subset _) hd (3*m) N hN hsub hk
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hg := gap_support B N t u v hB hpar hv huv hgap hn ht
  have he := expansion_bound hf B ∅ T (empty_subset _) hd
  rw [hcard, empty_add, card_empty, add_zero] at he
  have hc : 3*m*(B+T).card ≤ (m+1)*N := by
    have hw' : 12*m*t ≤ N := by
      unfold t
      linarith only [hw, Nat.zero_le (m^2*B.card)]
    unfold T
    linarith only [Nat.mul_le_mul_left m hg, hw']
  have he' : m*B.card^2 ≤ (B+T).card*(m+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m*B.card^2 by positivity)
    unfold t at he
    linarith only [he]
  linarith only [Nat.mul_le_mul_left (3*m) he', Nat.mul_le_mul_right (m+1) hc]

lemma absorb_outliers (k p b m N : ℕ) (hlarge : 4*(m+1) ≤ k)
    (hu : 4*(m+1)*(k-p) ≤ k) (hb : p ≤ 2*b + 1)
    (hs : 3*(2*m)^2*b^2 ≤ (2*m+1)^2*N) :
    3*m^2*k^2 ≤ 4*(m+1)^2*N := by
  have he : k ≤ 2*b + 1 + (k-p) := by omega
  have h : (2*m+1)*k ≤ 4*(m+1)*b := by
    linarith only [Nat.mul_le_mul_left (4*(m+1)) he, hlarge, hu]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*m+1)^2 by positivity)
  linarith only [Nat.mul_le_mul_left (3*m^2) (Nat.pow_le_pow_left h 2),
    Nat.mul_le_mul_left (4*(m+1)^2) hs]

theorem main : H1 → H2 → H3 → OMA.R_Erdos864_erdos_864_R3.H1 := by
  intro hf hrem hsym m hm
  obtain ⟨N₀, h₀⟩ := hrem m hm
  obtain ⟨N₁, h₁⟩ := hsym (2*m) (by omega)
  refine ⟨max (max N₀ N₁) (max (max (32*m^4) (32*(3*(2*m))^4)) ((4*(m+1))^2)), ?_⟩
  intro N hN A ha s hc hdense
  simp only [max_le_iff] at hN
  obtain ⟨⟨hn, hs⟩, ⟨hn', hgapN⟩, htiny⟩ := hN
  let P := A.filter (fun a => s-a ∈ A)
  have hP : P ⊆ A := filter_subset _ _
  have hk : 0 < A.card := by
    change 2*A.card < 5*P.card at hdense
    have := card_le_card hP
    omega
  have hd := reflected_differences A s hc
  have hw := short_window hf A P hP hd m N hn' ha hk
  by_cases hsmall : 1000*P.card ≤ 457*A.card
  · exact moderate_core hf A P hP hd m N hm ha hk hw hsmall
  by_cases hout : 3*s ≤ N ∨ 5*N ≤ 3*s
  · exact outer_sum hf A m N s hm ha hk hw hout hc
  by_cases hu : 4*(m+1)*(A.card-P.card) ≤ A.card
  · by_cases hlarge : 4*(m+1) ≤ A.card
    · obtain ⟨B,hb,hsub,hpar,hsi,hfree⟩ := distance_set A N s ha hc
      apply absorb_outliers _ _ _ _ _ hlarge hu hb
      by_cases cover : ∀ u v : ℕ, v ≤ N → N ≤ 3*(v-u) → ∃ x ∈ B, x ∈ Ico u v
      · exact h₁ N hs B hsub hpar hsi hfree cover
      · push Not at cover
        obtain ⟨u,v,hv,huv,hgap⟩ := cover
        exact gap_bound hf (2*m) N (by omega) hgapN B hsub hpar hsi u v hv huv hgap
    · have hsq := (Nat.pow_le_pow_left (le_of_not_ge hlarge) 2).trans htiny
      exact Nat.mul_le_mul (by nlinarith : 3*m^2 ≤ 4*(m+1)^2) hsq
  by_contra bad
  apply bad
  apply h₀ N hn A ha s (by omega) (by omega) hc (lt_of_not_ge hsmall) (lt_of_not_ge hu)
  intro T ht w D hw' hp L hL hmass
  exact lt_of_not_ge fun hcost =>
    bad (sharp_of_cost hm hk ht hL hmass hcost (hf A P T hP hd w D hw' hp))

end OMA.R_Erdos864_erdos_864_R3_H1_R1
