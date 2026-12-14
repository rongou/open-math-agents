import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H1_R1
import Mathlib

-- Proof of Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1.R1.H1.R1.H1
-- Credit: @tharunekam

/-! The finite Sidon pair and one-interval inequalities below are credited
to connoranderson’s accepted reduction Erdos1191.erdos_1191.parts.i.R3.H2.R1,
PR 18715, blob
8431b34d761f2698549274618f24dfde595cad6c. Its original dyadic count credits
Ronandt (PR 772). The checker permits only the target parent followed by
Mathlib imports, so these three named canonical lemmas are reproduced under
a local namespace. The peak and shell proof uses O'Bryant, arXiv:2606.28651,
for the shifted-window method. -/

namespace W96ExplicitPeak

namespace CanonicalInput
open Finset
open scoped Classical

lemma sidon_diff_inj {A : Set ℕ} (hA : IsSidon A)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (heq : b₁ - a₁ = b₂ - a₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : b₁ + a₂ = b₂ + a₁ := by omega
  rcases hA b₁ hb₁ b₂ hb₂ a₂ ha₂ a₁ ha₁ hsum with ⟨hb, ha⟩ | ⟨hba, _⟩
  · exact ⟨ha.symm, hb⟩
  · omega

lemma sidonCount_mul_pred_le {A : Set ℕ} (hA : IsSidon A) (n : ℕ) :
    ((Finset.Icc 1 n).filter (· ∈ A)).card * (((Finset.Icc 1 n).filter (· ∈ A)).card - 1) ≤ 2 * n := by
  let S : Finset ℕ := (Finset.Icc 1 n).filter (· ∈ A)
  let P : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun p => p.1 < p.2)
  have hP_le : P.card ≤ n := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, S] at hp₁ hp₂
      have ⟨h1, h2⟩ := sidon_diff_inj hA hp₁.1.1.2 hp₁.1.2.2 hp₂.1.1.2 hp₂.1.2.2 hp₁.2 hp₂.2 heq
      exact Prod.ext h1 h2
    have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ))
        (Finset.Icc 1 n : Set ℕ) := by
      intro p hp
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, S,
        Finset.mem_Icc] at hp ⊢
      omega
    have hle := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - p.1) hmaps hinj
    simpa using hle
  have h2P : 2 * P.card = S.card * (S.card - 1) := by
    let Q : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun p => p.2 < p.1)
    have hdisj : Disjoint P Q := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      omega
    have hunion : P ∪ Q = S.offDiag := by
      ext ⟨a, b⟩
      simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      constructor
      · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨ha, hb⟩, hlt⟩)
        · exact ⟨ha, hb, ne_of_lt hlt⟩
        · exact ⟨ha, hb, ne_of_gt hlt⟩
      · rintro ⟨ha, hb, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
        · exact Or.inr ⟨⟨ha, hb⟩, hlt⟩
    have hPQ : P.card = Q.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
    have hoff : S.offDiag.card = S.card * S.card - S.card := Finset.offDiag_card S
    have hcard : P.card + Q.card = S.offDiag.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hmul : S.card * (S.card - 1) = S.card * S.card - S.card := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  change S.card * (S.card - 1) ≤ 2 * n
  omega


lemma annulus_population_reserve (E D : Finset ℕ) (u L r : ℕ)
    (hr : 0 < r) (hI : ∀ a ∈ E, u ≤ a ∧ a < u+L)
    (hS : IsSidon (E : Set ℕ))
    (hD : ∀ a ∈ E, ∀ b ∈ E, a < b → b-a < r → b-a ∈ D) :
    (r * E.card)^2 ≤ (L+r-1) * (r * E.card + 2 * ∑ d ∈ D, (r-d)) := by
  let Z := Ico u (u+(L+r-1))
  let W (z : ℕ) := E.filter (fun a => a ≤ z ∧ z < a+r)
  have hcount : (∑ z ∈ Z, (W z).card) = r * E.card := by
    have cell (a : ℕ) (ha : a ∈ E) : Z.filter (fun z => a ≤ z ∧ z < a+r) = Ico a (a+r) := by
      ext z
      have := hI a ha
      simp only [Z, mem_filter, mem_Ico]
      omega
    simp_rw [W, card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _a ∈ E, r := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [← Finset.sum_filter, ← card_eq_sum_ones, cell a ha]
        simp
      _ = _ := by simp [Nat.mul_comm]
  let P (z : ℕ) := (W z ×ˢ W z).filter (fun p => p.1 < p.2)
  let T := Z.sigma P
  let U := D.sigma (fun d => range (r-d))
  let label (x : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨x.2.2-x.2.1, x.1-x.2.2⟩
  have hpair : T.card ≤ U.card := by
    apply card_le_card_of_injOn label
    · rintro ⟨z,a,b⟩ hx
      simp only [T, mem_coe, mem_sigma, P, W, mem_filter, mem_product] at hx
      obtain ⟨_, ⟨⟨ha,haz,hza⟩,⟨hb,hbz,_⟩⟩,hab⟩ := hx
      exact mem_sigma.mpr ⟨hD a ha b hb hab (by omega), mem_range.mpr (by change z-b < r-(b-a); omega)⟩
    · rintro ⟨z,a,b⟩ hx ⟨w,c,e⟩ hy heq
      simp only [T, mem_coe, mem_sigma, P, W, mem_filter, mem_product] at hx hy
      obtain ⟨_, ⟨⟨ha,haz,_⟩,⟨hb,hbz,_⟩⟩,hab⟩ := hx
      obtain ⟨_, ⟨⟨hc,hcw,_⟩,⟨he,hew,_⟩⟩,hce⟩ := hy
      have hd : b-a = e-c := congrArg Sigma.fst heq
      have hs : z-b = w-e := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) heq
      have hadd : b+c = e+a := by omega
      rcases hS b hb e he c hc a ha hadd with ⟨rfl,rfl⟩ | ⟨h,_⟩
      · have : z=w := by omega
        subst w
        rfl
      · omega
  have hc : (∑ z ∈ Z, (W z).card.choose 2) ≤ ∑ d ∈ D, (r-d) := by
    simpa [T,U,P,card_sigma,card_product_filter_lt] using hpair
  have nsq (n : ℕ) : n^2 = n + 2 * n.choose 2 := by
    cases n with
    | zero => decide
    | succ k =>
      have h := Nat.choose_succ_right_eq (k+1) 1
      simp only [Nat.choose_one_right, Nat.add_one_sub_one] at h
      nlinarith
  have hsq : (∑ z ∈ Z, (W z).card ^ 2) ≤ r * E.card + 2 * ∑ d ∈ D, (r-d) := by
    simp_rw [nsq]
    rw [sum_add_distrib, ← mul_sum, hcount]
    omega
  have hcs := sum_mul_sq_le_sq_mul_sq Z (fun _ => (1 : ℕ)) (fun z => (W z).card)
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hcount] at hcs
  have hZ : Z.card = L+r-1 := by simp [Z]
  rw [hZ] at hcs
  exact hcs.trans (Nat.mul_le_mul_left _ hsq)

end CanonicalInput

/- # A common triangular gap budget for disjoint marked progressions

The one-block input is the canonical CanonicalInput.annulus_population_reserve.
The dyadic specialization uses the actual consecutive endpoint counts. -/

namespace W96PeakBudget

open Finset
open scoped Classical

/-- Disjoint families of positive labels share the triangular budget. -/
theorem gap_families_budget {ι : Type*} (I : Finset ι) (D : ι → Finset ℕ) (h : ℕ)
    (pos : ∀ i ∈ I, ∀ d ∈ D i, 0 < d)
    (unique : ∀ i ∈ I, ∀ j ∈ I, ∀ d ∈ D i, d ∈ D j → i = j) :
    (∑ i ∈ I, ∑ d ∈ D i, (h-d)) ≤ h.choose 2 := by
  classical
  let U := I.sigma (fun i => (D i).sigma (fun d => range (h-d)))
  let V := ((range h) ×ˢ (range h)).filter (fun p => p.1 < p.2)
  let encode (x : Σ _ : ι, Σ _ : ℕ, ℕ) : ℕ × ℕ := (x.2.2, x.2.2 + x.2.1)
  have cap : U.card ≤ V.card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨i,d,z⟩ hx
      simp only [U, mem_coe, mem_sigma, mem_range] at hx
      obtain ⟨hi,hd,hz⟩ := hx
      have hp := pos i hi d hd
      simp only [V, encode, mem_coe, mem_filter, mem_product, mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨i,d,z⟩ hx ⟨j,e,t⟩ hy eqn
      simp only [U, mem_coe, mem_sigma, mem_range] at hx hy
      change (z,z+d) = (t,t+e) at eqn
      obtain ⟨rfl,he⟩ := Prod.mk.inj eqn
      have : d = e := by omega
      subst e
      obtain rfl := unique i hx.1 j hy.1 d hx.2.1 hy.2.1
      rfl
  simpa [U, V, card_sigma, card_product_filter_lt] using cap

/-- Each block consists of the marks base i + q*x with x in E i.
An integer denominator C supports exact inverse-width weights. -/
theorem progression_population_budget {ι : Type*} (I : Finset ι) (A : Set ℕ)
    (sid : IsSidon A) (E : ι → Finset ℕ) (base u width weight : ι → ℕ)
    (q h C : ℕ) (hq : 0 < q) (hh : 0 < h)
    (inside : ∀ i ∈ I, ∀ x ∈ E i, u i ≤ x ∧ x < u i + width i)
    (marks : ∀ i ∈ I, ∀ x ∈ E i, base i + q*x ∈ A)
    (apart : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ E i, ∀ y ∈ E j,
      base i + q*x = base j + q*y → i = j)
    (weights : ∀ i ∈ I, weight i * (width i + h - 1) ≤ C) :
    (∑ i ∈ I, weight i * (h * (E i).card)^2) ≤
      C * (h * (∑ i ∈ I, (E i).card) + 2 * h.choose 2) := by
  classical
  let D (i : ι) := (Ico 1 h).filter
    (fun d => ∃ x ∈ E i, ∃ y ∈ E i, x < y ∧ y-x = d)
  have gap (i : ι) {d : ℕ} (hd : d ∈ D i) :
      ∃ x ∈ E i, ∃ y ∈ E i, x < y ∧ y-x = d := (mem_filter.mp hd).2
  have pos : ∀ i ∈ I, ∀ d ∈ D i, 0 < d := by
    intro i _ d hd
    exact (mem_Ico.mp (mem_filter.mp hd).1).1
  have unique : ∀ i ∈ I, ∀ j ∈ I, ∀ d ∈ D i, d ∈ D j → i = j := by
    intro i hi j hj d hdi hdj
    obtain ⟨a,ha,b,hb,hab,hd⟩ := gap i hdi
    obtain ⟨x,hx,y,hy,hxy,he⟩ := gap j hdj
    have same : b + x = y + a := by omega
    have mulsame := congrArg (q * ·) same
    simp only [Nat.mul_add] at mulsame
    have pairs : (base i + q*b) + (base j + q*x) =
        (base j + q*y) + (base i + q*a) := by omega
    rcases sid _ (marks i hi b hb) _ (marks j hj y hy)
        _ (marks j hj x hx) _ (marks i hi a ha) pairs with hpair | hpair
    · exact apart i hi j hj b hb y hy hpair.1
    · have larger := Nat.mul_lt_mul_of_pos_left hab hq
      have impossible := hpair.1
      omega
  have localSid (i : ι) (hi : i ∈ I) : IsSidon (E i : Set ℕ) := by
    intro a ha b hb c hc d hd eqn
    have scaled := congrArg (q * ·) eqn
    simp only [Nat.mul_add] at scaled
    have eqn' : (base i + q*a) + (base i + q*c) =
        (base i + q*b) + (base i + q*d) := by omega
    have inj {x y : ℕ} (eq : base i + q*x = base i + q*y) : x = y :=
      Nat.eq_of_mul_eq_mul_left hq (by omega)
    rcases sid _ (marks i hi a ha) _ (marks i hi b hb)
        _ (marks i hi c hc) _ (marks i hi d hd) eqn' with hpair | hpair
    · exact Or.inl ⟨inj hpair.1, inj hpair.2⟩
    · exact Or.inr ⟨inj hpair.1, inj hpair.2⟩
  let reserve (i : ι) := ∑ d ∈ D i, (h-d)
  have fit (i : ι) (hi : i ∈ I) : weight i * (h * (E i).card)^2 ≤
      C * (h * (E i).card + 2 * reserve i) := by
    have pop := CanonicalInput.annulus_population_reserve (E i) (D i)
      (u i) (width i) h hh (inside i hi) (localSid i hi) (by
        intro a ha b hb hab small
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, small⟩,a,ha,b,hb,hab,rfl⟩)
    calc
      _ ≤ weight i * ((width i + h - 1) *
          (h * (E i).card + 2 * reserve i)) := Nat.mul_le_mul_left _ pop
      _ = (weight i * (width i + h - 1)) *
          (h * (E i).card + 2 * reserve i) := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (weights i hi)
  have tot : (∑ i ∈ I, reserve i) ≤ h.choose 2 := gap_families_budget I D h pos unique
  calc
    _ ≤ ∑ i ∈ I, C * (h * (E i).card + 2 * reserve i) := sum_le_sum fit
    _ = C * (h * (∑ i ∈ I, (E i).card) + 2 * ∑ i ∈ I, reserve i) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ tot) _)

/-- Consecutive cumulative counts give the exact populations of disjoint
shells. An arbitrary selection of shell indices can be charged. -/
theorem cutoff_population_budget (S : Finset ℕ) (sid : IsSidon (S : Set ℕ))
    (I : Finset ℕ) (cut weight : ℕ → ℕ) (inc : StrictMono cut)
    (h C : ℕ) (hh : 0 < h)
    (weights : ∀ i ∈ I, weight i * (cut (i+1)-cut i + h-1) ≤ C) :
    let count := fun x => (S.filter (· ≤ x)).card
    (∑ i ∈ I, weight i * (h * (count (cut (i+1)) - count (cut i)))^2) ≤
      C * (h * (∑ i ∈ I, (count (cut (i+1)) - count (cut i))) + 2 * h.choose 2) := by
  classical
  let E (i : ℕ) := S.filter (fun x => cut i < x ∧ x ≤ cut (i+1))
  have diff (i : ℕ) : (E i).card =
      (S.filter (· ≤ cut (i+1))).card - (S.filter (· ≤ cut i)).card := by
    have sub : S.filter (· ≤ cut i) ⊆ S.filter (· ≤ cut (i+1)) := by
      intro x hx
      obtain ⟨hx, hle⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx, hle.trans (inc (Nat.lt_succ_self i)).le⟩
    have sets : E i = (S.filter (· ≤ cut (i+1))) \ (S.filter (· ≤ cut i)) := by
      ext x
      by_cases hx : x ∈ S <;> simp [E, hx, and_comm]
    rw [sets, card_sdiff_of_subset sub]
  have inside (i : ℕ) (_ : i ∈ I) (x : ℕ) (hx : x ∈ E i) :
      cut i+1 ≤ x ∧ x < (cut i+1)+(cut (i+1)-cut i) := by
    obtain ⟨_, low, high⟩ := mem_filter.mp hx
    omega
  have marks (i : ℕ) (_ : i ∈ I) (x : ℕ) (hx : x ∈ E i) : 0+1*x ∈ (S : Set ℕ) := by
    simpa using (mem_filter.mp hx).1
  have apart (i : ℕ) (_ : i ∈ I) (j : ℕ) (_ : j ∈ I)
      (x : ℕ) (hx : x ∈ E i) (y : ℕ) (hy : y ∈ E j)
      (eqn : 0+1*x=0+1*y) : i=j := by
    obtain ⟨_, xlow, xhigh⟩ := mem_filter.mp hx
    obtain ⟨_, ylow, yhigh⟩ := mem_filter.mp hy
    have xy : x=y := by simpa using eqn
    rcases lt_trichotomy i j with hij | hij | hij
    · have := inc.monotone (show i+1 ≤ j by omega)
      omega
    · exact hij
    · have := inc.monotone (show j+1 ≤ i by omega)
      omega
  have result := progression_population_budget I (S : Set ℕ) sid E (fun _ => 0)
    (fun i => cut i+1) (fun i => cut (i+1)-cut i) weight 1 h C
    (by decide) hh inside marks apart weights
  simpa only [diff] using result

/-- Zero followed by the dyadic endpoints from exponent j onward. -/
def dyadicCut (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^(j+k)

theorem dyadicCut_strictMono (j : ℕ) : StrictMono (dyadicCut j) := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => simp [dyadicCut]
  | succ k =>
    simp only [dyadicCut, Nat.add_succ, pow_succ]
    have : 0 < (2:ℕ)^(j+k) := by positivity
    omega

/-- Exact finite dyadic budget, including the positive initial prefix at index
zero and any collection of subsequent shells. -/
theorem dyadic_population_budget (S : Finset ℕ) (sid : IsSidon (S : Set ℕ))
    (I : Finset ℕ) (j : ℕ) (weight : ℕ → ℕ) (h C : ℕ) (hh : 0 < h)
    (weights : ∀ i ∈ I, weight i *
      (dyadicCut j (i+1)-dyadicCut j i + h-1) ≤ C) :
    let count := fun x => (S.filter (· ≤ x)).card
    (∑ i ∈ I, weight i * (h * (count (dyadicCut j (i+1)) - count (dyadicCut j i)))^2) ≤
      C * (h * (∑ i ∈ I, (count (dyadicCut j (i+1)) - count (dyadicCut j i))) +
      2 * h.choose 2) :=
  cutoff_population_budget S sid I (dyadicCut j) weight (dyadicCut_strictMono j) h C hh weights

end W96PeakBudget

/- A fully discrete Hardy estimate for quadrupling cutoffs. -/

namespace W96PeakHardy

open Finset

/-- The geometrically weighted sum of the first k positive-index squares. -/
def mass (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 4 * mass f k + f (k+1)^2

theorem mass_eq_sum (f : ℕ → ℕ) (k : ℕ) :
    mass f k = ∑ i ∈ range k, 4^(k-(i+1)) * f (i+1)^2 := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass, ih, mul_sum, sum_range_succ]
    simp only [Nat.sub_self, pow_zero, one_mul]
    apply congrArg (· + f (k+1)^2)
    apply sum_congr rfl
    intro i hi
    have e : (k+1)-(i+1) = (k-(i+1))+1 := by
      have := mem_range.mp hi
      omega
    rw [e, pow_succ]
    ring

/-- Weighted Hardy inequality, including the spare endpoint needed to induct. -/
theorem hardy {b delta : ℕ → ℕ} (zero : b 0 = 0)
    (step : ∀ k, b (k+1) = b k + delta (k+1)) (k : ℕ) :
    mass b k + b k ^ 2 ≤ 4 * mass delta k := by
  have convex (x y : ℕ) : 2 * (x+y)^2 ≤ 4*x^2 + 4*y^2 := by
    rcases le_total x y with h | h
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le (z^2)]
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith [Nat.zero_le (z^2)]
  induction k with
  | zero => simp [mass, zero]
  | succ k ih =>
    simp only [mass, step]
    nlinarith only [ih, convex (b k) (delta (k+1))]

/-- Checkpoints n+1 through 2n furnish n copies of the same normalized
lower bound. All data and arithmetic remain in the natural numbers. -/
theorem checkpoint_mass {b : ℕ → ℕ} {H C n : ℕ}
    (lower : ∀ k, n < k → k ≤ 2*n → H*4^k ≤ C*b k^2) :
    n*H*4^(2*n) ≤ C*mass b (2*n) := by
  have aux (t : ℕ) (ht : t ≤ n) : t*H*4^(n+t) ≤ C*mass b (n+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have prev := ih (by omega)
      have next := lower (n+t+1) (by omega) (by omega)
      change (t+1)*H*4^(n+t+1) ≤ C*(4*mass b (n+t)+b (n+t+1)^2)
      calc
        _ = 4*(t*H*4^(n+t)) + H*4^(n+t+1) := by
          rw [pow_succ (4:ℕ) (n+t)]
          ring
        _ ≤ 4*(C*mass b (n+t)) + C*b (n+t+1)^2 :=
          Nat.add_le_add (Nat.mul_le_mul_left 4 prev) next
        _ = _ := by ring
  simpa only [two_mul] using aux n le_rfl

/-- If all late counts stay above threshold, their increments have positive
energy after the peak is removed. -/
theorem increment_mass {b delta : ℕ → ℕ} {H d n : ℕ} (hn : 0<n)
    (zero : b 0=0) (step : ∀ k, b (k+1)=b k+delta (k+1))
    (lower : ∀ k, n<k → k≤2*n → H*4^k ≤ (52*d*n)*b k^2) :
    H*4^(2*n) ≤ 208*d*mass delta (2*n) := by
  have c := checkpoint_mass lower
  have h := hardy zero step (2*n)
  have hb : mass b (2*n) ≤ 4*mass delta (2*n) := by omega
  have t := c.trans (Nat.mul_le_mul_left (52*d*n) hb)
  have scaled : n*(H*4^(2*n)) ≤ n*(208*d*mass delta (2*n)) := by
    calc
      _ = n*H*4^(2*n) := by ring
      _ ≤ (52*d*n)*(4*mass delta (2*n)) := t
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left scaled hn

/-- A large baseline count has doubled by all of the selected late
checkpoints, unless an index already certifies the required thin scale. -/
theorem late_lower {H m d n j k c : ℕ}
    (hH : 0 < H) (_hd : 0 < d) (hpeak : m^2 ≤ 4*H)
    (hk : n < k) (hind : j+2*k ≤ 13*n) (hexp : 208*d*n ≤ 4^n)
    (thick : H*4^k < d*c^2*(j+2*k)) :
    H*4^k ≤ (52*d*n)*(c-m)^2 := by
  have upperPower := Nat.pow_le_pow_right (by decide : 0<(4:ℕ)) (show n+1 ≤ k by omega)
  rw [pow_succ] at upperPower
  have posPower : 0 < (4:ℕ)^n := by positivity
  have exp : 208*d*n < 4^k := by omega
  have weak := Nat.mul_le_mul_left (d*c^2) hind
  have hm : 2*m ≤ c := by
    by_contra! small
    have sq : c^2 ≤ (2*m)^2 := Nat.pow_le_pow_left small.le 2
    have bound : c^2 ≤ 16*H := by nlinarith only [sq,hpeak]
    have upper := Nat.mul_le_mul (Nat.mul_le_mul_left d bound) hind
    have contradicts := Nat.mul_lt_mul_of_pos_left exp hH
    nlinarith only [thick,upper,contradicts]
  have sq : c^2 ≤ (2*(c-m))^2 :=
    Nat.pow_le_pow_left (by omega) 2
  have compare := Nat.mul_le_mul_right (13*n) (Nat.mul_le_mul_left d sq)
  nlinarith only [thick,weak,compare]

end W96PeakHardy

/- Exact integer capacity for a prefix followed by quadrupling shells. -/

namespace W96PeakQuad

open Finset W96PeakBudget W96PeakHardy

def count (S : Finset ℕ) (x : ℕ) : ℕ := (S.filter (· ≤ x)).card

theorem count_mono (S : Finset ℕ) : Monotone (count S) := by
  intro x y hxy
  apply card_le_card
  intro z hz
  obtain ⟨hz,hle⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,hle.trans hxy⟩

theorem count_zero {S : Finset ℕ} (pos : 0 ∉ S) : count S 0=0 := by
  unfold count
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro a ha hle
  have : a=0 := by omega
  exact pos (this ▸ ha)

theorem count_sq {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    {x : ℕ} (hx : 0<x) : count S x ^ 2 ≤ 4*x := by
  classical
  have eqn (dec : DecidablePred (fun a : ℕ => a ∈ (S : Set ℕ))) :
      (@Finset.filter ℕ (fun a => a ∈ (S : Set ℕ)) dec (Icc 1 x)).card = count S x := by
    unfold count
    apply congrArg Finset.card
    ext a
    simp only [mem_filter, mem_Icc, mem_coe]
    constructor
    · rintro ⟨⟨_,hi⟩,ha⟩
      exact ⟨ha,hi⟩
    · rintro ⟨ha,hi⟩
      have ne : a ≠ 0 := fun e => pos (e ▸ ha)
      exact ⟨⟨by omega,hi⟩,ha⟩
  have bound := CanonicalInput.sidonCount_mul_pred_le sid x
  simp only [eqn] at bound
  rcases lt_or_ge (count S x) 2 with h | h
  · calc
      count S x ^ 2 ≤ (1:ℕ)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = 1 := rfl
      _ ≤ 4*x := by omega
  · have small : count S x ≤ 2 * (count S x-1) := by omega
    have twice := Nat.mul_le_mul_left (count S x) small
    nlinarith only [bound,twice]

def quadCut (H : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => H*4^k

theorem quadCut_strictMono {H : ℕ} (hH : 0<H) : StrictMono (quadCut H) := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => simpa [quadCut] using hH
  | succ k =>
    simp only [quadCut, pow_succ]
    have : 0 < H*4^k := by positivity
    nlinarith only [this]

def increment (S : Finset ℕ) (H k : ℕ) := count S (H*4^k) - count S (H*4^(k-1))

private theorem step_mono (S : Finset ℕ) (H k : ℕ) : count S (H*4^k) ≤ count S (H*4^(k+1)) := by
  apply count_mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem increments_sum (S : Finset ℕ) (H K : ℕ) :
    (∑ i ∈ range K, increment S H (i+1)) + count S H = count S (H*4^K) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have last : increment S H (k+1) = count S (H*4^(k+1)) - count S (H*4^k) := by
      simp only [increment, Nat.add_one_sub_one]
    rw [sum_range_succ,last]
    have he := step_mono S H k
    omega

private theorem pair_bound (h : ℕ) : 2*h.choose 2 ≤ h^2 := by
  cases h with
  | zero => decide
  | succ k =>
    have he := Nat.choose_succ_right_eq (k+1) 1
    simp only [Nat.choose_one_right, Nat.add_one_sub_one] at he
    nlinarith [Nat.zero_le k]

/-- An exact division-free integer version of the triangular budget, with
weights in powers of four and the peak contributing its own square. -/
theorem capacity {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    {H h : ℕ} (hH : 0<H) (hh : 0<h) (K : ℕ) :
    h^2 * (4^K * (count S H)^2 + mass (increment S H) K) ≤
      (4^K*(H+h)) * (h * count S (H*4^K) + h^2) := by
  let cut := quadCut H
  let w (i : ℕ) := 4^(K-i)
  have bound (i : ℕ) (hi : i ∈ range (K+1)) :
      w i*(cut (i+1)-cut i + h-1) ≤ (4^K)*(H+h) := by
    have max : i≤K := by have := mem_range.mp hi; omega
    have hw : w i ≤ 4^K := Nat.pow_le_pow_right (by decide) (Nat.sub_le K i)
    have prod : w i * 4^i = 4^K := by
      change (4:ℕ)^(K-i) * 4^i = 4^K
      rw [←pow_add,Nat.sub_add_cancel max]
    have width : cut (i+1)-cut i + h-1 ≤ H*4^i+h := by
      change H*4^i-quadCut H i + h-1 ≤ _
      omega
    calc
      _ ≤ w i*(H*4^i+h) := Nat.mul_le_mul_left _ width
      _ = H*(w i*4^i)+w i*h := by ring
      _ ≤ H*4^K+4^K*h := by rw [prod]; gcongr
      _ = _ := by ring
  let g (i : ℕ) := count S (cut (i+1)) - count S (cut i)
  have g0 : g 0 = count S H := by simp [g,cut,quadCut,count_zero pos]
  have gs (i : ℕ) : g (i+1) = increment S H (i+1) := by
    simp [g,increment,cut,quadCut]
  have total : (∑ i ∈ range (K+1), g i) = count S (H*4^K) := by
    rw [sum_range_succ',g0]
    simpa only [gs] using increments_sum S H K
  have energy : (∑ i ∈ range (K+1), w i*(h*g i)^2) =
      h^2*(4^K*(count S H)^2+mass (increment S H) K) := by
    rw [sum_range_succ',g0,mass_eq_sum, Nat.mul_add, mul_sum]
    simp only [w, Nat.sub_zero, gs, mul_pow]
    rw [add_comm]
    congr 1
    · ring
    · apply sum_congr rfl
      intro i hi
      ring
  have raw := cutoff_population_budget S sid (range (K+1)) cut w
    (quadCut_strictMono hH) h (4^K*(H+h)) hh bound
  change (∑ i ∈ range (K+1), w i*(h*g i)^2) ≤
    (4^K*(H+h))*(h*(∑ i ∈ range (K+1), g i)+2*h.choose 2) at raw
  rw [energy,total] at raw
  exact raw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (pair_bound h) _))

end W96PeakQuad

/- A finite sufficient condition for a thin scale after a near-maximal prefix.
All large numerical hypotheses are explicit natural-number inequalities. -/

namespace W96PeakThin

open W96PeakHardy W96PeakQuad

private theorem contradict_capacity {T H h d m E total : ℕ}
    (hT : 0<T) (hH : 0<H) (hh : 0<h) (hd : 0<d)
    (gap : T*H ≤ 208*d*E) (peak : (1000*d-1)*H ≤ 1000*d*m^2)
    (smallH : 1000*d*h ≤ H) (smallT : 1000*d*total ≤ h)
    (cap : h^2*(T*m^2+E) ≤ (T*(H+h))*(h*total+h^2)) : False := by
  let a := 1000*d
  have ha : 0<a := by dsimp [a]; positivity
  have hu : a-1+1=a := by omega
  have hp : a*H ≤ a*m^2+H := by
    change (a-1)*H ≤ a*m^2 at peak
    nlinarith only [peak, congrArg (· * H) hu]
  have hE : 0<E := by
    by_contra! he
    have : E=0 := by omega
    subst E
    have := Nat.mul_pos hT hH
    simp at gap
    omega
  have bigger : 4*(T*H) < a*E := by
    dsimp [a]
    nlinarith only [gap, Nat.mul_pos hd hE]
  have low : (a+3)*T*H < a*(T*m^2+E) := by
    have := Nat.mul_le_mul_left T hp
    nlinarith only [this,bigger]
  have cap' : h*(T*m^2+E) ≤ T*(H+h)*(h+total) := by
    have scaled : h*(h*(T*m^2+E)) ≤ h*(T*(H+h)*(h+total)) := by
      convert cap using 1 <;> ring
    exact Nat.le_of_mul_le_mul_left scaled hh
  change a*h ≤ H at smallH
  change a*total ≤ h at smallT
  have lhs : a*(H+h) ≤ (a+1)*H := by nlinarith only [smallH]
  have rhs : a*(h+total) ≤ (a+1)*h := by nlinarith only [smallT]
  have product := Nat.mul_le_mul lhs rhs
  have coeff : (a+1)^2 ≤ a*(a+3) := by nlinarith only [ha]
  have major : a^2*((H+h)*(h+total)) ≤ a*(a+3)*(H*h) := by
    have eq := Nat.mul_le_mul_right (H*h) coeff
    nlinarith only [product,eq]
  have scale : (a*h)*(a*(T*m^2+E)) ≤ (a*h)*((a+3)*T*H) := by
    have one := Nat.mul_le_mul_left (a^2) cap'
    have two := Nat.mul_le_mul_left T major
    nlinarith only [one,two]
  exact (not_lt_of_ge (Nat.le_of_mul_le_mul_left scale (Nat.mul_pos ha hh))) low

private theorem two_ge (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have : 0 < 2^n := by positivity
    omega

private theorem fourpow (k : ℕ) : (4:ℕ)^k = 2^(2*k) := by
  calc
    (4:ℕ)^k = ((2:ℕ)^2)^k := rfl
    _ = 2^(2*k) := (pow_mul (2:ℕ) 2 k).symm

/-- At and above an explicit exponent, a saturated starting prefix forces
a thin checkpoint by j+4*(j/8). The result applies to arbitrary finite inputs
of positive marks irrespective of where their maximum lies. -/
theorem near_peak_thin {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    {d j : ℕ} (hd : 0<d) (large : 64000*d+7 ≤ j/8)
    (peak : (1000*d-1)*2^j ≤ 1000*d*(count S (2^j))^2) :
    ∃ i ∈ Finset.Icc j (j+4*(j/8)), d*(count S (2^i))^2*i ≤ 2^i := by
  let n := j/8
  let H := 2^j
  let t := 2^n
  let h := t^7
  let c (k : ℕ) := count S (H*4^k)
  let b (k : ℕ) := c k-count S H
  have hn : 0<n := by change 64000*d+7 ≤ n at large; omega
  have hH : 0<H := by dsimp [H]; positivity
  have ht : 0<t := by dsimp [t]; positivity
  have hh : 0<h := by dsimp [h]; positivity
  have big : 64000*d+7 ≤ t := large.trans (two_ge n)
  have bands : 8*n ≤ j ∧ j ≤ 8*n+7 := by dsimp [n]; omega
  have Hlo : t^8 ≤ H := by
    change ((2:ℕ)^n)^8 ≤ 2^j
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have Hhi : H ≤ 128*t^8 := by
    have bound := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bands.2
    calc
      H ≤ 2^(8*n+7) := bound
      _ = 128*t^8 := by dsimp [t]; rw [pow_add, Nat.mul_comm 8 n, pow_mul]; ring
  have smallH : 1000*d*h ≤ H := by
    have := Nat.mul_le_mul_right (t^7) (show 1000*d ≤ t by omega)
    dsimp [h]
    nlinarith only [this,Hlo]
  have lastPow : (4:ℕ)^(2*n) = t^4 := by
    rw [fourpow]
    change 2^(2*(2*n)) = ((2:ℕ)^n)^4
    rw [← pow_mul, show 2*(2*n)=n*4 by omega]
  have cs : (c (2*n))^2 ≤ 4*(H*4^(2*n)) :=
    count_sq sid pos (by positivity)
  have last : c (2*n) ≤ 32*t^6 := by
    have product := Nat.mul_le_mul_right (t^4) Hhi
    rw [lastPow] at cs
    by_contra! fail
    have sq := Nat.pow_le_pow_left (show 32*t^6+1 ≤ c (2*n) by omega) 2
    nlinarith only [cs,product,sq,Nat.zero_le (t^12), Nat.zero_le (t^6)]
  have smallT : 1000*d*c (2*n) ≤ h := by
    have one := Nat.mul_le_mul_left (1000*d) last
    have two := Nat.mul_le_mul_right (t^6) (show 32000*d ≤ t by omega)
    dsimp [h]
    nlinarith only [one,two]
  have exp : 208*d*n ≤ 4^n := by
    have product := Nat.mul_le_mul (show 208*d ≤ t by omega) (two_ge n)
    have eq : (4:ℕ)^n=t*t := by
      change 4^n=2^n*2^n
      rw [fourpow,two_mul,pow_add]
    rw [eq]
    exact product
  have base : c 0 = count S H := by simp [c]
  have le (k : ℕ) : count S H ≤ c k := by
    apply count_mono
    have pw : 1 ≤ (4:ℕ)^k := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (4:ℕ)) k)
    simpa using Nat.mul_le_mul_left H pw
  have zero : b 0=0 := by simp [b,base]
  have step (k : ℕ) : b (k+1)=b k+increment S H (k+1) := by
    have order : c k ≤ c (k+1) := by
      apply count_mono
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have lo := le k
    change c (k+1)-count S H = (c k-count S H)+(c (k+1)-c k)
    omega
  by_contra! fail
  have lower (k : ℕ) (hl : n<k) (hu : k≤2*n) : H*4^k ≤ (52*d*n)*b k^2 := by
    have inrange : j+2*k ∈ Finset.Icc j (j+4*(j/8)) := by
      apply Finset.mem_Icc.mpr
      change j≤j+2*k ∧ j+2*k≤j+4*n
      omega
    have tr := fail (j+2*k) inrange
    have shift : 2^(j+2*k) = H*4^k := by
      change 2^(j+2*k) = 2^j*4^k
      rw [pow_add,←fourpow]
    rw [shift] at tr
    exact late_lower hH hd (count_sq sid pos hH) hl
      (by change 64000*d+7 ≤ n at large; omega) exp tr
  have cost := increment_mass hn zero step lower
  have upper := capacity sid pos hH hh (2*n)
  exact contradict_capacity (by positivity) hH hh hd (by simpa only [Nat.mul_comm H (4^(2*n))] using cost)
    peak smallH smallT upper

end W96PeakThin

open Set W96PeakQuad W96PeakThin

private theorem count_ncard {S : Finset ℕ} (pos : 0 ∉ S) (x : ℕ) :
    count S x = ((S : Set ℕ) ∩ Icc 1 x).ncard := by
  have eq : ((S.filter (· ≤ x) : Finset ℕ) : Set ℕ) = (S : Set ℕ) ∩ Icc 1 x := by
    ext a
    simp only [Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨ha,hi⟩
      have ne : a ≠ 0 := fun e => pos (e ▸ ha)
      exact ⟨ha,by omega,hi⟩
    · rintro ⟨ha,_,hi⟩
      exact ⟨ha,hi⟩
  exact (Set.ncard_coe_finset (S.filter (· ≤ x))).symm.trans (congrArg Set.ncard eq)

end W96ExplicitPeak

open W96ExplicitPeak

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro d j hd large S sid pos peak
  obtain ⟨i,hi,thin⟩ := W96ExplicitPeak.W96PeakThin.near_peak_thin sid pos hd large
    (by simpa only [W96ExplicitPeak.count_ncard pos] using peak)
  exact ⟨i,hi,by simpa only [W96ExplicitPeak.count_ncard pos] using thin⟩
