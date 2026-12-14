import OMAReductions.R_Green61_green_61_R1_H1_R2

/-!
# Private triangular sums and packings of equal sums of two odd squares

Author: Ethan

A private cell (b,c) is the only representation of some target as a sum
from B and C. A pair of rows a < b has at most as many common neighbors
as there are divisors of 2*(b-a). Indeed the triangular indices i and j
satisfy (j-i)*(j+i+1) = 2*(b-a), and the first factor determines both.

Counting paths of length two after removing low degree vertices proves a
finite cubic estimate and gives the requested bound unconditionally for
every exponent above one third. It does not require a cover in that range.

For the remaining exponents, remove edge-disjoint rectangles until none
is left. In the remainder every two rows share at most one column. Each
removed rectangle yields a nondegenerate equality of sums of two odd
squares. For this second part prune whole rectangles, never single edges.

Both residual questions use only integers. The scale is r and the degree
threshold is r squared. It suffices to treat arrays where every proper
subrectangle is already sparse. Counting paths forces each vertex class
to have more than r to the fourth elements in the linear case, and more
than r cubed in the packing case. The two bounds cost r squared and four
times r squared per summand respectively. The ambient sets only need to
cover the targets. No minimality assumption is used.
-/

namespace OMA.R_Green61_green_61_R1_H1_R2_H1_R1
open Filter Finset
open scoped Pointwise Classical

-- These two divisor estimates are adapted from @mattdorman, open-math-agents
-- commit 31c7aaa8a168df5860b5e00b8ec84bb8a9d104d0, based on OpenAI math
-- commit adc7f1241b42e322a6451854ab7e4b4c146bf78a under Apache-2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos338.erdos_338.variants.triangular.R1.H1.R1.H2.lean#L206-L212 (via LTS Wiki)
private theorem succ_le_geometric (r : ℝ) (hr : 1 < r) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + (r - 1)⁻¹) * r ^ a := by
  have h₁ := a.cast_le_pow_div_sub hr
  have h₂ : (1 : ℝ) ≤ r ^ a := one_le_pow₀ hr.le
  calc
    (a : ℝ) + 1 ≤ r ^ a / (r - 1) + r ^ a := add_le_add h₁ h₂
    _ = (1 + (r - 1)⁻¹) * r ^ a := by ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos338.erdos_338.variants.triangular.R1.H1.R1.H2.lean#L214-L268 (via LTS Wiki)
private theorem divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let c : ℝ := 1 + (r - 1)⁻¹
  have hc : 1 ≤ c := by
    have hh : 0 ≤ (r - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
    dsimp [c]
    linarith
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨c ^ N, pow_pos hc0 _, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hε.ne']
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < N
    · rw [if_pos hsmall]
      exact (succ_le_geometric r hr _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) _)
        hc0.le)
    · rw [if_neg hsmall, one_mul]
      have hh : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ n.factorization p := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n.factorization p))
      exact hh.trans (pow_le_pow_left₀ (by norm_num) (hN p (Nat.le_of_not_gt hsmall)) _)
  have hconstant : (∏ p ∈ n.primeFactors, if p < N then c else 1) ≤ c ^ N := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hc
    exact (Finset.card_le_card (show n.primeFactors.filter (fun p => p < N) ⊆
      Finset.range N from fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans
        (by rw [Finset.card_range])
  have hpowers : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) ε,
      mul_comm ε, Real.rpow_natCast_mul (Nat.cast_nonneg _) _ ε]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod (fun p _ => by positivity) hfactor
    _ = (∏ p ∈ n.primeFactors, if p < N then c else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hpowers]
    _ ≤ c ^ N * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hconstant (by positivity)

/-- Uniform subpower divisor estimate on the entire interval of possible differences. -/
lemma divisorWindow (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ n^2 → (d.divisors.card : ℝ) ≤ (n:ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := divisors_card_le_rpow (ε/4) (by positivity)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.mp ht) C, eventually_ge_atTop 1] with n hn hn1 d hd
  calc
    _ ≤ C * (d:ℝ)^(ε/4) := h d
    _ ≤ (n:ℝ)^(ε/2) * ((n:ℝ)^2)^(ε/4) :=
      mul_le_mul hn (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd)
        (by positivity)) (by positivity) (by positivity)
    _ = (n:ℝ)^ε := by
      rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_add (by positivity)]
      congr 1
      norm_num
      ring

lemma twiceTri (i : ℕ) : 2 * (i*(i+1)/2) = i*(i+1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd i with ⟨a,ha⟩ | ⟨a,ha⟩
  · exact dvd_mul_of_dvd_left (by omega) _
  · exact dvd_mul_of_dvd_right (by omega) _

lemma triStrict : StrictMono (fun i : ℕ => i*(i+1)/2) := by
  intro a b h
  have hprod : a*(a+1) < b*(b+1) := Nat.mul_lt_mul_of_lt_of_lt h (Nat.succ_lt_succ h)
  have ha := twiceTri a
  have hb := twiceTri b
  dsimp only
  omega

/-- The small factor determines both triangular indices once the difference is fixed. -/
lemma triFactors {a b c i j : ℕ} (hab : a < b)
    (hi : a+c = i*(i+1)/2) (hj : b+c = j*(j+1)/2) :
    i < j ∧ (j-i)*(j+i+1) = 2*(b-a) := by
  have h : i < j := triStrict.lt_iff_lt.mp (by rw [← hi, ← hj]; omega)
  have ei := twiceTri i
  have ej := twiceTri j
  refine ⟨h,?_⟩
  rw [Nat.sub_mul, Nat.mul_sub]
  have he : j*(j+i+1) + 2*a = i*(j+i+1) + 2*b := by nlinarith
  omega

/-- For two distinct left summands, send each common neighbor to an exact divisor. -/
lemma codegAux (a b : ℕ) (S : Finset ℕ) (hab : a < b)
    (h : ∀ c ∈ S, ∃ i j : ℕ, a+c = i*(i+1)/2 ∧ b+c = j*(j+1)/2) :
    S.card ≤ (2*(b-a)).divisors.card := by
  choose! u v huv using h
  have fact (c) (hc : c ∈ S) := triFactors hab (huv c hc).1 (huv c hc).2
  apply card_le_card_of_injOn (fun c => v c - u c)
  · intro c hc
    exact Nat.mem_divisors.mpr ⟨⟨v c+u c+1, (fact c hc).2.symm⟩,by omega⟩
  · intro c hc d hd eq
    change v c - u c = v d - u d at eq
    obtain ⟨hc',ec⟩ := fact c hc
    obtain ⟨hd',ed⟩ := fact d hd
    rw [← eq] at ed
    have hs := Nat.mul_left_cancel (by omega : 0 < v c - u c) (ec.trans ed.symm)
    have eu : u c = u d := by omega
    have ee := (huv c hc).1
    rw [eu,← (huv d hd).1] at ee
    omega

/-- Every common neighbor gives a difference of triangular numbers. This argument
works on any subgraph and in either orientation. -/
lemma sharedNeighbors {n r : ℕ}
    (hd : ∀ d : ℕ, d ≤ n^2 → d.divisors.card ≤ r)
    (X Y : Finset ℕ) (R : ℕ → ℕ → Prop)
    (hR : ∀ a ∈ X, ∀ c ∈ Y, R a c → ∃ i ∈ range ((n+1)/2), a+c = i*(i+1)/2)
    {a b : ℕ} (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) :
    (Y.filter (fun c => R a c ∧ R b c)).card ≤ r := by
  have step (x y : ℕ) (hx : x ∈ X) (hy : y ∈ X) (hxy : x < y) :
      (Y.filter (fun c => R x c ∧ R y c)).card ≤ r := by
    let S := Y.filter (fun c => R x c ∧ R y c)
    by_cases hS : S.Nonempty
    · obtain ⟨c,hc⟩ := hS
      obtain ⟨hcy,_,hyc⟩ := mem_filter.mp hc
      obtain ⟨j,hj,ej⟩ := hR y hy c hcy hyc
      have hm := mem_range.mp hj
      have hu : j*(j+1) ≤ n^2 := by
        rw [sq]
        exact Nat.mul_le_mul (by omega) (by omega)
      have hh := twiceTri j
      have hv : 2*(y-x) ≤ n^2 := by omega
      refine (codegAux x y S hxy ?_).trans (hd _ hv)
      intro z hz
      obtain ⟨hz',hxz,hyz⟩ := mem_filter.mp hz
      obtain ⟨i,_,ei⟩ := hR x hx z hz' hxz
      obtain ⟨k,_,ek⟩ := hR y hy z hz' hyz
      exact ⟨i,k,ei,ek⟩
    · change S.card ≤ _
      rw [not_nonempty_iff_eq_empty.mp hS,card_empty]
      omega
  rcases lt_or_gt_of_ne hne with h|h
  · exact step a b ha hb h
  · simpa only [and_comm] using step b a hb ha h

lemma switchSides (X Y : Finset ℕ) (R : ℕ → ℕ → Prop) :
    (∑ x ∈ X, (Y.filter (R x)).card) =
      ∑ y ∈ Y, (X.filter (fun x => R x y)).card := by
  simp only [Finset.card_filter]
  rw [sum_comm]

/-- Count two-step paths from one vertex, excluding immediate returns. -/
lemma secondNeighbors {d r : ℕ} {X Y : Finset ℕ} {R : ℕ → ℕ → Prop}
    (hX : X.Nonempty)
    (left : ∀ x ∈ X, d < (Y.filter (R x)).card)
    (right : ∀ y ∈ Y, d < (X.filter (fun x => R x y)).card)
    (shared : ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
       (Y.filter (fun c => R a c ∧ R b c)).card ≤ r) :
    (d+1)*d ≤ (X.card-1)*r := by
  obtain ⟨x,hx⟩ := hX
  let N := Y.filter (R x)
  calc
    _ ≤ N.card*d := Nat.mul_le_mul_right _ (left x hx)
    _ = ∑ _y ∈ N, d := by simp
    _ ≤ ∑ y ∈ N, ((X.erase x).filter (fun a => R a y)).card := by
      apply sum_le_sum
      intro y hy
      have hh := right y (mem_filter.mp hy).1
      have hm : x ∈ X.filter (fun a => R a y) := mem_filter.mpr ⟨hx,(mem_filter.mp hy).2⟩
      rw [filter_erase,card_erase_of_mem hm]
      omega
    _ = ∑ a ∈ X.erase x, (N.filter (R a)).card := (switchSides (X.erase x) N R).symm
    _ ≤ ∑ _a ∈ X.erase x, r := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hne,ha'⟩ := mem_erase.mp ha
      simpa only [N,filter_filter] using shared x hx a ha' hne.symm
    _ = (X.card-1)*r := by simp [card_erase_of_mem hx]

/-- A minimal obstruction to the linear edge estimate. Every vertex in it
has more than d neighbors, and no proper subrectangle is an obstruction. -/
lemma peel {B C : Finset ℕ} {R : ℕ → ℕ → Prop} {d : ℕ}
    (bad : d*(B.card+C.card) < ∑ x ∈ B, (C.filter (R x)).card) :
    ∃ X ⊆ B, ∃ Y ⊆ C, X.Nonempty ∧ Y.Nonempty ∧
      d*(X.card+Y.card) < (∑ x ∈ X, (Y.filter (R x)).card) ∧
      (∀ x ∈ X, d < (Y.filter (R x)).card) ∧
      (∀ y ∈ Y, d < (X.filter (fun x => R x y)).card) ∧
      ∀ P ⊆ X, ∀ Q ⊆ Y, P.card+Q.card < X.card+Y.card →
        (∑ x ∈ P, (Q.filter (R x)).card) ≤ d*(P.card+Q.card) := by
  let Bad := fun k => ∃ X ⊆ B, ∃ Y ⊆ C, X.card+Y.card = k ∧
    d*(X.card+Y.card) < ∑ x ∈ X, (Y.filter (R x)).card
  have hex : ∃ k, Bad k := ⟨_,B,Subset.rfl,C,Subset.rfl,rfl,bad⟩
  obtain ⟨X,hX,Y,hY,hs,hd⟩ := Nat.find_spec hex
  have small (P) (hP : P ⊆ X) (Q) (hQ : Q ⊆ Y)
      (hlt : P.card+Q.card < X.card+Y.card) :
      (∑ x ∈ P, (Q.filter (R x)).card) ≤ d*(P.card+Q.card) := by
    by_contra! h
    have := Nat.find_min' hex (show Bad (P.card+Q.card) from
      ⟨P,hP.trans hX,Q,hQ.trans hY,rfl,h⟩)
    omega
  have hx : X.Nonempty := by
    by_contra! he
    simp [he] at hd
  have hy : Y.Nonempty := by
    by_contra! he
    simp [he] at hd
  refine ⟨X,hX,Y,hY,hx,hy,hd,?_,?_,small⟩
  · intro x h
    have hc := card_erase_add_one h
    have hh := small _ (erase_subset x X) _ Subset.rfl (by omega)
    have he := add_sum_erase X (fun a => (Y.filter (R a)).card) h
    have eq : d*(X.card+Y.card) = d + d*((X.erase x).card+Y.card) := by
      rw [← hc]
      ring
    omega
  · intro y h
    have hc := card_erase_add_one h
    have hh := small _ Subset.rfl _ (erase_subset y Y) (by omega)
    rw [switchSides] at hd hh
    have he := add_sum_erase Y (fun b => (X.filter (fun a => R a b)).card) h
    have eq : d*(X.card+Y.card) = d + d*(X.card+(Y.erase y).card) := by
      rw [← hc]
      ring
    omega

/-- The cardinal of an edge set by rows. -/
lemma byRows {X Y : Finset ℕ} {E : Finset (ℕ × ℕ)} (hs : E ⊆ X ×ˢ Y) :
    E.card = ∑ x ∈ X, (Y.filter (fun y => (x,y) ∈ E)).card := by
  have hf : E.filter (fun p => p.1 ∈ X) = E := by
    apply filter_true_of_mem
    exact fun p hp => (mem_product.mp (hs hp)).1
  rw [← hf, ← sum_card_fiberwise_eq_card_filter E X Prod.fst]
  rw [hf]
  apply sum_congr rfl
  intro x hx
  apply card_bij (fun p _ => p.2)
  · intro p hp
    obtain ⟨h,e⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp (hs h)).2,by rw [← e]; exact h⟩
  · intro p hp q hq e
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e
  · intro y hy
    exact ⟨(x,y),mem_filter.mpr ⟨(mem_filter.mp hy).2,rfl⟩,rfl⟩

lemma privateCells (n : ℕ) (B C : Finset ℕ) :
    let I := range ((n+1)/2)
    let t := fun i : ℕ => i*(i+1)/2
    ∃ E : Finset (ℕ × ℕ), E ⊆ B ×ˢ C ∧
      (∀ p ∈ E, ∃ i ∈ I, p.1+p.2=t i ∧
         ∀ b ∈ B, ∀ c ∈ C, b+c=t i → b=p.1 ∧ c=p.2) ∧
      (I.filter (fun i => ∃! b : ℕ, b ∈ B ∧ ∃ c ∈ C, b+c=t i)).card ≤ E.card ∧
      E.card ≤ I.card := by
  intro I t
  let U := I.filter (fun i => ∃! b : ℕ, b ∈ B ∧ ∃ c ∈ C, b+c=t i)
  let P := fun p : ℕ × ℕ => ∃ i ∈ I, p.1+p.2=t i ∧
    ∀ b ∈ B, ∀ c ∈ C, b+c=t i → b=p.1 ∧ c=p.2
  let E := (B ×ˢ C).filter P
  have valid (p) (hp : p ∈ E) : P p := (mem_filter.mp hp).2
  have hle : U.card ≤ E.card := by
    have ht : Function.Injective t := triStrict.injective
    have sub : U.image t ⊆ E.image (fun p => p.1+p.2) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨hi',b,⟨hb,c,hc,eq⟩,hu⟩ := mem_filter.mp hi
      refine mem_image.mpr ⟨(b,c),mem_filter.mpr ⟨mem_product.mpr ⟨hb,hc⟩,
        i,hi',eq,?_⟩,eq⟩
      intro x hx y hy hxy
      have he := hu x ⟨hx,y,hy,hxy⟩
      exact ⟨he,by change y = c; omega⟩
    rw [← card_image_of_injective U ht]
    exact (card_le_card sub).trans card_image_le
  refine ⟨E,filter_subset _ _,valid,hle,?_⟩
  have bound : E.image (fun p => p.1+p.2) ⊆ I.image t := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,he,_⟩ := valid p hp
    exact mem_image.mpr ⟨i,hi,he.symm⟩
  have inj : Set.InjOn (fun p : ℕ × ℕ => p.1+p.2) ↑E := by
    intro p hp q hq he
    obtain ⟨i,_,hs,hu⟩ := valid p hp
    obtain ⟨hb,hc⟩ := mem_product.mp (mem_filter.mp hq).1
    obtain ⟨h₁,h₂⟩ := hu _ hb _ hc (he.symm.trans hs)
    exact Prod.ext h₁.symm h₂.symm
  rw [← card_image_iff.mpr inj]
  exact (card_le_card bound).trans card_image_le

/-- Greedily remove edge-disjoint four-cycles. The residual graph and the
removed rectangles will be treated by different arguments. -/
lemma rectangleSplit (E : Finset (ℕ × ℕ)) :
    ∃ L ⊆ E, ∃ F : Finset (Finset (ℕ × ℕ)),
      (∀ a b c d : ℕ, a ≠ b → c ≠ d → ¬ (({a,b} : Finset ℕ) ×ˢ ({c,d} : Finset ℕ) : Finset (ℕ × ℕ)) ⊆ L) ∧
      (∀ t ∈ F, t ⊆ E ∧ ∃ a b c d : ℕ, a ≠ b ∧ c ≠ d ∧ t = ({a,b} : Finset ℕ) ×ˢ ({c,d} : Finset ℕ)) ∧
      (∀ t ∈ F, ∀ u ∈ F, t ≠ u → Disjoint t u) ∧
      E.card = L.card+4*F.card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h : ∀ a b c d : ℕ, a ≠ b → c ≠ d →
        ¬ (({a,b} : Finset ℕ) ×ˢ ({c,d} : Finset ℕ) : Finset (ℕ × ℕ)) ⊆ E
    · refine ⟨E,Subset.rfl,∅,h,?_,?_,?_⟩ <;> simp
    push Not at h
    obtain ⟨a,b,c,d,hab,hcd,hT⟩ := h
    let T : Finset (ℕ × ℕ) := ({a,b} : Finset ℕ) ×ˢ ({c,d} : Finset ℕ)
    have hT4 : T.card = 4 := by simp [T,card_product,hab,hcd]
    have hcard : (E \ T).card+4 = E.card := by
      rw [← hT4,card_sdiff_add_card_eq_card hT]
    have hs : E \ T ⊂ E := ssubset_iff_of_subset (sdiff_subset) |>.mpr
      ⟨(a,c),hT (by simp),by simp [T]⟩
    obtain ⟨L,hL,F,free,tiles,sep,size⟩ := ih _ hs
    have hdis (u) (hu : u ∈ F) : Disjoint T u := by
      apply disjoint_left.mpr
      exact fun p hp hpu => (mem_sdiff.mp ((tiles u hu).1 hpu)).2 hp
    have hnot : T ∉ F := by
      intro ht
      have hm : (a,c) ∈ T := by simp [T]
      exact disjoint_left.mp (hdis T ht) hm hm
    refine ⟨L,hL.trans sdiff_subset,insert T F,free,?_,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|h
      · exact ⟨hT,a,b,c,d,hab,hcd,rfl⟩
      exact ⟨(tiles t h).1.trans sdiff_subset,(tiles t h).2⟩
    · intro t ht u hu hne
      rcases mem_insert.mp ht with rfl|h₁ <;> rcases mem_insert.mp hu with rfl|h₂
      · exact (hne rfl).elim
      · exact hdis _ h₂
      · exact (hdis _ h₁).symm
      · exact sep _ h₁ _ h₂ hne
    · rw [card_insert_of_notMem hnot]
      omega

/-- Unlike ordinary vertex pruning, this removes whole blocks at once. It
therefore leaves a packing in which each summand lies in many blocks. -/
lemma peelTiles {B C : Finset ℕ} {F : Finset (Finset (ℕ × ℕ))} {d : ℕ}
    (valid : ∀ t ∈ F, t ⊆ B ×ˢ C ∧ t.Nonempty)
    (bad : d*(B.card+C.card) < F.card) :
    ∃ X ⊆ B, ∃ Y ⊆ C, ∃ G ⊆ F,
      X.Nonempty ∧ Y.Nonempty ∧ (∀ t ∈ G, t ⊆ X ×ˢ Y) ∧
      d*(X.card+Y.card) < G.card ∧
      (∀ x ∈ X, d < (G.filter (fun t => ∃ y, (x,y) ∈ t)).card) ∧
      (∀ y ∈ Y, d < (G.filter (fun t => ∃ x, (x,y) ∈ t)).card) ∧
      ∀ P ⊆ X, ∀ Q ⊆ Y, P.card+Q.card < X.card+Y.card →
        (G.filter (fun t => t ⊆ P ×ˢ Q)).card ≤ d*(P.card+Q.card) := by
  let Bad := fun k => ∃ X ⊆ B, ∃ Y ⊆ C, ∃ G ⊆ F,
    X.card+Y.card = k ∧ (∀ t ∈ G, t ⊆ X ×ˢ Y) ∧ d*(X.card+Y.card) < G.card
  have hex : ∃ k, Bad k :=
    ⟨_,B,Subset.rfl,C,Subset.rfl,F,Subset.rfl,rfl,fun t ht => (valid t ht).1,bad⟩
  obtain ⟨X,hX,Y,hY,G,hG,hs,he,hd⟩ := Nat.find_spec hex
  have small (P) (hP : P ⊆ X) (Q) (hQ : Q ⊆ Y)
      (hlt : P.card+Q.card < X.card+Y.card) (U) (hU : U ⊆ G)
      (hu : ∀ t ∈ U, t ⊆ P ×ˢ Q) : U.card ≤ d*(P.card+Q.card) := by
    by_contra! h
    have := Nat.find_min' hex (show Bad (P.card+Q.card) from
      ⟨P,hP.trans hX,Q,hQ.trans hY,U,hU.trans hG,rfl,hu,h⟩)
    omega
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < G.card)
  obtain ⟨p,hp⟩ := (valid t (hG ht)).2
  obtain ⟨hx,hy⟩ := mem_product.mp (he t ht hp)
  refine ⟨X,hX,Y,hY,G,hG,⟨_,hx⟩,⟨_,hy⟩,he,hd,?_,?_,?_⟩
  · intro x h
    have hc := card_erase_add_one h
    let hit := fun t : Finset (ℕ × ℕ) => ∃ y, (x,y) ∈ t
    have hh := small _ (erase_subset x X) _ Subset.rfl (by omega)
      (G.filter (fun t => ¬ hit t)) (filter_subset _ _) (by
        intro u hu q hq
        obtain ⟨hu',hn⟩ := mem_filter.mp hu
        obtain ⟨h₁,h₂⟩ := mem_product.mp (he u hu' hq)
        have hne : q.1 ≠ x := by
          intro eq
          exact hn ⟨q.2,by rw [← eq]; exact hq⟩
        exact mem_product.mpr ⟨mem_erase.mpr ⟨hne,h₁⟩,h₂⟩)
    have eq : d*(X.card+Y.card) = d + d*((X.erase x).card+Y.card) := by rw [← hc]; ring
    have sum := card_filter_add_card_filter_not (s:=G) hit
    change d < (G.filter hit).card
    omega
  · intro y h
    have hc := card_erase_add_one h
    let hit := fun t : Finset (ℕ × ℕ) => ∃ x, (x,y) ∈ t
    have hh := small _ Subset.rfl _ (erase_subset y Y) (by omega)
      (G.filter (fun t => ¬ hit t)) (filter_subset _ _) (by
        intro u hu q hq
        obtain ⟨hu',hn⟩ := mem_filter.mp hu
        obtain ⟨h₁,h₂⟩ := mem_product.mp (he u hu' hq)
        have hne : q.2 ≠ y := by
          intro eq
          exact hn ⟨q.1,by rw [← eq]; exact hq⟩
        exact mem_product.mpr ⟨h₁,mem_erase.mpr ⟨hne,h₂⟩⟩)
    have eq : d*(X.card+Y.card) = d + d*(X.card+(Y.erase y).card) := by rw [← hc]; ring
    have sum := card_filter_add_card_filter_not (s:=G) hit
    change d < (G.filter hit).card
    omega
  · intro P hP Q hQ lt
    exact small P hP Q hQ lt _ (filter_subset _ _) (fun _ ht => (mem_filter.mp ht).2)

/-- Under a packing, distinct incident rectangles contribute distinct cells. -/
lemma incidenceLe {G : Finset (Finset (ℕ × ℕ))} (Y : Finset ℕ) (f : ℕ → ℕ × ℕ)
    (sep : ∀ t ∈ G, ∀ u ∈ G, t ≠ u → Disjoint t u)
    (inside : ∀ t ∈ G, ∀ y, f y ∈ t → y ∈ Y) :
    (G.filter (fun t => ∃ y, f y ∈ t)).card ≤
      (Y.filter (fun y => ∃ t ∈ G, f y ∈ t)).card := by
  let F := G.filter (fun t => ∃ y, f y ∈ t)
  have h (t) (ht : t ∈ F) : ∃ y, f y ∈ t := (mem_filter.mp ht).2
  choose! pick hp using h
  apply card_le_card_of_injOn pick
  · intro t ht
    have hG := (mem_filter.mp ht).1
    exact mem_filter.mpr ⟨inside _ hG _ (hp _ ht),t,hG,hp _ ht⟩
  · intro t ht u hu he
    by_contra hn
    have dj := sep t (mem_filter.mp ht).1 u (mem_filter.mp hu).1 hn
    exact disjoint_left.mp dj (hp t ht) (by rw [he]; exact hp u hu)

/-- A rectangle-free graph has at most one common neighbor per pair. -/
lemma linearShared {X Y : Finset ℕ} {R : ℕ → ℕ → Prop}
    (free : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ Y, ∀ d ∈ Y, a ≠ b → c ≠ d →
      R a c → R a d → R b c → R b d → False) :
    ∀ a ∈ X, ∀ b ∈ X, a ≠ b → (Y.filter (fun c => R a c ∧ R b c)).card ≤ 1 := by
  intro a ha b hb hab
  refine card_le_one.mpr ?_
  intro c hc d hd
  obtain ⟨hc',hac,hbc⟩ := mem_filter.mp hc
  obtain ⟨hd',had,hbd⟩ := mem_filter.mp hd
  exact by_contra (fun hcd => free a ha b hb c hc' d hd' hab hcd hac had hbc hbd)

/-- Both vertex classes in a rectangle-free core are larger than the square
of its degree threshold. -/
lemma linearGrowth {X Y : Finset ℕ} {R : ℕ → ℕ → Prop} {d : ℕ}
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (left : ∀ x ∈ X, d < (Y.filter (R x)).card)
    (right : ∀ y ∈ Y, d < (X.filter (fun x => R x y)).card)
    (free : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ Y, ∀ e ∈ Y, a ≠ b → c ≠ e →
      R a c → R a e → R b c → R b e → False) :
    d^2 < X.card ∧ d^2 < Y.card := by
  have h₁ := secondNeighbors hX left right (linearShared free)
  have h₂ := secondNeighbors (R:=fun y x => R x y) hY right left
    (linearShared (fun c hc e he a ha b hb hce hab h₁ h₂ h₃ h₄ =>
      free a ha b hb c hc e he hab hce h₁ h₃ h₂ h₄))
  have := card_pos.mpr hX
  have := card_pos.mpr hY
  simp only [add_mul,one_mul,mul_one] at h₁ h₂
  rw [sq]
  omega

lemma denseGrowth {X Y : Finset ℕ} {R : ℕ → ℕ → Prop} {n d r : ℕ}
    (divs : ∀ m : ℕ, m ≤ n^2 → m.divisors.card ≤ r)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (left : ∀ x ∈ X, d < (Y.filter (R x)).card)
    (right : ∀ y ∈ Y, d < (X.filter (fun x => R x y)).card)
    (hR : ∀ a ∈ X, ∀ c ∈ Y, R a c → ∃ i ∈ range ((n+1)/2), a+c = i*(i+1)/2) :
    (d+1)*d ≤ (X.card-1)*r ∧ (d+1)*d ≤ (Y.card-1)*r := by
  constructor
  · exact secondNeighbors hX left right (fun _ h _ h' => sharedNeighbors divs X Y R hR h h')
  · refine secondNeighbors (R:=fun y x => R x y) hY right left ?_
    intro y hy z hz hne
    refine sharedNeighbors divs Y X (fun y x => R x y) ?_ hy hz hne
    intro b hb a ha h
    simpa only [add_comm b a] using hR a ha b hb h

lemma byRowsRel {X Y : Finset ℕ} {E : Finset (ℕ × ℕ)} (hs : E ⊆ X ×ˢ Y)
    (R : ℕ → ℕ → Prop) (equiv : ∀ x y, R x y ↔ (x,y) ∈ E) :
    E.card = ∑ x ∈ X, (Y.filter (R x)).card := by
  rw [byRows hs]
  apply sum_congr rfl
  intro x hx
  exact congrArg Finset.card (filter_congr (fun y _ => (equiv x y).symm))

lemma incidenceRel {G : Finset (Finset (ℕ × ℕ))} (Y : Finset ℕ) (f : ℕ → ℕ × ℕ)
    (sep : ∀ t ∈ G, ∀ u ∈ G, t ≠ u → Disjoint t u)
    (inside : ∀ t ∈ G, ∀ y, f y ∈ t → y ∈ Y)
    (P : ℕ → Prop) (equiv : ∀ y, P y ↔ ∃ t ∈ G, f y ∈ t) :
    (G.filter (fun t => ∃ y, f y ∈ t)).card ≤ (Y.filter P).card := by
  refine (incidenceLe Y f sep inside).trans_eq ?_
  exact congrArg Finset.card (filter_congr (fun y _ => (equiv y).symm))

lemma subgraphCount {B C X Y : Finset ℕ} {R : ℕ → ℕ → Prop}
    (hx : X ⊆ B) (hy : Y ⊆ C) :
    (∑ x ∈ X, (Y.filter (R x)).card) ≤ ∑ x ∈ B, (C.filter (R x)).card := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => Nat.zero_le _))
  exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ hy)

set_option maxHeartbeats 1200000 in
/-- A finite form of the classical exponent, with the dependence on the divisor
bound explicit. Neither coverage nor minimality is needed for this estimate. -/
lemma cubeCutoff {n r d : ℕ} (hr : 0 < r)
    (divs : ∀ m : ℕ, m ≤ n^2 → m.divisors.card ≤ r)
    (cut : n*r ≤ d^3) (B C : Finset ℕ) :
    let I := range ((n+1)/2)
    let t := fun i : ℕ => i*(i+1)/2
    (I.filter (fun i => ∃! b : ℕ, b ∈ B ∧ ∃ c ∈ C, b+c=t i)).card ≤
      d*(B.card+C.card) := by
  intro I t
  obtain ⟨E,hE,valid,lo,hi⟩ := privateCells n B C
  let R := fun x y => (x,y) ∈ E
  refine lo.trans ?_
  by_contra! bad
  have rows := byRowsRel hE R (fun _ _ => Iff.rfl)
  obtain ⟨X,hX,Y,hY,nx,ny,heavy,left,right,_⟩ :=
    peel (d:=d) (B:=B) (C:=C) (R:=R) (bad.trans_eq rows)
  have grow := denseGrowth (R:=R) divs nx ny left right (by
    intro a ha c hc h
    obtain ⟨i,hi,he,_⟩ := valid _ h
    exact ⟨i,hi,he⟩)
  have bound : d*X.card < n := by
    have big := (subgraphCount (R:=R) hX hY).trans rows.ge
    have hi' := hi.trans (show (range ((n+1)/2)).card ≤ n by rw [card_range]; omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left d (Nat.le_add_right ..))
      (heavy.trans_le (big.trans hi'))
  have hx : d*d ≤ X.card*r :=
    (Nat.mul_le_mul_right d (Nat.le_succ d)).trans
      (grow.1.trans (Nat.mul_le_mul_right r (Nat.sub_le ..)))
  apply (not_lt_of_ge cut)
  calc
    d^3 = d*(d*d) := by ring
    _ ≤ d*(X.card*r) := Nat.mul_le_mul_left d hx
    _ = d*X.card*r := by ring
    _ < n*r := Nat.mul_lt_mul_of_pos_right bound hr

lemma castCutoff {n d : ℕ} {δ : ℝ} (hd : (d:ℝ) ≤ (n:ℝ)^δ)
    (B C : Finset ℕ) {z : ℕ} (hz : z ≤ d*(B.card+C.card)) :
    (z:ℝ) ≤ (n:ℝ)^δ*((B.card:ℝ)+C.card) := by
  calc
    (z:ℝ) ≤ (d:ℝ)*((B.card:ℝ)+C.card) := by exact_mod_cast hz
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)

/-- The desired bound holds unconditionally for every exponent strictly
above one third, even without the cover and irredundancy assumptions. -/
lemma aboveOneThird (δ : ℝ) (hδ : 1/3 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ B C : Finset ℕ,
      let I := range ((n+1)/2)
      let t := fun i : ℕ => i*(i+1)/2
      ((I.filter (fun i => ∃! b : ℕ, b ∈ B ∧ ∃ c ∈ C, b+c=t i)).card : ℝ) ≤
        (n:ℝ)^δ*((B.card:ℝ)+C.card) := by
  let a := (δ+1/3)/2
  have ha : 0 < a := by unfold a; linarith
  have he : 0 < 3*a-1 := by unfold a; linarith
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(δ-a)) atTop atTop :=
    (tendsto_rpow_atTop (by unfold a; linarith : 0 < δ-a)).comp tendsto_natCast_atTop_atTop
  filter_upwards [divisorWindow _ he,(tendsto_atTop.mp ht) 2,eventually_ge_atTop 1]
    with n hdiv big hn B C
  let r := ⌊(n:ℝ)^(3*a-1)⌋₊
  let d := ⌈(n:ℝ)^a⌉₊
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hr : 0 < r := Nat.floor_pos.mpr (Real.one_le_rpow hn1 he.le)
  have divs (m) (hm : m ≤ n^2) : m.divisors.card ≤ r := Nat.le_floor (hdiv m hm)
  have cut : n*r ≤ d^3 := by
    have h : (n:ℝ)*(r:ℝ) ≤ (d:ℝ)^3 := by
      calc
        _ ≤ (n:ℝ)*(n:ℝ)^(3*a-1) := mul_le_mul_of_nonneg_left
          (Nat.floor_le (by positivity)) hn0.le
        _ = (n:ℝ)^(1+(3*a-1)) := by rw [Real.rpow_add hn0,Real.rpow_one]
        _ = ((n:ℝ)^a)^3 := by
          rw [← Real.rpow_mul_natCast hn0.le]
          congr 1
          push_cast
          ring
        _ ≤ (d:ℝ)^3 := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
    exact_mod_cast h
  have hd : (d:ℝ) ≤ (n:ℝ)^δ := by
    have hx : 1 ≤ (n:ℝ)^a := Real.one_le_rpow hn1 ha.le
    calc
      _ ≤ (n:ℝ)^a + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ (n:ℝ)^a * 2 := by linarith
      _ ≤ (n:ℝ)^a * (n:ℝ)^(δ-a) := mul_le_mul_of_nonneg_left big (by positivity)
      _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring
  exact castCutoff hd B C (cubeCutoff hr divs cut B C)

/-- Translate an arbitrary exponent to integer parameters. The residual
obstructions only require a polynomial bound in the scale r. -/
lemma integerScale (δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ N : ℕ, ∀ᶠ n : ℕ in atTop, ∃ r : ℕ,
      N ≤ r ∧ 2 ≤ r ∧ n ≤ r^k ∧ ((5*r^2:ℕ):ℝ) ≤ (n:ℝ)^δ ∧
      ∀ m : ℕ, m ≤ n^2 → m.divisors.card ≤ r := by
  let a := δ/8
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (1/a)
  refine ⟨k,fun N => ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.mp ht) (N+5), divisorWindow _ ha,
    eventually_ge_atTop 1] with n hn divs hn1
  let u := (n:ℝ)^a
  let r := ⌊u^2⌋₊
  have hbig : (N:ℝ)+5 ≤ u := hn
  have hu : 5 ≤ u := by linarith [(Nat.cast_nonneg (α:=ℝ) N)]
  have hr : u ≤ (r:ℝ) := by
    have hfl : u^2 < (r:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith
  have hr' : (r:ℝ) ≤ u^2 := Nat.floor_le (by positivity)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨r,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (by linarith : (N:ℝ) ≤ r)
  · exact_mod_cast (by linarith : (2:ℝ) ≤ r)
  · have hk' : 1 ≤ a*(k:ℝ) := by
      have := (div_lt_iff₀ ha).mp hk
      nlinarith
    have h : (n:ℝ) ≤ (r:ℝ)^k := by
      calc
        _ = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ (n:ℝ)^(a*k) := Real.rpow_le_rpow_of_exponent_le hn' hk'
        _ = u^k := Real.rpow_mul_natCast hn0 a k
        _ ≤ _ := pow_le_pow_left₀ (by linarith) hr k
    exact_mod_cast h
  · have h₄ : 5 ≤ u^4 := le_trans hu (le_self_pow₀ (by linarith : 1 ≤ u) (by decide : 4 ≠ 0))
    push_cast
    calc
      _ ≤ 5*(u^2)^2 := by gcongr
      _ = 5*u^4 := by ring
      _ ≤ u^4*u^4 := mul_le_mul_of_nonneg_right h₄ (by positivity)
      _ = u^8 := by ring
      _ = (n:ℝ)^δ := by
        dsimp only [u,a]
        rw [← Real.rpow_mul_natCast hn0]
        congr 1
        push_cast
        ring
  · intro m hm
    exact_mod_cast (divs m hm).trans hr

/-- Linear case. No two rows share two occupied columns. Every proper
subrectangle already meets the desired linear bound at this integer scale. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ r n : ℕ, N ≤ r → 2 ≤ r → 2*r^6 < n → n ≤ r^k →
    ∀ B C : Finset ℕ,
    let I := range ((n+1)/2)
    let t := fun i : ℕ => i*(i+1)/2
    (∀ i ∈ I, t i ∈ B+C) →
    ∀ X ⊆ B, ∀ Y ⊆ C, r^4 < X.card → r^4 < Y.card →
    ∀ R : ℕ → ℕ → Prop,
    (∀ x ∈ X, ∀ y ∈ Y, R x y → ∃ i ∈ I, x+y=t i ∧
      ∀ a ∈ B, ∀ b ∈ C, a+b=t i → a=x ∧ b=y) →
    (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ Y, ∀ e ∈ Y, a ≠ b → c ≠ e →
      R a c → R a e → R b c → R b e → False) →
    (∀ x ∈ X, r^2 < (Y.filter (R x)).card) →
    (∀ y ∈ Y, r^2 < (X.filter (fun x => R x y)).card) →
    (∀ P ⊆ X, ∀ Q ⊆ Y, P.card+Q.card < X.card+Y.card →
      (∑ x ∈ P, (Q.filter (R x)).card) ≤ r^2*(P.card+Q.card)) →
    (∑ x ∈ X, (Y.filter (R x)).card) ≤ r^2*(X.card+Y.card)

/-- Packing case. Tiles are disjoint equal sums of two odd squares in a
common array. Each row and column meets more than r squared whole tiles. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ r n : ℕ, N ≤ r → 2 ≤ r → 8*r^5 < n → n ≤ r^k →
    ∀ B C : Finset ℕ,
    let I := range ((n+1)/2)
    let t := fun i : ℕ => i*(i+1)/2
    let s := fun i : ℕ => (2*i+1)^2
    (∀ i ∈ I, t i ∈ B+C) →
    ∀ X ⊆ B, ∀ Y ⊆ C, r^3 < X.card → r^3 < Y.card →
    ∀ G : Finset (Finset (ℕ × ℕ)),
    (∀ z ∈ G, z ⊆ X ×ˢ Y ∧
      (∀ p ∈ z, ∃ i ∈ I, p.1+p.2=t i ∧ ∀ a ∈ B, ∀ b ∈ C, a+b=t i → a=p.1 ∧ b=p.2) ∧
      ∃ a b c e : ℕ, a ≠ b ∧ c ≠ e ∧ z = ({a,b} : Finset ℕ) ×ˢ ({c,e} : Finset ℕ) ∧
      ∃ i ∈ I, ∃ j ∈ I, ∃ l ∈ I, ∃ m ∈ I,
        i ≠ j ∧ i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m ∧
        s i = 8*(a+c)+1 ∧ s j = 8*(a+e)+1 ∧ s l = 8*(b+c)+1 ∧ s m = 8*(b+e)+1 ∧
        s i + s m = s j + s l) →
    (∀ t ∈ G, ∀ u ∈ G, t ≠ u → Disjoint t u) →
    (∀ x ∈ X, r^2 < (G.filter (fun t => ∃ y, (x,y) ∈ t)).card) →
    (∀ y ∈ Y, r^2 < (G.filter (fun t => ∃ x, (x,y) ∈ t)).card) →
    (∀ P ⊆ X, ∀ Q ⊆ Y, P.card+Q.card < X.card+Y.card →
      (G.filter (fun t => t ⊆ P ×ˢ Q)).card ≤ r^2*(P.card+Q.card)) →
    G.card ≤ r^2*(X.card+Y.card)

/-- The arithmetic constraint on a full rectangle. Since each cell has
a private label, the four odd squares are all distinct. -/
lemma squareRectangle {n : ℕ} {B C : Finset ℕ} {t : Finset (ℕ × ℕ)}
    (sub : t ⊆ B ×ˢ C)
    (priv : ∀ p ∈ t, ∃ i ∈ range ((n+1)/2), p.1+p.2 = i*(i+1)/2 ∧
      ∀ x ∈ B, ∀ y ∈ C, x+y=i*(i+1)/2 → x=p.1 ∧ y=p.2)
    (a b c e : ℕ) (hab : a ≠ b) (hce : c ≠ e)
    (tile : t = ({a,b} : Finset ℕ) ×ˢ ({c,e} : Finset ℕ)) :
    let I := range ((n+1)/2)
    let s := fun i : ℕ => (2*i+1)^2
    ∃ i ∈ I, ∃ j ∈ I, ∃ k ∈ I, ∃ l ∈ I,
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      s i = 8*(a+c)+1 ∧ s j = 8*(a+e)+1 ∧ s k = 8*(b+c)+1 ∧ s l = 8*(b+e)+1 ∧
      s i + s l = s j + s k := by
  intro I s
  have ac : (a,c) ∈ t := by simp [tile]
  have ae : (a,e) ∈ t := by simp [tile]
  have bc : (b,c) ∈ t := by simp [tile]
  have be : (b,e) ∈ t := by simp [tile]
  obtain ⟨i,hi,ei,ui⟩ := priv _ ac
  obtain ⟨j,hj,ej,uj⟩ := priv _ ae
  obtain ⟨k,hk,ek,uk⟩ := priv _ bc
  obtain ⟨l,hl,el,ul⟩ := priv _ be
  have hb := (mem_product.mp (sub be)).1
  have hc := (mem_product.mp (sub ac)).2
  have he := (mem_product.mp (sub be)).2
  change a+c = _ at ei
  change a+e = _ at ej
  change b+c = _ at ek
  change b+e = _ at el
  have hil : i ≠ l := by
    intro h
    have eq : b = a := (ui b hb e he (by rw [h]; exact el)).1
    exact hab eq.symm
  have hjk : j ≠ k := by
    intro h
    have eq : b = a := (uj b hb c hc (by rw [h]; exact ek)).1
    exact hab eq.symm
  have hs (z : ℕ) : s z = 8*(z*(z+1)/2)+1 := by
    dsimp only [s]
    nlinarith [twiceTri z]
  have si := hs i
  have sj := hs j
  have sk := hs k
  have sl := hs l
  rw [← ei] at si
  rw [← ej] at sj
  rw [← ek] at sk
  rw [← el] at sl
  refine ⟨i,hi,j,hj,k,hk,l,hl,?_,?_,hil,hjk,?_,?_,si,sj,sk,sl,?_⟩
  · intro h; rw [h] at si; omega
  · intro h; rw [h] at si; omega
  · intro h; rw [h] at sj; omega
  · intro h; rw [h] at sk; omega
  · omega

lemma thickSide {r u : ℕ} (hr : 2 ≤ r)
    (h : (r^2+1)*r^2 ≤ (u-1)*r) : r^3 < u := by
  have lt : r^3*r < u*r := calc
    r^3*r = r^2*r^2 := by ring
    _ < (r^2+1)*r^2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ ≤ (u-1)*r := h
    _ ≤ u*r := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  exact lt_of_mul_lt_mul_right lt (Nat.zero_le _)

set_option maxHeartbeats 1600000 in
lemma obstructionBound (one : H1) (many : H2) (k : ℕ) :
    ∃ N : ℕ, ∀ r n : ℕ, N ≤ r → 2 ≤ r → n ≤ r^k →
      (∀ m : ℕ, m ≤ n^2 → m.divisors.card ≤ r) →
      ∀ B C : Finset ℕ,
      let I := range ((n+1)/2)
      let t := fun i : ℕ => i*(i+1)/2
      (∀ i ∈ I, t i ∈ B+C) →
      (I.filter (fun i => ∃! b : ℕ, b ∈ B ∧ ∃ c ∈ C, b+c=t i)).card ≤
        5*r^2*(B.card+C.card) := by
  obtain ⟨N,linear⟩ := one k
  obtain ⟨M,packing⟩ := many k
  refine ⟨max N M,?_⟩
  intro r n bound hr upper divs B C I t cover
  obtain ⟨E,hE,valid,lo,hi⟩ := privateCells n B C
  obtain ⟨L,hL,F,free,tiles,sep,size⟩ := rectangleSplit E
  have total : E.card ≤ n := hi.trans (by rw [card_range]; omega)
  have light : L.card ≤ r^2*(B.card+C.card) := by
    by_contra! bad
    let R := fun x y => (x,y) ∈ L
    have rows := byRowsRel (hL.trans hE) R (fun _ _ => Iff.rfl)
    obtain ⟨X,hX,Y,hY,nx,ny,heavy,left,right,small⟩ :=
      peel (d:=r^2) (B:=B) (C:=C) (R:=R) (bad.trans_eq rows)
    have noBox : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ Y, ∀ e ∈ Y, a ≠ b → c ≠ e →
        R a c → R a e → R b c → R b e → False := by
      intro a _ b _ c _ e _ hab hce ac ae bc be
      apply free a b c e hab hce
      rintro ⟨x,y⟩ hp
      simp only [mem_product,mem_insert,mem_singleton] at hp
      rcases hp with ⟨rfl|rfl,rfl|rfl⟩
      · exact ac
      · exact ae
      · exact bc
      · exact be
    obtain ⟨gx,gy⟩ := linearGrowth nx ny left right noBox
    rw [show (r^2)^2 = r^4 by ring] at gx gy
    have lower : 2*r^6 < n := by
      calc
        2*r^6 = r^2*(r^4+r^4) := by ring
        _ ≤ r^2*(X.card+Y.card) := Nat.mul_le_mul_left _ (Nat.add_le_add gx.le gy.le)
        _ < _ := heavy
        _ ≤ _ := subgraphCount (R:=R) hX hY
        _ = L.card := rows.symm
        _ ≤ n := by omega
    exact (not_le_of_gt heavy) (linear r n (le_of_max_le_left bound) hr lower upper B C cover
      X hX Y hY gx gy R (fun _ _ _ _ h => valid _ (hL h)) noBox left right small)
  have packed : F.card ≤ r^2*(B.card+C.card) := by
    by_contra! bad
    have good : ∀ z ∈ F, z ⊆ B ×ˢ C ∧ z.Nonempty := by
      intro z hz
      obtain ⟨sub,a,b,c,e,_,_,eq⟩ := tiles z hz
      exact ⟨sub.trans hE,(a,c),by simp [eq]⟩
    obtain ⟨X,hX,Y,hY,G,hG,nx,ny,inside,heavy,left,right,small⟩ := peelTiles good bad
    have disj (z) (hz : z ∈ G) (w) (hw : w ∈ G) := sep z (hG hz) w (hG hw)
    let R := fun x y => ∃ z ∈ G, (x,y) ∈ z
    have el (x) (hx : x ∈ X) :=
      (left x hx).trans_le (incidenceRel Y (fun y => (x,y)) disj (by
        intro z hz y hy
        exact (mem_product.mp (inside _ hz hy)).2) (R x) (fun _ => Iff.rfl))
    have er (y) (hy : y ∈ Y) :=
      (right y hy).trans_le (incidenceRel X (fun x => (x,y)) disj (by
        intro z hz x hx
        exact (mem_product.mp (inside _ hz hx)).1) (fun x => R x y) (fun _ => Iff.rfl))
    have edges (x) (_ : x ∈ X) (y) (_ : y ∈ Y) (h : R x y) :
        ∃ i ∈ range ((n+1)/2), x+y = i*(i+1)/2 := by
      obtain ⟨z,hz,hp⟩ := h
      obtain ⟨i,hi,ei,_⟩ := valid _ ((tiles z (hG hz)).1 hp)
      exact ⟨i,hi,ei⟩
    obtain ⟨gx,gy⟩ := denseGrowth (R:=R) divs nx ny el er edges
    have hx := thickSide hr gx
    have hy := thickSide hr gy
    have lower : 8*r^5 < n := by
      have h₁ := Nat.mul_le_mul_left (r^2) (Nat.add_le_add hx.le hy.le)
      have h₂ : 4*G.card ≤ n := by have := card_le_card hG; omega
      calc
        8*r^5 = 4*(r^2*(r^3+r^3)) := by ring
        _ < 4*G.card := Nat.mul_lt_mul_of_pos_left (h₁.trans_lt heavy) (by decide)
        _ ≤ _ := h₂
    apply (not_le_of_gt heavy)
    refine packing r n (le_of_max_le_right bound) hr lower upper B C cover
      X hX Y hY hx hy G ?_ disj left right small
    intro z hz
    obtain ⟨sub,a,b,c,e,hab,hce,eq⟩ := tiles z (hG hz)
    refine ⟨inside z hz,fun _ hp => valid _ (sub hp),a,b,c,e,hab,hce,eq,?_⟩
    exact squareRectangle (sub.trans hE) (fun _ hp => valid _ (sub hp)) a b c e hab hce eq
  refine lo.trans ?_
  rw [size,show 5*r^2*(B.card+C.card) =
     r^2*(B.card+C.card)+4*(r^2*(B.card+C.card)) by ring]
  omega

theorem main : H1 → H2 → OMA.R_Green61_green_61_R1_H1_R2.H1 := by
  intro linear packing δ hδ
  by_cases hlarge : 1/3 < δ
  · filter_upwards [aboveOneThird δ hlarge] with n h B C I t _ _ _
    exact h B C
  obtain ⟨k,scale⟩ := integerScale δ hδ
  obtain ⟨N,bound⟩ := obstructionBound linear packing k
  filter_upwards [scale N] with n h B C I t cover _ _
  obtain ⟨r,hN,hr,upper,cost,divs⟩ := h
  exact castCutoff cost B C (bound r n hN hr upper divs B C cover)

end OMA.R_Green61_green_61_R1_H1_R2_H1_R1
