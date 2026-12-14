import OMAReductions.R_opg_odd_incongruent_covering_systems_R1_H2_R1
import Mathlib

/-!
# The four-prime case of Erdős–Selfridge

In the residue coordinate for each prime, discard one class for each possible positive
pure-power exponent. Apply CRT to the surviving product. Injectivity makes the q20
exponent vectors distinct; their total normalized q9 is at most 41/45, even at
the four smallest odd primes. There is no bound on the exponents in the result.
The finite-series and numerical estimates are the Hermes7Four q19 lemmas.
-/
namespace Hermes7Powers
open Finset

/-- The representatives in a full coordinate period satisfying one congruence. -/
def q0 (p A e : ℕ) (a : ℤ) : Finset ℕ :=
  (range (p ^ A)).filter (fun x => (x : ℤ) ≡ a [ZMOD (p ^ e : ℕ)])

theorem q1 {p A e : ℕ} (hp : 0 < p) (he : e ≤ A) (a : ℤ) :
    (q0 p A e a).card = p ^ (A - e) := by
  let m := p ^ e
  have hm : 0 < m := pow_pos hp _
  let b := (a % (m : ℤ)).toNat
  have hb : (b : ℤ) ≡ a [ZMOD (m : ℤ)] := by
    dsimp [b]; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))]
    exact Int.mod_modEq _ _
  have hh : q0 p A e a = (range (p ^ A)).filter (fun x => x ≡ b [MOD m]) := by
    ext x
    simp only [q0, mem_filter]
    exact and_congr_right fun _ => ⟨fun h => Int.natCast_modEq_iff.mp (h.trans hb.symm),
      fun h => (Int.natCast_modEq_iff.mpr h).trans hb⟩
  rw [hh, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hm]
  have hpow : p ^ A = p ^ (A - e) * m := by
    dsimp [m]; rw [← pow_add, Nat.sub_add_cancel he]
  simp [hpow, hm]

/-- Remove one residue at each positive exponent, even if no such pure class was present. -/
def q2 (p A : ℕ) (r : ℕ → ℤ) : Finset ℕ :=
  range (p ^ A) \ (range A).biUnion (fun j => q0 p A (j+1) (r (j+1)))

theorem q3 (p A : ℕ) (r : ℕ → ℤ) : q2 p A r ⊆ range (p ^ A) :=
  sdiff_subset

theorem q4 {p A e x : ℕ} {r : ℕ → ℤ} (hx : x ∈ q2 p A r)
    (h₀ : 0 < e) (hA : e ≤ A) : ¬ (x : ℤ) ≡ r e [ZMOD (p ^ e : ℕ)] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
  intro h
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j, mem_range.mpr (by omega),
    mem_filter.mpr ⟨q3 _ _ _ hx, h⟩⟩)

/-- Union bound for the deleted coordinate cylinders, without disjointness assumptions. -/
theorem q5 {p A : ℕ} (hp : 0 < p) (r : ℕ → ℤ) :
    p ^ A ≤ (q2 p A r).card + ∑ j ∈ range A, p ^ (A - (j+1)) := by
  let B := (range A).biUnion (fun j => q0 p A (j+1) (r (j+1)))
  have hsub : B ⊆ range (p ^ A) := by
    intro x hx
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hj).1
  have heq : (q2 p A r).card + B.card = p ^ A := by
    simpa [q2, B, card_range] using card_sdiff_add_card_eq_card hsub
  have hle : B.card ≤ ∑ j ∈ range A, p ^ (A - (j+1)) := by
    apply card_biUnion_le.trans
    exact sum_le_sum fun j hj => (q1 hp (by simpa using mem_range.mp hj) _).le
  omega

/-- Every simultaneously q7 tuple of prime-power residues has an integer lift. -/
theorem q6 {ι : Type*} [Fintype ι] (p A : ι → ℕ)
    (hp : ∀ j, (p j).Prime) (hd : Function.Injective p) (x : ι → ℕ) :
    ∃ z : ℤ, ∀ j, z ≡ (x j : ℤ) [ZMOD (p j ^ A j : ℕ)] := by
  classical
  let m (i : ι) := p i ^ A i
  have hn : ∀ i ∈ (univ : Finset ι), m i ≠ 0 := fun i _ => pow_ne_zero _ (hp i).ne_zero
  have hpair : Set.Pairwise (↑(univ : Finset ι)) (fun i j => (m i).Coprime (m j)) := by
    intro i _ j _ hij
    exact (((Nat.coprime_primes (hp i) (hp j)).mpr (hd.ne hij)).pow_left (A i)).pow_right (A j)
  let z := Nat.chineseRemainderOfFinset x m univ hn hpair
  exact ⟨(z.val : ℤ), fun j => Int.natCast_modEq_iff.mpr (z.property j (mem_univ _))⟩

end Hermes7Powers

namespace Hermes7Powers
open Finset

/-- Canonical representative of the class with a given modulus, or zero if absent. -/
noncomputable def q7 {k : ℕ} (a : Fin k → ℤ) (n : Fin k → ℕ) (m : ℕ) : ℤ :=
  if h : ∃ i, n i = m then a (Classical.choose h) else 0

lemma q8 {k : ℕ} (a : Fin k → ℤ) {n : Fin k → ℕ} (hn : Function.Injective n) (i : Fin k) :
    q7 a n (n i) = a i := by
  classical
  have h : ∃ t, n t = n i := ⟨i, rfl⟩
  rw [q7, dif_pos h, hn (Classical.choose_spec h)]

/-- The product count uses the whole surviving set on an inactive coordinate. -/
def q9 (p A D e : ℕ) : ℕ := if e = 0 then D else p ^ (A - e)

def q10 (p A : ℕ) (r : ℕ → ℤ) (e : ℕ) (a : ℤ) : Finset ℕ :=
  (q2 p A r).filter fun x => (x : ℤ) ≡ a [ZMOD (p ^ e : ℕ)]

lemma q11 {p A e : ℕ} (hp : 0 < p) (he : e ≤ A) (r : ℕ → ℤ) (a : ℤ) :
    (q10 p A r e a).card ≤ q9 p A (q2 p A r).card e := by
  by_cases h : e = 0
  · rw [q9, if_pos h, q10]; exact card_filter_le _ _
  · rw [q9, if_neg h, ← q1 hp he a]
    apply card_le_card
    intro x hx
    obtain ⟨hx, hmod⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨q3 _ _ _ hx, hmod⟩

/-- The support is taken within the one shared coordinate set. -/
def q12 {ι : Type*} [Fintype ι] (e : ι → ℕ) : Finset ι := univ.filter fun j => 0 < e j

lemma q13 {ι : Type*} [Fintype ι] (p e : ι → ℕ)
    (hn : 1 < ∏ j, p j ^ e j) (hs : (q12 e).card ≤ 1) :
    ∃ j, 0 < e j ∧ (∏ t, p t ^ e t) = p j ^ e j := by
  classical
  have hnz : ∃ j, 0 < e j := by
    by_contra! h
    have he : ∀ j, e j = 0 := fun j => Nat.eq_zero_of_le_zero (h j)
    simp [he] at hn
  obtain ⟨j, hj⟩ := hnz
  refine ⟨j, hj, Fintype.prod_eq_single j ?_⟩
  intro t ht
  have hzero : e t = 0 := by
    by_contra! h
    exact ht (card_le_one.mp hs t (by simp [q12, Nat.pos_of_ne_zero h]) j (by simp [q12, hj]))
  simp [hzero]

/-- If an integer cover exists, the reduced product is bounded by the summed q20 widths.
Only distinct moduli are assumed: the exponents need not be squarefree. -/
theorem q14 {k : ℕ} {ι : Type*} [Fintype ι] (p A : ι → ℕ)
    (hp : ∀ j, (p j).Prime) (hd : Function.Injective p)
    (a : Fin k → ℤ) (n : Fin k → ℕ) (hn : Function.Injective n) (hn₁ : ∀ i, 1 < n i)
    (E : Fin k → ι → ℕ) (hE : ∀ i j, E i j ≤ A j) (hprod : ∀ i, n i = ∏ j, p j ^ E i j)
    (hcover : ∀ z : ℤ, ∃ i, z ≡ a i [ZMOD (n i : ℤ)]) :
    let r (j : ι) (e : ℕ) := q7 a n (p j ^ e)
    let D (j : ι) := (q2 (p j) (A j) (r j)).card
    (∏ j, D j) ≤ ∑ i ∈ univ.filter (fun i => 2 ≤ (q12 (E i)).card),
      ∏ j, q9 (p j) (A j) (D j) (E i j) := by
  classical
  intro r D
  let S (j : ι) := q2 (p j) (A j) (r j)
  let M := univ.filter (fun i => 2 ≤ (q12 (E i)).card)
  let T (i : Fin k) (j : ι) := q10 (p j) (A j) (r j) (E i j) (a i)
  have hsub : Fintype.piFinset S ⊆ M.biUnion (fun i => Fintype.piFinset (T i)) := by
    intro x hx
    have hxS := Fintype.mem_piFinset.mp hx
    obtain ⟨z, hz⟩ := q6 p A hp hd x
    obtain ⟨i, hi⟩ := hcover z
    have hmod (j : ι) : (x j : ℤ) ≡ a i [ZMOD (p j ^ E i j : ℕ)] := by
      have hd₁ : p j ^ E i j ∣ p j ^ A j := pow_dvd_pow _ (hE i j)
      have hd₂ : p j ^ E i j ∣ n i := by
        rw [hprod i]; exact dvd_prod_of_mem (fun t => p t ^ E i t) (mem_univ j)
      exact ((hz j).symm.of_dvd (Int.natCast_dvd_natCast.mpr hd₁)).trans
        (hi.of_dvd (Int.natCast_dvd_natCast.mpr hd₂))
    have hmix : 2 ≤ (q12 (E i)).card := by
      by_contra! h
      obtain ⟨j, hj, hpow⟩ := q13 p (E i) ((hprod i) ▸ hn₁ i) (by omega)
      have hni : n i = p j ^ E i j := (hprod i).trans hpow
      have hr : r j (E i j) = a i := by dsimp [r]; rw [← hni, q8 a hn]
      exact (q4 (hxS j) hj (hE i j)) (hr ▸ hmod j)
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hmix⟩,
      Fintype.mem_piFinset.mpr fun j => mem_filter.mpr ⟨hxS j, hmod j⟩⟩
  calc
    ∏ j, D j = (Fintype.piFinset S).card := (Fintype.card_piFinset S).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ i ∈ M, (Fintype.piFinset (T i)).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun i _ => by
      rw [Fintype.card_piFinset]; apply Finset.prod_le_prod'
      exact fun j _ => q11 (hp j).pos (hE i j) _ _

end Hermes7Powers


namespace Hermes7Four
open Finset

/-- Sum of the masses of the pure exponent cylinders through exponent `A`. -/
def q15 (p : ℚ) (A : ℕ) : ℚ := ∑ j ∈ range A, (1/p)^(j+1)

theorem q16 {p : ℚ} (hp : 1 < p) (A : ℕ) : q15 p A ≤ 1/(p-1) := by
  have hp0 : 0 < p := by linarith
  have he : (p-1)*(1/p) = 1-1/p := by field_simp
  have h : (p-1) * q15 p A = 1 - (1/p)^A := by
    unfold q15
    simp only [pow_succ, ← sum_mul]
    rw [← geom_sum_mul_neg (1/p) A, ← he]
    ring
  apply (le_div_iff₀ (by linarith : 0 < p-1)).2
  have hn : 0 ≤ (1/p)^A := by positivity
  linarith

/-- Divide a q20 cylinder's unconditional mass by the surviving pure-coordinate density. -/
theorem q17 {p δ : ℚ} (hp : 2 < p) (A : ℕ)
    (hδ : (p-2)/(p-1) ≤ δ) : q15 p A / δ ≤ 1/(p-2) := by
  have hp₁ : 0 < p-1 := by linarith
  have hp₂ : 0 < p-2 := by linarith
  have hδ₀ : 0 < δ := lt_of_lt_of_le (div_pos hp₂ hp₁) hδ
  apply (div_le_iff₀ hδ₀).2
  calc
    q15 p A ≤ 1/(p-1) := q16 (by linarith) A
    _ = 1/(p-2) * ((p-2)/(p-1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hδ (by positivity)

/-- Nonconstant nonsingleton monomials in the four-coordinate union bound. -/
def q18 (a b c d : ℚ) : ℚ :=
  a*b+a*c+a*d+b*c+b*d+c*d+a*b*c+a*b*d+a*c*d+b*c*d+a*b*c*d

theorem q19 {a b c d : ℚ} (_ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c) (hd₀ : 0 ≤ d)
    (ha : a ≤ 1) (hb : b ≤ 1/3) (hc : c ≤ 1/5) (hd : d ≤ 1/9) :
    (1+a)*(1+b)*(1+c)*(1+d) - 1 - (a+b+c+d) ≤ 41/45 := by
  calc
    _ = q18 a b c d := by unfold q18; ring
    _ ≤ q18 1 (1/3) (1/5) (1/9) := by unfold q18; gcongr
    _ = 41/45 := by norm_num [q18]

end Hermes7Four


namespace Hermes7
open Finset

/-- The union-bound contribution from classes supported on at least two coordinates. -/
def q20 {ι : Type*} (s : Finset ι) (w : ι → ℚ) : ℚ :=
  ∑ t ∈ s.powerset.filter (fun t => 2 ≤ t.card), ∏ j ∈ t, w j

theorem q21 {ι : Type*} (s : Finset ι) (w : ι → ℚ) :
    q20 s w = (∏ j ∈ s, (1 + w j)) - 1 - ∑ j ∈ s, w j := by
  classical
  have hs : s.powerset.filter (fun t => ¬ 2 ≤ t.card) = {∅} ∪ s.powersetCard 1 := by
    ext t
    simp only [mem_filter, mem_powerset, mem_union, mem_singleton, mem_powersetCard]
    constructor
    · rintro ⟨h, hc⟩
      by_cases hz : t.card = 0
      · exact Or.inl (card_eq_zero.mp hz)
      · exact Or.inr ⟨h, by omega⟩
    · rintro (rfl | ⟨h, hc⟩)
      · simp
      · exact ⟨h, by omega⟩
  have hd : Disjoint ({∅} : Finset (Finset ι)) (s.powersetCard 1) := by simp
  have hh := sum_filter_add_sum_filter_not s.powerset (fun t => 2 ≤ t.card)
    (fun t => ∏ j ∈ t, w j)
  rw [hs, sum_union hd, powersetCard_one] at hh
  simp only [sum_singleton, prod_empty, sum_map, Function.Embedding.coeFn_mk,
    prod_singleton] at hh
  rw [q20, prod_one_add]
  linarith

end Hermes7

namespace Hermes7Powers
open Finset

/-- Summing over exponent tuples with a fixed support separates the coordinates.
Distinct tuples are counted only once; no assumption on the exponents except the ceilings. -/
theorem q22 {ι κ : Type*} [Fintype ι]
    (M : Finset κ) (E : κ → ι → ℕ) (hinj : Function.Injective E) (A : ι → ℕ)
    (hE : ∀ i j, E i j ≤ A j) (hm : ∀ i ∈ M, 2 ≤ (q12 (E i)).card)
    (w : ι → ℕ → ℚ) (hw₀ : ∀ j e, 0 ≤ w j e) (hw : ∀ j, w j 0 = 1) :
    ∑ i ∈ M, (∏ j, w j (E i j)) ≤
      Hermes7.q20 univ (fun j => ∑ t ∈ range (A j), w j (t+1)) := by
  classical
  let P := (univ : Finset ι).powerset.filter (fun s => 2 ≤ s.card)
  let J (s : Finset ι) := M.filter fun i => q12 (E i) = s
  let W (j : ι) := ∑ t ∈ range (A j), w j (t+1)
  let X (s : Finset ι) (j : ι) : Finset ℕ :=
    if j ∈ s then (range (A j)).map ⟨Nat.succ, Nat.succ_injective⟩ else {0}
  have hmap : ∀ i ∈ M, q12 (E i) ∈ P := by
    intro i hi; exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hm i hi⟩
  calc
    _ = ∑ s ∈ P, ∑ i ∈ J s, ∏ j, w j (E i j) := (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ s ∈ P, ∏ j ∈ s, W j := by
      apply sum_le_sum
      intro s _
      have hsub : (J s).image E ⊆ Fintype.piFinset (X s) := by
        intro f hf
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
        have hs := (mem_filter.mp hi).2
        apply Fintype.mem_piFinset.mpr
        intro j
        have hj : j ∈ s ↔ 0 < E i j := by rw [← hs]; simp [q12]
        by_cases h : j ∈ s
        · simp only [X, if_pos h]
          have hh := hj.mp h
          exact mem_map.mpr ⟨E i j - 1, mem_range.mpr (by have := hE i j; omega),
            show E i j - 1 + 1 = E i j by omega⟩
        · have hz : E i j = 0 := by have := mt hj.mpr h; omega
          simp [X, h, hz]
      calc
        _ = ∑ f ∈ (J s).image E, ∏ j, w j (f j) := (sum_image hinj.injOn).symm
        _ ≤ ∑ f ∈ Fintype.piFinset (X s), ∏ j, w j (f j) :=
          sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => prod_nonneg fun j _ => hw₀ j (f j)
        _ = ∏ j, ∑ e ∈ X s j, w j e := (prod_univ_sum _ _).symm
        _ = ∏ j, (if j ∈ s then W j else 1) := by
          apply prod_congr rfl
          intro j _; by_cases h : j ∈ s <;> simp [X, W, h, hw]
        _ = _ := Fintype.prod_ite_mem _ _

/-- An uncompensated q0 q9 divided by the full period is exactly p^(-e). -/
lemma q23 {p A e : ℕ} (hp : 0 < p) (he : e ≤ A) :
    (p : ℚ) ^ (A-e) / (p : ℚ)^A = (1/(p : ℚ)) ^ e := by
  have h : (p : ℚ) ^ (A-e) * (p : ℚ) ^ e = (p : ℚ) ^ A := by
    rw [← pow_add, Nat.sub_add_cancel he]
  have hp' : (p : ℚ) ≠ 0 := by positivity
  rw [one_div, inv_pow, div_eq_iff (pow_ne_zero _ hp'), ← h]; field_simp

/-- Converting the finite integer sieve bound to the surviving coordinate density. -/
theorem q24 {p A : ℕ} (hp : 2 < p) (r : ℕ → ℤ) :
    ((p : ℚ)-2)/((p : ℚ)-1) ≤ ((q2 p A r).card : ℚ) / (p : ℚ)^A := by
  have hp' : (2 : ℚ) < p := by exact_mod_cast hp
  have hpos : 0 < (p : ℚ)^A := by positivity
  have hcount := q5 (A := A) (by omega : 0 < p) r
  have hc : (p : ℚ)^A ≤ ((q2 p A r).card : ℚ) + ∑ j ∈ range A, (p : ℚ)^(A-(j+1)) := by
    exact_mod_cast hcount
  have hmass : (∑ j ∈ range A, (p : ℚ)^(A-(j+1))) / (p : ℚ)^A =
      Hermes7Four.q15 p A := by
    rw [sum_div]; exact sum_congr rfl fun j hj => q23 (by omega) (mem_range.mp hj)
  have hsum := (div_le_div_iff_of_pos_right hpos).mpr hc
  rw [div_self hpos.ne', add_div, hmass] at hsum
  have hgeom := Hermes7Four.q16 (by linarith : (1 : ℚ) < p) A
  have hid : ((p : ℚ)-2)/((p : ℚ)-1) = 1-1/((p : ℚ)-1) := by
    field_simp [show (p : ℚ)-1 ≠ 0 by linarith]; ring
  linarith

/-- All positive exponents in one surviving coordinate together have cost at most 1/(p-2). -/
theorem q25 {p A : ℕ} (hp : 2 < p) (r : ℕ → ℤ) :
    let D := (q2 p A r).card
    0 < D ∧ (∑ j ∈ range A, (q9 p A D (j+1) : ℚ) / (D : ℚ)) ≤ 1/((p : ℚ)-2) := by
  intro D
  have hp' : (2 : ℚ) < p := by exact_mod_cast hp
  have hden : ((p : ℚ)-2)/((p : ℚ)-1) ≤ (D : ℚ) / (p : ℚ)^A := q24 hp r
  have hpos : 0 < (D : ℚ) / (p : ℚ)^A := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hden
  have hD : (0 : ℚ) < D := (div_pos_iff_of_pos_right (by positivity : 0 < (p : ℚ)^A)).mp hpos
  refine ⟨by exact_mod_cast hD, ?_⟩
  apply le_trans _ (Hermes7Four.q17 hp' A hden)
  apply le_of_eq
  rw [Hermes7Four.q15, sum_div]
  apply sum_congr rfl
  intro j hj
  have hw := q23 (p := p) (A := A) (e := j+1) (by omega) (mem_range.mp hj)
  rw [← hw]; simp [q9, div_div_div_cancel_right₀, (by positivity : (p : ℚ)^A ≠ 0)]

end Hermes7Powers

namespace Hermes7Powers
open Finset

/-- The q20 exponent sum in any four increasing odd prime coordinates falls short of one. -/
theorem q26 {k : ℕ} (p A : Fin 4 → ℕ) (hp : ∀ j, (p j).Prime)
    (hp₃ : ∀ j, 2 < p j) (ho : StrictMono p) (a : Fin k → ℤ) (n : Fin k → ℕ)
    (hn : Function.Injective n) (hn₁ : ∀ i, 1 < n i) (E : Fin k → Fin 4 → ℕ)
    (hE : ∀ i j, E i j ≤ A j) (hprod : ∀ i, n i = ∏ j, p j ^ E i j) :
    ¬ ∀ z : ℤ, ∃ i, z ≡ a i [ZMOD (n i : ℤ)] := by
  classical
  intro hcov
  let r (j : Fin 4) (e : ℕ) := q7 a n (p j ^ e)
  let D (j : Fin 4) := (q2 (p j) (A j) (r j)).card
  let M := univ.filter (fun i => 2 ≤ (q12 (E i)).card)
  let w (j : Fin 4) (e : ℕ) : ℚ := (q9 (p j) (A j) (D j) e : ℚ) / (D j : ℚ)
  let W (j : Fin 4) := ∑ t ∈ range (A j), w j (t+1)
  have hD (j : Fin 4) : 0 < D j := (q25 (A := A j) (hp₃ j) (r j)).1
  have hwb (j : Fin 4) : W j ≤ 1/((p j : ℚ)-2) :=
    (q25 (A := A j) (hp₃ j) (r j)).2
  have hw (j : Fin 4) (e : ℕ) : 0 ≤ w j e := by dsimp [w]; positivity
  have hW (j : Fin 4) : 0 ≤ W j := sum_nonneg fun t _ => hw j (t+1)
  have h₁ : (1 : ℚ) ≤ ∑ i ∈ M, ∏ j, w j (E i j) := by
    have hh : (∏ j, D j) ≤ ∑ i ∈ M, ∏ j, q9 (p j) (A j) (D j) (E i j) :=
      q14 p A hp ho.injective a n hn hn₁ E hE hprod hcov
    have hpos : (0 : ℚ) < ∏ j, (D j : ℚ) := prod_pos fun j _ => by exact_mod_cast hD j
    simp only [w, prod_div_distrib, ← sum_div, one_le_div hpos]
    exact_mod_cast hh
  have hinj : Function.Injective E := by
    intro i j h
    apply hn; rw [hprod i, hprod j, h]
  have hsum : (∑ i ∈ M, ∏ j, w j (E i j)) ≤ Hermes7.q20 univ W :=
    q22 M E hinj A hE (fun i hi => (mem_filter.mp hi).2) w hw fun j => by
      simp [w, q9, (show (D j : ℚ) ≠ 0 by exact_mod_cast (hD j).ne')]
  have ho' (j : Fin 4) : p j % 2 = 1 :=
    Nat.odd_iff.mp ((hp j).odd_of_ne_two (by have := hp₃ j; omega))
  have h01 := ho (show (0 : Fin 4) < 1 by decide)
  have h12 := ho (show (1 : Fin 4) < 2 by decide)
  have h23 := ho (show (2 : Fin 4) < 3 by decide)
  have hnot9 : p 3 ≠ 9 := by intro h; exact (by decide : ¬ Nat.Prime 9) (h ▸ hp 3)
  have hp0 := hp₃ 0
  have hp1 : 5 ≤ p 1 := by have := ho' 1; omega
  have hp2 : 7 ≤ p 2 := by have := ho' 2; omega
  have hp3 : 11 ≤ p 3 := by have := ho' 3; omega
  have bound (j : Fin 4) {q : ℚ} (hq : 0 < q) (hh : q ≤ (p j : ℚ)-2) : W j ≤ 1/q :=
    (hwb j).trans (one_div_le_one_div_of_le hq hh)
  have b0 : W 0 ≤ 1 := by
    simpa using bound 0 (q := 1) (by norm_num) (by exact_mod_cast (show (1:ℤ) ≤ (p 0 : ℤ)-2 by omega))
  have b1 := bound 1 (q := 3) (by norm_num) (by exact_mod_cast (show (3:ℤ) ≤ (p 1 : ℤ)-2 by omega))
  have b2 := bound 2 (q := 5) (by norm_num) (by exact_mod_cast (show (5:ℤ) ≤ (p 2 : ℤ)-2 by omega))
  have b3 := bound 3 (q := 9) (by norm_num) (by exact_mod_cast (show (9:ℤ) ≤ (p 3 : ℤ)-2 by omega))
  have hmax : Hermes7.q20 univ W ≤ 41/45 := by
    rw [Hermes7.q21]
    simpa [Fin.prod_univ_succ, Fin.sum_univ_succ, mul_assoc, add_assoc] using
      Hermes7Four.q19 (hW 0) (hW 1) (hW 2) (hW 3) b0 b1 b2 b3
  linarith

/-- Erdős–Selfridge: four odd primes in the union of all modulus supports, with arbitrary powers. -/
theorem q27 {k : ℕ} (a : Fin k → ℤ) (n : Fin k → ℕ)
    (hodd : ∀ i, Odd (n i) ∧ 1 < n i) (hi : Function.Injective n)
    (hP : (univ.biUnion fun i => (n i).primeFactors).card ≤ 4) :
    ¬ OMA.S_opg_odd_incongruent_covering_systems.Covers a n := by
  classical
  let P := univ.biUnion fun i => (n i).primeFactors
  have hgood : ∀ q ∈ P, q.Prime ∧ 2 < q := by
    intro q hq
    obtain ⟨i, _, hqi⟩ := mem_biUnion.mp hq
    have hpr := Nat.prime_of_mem_primeFactors hqi
    have hqd := Nat.dvd_of_mem_primeFactors hqi
    refine ⟨hpr, ?_⟩
    have hne : q ≠ 2 := by
      rintro rfl; obtain ⟨t, ht⟩ := (hodd i).1; obtain ⟨v, hv⟩ := hqd; omega
    have := hpr.two_le; omega
  let L : Finset ℕ := {3,5,7,11}
  have hL : L.card = 4 := by decide
  have hgL : ∀ q ∈ L, q.Prime ∧ 2 < q := by decide
  have hl : 4 ≤ (P ∪ L).card := hL ▸ card_le_card (subset_union_right (s₁ := P) (s₂ := L))
  obtain ⟨Q, hPQ, hQU, hQ⟩ := exists_subsuperset_card_eq (subset_union_left (s₂ := L) (s₁ := P)) hP hl
  let p := Q.orderEmbOfFin hQ
  have hg (j : Fin 4) : (p j).Prime ∧ 2 < p j := by
    rcases mem_union.mp (hQU (Q.orderEmbOfFin_mem hQ j)) with h | h
    · exact hgood _ h
    · exact hgL _ h
  let E (i : Fin k) (j : Fin 4) := (n i).factorization (p j)
  let A (j : Fin 4) := univ.sup fun i => E i j
  apply q26 p A (fun j => (hg j).1) (fun j => (hg j).2) p.strictMono a n hi
    (fun i => (hodd i).2) E (fun i j => le_sup (f := fun t => E t j) (mem_univ i))
  intro i
  have hs : (n i).primeFactors ⊆ Q :=
    (subset_biUnion_of_mem (fun u => (n u).primeFactors) (mem_univ i)).trans hPQ
  calc
    n i = ∏ q ∈ (n i).primeFactors, q ^ (n i).factorization q :=
      Nat.prod_primeFactors_pow_factorization (by have := (hodd i).2; omega)
    _ = ∏ q ∈ Q, q ^ (n i).factorization q := by
      apply prod_subset hs
      intro q _ hq
      have hz : (n i).factorization q = 0 := Finsupp.notMem_support_iff.mp (by
        rwa [Nat.support_factorization])
      simp [hz]
    _ = ∏ j, p j ^ E i j := by
      have him : univ.image p = Q := Q.image_orderEmbOfFin_univ hQ
      rw [← him]; exact prod_image p.injective.injOn

end Hermes7Powers

theorem OMA.solution : OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R1.H1 := @Hermes7Powers.q27
