import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_granville_R1_H2_R1
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Finite wheel phases and large-prime factors in the model transfer

Credit: @pRizz

The eventual cutoff comparison is a separate input from the transfer
to the primes. Above the window length, the local binomial moments
factor into a finite small-prime moment and a common scalar factor.
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R1_H2_R1_H1_R1

open Finset MeasureTheory
open scoped Classical BigOperators

/-- A product of independent residue choices is one complete period of phases.
The result applies to every real-valued statistic of the residue tuple. -/
theorem residue_average_eq_phase_average (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (F : (P → ℕ) → ℝ) :
    let Q := ∏ p ∈ P, p
    let A := Fintype.piFinset (fun p : P => range p.val)
    (∑ w ∈ A, F w) / A.card =
      (∑ a ∈ range Q, F (fun p : P => a % p.val)) / Q := by
  classical
  intro Q A
  let phase (a : ℕ) (p : P) := a % p.val
  have cardA : A.card = Q := by
    dsimp [A, Q]
    rw [Fintype.card_piFinset]
    simp only [card_range]
    exact prod_coe_sort P id
  have himage : (range Q).image phase = A := by
    ext w
    constructor
    · rintro hw
      obtain ⟨a,_,rfl⟩ := mem_image.mp hw
      exact Fintype.mem_piFinset.mpr (fun p =>
        mem_range.mpr (Nat.mod_lt _ (hp _ p.property).pos))
    · intro hw
      let residue (p : ℕ) := if h : p ∈ P then w ⟨p,h⟩ else 0
      have hnz (p : ℕ) (h : p ∈ P) : id p ≠ 0 := (hp p h).ne_zero
      have hpair : Set.Pairwise (↑P : Set ℕ) (fun p q => Nat.Coprime (id p) (id q)) := by
        intro p hpp q hqq hpq
        exact (Nat.coprime_primes (hp p hpp) (hp q hqq)).mpr hpq
      let a := Nat.chineseRemainderOfFinset residue id P hnz hpair
      have hbound : a.val < Q := Nat.chineseRemainderOfFinset_lt_prod residue id hnz hpair
      refine mem_image.mpr ⟨a.val,mem_range.mpr hbound,?_⟩
      funext p
      have h := a.property p.val p.property
      have hr := mem_range.mp ((Fintype.mem_piFinset.mp hw) p)
      change a.val % p.val = (residue p.val) % p.val at h
      simpa [phase, residue, p.property, Nat.mod_eq_of_lt hr] using h
  have hinj : Set.InjOn phase (↑(range Q) : Set ℕ) := by
    apply card_image_iff.mp
    rw [himage,cardA,card_range]
  rw [← sum_image hinj, himage, cardA]

/-- No two positions in a window of length at most p share a residue modulo p. -/
theorem window_residues_injective {W : Finset ℕ} {y p : ℕ}
    (hW : W ⊆ Icc 1 y) (hyp : y ≤ p) :
    Set.InjOn (fun j : ℕ => j % p) (↑W : Set ℕ) := by
  have ordered (a b : ℕ) (ha : a ∈ W) (hb : b ∈ W) (h : a ≤ b)
      (hab : a ≡ b [MOD p]) : a = b := by
    have ha' := mem_Icc.mp (hW ha)
    have hb' := mem_Icc.mp (hW hb)
    have hd := (Nat.modEq_iff_dvd' h).mp hab
    have hdlt : b-a < p := by omega
    have hzero := Nat.eq_zero_of_dvd_of_lt hd hdlt
    omega
  intro a ha b hb hab
  rcases le_total a b with h | h
  · exact ordered a b ha hb h hab
  · exact (ordered b a hb ha h hab.symm).symm

/-- Selecting a single residue at a modulus with no collisions in W
removes exactly one survivor in W.card cases and none in the remaining cases. -/
theorem single_residue_update (W : Finset ℕ) (p : ℕ)
    (hp : 0 < p) (hinj : Set.InjOn (fun j : ℕ => j % p) (↑W : Set ℕ))
    (F : ℕ → ℝ) :
    (∑ a ∈ range p, F ((W.filter fun j => j%p ≠ a).card)) =
      (W.card : ℝ) * F (W.card-1) + ((p-W.card : ℕ) : ℝ) * F W.card := by
  classical
  let occupied := W.image (fun j => j%p)
  have hsub : occupied ⊆ range p := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have hCard : occupied.card = W.card := card_image_of_injOn hinj
  have hhit (a : ℕ) (ha : a ∈ occupied) :
      (W.filter (fun j => j%p ≠ a)).card = W.card-1 := by
    obtain ⟨j,hj,hja⟩ := mem_image.mp ha
    have he : W.filter (fun k => k%p ≠ a) = W.erase j := by
      ext k
      simp only [mem_filter,mem_erase]
      constructor
      · rintro ⟨hk,hk'⟩
        exact ⟨fun h => hk' (h ▸ hja),hk⟩
      · rintro ⟨hk',hk⟩
        exact ⟨hk,fun h => hk' (hinj hk hj (h.trans hja.symm))⟩
    rw [he,card_erase_of_mem hj]
  have hmiss (a : ℕ) (ha : a ∉ occupied) :
      (W.filter (fun j => j%p ≠ a)).card = W.card := by
    rw [filter_true_of_mem]
    intro j hj hj'
    exact ha (mem_image.mpr ⟨j,hj,hj'⟩)
  rw [← sum_filter_add_sum_filter_not (range p) (· ∈ occupied)]
  have hh : (range p).filter (· ∈ occupied) = occupied := by
    ext a
    simp only [mem_filter]
    exact ⟨And.right,fun ha => ⟨hsub ha,ha⟩⟩
  have he : (range p).filter (· ∉ occupied) = range p \ occupied := by ext a; simp
  rw [hh,he]
  calc
    _ = (∑ _ ∈ occupied, F (W.card-1)) + (∑ _ ∈ range p \ occupied, F W.card) := by
      congr 1
      · apply sum_congr rfl
        intro a ha
        rw [hhit a ha]
      · apply sum_congr rfl
        intro a ha
        rw [hmiss a (mem_sdiff.mp ha).2]
    _ = _ := by
      rw [sum_const,sum_const,card_sdiff_of_subset hsub,card_range,hCard]
      simp only [nsmul_eq_mul]

/-- Large moduli contribute a common factor to the kth binomial moment,
independent of which k positions of the window are selected. -/
theorem split_large_moduli (P Q W : Finset ℕ) {y k : ℕ} (hW : W ⊆ Icc 1 y)
    (hPQ : Disjoint P Q) (hQ : ∀ p ∈ Q, y ≤ p) :
    (∑ S ∈ W.powersetCard k, ∏ p ∈ P ∪ Q,
      (1 - ((S.image (fun j => j%p)).card : ℝ)/p)) =
      (∏ p ∈ Q, (1-(k:ℝ)/p)) *
        (∑ S ∈ W.powersetCard k, ∏ p ∈ P,
          (1 - ((S.image (fun j => j%p)).card : ℝ)/p)) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro S hS
  obtain ⟨hSW,hk⟩ := mem_powersetCard.mp hS
  rw [prod_union hPQ, mul_comm]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [card_image_of_injOn (window_residues_injective (hSW.trans hW) (hQ p hp)), hk]

/-- The comparison with actual primes above the large-modulus threshold. -/
def H1 : Prop :=
  let P (n : ℕ) := (Icc 2 n).filter Nat.Prime
  let z (t : ℝ) := ((range (Nat.floor t+1)).filter (fun q => q.Prime ∧
    (∏ p ∈ P q, (1-1/(p:ℝ)))⁻¹ ≤ Real.log t)).sup id
  let Q (n : ℕ) := ∏ p ∈ P n, p
  let cw (y n a : ℕ) := ((Icc 1 y).filter (fun j => ∀ p : P n, j%p.val ≠ a%p.val)).card
  let ZW (x y : ℕ) := ∫ t in (x:ℝ)..(2*(x:ℝ)),
    (((range (Q (z t))).filter fun a => cw y (z t) a=0).card : ℝ)/Q (z t)
  let J (x y K : ℕ) := ∫ t in (x:ℝ)..(2*(x:ℝ)), ∑ k ∈ range (K+1),
    (-1:ℝ)^k * ((∏ p ∈ P (z t) \ P y, (1-(k:ℝ)/p)) *
      ∑ S ∈ (Icc 1 y).powersetCard k, ∏ p ∈ P y, (1-((S.image (fun j => j%p)).card : ℝ)/p))
  let p := Nat.nth Nat.Prime
  let G (x y : ℕ) : ℝ := ((∑ n ∈ range (Nat.count Nat.Prime (2*x+1)),
    (min (2*x+1) (p (n+1)-y) - max (x+1) (p n)) : ℕ) : ℝ)
  ∀ c : ℝ, 0<c → c<2*Real.exp (-Real.eulerMascheroniConstant) → ∀ d : ℝ, 0<d → d<1 →
    ∀ D : ℕ, 0<D → ∃ N : ℕ, ∀ x y K : ℕ, N≤x → 3≤x →
    y = Nat.ceil (c*(Real.log (2*(x:ℝ)))^2) →
    K = 2*Nat.ceil ((D:ℝ)*(y:ℝ)/Real.log (x:ℝ))+1 →
    y ≤ z (x:ℝ) → (x:ℝ)^d < J x y K → ZW x y - G x y ≤ (x:ℝ)^d/2

/-- The calibrated prime cutoff eventually dominates every fixed log-square
window. This follows from the cutoff asymptotic of Banks–Ford–Tao. -/
def H2 : Prop :=
  let P (n : ℕ) := (Icc 2 n).filter Nat.Prime
  let z (t : ℝ) := ((range (Nat.floor t+1)).filter (fun q => q.Prime ∧
    (∏ p ∈ P q, (1-1/(p:ℝ)))⁻¹ ≤ Real.log t)).sup id
  ∀ c : ℝ, 0<c → ∃ N : ℕ, ∀ x : ℕ, N≤x →
    Nat.ceil (c*(Real.log (2*(x:ℝ)))^2) ≤ z (x:ℝ)

open OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R1_H2_R1

theorem main : H1 → H2 → OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R1_H2_R1.H1 := by
  classical
  intro hTransfer hCut c hc hc' d hd hd' D hD
  let P (n : ℕ) := (Icc 2 n).filter Nat.Prime
  let z (t : ℝ) := ((range (Nat.floor t+1)).filter (fun q => q.Prime ∧
    (∏ p ∈ P q, (1-1/(p:ℝ)))⁻¹ ≤ Real.log t)).sup id
  let Q (n : ℕ) := ∏ p ∈ P n, p
  let cw (y n a : ℕ) := ((Icc 1 y).filter (fun j => ∀ p : P n, j%p.val ≠ a%p.val)).card
  let ZW (x y : ℕ) := ∫ t in (x:ℝ)..(2*(x:ℝ)),
    (((range (Q (z t))).filter fun a => cw y (z t) a=0).card : ℝ)/Q (z t)
  let J (x y K : ℕ) := ∫ t in (x:ℝ)..(2*(x:ℝ)), ∑ k ∈ range (K+1),
    (-1:ℝ)^k * ((∏ p ∈ P (z t) \ P y, (1-(k:ℝ)/p)) *
      ∑ S ∈ (Icc 1 y).powersetCard k, ∏ p ∈ P y, (1-((S.image (fun j => j%p)).card : ℝ)/p))
  let p := Nat.nth Nat.Prime
  let G (x y : ℕ) : ℝ := ((∑ n ∈ range (Nat.count Nat.Prime (2*x+1)),
    (min (2*x+1) (p (n+1)-y) - max (x+1) (p n)) : ℕ) : ℝ)
  let A (n : ℕ) := Fintype.piFinset fun p : P n => range p.val
  let count (y n : ℕ) (w : P n → ℕ) := ((Icc 1 y).filter (fun j => ∀ p : P n, j%p.val ≠ w p)).card
  let Z (x y : ℕ) := ∫ t in (x:ℝ)..(2*(x:ℝ)),
    (((A (z t)).filter fun w => count y (z t) w=0).card : ℝ)/(A (z t)).card
  let V (x y K : ℕ) := ∫ t in (x:ℝ)..(2*(x:ℝ)),
    (∑ w ∈ A (z t), (((count y (z t) w-1).choose K):ℝ))/(A (z t)).card
  obtain ⟨N,hN⟩ := hTransfer c hc hc' d hd hd' D hD
  obtain ⟨M,hM⟩ := hCut c hc
  refine ⟨max N M,?_⟩
  intro x y K hx hx3 hy hK hMargin
  have hycut : y ≤ z (x:ℝ) := hy ▸ hM x ((le_max_right ..).trans hx)
  have mono : Monotone z := calibrated_prime_cutoff_monotone _
  have ab : (x:ℝ) ≤ 2*(x:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) x]
  have odd : Odd K := ⟨_,hK⟩
  have hWheel : ZW x y = Z x y := by
    apply intervalIntegral.integral_congr
    intro t _
    let n := z t
    have h := residue_average_eq_phase_average (P n)
      (fun p hp => (mem_filter.mp hp).2)
      (fun w => if count y n w=0 then (1:ℝ) else 0)
    dsimp only at h
    simpa only [←sum_filter,sum_const,nsmul_eq_mul,mul_one, Q, cw, A, count] using h.symm
  have hMoment : J x y K = Z x y - V x y K := by
    have h := integrated_model_decomposition (z:=z) mono x y K odd
    dsimp only at h
    change _ = Z x y - V x y K at h
    rw [← h]
    let F (S : Finset ℕ) (n : ℕ) :=
      ∏ p ∈ P n, (1-((S.image (fun j => j%p)).card : ℝ)/p)
    change J x y K = ∑ k ∈ range (K+1), (-1:ℝ)^k *
      ∑ S ∈ (Icc 1 y).powersetCard k, ∫ t in (x:ℝ)..(2*(x:ℝ)), F S (z t)
    rw [cutoff_moment_integral mono F y K ab]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le ab] at ht
    have hyt := hycut.trans (mono ht.1)
    have hSub : P y ⊆ P (z t) := by
      intro p hp
      obtain ⟨hi,hp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans hyt⟩,hp⟩
    have hUnion : P y ∪ (P (z t) \ P y) = P (z t) := by
      ext p
      simp only [mem_union,mem_sdiff]
      exact ⟨fun h => h.elim (fun hp => hSub hp) And.left, fun hp => by
        by_cases h : p ∈ P y
        · exact Or.inl h
        · exact Or.inr ⟨hp,h⟩⟩
    have hlarge (p : ℕ) (hp : p ∈ P (z t) \ P y) : y ≤ p := by
      by_contra! h
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      obtain ⟨hi,hPrime⟩ := mem_filter.mp hp
      exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,h.le⟩,hPrime⟩)
    apply sum_congr rfl
    intro k _
    congr 1
    have hdis : Disjoint (P y) (P (z t) \ P y) :=
      Finset.disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha)
    have e := split_large_moduli (P y) (P (z t) \ P y) (Icc 1 y)
      (y:=y) (k:=k) Subset.rfl hdis hlarge
    rw [hUnion] at e
    exact e.symm
  have hTest : (x:ℝ)^d < J x y K := by
    rw [hMoment]
    exact hMargin
  have hh : ZW x y - G x y ≤ (x:ℝ)^d/2 :=
    hN x y K ((le_max_left ..).trans hx) hx3 hy hK hycut hTest
  change Z x y - G x y ≤ (x:ℝ)^d/2
  rw [← hWheel]
  exact hh

end OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R1_H2_R1_H1_R1
