import OMAStatements.S_oeis_a031172

namespace OMA.R_oeis_a031172_R1

open Finset

/-- Prime translates in large dyadic intervals for the admissible six-offset and
five-offset subpatterns. -/
def H1 : Prop :=
  let first := ({18,20,26,30,32,36} : Finset ℕ)
  let second := ({0,2,6,8,12} : Finset ℕ)
  ∀ S ∈ ({first, second} : Finset (Finset ℕ)), (∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ h ∈ S, ¬ p ∣ a+h) →
  ∃ T : ℕ, ∀ t ≥ T, ∃ x : ℕ, 2^t ≤ x ∧ x < 2^(t+1) ∧ ∀ h ∈ S, (x+h).Prime

/-- On arbitrarily large blocks the signed nonconstant Haar contribution
loses at most a fixed fraction (K-1)/K of the product of the two masses. -/
def H2 : Prop :=
  let first := ({18,20,26,30,32,36} : Finset ℕ)
  let second := ({0,2,6,8,12} : Finset ℕ)
  let hits (S : Finset ℕ) (x : ℕ) : ℤ := if ∀ h ∈ S, (x+h).Prime then 1 else 0
  let mass (f : ℕ → ℤ) : ℕ → ℕ → ℤ := Nat.rec f
    (fun _ prev i => prev (2*i) + prev (2*i+1))
  let detail (f g : ℕ → ℤ) : ℕ → ℕ → ℤ := Nat.rec (fun _ => 0)
    (fun s prev i => 2*(prev (2*i)+prev (2*i+1)) +
      (mass f s (2*i)-mass f s (2*i+1))*(mass g s (2*i)-mass g s (2*i+1)))
  ∃ K : ℤ, 0 < K ∧ ∀ B : ℕ, ∃ t > B,
  -(K-1) * (mass (hits first) t 1 * mass (hits second) t 1) ≤
    K * detail (hits first) (hits second) t 1

lemma haar_identity (mass : (ℕ → ℤ) → ℕ → ℕ → ℤ)
    (mz : ∀ f i, mass f 0 i = f i)
    (ms : ∀ f t i, mass f (t+1) i = mass f t (2*i) + mass f t (2*i+1))
    (detail : (ℕ → ℤ) → (ℕ → ℤ) → ℕ → ℕ → ℤ)
    (dz : ∀ f g i, detail f g 0 i = 0)
    (ds : ∀ f g t i, detail f g (t+1) i = 2*(detail f g t (2*i)+detail f g t (2*i+1)) +
      (mass f t (2*i)-mass f t (2*i+1))*(mass g t (2*i)-mass g t (2*i+1)))
    (f g : ℕ → ℤ) (t i : ℕ) :
    (2:ℤ)^t * mass (fun j => f j * g j) t i =
    mass f t i * mass g t i + detail f g t i := by
  induction t generalizing i with
  | zero => simp [mz,dz]
  | succ t ih =>
    simp only [pow_succ, ms, ds]
    linear_combination 2*ih (2*i) + 2*ih (2*i+1)

lemma mass_pos (mass : (ℕ → ℤ) → ℕ → ℕ → ℤ)
    (mz : ∀ f i, mass f 0 i = f i)
    (ms : ∀ f t i, mass f (t+1) i = mass f t (2*i) + mass f t (2*i+1))
    {f : ℕ → ℤ} (nonneg : ∀ j, 0 ≤ f j) (t i : ℕ) :
    0 < mass f t i ↔ ∃ x : ℕ, i*2^t ≤ x ∧ x < (i+1)*2^t ∧ 0 < f x := by
  have basis (t i : ℕ) : 0 ≤ mass f t i := by
    induction t generalizing i with
    | zero => simpa [mz] using nonneg i
    | succ t ih => rw [ms]; exact add_nonneg (ih _) (ih _)
  induction t generalizing i with
  | zero =>
    simp only [mz,pow_zero,mul_one]
    constructor
    · intro h; exact ⟨i,le_rfl,by omega,h⟩
    · rintro ⟨x,lo,hi,h⟩
      rwa [show x=i by omega] at h
  | succ t ih =>
    have split : 0 < mass f (t+1) i ↔ 0 < mass f t (2*i) ∨ 0 < mass f t (2*i+1) := by
      rw [ms]
      have := basis t (2*i)
      have := basis t (2*i+1)
      omega
    apply split.trans
    apply (or_congr (ih (2*i)) (ih (2*i+1))).trans
    rw [pow_succ]
    constructor
    · rintro (⟨x,lo,hi,pos⟩ | ⟨x,lo,hi,pos⟩) <;>
        refine ⟨x,?_,?_,pos⟩ <;> nlinarith [Nat.zero_le (2^t)]
    · rintro ⟨x,lo,hi,pos⟩
      by_cases cut : x < (2*i+1)*2^t
      · left; exact ⟨x,by nlinarith,cut,pos⟩
      · right; exact ⟨x,by omega,by nlinarith,pos⟩

set_option maxRecDepth 8192 in
lemma admissible_shape :
  let shape := ({18,20,26,30,32,36} : Finset ℕ) ∪ ({0,2,6,8,12} : Finset ℕ)
  ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ h ∈ shape, ¬ p ∣ a+h := by
  dsimp only
  let shape := ({18,20,26,30,32,36} : Finset ℕ) ∪ ({0,2,6,8,12} : Finset ℕ)
  have small : ∀ p : Fin 38, (p:ℕ).Prime →
      ∃ a : Fin 38, ∀ h ∈ shape, ¬ (p:ℕ) ∣ a.val+h := by decide
  intro p hp
  by_cases h : p < 38
  · obtain ⟨a,ha⟩ := small ⟨p,h⟩ hp
    exact ⟨a,ha⟩
  · refine ⟨1,fun s hs div => ?_⟩
    have bound : ∀ i ∈ shape, i ≤ 36 := by decide
    have := Nat.le_of_dvd (by omega : 0 < 1+s) div
    specialize bound s hs
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Classification of all 210 starting residues. -/
lemma wheel_classification :
  let wheel (r : ℕ) := (range 37).filter fun h =>
    (r+h)%2 ≠ 0 ∧ (r+h)%3 ≠ 0 ∧ (r+h)%5 ≠ 0 ∧ (r+h)%7 ≠ 0
  ∀ r : Fin 210,
    (wheel r).card ≤ 10 ∨ wheel r = ({18,20,26,30,32,36} : Finset ℕ) ∪ ({0,2,6,8,12} : Finset ℕ) ∨ wheel r = ({0,4,6,10,16,18,24,28,30,34,36} : Finset ℕ) := by decide +kernel

lemma before_endpoint (x : ℕ) (large : 7 < x) :
    ((range 36).filter (fun h => (x+h).Prime)).card ≤ 10 := by
  let wheel (r : ℕ) := (range 37).filter fun h =>
    (r+h)%2 ≠ 0 ∧ (r+h)%3 ≠ 0 ∧ (r+h)%5 ≠ 0 ∧ (r+h)%7 ≠ 0
  let r : Fin 210 := ⟨x%210,Nat.mod_lt _ (by decide)⟩
  have sub : (range 36).filter (fun h => (x+h).Prime) ⊆ (wheel r).erase 36 := by
    intro h hh
    obtain ⟨bound,prime⟩ := mem_filter.mp hh
    have hlt := mem_range.mp bound
    have good {p : ℕ} (hp : 2 ≤ p) (hs : p ≤ 7) (hd : p ∣ 210) : (r.val+h)%p ≠ 0 := by
      intro bad
      have eq : (r.val+h)%p = (x+h)%p := ((Nat.mod_modEq x 210).of_dvd hd).add_right h
      have divides := Nat.dvd_of_mod_eq_zero (eq ▸ bad)
      rcases prime.eq_one_or_self_of_dvd p divides with e | e <;> omega
    exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_range.mpr (by omega),
      good (by decide) (by decide) (by decide),good (by decide) (by decide) (by decide),
      good (by decide) (by decide) (by decide),good (by decide) (by decide) (by decide)⟩⟩
  apply (card_le_card sub).trans
  rcases wheel_classification r with small | a | b
  · exact (card_le_card (erase_subset _ _)).trans small
  · change wheel r = _ at a
    rw [a]; decide
  · change wheel r = _ at b
    rw [b]; decide

/-- Unconditional lower bound on the diameter after the small-prime exceptions. -/
lemma diameter_lower (n : ℕ) (large : 7 < Nat.nth Nat.Prime n) :
    36 ≤ Nat.nth Nat.Prime (n+10) - Nat.nth Nat.Prime n := by
  let x := Nat.nth Nat.Prime n
  have cx : Nat.count Nat.Prime x = n := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  have upper : Nat.count Nat.Prime (x+36) ≤ n+10 := by
    rw [Nat.count_add,cx,Nat.count_eq_card_filter_range]
    exact Nat.add_le_add_left (before_endpoint x large) n
  have bound : x+36 ≤ Nat.nth Nat.Prime (n+10) :=
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp upper
  change 36 ≤ Nat.nth Nat.Prime (n+10) - x
  omega

lemma ends {x : ℕ} (large : 7<x) (allPrime : ∀ h ∈ ({18,20,26,30,32,36} : Finset ℕ) ∪ ({0,2,6,8,12} : Finset ℕ), (x+h).Prime) :
    let n := Nat.count Nat.Prime x
    Nat.nth Nat.Prime n = x ∧ Nat.nth Nat.Prime (n+10) = x+36 := by
  let shape := ({18,20,26,30,32,36} : Finset ℕ) ∪ ({0,2,6,8,12} : Finset ℕ)
  change ∀ h ∈ shape, (x+h).Prime at allPrime
  have xprime : x.Prime := by simpa using allPrime 0 (by decide)
  have nth := Nat.nth_count xprime
  refine ⟨nth,?_⟩
  have lower := diameter_lower (Nat.count Nat.Prime x) (by rwa [nth])
  rw [nth] at lower
  have firstTen : shape.erase 36 ⊆ (range 36).filter (fun h => (x+h).Prime) := by
    intro h hh
    obtain ⟨ne,mem⟩ := mem_erase.mp hh
    have bound : ∀ h ∈ shape, h ≤ 36 := by decide
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne (bound _ mem) ne),allPrime _ mem⟩
  have low := card_le_card firstTen
  have size : (shape.erase 36).card = 10 := by decide
  have cx : Nat.count Nat.Prime x + 10 ≤ Nat.count Nat.Prime (x+36) := by
    rw [Nat.count_add,Nat.count_eq_card_filter_range (fun k => (x+k).Prime)]
    omega
  have hi := (Nat.nth_le_nth (p:=Nat.Prime) Nat.infinite_setOfPred_prime).mpr cx
  rw [Nat.nth_count (allPrime 36 (by decide))] at hi
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a031172.main := by
  classical
  let first := ({18,20,26,30,32,36} : Finset ℕ)
  let second := ({0,2,6,8,12} : Finset ℕ)
  let shape := first ∪ second
  let hits (S : Finset ℕ) (x : ℕ) : ℤ := if ∀ h ∈ S, (x+h).Prime then 1 else 0
  let mass (f : ℕ → ℤ) : ℕ → ℕ → ℤ := Nat.rec f
    (fun _ prev i => prev (2*i) + prev (2*i+1))
  let detail (f g : ℕ → ℤ) : ℕ → ℕ → ℤ := Nat.rec (fun _ => 0)
    (fun s prev i => 2*(prev (2*i)+prev (2*i+1)) +
      (mass f s (2*i)-mass f s (2*i+1))*(mass g s (2*i)-mass g s (2*i+1)))
  intro smaller corr
  obtain ⟨K,hK,correlation⟩ := corr
  change ∀ B : ℕ, ∃ t > B,
    -(K-1)*(mass (hits first) t 1 * mass (hits second) t 1) ≤ K*detail (hits first) (hits second) t 1 at correlation
  have admiss {S : Finset ℕ} (hs : S ⊆ shape) :
      ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ h ∈ S, ¬ p ∣ a+h := by
    intro p hp
    obtain ⟨a,ha⟩ := admissible_shape p hp
    exact ⟨a,fun h hh => ha h (hs hh)⟩
  obtain ⟨T,af⟩ := smaller first (by decide) (admiss (subset_union_left))
  obtain ⟨U,ag⟩ := smaller second (by decide) (admiss (subset_union_right))
  have nn (S : Finset ℕ) (j : ℕ) : 0 ≤ hits S j := by simp [hits]; split <;> omega
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨t,big,hc⟩ := correlation (T+U+Nat.nth Nat.Prime b+8)
  have positive (S : Finset ℕ)
      (h : ∃ x : ℕ, 2^t ≤ x ∧ x < 2^(t+1) ∧ ∀ j ∈ S, (x+j).Prime) :
      0 < mass (hits S) t 1 := by
    obtain ⟨x,l,u,p⟩ := h
    apply (mass_pos mass (fun _ _ => rfl) (fun _ _ _ => rfl) (nn S) _ _).mpr
    exact ⟨x,by simpa using l,by simpa [pow_succ, Nat.mul_comm] using u,by simp only [hits,if_pos p]; decide⟩
  have fg := mul_pos (positive first (af t (by omega))) (positive second (ag t (by omega)))
  have identity := haar_identity mass (fun _ _ => rfl) (fun _ _ _ => rfl) detail
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (hits first) (hits second) t 1
  have joint : 0 < mass (fun x => hits first x * hits second x) t 1 := by
    by_contra! no
    have neg := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℤ) ≤ 2^t) no
    have scaled := mul_nonpos_of_nonneg_of_nonpos hK.le neg
    rw [identity] at scaled
    nlinarith only [fg,hc,scaled]
  obtain ⟨x,lo,_,yes⟩ := (mass_pos mass (fun _ _ => rfl) (fun _ _ _ => rfl) (fun j => mul_nonneg (nn first j) (nn second j)) _ _).mp joint
  have both : (∀ h ∈ first, (x+h).Prime) ∧ (∀ h ∈ second, (x+h).Prime) := by
    by_cases a : ∀ h ∈ first, (x+h).Prime
    · refine ⟨a,?_⟩
      by_contra b
      simp only [hits,if_pos a,if_neg b,mul_zero] at yes
      omega
    · simp only [hits,if_neg a,zero_mul] at yes
      omega
  have lt := t.lt_two_pow_self
  simp only [one_mul] at lo
  have pair := ends (by omega : 7<x) (fun h hh =>
    (mem_union.mp hh).elim (both.1 h) (both.2 h))
  let n := Nat.count Nat.Prime x
  have bn : b<n := (Nat.nth_lt_nth (p:=Nat.Prime) Nat.infinite_setOfPred_prime).mp
    (by change Nat.nth Nat.Prime b < Nat.nth Nat.Prime (Nat.count Nat.Prime x); rw [pair.1]; omega)
  exact ⟨n,by change Nat.nth Nat.Prime (n+10)-Nat.nth Nat.Prime n = 36; rw [pair.2,pair.1]; omega,bn⟩

end OMA.R_oeis_a031172_R1
