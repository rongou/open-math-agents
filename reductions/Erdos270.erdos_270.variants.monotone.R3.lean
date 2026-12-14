import FormalConjectures.ErdosProblems.«270»

/-! Finite rational-prefix obstructions for the monotone Erdős 270 series.
The strict constant-height upper envelope is the plateau observation of
@jgabel27 (#633180); see also @perturbedmuffin (#870471) on rational decoding.
The common-denominator jump test uses binomial divisibility by lcm(1,...,k).
There is no assertion here that a rational candidate passes every depth. -/
namespace OMA.R_Erdos270_erdos_270_variants_monotone_R3
open Filter Erdos270

/-- A single rational example would put rational examples of denominators divisible
by every prescribed modulus in the cylinder with first height two. -/
def H1 : Prop := ∀ g : ℕ → ℕ, Monotone g → Tendsto g atTop atTop →
  ∀ y : ℚ, series g = y → ∀ M : ℕ, 0 < M →
    ∃ f : ℕ → ℕ, Monotone f ∧ Tendsto f atTop atTop ∧ f 1 = 2 ∧
      ∃ q : ℚ, series f = q ∧ M ∣ q.den

/-- Every rational example in that cylinder supplies strict rational brackets and
a binomial/lcm bound at positive jumps, with an explicit height cap. -/
def H2 : Prop := ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop → f 1 = 2 →
  ∀ q : ℚ, series f = q → ∀ n : ℕ, 1 ≤ n →
    let d (v k : ℕ) := (v+1).ascFactorial k
    let h := f n
    let old := f (n-1)
    let pre : ℚ := ∑ i ∈ Finset.range (n-1), (d (i+1) (f (i+1)):ℚ)⁻¹
    h ≤ (q.den+1)*n ∧ pre+(d n h:ℚ)⁻¹ < q ∧
      q < pre+(((h-1)*d n (h-1):ℕ):ℚ)⁻¹ ∧
      (1<n → old ≤ h ∧ (old<h →
        (h-1)*(n+old).choose old*(n+1+old)^(h-old-1) ≤
          q.den*(Finset.Icc 1 (n-1+old)).lcm id))

/-- Arithmetic exhaustion. For one modulus, every candidate rational has a finite
depth at which every bounded word fails a test. At fixed q and N all quantified
word entries and all tested coordinates range over finite types or finite sets. -/
def H3 : Prop := ∃ M : ℕ, 0 < M ∧ ∀ q : ℚ, M ∣ q.den →
  ∃ N : ℕ, 0 < N ∧ ¬ ∃ a : Fin (N+1) → Fin ((q.den+1)*N+1),
    let f (i : ℕ) := (a ⟨min i N,by omega⟩).val
    f 1 = 2 ∧ ∀ n ∈ Finset.Icc 1 N,
      let d (v k : ℕ) := (v+1).ascFactorial k
      let h := f n
      let old := f (n-1)
      let pre : ℚ := ∑ i ∈ Finset.range (n-1), (d (i+1) (f (i+1)):ℚ)⁻¹
      h ≤ (q.den+1)*n ∧ pre+(d n h:ℚ)⁻¹ < q ∧
        q < pre+(((h-1)*d n (h-1):ℕ):ℚ)⁻¹ ∧
        (1<n → old ≤ h ∧ (old<h →
          (h-1)*(n+old).choose old*(n+1+old)^(h-old-1) ≤
            q.den*(Finset.Icc 1 (n-1+old)).lcm id))

theorem main : H1 → H2 → H3 → type_of% @Erdos270.erdos_270.variants.monotone := by
  intro normalize necessary exhaust g gm gt
  rintro ⟨y,hy⟩
  obtain ⟨M,hM,kill⟩ := exhaust
  obtain ⟨f,fm,ft,first,q,hq,hd⟩ := normalize g gm gt y hy.symm M hM
  obtain ⟨N,hN,dead⟩ := kill q hd
  have tests := necessary f fm ft first q hq
  have cap := (tests N hN).1
  let a (i : Fin (N+1)) : Fin ((q.den+1)*N+1) :=
    ⟨f i.val, Nat.lt_succ_of_le ((fm (Nat.le_of_lt_succ i.isLt)).trans cap)⟩
  apply dead
  refine ⟨a,?_,?_⟩
  · simpa [a,min_eq_left (show 1 ≤ N by omega)] using first
  · intro n hn
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    have p : (∑ i ∈ Finset.range (n-1), (((i+1+1).ascFactorial (f (min (i+1) N))):ℚ)⁻¹) =
        ∑ i ∈ Finset.range (n-1), (((i+1+1).ascFactorial (f (i+1))):ℚ)⁻¹ := by
      refine Finset.sum_congr rfl fun i ii => ?_
      rw [min_eq_left (by have := Finset.mem_range.mp ii;omega : i+1 ≤ N)]
    simpa only [a,min_eq_left hi,min_eq_left (show n-1 ≤ N by omega),p] using tests n lo

end OMA.R_Erdos270_erdos_270_variants_monotone_R3

