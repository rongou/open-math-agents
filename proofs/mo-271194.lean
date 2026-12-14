import OMAStatements.S_mo_271194
import Mathlib

open scoped BigOperators LinearAlgebra.Projectivization
open OMA.S_mo_271194

private lemma isolate {ι : Type*} [Fintype ι] (a x : ι → ℂ) (y : ℂ)
    (h : ∀ k : ℕ, ∑ i, a i * x i ^ k = 0) :
    ∑ i ∈ Finset.univ.filter (fun i => x i = y), a i = 0 := by
  classical
  have aux (s : Finset ℂ) (b : ι → ℂ) (hb : ∀ k : ℕ, ∑ i, b i * x i ^ k = 0)
      (hs : ∀ i, x i ≠ y → b i ≠ 0 → x i ∈ s) :
      ∑ i ∈ Finset.univ.filter (fun i => x i = y), b i = 0 := by
    induction s using Finset.induction_on generalizing b with
    | empty =>
      rw [Finset.sum_filter]
      convert hb 0 using 1
      apply Finset.sum_congr rfl
      intro i hi
      by_cases e : x i = y
      · simp [e]
      · have : b i = 0 := by by_contra hh; simpa using hs i e hh
        simp [e, this]
    | @insert z s hz ih =>
      by_cases e : z = y
      · apply ih b hb
        intro i hi hh
        simpa [e, hi] using hs i hi hh
      have H := ih (fun i => b i * (x i - z)) (by
        intro k
        calc
          _ = (∑ i, b i * x i ^ (k+1)) - (∑ i, b i * x i ^ k) * z := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; rw [pow_succ]; ring
          _ = 0 := by rw [hb, hb]; ring) (by
            intro i hi hh
            have h1 : b i ≠ 0 := fun E => hh (by simp [E])
            have h2 : x i ≠ z := fun E => hh (by simp [E])
            simpa [h2] using hs i hi h1)
      have HH : (∑ i ∈ Finset.univ.filter (fun i => x i = y), b i) * (y-z) = 0 := by
        rw [Finset.sum_mul]; convert H using 1; apply Finset.sum_congr rfl; intro i hi; rw [(Finset.mem_filter.mp hi).2]
      exact (mul_eq_zero.mp HH).resolve_right (sub_ne_zero.mpr (Ne.symm e))
  exact aux (Finset.univ.image x) a h (by simp)

private lemma samepow {t : ℕ} (c r : Fin (t+1) → ℂ) (u v n : ℕ) (j : Fin (t+1))
    (h : ∀ k, recurrence c r (u+v*k) = 0) (hn : ∃ k, u+v*k=n)
    (H : ∀ A : Finset (Fin (t+1)), A.Nonempty → A ≠ Finset.univ → ∑ i ∈ A, c i*r i^n ≠ 0) :
    ∀ i, r i^v = r j^v := by
  obtain ⟨l,rfl⟩ := hn
  let A := Finset.univ.filter (fun i => r i ^ v = r j ^ v)
  have Z : ∑ i ∈ A, c i * r i^(u+v*l) = 0 := by
    apply isolate (fun i => c i * r i^(u+v*l)) (fun i => r i^v) (r j^v)
    intro k
    simpa [recurrence, Nat.mul_add, pow_add, pow_mul, mul_assoc] using h (l+k)
  have E : A = Finset.univ := by by_contra e; exact H A ⟨j, by simp [A]⟩ e Z
  intro i
  exact (Finset.mem_filter.mp (show i ∈ A by rw [E]; simp)).2

theorem OMA.solution : type_of% @OMA.S_mo_271194.main := by
  classical
  intro t c r hc hr j hj s hs
  let f := fun k : ℕ => Projectivization.mk ℂ (fun i => r i ^ k) (fun h => (pow_ne_zero _ hj) (congrFun h j))
  by_cases periodic : ∃ v : ℕ, 0 < v ∧ ∀ i, r i^v = r j^v
  · obtain ⟨v,hv,he⟩ := periodic
    apply ((Finset.range v).finite_toSet.image f).subset
    rintro P ⟨n,d,hd,hdn,hz,hA,rfl⟩
    let k := n/d
    refine ⟨k%v, Finset.mem_range.mpr (Nat.mod_lt _ hv), ?_⟩
    symm
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨?_, ?_⟩
    · exact Units.mk0 ((r j^v)^(k/v)) (pow_ne_zero _ (pow_ne_zero _ hj))
    · ext i
      change (r j^v)^(k/v) * r i^(k%v) = r i^k
      rw [← he i, ← pow_mul, ← pow_add, Nat.add_comm, Nat.mod_add_div]
  · apply (s.finite_toSet.biUnion (fun p _ => (Finset.range (p.1+1)).finite_toSet.image f)).subset
    rintro P ⟨n,d,hd,hdn,hz,hA,rfl⟩
    have hn : n ∈ {m | recurrence c r m = 0} := hz
    rw [hs] at hn
    obtain ⟨p,hp,⟨l,hl⟩⟩ := Set.mem_iUnion₂.mp hn
    have Z (k : ℕ) : recurrence c r (p.1+p.2*k) = 0 := by
      change p.1+p.2*k ∈ {m | recurrence c r m = 0}; rw [hs]; exact Set.mem_iUnion₂.mpr ⟨p,hp,k,rfl⟩
    have e : p.2 = 0 := by
      by_contra hh
      apply periodic
      refine ⟨p.2,Nat.pos_of_ne_zero hh,samepow c r _ _ n j Z ⟨l,hl⟩ ?_⟩
      simpa [← pow_mul, Nat.div_mul_cancel hdn] using hA
    simp [e] at hl
    apply Set.mem_iUnion₂.mpr
    refine ⟨p,hp,n/d,?_,rfl⟩
    change n/d ∈ Finset.range (p.1+1)
    rw [Finset.mem_range, hl]; exact Nat.lt_succ_of_le (Nat.div_le_self _ _)
