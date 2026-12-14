import OMAStatements.S_mo_313547

/-
Crux. For every finite-dimensional real Hausdorff second-countable smooth manifold M
without boundary, every finite family X₁,…,Xᵣ of smooth derivations whose evaluations
span the tangent space at every point, every n : ℕ, and every real-linear endomorphism
D of A = C∞(M, ℝ) satisfying operatorOrderLE (n + 1) D, there are smooth functions
a_w ∈ A indexed by all words w of length n + 1 in {1,…,r} such that
operatorOrderLE n (D − ∑_w a_w X_{w₁} ⋯ X_{wₙ₊₁}).
Here a_w acts by multiplication on the left. The symbol is recovered by taking n + 1
commutators with multiplications and applying to 1. Exact rational tests reconstructed
multilinear tensors on the sphere using its three rotation fields in degrees 1 through 4.
-/

open scoped Manifold ContDiff Derivation
open OMA.S_mo_313547

namespace OMA.Mo313547

noncomputable section

section Order

variable {A : Type*} [CommRing A] [Algebra ℝ A]

private def comm (D : Module.End ℝ A) (f : A) : Module.End ℝ A :=
  D * Algebra.lmul ℝ A f - Algebra.lmul ℝ A f * D

private theorem order_zero_iff (D : Module.End ℝ A) :
    operatorOrderLE 0 D ↔ ∀ f, comm D f = 0 := by
  simp [operatorOrderLE, comm, Commute, SemiconjBy, sub_eq_zero]

private theorem order_succ_iff (n : ℕ) (D : Module.End ℝ A) :
    operatorOrderLE (n + 1) D ↔ ∀ f, operatorOrderLE n (comm D f) := Iff.rfl

private theorem order_zero_map (n : ℕ) : operatorOrderLE n (0 : Module.End ℝ A) := by
  induction n with
  | zero => exact (order_zero_iff _).2 (by simp [comm])
  | succ n ih => exact (order_succ_iff _ _).2 (by simpa [comm] using ih)

private theorem order_weaken {n : ℕ} {D : Module.End ℝ A} (h : operatorOrderLE n D) :
    operatorOrderLE (n + 1) D := by
  induction n generalizing D with
  | zero =>
    apply (order_succ_iff _ _).2
    intro f
    rw [(order_zero_iff _).1 h f]
    exact order_zero_map 0
  | succ n ih =>
    exact (order_succ_iff _ _).2 fun f => ih ((order_succ_iff _ _).1 h f)

private theorem order_mono {n m : ℕ} {D : Module.End ℝ A}
    (h : operatorOrderLE n D) (hn : n ≤ m) : operatorOrderLE m D := by
  induction hn with
  | refl => exact h
  | step _ ih => exact order_weaken ih

private theorem comm_add (D P : Module.End ℝ A) (f : A) :
    comm (D + P) f = comm D f + comm P f := by
  simp only [comm, add_mul, mul_add]
  abel

private theorem comm_sub (D P : Module.End ℝ A) (f : A) :
    comm (D - P) f = comm D f - comm P f := by
  simp only [comm, sub_mul, mul_sub]
  abel

private theorem comm_mul (D P : Module.End ℝ A) (f : A) :
    comm (D * P) f = D * comm P f + comm D f * P := by
  simp only [comm, mul_sub, sub_mul, mul_assoc]
  abel

private theorem order_add {n : ℕ} {D P : Module.End ℝ A}
    (hD : operatorOrderLE n D) (hP : operatorOrderLE n P) :
    operatorOrderLE n (D + P) := by
  induction n generalizing D P with
  | zero =>
    exact (order_zero_iff _).2 fun f => by
      rw [comm_add, (order_zero_iff _).1 hD f, (order_zero_iff _).1 hP f, add_zero]
  | succ n ih =>
    exact (order_succ_iff _ _).2 fun f => by
      rw [comm_add]
      exact ih ((order_succ_iff _ _).1 hD f) ((order_succ_iff _ _).1 hP f)

private theorem order_sub {n : ℕ} {D P : Module.End ℝ A}
    (hD : operatorOrderLE n D) (hP : operatorOrderLE n P) :
    operatorOrderLE n (D - P) := by
  induction n generalizing D P with
  | zero =>
    exact (order_zero_iff _).2 fun f => by
      rw [comm_sub, (order_zero_iff _).1 hD f, (order_zero_iff _).1 hP f, sub_zero]
  | succ n ih =>
    exact (order_succ_iff _ _).2 fun f => by
      rw [comm_sub]
      exact ih ((order_succ_iff _ _).1 hD f) ((order_succ_iff _ _).1 hP f)

private theorem order_mul {m n : ℕ} {D P : Module.End ℝ A}
    (hD : operatorOrderLE m D) (hP : operatorOrderLE n P) :
    operatorOrderLE (m + n) (D * P) := by
  match m, n with
  | 0, 0 =>
    exact (order_zero_iff _).2 fun f => by
      rw [comm_mul, (order_zero_iff _).1 hD f, (order_zero_iff _).1 hP f,
        mul_zero, zero_mul, add_zero]
  | 0, n + 1 =>
    exact (order_succ_iff _ _).2 fun f => by
      rw [comm_mul, (order_zero_iff _).1 hD f, zero_mul, add_zero]
      exact order_mul hD ((order_succ_iff _ _).1 hP f)
  | m + 1, 0 =>
    exact (order_succ_iff _ _).2 fun f => by
      rw [comm_mul, (order_zero_iff _).1 hP f, mul_zero, zero_add]
      exact order_mul ((order_succ_iff _ _).1 hD f) hP
  | m + 1, n + 1 =>
    apply (order_succ_iff (m + 1 + n) _).2
    intro f
    rw [comm_mul]
    apply order_add
    · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        order_mul hD ((order_succ_iff _ _).1 hP f)
    · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        order_mul ((order_succ_iff _ _).1 hD f) hP
termination_by m + n

private theorem order_lmul (a : A) : operatorOrderLE 0 (Algebra.lmul ℝ A a) :=
  fun f => (Commute.all a f).map (Algebra.lmul ℝ A)

private theorem order_derivation (D : Derivation ℝ A A) :
    operatorOrderLE 1 D.toLinearMap := by
  refine (order_succ_iff _ _).2 fun f => ?_
  suffices comm D.toLinearMap f = Algebra.lmul ℝ A (D f) by
    rw [this]
    exact order_lmul _
  ext g
  change D (f * g) - f * D g = D f * g
  rw [D.leibniz]
  change f * D g + g * D f - f * D g = D f * g
  rw [add_sub_cancel_left, mul_comm]

private def finiteOrder (A : Type*) [CommRing A] [Algebra ℝ A] :
    Subalgebra ℝ (Module.End ℝ A) where
  carrier := {D | ∃ n, operatorOrderLE n D}
  mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, order_mul hm hn⟩
  add_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ =>
    ⟨max m n, order_add (order_mono hm (le_max_left _ _)) (order_mono hn (le_max_right _ _))⟩
  algebraMap_mem' := fun r => ⟨0, fun f => Algebra.commutes r (Algebra.lmul ℝ A f)⟩

private theorem order_zero_mul {D : Module.End ℝ A} (hD : operatorOrderLE 0 D) :
    D = Algebra.lmul ℝ A (D 1) := by
  ext f
  have h := LinearMap.congr_fun ((hD f).eq) 1
  change D (f * 1) = f * D 1 at h
  change D f = D 1 * f
  simpa [mul_comm] using h

private theorem order_descends {B : Type*} [CommRing B] [Algebra ℝ B]
    {p : A →ₗ[ℝ] B} (hp : Function.Injective p)
    (hp_mul : ∀ f g, p (f * g) = p f * p g) {n : ℕ}
    {P : Module.End ℝ B} {D : Module.End ℝ A}
    (hP : operatorOrderLE n P) (hD : ∀ f, P (p f) = p (D f)) :
    operatorOrderLE n D := by
  have hcomm (P : Module.End ℝ B) (D : Module.End ℝ A)
      (hD : ∀ f, P (p f) = p (D f)) (f g : A) :
      comm P (p f) (p g) = p (comm D f g) := by
    change P (p f * p g) - p f * P (p g) = p (D (f * g) - f * D g)
    rw [← hp_mul, hD, hD, ← hp_mul, map_sub]
  induction n generalizing P D with
  | zero =>
    refine (order_zero_iff _).2 fun f => ?_
    ext g
    apply hp
    rw [← hcomm P D hD, (order_zero_iff _).1 hP]
    simp
  | succ n ih =>
    exact (order_succ_iff _ _).2 fun f => ih ((order_succ_iff _ _).1 hP (p f)) (hcomm P D hD f)

private def iterComm : Module.End ℝ A → List A → Module.End ℝ A
  | D, [] => D
  | D, f :: fs => iterComm (comm D f) fs

private theorem comm_swap (D : Module.End ℝ A) (f g : A) :
    comm (comm D f) g = comm (comm D g) f := by
  have h : Algebra.lmul ℝ A f * Algebra.lmul ℝ A g =
      Algebra.lmul ℝ A g * Algebra.lmul ℝ A f := (order_lmul f g).eq
  simp only [comm, sub_mul, mul_sub, mul_assoc]
  have h' := congrArg (fun a => a * D) h
  simp only [mul_assoc] at h'
  rw [← h, ← h']
  abel

private theorem iterComm_perm (D : Module.End ℝ A) {fs gs : List A} (h : fs.Perm gs) :
    iterComm D fs = iterComm D gs := by
  induction h generalizing D with
  | nil => rfl
  | cons f _ ih => exact ih _
  | swap => simp only [iterComm, comm_swap D]
  | trans _ _ ih₁ ih₂ => exact (ih₁ D).trans (ih₂ D)

private theorem iterComm_add (D P : Module.End ℝ A) (fs : List A) :
    iterComm (D + P) fs = iterComm D fs + iterComm P fs := by
  induction fs generalizing D P with
  | nil => rfl
  | cons f fs ih => simpa only [iterComm, comm_add] using ih (comm D f) (comm P f)

private theorem iterComm_sub (D P : Module.End ℝ A) (fs : List A) :
    iterComm (D - P) fs = iterComm D fs - iterComm P fs := by
  induction fs generalizing D P with
  | nil => rfl
  | cons f fs ih => simpa only [iterComm, comm_sub] using ih (comm D f) (comm P f)

private theorem iterComm_smul (r : ℝ) (D : Module.End ℝ A) (fs : List A) :
    iterComm (r • D) fs = r • iterComm D fs := by
  induction fs generalizing D with
  | nil => rfl
  | cons f fs ih =>
    have h : comm (r • D) f = r • comm D f := by
      simp only [comm, smul_mul_assoc, mul_smul_comm, smul_sub]
    simpa only [iterComm, h] using ih (comm D f)

private theorem iterComm_left (a : A) (D : Module.End ℝ A) (fs : List A) :
    iterComm (Algebra.lmul ℝ A a * D) fs = Algebra.lmul ℝ A a * iterComm D fs := by
  induction fs generalizing D with
  | nil => rfl
  | cons f fs ih =>
    simp only [iterComm, comm_mul, (order_zero_iff _).1 (order_lmul a), zero_mul, add_zero, ih]

private theorem iterComm_right (a : A) (D : Module.End ℝ A) (fs : List A) :
    iterComm (D * Algebra.lmul ℝ A a) fs = iterComm D fs * Algebra.lmul ℝ A a := by
  induction fs generalizing D with
  | nil => rfl
  | cons f fs ih =>
    simp only [iterComm, comm_mul, (order_zero_iff _).1 (order_lmul a), mul_zero, zero_add, ih]

private theorem iterComm_top {D : Module.End ℝ A} {fs : List A}
    (h : operatorOrderLE fs.length D) :
    operatorOrderLE 0 (iterComm D fs) := by
  induction fs generalizing D with
  | nil => exact h
  | cons f fs ih => exact ih ((order_succ_iff _ _).1 h f)

private theorem iterComm_zero_iff (n : ℕ) (D : Module.End ℝ A) :
    operatorOrderLE n D ↔ ∀ fs : List A, fs.length = n + 1 → iterComm D fs = 0 := by
  induction n generalizing D with
  | zero =>
    refine (order_zero_iff D).trans ⟨?_, ?_⟩
    · intro h fs hn
      obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hn
      exact h f
    · exact fun h f => h [f] rfl
  | succ n ih =>
    refine (order_succ_iff n D).trans ⟨?_, ?_⟩
    · intro h fs hn
      cases fs with
      | nil => simp at hn
      | cons f fs =>
        exact (ih _).1 (h f) fs (Nat.succ.inj hn)
    · exact fun h f => (ih _).2 (fun fs hfs => h (f :: fs) (congrArg Nat.succ hfs))

private def symbol (D : Module.End ℝ A) (fs : List A) : A := iterComm D fs 1

private theorem order_of_symbol_zero {n : ℕ} {D : Module.End ℝ A}
    (h : operatorOrderLE (n + 1) D) (hs : ∀ fs : List A, fs.length = n + 1 → symbol D fs = 0) :
    operatorOrderLE n D := by
  apply (iterComm_zero_iff _ _).2
  intro fs hfs
  have h' := iterComm_top (fs := fs) (hfs ▸ h : operatorOrderLE fs.length D)
  rw [order_zero_mul h']
  rw [show iterComm D fs 1 = 0 from hs fs hfs, map_zero]

private def symbolHead (D : Module.End ℝ A) (fs : List A) : A →ₗ[ℝ] A where
  toFun f := symbol D (f :: fs)
  map_add' f g := by
    have h : comm D (f + g) = comm D f + comm D g := by
      simp only [comm, map_add, mul_add, add_mul]
      abel
    simp only [symbol, iterComm, h, iterComm_add, LinearMap.add_apply]
  map_smul' r f := by
    have h : comm D (r • f) = r • comm D f := by
      simp only [comm, map_smul, mul_smul_comm, smul_mul_assoc, smul_sub]
    simp only [symbol, iterComm, h, iterComm_smul, LinearMap.smul_apply, RingHom.id_apply]

private theorem symbolHead_leibniz (D : Module.End ℝ A) (fs : List A)
    (hD : operatorOrderLE (fs.length + 1) D) (f g : A) :
    symbolHead D fs (f * g) = f * symbolHead D fs g + g * symbolHead D fs f := by
  have h : comm D (f * g) =
      Algebra.lmul ℝ A f * comm D g + comm D f * Algebra.lmul ℝ A g := by
    simp only [comm, map_mul, mul_sub, sub_mul, mul_assoc]
    abel
  change iterComm (comm D (f*g)) fs 1 =
    f * iterComm (comm D g) fs 1 + g * iterComm (comm D f) fs 1
  rw [h, iterComm_add, iterComm_left, iterComm_right]
  change f * iterComm (comm D g) fs 1 + iterComm (comm D f) fs (g * 1) = _
  rw [mul_one, order_zero_mul (iterComm_top ((order_succ_iff _ _).1 hD f))]
  simp [mul_comm]

private def deleteOne : List A → List (A × List A)
  | [] => []
  | f :: fs => (f, fs) :: (deleteOne fs).map (fun (g, gs) => (g, f :: gs))

private theorem comm_derivation (D : Derivation ℝ A A) (f : A) :
    comm D.toLinearMap f = Algebra.lmul ℝ A (D f) := by
  ext g
  change D (f * g) - f * D g = D f * g
  rw [D.leibniz]
  change f * D g + g * D f - f * D g = D f * g
  rw [add_sub_cancel_left, mul_comm]

private theorem iterComm_derivation_mul (X : Derivation ℝ A A) (P : Module.End ℝ A)
    (fs : List A) :
    iterComm (X.toLinearMap * P) fs =
      X.toLinearMap * iterComm P fs +
        ((deleteOne fs).map (fun (f, gs) => Algebra.lmul ℝ A (X f) * iterComm P gs)).sum := by
  induction fs generalizing P with
  | nil => simp [iterComm, deleteOne]
  | cons f fs ih =>
    simp only [iterComm, comm_mul, comm_derivation, iterComm_add, ih, iterComm_left,
      deleteOne, List.map_cons, List.sum_cons, List.map_map]
    rw [add_right_comm, add_assoc]
    rfl

private theorem deleteOne_length (fs : List A) : (deleteOne fs).length = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [deleteOne, ih]

private theorem deleteOne_perm {fs : List A} {p : A × List A} (hp : p ∈ deleteOne fs) :
    (p.1 :: p.2).Perm fs := by
  induction fs generalizing p with
  | nil => simp [deleteOne] at hp
  | cons f fs ih =>
    simp only [deleteOne, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · exact List.Perm.refl _
    · exact (List.Perm.swap f q.1 q.2).trans ((ih hq).cons f)

private def orderedInputs : ℕ → List A → List (List A)
  | 0, _ => [[]]
  | n + 1, fs => (deleteOne fs).flatMap (fun p => (orderedInputs n p.2).map (List.cons p.1))

private theorem orderedInputs_perm {n : ℕ} {fs gs : List A} (hfs : fs.length = n)
    (hg : gs ∈ orderedInputs n fs) : gs.Perm fs := by
  induction n generalizing fs gs with
  | zero =>
    have h : fs = [] := List.length_eq_zero_iff.mp hfs
    simpa [orderedInputs, h] using hg
  | succ n ih =>
    simp only [orderedInputs, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨p, hp, gs, hg, rfl⟩ := hg
    have hh := deleteOne_perm hp
    exact ((ih (Nat.succ.inj (hh.length_eq.trans hfs)) hg).cons p.1).trans hh

private theorem list_length_flatMap_const {B C : Type*} (ls : List B) (f : B → List C) (k : ℕ)
    (h : ∀ b ∈ ls, (f b).length = k) : (ls.flatMap f).length = ls.length * k := by
  induction ls with
  | nil => simp
  | cons b ls ih =>
    simp [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), h b (by simp), Nat.succ_mul, add_comm]

private theorem orderedInputs_length {n : ℕ} {fs : List A} (hfs : fs.length = n) :
    (orderedInputs n fs).length = n.factorial := by
  induction n generalizing fs with
  | zero => rfl
  | succ n ih =>
    rw [orderedInputs, list_length_flatMap_const _ _ n.factorial,
      deleteOne_length, hfs, Nat.factorial_succ]
    intro p hp
    rw [List.length_map, ih (Nat.succ.inj ((deleteOne_perm hp).length_eq.trans hfs))]

private theorem sum_map_flatMap {B C R : Type*} [AddMonoid R]
    (ls : List B) (f : B → List C) (g : C → R) :
    ((ls.flatMap f).map g).sum = (ls.map (fun b => ((f b).map g).sum)).sum := by
  induction ls with
  | nil => rfl
  | cons b ls ih => simp [ih]

private theorem list_sum_eq {B R : Type*} [AddMonoid R] {ls : List B} {f g : B → R}
    (h : ∀ b ∈ ls, f b = g b) : (ls.map f).sum = (ls.map g).sum :=
  congrArg List.sum (List.map_congr_left h)

private theorem list_sum_mul {B R : Type*} [Semiring R] (r : R) (ls : List B) (f : B → R) :
    r * (ls.map f).sum = (ls.map (fun b => r * f b)).sum := by
  induction ls with
  | nil => simp
  | cons b ls ih => simp [mul_add, ih]

private theorem list_sum_finset {B I R : Type*} [Fintype I] [AddCommMonoid R]
    (ls : List B) (f : I → B → R) :
    ∑ i, (ls.map (f i)).sum = (ls.map (fun b => ∑ i, f i b)).sum := by
  induction ls with
  | nil => simp
  | cons b ls ih => simp [Finset.sum_add_distrib, ih]

variable {ι : Type*} (X : ι → Derivation ℝ A A)

private def wordOperator : {n : ℕ} → (Fin n → ι) → Module.End ℝ A
  | 0, _ => 1
  | _ + 1, w => (X (w 0)).toLinearMap * wordOperator (fun i => w i.succ)

private def wordValue : {n : ℕ} → (Fin n → ι) → List A → A
  | 0, _, _ => 1
  | _ + 1, _, [] => 0
  | _ + 1, w, f :: fs => X (w 0) f * wordValue (fun i => w i.succ) fs

private theorem wordOperator_order {n : ℕ} (w : Fin n → ι) :
    operatorOrderLE n (wordOperator X w) := by
  induction n with
  | zero => exact (order_zero_iff _).2 (by simp [wordOperator, comm])
  | succ n ih =>
    simpa only [wordOperator, Nat.add_comm 1 n] using
      order_mul (order_derivation (X (w 0))) (ih (fun i => w i.succ))

private theorem wordOperator_symbol {n : ℕ} (w : Fin n → ι) {fs : List A} (hfs : fs.length = n) :
    symbol (wordOperator X w) fs = ((orderedInputs n fs).map (wordValue X w)).sum := by
  induction n generalizing fs with
  | zero =>
    have h : fs = [] := List.length_eq_zero_iff.mp hfs
    simp [h, wordOperator, symbol, iterComm, orderedInputs, wordValue]
  | succ n ih =>
    let Y := X (w 0)
    let P := wordOperator X (fun i => w i.succ)
    have hP : operatorOrderLE n P := wordOperator_order X _
    change iterComm (Y.toLinearMap * P) fs 1 = _
    rw [iterComm_derivation_mul, (iterComm_zero_iff _ _).1 hP fs hfs, mul_zero, zero_add,
      orderedInputs, sum_map_flatMap]
    let ev : Module.End ℝ A →ₗ[ℝ] A := LinearMap.applyₗ 1
    change ev ((List.map (fun p : A × List A => Algebra.lmul ℝ A (Y p.1) *
      iterComm P p.2) (deleteOne fs)).sum) = _
    rw [map_list_sum, List.map_map]
    apply list_sum_eq
    intro p hp
    have hlen : p.2.length = n := Nat.succ.inj ((deleteOne_perm hp).length_eq.trans hfs)
    change Y p.1 * symbol P p.2 =
      (((orderedInputs n p.2).map (List.cons p.1)).map (wordValue X w)).sum
    rw [ih (fun i => w i.succ) hlen, list_sum_mul, List.map_map]
    rfl

private theorem symbol_sum {B : Type*} (s : Finset B) (D : B → Module.End ℝ A) (fs : List A) :
    symbol (∑ j ∈ s, D j) fs = ∑ j ∈ s, symbol (D j) fs := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : iterComm (0 : Module.End ℝ A) fs = 0 := by
      induction fs with
      | nil => rfl
      | cons f fs ih => simp [iterComm, comm, ih]
    simp [symbol, h]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    simp [symbol, iterComm_add]

private theorem symbol_lmul (a : A) (D : Module.End ℝ A) (fs : List A) :
    symbol (Algebra.lmul ℝ A a * D) fs = a * symbol D fs := by
  simp only [symbol, iterComm_left]
  rfl

private theorem order_finset_sum {B : Type*} (s : Finset B) {n : ℕ} {D : B → Module.End ℝ A}
    (h : ∀ j ∈ s, operatorOrderLE n (D j)) : operatorOrderLE n (∑ j ∈ s, D j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (order_zero_map (A := A) n)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact order_add (h j (Finset.mem_insert_self _ _))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private theorem symbol_reconstruction [Fintype ι] {n : ℕ} {D : Module.End ℝ A}
    (hD : operatorOrderLE (n + 1) D) (c : (Fin (n + 1) → ι) → A)
    (hc : ∀ fs : List A, fs.length = n + 1 → symbol D fs = ∑ w, c w * wordValue X w fs) :
    operatorOrderLE n
      (D - (((n + 1).factorial : ℝ)⁻¹ : ℝ) •
        ∑ w, Algebra.lmul ℝ A (c w) * wordOperator X w) := by
  classical
  let T : Module.End ℝ A := ∑ w, Algebra.lmul ℝ A (c w) * wordOperator X w
  have hT : operatorOrderLE (n + 1) T := by
    apply order_finset_sum
    intro w hw
    simpa only [Nat.zero_add] using
      order_mul (order_lmul (c w)) (wordOperator_order X w)
  have hTs (fs : List A) (hfs : fs.length = n + 1) :
      symbol T fs = (n + 1).factorial • symbol D fs := by
    rw [show T = ∑ w, Algebra.lmul ℝ A (c w) * wordOperator X w from rfl, symbol_sum]
    simp_rw [symbol_lmul, wordOperator_symbol X _ hfs, list_sum_mul]
    rw [list_sum_finset]
    trans ((orderedInputs (n + 1) fs).map (fun _ => symbol D fs)).sum
    · apply list_sum_eq
      intro gs hg
      have hp := orderedInputs_perm hfs hg
      exact (hc gs (hp.length_eq.trans hfs)).symm.trans
        (congrArg (fun P : Module.End ℝ A => P 1) (iterComm_perm D hp))
    · rw [List.sum_eq_card_nsmul _ (symbol D fs) (fun _ h => (List.mem_map.mp h).choose_spec.2.symm), List.length_map, orderedInputs_length hfs]
  have hbase : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsm : operatorOrderLE (n + 1) (((n + 1).factorial : ℝ)⁻¹ • T) := by
    apply (iterComm_zero_iff _ _).2
    intro fs hfs
    rw [iterComm_smul, (iterComm_zero_iff _ _).1 hT fs hfs, smul_zero]
  apply order_of_symbol_zero (order_sub hD hsm)
  intro fs hfs
  change iterComm (D - ((n + 1).factorial : ℝ)⁻¹ • T) fs 1 = 0
  rw [iterComm_sub, iterComm_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  change symbol D fs - ((n + 1).factorial : ℝ)⁻¹ • symbol T fs = 0
  rw [hTs fs hfs, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hbase,
    one_smul, sub_self]

end Order

section Group

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

private theorem invariantAction_ι (X : LieAlgebraOfGroup (E := E) (G := G)) :
    invariantAction (UniversalEnvelopingAlgebra.ι ℝ X) = X.toDerivation.toLinearMap := by
  unfold invariantAction
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private theorem invariantAction_order (u : Enveloping (E := E) (G := G)) :
    invariantAction u ∈ finiteOrder (SmoothFunctions (E := E) (X := G)) := by
  let L := LieAlgebraOfGroup (E := E) (G := G)
  let q := UniversalEnvelopingAlgebra.mkAlgHom ℝ L
  obtain ⟨v, rfl⟩ := (RingCon.mkₐ_surjective (α := ℝ)
    (UniversalEnvelopingAlgebra.ringCon ℝ L) : Function.Surjective q) u
  let ρ := invariantAction.comp q
  change ρ v ∈ _
  induction v using TensorAlgebra.induction with
  | algebraMap r =>
    rw [ρ.commutes]
    exact (finiteOrder (SmoothFunctions (E := E) (X := G))).algebraMap_mem r
  | ι X =>
    change invariantAction (UniversalEnvelopingAlgebra.ι ℝ X) ∈ _
    rw [invariantAction_ι]
    exact ⟨1, order_derivation _⟩
  | mul a b ha hb =>
    rw [map_mul]
    exact (finiteOrder (SmoothFunctions (E := E) (X := G))).mul_mem ha hb
  | add a b ha hb =>
    rw [map_add]
    exact (finiteOrder (SmoothFunctions (E := E) (X := G))).add_mem ha hb

private theorem inversion_involutive :
    Function.Involutive (inversionPullback (E := E) (G := G)) := by
  intro f
  ext g
  change f g⁻¹⁻¹ = f g
  rw [inv_inv]

private theorem leftAction_order (u : Enveloping (E := E) (G := G)) :
    leftAction u ∈ finiteOrder (SmoothFunctions (E := E) (X := G)) := by
  obtain ⟨n, hn⟩ := invariantAction_order u
  exact ⟨n, order_descends inversion_involutive.injective (fun _ _ => rfl) hn
    (fun f => (inversion_involutive _).symm)⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Subgroup G) [ChartedSpace F (G ⧸ K)]

private theorem adjoin_le_finiteOrder
    (q : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, F), G ⧸ K⟯) (hq : Function.Surjective q) :
    Algebra.adjoin ℝ (generators K q) ≤ finiteOrder (SmoothFunctions (E := F) (X := G ⧸ K)) := by
  have hp : Function.Injective (pullback q) := by
    intro f g h
    ext x
    obtain ⟨y, rfl⟩ := hq x
    exact DFunLike.congr_fun h y
  have aux (D : Module.End ℝ (SmoothFunctions (E := F) (X := G ⧸ K))) (P : Module.End ℝ (SmoothFunctions (E := E) (X := G)))
      (h : P.comp (pullback q) = (pullback q).comp D) (hP : P ∈ finiteOrder (SmoothFunctions (E := E) (X := G))) :
      D ∈ finiteOrder (SmoothFunctions (E := F) (X := G ⧸ K)) := by
    obtain ⟨n, hn⟩ := hP
    exact ⟨n, order_descends hp (fun _ _ => rfl) hn (LinearMap.congr_fun h)⟩
  apply Algebra.adjoin_le
  rintro D ((hD | hD) | ⟨f, rfl⟩)
  · obtain ⟨P, ⟨u, rfl⟩, hP⟩ := hD
    exact aux D _ hP (leftAction_order u)
  · obtain ⟨P, ⟨u, _, rfl⟩, hP⟩ := hD
    exact aux D _ hP (invariantAction_order u)
  · exact ⟨0, order_lmul f⟩

end Group

open Set Function Filter Topology Manifold

open scoped Convolution
open MeasureTheory Metric

private theorem smoothIntervalIntegral {P V : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : P × ℝ → V} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p => ∫ t in (0 : ℝ)..1, g (p,t)) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let u : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (fun _ => 1)
  let v : P → ℝ → V := fun p t => b t • g (p, -t)
  have hu : LocallyIntegrable u volume :=
    (integrable_indicator_iff measurableSet_Ioc |>.mpr
      (integrableOn_const (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤))).locallyIntegrable
  have hv : ContDiff ℝ ∞ (Function.uncurry v) := by
    change ContDiff ℝ ∞ (fun q : P × ℝ => b q.2 • g (q.1, -q.2))
    exact (b.contDiff.comp contDiff_snd).smul (hg.comp (by fun_prop))
  let L : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  have h := contDiffOn_convolution_right_with_param (μ := volume) (f := u)
    (g := v) (s := univ) (k := closedBall 0 2) L isOpen_univ (isCompact_closedBall _ _)
    (fun p t _ ht => by
      change b t • g (p, -t) = 0
      rw [b.zero_of_le_dist (le_of_not_ge ht), zero_smul]) hu
    (hv.contDiffOn)
  have hc : ContDiff ℝ ∞ (fun p : P => (u ⋆[L, volume] v p) 0) :=
    (contDiffOn_univ.mp (by simpa only [univ_prod_univ] using h :
      ContDiffOn ℝ ∞ (fun q : P × ℝ => (u ⋆[L, volume] v q.1) q.2) univ)).comp
      (by fun_prop : ContDiff ℝ ∞ (fun p : P => (p, (0 : ℝ))))
  convert hc using 1
  ext p
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  unfold MeasureTheory.convolution
  congr 1
  funext t
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  · have hb : b (-t) = 1 := b.one_of_mem_closedBall (by
      change dist (-t) 0 ≤ 1
      simpa [Real.dist_eq, abs_of_nonneg (le_of_lt ht.1)] using ht.2)
    simp [u, v, L, ht, hb]
  · simp [u, L, ht]

private theorem modelFactorization {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (a : V) :
    ∃ B : V → (V →L[ℝ] ℝ), ContDiff ℝ ∞ B ∧
      (∀ z, f z - f a = B z (z - a)) ∧ B a = fderiv ℝ f a := by
  let A : V × ℝ → V →L[ℝ] ℝ := fun q => fderiv ℝ f (a + q.2 • (q.1 - a))
  have hA : ContDiff ℝ ∞ A := (hf.fderiv_right (by simp)).comp (by fun_prop)
  refine ⟨fun z => ∫ t in (0 : ℝ)..1, A (z,t), smoothIntervalIntegral hA, ?_, ?_⟩
  · intro z
    let path : ℝ → V := fun t => a + t • (z - a)
    have hp (t : ℝ) : HasDerivAt path (z - a) t := by
      simpa [path] using ((hasDerivAt_id t).smul_const (z - a)).const_add a
    have hd (t : ℝ) : HasDerivAt (f ∘ path) (A (z,t) (z-a)) t :=
      ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hp t)
    have hcont : Continuous (fun t : ℝ => A (z,t)) := hA.continuous.comp (by fun_prop)
    have hint := hcont.intervalIntegrable (μ := volume) 0 1
    change f z - f a = ContinuousLinearMap.apply ℝ ℝ (z-a) (∫ t in (0 : ℝ)..1, A (z,t))
    rw [← (ContinuousLinearMap.apply ℝ ℝ (z - a)).intervalIntegral_comp_comm hint]
    change f z - f a = ∫ t in (0 : ℝ)..1, A (z,t) (z-a)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (fun t _ => hd t)
      (((ContinuousLinearMap.apply ℝ ℝ (z-a)).continuous.comp hcont).intervalIntegrable _ _)
    simpa [path, Function.comp_def] using hftc.symm
  · simp [A]

section Germ

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace M] [T2Space M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ, V) ∞ M]

private theorem smoothGermExtension {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {x : M} {g : M → W} {U : Set M} (hU : IsOpen U) (hx : x ∈ U)
    (hg : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ g U) :
    ∃ g' : C^∞⟮𝓘(ℝ, V), M; 𝓘(ℝ, W), W⟯, (g' : M → W) =ᶠ[𝓝 x] g := by
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, V)) x).mem_iff.mp
    (hU.mem_nhds hx)
  have hm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ (fun y => b y • g y) := by
    refine contMDiff_of_tsupport fun y hy => ?_
    have hyU := hb (tsupport_smul_subset_left _ _ hy)
    exact b.contMDiffAt.smul ((hg y hyU).contMDiffAt (hU.mem_nhds hyU))
  refine ⟨⟨_, hm⟩, b.eventuallyEq_one.mono fun y hy => ?_⟩
  change b y • g y = g y
  rw [hy, Pi.one_apply, one_smul]

private theorem pointDerivation_germ (x : M)
    (d : PointDerivation 𝓘(ℝ, V) x)
    {f g : PointedContMDiffMap ℝ 𝓘(ℝ, V) M ∞ x} (hfg : (f : M → ℝ) =ᶠ[𝓝 x] g) :
    d f = d g := by
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, V)) x).mem_iff.mp hfg
  let lift : PointedContMDiffMap ℝ 𝓘(ℝ, V) M ∞ x := ⟨b, b.contMDiff⟩
  have hmul : lift * (f - g) = 0 := by
    apply DFunLike.ext
    intro y
    change b y * (f y - g y) = 0
    by_cases hy : y ∈ tsupport b
    · rw [hb hy, sub_self, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have h := d.leibniz lift (f - g)
  rw [hmul, map_zero, PointedContMDiffMap.smul_def, PointedContMDiffMap.smul_def] at h
  change 0 = b x * d (f - g) + (f x - g x) * d lift at h
  rw [b.eq_one, hfg.eq_of_nhds, sub_self, zero_mul, add_zero, one_mul, map_sub] at h
  exact sub_eq_zero.mp h.symm

private theorem pointDerivation_tangent (x : M) (d : PointDerivation 𝓘(ℝ, V) x) :
    ∃ v : TangentSpace 𝓘(ℝ, V) x,
      ∀ f : SmoothFunctions (E := V) (X := M), d f = mfderiv% f x v := by
  classical
  let b := Module.finBasis ℝ V
  let c := extChartAt 𝓘(ℝ, V) x
  let a := c x
  have hx : x ∈ (chartAt V x).source := mem_chart_source _ x
  have hx' : x ∈ c.source := mem_extChartAt_source x
  have ha : a ∈ c.target := c.map_source hx'
  have hcOpen : IsOpen c.target := by
    exact isOpen_extChartAt_target x
  have hcoords (i : Fin (Module.finrank ℝ V)) :
      ∃ k : SmoothFunctions (E := V) (X := M),
        (k : M → ℝ) =ᶠ[𝓝 x] (fun y => b.coord i (c y - a)) := by
    refine smoothGermExtension ((chartAt V x).open_source) hx ?_
    have h := ((b.coord i).toContinuousLinearMap.contDiff (n := ∞)).contMDiff
    exact h.comp_contMDiffOn (contMDiffOn_extChartAt.sub contMDiffOn_const)
  choose k hk using hcoords
  refine ⟨∑ i, d (k i) • b i, fun f => ?_⟩
  have hF : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ) ∞ (fun z => f (c.symm z)) c.target :=
    f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)
  obtain ⟨F, hF'⟩ := smoothGermExtension hcOpen ha hF
  have hloc : (fun y => F (c y)) =ᶠ[𝓝 x] f := by
    have hF'' := hF'.comp_tendsto
      (continuousAt_extChartAt (I := 𝓘(ℝ, V)) x).tendsto
    filter_upwards [hF'', (chartAt V x).open_source.mem_nhds hx] with y hy hy'
    exact hy.trans (congrArg f (c.left_inv (by simpa [c] using hy')))
  have hFd : fderiv ℝ F a = mfderiv% f x := by
    have hfder : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ) F a (fderiv ℝ F a) :=
      (F.contMDiff.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.hasMFDerivAt
    have hcder : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) c x (ContinuousLinearMap.id ℝ V) := by
      change HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) x) x _
      have h := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, V)) hx).hasMFDerivAt
      rw [mfderiv_extChartAt_self (I := 𝓘(ℝ, V)) (x := x)] at h
      exact h
    have h := ((hfder.comp x hcder).congr_of_eventuallyEq hloc.symm).mfderiv
    change mfderiv% f x = (fderiv ℝ F a).comp (ContinuousLinearMap.id ℝ V) at h
    rw [ContinuousLinearMap.comp_id] at h
    exact h.symm
  obtain ⟨B, hB, hfac, hBa⟩ := modelFactorization F.contMDiff.contDiff a
  have hl (i : Fin (Module.finrank ℝ V)) :
      ∃ l : SmoothFunctions (E := V) (X := M),
        (l : M → ℝ) =ᶠ[𝓝 x] (fun y => B (c y) (b i)) := by
    refine smoothGermExtension ((chartAt V x).open_source) hx ?_
    have h := ((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp hB).contMDiff
    exact h.comp_contMDiffOn contMDiffOn_extChartAt
  choose l hl using hl
  let f₀ : SmoothFunctions (E := V) (X := M) := algebraMap ℝ _ (F a)
  have hmain : ((f₀ + ∑ i, k i * l i : SmoothFunctions (E := V) (X := M)) : M → ℝ) =ᶠ[𝓝 x] f := by
    filter_upwards [hloc, Filter.eventually_all.2 hk, Filter.eventually_all.2 hl] with y hy hky hly
    have hsum : ∑ i, b.coord i (c y - a) * B (c y) (b i) = B (c y) (c y - a) := by
      conv_rhs => rw [← b.sum_repr (c y - a)]
      simp [Module.Basis.coord_apply, smul_eq_mul]
    let ev : SmoothFunctions (E := V) (X := M) →+* ℝ := ContMDiffMap.evalRingHom y
    change F a + ev (∑ i, k i * l i) = f y
    rw [map_sum]
    simp_rw [map_mul]
    change F a + ∑ i, k i y * l i y = f y
    simp only [hky, hly, hsum, ← hfac]
    linarith
  rw [← pointDerivation_germ x d hmain]
  let d' : SmoothFunctions (E := V) (X := M) →ₗ[ℝ] ℝ := d.toLinearMap
  change d' (f₀ + ∑ i, k i * l i) = (mfderiv% f x) (∑ i, d (k i) • b i)
  have hd0 : d' f₀ = 0 := d.map_algebraMap _
  rw [map_add, hd0, zero_add, map_sum]
  let df : V →L[ℝ] ℝ := mfderiv% f x
  change _ = df (∑ i, d (k i) • b i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := d.leibniz (k i) (l i)
  change d' (k i * l i) = k i x * d (l i) + l i x * d (k i) at h
  rw [h, map_smul]
  change _ = d (k i) * df (b i)
  change fderiv ℝ F a = df at hFd
  have hki : k i x = 0 := by simpa [a] using (hk i).eq_of_nhds
  rw [hki, zero_mul, zero_add, (hl i).eq_of_nhds, hBa, ← hFd]
  exact mul_comm _ _

private def tangentCovector (y : M) (f : SmoothFunctions (E := V) (X := M)) : V →L[ℝ] ℝ :=
  mfderiv% f y

private theorem smoothCoordinates (x : M) :
    ∃ k : Fin (Module.finrank ℝ V) → SmoothFunctions (E := V) (X := M),
      ∀ i, tangentCovector x (k i) = ((Module.finBasis ℝ V).coord i).toContinuousLinearMap := by
  let c := extChartAt 𝓘(ℝ, V) x
  have hx := mem_chart_source V x
  choose k hk using fun i : Fin (Module.finrank ℝ V) =>
    smoothGermExtension (x := x) (chartAt V x).open_source hx
      (((Module.finBasis ℝ V).coord i).toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt (I := 𝓘(ℝ, V)) (n := ∞)))
  refine ⟨k, fun i => ?_⟩
  let l : V →L[ℝ] ℝ := ((Module.finBasis ℝ V).coord i).toContinuousLinearMap
  have h := (l.hasFDerivAt (x := c x)).hasMFDerivAt.comp x
    (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, V)) hx).hasMFDerivAt
  rw [mfderiv_extChartAt_self (I := 𝓘(ℝ, V)) (x := x)] at h
  have hd := (h.congr_of_eventuallyEq (hk i)).mfderiv
  change tangentCovector x (k i) = l.comp (ContinuousLinearMap.id ℝ V) at hd
  exact hd.trans (ContinuousLinearMap.comp_id _)

private theorem pointDerivation_local_weights {ι : Type*} [Fintype ι]
    (X : ι → Derivation ℝ (SmoothFunctions (E := V) (X := M)) (SmoothFunctions (E := V) (X := M)))
    (spanX : ∀ y : M, ∃ e : (ι → ℝ) →ₗ[ℝ] V, Function.Surjective e ∧
      ∀ r f, tangentCovector y f (e r) = ∑ j, r j * X j f y) (x : M) :
    ∃ (k : Fin (Module.finrank ℝ V) → SmoothFunctions (E := V) (X := M))
      (U : Set M) (_ : U ∈ 𝓝 x) (w : ι → Fin (Module.finrank ℝ V) → M → ℝ),
        (∀ j i, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ) ∞ (w j i) U) ∧
        ∀ y ∈ U, ∀ (d : PointDerivation 𝓘(ℝ, V) y) (f : SmoothFunctions (E := V) (X := M)),
          d f = ∑ j, (∑ i, w j i y * d (k i)) * X j f y := by
  classical
  let J := Fin (Module.finrank ℝ V)
  let b := Module.finBasis ℝ V
  obtain ⟨k, hk⟩ := smoothCoordinates (V := V) x
  let C (y : M) : V →ₗ[ℝ] (J → ℝ) := LinearMap.pi (fun i => (tangentCovector y (k i)).toLinearMap)
  have hC : C x = b.equivFun.toLinearMap := by
    ext v i
    exact DFunLike.congr_fun (hk i) v
  choose e he heval using spanX
  let A := SmoothFunctions (E := V) (X := M)
  let T : Matrix J ι A := Matrix.of (fun i j => X j (k i))
  let ev (y : M) : A →+* ℝ := ContMDiffMap.evalRingHom y
  let T' (y : M) : Matrix J ι ℝ := T.map (ev y)
  have hT (y : M) : (T' y).mulVecLin = (C y).comp (e y) := by
    apply LinearMap.ext
    intro r
    funext i
    change (∑ j, X j (k i) y * r j) = tangentCovector y (k i) (e y r)
    rw [heval]
    simp_rw [mul_comm]
  have surjT : Function.Surjective ((T' x).mulVecLin) := by
    rw [hT, hC]
    exact b.equivFun.surjective.comp (he x)
  choose v hv using fun i : J => surjT (Pi.single i 1)
  let B : Matrix ι J ℝ := Matrix.of (fun j i => v i j)
  have hB : T' x * B = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.one_mulVec]
    exact hv i
  let S : Matrix J J A := T * B.map (algebraMap ℝ A)
  have hS (y : M) : S.map (ev y) = T' y * B := by
    dsimp only [S]
    rw [Matrix.map_mul (f := ev y)]
    congr 1
  let Δ : A := S.det
  have hΔ (y : M) : Δ y = (T' y * B).det := by
    change ev y S.det = _
    exact ((ev y).map_det S).trans (congrArg Matrix.det (hS y))
  have hΔx : Δ x = 1 := by rw [hΔ, hB, Matrix.det_one]
  let U := {y : M | Δ y ≠ 0}
  have hU : U ∈ 𝓝 x := by
    exact (isOpen_ne_fun Δ.contMDiff.continuous (continuous_const (y := (0 : ℝ)))).mem_nhds
      (show Δ x ≠ 0 by rw [hΔx]; exact one_ne_zero)
  let W : Matrix ι J A := B.map (algebraMap ℝ A) * S.adjugate
  let w : ι → J → M → ℝ := fun j i y => (Δ y)⁻¹ * W j i y
  have hW (y : M) (hy : y ∈ U) : T' y * Matrix.of (fun j i => w j i y) = 1 := by
    have h' : W.map (ev y) = B * (T' y * B).adjugate := by
      have hh : S.adjugate.map (ev y) = (S.map (ev y)).adjugate :=
        (ev y).map_adjugate S
      dsimp only [W]
      rw [Matrix.map_mul (f := ev y), hh, hS]
      congr 1
    have h'' : Matrix.of (fun j i => w j i y) = (Δ y)⁻¹ • (W.map (ev y)) := rfl
    rw [h'', h', Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_adjugate, ← hΔ, smul_smul,
      inv_mul_cancel₀ hy, one_smul]
  refine ⟨k, U, hU, w, ?_, ?_⟩
  · intro j i
    exact (Δ.contMDiff.contMDiffOn.inv₀ (fun _ hy => hy)).mul (W j i).contMDiff.contMDiffOn
  · intro y hy d f
    obtain ⟨z, hz⟩ := pointDerivation_tangent y d
    let R : Matrix ι J ℝ := Matrix.of (fun j i => w j i y)
    have hright (u : J → ℝ) : (C y) (e y (R.mulVec u)) = u := by
      rw [← LinearMap.comp_apply, ← hT]
      change (T' y).mulVec (R.mulVec u) = _
      rw [Matrix.mulVec_mulVec]
      exact (congrArg (fun A : Matrix J J ℝ => A.mulVec u) (hW y hy)).trans (Matrix.one_mulVec u)
    have hCy : Function.Injective (C y) := by
      have hh : Function.Surjective (C y) := fun u => ⟨_, hright u⟩
      have hh' : Function.Surjective (b.equivFun.symm.toLinearMap.comp (C y)) :=
        b.equivFun.symm.surjective.comp hh
      intro z₁ z₂ hz
      apply Module.End.injective_of_surjective ℝ V hh'
      exact congrArg b.equivFun.symm hz
    have heq : e y (R.mulVec (fun i => d (k i))) = z := by
      apply hCy
      rw [hright]
      funext i
      exact hz (k i)
    change d f = _
    have h' : d f = tangentCovector y f z := hz f
    rw [h', ← heq, heval]
    rfl

end Germ

private theorem sectionAt {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {q : M → N} {x : M} (hq : IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ q x) :
    ∃ s : N → M, s (q x) = x ∧ ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ s (q x) ∧
      (q ∘ s) =ᶠ[𝓝 (q x)] id := by
  let e := hq.domChart
  let c := hq.codChart
  let ee := e.extend 𝓘(ℝ, E)
  let ce := c.extend 𝓘(ℝ, F)
  let l := hq.equiv
  let j : F → E := fun z => l.symm (z, (l (ee x)).2)
  have hje : j (ce (q x)) = ee x := by
    have hh := hq.writtenInCharts (ee.map_source (by simpa [ee, e] using hq.mem_domChart_source))
    change ce (q (ee.symm (ee x))) = (l (ee x)).1 at hh
    rw [ee.left_inv (by simpa [ee, e] using hq.mem_domChart_source)] at hh
    simp [j, hh]
  have hce : ContinuousAt ce (q x) := c.continuousAt_extend hq.mem_codChart_source
  have hj : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ j := by
    rw [contMDiff_iff_contDiff]
    dsimp [j]
    fun_prop
  have ht : j (ce (q x)) ∈ ee.target := by
    rw [hje]
    exact ee.map_source (by simpa [ee, e] using hq.mem_domChart_source)
  have hh : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm (j (ce (q x))) :=
    contMDiffAt_symm_of_mem_maximalAtlas hq.domChart_mem_maximalAtlas
      (by simpa [ee, OpenPartialHomeomorph.extend_target'] using ht)
  have hs : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (ee.symm ∘ j ∘ ce) (q x) := by
    have h := hh.comp (q x) (hj.contMDiffAt.comp (q x)
      (c.contMDiffAt_extend hq.codChart_mem_maximalAtlas hq.mem_codChart_source))
    simpa only [ee, OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
      comp_id, comp_assoc] using h
  refine ⟨ee.symm ∘ j ∘ ce, ?_, hs, ?_⟩
  · exact (congrArg ee.symm hje).trans (ee.left_inv (by simpa [ee, e] using hq.mem_domChart_source))
  have hm : ∀ᶠ y in 𝓝 (q x), j (ce y) ∈ ee.target :=
    (hj.continuous.continuousAt.comp hce).eventually_mem (e.isOpen_extend_target.mem_nhds ht)
  filter_upwards [hm, c.open_source.mem_nhds hq.mem_codChart_source] with y hy hy'
  have hx' : ee.symm (j (ce y)) ∈ e.source := by
    simpa [ee] using ee.map_target hy
  have h := hq.writtenInCharts hy
  change ce (q (ee.symm (j (ce y)))) = (l (j (ce y))).1 at h
  apply ce.injOn
  · simpa [ce] using hq.source_subset_preimage_source hx'
  · simpa [ce] using hy'
  · simpa [j] using h

section Group

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
  [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

private theorem partialDerivSmooth (f : SmoothFunctions (E := E) (X := G)) (v : E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun g : G => mfderiv% (fun h : G => f (g*h)) (1 : G) v) := by
  intro g
  let a : G → G → ℝ := fun g h => f (g*h)
  have ha : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry a) (g, 1) :=
    (f.contMDiff.comp (contMDiff_mul 𝓘(ℝ, E) ∞)).contMDiffAt
  have hh := ContMDiffAt.mfderiv_apply (m := ∞) a (fun _ : G => (1 : G)) id (fun _ => v)
    (x₀ := g) ha contMDiffAt_const contMDiffAt_id contMDiffAt_const (by simp)
  apply hh.congr_of_eventuallyEq
  filter_upwards with y
  have he := inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ))
    (fun _ : G => (1 : G)) (fun y => a y 1)
    (fun y => mfderiv% (a y) (1 : G)) (x₀ := g) (x := y)
    (mem_chart_source E (1 : G)) (by simp [chartAt_self_eq])
  symm
  change (inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ) (fun _ : G => (1 : G)) (fun y => a y 1)
    (fun y => mfderiv% (a y) (1 : G)) g y) v = mfderiv% (a y) (1 : G) v
  rw [he]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compSL_apply,
    tangentBundleCore_coordChange_model_space, ContinuousLinearMap.id_apply]
  exact congrArg (fun u : E => (mfderiv% (a y) (1 : G)) u)
    ((tangentBundleCore 𝓘(ℝ, E) G).coordChange_self _ _ (mem_achart_source E (1 : G)) v)

private def vectorDerivative (v : E) (f : SmoothFunctions (E := E) (X := G)) :
    SmoothFunctions (E := E) (X := G) :=
  ⟨fun g => mfderiv% (fun h : G => f (g*h)) (1 : G) v, partialDerivSmooth f v⟩

private theorem leftPartialDifferentiable (f : SmoothFunctions (E := E) (X := G)) (g : G) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun h => f (g * h)) (1 : G) :=
  (f.contMDiff.comp contMDiff_mul_left).mdifferentiableAt (by simp)

private def leftDerivation (v : E) : LieAlgebraOfGroup (E := E) (G := G) where
  toDerivation := Derivation.mk'
    { toFun := vectorDerivative v
      map_add' := by
        intro f h
        ext g
        change mfderiv% ((fun z : G => f (g*z)) + (fun z : G => h (g*z))) (1 : G) v = _
        rw [mfderiv_add (leftPartialDifferentiable f g) (leftPartialDifferentiable h g)]
        rfl
      map_smul' := by
        intro r f
        ext g
        change mfderiv% (fun h : G => r * f (g*h)) (1 : G) v = _
        have hc : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ) (fun _ : G => r) (1 : G) 0 :=
          hasMFDerivAt_const _ _
        have hm := (hc.mul (leftPartialDifferentiable f g).hasMFDerivAt).mfderiv
        change mfderiv% (fun h : G => r * f (g*h)) (1 : G) = _ at hm
        rw [hm]
        let df : E →L[ℝ] ℝ := (mfderiv% fun h => f (g*h)) (1 : G)
        change ((r • df + f (g*1) • 0 : E →L[ℝ] ℝ) v) = r * df v
        simp [smul_eq_mul] }
    (by
      intro f h
      ext g
      change mfderiv% ((fun z : G => f (g*z)) * (fun z : G => h (g*z))) (1 : G) v = _
      rw [((leftPartialDifferentiable f g).hasMFDerivAt.mul
        (leftPartialDifferentiable h g).hasMFDerivAt).mfderiv]
      let df : E →L[ℝ] ℝ := (mfderiv% fun z => f (g*z)) (1 : G)
      let dh : E →L[ℝ] ℝ := (mfderiv% fun z => h (g*z)) (1 : G)
      change ((f (g*1) • dh + h (g*1) • df : E →L[ℝ] ℝ) v) =
        f g * dh v + h g * df v
      simp [smul_eq_mul])
  left_invariant'' := by
    intro g
    ext f
    change mfderiv% (fun h : G => f (g * (1 * h))) (1 : G) v =
      mfderiv% (fun h : G => f (g * h)) (1 : G) v
    have h : (fun h : G => f (g * (1 * h))) = (fun h : G => f (g * h)) := by
      simp only [one_mul]
    exact congrArg (fun a : G → ℝ => (mfderiv% a (1 : G)) v) h

end Group

private theorem smoothDescent {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {q : M → N} (hq : IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ q) (hs : Surjective q)
    (f : SmoothFunctions (E := E) (X := M)) {d : N → ℝ} (hd : d ∘ q = f) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ d := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨s, _, hsm, hsq⟩ := sectionAt (hq.isSubmersionAt x)
  apply (f.contMDiff.contMDiffAt.comp (q x) hsm).congr_of_eventuallyEq
  filter_upwards [hsq] with z hz
  change q (s z) = z at hz
  change d z = f (s z)
  rw [← congrFun hd (s z)]
  exact congrArg d hz.symm

private theorem submersion_deriv_surjective {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {q : M → N} (hq : IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ q) (x : M) :
    Surjective (mfderiv% q x) := by
  obtain ⟨s, hs, hsm, hsq⟩ := sectionAt (hq.isSubmersionAt x)
  have h := hsq.mfderiv_eq (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, F))
  have h' := mfderiv_comp (q x) (hq.contMDiff.mdifferentiableAt (by simp) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) q (s (q x))) (hsm.mdifferentiableAt (by simp))
  intro v
  refine ⟨(mfderiv% s (q x)) v, ?_⟩
  have hc : (mfderiv% q x : E →L[ℝ] F).comp (mfderiv% s (q x)) =
      ContinuousLinearMap.id ℝ F := by
    change (mfderiv% q x : E →L[ℝ] F).comp (mfderiv% s (q x)) = _
    have h'' : (mfderiv% (q ∘ s) (q x) : F →L[ℝ] F) =
        (mfderiv% q (s (q x)) : E →L[ℝ] F).comp (mfderiv% s (q x)) := h'
    rw [hs] at h''
    rw [← h'']
    exact h.trans (mfderiv_id (I := 𝓘(ℝ, F)))
  exact DFunLike.congr_fun hc v

section Quotient

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
  [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (K : Subgroup G) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F (G ⧸ K)]
  [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ K)]
  (hq : IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (QuotientGroup.mk : G → G ⧸ K))

private def smoothQuotient : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, F), G ⧸ K⟯ :=
  ⟨QuotientGroup.mk, hq.contMDiff⟩

private def quotientDerivative (v : E) :
    Module.End ℝ (SmoothFunctions (E := E) (X := G)) :=
  leftAction (UniversalEnvelopingAlgebra.ι ℝ (leftDerivation v))

private theorem quotientDerivative_apply (v : E) (f : SmoothFunctions (E := E) (X := G))
    (g : G) : quotientDerivative v f g = mfderiv% (fun h : G => f (h⁻¹ * g)) (1 : G) v := by
  unfold quotientDerivative leftAction invariantAction
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  change mfderiv% (fun h : G => f ((g⁻¹ * h)⁻¹)) (1 : G) v = _
  exact congrArg (fun a : G → ℝ => (mfderiv% a (1 : G)) v) (funext fun h => by rw [mul_inv_rev, inv_inv])

private theorem quotientDerivative_fiber (v : E) (f : SmoothFunctions (E := F) (X := G ⧸ K))
    {g g' : G} (he : (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk g') :
    quotientDerivative v (pullback (smoothQuotient K hq) f) g =
      quotientDerivative v (pullback (smoothQuotient K hq) f) g' := by
  have hk := QuotientGroup.eq.mp he
  have hg' : g' = g * (g⁻¹ * g') := by group
  conv_rhs => rw [hg']
  let k := g⁻¹ * g'
  change _ = quotientDerivative v (pullback (smoothQuotient K hq) f) (g * k)
  rw [quotientDerivative_apply, quotientDerivative_apply]
  apply congrArg (fun a : G → ℝ => (mfderiv% a (1 : G)) v)
  funext h
  apply congrArg f
  apply QuotientGroup.eq.mpr
  simpa [mul_assoc] using hk

private def quotientField (v : E) (f : SmoothFunctions (E := F) (X := G ⧸ K)) :
    SmoothFunctions (E := F) (X := G ⧸ K) := by
  let mk : G → G ⧸ K := QuotientGroup.mk
  have hs : Surjective mk := QuotientGroup.mk_surjective
  let a := quotientDerivative v (pullback (smoothQuotient K hq) f)
  refine ⟨a ∘ surjInv hs, smoothDescent hq hs a ?_⟩
  funext g
  exact quotientDerivative_fiber K hq v f (surjInv_eq hs (mk g))

private theorem quotientField_apply (v : E) (f : SmoothFunctions (E := F) (X := G ⧸ K)) (g : G) :
    quotientField K hq v f (QuotientGroup.mk g) =
      quotientDerivative v (pullback (smoothQuotient K hq) f) g :=
  quotientDerivative_fiber K hq v f (surjInv_eq QuotientGroup.mk_surjective (QuotientGroup.mk g))

private def quotientFieldEnd (v : E) :
    Module.End ℝ (SmoothFunctions (E := F) (X := G ⧸ K)) where
  toFun := quotientField K hq v
  map_add' f h := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change quotientField K hq v (f + h) (QuotientGroup.mk g) =
      quotientField K hq v f (QuotientGroup.mk g) + quotientField K hq v h (QuotientGroup.mk g)
    rw [quotientField_apply, quotientField_apply, quotientField_apply, map_add, map_add]
    rfl
  map_smul' r f := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change quotientField K hq v (r • f) (QuotientGroup.mk g) =
      r * quotientField K hq v f (QuotientGroup.mk g)
    rw [quotientField_apply, quotientField_apply, map_smul, map_smul]
    rfl

private theorem quotientField_mem (v : E) :
    quotientFieldEnd K hq v ∈ generators K (smoothQuotient K hq) := by
  apply Or.inl
  apply Or.inl
  refine ⟨quotientDerivative v, ⟨_, rfl⟩, ?_⟩
  ext f g
  exact (quotientField_apply K hq v f g).symm

end Quotient

section Spanning

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
  [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (K : Subgroup G) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F (G ⧸ K)]
  [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ K)]
  (hq : IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (QuotientGroup.mk : G → G ⧸ K))

private def orbitMap (g : G) (h : G) : G ⧸ K :=
  QuotientGroup.mk (h⁻¹ * g)

include hq in
private theorem orbitMap_smooth (g : G) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (orbitMap K g) :=
  hq.contMDiff.comp (contMDiff_mul_right.comp (contMDiff_inv _ _))

private theorem quotientField_chain (v : E) (f : SmoothFunctions (E := F) (X := G ⧸ K)) (g : G) :
    quotientField K hq v f (orbitMap K g 1) =
      (mfderiv% f (orbitMap K g 1)) ((mfderiv% (orbitMap K g) (1 : G)) v) := by
  have h : orbitMap K g 1 = QuotientGroup.mk g := by simp [orbitMap]
  conv_lhs => rw [h, quotientField_apply, quotientDerivative_apply]
  exact mfderiv_comp_apply _ (f.contMDiff.mdifferentiableAt (by simp))
    ((orbitMap_smooth K hq g).mdifferentiableAt (by simp)) v

private def quotientFieldDerivation (v : E) :
    Derivation ℝ (SmoothFunctions (E := F) (X := G ⧸ K)) (SmoothFunctions (E := F) (X := G ⧸ K)) :=
  Derivation.mk' (quotientFieldEnd K hq v) (by
    intro f h
    ext y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    have hg : orbitMap K g 1 = QuotientGroup.mk g := by simp [orbitMap]
    change quotientField K hq v (f*h) (QuotientGroup.mk g) =
      f (QuotientGroup.mk g) * quotientField K hq v h (QuotientGroup.mk g) +
        h (QuotientGroup.mk g) * quotientField K hq v f (QuotientGroup.mk g)
    rw [← hg, quotientField_chain, quotientField_chain, quotientField_chain]
    have hf := (f.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
      (x := orbitMap K g 1)
    have hh := (h.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
      (x := orbitMap K g 1)
    have hfh := (hf.mul hh).mfderiv
    change ((mfderiv% ((f : (G ⧸ K) → ℝ) * (h : (G ⧸ K) → ℝ)) (orbitMap K g 1)) :
      F →L[ℝ] ℝ) ((mfderiv% (orbitMap K g) (1 : G)) v) = _
    rw [hfh]
    rfl)

private theorem quotientFieldDerivation_mem (v : E) :
    (quotientFieldDerivation K hq v).toLinearMap ∈ generators K (smoothQuotient K hq) :=
  quotientField_mem K hq v

private theorem translatedInversion_surjective_deriv (g : G) :
    Surjective (mfderiv% (fun h : G => h⁻¹ * g) (1 : G)) := by
  let a : G → G := fun h => h⁻¹ * g
  let b : G → G := fun h => g * h⁻¹
  have hab : a ∘ b = id := by
    funext h
    simp [a, b, mul_inv_rev, mul_assoc]
  have hb : b g = 1 := by simp [b]
  have ha' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) a (b g) :=
    (contMDiff_mul_right.comp (contMDiff_inv 𝓘(ℝ, E) ∞)).mdifferentiableAt (by simp)
  have hb' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) b g :=
    (contMDiff_mul_left.comp (contMDiff_inv 𝓘(ℝ, E) ∞)).mdifferentiableAt (by simp)
  intro v
  refine ⟨(mfderiv% b g) v, ?_⟩
  have hh := mfderiv_comp_apply g ha' hb' v
  have he : (mfderiv% (a ∘ b) g) v = v := by
    have hh' : (mfderiv% (a ∘ b) g : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
      (mfderiv_congr (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) hab).trans (mfderiv_id (I := 𝓘(ℝ, E)))
    exact DFunLike.congr_fun hh' v
  have hh' : (mfderiv% (a ∘ b) g : E →L[ℝ] E) v =
      (mfderiv% a (b g) : E →L[ℝ] E) ((mfderiv% b g) v) := hh
  rw [hb] at hh'
  exact hh'.symm.trans he

include hq in
private theorem orbitMap_surjective_deriv (g : G) :
    Surjective (mfderiv% (orbitMap K g) (1 : G)) := by
  let a : G → G := fun h => h⁻¹ * g
  have ha : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) a (1 : G) :=
    (contMDiff_mul_right.comp (contMDiff_inv 𝓘(ℝ, E) ∞)).mdifferentiableAt (by simp)
  have hq' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (QuotientGroup.mk : G → G ⧸ K) (a 1) :=
    hq.contMDiff.mdifferentiableAt (by simp)
  have h := mfderiv_comp (1 : G) hq' ha
  exact h ▸ ((submersion_deriv_surjective hq (a 1)).comp (translatedInversion_surjective_deriv g))

private theorem quotient_t2 [T2Space G] [IsTopologicalGroup G] (hK : IsCompact (K : Set G)) : T2Space (G ⧸ K) := by
  apply (t2Space_iff_of_isOpenQuotientMap QuotientGroup.isOpenQuotientMap_mk).2
  have h := hK.isClosed.preimage (continuous_fst.inv.mul continuous_snd :
    Continuous (fun p : G × G => p.1⁻¹ * p.2))
  convert h using 1
  ext p
  exact QuotientGroup.eq

end Spanning

section BasisSpanning

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (K : Subgroup G) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F (G ⧸ K)]
  [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ K)]
  (hq : IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (QuotientGroup.mk : G → G ⧸ K))

private theorem quotientBasis_spans (y : G ⧸ K) :
    ∃ e : (Fin (Module.finrank ℝ E) → ℝ) →ₗ[ℝ] F, Surjective e ∧
      ∀ r (f : SmoothFunctions (E := F) (X := G ⧸ K)),
        ((mfderiv% f y) : F →L[ℝ] ℝ) (e r) =
          ∑ j, r j * quotientFieldDerivation K hq (Module.finBasis ℝ E j) f y := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  have hy : orbitMap K g 1 = QuotientGroup.mk g := by simp [orbitMap]
  let b := Module.finBasis ℝ E
  let L : E →L[ℝ] F := (mfderiv% (orbitMap K g) (1 : G))
  refine ⟨L.toLinearMap.comp b.equivFun.symm.toLinearMap,
    (orbitMap_surjective_deriv K hq g).comp b.equivFun.symm.surjective, ?_⟩
  intro r f
  have hr : b.equivFun.symm r = ∑ j, r j • b j := by
    simpa only [Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
      b.sum_equivFun (b.equivFun.symm r) |>.symm
  change ((mfderiv% f (QuotientGroup.mk g)) : F →L[ℝ] ℝ) (L (b.equivFun.symm r)) =
      ∑ j, r j * quotientField K hq (b j) f (QuotientGroup.mk g)
  simp_rw [← hy, quotientField_chain]
  let df : F →L[ℝ] ℝ := mfderiv% f (orbitMap K g 1)
  have hd : df = (mfderiv% f (QuotientGroup.mk g) : F →L[ℝ] ℝ) := by
    unfold df
    rw [hy]
  rw [← hd]
  change df (L (b.equivFun.symm r)) = ∑ j, r j * df (L (b j))
  simp only [hr, map_sum, map_smul, smul_eq_mul]

end BasisSpanning

section Expansion

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    [ChartedSpace V M]


private def pointSymbol (y : M) (D : Module.End ℝ (SmoothFunctions (E := V) (X := M))) (fs : List (SmoothFunctions (E := V) (X := M)))
    (hD : operatorOrderLE (fs.length + 1) D) : PointDerivation 𝓘(ℝ, V) y :=
  Derivation.mk'
    ((show (SmoothFunctions (E := V) (X := M)) →ₗ[ℝ] ℝ from
      { toFun := fun f => f y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }).comp
      (symbolHead D fs))
    (fun f g => by
      change symbolHead D fs (f * g) y = f y * symbolHead D fs g y + g y * symbolHead D fs f y
      exact DFunLike.congr_fun (symbolHead_leibniz D fs hD f g) y)

private theorem sum_fin_cons {I R : Type*} [Fintype I] [AddCommMonoid R] {n : ℕ}
    (g : (Fin (n + 1) → I) → R) :
    ∑ f, g f = ∑ a, ∑ b : Fin n → I, g (Fin.cons a b) := by
  classical
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ => I)).symm _ _ (fun f => by
    change g f = g ((Fin.consEquiv (fun _ => I)) ((Fin.consEquiv (fun _ => I)).symm f))
    rw [Equiv.apply_symm_apply])

private theorem localSymbol_expansion {J ι : Type*} [Fintype J] [Fintype ι]
    (X : ι → Derivation ℝ (SmoothFunctions (E := V) (X := M)) (SmoothFunctions (E := V) (X := M))) (c : J → (SmoothFunctions (E := V) (X := M))) (y : M) (w : ι → J → ℝ)
    (hw : ∀ (d : PointDerivation 𝓘(ℝ, V) y) (f : (SmoothFunctions (E := V) (X := M))),
      d f = ∑ j, (∑ i, w j i * d (c i)) * X j f y)
    (D : Module.End ℝ (SmoothFunctions (E := V) (X := M))) (ps fs : List (SmoothFunctions (E := V) (X := M)))
    (hD : operatorOrderLE (ps ++ fs).length D) :
    symbol D (ps ++ fs) y =
      ∑ j : Fin fs.length → ι,
        (∑ i : Fin fs.length → J, (∏ k, w (j k) (i k)) *
          symbol D (ps ++ List.ofFn (fun k => c (i k))) y) * wordValue X j fs y := by
  classical
  induction fs generalizing ps with
  | nil => simp [wordValue]
  | cons f fs ih =>
    let L := ps ++ fs
    have hL : operatorOrderLE (L.length + 1) D := by
      simpa [L, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hD
    let d := pointSymbol y D L hL
    have hrot (g : (SmoothFunctions (E := V) (X := M))) : d g = symbol D (ps ++ g :: fs) y := by
      change symbol D (g :: L) y = _
      exact congrArg (fun P : Module.End ℝ (SmoothFunctions (E := V) (X := M)) => P 1 y) (iterComm_perm D List.perm_middle.symm)
    rw [← hrot f, hw]
    simp_rw [hrot]
    have hstep (i : J) :
        symbol D (ps ++ c i :: fs) y =
          ∑ j : Fin fs.length → ι,
            (∑ idx : Fin fs.length → J, (∏ k, w (j k) (idx k)) *
              symbol D (ps ++ c i :: List.ofFn (fun k => c (idx k))) y) *
                wordValue X j fs y := by
      simpa only [List.append_assoc, List.singleton_append] using
        ih (ps ++ [c i]) (by simpa [L, Nat.add_assoc] using hL)
    simp only [List.length_cons]
    rw [sum_fin_cons]
    simp_rw [sum_fin_cons (I := J), List.ofFn_succ, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, wordValue]
    change (∑ j, (∑ i, w j i * symbol D (ps ++ c i :: fs) y) * X j f y) = _
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [hstep, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j' _
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i' _
    change _ = _ * (X j f y * wordValue X j' fs y)
    ring


variable [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, V) ∞ M]

private theorem globalSymbol_expansion {J ι : Type*} [Fintype J] [Fintype ι]
    (X : ι → Derivation ℝ (SmoothFunctions (E := V) (X := M)) (SmoothFunctions (E := V) (X := M)))
    (hlocal : ∀ x : M, ∃ (k : J → (SmoothFunctions (E := V) (X := M))) (U : Set M) (_ : U ∈ 𝓝 x) (w : ι → J → M → ℝ),
        (∀ j i, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ) ∞ (w j i) U) ∧
        ∀ y ∈ U, ∀ (d : PointDerivation 𝓘(ℝ, V) y) (f : (SmoothFunctions (E := V) (X := M))),
          d f = ∑ j, (∑ i, w j i y * d (k i)) * X j f y)
    {n : ℕ} (D : Module.End ℝ (SmoothFunctions (E := V) (X := M))) (hD : operatorOrderLE n D) :
    ∃ c : (Fin n → ι) → (SmoothFunctions (E := V) (X := M)),
      ∀ fs : List (SmoothFunctions (E := V) (X := M)), ∀ hf : fs.length = n,
        symbol D fs = ∑ j, c j * wordValue X (fun i : Fin fs.length => j (Fin.cast hf i)) fs := by
  classical
  let W := Fin n → ι
  let g (fs : List (SmoothFunctions (E := V) (X := M))) (hf : fs.length = n) (j : W) :=
    wordValue X (fun i : Fin fs.length => j (Fin.cast hf i)) fs
  let t (y : M) : Set (W → ℝ) := {a | ∀ fs hf, symbol D fs y = ∑ j, a j * g fs hf j y}
  have hconvex (y : M) : Convex ℝ (t y) := by
    intro a ha b hb r s hr hs hrs fs hf
    change symbol D fs y = ∑ j, (r * a j + s * b j) * g fs hf j y
    have ha' : symbol D fs y = ∑ j, a j * g fs hf j y := ha fs hf
    have hb' : symbol D fs y = ∑ j, b j * g fs hf j y := hb fs hf
    calc
      symbol D fs y = (r + s) * symbol D fs y := by rw [hrs, one_mul]
      _ = r * (∑ j, a j * g fs hf j y) + s * (∑ j, b j * g fs hf j y) := by
        rw [add_mul, ← ha', ← hb']
      _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hloc (x : M) :
      ∃ U ∈ 𝓝 x, ∃ f : M → W → ℝ, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, W → ℝ) ∞ f U ∧
        ∀ y ∈ U, f y ∈ t y := by
    obtain ⟨k, U, hU, w, hws, hw⟩ := hlocal x
    let a (y : M) (j : W) : ℝ :=
      ∑ i : Fin n → J, (∏ q, w (j q) (i q) y) * symbol D (List.ofFn (fun q => k (i q))) y
    refine ⟨U, hU, a, contMDiffOn_pi_space.2 (fun j => ?_), ?_⟩
    · change ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ) ∞ (fun y => ∑ i, _) U
      apply contMDiffOn_finsetSum
      intro i hi
      apply ContMDiffOn.mul _ ((symbol D (List.ofFn (fun q => k (i q)))).contMDiff.contMDiffOn)
      apply contMDiffOn_finsetProd
      intro q hq
      exact hws (j q) (i q)
    · intro y hy fs hf
      subst n
      exact localSymbol_expansion X k y (fun j i => w j i y) (hw y hy) D [] fs hD
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, V) hconvex hloc
  refine ⟨fun j => ⟨fun y => f y j, contMDiff_pi_space.1 f.contMDiff j⟩, ?_⟩
  intro fs hfs
  ext y
  let ev : (SmoothFunctions (E := V) (X := M)) →+* ℝ := ContMDiffMap.evalRingHom y
  change symbol D fs y = ev (∑ j, _)
  rw [map_sum]
  exact hf y fs hfs


private theorem wordValue_cast {ι : Type*} (X : ι → Derivation ℝ (SmoothFunctions (E := V) (X := M)) (SmoothFunctions (E := V) (X := M)))
    {m n : ℕ} (h : m = n) (w : Fin n → ι) (fs : List (SmoothFunctions (E := V) (X := M))) :
    wordValue X (fun i : Fin m => w (Fin.cast h i)) fs = wordValue X w fs := by
  subst n
  rfl

private theorem generated_of_order {J ι : Type*} [Fintype J] [Fintype ι]
    (X : ι → Derivation ℝ (SmoothFunctions (E := V) (X := M)) (SmoothFunctions (E := V) (X := M)))
    (hlocal : ∀ x : M, ∃ (k : J → (SmoothFunctions (E := V) (X := M))) (U : Set M) (_ : U ∈ 𝓝 x) (w : ι → J → M → ℝ),
        (∀ j i, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ) ∞ (w j i) U) ∧
        ∀ y ∈ U, ∀ (d : PointDerivation 𝓘(ℝ, V) y) (f : (SmoothFunctions (E := V) (X := M))),
          d f = ∑ j, (∑ i, w j i y * d (k i)) * X j f y)
    (S : Subalgebra ℝ (Module.End ℝ (SmoothFunctions (E := V) (X := M))))
    (hX : ∀ i, (X i).toLinearMap ∈ S) (hM : ∀ f, Algebra.lmul ℝ (SmoothFunctions (E := V) (X := M)) f ∈ S) :
    ∀ {n : ℕ} {D : Module.End ℝ (SmoothFunctions (E := V) (X := M))}, operatorOrderLE n D → D ∈ S := by
  have hw {n : ℕ} (w : Fin n → ι) : wordOperator X w ∈ S := by
    induction n with
    | zero => exact S.one_mem
    | succ n ih => exact S.mul_mem (hX _) (ih _)
  intro n D hD
  induction n generalizing D with
  | zero => rw [order_zero_mul hD]; exact hM _
  | succ n ih =>
    obtain ⟨c, hc⟩ := globalSymbol_expansion X hlocal D hD
    have hD' := symbol_reconstruction X hD c
      (fun fs hfs => by simpa only [wordValue_cast] using hc fs hfs)
    let Q : Module.End ℝ (SmoothFunctions (E := V) (X := M)) := ((n + 1).factorial : ℝ)⁻¹ •
      ∑ w, Algebra.lmul ℝ (SmoothFunctions (E := V) (X := M)) (c w) * wordOperator X w
    have hQ : Q ∈ S := S.smul_mem
      (S.sum_mem fun w _ => S.mul_mem (hM _) (hw w)) _
    have hsub : D - Q ∈ S := ih hD'
    simpa only [sub_add_cancel] using S.add_mem hsub hQ


end Expansion

end

end OMA.Mo313547

open Manifold

theorem OMA.solution : type_of% @OMA.S_mo_313547.main := by
  intro E G _ _ _ _ _ _ _ _ _ _ K hK F _ _ _ _ _ hq
  apply Set.Subset.antisymm
  · exact OMA.Mo313547.adjoin_le_finiteOrder K _ QuotientGroup.mk_surjective
  · rintro D ⟨n, hD⟩
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    letI : T2Space (G ⧸ K) := OMA.Mo313547.quotient_t2 K hK
    letI : LocallyCompactSpace (G ⧸ K) := ChartedSpace.locallyCompactSpace F (G ⧸ K)
    let X := fun i : Fin (Module.finrank ℝ E) =>
      OMA.Mo313547.quotientFieldDerivation K hq (Module.finBasis ℝ E i)
    let S := Algebra.adjoin ℝ (generators K (OMA.Mo313547.smoothQuotient K hq))
    change D ∈ S
    exact OMA.Mo313547.generated_of_order X
      (OMA.Mo313547.pointDerivation_local_weights X
        (OMA.Mo313547.quotientBasis_spans K hq)) S
      (fun i => Algebra.subset_adjoin (OMA.Mo313547.quotientFieldDerivation_mem K hq _))
      (fun f => Algebra.subset_adjoin (Or.inr ⟨f, rfl⟩)) hD
