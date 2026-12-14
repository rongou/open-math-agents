import OMAStatements.S_mo_311115
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic

open OMA.S_mo_311115

private lemma ι_anticomm {n : ℕ} (u v : DarbouxSpace n) :
    ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v =
      -(ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ u) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := ℝ) (u + v)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma pairForm_sq_zero {n : ℕ} (i : Fin n) : pairForm i * pairForm i = 0 := by
  unfold pairForm eForm fForm
  calc
    ExteriorAlgebra.ι ℝ (Pi.single (i, (0 : Fin 2)) 1) *
        ExteriorAlgebra.ι ℝ (Pi.single (i, (1 : Fin 2)) 1) *
        (ExteriorAlgebra.ι ℝ (Pi.single (i, (0 : Fin 2)) 1) *
          ExteriorAlgebra.ι ℝ (Pi.single (i, (1 : Fin 2)) 1))
      = ExteriorAlgebra.ι ℝ (Pi.single (i, (0 : Fin 2)) 1) *
          (ExteriorAlgebra.ι ℝ (Pi.single (i, (1 : Fin 2)) 1) *
            ExteriorAlgebra.ι ℝ (Pi.single (i, (0 : Fin 2)) 1)) *
          ExteriorAlgebra.ι ℝ (Pi.single (i, (1 : Fin 2)) 1) := by simp only [mul_assoc]
    _ = ExteriorAlgebra.ι ℝ (Pi.single (i, (0 : Fin 2)) 1) *
          (-(ExteriorAlgebra.ι ℝ (Pi.single (i, (0 : Fin 2)) 1) *
            ExteriorAlgebra.ι ℝ (Pi.single (i, (1 : Fin 2)) 1))) *
          ExteriorAlgebra.ι ℝ (Pi.single (i, (1 : Fin 2)) 1) := by rw [ι_anticomm]
    _ = -((ExteriorAlgebra.ι ℝ (Pi.single (i, (0 : Fin 2)) 1) *
            ExteriorAlgebra.ι ℝ (Pi.single (i, (0 : Fin 2)) 1)) *
          (ExteriorAlgebra.ι ℝ (Pi.single (i, (1 : Fin 2)) 1) *
            ExteriorAlgebra.ι ℝ (Pi.single (i, (1 : Fin 2)) 1))) := by
        simp only [mul_neg, neg_mul, mul_assoc]
    _ = 0 := by simp only [ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero]

private lemma ι_comm_pairForm {n : ℕ} (u : DarbouxSpace n) (j : Fin n) :
    ExteriorAlgebra.ι ℝ u * pairForm j = pairForm j * ExteriorAlgebra.ι ℝ u := by
  unfold pairForm eForm fForm
  calc
    ExteriorAlgebra.ι ℝ u *
        (ExteriorAlgebra.ι ℝ (Pi.single (j, (0 : Fin 2)) 1) *
          ExteriorAlgebra.ι ℝ (Pi.single (j, (1 : Fin 2)) 1))
      = (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ (Pi.single (j, (0 : Fin 2)) 1)) *
          ExteriorAlgebra.ι ℝ (Pi.single (j, (1 : Fin 2)) 1) := by rw [mul_assoc]
    _ = (-(ExteriorAlgebra.ι ℝ (Pi.single (j, (0 : Fin 2)) 1) * ExteriorAlgebra.ι ℝ u)) *
          ExteriorAlgebra.ι ℝ (Pi.single (j, (1 : Fin 2)) 1) := by rw [ι_anticomm]
    _ = -(ExteriorAlgebra.ι ℝ (Pi.single (j, (0 : Fin 2)) 1) *
          (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ (Pi.single (j, (1 : Fin 2)) 1))) := by
        simp only [neg_mul, mul_assoc]
    _ = -(ExteriorAlgebra.ι ℝ (Pi.single (j, (0 : Fin 2)) 1) *
          (-(ExteriorAlgebra.ι ℝ (Pi.single (j, (1 : Fin 2)) 1) * ExteriorAlgebra.ι ℝ u))) := by
        rw [ι_anticomm]
    _ = ExteriorAlgebra.ι ℝ (Pi.single (j, (0 : Fin 2)) 1) *
          ExteriorAlgebra.ι ℝ (Pi.single (j, (1 : Fin 2)) 1) * ExteriorAlgebra.ι ℝ u := by
        simp only [mul_neg, neg_neg, mul_assoc]

private lemma pairForm_comm {n : ℕ} (i j : Fin n) :
    pairForm i * pairForm j = pairForm j * pairForm i := by
  calc
    pairForm i * pairForm j
      = eForm i * (fForm i * pairForm j) := by rw [pairForm, mul_assoc]
    _ = eForm i * (pairForm j * fForm i) := by rw [fForm, ι_comm_pairForm]
    _ = (eForm i * pairForm j) * fForm i := by rw [← mul_assoc]
    _ = (pairForm j * eForm i) * fForm i := by rw [eForm, ι_comm_pairForm]
    _ = pairForm j * pairForm i := by rw [mul_assoc, ← pairForm]

private lemma eForm_mul_pairForm_eq_zero {n : ℕ} (i : Fin n) :
    eForm i * pairForm i = 0 := by
  unfold pairForm eForm fForm
  rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

private lemma fForm_mul_pairForm_eq_zero {n : ℕ} (i : Fin n) :
    fForm i * pairForm i = 0 := by
  unfold pairForm eForm fForm
  rw [← mul_assoc, ι_anticomm, neg_mul, mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero, neg_zero]

private lemma pairForm_comm_list_prod {n : ℕ} (i : Fin n) (l : List (Fin n)) :
    pairForm i * (l.map pairForm).prod = (l.map pairForm).prod * pairForm i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, pairForm_comm, mul_assoc, ih, ← mul_assoc]

private lemma ι_comm_list_prod {n : ℕ} (u : DarbouxSpace n) (l : List (Fin n)) :
    ExteriorAlgebra.ι ℝ u * (l.map pairForm).prod =
      (l.map pairForm).prod * ExteriorAlgebra.ι ℝ u := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, ι_comm_pairForm, mul_assoc, ih, ← mul_assoc]

private lemma pairForm_mul_list_prod_mem {n : ℕ} {i : Fin n} {l : List (Fin n)} (hi : i ∈ l) :
    pairForm i * (l.map pairForm).prod = 0 := by
  induction l with
  | nil => cases hi
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hi with rfl | ht
    · rw [← mul_assoc, pairForm_sq_zero, zero_mul]
    · rw [← mul_assoc, pairForm_comm, mul_assoc, ih ht, mul_zero]

private lemma eForm_mul_list_prod_mem {n : ℕ} {i : Fin n} {l : List (Fin n)} (hi : i ∈ l) :
    eForm i * (l.map pairForm).prod = 0 := by
  induction l with
  | nil => cases hi
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hi with rfl | ht
    · rw [← mul_assoc, eForm_mul_pairForm_eq_zero, zero_mul]
    · rw [← mul_assoc, eForm, ι_comm_pairForm, mul_assoc, ← eForm, ih ht, mul_zero]

private lemma fForm_mul_list_prod_mem {n : ℕ} {i : Fin n} {l : List (Fin n)} (hi : i ∈ l) :
    fForm i * (l.map pairForm).prod = 0 := by
  induction l with
  | nil => cases hi
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hi with rfl | ht
    · rw [← mul_assoc, fForm_mul_pairForm_eq_zero, zero_mul]
    · rw [← mul_assoc, fForm, ι_comm_pairForm, mul_assoc, ← fForm, ih ht, mul_zero]

private lemma pairForm_mul_filter_prod {n : ℕ} {i : Fin n} {l : List (Fin n)}
    (hl : l.Nodup) (hi : i ∈ l) :
    pairForm i * ((l.filter (· ≠ i)).map pairForm).prod = (l.map pairForm).prod := by
  induction l with
  | nil => cases hi
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hi with rfl | ht
    · have hflt : t.filter (· ≠ i) = t := List.filter_eq_self.mpr (fun x hx => by
        simp only [ne_eq, decide_eq_true_eq]
        intro hxi; subst hxi; exact hl.1 hx)
      rw [List.filter_cons, if_neg (by simp), hflt]
      simp
    · have hne : a ≠ i := fun h => hl.1 (h ▸ ht)
      simp only [List.filter_cons, ne_eq, decide_eq_true_eq, hne, not_false_eq_true, ↓reduceIte,
        List.map_cons, List.prod_cons]
      rw [← mul_assoc, pairForm_comm, mul_assoc, ih hl.2 ht]

private lemma add_pow_nilpotent {R : Type*} [Ring R] [Algebra ℝ R] {x y : R}
    (hcomm : x * y = y * x) (hsq : x * x = 0) :
    ∀ k : ℕ, (x + y) ^ (k + 1) = y ^ (k + 1) + ((k + 1 : ℕ) : ℝ) • (x * y ^ k)
  | 0 => by simp [add_comm]
  | k + 1 => by
    have hcomm_pow : ∀ m : ℕ, x * y ^ m = y ^ m * x := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [pow_succ, ← mul_assoc, ihm, mul_assoc, hcomm, ← mul_assoc]
    have hx_nil : x * (x * y ^ k) = 0 := by rw [← mul_assoc, hsq, zero_mul]
    rw [pow_succ', add_pow_nilpotent hcomm hsq k, add_mul, mul_add, mul_add,
      Algebra.mul_smul_comm, Algebra.mul_smul_comm, hx_nil, smul_zero, add_zero]
    rw [← pow_succ', ← mul_assoc, ← hcomm, mul_assoc, ← pow_succ', add_left_comm]
    congr 1
    conv_lhs => arg 1; rw [← one_smul ℝ (x * y ^ (k + 1))]
    rw [← add_smul]
    congr 1
    push_cast
    ring

private lemma sum_comm_pairForm {n : ℕ} (i : Fin n) (l : List (Fin n)) :
    pairForm i * (l.map pairForm).sum = (l.map pairForm).sum * pairForm i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, add_mul, pairForm_comm, ih]

private lemma sum_mul_prod_eq_zero {n : ℕ} (l : List (Fin n)) :
    (l.map pairForm).sum * (l.map pairForm).prod = 0 := by
  have haux : ∀ m : List (Fin n), (∀ x ∈ m, x ∈ l) →
      (m.map pairForm).sum * (l.map pairForm).prod = 0 := by
    intro m hm
    induction m with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      rw [pairForm_mul_list_prod_mem (hm a List.mem_cons_self),
        ih (fun x hx => hm x (List.mem_cons_of_mem a hx)), zero_add]
  exact haux l (fun _ h => h)

private lemma list_sum_pow_length {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) :
    ((l.map pairForm).sum) ^ l.length = ((l.length.factorial : ℕ) : ℝ) • (l.map pairForm).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.prod_cons]
    rw [add_pow_nilpotent (sum_comm_pairForm a t) (pairForm_sq_zero a) t.length]
    have hpow_succ : ((t.map pairForm).sum) ^ (t.length + 1) = 0 := by
      rw [pow_succ', ih hl.2, Algebra.mul_smul_comm, sum_mul_prod_eq_zero, smul_zero]
    rw [hpow_succ, zero_add, ih hl.2, Algebra.mul_smul_comm, smul_smul, Nat.factorial_succ]
    push_cast
    rfl

private lemma list_sum_pow_pred {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (hne : l ≠ []) :
    ((l.map pairForm).sum) ^ (l.length - 1) =
      (((l.length - 1).factorial : ℕ) : ℝ) •
        (l.map (fun i => ((l.filter (· ≠ i)).map pairForm).prod)).sum := by
  match l with
  | [] => exact absurd rfl hne
  | [a] => simp
  | a :: b :: t =>
    rw [List.nodup_cons] at hl
    have hlen : (a :: b :: t).length - 1 = (b :: t).length := by simp
    have hlen_bt : (b :: t).length = t.length + 1 := by simp
    rw [hlen]
    rw [List.map_cons, List.sum_cons]
    rw [hlen_bt, add_pow_nilpotent (sum_comm_pairForm a (b :: t)) (pairForm_sq_zero a) t.length]
    have h1 : ((b :: t).map pairForm).sum ^ (t.length + 1) =
        (((t.length + 1).factorial : ℕ) : ℝ) • ((b :: t).map pairForm).prod := by
      simpa [hlen_bt] using list_sum_pow_length (b :: t) hl.2
    have h2 : ((b :: t).map pairForm).sum ^ t.length =
        ((t.length.factorial : ℕ) : ℝ) •
          ((b :: t).map (fun i => (((b :: t).filter (· ≠ i)).map pairForm).prod)).sum := by
      simpa using list_sum_pow_pred (b :: t) hl.2 (List.cons_ne_nil b t)
    rw [h1, h2, Algebra.mul_smul_comm, smul_smul]
    have hfac : ((t.length + 1 : ℕ) : ℝ) * ((t.length.factorial : ℕ) : ℝ) =
        (((t.length + 1).factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    rw [hfac, ← smul_add]
    congr 1
    have hflt_a : (b :: t).filter (· ≠ a) = b :: t := List.filter_eq_self.mpr (fun x hx => by
      simp only [ne_eq, decide_eq_true_eq]
      intro hxa; subst hxa; exact hl.1 hx)
    have hmul_sum : ∀ m : List (Fin n), (∀ i ∈ m, a ≠ i) →
        pairForm a * (m.map (fun i => (((b :: t).filter (· ≠ i)).map pairForm).prod)).sum =
          (m.map (fun i => (((a :: b :: t).filter (· ≠ i)).map pairForm).prod)).sum := by
      intro m hm
      induction m with
      | nil => simp
      | cons c r ihr =>
        have hac : a ≠ c := hm c List.mem_cons_self
        rw [List.map_cons, List.sum_cons, mul_add, List.map_cons, List.sum_cons,
          ihr (fun x hx => hm x (List.mem_cons_of_mem c hx))]
        simp only [List.filter_cons, ne_eq, decide_eq_true_eq, hac, not_false_eq_true, ↓reduceIte,
          List.map_cons, List.prod_cons]
    rw [hmul_sum (b :: t) (fun x hx h => hl.1 (h ▸ hx))]
    conv_rhs => rw [List.map_cons, List.sum_cons, List.filter_cons, if_neg (by simp), hflt_a]

private lemma deriv_pow_eq_zero {A : Type} [Ring A] [Algebra ℝ A]
    (d : A →ₗ[ℝ] A) (hder : ∀ x y : A, d (x * y) = d x * y + x * d y)
    (hd1 : d 1 = 0) {ω : A} (hdω : d ω = 0) :
    ∀ k : ℕ, d (ω ^ k) = 0
  | 0 => by simpa using hd1
  | k + 1 => by
    rw [pow_succ, hder, deriv_pow_eq_zero d hder hd1 hdω k, hdω, zero_mul, mul_zero, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_311115.main := by
  constructor
  · intro n hn
    have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
    have hne : List.finRange n ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
      omega
    have hvol : (sympForm n) ^ n = ((n.factorial : ℕ) : ℝ) • volForm n := by
      simpa [sympForm, volForm] using list_sum_pow_length (List.finRange n) hnodup
    have hstar : (((n - 1).factorial : ℕ) : ℝ)⁻¹ • (sympForm n) ^ (n - 1) = hodgeStarSymp n := by
      have hpred := list_sum_pow_pred (List.finRange n) hnodup hne
      simp only [List.length_finRange] at hpred
      change (((n - 1).factorial : ℕ) : ℝ)⁻¹ • ((List.finRange n).map pairForm).sum ^ (n - 1) =
        ((List.finRange n).map hodgeStarPair).sum
      rw [hpred, smul_smul]
      have hfac_ne : (((n - 1).factorial : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (n - 1)
      rw [inv_mul_cancel₀ hfac_ne, one_smul]
      rfl
    have hpair_star : ∀ i : Fin n, pairForm i * hodgeStarSymp n = volForm n := by
      intro i
      unfold hodgeStarSymp
      have haux : ∀ m : List (Fin n), m.Nodup →
          pairForm i * (m.map hodgeStarPair).sum =
            if i ∈ m then volForm n else 0 := by
        intro m hm
        induction m with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hm
          simp only [List.map_cons, List.sum_cons, mul_add]
          by_cases hia : i = a
          · subst hia
            have h1 : pairForm i * hodgeStarPair i = volForm n :=
              pairForm_mul_filter_prod hnodup (List.mem_finRange i)
            have h2 : pairForm i * (t.map hodgeStarPair).sum = 0 := by
              rw [ih hm.2, if_neg hm.1]
            simp [h1, h2]
          · have hmem_flt : i ∈ (List.finRange n).filter (· ≠ a) := by
              simp [List.mem_finRange, hia]
            have h1 : pairForm i * hodgeStarPair a = 0 :=
              pairForm_mul_list_prod_mem hmem_flt
            rw [h1, zero_add, ih hm.2]
            simp [hia]
      rw [haux (List.finRange n) hnodup, if_pos (List.mem_finRange i)]
    have hee : ∀ i j : Fin n, eForm i * eForm j * hodgeStarSymp n = 0 := by
      intro i j
      unfold hodgeStarSymp
      have haux : ∀ m : List (Fin n),
          eForm i * eForm j * (m.map hodgeStarPair).sum = 0 := by
        intro m
        induction m with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, ih, add_zero]
          by_cases hij : i = j
          · subst hij
            unfold eForm
            rw [ExteriorAlgebra.ι_sq_zero, zero_mul]
          · by_cases hja : j = a
            · have hmem : i ∈ (List.finRange n).filter (· ≠ a) := by
                simp [List.mem_finRange, hja ▸ hij]
              rw [hodgeStarPair, eForm, eForm, ι_anticomm, neg_mul, mul_assoc, ← eForm, ← eForm,
                eForm_mul_list_prod_mem hmem, mul_zero, neg_zero]
            · have hmem : j ∈ (List.finRange n).filter (· ≠ a) := by
                simp [List.mem_finRange, hja]
              rw [hodgeStarPair, mul_assoc, eForm_mul_list_prod_mem hmem, mul_zero]
      exact haux (List.finRange n)
    have hff : ∀ i j : Fin n, fForm i * fForm j * hodgeStarSymp n = 0 := by
      intro i j
      unfold hodgeStarSymp
      have haux : ∀ m : List (Fin n),
          fForm i * fForm j * (m.map hodgeStarPair).sum = 0 := by
        intro m
        induction m with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, ih, add_zero]
          by_cases hij : i = j
          · subst hij
            unfold fForm
            rw [ExteriorAlgebra.ι_sq_zero, zero_mul]
          · by_cases hja : j = a
            · have hmem : i ∈ (List.finRange n).filter (· ≠ a) := by
                simp [List.mem_finRange, hja ▸ hij]
              rw [hodgeStarPair, fForm, fForm, ι_anticomm, neg_mul, mul_assoc, ← fForm, ← fForm,
                fForm_mul_list_prod_mem hmem, mul_zero, neg_zero]
            · have hmem : j ∈ (List.finRange n).filter (· ≠ a) := by
                simp [List.mem_finRange, hja]
              rw [hodgeStarPair, mul_assoc, fForm_mul_list_prod_mem hmem, mul_zero]
      exact haux (List.finRange n)
    have hef : ∀ i j : Fin n, i ≠ j → eForm i * fForm j * hodgeStarSymp n = 0 := by
      intro i j hij
      unfold hodgeStarSymp
      have haux : ∀ m : List (Fin n),
          eForm i * fForm j * (m.map hodgeStarPair).sum = 0 := by
        intro m
        induction m with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, ih, add_zero]
          by_cases hja : j = a
          · have hmem : i ∈ (List.finRange n).filter (· ≠ a) := by
              simp [List.mem_finRange, hja ▸ hij]
            rw [hodgeStarPair, eForm, fForm, ι_anticomm, neg_mul, mul_assoc, ← eForm,
              eForm_mul_list_prod_mem hmem, mul_zero, neg_zero]
          · have hmem : j ∈ (List.finRange n).filter (· ≠ a) := by
              simp [List.mem_finRange, hja]
            rw [hodgeStarPair, mul_assoc, fForm_mul_list_prod_mem hmem, mul_zero]
      exact haux (List.finRange n)
    exact ⟨hvol, hstar, hpair_star, hee, hff, hef⟩
  · intro A _ _ d star s c n ω hder hd1 hdω hstar
    have hd_star : d (star ω) = 0 := by
      rw [hstar, map_smul, deriv_pow_eq_zero d hder hd1 hdω (n - 1), smul_zero]
    have hδ : s • star (d (star ω)) = 0 := by
      rw [hd_star, map_zero, smul_zero]
    have hΔ : d (s • star (d (star ω))) + s • star (d (star (d ω))) = 0 := by
      rw [hδ, hdω, map_zero, map_zero, map_zero, map_zero, smul_zero, add_zero]
    exact ⟨hd_star, hδ, hΔ⟩
