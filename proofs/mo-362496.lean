import OMAStatements.S_mo_362496

namespace OMA.P_mo_362496

open OMA.S_mo_362496

private def vec2 {α : Type} (a b : α) : Fin 2 → α := Fin.cons a (Fin.cons b Fin.elim0)
private def vec3 {α : Type} (a b c : α) : Fin 3 → α := Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))
private def vec5 {α : Type} (a b c d e : α) : Fin 5 → α :=
  Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e Fin.elim0))))
private def vec6 {α : Type} (a b c d e f : α) : Fin 6 → α :=
  Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e (Fin.cons f Fin.elim0)))))

@[simp] private lemma vec2_0 {α : Type} (a b : α) : vec2 a b 0 = a := rfl
@[simp] private lemma vec2_1 {α : Type} (a b : α) : vec2 a b 1 = b := rfl
@[simp] private lemma vec3_0 {α : Type} (a b c : α) : vec3 a b c 0 = a := rfl
@[simp] private lemma vec3_1 {α : Type} (a b c : α) : vec3 a b c 1 = b := rfl
@[simp] private lemma vec3_2 {α : Type} (a b c : α) : vec3 a b c 2 = c := rfl
@[simp] private lemma vec5_0 {α : Type} (a b c d e : α) : vec5 a b c d e 0 = a := rfl
@[simp] private lemma vec5_1 {α : Type} (a b c d e : α) : vec5 a b c d e 1 = b := rfl
@[simp] private lemma vec5_2 {α : Type} (a b c d e : α) : vec5 a b c d e 2 = c := rfl
@[simp] private lemma vec5_3 {α : Type} (a b c d e : α) : vec5 a b c d e 3 = d := rfl
@[simp] private lemma vec5_4 {α : Type} (a b c d e : α) : vec5 a b c d e 4 = e := rfl
@[simp] private lemma vec6_0 {α : Type} (a b c d e f : α) : vec6 a b c d e f 0 = a := rfl
@[simp] private lemma vec6_1 {α : Type} (a b c d e f : α) : vec6 a b c d e f 1 = b := rfl
@[simp] private lemma vec6_2 {α : Type} (a b c d e f : α) : vec6 a b c d e f 2 = c := rfl
@[simp] private lemma vec6_3 {α : Type} (a b c d e f : α) : vec6 a b c d e f 3 = d := rfl
@[simp] private lemma vec6_4 {α : Type} (a b c d e f : α) : vec6 a b c d e f 4 = e := rfl
@[simp] private lemma vec6_5 {α : Type} (a b c d e f : α) : vec6 a b c d e f 5 = f := rfl

/-! ### Section 1: Elementary Multivariate Polynomial Toolkit -/

section PolyTools

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
private lemma eval_aeval_eq {σ τ : Type} (x : τ → k) (f : σ → MvPolynomial τ k) (p : MvPolynomial σ k) :
    MvPolynomial.eval x (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma exists_not_mem_finset (S : Finset k) : ∃ t : k, t ∉ S := by
  classical
  by_contra h
  push Not at h
  have hinj : Set.InjOn (fun n : ℕ => (n : k)) (Finset.range (S.card + 1) : Set ℕ) :=
    fun _ _ _ _ heq => Nat.cast_injective heq
  have hsub : (Finset.range (S.card + 1)).image (fun n : ℕ => (n : k)) ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
    exact h (n : k)
  have hcard : S.card + 1 ≤ S.card := by
    calc S.card + 1 = (Finset.range (S.card + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (S.card + 1)).image (fun n : ℕ => (n : k))).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  omega

omit [CharZero k] in
private lemma pow_sub_pow_eq (a b : k) :
    ∀ n : ℕ, a ^ n - b ^ n = (a - b) * ∑ j ∈ Finset.range n, a ^ j * b ^ (n - 1 - j)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add]
    have ih := pow_sub_pow_eq a b n
    have h1 : (a - b) * ∑ j ∈ Finset.range n, a ^ j * b ^ (n - j) =
        b * ((a - b) * ∑ j ∈ Finset.range n, a ^ j * b ^ (n - 1 - j)) := by
      rw [← mul_assoc, mul_comm b (a - b), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      have hpow : n - j = (n - 1 - j) + 1 := by omega
      rw [hpow, pow_succ]
      ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [h1, ← ih]
    ring

open Classical in
private lemma univar_eval_eq_zero :
    ∀ (N : ℕ) (S : Finset k) (c : ℕ → k),
      (∀ t : k, t ∉ S → ∑ i ∈ Finset.range (N + 1), c i * t ^ i = 0) →
      ∀ i ≤ N, c i = 0
  | 0, S, c, h, i, hi => by
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    rcases exists_not_mem_finset S with ⟨t₀, ht₀⟩
    have h0 := h t₀ ht₀
    simpa using h0
  | N + 1, S, c, h, i, hi => by
    rcases exists_not_mem_finset S with ⟨t₀, ht₀⟩
    have h0 : ∑ i ∈ Finset.range (N + 2), c i * t₀ ^ i = 0 := h t₀ ht₀
    let d : ℕ → k := fun j =>
      ∑ i ∈ Finset.range (N + 2), if j < i then c i * t₀ ^ (i - 1 - j) else 0
    have hd : ∀ t : k, t ∉ insert t₀ S → ∑ j ∈ Finset.range (N + 1), d j * t ^ j = 0 := by
      intro t ht
      have htne : t ≠ t₀ := fun heq => ht (by simp [heq])
      have htS : t ∉ S := fun hS => ht (by simp [hS])
      have hdiff : ∑ i ∈ Finset.range (N + 2), c i * (t ^ i - t₀ ^ i) = 0 := by
        have h1 := h t htS
        calc ∑ i ∈ Finset.range (N + 2), c i * (t ^ i - t₀ ^ i)
            = (∑ i ∈ Finset.range (N + 2), c i * t ^ i) -
                (∑ i ∈ Finset.range (N + 2), c i * t₀ ^ i) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro i _; ring
          _ = 0 - 0 := by rw [h1, h0]
          _ = 0 := sub_self 0
      have hfac : ∑ i ∈ Finset.range (N + 2), c i * (t ^ i - t₀ ^ i) =
          (t - t₀) * ∑ j ∈ Finset.range (N + 1), d j * t ^ j := by
        calc ∑ i ∈ Finset.range (N + 2), c i * (t ^ i - t₀ ^ i)
            = ∑ i ∈ Finset.range (N + 2),
                (t - t₀) * ∑ j ∈ Finset.range i, c i * t₀ ^ (i - 1 - j) * t ^ j := by
              apply Finset.sum_congr rfl
              intro i _
              rw [pow_sub_pow_eq t t₀ i, ← mul_assoc, mul_comm (c i) (t - t₀), mul_assoc,
                Finset.mul_sum]
              congr 1
              apply Finset.sum_congr rfl
              intro j _; ring
          _ = (t - t₀) * ∑ i ∈ Finset.range (N + 2),
                ∑ j ∈ Finset.range (N + 1),
                  if j < i then c i * t₀ ^ (i - 1 - j) * t ^ j else 0 := by
              rw [← Finset.mul_sum]
              congr 1
              apply Finset.sum_congr rfl
              intro i hi
              have hi' : i ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [← Finset.sum_filter]
              apply Finset.sum_congr _ (fun _ _ => rfl)
              ext j
              simp only [Finset.mem_range, Finset.mem_filter]
              omega
          _ = (t - t₀) * ∑ j ∈ Finset.range (N + 1), d j * t ^ j := by
              congr 1
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              dsimp only [d]
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i _
              split_ifs <;> ring
      rw [hfac] at hdiff
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr htne)
    have hd_zero := univar_eval_eq_zero N (insert t₀ S) d hd
    have hc_top : c (N + 1) = 0 := by
      have hN := hd_zero N (le_refl N)
      dsimp only [d] at hN
      rw [Finset.sum_range_succ] at hN
      have hprev : ∑ i ∈ Finset.range (N + 1),
          (if N < i then c i * t₀ ^ (i - 1 - N) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hi' : i < N + 1 := Finset.mem_range.mp hi
        rw [if_neg (by omega)]
      rw [hprev, zero_add, if_pos (Nat.lt_succ_self N)] at hN
      simpa using hN
    have hlow : ∀ t : k, t ∉ S → ∑ i ∈ Finset.range (N + 1), c i * t ^ i = 0 := by
      intro t ht
      have h1 := h t ht
      rw [Finset.sum_range_succ, hc_top, zero_mul, add_zero] at h1
      exact h1
    by_cases htop : i = N + 1
    · rw [htop]; exact hc_top
    · exact univar_eval_eq_zero N S c hlow i (by omega)

private noncomputable def coeffInVar {σ : Type} [DecidableEq σ]
    (v : σ) (j : ℕ) (p : MvPolynomial σ k) : MvPolynomial σ k :=
  ∑ m ∈ p.support.filter (fun m => m v = j),
    MvPolynomial.monomial (m.erase v) (MvPolynomial.coeff m p)

omit [CharZero k] in
private lemma coeffInVar_eval_indep {σ : Type} [DecidableEq σ]
    (v : σ) (j : ℕ) (p : MvPolynomial σ k) (x : σ → k) (t : k) :
    MvPolynomial.eval (Function.update x v t) (coeffInVar v j p) =
      MvPolynomial.eval x (coeffInVar v j p) := by
  dsimp only [coeffInVar]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  congr 1
  apply Finsupp.prod_congr
  intro u hu
  have hne : u ≠ v := by
    intro heq
    subst heq
    simp [Finsupp.mem_support_iff] at hu
  rw [Function.update_of_ne hne]

omit [CharZero k] in
private lemma sum_coeffInVar_mul_X_pow {σ : Type} [DecidableEq σ]
    (v : σ) (p : MvPolynomial σ k) (N : ℕ) (hN : ∀ m ∈ p.support, m v ≤ N) :
    p = ∑ j ∈ Finset.range (N + 1), coeffInVar v j p * (MvPolynomial.X v) ^ j := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  have hpart : p.support = (Finset.range (N + 1)).biUnion (fun j => p.support.filter (fun m => m v = j)) := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hm
      exact ⟨m v, Nat.lt_succ_of_le (hN m hm), hm, rfl⟩
    · rintro ⟨_, _, hm, _⟩
      exact hm
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    dsimp only [coeffInVar]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    have hmj : m v = j := (Finset.mem_filter.mp hm).2
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
    refine congrArg (fun e => MvPolynomial.monomial e (MvPolynomial.coeff m p)) ?_
    ext u
    by_cases huv : u = v
    · subst huv
      simp [hmj]
    · simp [Finsupp.erase_ne huv, Ne.symm huv]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    have h1 := (Finset.mem_filter.mp hm₁).2
    have h2 := (Finset.mem_filter.mp hm₂).2
    exact hne (h1.symm.trans h2)

omit [CharZero k] in
private lemma support_le_totalDegree {σ : Type} (v : σ) (p : MvPolynomial σ k) :
    ∀ m ∈ p.support, m v ≤ p.totalDegree := by
  intro m hm
  have hle : m.sum (fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
  have hsingle : m v ≤ m.sum (fun _ e => e) := by
    by_cases hv : v ∈ m.support
    · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
    · have hv0 : m v = 0 := by simpa [Finsupp.mem_support_iff] using hv
      rw [hv0]
      exact Nat.zero_le _
  exact le_trans hsingle hle

omit [CharZero k] in
private lemma coeffInVar_support_zero {σ : Type} [DecidableEq σ]
    (v : σ) (j : ℕ) (p : MvPolynomial σ k) :
    ∀ m ∈ (coeffInVar v j p).support, m v = 0 := by
  intro m hm
  by_contra hne
  have hc : MvPolynomial.coeff m (coeffInVar v j p) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  dsimp only [coeffInVar] at hc
  rw [MvPolynomial.coeff_sum] at hc
  have hzero : ∑ x ∈ p.support.filter (fun m => m v = j),
      MvPolynomial.coeff m (MvPolynomial.monomial (x.erase v) (MvPolynomial.coeff x p)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [MvPolynomial.coeff_monomial]
    rw [if_neg]
    intro heq
    have := congrArg (fun f : σ →₀ ℕ => f v) heq
    simp at this
    exact hne this.symm
  exact hc hzero

private lemma eval_eq_zero_of_avoiding :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) k) (S : Fin n → Finset k),
      (∀ x : Fin n → k, (∀ i, x i ∉ S i) → MvPolynomial.eval x p = 0) →
      p = 0
  | 0, p, _, h => by
    have h0 := h Fin.elim0 (fun i => Fin.elim0 i)
    have hconst : p = MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := by
      conv_lhs => rw [MvPolynomial.as_sum p]
      by_cases hsupp : p.support = ∅
      · have hp0 : p = 0 := MvPolynomial.support_eq_empty.mp hsupp
        simp [hp0]
      · have hsub : p.support ⊆ {0} := by
          intro m _
          rw [Finset.mem_singleton]
          ext i
          exact Fin.elim0 i
        have heq : p.support = {0} :=
          Finset.eq_singleton_iff_nonempty_unique_mem.mpr
            ⟨Finset.nonempty_iff_ne_empty.mpr hsupp, fun m hm => Finset.mem_singleton.mp (hsub hm)⟩
        rw [heq, Finset.sum_singleton]
        rw [MvPolynomial.eval_eq']
        rw [heq, Finset.sum_singleton, MvPolynomial.C_apply,
          Finset.prod_eq_one (fun i _ => Fin.elim0 i), mul_one]
    rw [hconst, h0, map_zero]
  | n + 1, p, S, h => by
    let N := p.totalDegree
    have hdecomp := sum_coeffInVar_mul_X_pow (0 : Fin (n + 1)) p N
      (support_le_totalDegree 0 p)
    have hcoeff_zero : ∀ j ≤ N, coeffInVar (0 : Fin (n + 1)) j p = 0 := by
      -- Map each coeffInVar 0 j p down to MvPolynomial (Fin n) k via eval₂ C (Fin.cases 0 X)
      let proj : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
        MvPolynomial.aeval (Fin.cases (0 : MvPolynomial (Fin n) k) MvPolynomial.X)
      let lift : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
        MvPolynomial.aeval (fun i : Fin n => MvPolynomial.X i.succ)
      have hproj_lift : ∀ (q : MvPolynomial (Fin (n + 1)) k),
          (∀ m ∈ q.support, m 0 = 0) → lift (proj q) = q := by
        intro q hq
        conv_rhs => rw [MvPolynomial.as_sum q]
        conv_lhs => rw [MvPolynomial.as_sum q]
        rw [map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm0 := hq m hm
        rw [MvPolynomial.monomial_eq, ← MvPolynomial.algebraMap_eq, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
        congr 1
        rw [Finsupp.prod, map_prod, map_prod]
        apply Finset.prod_congr rfl
        intro u hu
        have hu0 : u ≠ 0 := by
          intro heq; subst heq
          exact (Finsupp.mem_support_iff.mp hu) hm0
        rcases Fin.exists_succ_eq.mpr hu0 with ⟨i, rfl⟩
        simp [proj, lift]
      have hproj_eval : ∀ (y : Fin n → k) (q : MvPolynomial (Fin (n + 1)) k),
          (∀ m ∈ q.support, m 0 = 0) →
          MvPolynomial.eval y (proj q) = MvPolynomial.eval (Fin.cons 0 y) q := by
        intro y q hq
        rw [MvPolynomial.as_sum q, map_sum, map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hm0 := hq m hm
        rw [MvPolynomial.monomial_eq, ← MvPolynomial.algebraMap_eq, map_mul, map_mul, AlgHom.commutes,
          MvPolynomial.algebraMap_eq, MvPolynomial.eval_mul, MvPolynomial.eval_C,
          MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
        congr 1
        rw [Finsupp.prod, map_prod, map_prod, map_prod]
        apply Finset.prod_congr rfl
        intro u hu
        have hu0 : u ≠ 0 := by
          intro heq; subst heq
          exact (Finsupp.mem_support_iff.mp hu) hm0
        rcases Fin.exists_succ_eq.mpr hu0 with ⟨i, rfl⟩
        simp [proj]
      have hval_zero : ∀ (y : Fin n → k), (∀ i, y i ∉ S i.succ) →
          ∀ j ≤ N, MvPolynomial.eval y (proj (coeffInVar 0 j p)) = 0 := by
        intro y hy
        have hpoly : ∀ t : k, t ∉ S 0 →
            ∑ j ∈ Finset.range (N + 1),
              MvPolynomial.eval y (proj (coeffInVar 0 j p)) * t ^ j = 0 := by
          intro t ht
          have hcons : ∀ i : Fin (n + 1), (Fin.cons t y : Fin (n + 1) → k) i ∉ S i :=
            Fin.cases ht hy
          have hpt := h (Fin.cons (α := fun _ => k) t y) hcons
          rw [hdecomp, map_sum] at hpt
          have hupd : Function.update (Fin.cons (α := fun _ => k) (0 : k) y) 0 t = Fin.cons (α := fun _ => k) t y := by
            funext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro j; simp [Fin.succ_ne_zero]
          convert hpt using 1
          apply Finset.sum_congr rfl
          intro j _
          rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X, Fin.cons_zero]
          congr 1
          rw [hproj_eval y _ (coeffInVar_support_zero 0 j p), ← hupd, coeffInVar_eval_indep]
        exact univar_eval_eq_zero N (S 0) (fun j => MvPolynomial.eval y (proj (coeffInVar 0 j p))) hpoly
      intro j hj
      have hp0 : proj (coeffInVar 0 j p) = 0 :=
        eval_eq_zero_of_avoiding n (proj (coeffInVar 0 j p)) (fun i => S i.succ)
          (fun y hy => hval_zero y hy j hj)
      rw [← hproj_lift (coeffInVar 0 j p) (coeffInVar_support_zero 0 j p), hp0, map_zero]
    rw [hdecomp]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hcoeff_zero j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), zero_mul]

private lemma mvPoly_ext_eval {n : ℕ} {p q : MvPolynomial (Fin n) k}
    (h : ∀ x : Fin n → k, MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  have h0 : p - q = 0 :=
    eval_eq_zero_of_avoiding n (p - q) (fun _ => ∅) (fun x _ => by simp [h x])
  exact sub_eq_zero.mp h0

private lemma X_dvd_of_eval_update_zero {n : ℕ} (v : Fin n) (p : MvPolynomial (Fin n) k)
    (h : ∀ x : Fin n → k, MvPolynomial.eval (Function.update x v 0) p = 0) :
    ∃ q : MvPolynomial (Fin n) k, p = MvPolynomial.X v * q := by
  let N := p.totalDegree
  have hdecomp := sum_coeffInVar_mul_X_pow v p N (support_le_totalDegree v p)
  have hc0 : coeffInVar v 0 p = 0 := by
    apply mvPoly_ext_eval
    intro x
    rw [map_zero, ← coeffInVar_eval_indep v 0 p x 0]
    have hx := h x
    rw [hdecomp, map_sum, Finset.sum_range_succ'] at hx
    have hrest : ∑ j ∈ Finset.range N,
        MvPolynomial.eval (Function.update x v 0) (coeffInVar v (j + 1) p * MvPolynomial.X v ^ (j + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X, Function.update_self,
        zero_pow (Nat.succ_ne_zero j), mul_zero]
    rw [hrest, zero_add, pow_zero, mul_one] at hx
    exact hx
  refine ⟨∑ j ∈ Finset.range N, coeffInVar v (j + 1) p * MvPolynomial.X v ^ j, ?_⟩
  conv_lhs => rw [hdecomp, Finset.sum_range_succ', hc0, pow_zero, mul_one, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ']
  ring

private lemma eq_coeffInVar_zero_of_indep {n : ℕ} (v : Fin n) (p : MvPolynomial (Fin n) k)
    (h : ∀ x : Fin n → k, MvPolynomial.eval x p = MvPolynomial.eval (Function.update x v 0) p) :
    p = coeffInVar v 0 p := by
  apply mvPoly_ext_eval
  intro x
  rw [h x, ← coeffInVar_eval_indep v 0 p x 0]
  let N := p.totalDegree
  have hdecomp := sum_coeffInVar_mul_X_pow v p N (support_le_totalDegree v p)
  conv_lhs => rw [hdecomp]
  rw [map_sum, Finset.sum_range_succ']
  have hrest : ∑ j ∈ Finset.range N,
      MvPolynomial.eval (Function.update x v 0) (coeffInVar v (j + 1) p * MvPolynomial.X v ^ (j + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X, Function.update_self,
      zero_pow (Nat.succ_ne_zero j), mul_zero]
  rw [hrest, zero_add, pow_zero, mul_one]

end PolyTools

/-! ### Section 2: Winkelmann's Free Unipotent Affine-Linear Action on `k^6` -/

section WinkelmannAction

variable (k : Type) [Field k] [CharZero k]

private def winkLin (g : Fin 2 → k) (x : Fin 6 → k) : Fin 6 → k
  | ⟨0, _⟩ => x 0
  | ⟨1, _⟩ => x 1
  | ⟨2, _⟩ => x 2 + g 0 * x 1 + g 1 * x 0
  | ⟨3, _⟩ => x 3 + g 1 * x 1
  | ⟨4, _⟩ => x 4 + g 1 * x 5 + (2 : k)⁻¹ * (g 1) ^ 2 * x 0
  | ⟨5, _⟩ => x 5 + g 1 * x 0

private def winkTrans (g : Fin 2 → k) : Fin 6 → k
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => g 0 + (2 : k)⁻¹ * (g 1) ^ 2
  | ⟨5, _⟩ => g 1

private noncomputable def winkAction : UnipotentAffineAction k 2 6 where
  linPart := winkLin k
  transPart := winkTrans k
  linPart_add g x y := by
    funext i; fin_cases i <;> simp [winkLin] <;> ring
  linPart_smul g c x := by
    funext i; fin_cases i <;> simp [winkLin] <;> ring
  linPart_zero x := by
    funext i; fin_cases i <;> simp [winkLin]
  linPart_comp g₁ g₂ x := by
    funext i; fin_cases i <;> simp [winkLin] <;> ring
  unipotent := ⟨3, fun g x => by
    funext i
    fin_cases i <;> simp [Function.iterate_succ_apply', winkLin]⟩
  transPart_zero := by
    funext i; fin_cases i <;> simp [winkTrans]
  transPart_cocycle g₁ g₂ := by
    funext i; fin_cases i <;> simp [winkLin, winkTrans] <;> ring
  poly_action i := by
    fin_cases i
    · exact ⟨MvPolynomial.X (.inr 0), fun g x => by simp [winkLin, winkTrans]⟩
    · exact ⟨MvPolynomial.X (.inr 1), fun g x => by simp [winkLin, winkTrans]⟩
    · exact ⟨MvPolynomial.X (.inr 2) + MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr 1) +
        MvPolynomial.X (.inl 1) * MvPolynomial.X (.inr 0), fun g x => by simp [winkLin, winkTrans]⟩
    · exact ⟨MvPolynomial.X (.inr 3) + MvPolynomial.X (.inl 1) * MvPolynomial.X (.inr 1),
        fun g x => by simp [winkLin, winkTrans]⟩
    · exact ⟨MvPolynomial.X (.inr 4) + MvPolynomial.X (.inl 1) * MvPolynomial.X (.inr 5) +
        MvPolynomial.C (2 : k)⁻¹ * MvPolynomial.X (.inl 1) ^ 2 * MvPolynomial.X (.inr 0) +
        MvPolynomial.X (.inl 0) + MvPolynomial.C (2 : k)⁻¹ * MvPolynomial.X (.inl 1) ^ 2,
        fun g x => by simp [winkLin, winkTrans]; ring⟩
    · exact ⟨MvPolynomial.X (.inr 5) + MvPolynomial.X (.inl 1) * MvPolynomial.X (.inr 0) +
        MvPolynomial.X (.inl 1), fun g x => by simp [winkLin, winkTrans]⟩

private lemma winkAction_act_coords (g : Fin 2 → k) (x : Fin 6 → k) :
    (winkAction k).act g x 0 = x 0 ∧
    (winkAction k).act g x 1 = x 1 ∧
    (winkAction k).act g x 2 = x 2 + g 0 * x 1 + g 1 * x 0 ∧
    (winkAction k).act g x 3 = x 3 + g 1 * x 1 ∧
    (winkAction k).act g x 4 = x 4 + g 0 + g 1 * x 5 + (2 : k)⁻¹ * (g 1) ^ 2 * (1 + x 0) ∧
    (winkAction k).act g x 5 = x 5 + g 1 * (1 + x 0) := by
  refine ⟨by simp [UnipotentAffineAction.act, winkAction, winkLin, winkTrans],
    by simp [UnipotentAffineAction.act, winkAction, winkLin, winkTrans],
    by simp [UnipotentAffineAction.act, winkAction, winkLin, winkTrans],
    by simp [UnipotentAffineAction.act, winkAction, winkLin, winkTrans],
    by simp [UnipotentAffineAction.act, winkAction, winkLin, winkTrans]; ring,
    by simp [UnipotentAffineAction.act, winkAction, winkLin, winkTrans]; ring⟩

private lemma winkAction_isFree : (winkAction k).IsFree := by
  intro x g hgx
  have hc := winkAction_act_coords k g x
  have h2 : g 0 * x 1 + g 1 * x 0 = 0 := by
    have h := congrFun hgx 2; rw [hc.2.2.1] at h
    have h' : x 2 + (g 0 * x 1 + g 1 * x 0) = x 2 + 0 := by rw [← add_assoc, h, add_zero]
    exact add_left_cancel h'
  have h3 : g 1 * x 1 = 0 := by
    have h := congrFun hgx 3; rw [hc.2.2.2.1] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have h4 : g 0 + g 1 * x 5 + (2 : k)⁻¹ * (g 1) ^ 2 * (1 + x 0) = 0 := by
    have h := congrFun hgx 4; rw [hc.2.2.2.2.1] at h
    have h' : x 4 + (g 0 + g 1 * x 5 + (2 : k)⁻¹ * (g 1) ^ 2 * (1 + x 0)) = x 4 + 0 := by
      calc x 4 + (g 0 + g 1 * x 5 + (2 : k)⁻¹ * (g 1) ^ 2 * (1 + x 0))
          = x 4 + g 0 + g 1 * x 5 + (2 : k)⁻¹ * (g 1) ^ 2 * (1 + x 0) := by ring
        _ = x 4 := h
        _ = x 4 + 0 := (add_zero _).symm
    exact add_left_cancel h'
  have h5 : g 1 * (1 + x 0) = 0 := by
    have h := congrFun hgx 5; rw [hc.2.2.2.2.2] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hg1 : g 1 = 0 := by
    by_contra hne
    have hx1 : x 1 = 0 := (mul_eq_zero.mp h3).resolve_left hne
    have hx0 : 1 + x 0 = 0 := (mul_eq_zero.mp h5).resolve_left hne
    have hx0' : x 0 = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hx0)
    rw [hx1, hx0', mul_zero, zero_add, mul_neg_one, neg_eq_zero] at h2
    exact hne h2
  have hg0 : g 0 = 0 := by
    rw [hg1] at h4
    simpa using h4
  funext i
  fin_cases i
  · exact hg0
  · exact hg1

/-! ### Section 3: The Five Fundamental Invariants & Orbit Separation -/

private noncomputable def invU1 : MvPolynomial (Fin 6) k := MvPolynomial.X 0
private noncomputable def invU2 : MvPolynomial (Fin 6) k := MvPolynomial.X 1
private noncomputable def invU3 : MvPolynomial (Fin 6) k :=
  MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 4
private noncomputable def invU4 : MvPolynomial (Fin 6) k := MvPolynomial.X 3
private noncomputable def invU5 : MvPolynomial (Fin 6) k := MvPolynomial.X 5

private noncomputable def invW1 : MvPolynomial (Fin 6) k :=
  invU2 k * invU5 k - (1 + invU1 k) * invU4 k

private noncomputable def invW2 : MvPolynomial (Fin 6) k :=
  invU2 k * invU3 k - (invU1 k - invW1 k) * invU4 k +
    MvPolynomial.C (2 : k)⁻¹ * (1 + invU1 k) * (invU4 k) ^ 2

private noncomputable def invW3 : MvPolynomial (Fin 6) k :=
  (1 + invU1 k) * invU3 k - invU1 k * invU5 k +
    MvPolynomial.C (2 : k)⁻¹ * invU2 k * (invU5 k) ^ 2

private lemma invU1_mem : invU1 k ∈ (winkAction k).InvRing := by
  intro g x
  have hc := winkAction_act_coords k g x
  simp [invU1, hc.1]

private lemma invU2_mem : invU2 k ∈ (winkAction k).InvRing := by
  intro g x
  have hc := winkAction_act_coords k g x
  simp [invU2, hc.2.1]

private lemma invW1_mem : invW1 k ∈ (winkAction k).InvRing := by
  intro g x
  have hc := winkAction_act_coords k g x
  simp [invW1, invU1, invU2, invU4, invU5, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2.2]
  ring

private lemma invW2_mem : invW2 k ∈ (winkAction k).InvRing := by
  intro g x
  have hc := winkAction_act_coords k g x
  simp [invW2, invW1, invU1, invU2, invU3, invU4, invU5,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  ring

private lemma invW3_mem : invW3 k ∈ (winkAction k).InvRing := by
  intro g x
  have hc := winkAction_act_coords k g x
  simp [invW3, invU1, invU2, invU3, invU5,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  ring

private lemma wink_orbit_separation :
    ∀ x y : Fin 6 → k,
      (∀ f ∈ (winkAction k).InvRing, MvPolynomial.eval x f = MvPolynomial.eval y f) ↔
        (winkAction k).SameOrbit x y := by
  intro x y
  constructor
  · intro hev
    have hu1 : x 0 = y 0 := by simpa [invU1] using hev (invU1 k) (invU1_mem k)
    have hu2 : x 1 = y 1 := by simpa [invU2] using hev (invU2 k) (invU2_mem k)
    have hw1 : x 1 * x 5 - (1 + x 0) * x 3 = y 1 * y 5 - (1 + y 0) * y 3 := by
      simpa [invW1, invU1, invU2, invU4, invU5] using hev (invW1 k) (invW1_mem k)
    have hw2 : x 1 * (x 2 - x 1 * x 4) - (x 0 - (x 1 * x 5 - (1 + x 0) * x 3)) * x 3 +
        (2 : k)⁻¹ * (1 + x 0) * x 3 ^ 2 =
        y 1 * (y 2 - y 1 * y 4) - (y 0 - (y 1 * y 5 - (1 + y 0) * y 3)) * y 3 +
        (2 : k)⁻¹ * (1 + y 0) * y 3 ^ 2 := by
      simpa [invW2, invW1, invU1, invU2, invU3, invU4, invU5] using hev (invW2 k) (invW2_mem k)
    have hw3 : (1 + x 0) * (x 2 - x 1 * x 4) - x 0 * x 5 + (2 : k)⁻¹ * x 1 * x 5 ^ 2 =
        (1 + y 0) * (y 2 - y 1 * y 4) - y 0 * y 5 + (2 : k)⁻¹ * y 1 * y 5 ^ 2 := by
      simpa [invW3, invU1, invU2, invU3, invU4, invU5] using hev (invW3 k) (invW3_mem k)
    by_cases hx1 : x 1 ≠ 0
    · let t : k := (y 3 - x 3) / x 1
      let s : k := y 4 - x 4 - t * x 5 - (2 : k)⁻¹ * t ^ 2 * (1 + x 0)
      refine ⟨(vec2 (s) (t)), ?_⟩
      have hc := winkAction_act_coords k (vec2 (s) (t)) x
      have h5 : x 5 + t * (1 + x 0) = y 5 := by
        apply mul_left_cancel₀ hx1
        rw [← hu1, ← hu2] at hw1
        have hmul : x 1 * t = y 3 - x 3 := mul_div_cancel₀ _ hx1
        have hsub : x 1 * (x 5 + t * (1 + x 0)) - x 1 * y 5 =
            (x 1 * x 5 - (1 + x 0) * x 3 - (x 1 * y 5 - (1 + x 0) * y 3)) +
              (1 + x 0) * (x 1 * t - (y 3 - x 3)) := by ring
        rw [sub_eq_zero.mpr hw1, sub_eq_zero.mpr hmul, mul_zero, add_zero] at hsub
        exact sub_eq_zero.mp hsub
      have h2 : x 2 + s * x 1 + t * x 0 = y 2 := by
        apply mul_left_cancel₀ hx1
        rw [← hu1, ← hu2] at hw1 hw2
        have hmul : x 1 * t = y 3 - x 3 := mul_div_cancel₀ _ hx1
        have hs_mul : x 1 * (x 2 + s * x 1 + t * x 0) =
            x 1 * x 2 + x 1 ^ 2 * (y 4 - x 4) - (y 3 - x 3) * (x 1 * x 5) -
              (2 : k)⁻¹ * (y 3 - x 3) ^ 2 * (1 + x 0) + (y 3 - x 3) * x 0 := by
          dsimp only [s]
          calc x 1 * (x 2 + (y 4 - x 4 - t * x 5 - (2 : k)⁻¹ * t ^ 2 * (1 + x 0)) * x 1 + t * x 0)
              = x 1 * x 2 + x 1 ^ 2 * (y 4 - x 4) - (x 1 * t) * (x 1 * x 5) -
                  (2 : k)⁻¹ * (x 1 * t) ^ 2 * (1 + x 0) + (x 1 * t) * x 0 := by ring
            _ = _ := by rw [hmul]
        have hdiff : x 1 * (x 2 + s * x 1 + t * x 0) - x 1 * y 2 =
            (x 1 * (x 2 - x 1 * x 4) - (x 0 - (x 1 * x 5 - (1 + x 0) * x 3)) * x 3 +
                (2 : k)⁻¹ * (1 + x 0) * x 3 ^ 2 -
              (x 1 * (y 2 - x 1 * y 4) - (x 0 - (x 1 * y 5 - (1 + x 0) * y 3)) * y 3 +
                (2 : k)⁻¹ * (1 + x 0) * y 3 ^ 2)) +
            (-y 3) * (x 1 * x 5 - (1 + x 0) * x 3 - (x 1 * y 5 - (1 + x 0) * y 3)) := by
          rw [hs_mul]; ring
        rw [sub_eq_zero.mpr hw2, sub_eq_zero.mpr hw1] at hdiff
        simp only [mul_zero, add_zero] at hdiff
        exact sub_eq_zero.mp hdiff
      funext i
      fin_cases i
      · simp [hc.1, hu1]
      · simp [hc.2.1, hu2]
      · simp [hc.2.2.1, h2]
      · simp [hc.2.2.2.1, t, div_mul_cancel₀ _ hx1]
      · simp [hc.2.2.2.2.1, s]; ring
      · simp [hc.2.2.2.2.2, h5]
    · push Not at hx1
      by_cases hx0 : 1 + x 0 ≠ 0
      · let t : k := (y 5 - x 5) / (1 + x 0)
        let s : k := y 4 - x 4 - t * x 5 - (2 : k)⁻¹ * t ^ 2 * (1 + x 0)
        refine ⟨(vec2 (s) (t)), ?_⟩
        have hc := winkAction_act_coords k (vec2 (s) (t)) x
        have hy1 : y 1 = 0 := hu2.symm.trans hx1
        have h3 : x 3 = y 3 := by
          apply mul_left_cancel₀ hx0
          rw [hx1, hy1, ← hu1] at hw1
          simp only [zero_mul, zero_sub, neg_inj] at hw1
          exact hw1
        have h2 : x 2 + s * x 1 + t * x 0 = y 2 := by
          apply mul_left_cancel₀ hx0
          rw [hx1, hy1, ← hu1] at hw3
          have hmul : (1 + x 0) * t = y 5 - x 5 := mul_div_cancel₀ _ hx0
          have hdiff : (1 + x 0) * (x 2 + s * 0 + t * x 0) - (1 + x 0) * y 2 =
              ((1 + x 0) * (x 2 - 0 * x 4) - x 0 * x 5 + (2 : k)⁻¹ * 0 * x 5 ^ 2 -
                ((1 + x 0) * (y 2 - 0 * y 4) - x 0 * y 5 + (2 : k)⁻¹ * 0 * y 5 ^ 2)) +
              x 0 * ((1 + x 0) * t - (y 5 - x 5)) := by ring
          rw [sub_eq_zero.mpr hw3, sub_eq_zero.mpr hmul, mul_zero, add_zero] at hdiff
          rw [hx1]
          exact sub_eq_zero.mp (by simpa using hdiff)
        funext i
        fin_cases i
        · simp [hc.1, hu1]
        · simp [hc.2.1, hu2]
        · simp [hc.2.2.1, h2]
        · simp [hc.2.2.2.1, hx1, h3]
        · simp [hc.2.2.2.2.1, s]; ring
        · simp [hc.2.2.2.2.2, t, div_mul_cancel₀ _ hx0]
      · push Not at hx0
        have hx0' : x 0 = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hx0)
        have hy0' : y 0 = -1 := hu1.symm.trans hx0'
        have hy1' : y 1 = 0 := hu2.symm.trans hx1
        have h3 : x 3 = y 3 := by
          rw [hx0', hy0', hx1, hy1'] at hw2
          simpa using hw2
        have h5 : x 5 = y 5 := by
          rw [hx0', hy0', hx1, hy1'] at hw3
          simpa using hw3
        let t : k := x 2 - y 2
        let s : k := y 4 - x 4 - t * x 5
        refine ⟨(vec2 (s) (t)), ?_⟩
        have hc := winkAction_act_coords k (vec2 (s) (t)) x
        funext i
        fin_cases i
        · simp [hc.1, hu1]
        · simp [hc.2.1, hu2]
        · simp [hc.2.2.1, hx1, hx0', t]
        · simp [hc.2.2.2.1, hx1, h3]
        · simp [hc.2.2.2.2.1, hx0, s]; ring
        · simp [hc.2.2.2.2.2, hx0, h5]
  · rintro ⟨g, rfl⟩ f hf
    exact (hf g x).symm

/-! ### Section 4: Exact Invariant Ring Theorem (`InvRing = k[u₁, u₂, w₁, w₂, w₃]`) -/

private noncomputable def redW1 : MvPolynomial (Fin 5) k :=
  MvPolynomial.X 1 * MvPolynomial.X 4 - (1 + MvPolynomial.X 0) * MvPolynomial.X 3

private noncomputable def redW2 : MvPolynomial (Fin 5) k :=
  MvPolynomial.X 1 * MvPolynomial.X 2 - (MvPolynomial.X 0 - redW1 k) * MvPolynomial.X 3 +
    MvPolynomial.C (2 : k)⁻¹ * (1 + MvPolynomial.X 0) * (MvPolynomial.X 3) ^ 2

private noncomputable def redW3 : MvPolynomial (Fin 5) k :=
  (1 + MvPolynomial.X 0) * MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 4 +
    MvPolynomial.C (2 : k)⁻¹ * MvPolynomial.X 1 * (MvPolynomial.X 4) ^ 2

private noncomputable def redInvMap : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k :=
  MvPolynomial.aeval (vec5 (MvPolynomial.X 0) (MvPolynomial.X 1) (redW1 k) (redW2 k) (redW3 k))

private noncomputable def quadricPoly : MvPolynomial (Fin 3) k :=
  (1 + MvPolynomial.X 0) * MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X 1) ^ 2

private lemma redInv_quadric_rel :
    (1 + MvPolynomial.X 0) * redW2 k - MvPolynomial.X 1 * redW3 k =
      MvPolynomial.X 0 * redW1 k - MvPolynomial.C (2 : k)⁻¹ * (redW1 k) ^ 2 := by
  apply mvPoly_ext_eval
  intro x
  simp [redW1, redW2, redW3]
  ring

open Classical in
private lemma quadric_dvd_aux :
    ∀ (m : ℕ) (Q : MvPolynomial (Fin 3) k),
      (∀ s ∈ Q.support, s 2 ≤ m) →
      (∀ S u : k, MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2)) Q = 0) →
      ∃ A : MvPolynomial (Fin 3) k, Q = quadricPoly k * A
  | 0, Q, hm, hvan => by
    refine ⟨0, ?_⟩
    rw [mul_zero]
    have hQ0 : Q = coeffInVar (2 : Fin 3) 0 Q := by
      have hdec := sum_coeffInVar_mul_X_pow (2 : Fin 3) Q 0 hm
      simpa using hdec
    apply eval_eq_zero_of_avoiding 3 Q (fun i => if i = 0 then {-1} else ∅)
    intro x hx
    have hx0 : x 0 + 1 ≠ 0 := by
      have hne : x 0 ≠ -1 := by simpa using hx 0
      intro heq
      exact hne (eq_neg_of_add_eq_zero_left heq)
    let S : k := x 0 + 1
    let u : k := -(x 1) / S
    have hpt := hvan S u
    have hS1 : S - 1 = x 0 := by dsimp only [S]; ring
    have hSu : -S * u = x 1 := by
      dsimp only [u]
      rw [neg_mul, mul_div_cancel₀ _ hx0, neg_neg]
    have heq_vec : Function.update x 2 (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) =
        (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2)) := by
      funext i
      fin_cases i
      · simp [hS1]
      · simp [hSu]
      · simp
    rw [hQ0, ← coeffInVar_eval_indep (2 : Fin 3) 0 Q x (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2),
      heq_vec, ← hQ0]
    exact hpt
  | m + 1, Q, hm, hvan => by
    let c : ℕ → MvPolynomial (Fin 3) k := fun j => coeffInVar (2 : Fin 3) j Q
    have hdec : Q = ∑ j ∈ Finset.range (m + 2), c j * (MvPolynomial.X 2) ^ j :=
      sum_coeffInVar_mul_X_pow (2 : Fin 3) Q (m + 1) hm
    -- Step A: Show (1 + X 0) divides c (m + 1)
    have hcm_van : ∀ S w₁ : k,
        MvPolynomial.eval (vec3 (S - 1) (w₁) (0)) (c (m + 1)) * (-(w₁ + (2 : k)⁻¹ * w₁ ^ 2)) ^ (m + 1) = 0 →
        S = 0 → MvPolynomial.eval (vec3 (-1) (w₁) (0)) (c (m + 1)) * (-(w₁ + (2 : k)⁻¹ * w₁ ^ 2)) ^ (m + 1) = 0 := by
      intro S w₁ h hS; subst hS; simpa using h
    -- Construct the cleared polynomial in Fin 2 (variables S, w₁)
    let P : MvPolynomial (Fin 2) k :=
      ∑ j ∈ Finset.range (m + 2),
        (MvPolynomial.aeval (vec3 (MvPolynomial.X 0 - 1) (MvPolynomial.X 1) ((0 : MvPolynomial (Fin 2) k))) (c j)) *
          (MvPolynomial.X 0) ^ (m + 1 - j) *
          ((MvPolynomial.X 0 - 1) * MvPolynomial.X 1 - MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X 1) ^ 2) ^ j
    have hP_zero : P = 0 := by
      apply eval_eq_zero_of_avoiding 2 P (fun i => if i = 0 then {0} else ∅)
      intro y hy
      have hy0 : y 0 ≠ 0 := by simpa using hy 0
      let S := y 0
      let w₁ := y 1
      let u := -w₁ / S
      have hSu : -S * u = w₁ := by
        dsimp only [u]
        rw [neg_mul, mul_div_cancel₀ _ hy0, neg_neg]
      have hval2 : -(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2 =
          ((S - 1) * w₁ - (2 : k)⁻¹ * w₁ ^ 2) / S := by
        apply mul_left_cancel₀ hy0
        rw [mul_div_cancel₀ _ hy0]
        have hSu' : S * u = -w₁ := by rw [← neg_eq_iff_eq_neg, ← neg_mul]; exact hSu
        have hdiff : S * (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) =
            -(S - 1) * (S * u) - (2 : k)⁻¹ * (S * u) ^ 2 := by ring
        rw [hdiff, hSu']; ring
      have hpt := hvan S u
      rw [hdec, map_sum] at hpt
      have hmul : S ^ (m + 1) * ∑ j ∈ Finset.range (m + 2),
          MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2))
            (c j * MvPolynomial.X 2 ^ j) = 0 := by
        rw [hpt, mul_zero]
      rw [Finset.mul_sum] at hmul
      have hevalP : MvPolynomial.eval y P =
          ∑ j ∈ Finset.range (m + 2),
            S ^ (m + 1) * MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2))
              (c j * MvPolynomial.X 2 ^ j) := by
        dsimp only [P]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X,
          MvPolynomial.eval_pow, MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_sub,
          MvPolynomial.eval_X, map_one, MvPolynomial.eval_X, MvPolynomial.eval_mul,
          MvPolynomial.eval_C, MvPolynomial.eval_pow, MvPolynomial.eval_X]
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X]
        have hcj : MvPolynomial.eval y
            (MvPolynomial.aeval (vec3 (MvPolynomial.X 0 - 1) (MvPolynomial.X 1) ((0 : MvPolynomial (Fin 2) k))) (c j)) =
            MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2)) (c j) := by
          rw [eval_aeval_eq]
          have hvec : (fun i : Fin 3 => MvPolynomial.eval y
              ((vec3 (MvPolynomial.X 0 - 1) (MvPolynomial.X 1) ((0 : MvPolynomial (Fin 2) k))) i)) =
              Function.update (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2)) 2 0 := by
            funext i; fin_cases i
            · simp [S]
            · simp [w₁, hSu]
            · simp
          have h1 : MvPolynomial.eval
              (fun i : Fin 3 => MvPolynomial.eval y
                ((vec3 (MvPolynomial.X 0 - 1) (MvPolynomial.X 1) ((0 : MvPolynomial (Fin 2) k))) i)) (c j) =
              MvPolynomial.eval
                (Function.update (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2)) 2 0) (c j) := by
            rw [hvec]
          rw [h1, coeffInVar_eval_indep]
        rw [hcj]
        have hpow_split : S ^ (m + 1) = S ^ (m + 1 - j) * S ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hj']
        simp only [vec3_2]
        conv_rhs => arg 2; arg 2; rw [hval2, div_pow]
        rw [hpow_split]
        have hSj : S ^ j ≠ 0 := pow_ne_zero j hy0
        have hmul : S ^ j * (((S - 1) * w₁ - (2 : k)⁻¹ * w₁ ^ 2) ^ j / S ^ j) =
            ((S - 1) * w₁ - (2 : k)⁻¹ * w₁ ^ 2) ^ j := mul_div_cancel₀ _ hSj
        change MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2)) (c j) *
              S ^ (m + 1 - j) * ((S - 1) * w₁ - (2 : k)⁻¹ * w₁ ^ 2) ^ j = _
        calc MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2)) (c j) *
              S ^ (m + 1 - j) * ((S - 1) * w₁ - (2 : k)⁻¹ * w₁ ^ 2) ^ j
            = MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2)) (c j) *
                S ^ (m + 1 - j) * (S ^ j * (((S - 1) * w₁ - (2 : k)⁻¹ * w₁ ^ 2) ^ j / S ^ j)) := by
              rw [hmul]
          _ = S ^ (m + 1 - j) * S ^ j *
                (MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2)) (c j) *
                  (((S - 1) * w₁ - (2 : k)⁻¹ * w₁ ^ 2) ^ j / S ^ j)) := by ring
      rw [hevalP, hmul]
    -- Evaluate P = 0 at y = (vec2 (0) (w₁)) to get c (m + 1) vanishes at X 0 = -1
    have hcm_at_neg1 : ∀ x : Fin 3 → k,
        MvPolynomial.eval (Function.update x 0 (-1)) (c (m + 1)) = 0 := by
      -- First prove for x 1 ∉ {0, -2}, then by polynomial vanishing for all x
      have hcm_avoid : ∀ x : Fin 3 → k,
          (∀ i : Fin 3, x i ∉ (if i = 1 then ({0, -2} : Finset k) else ∅)) →
          MvPolynomial.eval (Function.update x 0 (-1)) (c (m + 1)) = 0 := by
        intro x hx
        have hx1_0 : x 1 ≠ 0 := by
          have := hx 1; simp at this; exact this.1
        have hx1_2 : x 1 ≠ -2 := by
          have := hx 1; simp at this; exact this.2
        have hP0 := congrArg (MvPolynomial.eval (vec2 (0) (x 1))) hP_zero
        rw [map_zero] at hP0
        dsimp only [P] at hP0
        rw [map_sum, Finset.sum_range_succ] at hP0
        have hprev : ∑ j ∈ Finset.range (m + 1),
            MvPolynomial.eval (vec2 (0) (x 1))
              ((MvPolynomial.aeval (vec3 (MvPolynomial.X 0 - 1) (MvPolynomial.X 1) ((0 : MvPolynomial (Fin 2) k))) (c j)) *
                MvPolynomial.X 0 ^ (m + 1 - j) *
                ((MvPolynomial.X 0 - 1) * MvPolynomial.X 1 - MvPolynomial.C (2 : k)⁻¹ * MvPolynomial.X 1 ^ 2) ^ j) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hj' : j < m + 1 := Finset.mem_range.mp hj
          rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X]
          simp [zero_pow (by omega : m + 1 - j ≠ 0)]
        rw [hprev, zero_add] at hP0
        simp only [Nat.sub_self, pow_zero, mul_one, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
          MvPolynomial.eval_sub, MvPolynomial.eval_X, map_one, MvPolynomial.eval_C,
          vec2_0, vec2_1, zero_sub] at hP0
        have hfac_ne : (-1 * x 1 - (2 : k)⁻¹ * x 1 ^ 2) ^ (m + 1) ≠ 0 := by
          apply pow_ne_zero
          intro heq
          have h2ne : (2 : k) ≠ 0 := two_ne_zero
          have hprod : x 1 * (x 1 + 2) = 0 := by
            have h2 := congrArg (fun z => -2 * z) heq
            have hinv : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ h2ne
            have hlhs : -2 * (-1 * x 1 - (2 : k)⁻¹ * x 1 ^ 2) =
                2 * x 1 + (2 * (2 : k)⁻¹) * x 1 ^ 2 := by ring
            rw [hlhs, hinv, one_mul, mul_zero] at h2
            calc x 1 * (x 1 + 2) = 2 * x 1 + x 1 ^ 2 := by ring
              _ = 0 := h2
          rcases mul_eq_zero.mp hprod with h0 | h2
          · exact hx1_0 h0
          · exact hx1_2 (eq_neg_of_add_eq_zero_left h2)
        have hzero := (mul_eq_zero.mp hP0).resolve_right hfac_ne
        rw [eval_aeval_eq] at hzero
        have hvec : (fun i : Fin 3 => MvPolynomial.eval (vec2 (0) (x 1))
            ((vec3 (MvPolynomial.X 0 - 1) (MvPolynomial.X 1) ((0 : MvPolynomial (Fin 2) k))) i)) =
            Function.update (Function.update x 0 (-1)) 2 0 := by
          funext i; fin_cases i <;> simp
        have h1 : MvPolynomial.eval
            (fun i : Fin 3 => MvPolynomial.eval (vec2 (0) (x 1))
              ((vec3 (MvPolynomial.X 0 - 1) (MvPolynomial.X 1) ((0 : MvPolynomial (Fin 2) k))) i)) (c (m + 1)) =
            MvPolynomial.eval (Function.update (Function.update x 0 (-1)) 2 0) (c (m + 1)) := by
          rw [hvec]
        rw [h1, coeffInVar_eval_indep] at hzero
        exact hzero
      -- Deduce for all x by polynomial vanishing of shifted c (m + 1)
      let cm_neg1 : MvPolynomial (Fin 3) k :=
        MvPolynomial.aeval (vec3 ((-1 : MvPolynomial (Fin 3) k)) (MvPolynomial.X 1) (MvPolynomial.X 2)) (c (m + 1))
      have hcm_eq : cm_neg1 = 0 := by
        apply eval_eq_zero_of_avoiding 3 cm_neg1 (fun i => if i = 1 then {0, -2} else ∅)
        intro x hx
        dsimp only [cm_neg1]
        rw [eval_aeval_eq]
        have hvec : (fun i : Fin 3 => MvPolynomial.eval x
            ((vec3 ((-1 : MvPolynomial (Fin 3) k)) (MvPolynomial.X 1) (MvPolynomial.X 2)) i)) =
            Function.update x 0 (-1) := by
          funext i; fin_cases i <;> simp
        have h1 : MvPolynomial.eval
            (fun i : Fin 3 => MvPolynomial.eval x
              ((vec3 ((-1 : MvPolynomial (Fin 3) k)) (MvPolynomial.X 1) (MvPolynomial.X 2)) i)) (c (m + 1)) =
            MvPolynomial.eval (Function.update x 0 (-1)) (c (m + 1)) := by
          rw [hvec]
        rw [h1]
        exact hcm_avoid x hx
      intro x
      have hx0 := congrArg (MvPolynomial.eval x) hcm_eq
      rw [map_zero] at hx0
      dsimp only [cm_neg1] at hx0
      rw [eval_aeval_eq] at hx0
      have hvec : (fun i : Fin 3 => MvPolynomial.eval x
          ((vec3 ((-1 : MvPolynomial (Fin 3) k)) (MvPolynomial.X 1) (MvPolynomial.X 2)) i)) =
          Function.update x 0 (-1) := by
        funext i; fin_cases i <;> simp
      have h1 : MvPolynomial.eval
          (fun i : Fin 3 => MvPolynomial.eval x
            ((vec3 ((-1 : MvPolynomial (Fin 3) k)) (MvPolynomial.X 1) (MvPolynomial.X 2)) i)) (c (m + 1)) =
          MvPolynomial.eval (Function.update x 0 (-1)) (c (m + 1)) := by
        rw [hvec]
      rw [← h1]
      exact hx0
    -- Shift X 0 -> X 0 - 1 to factor out (1 + X 0) from c (m + 1)
    let shFwd : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
      MvPolynomial.aeval (vec3 (MvPolynomial.X 0 - 1) (MvPolynomial.X 1) (MvPolynomial.X 2))
    let shBwd : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
      MvPolynomial.aeval (vec3 (MvPolynomial.X 0 + 1) (MvPolynomial.X 1) (MvPolynomial.X 2))
    have hsh_inv : ∀ p : MvPolynomial (Fin 3) k, shBwd (shFwd p) = p := by
      intro p
      apply mvPoly_ext_eval
      intro x
      have hev : ∀ q : MvPolynomial (Fin 3) k,
          MvPolynomial.eval x (shBwd q) = MvPolynomial.eval (Function.update x 0 (x 0 + 1)) q := by
        intro q
        dsimp only [shBwd]
        rw [eval_aeval_eq]
        have hv : (fun i : Fin 3 => MvPolynomial.eval x
            ((vec3 (MvPolynomial.X 0 + 1) (MvPolynomial.X 1) (MvPolynomial.X 2)) i)) =
            Function.update x 0 (x 0 + 1) := by
          funext i; fin_cases i <;> simp
        rw [hv]
      have hev2 : ∀ y : Fin 3 → k, ∀ q : MvPolynomial (Fin 3) k,
          MvPolynomial.eval y (shFwd q) = MvPolynomial.eval (Function.update y 0 (y 0 - 1)) q := by
        intro y q
        dsimp only [shFwd]
        rw [eval_aeval_eq]
        have hv : (fun i : Fin 3 => MvPolynomial.eval y
            ((vec3 (MvPolynomial.X 0 - 1) (MvPolynomial.X 1) (MvPolynomial.X 2)) i)) =
            Function.update y 0 (y 0 - 1) := by
          funext i; fin_cases i <;> simp
        rw [hv]
      rw [hev, hev2]
      congr 2
      funext i; fin_cases i <;> simp
    have hshFwd_eval : ∀ (y : Fin 3 → k) (p : MvPolynomial (Fin 3) k),
        MvPolynomial.eval y (shFwd p) = MvPolynomial.eval (Function.update y 0 (y 0 - 1)) p := by
      intro y p
      dsimp only [shFwd]
      rw [eval_aeval_eq]
      have hv : (fun i : Fin 3 => MvPolynomial.eval y
          ((vec3 (MvPolynomial.X 0 - 1) (MvPolynomial.X 1) (MvPolynomial.X 2)) i)) =
          Function.update y 0 (y 0 - 1) := by
        funext i; fin_cases i <;> simp
      rw [hv]
    rcases X_dvd_of_eval_update_zero 0 (shFwd (c (m + 1))) (fun x => by
      rw [hshFwd_eval]
      have hupd : Function.update (Function.update x 0 0) 0 (Function.update x 0 0 0 - 1) =
          Function.update x 0 (-1) := by
        funext i; fin_cases i <;> simp
      rw [hupd]
      exact hcm_at_neg1 x) with ⟨q₀, hq₀⟩
    let q : MvPolynomial (Fin 3) k := coeffInVar (2 : Fin 3) 0 (shBwd q₀)
    have hcm_fac : c (m + 1) = (1 + MvPolynomial.X 0) * q := by
      have h1 : c (m + 1) = (1 + MvPolynomial.X 0) * shBwd q₀ := by
        have := congrArg shBwd hq₀
        rw [hsh_inv, map_mul] at this
        simpa [shBwd, add_comm] using this
      have h2 : shBwd q₀ = q := by
        apply eq_coeffInVar_zero_of_indep (2 : Fin 3)
        intro x
        have hev_bwd : ∀ y : Fin 3 → k,
            MvPolynomial.eval y (shBwd q₀) = MvPolynomial.eval (Function.update y 0 (y 0 + 1)) q₀ := by
          intro y
          dsimp only [shBwd]
          rw [eval_aeval_eq]
          have hv : (fun i : Fin 3 => MvPolynomial.eval y
              ((vec3 (MvPolynomial.X 0 + 1) (MvPolynomial.X 1) (MvPolynomial.X 2)) i)) =
              Function.update y 0 (y 0 + 1) := by
            funext i; fin_cases i <;> simp
          rw [hv]
        -- Show shBwd q₀ doesn't depend on X 2 since (1 + X 0) * shBwd q₀ = c (m + 1) doesn't
        have hdiff : (1 + MvPolynomial.X 0) * (shBwd q₀ - coeffInVar (2 : Fin 3) 0 (shBwd q₀)) = 0 := by
          apply mvPoly_ext_eval
          intro y
          rw [map_zero, MvPolynomial.eval_mul, MvPolynomial.eval_sub,
            ← coeffInVar_eval_indep (2 : Fin 3) 0 (shBwd q₀) y 0]
          have hA : MvPolynomial.eval y ((1 + MvPolynomial.X 0) * shBwd q₀) =
              MvPolynomial.eval (Function.update y 2 0) ((1 + MvPolynomial.X 0) * shBwd q₀) := by
            rw [← h1]
            exact (coeffInVar_eval_indep (2 : Fin 3) (m + 1) Q y 0).symm
          have hB : MvPolynomial.eval (Function.update y 2 0) (coeffInVar (2 : Fin 3) 0 (shBwd q₀)) =
              MvPolynomial.eval (Function.update y 2 0) (shBwd q₀) := by
            have hdecq := sum_coeffInVar_mul_X_pow (2 : Fin 3) (shBwd q₀) (shBwd q₀).totalDegree
              (support_le_totalDegree 2 (shBwd q₀))
            conv_rhs => rw [hdecq]
            rw [map_sum, Finset.sum_range_succ']
            have hrest : ∑ j ∈ Finset.range (shBwd q₀).totalDegree,
                MvPolynomial.eval (Function.update y 2 0)
                  (coeffInVar 2 (j + 1) (shBwd q₀) * MvPolynomial.X 2 ^ (j + 1)) = 0 := by
              apply Finset.sum_eq_zero
              intro j _
              rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X,
                Function.update_self, zero_pow (Nat.succ_ne_zero j), mul_zero]
            rw [hrest, zero_add, pow_zero, mul_one]
          rw [hB]
          simp only [MvPolynomial.eval_mul, MvPolynomial.eval_add, map_one,
            MvPolynomial.eval_X, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)] at hA ⊢
          rw [mul_sub, sub_eq_zero]
          exact hA
        have h1ne : (1 + MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) k) ≠ 0 := by
          intro h0
          have := congrArg (MvPolynomial.eval (0 : Fin 3 → k)) h0
          simp at this
        have hsub0 := (mul_eq_zero.mp hdiff).resolve_left h1ne
        have hEq := sub_eq_zero.mp hsub0
        rw [hEq, coeffInVar_eval_indep]
      rw [h1, h2]
    -- Step B: Subtract quadricPoly * (q * X 2 ^ m) to drop X 2-degree to ≤ m!
    let Q' : MvPolynomial (Fin 3) k := Q - quadricPoly k * (q * MvPolynomial.X 2 ^ m)
    have hQ'_deg : ∀ s ∈ Q'.support, s 2 ≤ m := by
      have hQ'_eq : Q' = (∑ j ∈ Finset.range (m + 1), c j * MvPolynomial.X 2 ^ j) -
          (-MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C (2 : k)⁻¹ * MvPolynomial.X 1 ^ 2) *
            q * MvPolynomial.X 2 ^ m := by
        dsimp only [Q', quadricPoly]
        rw [hdec, Finset.sum_range_succ, hcm_fac, pow_succ]
        ring
      have hsupp_zero_q : ∀ s ∈ q.support, s 2 = 0 := coeffInVar_support_zero 2 0 (shBwd q₀)
      have hsupp_bound : ∀ (p₁ p₂ : MvPolynomial (Fin 3) k),
          (∀ s ∈ p₁.support, s 2 ≤ m) → (∀ s ∈ p₂.support, s 2 ≤ m) →
          ∀ s ∈ (p₁ - p₂).support, s 2 ≤ m := by
        intro p₁ p₂ h₁ h₂ s hs
        rw [sub_eq_add_neg] at hs
        rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hs1 | hs2
        · exact h₁ s hs1
        · rw [MvPolynomial.support_neg] at hs2
          exact h₂ s hs2
      have hsupp_mul : ∀ (p₁ p₂ : MvPolynomial (Fin 3) k) (a b : ℕ),
          (∀ s ∈ p₁.support, s 2 ≤ a) → (∀ s ∈ p₂.support, s 2 ≤ b) →
          ∀ s ∈ (p₁ * p₂).support, s 2 ≤ a + b := by
        intro p₁ p₂ a b h₁ h₂ s hs
        rcases Finset.mem_add.mp (MvPolynomial.support_mul p₁ p₂ hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
        exact Nat.add_le_add (h₁ s₁ hs₁) (h₂ s₂ hs₂)
      have hsupp_sum : ∀ s ∈ (∑ j ∈ Finset.range (m + 1), c j * MvPolynomial.X 2 ^ j).support,
          s 2 ≤ m := by
        intro s hs
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hs) with ⟨j, hj, hsj⟩
        have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hle := hsupp_mul (c j) (MvPolynomial.X 2 ^ j) 0 j
          (fun t ht => by rw [coeffInVar_support_zero 2 j Q t ht])
          (fun t ht => by
            rw [MvPolynomial.X_pow_eq_monomial] at ht
            have ht' := MvPolynomial.support_monomial_subset ht
            rw [Finset.mem_singleton.mp ht']
            simp)
          s hsj
        omega
      have hsupp_poly0 : ∀ s ∈ (-MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 +
          MvPolynomial.C (2 : k)⁻¹ * MvPolynomial.X 1 ^ 2).support, s 2 ≤ 0 := by
        intro s hs
        rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hs1 | hs2
        · have h1 : ∀ t ∈ (-MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) k).support, t 2 ≤ 0 := by
            intro t ht
            rw [MvPolynomial.support_neg, MvPolynomial.support_X] at ht
            rw [Finset.mem_singleton.mp ht]
            simp
          have h2 : ∀ t ∈ (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) k).support, t 2 ≤ 0 := by
            intro t ht
            rw [MvPolynomial.support_X] at ht
            rw [Finset.mem_singleton.mp ht]
            simp
          exact hsupp_mul _ _ 0 0 h1 h2 s hs1
        · have h1 : ∀ t ∈ (MvPolynomial.C (2 : k)⁻¹ : MvPolynomial (Fin 3) k).support, t 2 ≤ 0 := by
            intro t ht
            have ht0 : t = 0 := by
              by_contra hne
              have hc := MvPolynomial.mem_support_iff.mp ht
              rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at hc
              exact hc rfl
            rw [ht0]
            simp
          have h2 : ∀ t ∈ (MvPolynomial.X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) k).support, t 2 ≤ 0 := by
            intro t ht
            rw [MvPolynomial.X_pow_eq_monomial] at ht
            rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)]
            simp
          exact hsupp_mul _ _ 0 0 h1 h2 s hs2
      have hsupp_rhs : ∀ s ∈ ((-MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 +
          MvPolynomial.C (2 : k)⁻¹ * MvPolynomial.X 1 ^ 2) * q * MvPolynomial.X 2 ^ m).support,
          s 2 ≤ m := by
        intro s hs
        have h0q : ∀ t ∈ ((-MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 +
            MvPolynomial.C (2 : k)⁻¹ * MvPolynomial.X 1 ^ 2) * q).support, t 2 ≤ 0 :=
          hsupp_mul _ _ 0 0 hsupp_poly0 (fun t ht => by rw [hsupp_zero_q t ht])
        have hxm : ∀ t ∈ (MvPolynomial.X (2 : Fin 3) ^ m : MvPolynomial (Fin 3) k).support, t 2 ≤ m := by
          intro t ht
          rw [MvPolynomial.X_pow_eq_monomial] at ht
          rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)]
          simp
        simpa using hsupp_mul _ _ 0 m h0q hxm s hs
      rw [hQ'_eq]
      exact hsupp_bound _ _ hsupp_sum hsupp_rhs
    have hQ'_van : ∀ S u : k,
        MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2)) Q' = 0 := by
      intro S u
      dsimp only [Q']
      rw [MvPolynomial.eval_sub, hvan S u, zero_sub, neg_eq_zero, MvPolynomial.eval_mul]
      have hquad0 : MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2))
          (quadricPoly k) = 0 := by
        simp [quadricPoly]; ring
      rw [hquad0, zero_mul]
    rcases quadric_dvd_aux m Q' hQ'_deg hQ'_van with ⟨A', hA'⟩
    refine ⟨A' + q * MvPolynomial.X 2 ^ m, ?_⟩
    have : Q = Q' + quadricPoly k * (q * MvPolynomial.X 2 ^ m) := by dsimp only [Q']; ring
    rw [this, hA']
    ring

private lemma quadric_dvd (Q : MvPolynomial (Fin 3) k)
    (hvan : ∀ S u : k, MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2)) Q = 0) :
    ∃ A : MvPolynomial (Fin 3) k, Q = quadricPoly k * A :=
  quadric_dvd_aux k Q.totalDegree Q (support_le_totalDegree 2 Q) hvan

private lemma redInvMap_kernel_vanishes_at_missing (P : MvPolynomial (Fin 5) k)
    (h0 : redInvMap k P = 0) :
    MvPolynomial.eval (vec5 (-1) (0) (-2) (0) (0)) P = 0 := by
  let N := P.totalDegree
  have hdec1 := sum_coeffInVar_mul_X_pow (1 : Fin 5) P N (support_le_totalDegree 1 P)
  -- Since X 1 evaluates to 0 at (vec5 (-1) (0) (-2) (0) (0)), only P₀ = coeffInVar 1 0 P matters
  let P₀ : MvPolynomial (Fin 5) k := coeffInVar (1 : Fin 5) 0 P
  have hevP : MvPolynomial.eval (vec5 (-1) (0) (-2) (0) (0)) P = MvPolynomial.eval (vec5 (-1) (0) (-2) (0) (0)) P₀ := by
    conv_lhs => rw [hdec1]
    rw [map_sum, Finset.sum_range_succ']
    have hrest : ∑ j ∈ Finset.range N,
        MvPolynomial.eval (vec5 (-1) (0) (-2) (0) (0)) (coeffInVar 1 (j + 1) P * MvPolynomial.X 1 ^ (j + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [zero_pow (Nat.succ_ne_zero j)]
    rw [hrest, zero_add, pow_zero, mul_one]
  rw [hevP]
  -- Split P₀ in variable 4 (W₃)
  let M := P₀.totalDegree
  have hdec4 := sum_coeffInVar_mul_X_pow (4 : Fin 5) P₀ M (support_le_totalDegree 4 P₀)
  rw [hdec4, map_sum, Finset.sum_range_succ']
  have hrest4 : ∑ j ∈ Finset.range M,
      MvPolynomial.eval (vec5 (-1) (0) (-2) (0) (0)) (coeffInVar 4 (j + 1) P₀ * MvPolynomial.X 4 ^ (j + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [zero_pow (Nat.succ_ne_zero j)]
  rw [hrest4, zero_add, pow_zero, mul_one]
  -- Let Q₃ be the Fin 3 projection of coeffInVar 4 0 P₀ (mapping (0, 2, 3) -> (0, 1, 2))
  let to3 : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval (vec5 (MvPolynomial.X 0) ((0 : MvPolynomial (Fin 3) k)) (MvPolynomial.X 1) (MvPolynomial.X 2) ((0 : MvPolynomial (Fin 3) k)))
  -- Wait: P₀ vanishes when evaluated at (u₁, 0, w₁|₀, w₂|₀, w₃|₀)
  have hP₀_van : ∀ S u v : k,
      MvPolynomial.eval (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (v)) P₀ = 0 := by
    intro S u v
    by_cases hS : S = 0
    · subst hS
      -- At S = 0 (u₁ = -1), u₂ = 0, w₃|₀ = (1 + (-1)) * u₃ - (-1) * u₅ = u₅ = v!
      have hpt := congrArg (MvPolynomial.eval (vec5 (-1) (0) (0) (u) (v))) h0
      rw [map_zero] at hpt
      dsimp only [redInvMap] at hpt
      rw [eval_aeval_eq] at hpt
      have hvec : (fun i : Fin 5 => MvPolynomial.eval (vec5 (-1) (0) (0) (u) (v))
          ((vec5 (MvPolynomial.X 0) (MvPolynomial.X 1) (redW1 k) (redW2 k) (redW3 k)) i)) =
          (vec5 ((0 : k) - 1) (0) (-(0 : k) * u) (-((0 : k) - 1) * u - (2 : k)⁻¹ * 0 * u ^ 2) (v)) := by
        funext i; fin_cases i <;> simp [redW1, redW2, redW3]
      have h1 : MvPolynomial.eval
          (fun i : Fin 5 => MvPolynomial.eval (vec5 (-1) (0) (0) (u) (v))
            ((vec5 (MvPolynomial.X 0) (MvPolynomial.X 1) (redW1 k) (redW2 k) (redW3 k)) i)) P =
          MvPolynomial.eval
            (vec5 ((0 : k) - 1) (0) (-(0 : k) * u) (-((0 : k) - 1) * u - (2 : k)⁻¹ * 0 * u ^ 2) (v)) P := by
        rw [hvec]
      rw [h1] at hpt
      -- P and P₀ agree whenever coordinate 1 is 0!
      have hPP₀ : MvPolynomial.eval
          (vec5 ((0 : k) - 1) (0) (-(0 : k) * u) (-((0 : k) - 1) * u - (2 : k)⁻¹ * 0 * u ^ 2) (v)) P =
          MvPolynomial.eval
            (vec5 ((0 : k) - 1) (0) (-(0 : k) * u) (-((0 : k) - 1) * u - (2 : k)⁻¹ * 0 * u ^ 2) (v)) P₀ := by
        conv_lhs => rw [hdec1]
        rw [map_sum, Finset.sum_range_succ']
        have hr : ∑ j ∈ Finset.range N, MvPolynomial.eval
            (vec5 ((0 : k) - 1) (0) (-(0 : k) * u) (-((0 : k) - 1) * u - (2 : k)⁻¹ * 0 * u ^ 2) (v))
            (coeffInVar 1 (j + 1) P * MvPolynomial.X 1 ^ (j + 1)) = 0 := by
          apply Finset.sum_eq_zero; intro j _; simp [zero_pow (Nat.succ_ne_zero j)]
        rw [hr, zero_add, pow_zero, mul_one]
      rw [← hPP₀]; exact hpt
    · -- S ≠ 0: pick u₃ = v / S, u₅ = 0
      have hpt := congrArg (MvPolynomial.eval (vec5 (S - 1) (0) (v / S) (u) (0))) h0
      rw [map_zero] at hpt
      dsimp only [redInvMap] at hpt
      rw [eval_aeval_eq] at hpt
      have hvec : (fun i : Fin 5 => MvPolynomial.eval (vec5 (S - 1) (0) (v / S) (u) (0))
          ((vec5 (MvPolynomial.X 0) (MvPolynomial.X 1) (redW1 k) (redW2 k) (redW3 k)) i)) =
          (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (v)) := by
        funext i; fin_cases i
        · simp
        · simp
        · simp [redW1]
        · simp [redW2, redW1]; ring
        · simp [redW3]; exact mul_div_cancel₀ _ hS
      have h1 : MvPolynomial.eval
          (fun i : Fin 5 => MvPolynomial.eval (vec5 (S - 1) (0) (v / S) (u) (0))
            ((vec5 (MvPolynomial.X 0) (MvPolynomial.X 1) (redW1 k) (redW2 k) (redW3 k)) i)) P =
          MvPolynomial.eval (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (v)) P := by
        rw [hvec]
      rw [h1] at hpt
      have hPP₀ : MvPolynomial.eval (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (v)) P =
          MvPolynomial.eval (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (v)) P₀ := by
        conv_lhs => rw [hdec1]
        rw [map_sum, Finset.sum_range_succ']
        have hr : ∑ j ∈ Finset.range N, MvPolynomial.eval
            (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (v))
            (coeffInVar 1 (j + 1) P * MvPolynomial.X 1 ^ (j + 1)) = 0 := by
          apply Finset.sum_eq_zero; intro j _; simp [zero_pow (Nat.succ_ne_zero j)]
        rw [hr, zero_add, pow_zero, mul_one]
      rw [← hPP₀]; exact hpt
  -- In particular at v = 0, coeffInVar 4 0 P₀ vanishes on the quadric parameterization!
  have hQ3_van : ∀ S u : k,
      MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2))
        (to3 (coeffInVar 4 0 P₀)) = 0 := by
    intro S u
    dsimp only [to3]
    rw [eval_aeval_eq]
    have hvec : (fun i : Fin 5 => MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2))
        ((vec5 (MvPolynomial.X 0) ((0 : MvPolynomial (Fin 3) k)) (MvPolynomial.X 1) (MvPolynomial.X 2) ((0 : MvPolynomial (Fin 3) k))) i)) =
        (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (0)) := by
      funext i; fin_cases i <;> simp
    have h1 : MvPolynomial.eval
        (fun i : Fin 5 => MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2))
          ((vec5 (MvPolynomial.X 0) ((0 : MvPolynomial (Fin 3) k)) (MvPolynomial.X 1) (MvPolynomial.X 2) ((0 : MvPolynomial (Fin 3) k))) i)) (coeffInVar 4 0 P₀) =
        MvPolynomial.eval (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (0))
          (coeffInVar 4 0 P₀) := by
      rw [hvec]
    rw [h1]
    have hv0 := hP₀_van S u 0
    rw [hdec4, map_sum, Finset.sum_range_succ'] at hv0
    have hr : ∑ j ∈ Finset.range M,
        MvPolynomial.eval (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (0))
          (coeffInVar 4 (j + 1) P₀ * MvPolynomial.X 4 ^ (j + 1)) = 0 := by
      apply Finset.sum_eq_zero; intro j _; simp [zero_pow (Nat.succ_ne_zero j)]
    rw [hr, zero_add, pow_zero, mul_one] at hv0
    exact hv0
  rcases quadric_dvd k (to3 (coeffInVar 4 0 P₀)) hQ3_van with ⟨A, hA⟩
  have hQ3_at_miss : MvPolynomial.eval (vec3 (-1) (-2) (0)) (to3 (coeffInVar 4 0 P₀)) = 0 := by
    rw [hA, MvPolynomial.eval_mul]
    have hq0 : MvPolynomial.eval (vec3 (-1) (-2) (0)) (quadricPoly k) = 0 := by
      simp [quadricPoly]; ring
    rw [hq0, zero_mul]
  dsimp only [to3] at hQ3_at_miss
  rw [eval_aeval_eq] at hQ3_at_miss
  have hvec : (fun i : Fin 5 => MvPolynomial.eval (vec3 (-1) (-2) (0))
      ((vec5 (MvPolynomial.X 0) ((0 : MvPolynomial (Fin 3) k)) (MvPolynomial.X 1) (MvPolynomial.X 2) ((0 : MvPolynomial (Fin 3) k))) i)) = (vec5 (-1) (0) (-2) (0) (0)) := by
    funext i; fin_cases i <;> simp
  have h1 : MvPolynomial.eval
      (fun i : Fin 5 => MvPolynomial.eval (vec3 (-1) (-2) (0))
        ((vec5 (MvPolynomial.X 0) ((0 : MvPolynomial (Fin 3) k)) (MvPolynomial.X 1) (MvPolynomial.X 2) ((0 : MvPolynomial (Fin 3) k))) i)) (coeffInVar 4 0 P₀) =
      MvPolynomial.eval (vec5 (-1) (0) (-2) (0) (0)) (coeffInVar 4 0 P₀) := by
    rw [hvec]
  rw [← h1]
  exact hQ3_at_miss

private lemma redInvMap_dvd_X1 (P h : MvPolynomial (Fin 5) k)
    (heq : redInvMap k P = MvPolynomial.X 1 * h) :
    ∃ Q : MvPolynomial (Fin 5) k, redInvMap k Q = h := by
  let N := P.totalDegree
  have hdec1 := sum_coeffInVar_mul_X_pow (1 : Fin 5) P N (support_le_totalDegree 1 P)
  let P₀ : MvPolynomial (Fin 5) k := coeffInVar (1 : Fin 5) 0 P
  let P₁ : MvPolynomial (Fin 5) k :=
    ∑ j ∈ Finset.range N, coeffInVar (1 : Fin 5) (j + 1) P * MvPolynomial.X 1 ^ j
  have hPsplit : P = P₀ + MvPolynomial.X 1 * P₁ := by
    rw [hdec1, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
    congr 1
    dsimp only [P₁]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; rw [pow_succ']; ring
  -- Split P₀ in variable 4 (W₃)
  let M := P₀.totalDegree
  have hdec4 := sum_coeffInVar_mul_X_pow (4 : Fin 5) P₀ M (support_le_totalDegree 4 P₀)
  let to3 : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval (vec5 (MvPolynomial.X 0) ((0 : MvPolynomial (Fin 3) k)) (MvPolynomial.X 1) (MvPolynomial.X 2) ((0 : MvPolynomial (Fin 3) k)))
  let from3 : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 5) k :=
    MvPolynomial.aeval (vec3 (MvPolynomial.X 0) (MvPolynomial.X 2) (MvPolynomial.X 3))
  have hfrom3_to3 : ∀ (q : MvPolynomial (Fin 5) k),
      (∀ m ∈ q.support, m 1 = 0 ∧ m 4 = 0) → from3 (to3 q) = q := by
    intro q hq
    conv_rhs => rw [MvPolynomial.as_sum q]
    conv_lhs => rw [MvPolynomial.as_sum q]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have ⟨hm1, hm4⟩ := hq m hm
    rw [MvPolynomial.monomial_eq, ← MvPolynomial.algebraMap_eq, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
    congr 1
    rw [Finsupp.prod, map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro u hu
    have hne1 : u ≠ 1 := fun e => (Finsupp.mem_support_iff.mp hu) (e ▸ hm1)
    have hne4 : u ≠ 4 := fun e => (Finsupp.mem_support_iff.mp hu) (e ▸ hm4)
    fin_cases u
    · simp [to3, from3]
    · exact (hne1 rfl).elim
    · simp [to3, from3]
    · simp [to3, from3]
    · exact (hne4 rfl).elim
  have hP₀_van : ∀ S u v : k,
      MvPolynomial.eval (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (v)) P₀ = 0 := by
    intro S u v
    have hev_eq : ∀ x : Fin 5 → k, x 1 = 0 →
        MvPolynomial.eval x (redInvMap k P₀) = 0 := by
      intro x hx1
      have h1 := congrArg (MvPolynomial.eval x) heq
      rw [hPsplit, map_add, map_mul, MvPolynomial.eval_add, MvPolynomial.eval_mul,
        MvPolynomial.eval_mul, MvPolynomial.eval_X] at h1
      have hrX1 : MvPolynomial.eval x (redInvMap k (MvPolynomial.X 1)) = 0 := by
        simp [redInvMap, hx1]
      rw [hrX1, zero_mul, add_zero, hx1, zero_mul] at h1
      exact h1
    by_cases hS : S = 0
    · subst hS
      have h1 := hev_eq (vec5 (-1) (0) (0) (u) (v)) rfl
      dsimp only [redInvMap] at h1
      rw [eval_aeval_eq] at h1
      have hvec : (fun i : Fin 5 => MvPolynomial.eval (vec5 (-1) (0) (0) (u) (v))
          ((vec5 (MvPolynomial.X 0) (MvPolynomial.X 1) (redW1 k) (redW2 k) (redW3 k)) i)) =
          (vec5 ((0 : k) - 1) (0) (-(0 : k) * u) (-((0 : k) - 1) * u - (2 : k)⁻¹ * 0 * u ^ 2) (v)) := by
        funext i; fin_cases i <;> simp [redW1, redW2, redW3]
      have h2 : MvPolynomial.eval
          (fun i : Fin 5 => MvPolynomial.eval (vec5 (-1) (0) (0) (u) (v))
            ((vec5 (MvPolynomial.X 0) (MvPolynomial.X 1) (redW1 k) (redW2 k) (redW3 k)) i)) P₀ =
          MvPolynomial.eval
            (vec5 ((0 : k) - 1) (0) (-(0 : k) * u) (-((0 : k) - 1) * u - (2 : k)⁻¹ * 0 * u ^ 2) (v)) P₀ := by
        rw [hvec]
      rw [← h2]; exact h1
    · have h1 := hev_eq (vec5 (S - 1) (0) (v / S) (u) (0)) rfl
      dsimp only [redInvMap] at h1
      rw [eval_aeval_eq] at h1
      have hvec : (fun i : Fin 5 => MvPolynomial.eval (vec5 (S - 1) (0) (v / S) (u) (0))
          ((vec5 (MvPolynomial.X 0) (MvPolynomial.X 1) (redW1 k) (redW2 k) (redW3 k)) i)) =
          (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (v)) := by
        funext i; fin_cases i
        · simp
        · simp
        · simp [redW1]
        · simp [redW2, redW1]; ring
        · simp [redW3]; exact mul_div_cancel₀ _ hS
      have h2 : MvPolynomial.eval
          (fun i : Fin 5 => MvPolynomial.eval (vec5 (S - 1) (0) (v / S) (u) (0))
            ((vec5 (MvPolynomial.X 0) (MvPolynomial.X 1) (redW1 k) (redW2 k) (redW3 k)) i)) P₀ =
          MvPolynomial.eval (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (v)) P₀ := by
        rw [hvec]
      rw [← h2]; exact h1
  -- For each j ≤ M, coeffInVar 4 j P₀ is divisible by from3 (quadricPoly k)
  have hfac_j : ∀ j ≤ M, ∃ A : MvPolynomial (Fin 3) k,
      coeffInVar 4 j P₀ = from3 (quadricPoly k) * from3 A := by
    intro j hj
    have hvan_j : ∀ S u : k,
        MvPolynomial.eval (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2))
          (to3 (coeffInVar 4 j P₀)) = 0 := by
      intro S u
      have hpoly : ∀ v : k, v ∉ (∅ : Finset k) →
          ∑ i ∈ Finset.range (M + 1),
            MvPolynomial.eval (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (0))
              (coeffInVar 4 i P₀) * v ^ i = 0 := by
        intro v _
        have hv := hP₀_van S u v
        rw [hdec4, map_sum] at hv
        convert hv using 1
        apply Finset.sum_congr rfl
        intro i _
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X]
        simp only [vec5_4]
        congr 1
        have hupd : Function.update
            (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (v)) 4 0 =
            (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (0)) := by
          funext idx; fin_cases idx <;> simp
        rw [← hupd, coeffInVar_eval_indep]
      have hj0 := univar_eval_eq_zero M ∅ _ hpoly j hj
      dsimp only [to3]
      rw [eval_aeval_eq]
      have hvec : (fun i : Fin 5 => MvPolynomial.eval
          (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2))
          ((vec5 (MvPolynomial.X 0) ((0 : MvPolynomial (Fin 3) k)) (MvPolynomial.X 1) (MvPolynomial.X 2) ((0 : MvPolynomial (Fin 3) k))) i)) =
          (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (0)) := by
        funext i; fin_cases i <;> simp
      have h1 : MvPolynomial.eval
          (fun i : Fin 5 => MvPolynomial.eval
            (vec3 (S - 1) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2))
            ((vec5 (MvPolynomial.X 0) ((0 : MvPolynomial (Fin 3) k)) (MvPolynomial.X 1) (MvPolynomial.X 2) ((0 : MvPolynomial (Fin 3) k))) i)) (coeffInVar 4 j P₀) =
          MvPolynomial.eval (vec5 (S - 1) (0) (-S * u) (-(S - 1) * u - (2 : k)⁻¹ * S * u ^ 2) (0))
            (coeffInVar 4 j P₀) := by
        rw [hvec]
      rw [h1]; exact hj0
    rcases quadric_dvd k (to3 (coeffInVar 4 j P₀)) hvan_j with ⟨A, hA⟩
    refine ⟨A, ?_⟩
    have hsupp : ∀ m ∈ (coeffInVar 4 j P₀).support, m 1 = 0 ∧ m 4 = 0 := by
      intro m hm
      refine ⟨?_, coeffInVar_support_zero 4 j P₀ m hm⟩
      by_contra hne1
      have hc : MvPolynomial.coeff m (coeffInVar 4 j P₀) ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hm
      dsimp only [coeffInVar] at hc
      rw [MvPolynomial.coeff_sum] at hc
      have hzero : ∑ x ∈ P₀.support.filter (fun m => m 4 = j),
          MvPolynomial.coeff m (MvPolynomial.monomial (x.erase 4) (MvPolynomial.coeff x P₀)) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro heqx
        have hx0 := coeffInVar_support_zero 1 0 P x (Finset.mem_filter.mp hx).1
        have h1 : (x.erase 4) 1 = m 1 := congrArg (fun f : Fin 5 →₀ ℕ => f 1) heqx
        rw [Finsupp.erase_ne (by decide : (1 : Fin 5) ≠ 4), hx0] at h1
        exact hne1 h1.symm
      exact hc hzero
    rw [← hfrom3_to3 (coeffInVar 4 j P₀) hsupp, hA, map_mul]
  -- Choose A_j for each j ≤ M and assemble Q
  choose A hA using hfac_j
  let Q : MvPolynomial (Fin 5) k :=
    P₁ + ∑ j ∈ Finset.range (M + 1),
      if hj : j ≤ M then MvPolynomial.X 4 * from3 (A j hj) * MvPolynomial.X 4 ^ j else 0
  refine ⟨Q, ?_⟩
  have hquad_red : redInvMap k (from3 (quadricPoly k)) = MvPolynomial.X 1 * redW3 k := by
    have h1 : from3 (quadricPoly k) =
        (1 + MvPolynomial.X 0) * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 2 +
          MvPolynomial.C (2 : k)⁻¹ * (MvPolynomial.X 2) ^ 2 := by
      simp [from3, quadricPoly]
    rw [h1]
    simp only [redInvMap, map_add, map_sub, map_mul, map_pow, map_one,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      vec5_0, vec5_2, vec5_3]
    have hrel := redInv_quadric_rel k
    have hsub : (1 + MvPolynomial.X 0) * redW2 k - MvPolynomial.X 0 * redW1 k +
        MvPolynomial.C (2 : k)⁻¹ * redW1 k ^ 2 - MvPolynomial.X 1 * redW3 k =
        ((1 + MvPolynomial.X 0) * redW2 k - MvPolynomial.X 1 * redW3 k) -
        (MvPolynomial.X 0 * redW1 k - MvPolynomial.C (2 : k)⁻¹ * redW1 k ^ 2) := by ring
    rw [hrel, sub_self] at hsub
    exact sub_eq_zero.mp hsub
  have hmul : MvPolynomial.X 1 * redInvMap k Q = MvPolynomial.X 1 * h := by
    conv_rhs => rw [← heq, hPsplit, map_add, map_mul]
    have hrX1 : redInvMap k (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [redInvMap]
    rw [hrX1]
    dsimp only [Q]
    rw [map_add, mul_add, add_comm]
    congr 1
    rw [hdec4, map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [dif_pos hj', hA j hj', map_mul, map_mul, map_mul, map_mul, hquad_red]
    have hrX4 : redInvMap k (MvPolynomial.X 4) = redW3 k := by simp [redInvMap]
    rw [hrX4]
    ring
  have hX1ne : (MvPolynomial.X (1 : Fin 5) : MvPolynomial (Fin 5) k) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun _ => (1 : k))) h0
    simp at this
  exact mul_left_cancel₀ hX1ne hmul

private lemma redInvMap_dvd_X1_pow :
    ∀ (d : ℕ) (P h : MvPolynomial (Fin 5) k),
      redInvMap k P = MvPolynomial.X 1 ^ d * h →
      ∃ Q : MvPolynomial (Fin 5) k, redInvMap k Q = h
  | 0, P, h, heq => ⟨P, by simpa using heq⟩
  | d + 1, P, h, heq => by
    have heq' : redInvMap k P = MvPolynomial.X 1 * (MvPolynomial.X 1 ^ d * h) := by
      rw [heq, pow_succ']; ring
    rcases redInvMap_dvd_X1 k P (MvPolynomial.X 1 ^ d * h) heq' with ⟨Q₁, hQ₁⟩
    exact redInvMap_dvd_X1_pow d Q₁ h hQ₁

private noncomputable def fullInvMap : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 6) k :=
  MvPolynomial.aeval (vec5 (invU1 k) (invU2 k) (invW1 k) (invW2 k) (invW3 k))

private lemma invRing_eq_range_fullInvMap (f : MvPolynomial (Fin 6) k)
    (hf : f ∈ (winkAction k).InvRing) :
    ∃ P : MvPolynomial (Fin 5) k, fullInvMap k P = f := by
  -- Step 1: Change of coordinates y₃ ↦ y₃ + y₂ z₁ to eliminate z₁ (X 4)
  let Φ : MvPolynomial (Fin 6) k →ₐ[k] MvPolynomial (Fin 6) k :=
    MvPolynomial.aeval (vec6 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 4) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5))
  let Ψ : MvPolynomial (Fin 6) k →ₐ[k] MvPolynomial (Fin 6) k :=
    MvPolynomial.aeval (vec6 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 4) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5))
  let g := Φ f
  have hΨg : Ψ g = f := by
    apply mvPoly_ext_eval
    intro x
    have h1 : MvPolynomial.eval x (Ψ g) =
        MvPolynomial.eval (vec6 (x 0) (x 1) (x 2 - x 1 * x 4) (x 3) (x 4) (x 5)) g := by
      dsimp only [Ψ]
      rw [eval_aeval_eq]
      have hv : (fun i : Fin 6 => MvPolynomial.eval x
          ((vec6 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 4) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5)) i)) =
          (vec6 (x 0) (x 1) (x 2 - x 1 * x 4) (x 3) (x 4) (x 5)) := by
        funext i; fin_cases i <;> simp
      rw [hv]
    have h2 : MvPolynomial.eval (vec6 (x 0) (x 1) (x 2 - x 1 * x 4) (x 3) (x 4) (x 5)) g =
        MvPolynomial.eval x f := by
      dsimp only [g, Φ]
      rw [eval_aeval_eq]
      have hv : (fun i : Fin 6 => MvPolynomial.eval (vec6 (x 0) (x 1) (x 2 - x 1 * x 4) (x 3) (x 4) (x 5))
          ((vec6 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 4) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5)) i)) = x := by
        funext i; fin_cases i <;> simp
      rw [hv]
    rw [h1, h2]
  have hΦ_eval : ∀ x : Fin 6 → k,
      MvPolynomial.eval x g = MvPolynomial.eval (vec6 (x 0) (x 1) (x 2 + x 1 * x 4) (x 3) (x 4) (x 5)) f := by
    intro x
    dsimp only [g, Φ]
    rw [eval_aeval_eq]
    have hv : (fun i : Fin 6 => MvPolynomial.eval x
        ((vec6 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 4) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5)) i)) =
        (vec6 (x 0) (x 1) (x 2 + x 1 * x 4) (x 3) (x 4) (x 5)) := by
      funext i; fin_cases i <;> simp
    rw [hv]
  -- g is independent of X 4 (using s = -x 4, t = 0)
  have hg_indep : ∀ x : Fin 6 → k,
      MvPolynomial.eval x g = MvPolynomial.eval (Function.update x 4 0) g := by
    intro x
    rw [hΦ_eval, hΦ_eval]
    have hact : (winkAction k).act (vec2 (-x 4) (0)) (vec6 (x 0) (x 1) (x 2 + x 1 * x 4) (x 3) (x 4) (x 5)) =
        (vec6 (Function.update x 4 0 0) (Function.update x 4 0 1) (Function.update x 4 0 2 + Function.update x 4 0 1 * Function.update x 4 0 4) (Function.update x 4 0 3) (Function.update x 4 0 4) (Function.update x 4 0 5)) := by
      have hc := winkAction_act_coords k (vec2 (-x 4) (0)) (vec6 (x 0) (x 1) (x 2 + x 1 * x 4) (x 3) (x 4) (x 5))
      funext i; fin_cases i
      · simp [hc.1]
      · simp [hc.2.1]
      · simp [hc.2.2.1]; ring
      · simp [hc.2.2.2.1]
      · simp [hc.2.2.2.2.1]
      · simp [hc.2.2.2.2.2]
    rw [← hact, hf (vec2 (-x 4) (0)) _]
  -- Project g to g₀ : MvPolynomial (Fin 5) k (dropping X 4)
  let drop4 : MvPolynomial (Fin 6) k →ₐ[k] MvPolynomial (Fin 5) k :=
    MvPolynomial.aeval (vec6 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) ((0 : MvPolynomial (Fin 5) k)) (MvPolynomial.X 4))
  let embed5 : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 6) k :=
    MvPolynomial.aeval (vec5 (invU1 k) (invU2 k) (invU3 k) (invU4 k) (invU5 k))
  let g₀ : MvPolynomial (Fin 5) k := drop4 g
  have hf_eq_embed : embed5 g₀ = f := by
    rw [← hΨg]
    apply mvPoly_ext_eval
    intro x
    have hL : MvPolynomial.eval x (embed5 g₀) =
        MvPolynomial.eval (vec6 (x 0) (x 1) (x 2 - x 1 * x 4) (x 3) (0) (x 5)) g := by
      dsimp only [embed5, g₀, drop4]
      rw [eval_aeval_eq]
      have hv1 : (fun i : Fin 5 => MvPolynomial.eval x ((vec5 (invU1 k) (invU2 k) (invU3 k) (invU4 k) (invU5 k)) i)) =
          (vec5 (x 0) (x 1) (x 2 - x 1 * x 4) (x 3) (x 5)) := by
        funext i; fin_cases i <;> simp [invU1, invU2, invU3, invU4, invU5]
      have h1 : MvPolynomial.eval
          (fun i : Fin 5 => MvPolynomial.eval x ((vec5 (invU1 k) (invU2 k) (invU3 k) (invU4 k) (invU5 k)) i))
          (MvPolynomial.aeval (vec6 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) ((0 : MvPolynomial (Fin 5) k)) (MvPolynomial.X 4)) g) =
          MvPolynomial.eval (vec5 (x 0) (x 1) (x 2 - x 1 * x 4) (x 3) (x 5))
            (MvPolynomial.aeval (vec6 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) ((0 : MvPolynomial (Fin 5) k)) (MvPolynomial.X 4)) g) := by
        rw [hv1]
      rw [h1, eval_aeval_eq]
      have hv2 : (fun i : Fin 6 => MvPolynomial.eval (vec5 (x 0) (x 1) (x 2 - x 1 * x 4) (x 3) (x 5))
          ((vec6 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) ((0 : MvPolynomial (Fin 5) k)) (MvPolynomial.X 4)) i)) =
          (vec6 (x 0) (x 1) (x 2 - x 1 * x 4) (x 3) (0) (x 5)) := by
        funext i; fin_cases i <;> simp
      rw [hv2]
    have hR : MvPolynomial.eval x (Ψ g) =
        MvPolynomial.eval (vec6 (x 0) (x 1) (x 2 - x 1 * x 4) (x 3) (x 4) (x 5)) g := by
      dsimp only [Ψ]
      rw [eval_aeval_eq]
      have hv : (fun i : Fin 6 => MvPolynomial.eval x
          ((vec6 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 4) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5)) i)) =
          (vec6 (x 0) (x 1) (x 2 - x 1 * x 4) (x 3) (x 4) (x 5)) := by
        funext i; fin_cases i <;> simp
      rw [hv]
    rw [hL, hR, hg_indep (vec6 (x 0) (x 1) (x 2 - x 1 * x 4) (x 3) (x 4) (x 5))]
    congr 2
    funext i; fin_cases i <;> simp
  -- Step 2: g₀ is invariant under the reduced t-action; substitute t = -u₄ / u₂ for u₂ ≠ 0!
  have hg₀_eval : ∀ y : Fin 5 → k, MvPolynomial.eval y g₀ = MvPolynomial.eval (vec6 (y 0) (y 1) (y 2) (y 3) (0) (y 4)) f := by
    intro y
    dsimp only [g₀, drop4]
    rw [eval_aeval_eq]
    have hv : (fun i : Fin 6 => MvPolynomial.eval y
        ((vec6 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) ((0 : MvPolynomial (Fin 5) k)) (MvPolynomial.X 4)) i)) =
        (vec6 (y 0) (y 1) (y 2) (y 3) (0) (y 4)) := by
      funext i; fin_cases i <;> simp
    have h1 : MvPolynomial.eval
        (fun i : Fin 6 => MvPolynomial.eval y
          ((vec6 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) ((0 : MvPolynomial (Fin 5) k)) (MvPolynomial.X 4)) i)) g =
        MvPolynomial.eval (vec6 (y 0) (y 1) (y 2) (y 3) (0) (y 4)) g := by
      rw [hv]
    rw [h1, hΦ_eval]
    congr 2
    funext i; fin_cases i <;> simp
  have hg₀_t_inv : ∀ (y : Fin 5 → k) (t : k),
      MvPolynomial.eval
        (vec5 (y 0) (y 1) (y 2 + t * (y 0 - y 1 * y 4) - (2 : k)⁻¹ * t ^ 2 * y 1 * (1 + y 0)) (y 3 + t * y 1) (y 4 + t * (1 + y 0))) g₀ =
      MvPolynomial.eval y g₀ := by
    intro y t
    rw [hg₀_eval, hg₀_eval]
    let s : k := -(t * y 4 + (2 : k)⁻¹ * t ^ 2 * (1 + y 0))
    have hact : (winkAction k).act (vec2 (s) (t)) (vec6 (y 0) (y 1) (y 2) (y 3) (0) (y 4)) =
        (vec6 (y 0) (y 1) (y 2 + t * (y 0 - y 1 * y 4) - (2 : k)⁻¹ * t ^ 2 * y 1 * (1 + y 0)) (y 3 + t * y 1) (0) (y 4 + t * (1 + y 0))) := by
      have hc := winkAction_act_coords k (vec2 (s) (t)) (vec6 (y 0) (y 1) (y 2) (y 3) (0) (y 4))
      funext i; fin_cases i
      · simp [hc.1]
      · simp [hc.2.1]
      · simp [hc.2.2.1]; dsimp only [s]; ring
      · simp [hc.2.2.2.1]
      · simp [hc.2.2.2.2.1]; dsimp only [s]; ring
      · simp [hc.2.2.2.2.2]
    simp only [vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]
    rw [← hact, hf (vec2 (s) (t)) _]
  -- Clear denominators with u₂ ^ d where d = g₀.totalDegree
  let d := g₀.totalDegree
  let P_cleared : MvPolynomial (Fin 5) k :=
    ∑ m ∈ g₀.support,
      if m 3 = 0 then
        MvPolynomial.C (MvPolynomial.coeff m g₀) *
          MvPolynomial.X 0 ^ (m 0) *
          MvPolynomial.X 1 ^ (d + m 1 - m 2 - m 4) *
          MvPolynomial.X 3 ^ (m 2) *
          MvPolynomial.X 2 ^ (m 4)
      else 0
  have hclear : redInvMap k P_cleared = MvPolynomial.X 1 ^ d * g₀ := by
    apply sub_eq_zero.mp
    apply eval_eq_zero_of_avoiding 5 (redInvMap k P_cleared - MvPolynomial.X 1 ^ d * g₀)
      (fun i => if i = 1 then {0} else ∅)
    intro y hy
    have hy1 : y 1 ≠ 0 := by simpa using hy 1
    rw [MvPolynomial.eval_sub, sub_eq_zero, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
      MvPolynomial.eval_X]
    -- Substitute t = -y 3 / y 1 into hg₀_t_inv
    let t := -y 3 / y 1
    have ht_inv := (hg₀_t_inv y t).symm
    have hty1 : t * y 1 = -y 3 := div_mul_cancel₀ _ hy1
    have h3zero : y 3 + t * y 1 = 0 := by rw [hty1, add_neg_cancel]
    have h4val : y 4 + t * (1 + y 0) = MvPolynomial.eval y (redW1 k) / y 1 := by
      apply mul_right_cancel₀ hy1
      rw [div_mul_cancel₀ _ hy1]
      simp only [redW1, map_sub, map_mul, map_add, map_one, MvPolynomial.eval_X]
      calc (y 4 + t * (1 + y 0)) * y 1 = y 1 * y 4 + (t * y 1) * (1 + y 0) := by ring
        _ = y 1 * y 4 + (-y 3) * (1 + y 0) := by rw [hty1]
        _ = y 1 * y 4 - (1 + y 0) * y 3 := by ring
    have h2val : y 2 + t * (y 0 - y 1 * y 4) - (2 : k)⁻¹ * t ^ 2 * y 1 * (1 + y 0) =
        MvPolynomial.eval y (redW2 k) / y 1 := by
      apply mul_right_cancel₀ hy1
      rw [div_mul_cancel₀ _ hy1]
      simp only [redW2, redW1, map_add, map_sub, map_mul, map_pow, map_one,
        MvPolynomial.eval_X, MvPolynomial.eval_C]
      calc (y 2 + t * (y 0 - y 1 * y 4) - (2 : k)⁻¹ * t ^ 2 * y 1 * (1 + y 0)) * y 1
          = y 1 * y 2 + (t * y 1) * (y 0 - y 1 * y 4) - (2 : k)⁻¹ * (t * y 1) ^ 2 * (1 + y 0) := by ring
        _ = y 1 * y 2 + (-y 3) * (y 0 - y 1 * y 4) - (2 : k)⁻¹ * (-y 3) ^ 2 * (1 + y 0) := by rw [hty1]
        _ = y 1 * y 2 - (y 0 - (y 1 * y 4 - (1 + y 0) * y 3)) * y 3 +
              (2 : k)⁻¹ * (1 + y 0) * y 3 ^ 2 := by ring
    rw [h3zero, h4val, h2val] at ht_inv
    rw [ht_inv]
    conv_rhs => rw [MvPolynomial.as_sum g₀, map_sum, Finset.mul_sum]
    dsimp only [P_cleared]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hm_le : m 2 + m 4 ≤ d := by
      have hle : m.sum (fun _ e => e) ≤ d := MvPolynomial.le_totalDegree hm
      have hsub : m 2 + m 4 ≤ ∑ i ∈ ({2, 4} : Finset (Fin 5)), m i := by
        rw [Finset.sum_pair (by decide : (2 : Fin 5) ≠ 4)]
      have hsum_eq : m.sum (fun _ e => e) = ∑ i : Fin 5, m i := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      rw [hsum_eq] at hle
      exact le_trans (le_trans hsub (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))) hle
    by_cases hm3 : m 3 = 0
    · rw [if_pos hm3]
      rw [MvPolynomial.eval_monomial]
      have hprod : m.prod (fun i e =>
          (vec5 (y 0) (y 1) (MvPolynomial.eval y (redW2 k) / y 1) (0) (MvPolynomial.eval y (redW1 k) / y 1)) i ^ e) =
          y 0 ^ m 0 * y 1 ^ m 1 * (MvPolynomial.eval y (redW2 k) / y 1) ^ m 2 *
            (MvPolynomial.eval y (redW1 k) / y 1) ^ m 4 := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
        rw [huniv]
        simp [hm3, mul_assoc]
      rw [hprod]
      simp only [redInvMap, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, vec5_0, vec5_1, vec5_2, vec5_3,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [div_pow, div_pow]
      have hy1_2 : y 1 ^ m 2 ≠ 0 := pow_ne_zero _ hy1
      have hy1_4 : y 1 ^ m 4 ≠ 0 := pow_ne_zero _ hy1
      have hpow_split : y 1 ^ d * y 1 ^ m 1 = y 1 ^ (d + m 1 - m 2 - m 4) * y 1 ^ m 2 * y 1 ^ m 4 := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        omega
      have hc2 : y 1 ^ m 2 * (MvPolynomial.eval y (redW2 k) ^ m 2 / y 1 ^ m 2) =
          MvPolynomial.eval y (redW2 k) ^ m 2 := mul_div_cancel₀ _ hy1_2
      have hc4 : y 1 ^ m 4 * (MvPolynomial.eval y (redW1 k) ^ m 4 / y 1 ^ m 4) =
          MvPolynomial.eval y (redW1 k) ^ m 4 := mul_div_cancel₀ _ hy1_4
      symm
      calc y 1 ^ d * (MvPolynomial.coeff m g₀ * (y 0 ^ m 0 * y 1 ^ m 1 *
                (MvPolynomial.eval y (redW2 k) ^ m 2 / y 1 ^ m 2) *
                (MvPolynomial.eval y (redW1 k) ^ m 4 / y 1 ^ m 4)))
          = MvPolynomial.coeff m g₀ * y 0 ^ m 0 * (y 1 ^ d * y 1 ^ m 1) *
              (MvPolynomial.eval y (redW2 k) ^ m 2 / y 1 ^ m 2) *
              (MvPolynomial.eval y (redW1 k) ^ m 4 / y 1 ^ m 4) := by ring
        _ = MvPolynomial.coeff m g₀ * y 0 ^ m 0 *
              (y 1 ^ (d + m 1 - m 2 - m 4) * y 1 ^ m 2 * y 1 ^ m 4) *
              (MvPolynomial.eval y (redW2 k) ^ m 2 / y 1 ^ m 2) *
              (MvPolynomial.eval y (redW1 k) ^ m 4 / y 1 ^ m 4) := by rw [hpow_split]
        _ = MvPolynomial.coeff m g₀ * y 0 ^ m 0 * y 1 ^ (d + m 1 - m 2 - m 4) *
              (y 1 ^ m 2 * (MvPolynomial.eval y (redW2 k) ^ m 2 / y 1 ^ m 2)) *
              (y 1 ^ m 4 * (MvPolynomial.eval y (redW1 k) ^ m 4 / y 1 ^ m 4)) := by ring
        _ = MvPolynomial.coeff m g₀ * y 0 ^ m 0 * y 1 ^ (d + m 1 - m 2 - m 4) *
              MvPolynomial.eval y (redW2 k) ^ m 2 * MvPolynomial.eval y (redW1 k) ^ m 4 := by
              rw [hc2, hc4]
        _ = MvPolynomial.coeff m g₀ * y 0 ^ m 0 * y 1 ^ (d + m 1 - m 2 - m 4) *
              MvPolynomial.eval y (redW2 k) ^ m 2 * MvPolynomial.eval y (redW1 k) ^ m 4 := rfl
    · rw [if_neg hm3, map_zero, map_zero, MvPolynomial.eval_monomial]
      have hprod : m.prod (fun i e =>
          (vec5 (y 0) (y 1) (MvPolynomial.eval y (redW2 k) / y 1) (0) (MvPolynomial.eval y (redW1 k) / y 1)) i ^ e) = 0 := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
        rw [huniv]
        simp [zero_pow hm3]
      rw [hprod, mul_zero, mul_zero]
  -- Step 3: Divide out X 1 ^ d!
  rcases redInvMap_dvd_X1_pow k d P_cleared g₀ hclear with ⟨P, hP⟩
  refine ⟨P, ?_⟩
  have hcomp : embed5 (redInvMap k P) = fullInvMap k P := by
    have h1 : ∀ i : Fin 5, embed5 ((vec5 (MvPolynomial.X 0) (MvPolynomial.X 1) (redW1 k) (redW2 k) (redW3 k)) i) =
        (vec5 (invU1 k) (invU2 k) (invW1 k) (invW2 k) (invW3 k)) i := by
      intro i; fin_cases i
      · simp [embed5]
      · simp [embed5]
      · simp [embed5, redW1, invW1]
      · simp [embed5, redW2, redW1, invW2, invW1]
      · simp [embed5, redW3, invW3]
    dsimp only [redInvMap, fullInvMap]
    apply mvPoly_ext_eval
    intro x
    have hAlg : embed5.comp (MvPolynomial.aeval (vec5 (MvPolynomial.X 0) (MvPolynomial.X 1) (redW1 k) (redW2 k) (redW3 k))) =
        MvPolynomial.aeval (vec5 (invU1 k) (invU2 k) (invW1 k) (invW2 k) (invW3 k)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [h1 i]
    exact congrArg (MvPolynomial.eval x) (AlgHom.congr_fun hAlg P)
  rw [← hcomp, hP, hf_eq_embed]

/-! ### Section 5: Missing `k`-Point `χ` & Non-Affineness of `X / G` -/

private lemma fullInvMap_kernel_vanishes_at_missing (P : MvPolynomial (Fin 5) k)
    (h0 : fullInvMap k P = 0) :
    MvPolynomial.eval (vec5 (-1) (0) (-2) (0) (0)) P = 0 := by
  apply redInvMap_kernel_vanishes_at_missing k P
  apply mvPoly_ext_eval
  intro y
  rw [map_zero]
  have hpt := congrArg (MvPolynomial.eval (vec6 (y 0) (y 1) (y 2) (y 3) (0) (y 4))) h0
  rw [map_zero] at hpt
  dsimp only [fullInvMap, redInvMap] at hpt ⊢
  rw [eval_aeval_eq] at hpt ⊢
  have hvec : (fun i : Fin 5 => MvPolynomial.eval (vec6 (y 0) (y 1) (y 2) (y 3) (0) (y 4))
      ((vec5 (invU1 k) (invU2 k) (invW1 k) (invW2 k) (invW3 k)) i)) =
      (fun i : Fin 5 => MvPolynomial.eval y
        ((vec5 (MvPolynomial.X 0) (MvPolynomial.X 1) (redW1 k) (redW2 k) (redW3 k)) i)) := by
    funext i; fin_cases i
    · simp [invU1]
    · simp [invU2]
    · simp [invW1, invU1, invU2, invU4, invU5, redW1]
    · simp [invW2, invW1, invU1, invU2, invU3, invU4, invU5, redW2, redW1]
    · simp [invW3, invU1, invU2, invU3, invU5, redW3]
  rw [← hvec]
  exact hpt

private noncomputable def missingPointHom : (winkAction k).InvRing →ₐ[k] k where
  toFun f := MvPolynomial.eval (vec5 (-1) (0) (-2) (0) (0))
    (Classical.choose (invRing_eq_range_fullInvMap k f.1 f.2))
  map_one' := by
    have hP := Classical.choose_spec (invRing_eq_range_fullInvMap k (1 : (winkAction k).InvRing).1 (1 : (winkAction k).InvRing).2)
    have hsub : fullInvMap k (Classical.choose (invRing_eq_range_fullInvMap k (1 : (winkAction k).InvRing).1 (1 : (winkAction k).InvRing).2) - 1) = 0 := by
      rw [map_sub, map_one, hP]; exact sub_self 1
    have h0 := fullInvMap_kernel_vanishes_at_missing k _ hsub
    rw [MvPolynomial.eval_sub, map_one] at h0
    exact sub_eq_zero.mp h0
  map_mul' f g := by
    let Pf := Classical.choose (invRing_eq_range_fullInvMap k f.1 f.2)
    let Pg := Classical.choose (invRing_eq_range_fullInvMap k g.1 g.2)
    let Pfg := Classical.choose (invRing_eq_range_fullInvMap k (f * g).1 (f * g).2)
    have hPf : fullInvMap k Pf = f.1 := Classical.choose_spec (invRing_eq_range_fullInvMap k f.1 f.2)
    have hPg : fullInvMap k Pg = g.1 := Classical.choose_spec (invRing_eq_range_fullInvMap k g.1 g.2)
    have hPfg : fullInvMap k Pfg = (f * g).1 := Classical.choose_spec (invRing_eq_range_fullInvMap k (f * g).1 (f * g).2)
    have hsub : fullInvMap k (Pfg - Pf * Pg) = 0 := by
      rw [map_sub, map_mul, hPfg, hPf, hPg]; exact sub_self _
    have h0 := fullInvMap_kernel_vanishes_at_missing k _ hsub
    rw [MvPolynomial.eval_sub, MvPolynomial.eval_mul] at h0
    exact sub_eq_zero.mp h0
  map_zero' := by
    have hP := Classical.choose_spec (invRing_eq_range_fullInvMap k (0 : (winkAction k).InvRing).1 (0 : (winkAction k).InvRing).2)
    exact fullInvMap_kernel_vanishes_at_missing k _ hP
  map_add' f g := by
    let Pf := Classical.choose (invRing_eq_range_fullInvMap k f.1 f.2)
    let Pg := Classical.choose (invRing_eq_range_fullInvMap k g.1 g.2)
    let Pfg := Classical.choose (invRing_eq_range_fullInvMap k (f + g).1 (f + g).2)
    have hPf : fullInvMap k Pf = f.1 := Classical.choose_spec (invRing_eq_range_fullInvMap k f.1 f.2)
    have hPg : fullInvMap k Pg = g.1 := Classical.choose_spec (invRing_eq_range_fullInvMap k g.1 g.2)
    have hPfg : fullInvMap k Pfg = (f + g).1 := Classical.choose_spec (invRing_eq_range_fullInvMap k (f + g).1 (f + g).2)
    have hsub : fullInvMap k (Pfg - (Pf + Pg)) = 0 := by
      rw [map_sub, map_add, hPfg, hPf, hPg]; exact sub_self _
    have h0 := fullInvMap_kernel_vanishes_at_missing k _ hsub
    rw [MvPolynomial.eval_sub, MvPolynomial.eval_add] at h0
    exact sub_eq_zero.mp h0
  commutes' c := by
    let Pc := Classical.choose (invRing_eq_range_fullInvMap k (algebraMap k (winkAction k).InvRing c).1
      (algebraMap k (winkAction k).InvRing c).2)
    have hPc : fullInvMap k Pc = MvPolynomial.C c :=
      Classical.choose_spec (invRing_eq_range_fullInvMap k (algebraMap k (winkAction k).InvRing c).1
        (algebraMap k (winkAction k).InvRing c).2)
    have hsub : fullInvMap k (Pc - MvPolynomial.C c) = 0 := by
      rw [map_sub, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, hPc]
      exact sub_self _
    have h0 := fullInvMap_kernel_vanishes_at_missing k _ hsub
    rw [MvPolynomial.eval_sub, MvPolynomial.eval_C] at h0
    exact sub_eq_zero.mp h0

private lemma missingPointHom_eval_eq (P : MvPolynomial (Fin 5) k) (f : (winkAction k).InvRing)
    (hP : fullInvMap k P = f.1) :
    missingPointHom k f = MvPolynomial.eval (vec5 (-1) (0) (-2) (0) (0)) P := by
  dsimp only [missingPointHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hsub : fullInvMap k (Classical.choose (invRing_eq_range_fullInvMap k f.1 f.2) - P) = 0 := by
    rw [map_sub, Classical.choose_spec (invRing_eq_range_fullInvMap k f.1 f.2), hP, sub_self]
  have h0 := fullInvMap_kernel_vanishes_at_missing k _ hsub
  rw [MvPolynomial.eval_sub] at h0
  exact sub_eq_zero.mp h0

private lemma missingPointHom_not_eval :
    ∀ x : Fin 6 → k, ∃ f : (winkAction k).InvRing,
      missingPointHom k f ≠ MvPolynomial.eval x f.1 := by
  intro x
  by_contra h
  push Not at h
  have h0 : x 0 = -1 := by
    have hu1 := h ⟨invU1 k, invU1_mem k⟩
    rw [missingPointHom_eval_eq k (MvPolynomial.X 0) ⟨invU1 k, invU1_mem k⟩ (by simp [fullInvMap])] at hu1
    simpa [invU1] using hu1.symm
  have h1 : x 1 = 0 := by
    have hu2 := h ⟨invU2 k, invU2_mem k⟩
    rw [missingPointHom_eval_eq k (MvPolynomial.X 1) ⟨invU2 k, invU2_mem k⟩ (by simp [fullInvMap])] at hu2
    simpa [invU2] using hu2.symm
  have hw1 : x 1 * x 5 - (1 + x 0) * x 3 = -2 := by
    have hw := h ⟨invW1 k, invW1_mem k⟩
    rw [missingPointHom_eval_eq k (MvPolynomial.X 2) ⟨invW1 k, invW1_mem k⟩ (by simp [fullInvMap])] at hw
    simpa [invW1, invU1, invU2, invU4, invU5] using hw.symm
  rw [h0, h1] at hw1
  simp at hw1

/-! ### Section 6: Double-Coset Realization in a 3-Step Nilpotent Group `Γ = X ⋊ G` -/

private structure WinkSemi where
  vec : Fin 6 → k
  grp : Fin 2 → k

private instance : Group (WinkSemi k) where
  one := ⟨0, 0⟩
  mul a b := ⟨a.vec + winkLin k a.grp b.vec, a.grp + b.grp⟩
  inv a := ⟨-(winkLin k (-a.grp) a.vec), -a.grp⟩
  mul_assoc a b c := by
    cases a; cases b; cases c
    change WinkSemi.mk (_ + _ + winkLin k (_ + _) _) (_ + _ + _) =
      WinkSemi.mk (_ + winkLin k _ (_ + _)) (_ + (_ + _))
    refine congrArg₂ WinkSemi.mk ?_ (add_assoc _ _ _)
    have h1 := (winkAction k).linPart_add
    have h2 := (winkAction k).linPart_comp
    dsimp only [winkAction] at h1 h2
    rw [h1, h2, add_assoc]
  one_mul a := by
    cases a
    change WinkSemi.mk (0 + winkLin k 0 _) (0 + _) = _
    refine congrArg₂ WinkSemi.mk ?_ (zero_add _)
    have h0 := (winkAction k).linPart_zero
    dsimp only [winkAction] at h0
    rw [h0, zero_add]
  mul_one a := by
    cases a with | mk v g =>
    change WinkSemi.mk (v + winkLin k g 0) (g + 0) = WinkSemi.mk v g
    refine congrArg₂ WinkSemi.mk ?_ (add_zero _)
    have h0 : winkLin k g (0 : Fin 6 → k) = 0 := by
      funext i; fin_cases i <;> simp [winkLin]
    rw [h0, add_zero]
  inv_mul_cancel a := by
    cases a
    change WinkSemi.mk (-(winkLin k (-_) _) + winkLin k (-_) _) (-_ + _) = WinkSemi.mk 0 0
    exact congrArg₂ WinkSemi.mk (neg_add_cancel _) (neg_add_cancel _)

private lemma winkSemi_nilpotent_3 (a b c d : WinkSemi k) :
    grpComm (grpComm (grpComm a b) c) d = 1 := by
  have hmul : ∀ u v : WinkSemi k, (u * v).vec = u.vec + winkLin k u.grp v.vec ∧
      (u * v).grp = u.grp + v.grp := fun _ _ => ⟨rfl, rfl⟩
  have hinv : ∀ u : WinkSemi k, (u⁻¹).vec = -(winkLin k (-u.grp) u.vec) ∧
      (u⁻¹).grp = -u.grp := fun _ => ⟨rfl, rfl⟩
  -- Compute commutator 1: grp = 0, vec 0 = 0, vec 1 = 0
  have hc1_grp : (grpComm a b).grp = 0 := by
    dsimp only [grpComm]
    change a.grp + b.grp + -a.grp + -b.grp = 0
    funext i; simp
  have hc1_v01 : (grpComm a b).vec 0 = 0 ∧ (grpComm a b).vec 1 = 0 := by
    constructor <;>
      (simp only [grpComm, (hmul _ _).1, (hmul _ _).2, (hinv _).1, (hinv _).2,
        Pi.add_apply, Pi.neg_apply, winkLin]; ring)
  -- Compute commutator 2: grp = 0, vec 0 = vec 1 = vec 2 = vec 3 = vec 5 = 0
  have hc2_grp : (grpComm (grpComm a b) c).grp = 0 := by
    dsimp only [grpComm]
    change (grpComm a b).grp + c.grp + -(grpComm a b).grp + -c.grp = 0
    funext i; simp
  have hc2_v : (grpComm (grpComm a b) c).vec 0 = 0 ∧
      (grpComm (grpComm a b) c).vec 1 = 0 ∧
      (grpComm (grpComm a b) c).vec 2 = 0 ∧
      (grpComm (grpComm a b) c).vec 3 = 0 ∧
      (grpComm (grpComm a b) c).vec 5 = 0 := by
    generalize grpComm a b = u at hc1_grp hc1_v01
    rcases u with ⟨uv, ug⟩
    dsimp only at hc1_grp hc1_v01
    subst hc1_grp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [grpComm, (hmul _ _).1, (hmul _ _).2, (hinv _).1, (hinv _).2,
        Pi.add_apply, Pi.neg_apply, Pi.zero_apply, winkLin, hc1_v01.1, hc1_v01.2]; ring)
  -- Compute commutator 3: = 1!
  generalize grpComm (grpComm a b) c = w at hc2_grp hc2_v
  rcases w with ⟨wv, wg⟩
  dsimp only at hc2_grp hc2_v
  subst hc2_grp
  change WinkSemi.mk _ _ = WinkSemi.mk 0 0
  congr 1
  · funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [(hmul _ _).1, (hmul _ _).2, (hinv _).1, (hinv _).2,
        Pi.add_apply, Pi.neg_apply, Pi.zero_apply, winkLin,
        hc2_v.1, hc2_v.2.1, hc2_v.2.2.1, hc2_v.2.2.2.1, hc2_v.2.2.2.2]
      ring
  · change 0 + d.grp + -0 + -d.grp = 0
    funext i; simp

private def winkG1 : Subgroup (WinkSemi k) where
  carrier := {u | u.vec = winkTrans k u.grp}
  mul_mem' {a b} ha hb := by
    change a.vec + winkLin k a.grp b.vec = winkTrans k (a.grp + b.grp)
    rw [ha, hb]
    have hcoc := (winkAction k).transPart_cocycle a.grp b.grp
    dsimp only [winkAction] at hcoc
    rw [hcoc, add_comm]
  one_mem' := by
    change (0 : Fin 6 → k) = winkTrans k 0
    have h0 := (winkAction k).transPart_zero
    dsimp only [winkAction] at h0
    exact h0.symm
  inv_mem' {a} ha := by
    change -(winkLin k (-a.grp) a.vec) = winkTrans k (-a.grp)
    have hcoc := (winkAction k).transPart_cocycle (-a.grp) a.grp
    have h0 := (winkAction k).transPart_zero
    dsimp only [winkAction] at hcoc h0
    rw [neg_add_cancel, h0] at hcoc
    rw [ha]
    exact (eq_neg_of_add_eq_zero_right hcoc.symm).symm

private def winkG2 : Subgroup (WinkSemi k) where
  carrier := {u | u.vec = 0}
  mul_mem' {a b} ha hb := by
    change a.vec + winkLin k a.grp b.vec = 0
    rw [ha, hb, zero_add]
    funext i; fin_cases i <;> simp [winkLin]
  one_mem' := rfl
  inv_mem' {a} ha := by
    change -(winkLin k (-a.grp) a.vec) = 0
    rw [ha]
    funext i; fin_cases i <;> simp [winkLin]

private lemma winkG1_abelian : ∀ x ∈ winkG1 k, ∀ y ∈ winkG1 k, x * y = y * x := by
  intro a ha b hb
  change WinkSemi.mk (a.vec + winkLin k a.grp b.vec) (a.grp + b.grp) =
    WinkSemi.mk (b.vec + winkLin k b.grp a.vec) (b.grp + a.grp)
  have h1 : a.vec + winkLin k a.grp b.vec = winkTrans k (a.grp + b.grp) := by
    rw [ha, hb]
    have hcoc := (winkAction k).transPart_cocycle a.grp b.grp
    dsimp only [winkAction] at hcoc
    rw [hcoc, add_comm]
  have h2 : b.vec + winkLin k b.grp a.vec = winkTrans k (b.grp + a.grp) := by
    rw [ha, hb]
    have hcoc := (winkAction k).transPart_cocycle b.grp a.grp
    dsimp only [winkAction] at hcoc
    rw [hcoc, add_comm]
  rw [h1, h2, add_comm a.grp b.grp]

private lemma winkG2_abelian : ∀ x ∈ winkG2 k, ∀ y ∈ winkG2 k, x * y = y * x := by
  intro a ha b hb
  have h0 : ∀ g : Fin 2 → k, winkLin k g 0 = 0 := fun g => by
    funext i; fin_cases i <;> simp [winkLin]
  change WinkSemi.mk (a.vec + winkLin k a.grp b.vec) (a.grp + b.grp) =
    WinkSemi.mk (b.vec + winkLin k b.grp a.vec) (b.grp + a.grp)
  rw [ha, hb, h0, h0, add_comm a.grp b.grp]

private lemma wink_double_coset_disjoint :
    ∀ γ x : WinkSemi k, x ∈ winkG1 k → γ * x * γ⁻¹ ∈ winkG2 k → x = 1 := by
  intro γ x hx hconj
  have hxvec : x.vec = winkTrans k x.grp := hx
  have hconj0 : (γ * x * γ⁻¹).vec = 0 := hconj
  -- Compute (γ * x * γ⁻¹).vec = γ.vec + winkLin γ.grp (x.vec - winkLin x.grp (winkLin (-γ.grp) γ.vec))
  -- Equivalently, (γ * x * γ⁻¹) ∈ G₂ means γ * x = (0, x.grp) * γ!
  -- Specifically, apply winkLin (-γ.grp) to hconj0:
  have hact_fix : (winkAction k).act x.grp (-(winkLin k (-γ.grp) γ.vec)) =
      -(winkLin k (-γ.grp) γ.vec) := by
    dsimp only [UnipotentAffineAction.act, winkAction]
    rw [← hxvec]
    have hmul : (γ * x * γ⁻¹).vec =
        γ.vec + winkLin k γ.grp x.vec + winkLin k (γ.grp + x.grp) (-(winkLin k (-γ.grp) γ.vec)) := by
      change (γ.vec + winkLin k γ.grp x.vec) + winkLin k (γ.grp + x.grp) (-(winkLin k (-γ.grp) γ.vec)) = _
      rfl
    rw [hmul] at hconj0
    have hlin := congrArg (winkLin k (-γ.grp)) hconj0
    have hzero : winkLin k (-γ.grp) 0 = 0 := by funext i; fin_cases i <;> simp [winkLin]
    have hadd := (winkAction k).linPart_add
    have hcomp := (winkAction k).linPart_comp
    have hl0 := (winkAction k).linPart_zero
    dsimp only [winkAction] at hadd hcomp hl0
    rw [hzero, hadd, hadd, hcomp, hcomp, neg_add_cancel, hl0,
      show -γ.grp + (γ.grp + x.grp) = x.grp by funext i; simp] at hlin
    funext i
    have hi := congrFun hlin i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
    have hdiff : (winkLin k x.grp (-winkLin k (-γ.grp) γ.vec) i + x.vec i) -
        (-winkLin k (-γ.grp) γ.vec i) =
        winkLin k (-γ.grp) γ.vec i + x.vec i + winkLin k x.grp (-winkLin k (-γ.grp) γ.vec) i := by ring
    rw [hi] at hdiff
    exact sub_eq_zero.mp hdiff
  have hxgrp : x.grp = 0 := winkAction_isFree k _ _ hact_fix
  have hxvec0 : x.vec = 0 := by
    rw [hxvec, hxgrp]
    exact (winkAction k).transPart_zero
  cases x
  dsimp only at hxgrp hxvec0
  subst hxgrp hxvec0
  rfl

private noncomputable def winkDoubleCosetEquiv :
    Quot (DoubleCosetRel (winkG1 k) (winkG2 k)) ≃ Quot (winkAction k).SameOrbit where
  toFun := Quot.lift (fun u : WinkSemi k => Quot.mk (winkAction k).SameOrbit u.vec) <| by
    rintro u v ⟨g₁, hg₁, g₂, hg₂, rfl⟩
    apply Quot.sound
    refine ⟨g₁.grp, ?_⟩
    have hg₁' : g₁.vec = winkTrans k g₁.grp := hg₁
    have hg₂' : g₂.vec = 0 := hg₂
    have h0 : ∀ g : Fin 2 → k, winkLin k g 0 = 0 := fun g => by
      funext i; fin_cases i <;> simp [winkLin]
    change winkLin k g₁.grp u.vec + winkTrans k g₁.grp =
      (g₁.vec + winkLin k g₁.grp u.vec) + winkLin k (g₁.grp + u.grp) g₂.vec
    rw [hg₁', hg₂', h0, add_zero, add_comm]
  invFun := Quot.lift (fun x : Fin 6 → k => Quot.mk (DoubleCosetRel (winkG1 k) (winkG2 k)) ⟨x, 0⟩) <| by
    rintro x y ⟨g, rfl⟩
    apply Quot.sound
    refine ⟨⟨winkTrans k g, g⟩, rfl, ⟨0, -g⟩, rfl, ?_⟩
    have h0 : ∀ h : Fin 2 → k, winkLin k h 0 = 0 := fun h => by
      funext i; fin_cases i <;> simp [winkLin]
    change WinkSemi.mk (winkLin k g x + winkTrans k g) 0 =
      WinkSemi.mk ((winkTrans k g + winkLin k g x) + winkLin k (g + 0) 0) ((g + 0) + -g)
    rw [h0, add_zero, add_zero, add_neg_cancel, add_comm (winkTrans k g)]
  left_inv q := by
    induction q using Quot.ind with
    | _ u =>
      apply Quot.sound
      refine ⟨1, (winkG1 k).one_mem, ⟨0, u.grp⟩, rfl, ?_⟩
      have h0 : ∀ h : Fin 2 → k, winkLin k h 0 = 0 := fun h => by
        funext i; fin_cases i <;> simp [winkLin]
      cases u with
      | mk uv ug =>
        change WinkSemi.mk uv ug =
          WinkSemi.mk ((0 + winkLin k 0 uv) + winkLin k (0 + 0) 0) ((0 + 0) + ug)
        have hl0 := (winkAction k).linPart_zero uv
        dsimp only [winkAction] at hl0
        rw [hl0, h0, zero_add, add_zero, zero_add, zero_add]
  right_inv q := by
    induction q using Quot.ind with
    | _ x => rfl

end WinkelmannAction

end OMA.P_mo_362496

open OMA.S_mo_362496 OMA.P_mo_362496 in
theorem OMA.solution : type_of% @OMA.S_mo_362496.main := by
  intro k _ _
  refine ⟨winkAction k, winkAction_isFree k, wink_orbit_separation k,
    ⟨missingPointHom k, missingPointHom_not_eval k⟩, ?_, ?_⟩
  · intro m p ⟨hsurj, hpts⟩
    rcases hpts (fun i => missingPointHom k (p i)) with ⟨x, hx⟩
    have heq : ∀ f : (winkAction k).InvRing, missingPointHom k f = MvPolynomial.eval x f.1 := by
      intro f
      rcases hsurj f with ⟨q, rfl⟩
      have hhom : (missingPointHom k).comp (MvPolynomial.aeval p) =
          (MvPolynomial.aeval x).comp
            (((winkAction k).InvRing.val).comp (MvPolynomial.aeval p)) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [hx i]
      exact AlgHom.congr_fun hhom q
    rcases missingPointHom_not_eval k x with ⟨f, hf⟩
    exact hf (heq f)
  · exact ⟨WinkSemi k, inferInstance, winkG1 k, winkG2 k,
      winkSemi_nilpotent_3 k, winkG1_abelian k, winkG2_abelian k,
      wink_double_coset_disjoint k, ⟨winkDoubleCosetEquiv k⟩⟩
