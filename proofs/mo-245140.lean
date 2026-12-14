import OMAStatements.S_mo_245140

namespace OMA.S_mo_245140
open Matrix Fin.NatCast Finset

lemma weighted_pow {n : ℕ} [NeZero n] (w : Fin n → ℂ) (k : ℕ) (i j : Fin n) :
    ((weighted w)^k) i j = if i = j + (k : Fin n) then arcWeight w j k else 0 := by
  induction k generalizing i with
  | zero => simp [arcWeight, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih, weighted]
    rw [Finset.sum_eq_single (j + (k : Fin n))]
    · simp only [if_true, Nat.cast_succ, arcWeight, Finset.prod_range_succ]
      by_cases hi : i = j + (k : Fin n) + 1
      · rw [if_pos hi, if_pos (by rw [hi, add_assoc]), mul_comm]
      · rw [if_neg hi, if_neg (by intro h; apply hi; rw [h, add_assoc])]; simp
    · intro b _ hb; simp [hb]
    · simp

lemma arcWeight_self {n : ℕ} [NeZero n] (w : Fin n → ℂ) (j : Fin n) :
    arcWeight w j n = ∏ i, w i := by
  unfold arcWeight
  rw [← Fin.prod_univ_eq_prod_range (fun t => w (j + (t : Fin n)))]
  simp only [Fin.cast_val_eq_self]
  exact Fintype.prod_equiv (Equiv.addLeft j) _ _ (fun _ => rfl)

lemma weighted_pow_self {n : ℕ} [NeZero n] (w : Fin n → ℂ) :
    (weighted w)^n = (∏ i, w i) • 1 := by
  ext i j
  rw [weighted_pow, arcWeight_self, Fin.natCast_self, add_zero]
  simp [Matrix.one_apply]

lemma col_disp {m n : ℕ} [NeZero m] [NeZero n] (w : Fin m → ℂ) (z : Fin n → ℂ) (X : Mat m n)
    (k : Fin n) : col (weighted w * X - X * weighted z) k
      = weighted w *ᵥ col X k - z k • col X (k+1) := by
  funext i
  simp only [col, Matrix.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  rw [Finset.sum_eq_single (k+1)]
  · simp [weighted]; ring
  · intro b _ hb; simp [weighted, hb]
  · simp

lemma telescope {m n : ℕ} (A : Mat m m) (B : Mat n n) (X : Mat m n) (k : ℕ) :
    ∑ j ∈ range k, A^(k-1-j) * (A*X - X*B) * B^j = A^k * X - X * B^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have : ∑ j ∈ range k, A^(k+1-1-(j+1)) * (A*X - X*B) * B^(j+1)
        = (∑ j ∈ range k, A^(k-1-j) * (A*X - X*B) * B^j) * B := by
      rw [Matrix.sum_mul]; refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [pow_succ, ← Matrix.mul_assoc, show k+1-1-(j+1) = k-1-j by omega]
    rw [this, ih]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, Matrix.mul_one, pow_succ]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel

lemma geom_id {I : Type*} [Fintype I] [DecidableEq I] (C : Matrix I I ℂ) (β : ℂ) (h : ℕ) :
    (∑ j ∈ range h, β^(h-1-j) • C^j) * (C - β • 1) = C^h - β^h • 1 := by
  have hc : Commute C (β • (1 : Matrix I I ℂ)) := (Commute.one_right C).smul_right β
  have := hc.geom_sum₂_mul h
  rw [smul_pow, one_pow] at this
  rw [← this]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one]

lemma resolvent_mul {I : Type*} [Fintype I] [DecidableEq I] (C : Matrix I I ℂ) (β γ : ℂ) (h : ℕ)
    (hC : C^h = γ • 1) (hne : γ - β^h ≠ 0) :
    resolventPoly C β γ h * (C - β • 1) = 1 := by
  unfold resolventPoly
  rw [Matrix.smul_mul, geom_id, hC, ← sub_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]

lemma gcd_facts (m n : ℕ) (hm : 0 < m) (_hn : 0 < n) :
    ∃ a b, m = m.gcd n * a ∧ n = m.gcd n * b ∧ a = m / m.gcd n ∧ b = n / m.gcd n ∧
      Nat.Coprime a b ∧ 0 < a ∧ 0 < m.gcd n := by
  have hg : 0 < m.gcd n := Nat.gcd_pos_of_pos_left n hm
  refine ⟨m / m.gcd n, n / m.gcd n, (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm, rfl, rfl,
    Nat.coprime_div_gcd_div_gcd hg, Nat.div_pos (Nat.gcd_le_left n hm) hg, hg⟩

lemma output_eq {m n : ℕ} (T : Access m n) (X Y : Mat m n)
    (h : ∀ p ∈ T.queries X, X p.1 p.2 = Y p.1 p.2) : T.output X = T.output Y := by
  induction T with
  | stop v => rfl
  | read i j br ih =>
    simp only [Access.queries, List.mem_cons, forall_eq_or_imp] at h
    simp only [Access.output]
    rw [← h.1]
    exact ih _ h.2

end OMA.S_mo_245140

theorem OMA.solution : type_of% @OMA.S_mo_245140.main := by
  open OMA.S_mo_245140 Matrix Finset Fin.NatCast in
  intro m n _ _
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hw0 : ∀ X : Mat m n, weighted (fun _ : Fin m => (0:ℂ)) * X -
      X * weighted (fun _ : Fin n => (0:ℂ)) = 0 := by
    intro X
    have h1 : weighted (fun _ : Fin m => (0:ℂ)) = 0 := by ext i j; simp [weighted]
    have h2 : weighted (fun _ : Fin n => (0:ℂ)) = 0 := by ext i j; simp [weighted]
    rw [h1, h2]; simp
  refine ⟨hw0, ?_, fun w z => ?_⟩
  · intro T hT
    have hall : ∀ i : Fin m, ∀ j : Fin n, (i, j) ∈ T.queries 0 := by
      intro i j
      by_contra hq
      let E : Mat m n := fun a b => if a = i ∧ b = j then 1 else 0
      have heq : T.output 0 = T.output E := by
        apply output_eq
        intro p hp
        have : p ≠ (i, j) := fun h => hq (h ▸ hp)
        simp only [E, Matrix.zero_apply]
        rw [if_neg]
        rintro ⟨h1, h2⟩; exact this (Prod.ext h1 h2)
      rw [hT 0 (hw0 0), hT E (hw0 E)] at heq
      have := congrFun heq i
      simp only [mulVec, dotProduct, E, mul_one] at this
      rw [Finset.sum_eq_single j (by intro b _ hb; simp) (by simp)] at this
      simp at this
    calc m * n = (Finset.univ : Finset (Fin m × Fin n)).card := by simp
      _ ≤ (T.queries 0).toFinset.card := by
          apply Finset.card_le_card
          intro p _
          simpa using hall p.1 p.2
      _ ≤ (T.queries 0).length := List.toFinset_card_le _
  · intro A B β γ h
    obtain ⟨a, b, hm, hn, ha, hb, hab, ha0, hg⟩ := gcd_facts m n hm0 hn0
    have hh : h = a := ha.symm
    have hγ : γ = (∏ i, w i)^b := by rw [hb]
    have hA : A^m = (∏ i, w i) • 1 := weighted_pow_self w
    have hB : B^n = β • 1 := weighted_pow_self z
    have hna : n * a = m * b := by
      have e1 : n * a = m.gcd n * b * a := by rw [← hn]
      have e2 : m * b = m.gcd n * a * b := by rw [← hm]
      rw [e1, e2]; ring
    have hC : (A^n)^h = γ • 1 := by
      rw [← pow_mul, hh, hγ, hna, pow_mul, hA, smul_pow, one_pow]
    have hinv : γ - β^h ≠ 0 → resolventPoly (A^n) β γ h * (A^n - β • 1) = 1 :=
      fun hne => resolvent_mul _ _ _ _ hC hne
    refine ⟨⟨?_, fun hne => isUnit_det_of_left_inverse (hinv hne)⟩, ?_, ?_, ?_⟩
    · intro hu heq0
      have hγβ : γ = β^h := sub_eq_zero.mp heq0
      have hh0 : h ≠ 0 := by rw [hh]; exact ha0.ne'
      by_cases hβ : β = 0
      · have hγ0 : γ = 0 := by rw [hγβ, hβ, zero_pow hh0]
        have hα : (∏ i, w i) = 0 := (pow_eq_zero_iff'.mp (hγ ▸ hγ0)).1
        rw [hβ, zero_smul, sub_zero, Matrix.det_pow] at hu
        have hdA : A.det ^ m = 0 := by
          rw [← Matrix.det_pow, hA, hα, zero_smul, Matrix.det_zero]
        rw [(pow_eq_zero_iff'.mp hdA).1, zero_pow hn0.ne'] at hu
        exact not_isUnit_zero hu
      · set M := A^n - β • (1 : Matrix (Fin m) (Fin m) ℂ) with hMdef
        set P := ∑ j ∈ range h, β^(h-1-j) • (A^n)^j with hPdef
        have hPM : P * M = 0 := by
          rw [hPdef, hMdef, geom_id, hC, hγβ, sub_self]
        have hP0 : P = 0 := by
          have := Matrix.mul_nonsing_inv M hu
          calc P = P * (M * M⁻¹) := by rw [this, Matrix.mul_one]
            _ = 0 := by rw [← Matrix.mul_assoc, hPM, Matrix.zero_mul]
        have h00 := congrFun (congrFun hP0 0) 0
        rw [hPdef, Matrix.sum_apply, Finset.sum_eq_single 0] at h00
        · simp at h00
          exact hβ h00.1
        · intro j hj hj0
          rw [Finset.mem_range] at hj
          rw [Matrix.smul_apply, ← pow_mul]
          have : ((weighted w)^(n*j)) 0 0 = 0 := by
            rw [weighted_pow, if_neg]
            intro hc
            rw [zero_add, eq_comm, Fin.natCast_eq_zero] at hc
            have h2 : m.gcd n * a ∣ m.gcd n * (b * j) := by
              rw [← hm, ← mul_assoc, ← hn]; exact hc
            have h3 : a ∣ j * b := by
              rw [mul_comm j]; exact Nat.dvd_of_mul_dvd_mul_left hg h2
            have h4 := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) (hab.dvd_of_dvd_mul_right h3)
            omega
          show β ^ (h - 1 - j) • ((weighted w)^(n*j)) 0 0 = 0
          rw [this, smul_zero]
        · simp [hh0]
    · intro r g f X x hF hne
      have hterm : ∀ j ∈ range n, (∑ l, ((f l) ⬝ᵥ ((B^j) *ᵥ x)) • ((A^(n-1-j)) *ᵥ g l))
          = (A^(n-1-j) * (A*X - X*B) * B^j) *ᵥ x := by
        intro j _
        rw [hF, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec,
          Matrix.mulVec_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, Matrix.mulVec_smul]
      rw [Finset.sum_congr rfl hterm, ← Matrix.sum_mulVec, telescope, hB, Matrix.mulVec_mulVec,
        show A^n * X - X * (β • (1 : Matrix (Fin n) (Fin n) ℂ))
            = (A^n - β • (1 : Matrix (Fin m) (Fin m) ℂ)) * X by
          rw [Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul],
        ← Matrix.mul_assoc, hinv hne, Matrix.one_mul]
    · intro X F side hF h0 hz k
      induction k with
      | zero => simp [columnFrom, h0]
      | succ k ih =>
        have hcd := col_disp w z X (k : Fin n)
        rw [hF] at hcd
        simp only [columnFrom]
        split_ifs with hk
        · rw [Nat.cast_succ]; exact hz _ hk
        · rw [ih, hcd, Nat.cast_succ]
          rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hk, one_smul]
    · intro X F hF k
      induction k with
      | zero => simp [arcWeight]
      | succ k ih =>
        have hcd := col_disp w z X (k : Fin n)
        rw [hF] at hcd
        have harc : arcWeight z 0 (k+1) = arcWeight z 0 k * z (k : Fin n) := by
          simp [arcWeight, Finset.prod_range_succ]
        have hsum : ∑ j ∈ range k, arcWeight z 0 j • (A^(k+1-1-j) *ᵥ S_mo_245140.col F (j : Fin n))
            = A *ᵥ ∑ j ∈ range k, arcWeight z 0 j • (A^(k-1-j) *ᵥ S_mo_245140.col F (j : Fin n)) := by
          rw [Matrix.mulVec_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [Finset.mem_range] at hj
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ',
            show k - 1 - j + 1 = k + 1 - 1 - j by omega]
        have hz' : z (k : Fin n) • S_mo_245140.col X ((k+1 : ℕ) : Fin n)
            = A *ᵥ S_mo_245140.col X (k : Fin n) - S_mo_245140.col F (k : Fin n) := by
          rw [Nat.cast_succ, hcd]; abel
        rw [harc, ← smul_smul, hz', smul_sub, ← Matrix.mulVec_smul, ih, Finset.sum_range_succ,
          hsum, Matrix.mulVec_sub, pow_succ', ← Matrix.mulVec_mulVec,
          show k + 1 - 1 - k = 0 by omega, pow_zero, Matrix.one_mulVec]
        abel
