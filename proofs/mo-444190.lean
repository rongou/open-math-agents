import OMAStatements.S_mo_444190

namespace OMA.P_mo_444190

open OMA.S_mo_444190

/-! ### Helper lemmas for `finSum` -/

private lemma finSum_zero {M : Type} (zero : M) (add : M → M → M)
    (h_zero_add : ∀ a, add zero a = a) :
    ∀ {n : Nat}, finSum zero add (fun _ : Fin n => zero) = zero
  | 0 => rfl
  | _ + 1 => by
    simp only [finSum]
    rw [finSum_zero zero add h_zero_add, h_zero_add]

private lemma finSum_add {M : Type} (zero : M) (add : M → M → M)
    (h_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (h_zero_add : ∀ a, add zero a = a)
    (h_comm : ∀ a b, add a b = add b a) :
    ∀ {n : Nat} (f g : Fin n → M),
      finSum zero add (fun k => add (f k) (g k)) =
      add (finSum zero add f) (finSum zero add g)
  | 0, _, _ => (h_zero_add zero).symm
  | _ + 1, f, g => by
    simp only [finSum]
    rw [finSum_add zero add h_assoc h_zero_add h_comm (fun k => f k.succ) (fun k => g k.succ)]
    rw [h_assoc, ← h_assoc (g ⟨0, _⟩), h_comm (g ⟨0, _⟩), h_assoc, ← h_assoc]

private lemma finSum_comm {M : Type} (zero : M) (add : M → M → M)
    (h_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (h_zero_add : ∀ a, add zero a = a)
    (h_comm : ∀ a b, add a b = add b a) :
    ∀ {m n : Nat} (f : Fin m → Fin n → M),
      finSum zero add (fun a => finSum zero add (fun b => f a b)) =
      finSum zero add (fun b => finSum zero add (fun a => f a b))
  | 0, _, _ => (finSum_zero zero add h_zero_add).symm
  | _ + 1, _, f => by
    simp only [finSum]
    rw [finSum_comm zero add h_assoc h_zero_add h_comm (fun a b => f a.succ b)]
    rw [← finSum_add zero add h_assoc h_zero_add h_comm]

private lemma finSum_map {M N : Type} (zM : M) (addM : M → M → M)
    (zN : N) (addN : N → N → N) (F : M → N)
    (h_zero : F zM = zN) (h_add : ∀ a b, F (addM a b) = addN (F a) (F b)) :
    ∀ {n : Nat} (f : Fin n → M),
      F (finSum zM addM f) = finSum zN addN (fun k => F (f k))
  | 0, _ => h_zero
  | _ + 1, f => by
    simp only [finSum]
    rw [h_add, finSum_map zM addM zN addN F h_zero h_add]

/-! ### Helper lemmas for word operations (`finRev`, `finCons`, `finSnoc`, `splice2`) -/

private lemma finRev_finRev {n i : Nat} (I : Fin i → Fin n) :
    finRev (finRev I) = I := by
  funext k
  simp only [finRev]
  congr 1
  apply Fin.ext
  dsimp only
  omega

private lemma finRev_finSnoc {n i : Nat} (J : Fin i → Fin n) (r : Fin n) :
    finRev (finSnoc J r) = finCons r (finRev J) := by
  funext k
  rcases k with ⟨_ | m, hk⟩
  · simp [finRev, finSnoc, finCons]
  · simp only [finRev, finSnoc, finCons]
    have hlt : i + 1 - 1 - (m + 1) < i := by omega
    simp only [hlt, dite_true]
    congr 1
    apply Fin.ext
    dsimp only
    omega

private lemma finRev_splice2 {n i : Nat} (j : Nat) (hj : j + 2 ≤ i)
    (p : Fin j → Fin n) (a b : Fin n) (s : Fin (i - j - 2) → Fin n) :
    finRev (splice2 j hj p a b s) =
    splice2 (i - j - 2) (by omega) (finRev s) b a
      (fun k => finRev p ⟨k.val, by omega⟩) := by
  funext k
  simp only [finRev, splice2]
  cases Decidable.em (k.val < i - j - 2) with
  | inl h1 =>
    have ha : ¬ (i - 1 - k.val < j) := by omega
    have hb : ¬ (i - 1 - k.val = j) := by omega
    have hc : ¬ (i - 1 - k.val = j + 1) := by omega
    rw [dif_neg ha, dif_neg hb, dif_neg hc, dif_pos h1]
    congr 1; apply Fin.ext; dsimp only; omega
  | inr h1 =>
    cases Decidable.em (k.val = i - j - 2) with
    | inl h2 =>
      have ha : ¬ (i - 1 - k.val < j) := by omega
      have hb : ¬ (i - 1 - k.val = j) := by omega
      have hc : i - 1 - k.val = j + 1 := by omega
      rw [dif_neg ha, dif_neg hb, dif_pos hc, dif_neg h1, dif_pos h2]
    | inr h2 =>
      cases Decidable.em (k.val = i - j - 2 + 1) with
      | inl h3 =>
        have ha : ¬ (i - 1 - k.val < j) := by omega
        have hb : i - 1 - k.val = j := by omega
        rw [dif_neg ha, dif_pos hb, dif_neg h1, dif_neg h2, dif_pos h3]
      | inr h3 =>
        have ha : i - 1 - k.val < j := by omega
        rw [dif_pos ha, dif_neg h1, dif_neg h2, dif_neg h3]
        congr 1; apply Fin.ext; dsimp only; omega

private lemma finCons_splice2 {n i : Nat} (r : Fin n) (j : Nat) (hj : j + 2 ≤ i)
    (p : Fin j → Fin n) (a b : Fin n) (s : Fin (i - j - 2) → Fin n) :
    finCons r (splice2 j hj p a b s) =
    splice2 (j + 1) (by omega) (finCons r p) a b (fun k => s ⟨k.val, by omega⟩) := by
  funext k
  rcases k with ⟨_ | m, hk⟩
  · simp only [finCons, splice2]
    have h0 : 0 < j + 1 := Nat.zero_lt_succ j
    rw [dif_pos h0]
  · simp only [finCons, splice2]
    cases Decidable.em (m < j) with
    | inl h1 =>
      have h1' : m + 1 < j + 1 := by omega
      rw [dif_pos h1, dif_pos h1']
    | inr h1 =>
      have h1' : ¬ (m + 1 < j + 1) := by omega
      cases Decidable.em (m = j) with
      | inl h2 =>
        have h2' : m + 1 = j + 1 := by omega
        rw [dif_neg h1, dif_pos h2, dif_neg h1', dif_pos h2']
      | inr h2 =>
        have h2' : ¬ (m + 1 = j + 1) := by omega
        cases Decidable.em (m = j + 1) with
        | inl h3 =>
          have h3' : m + 1 = j + 1 + 1 := by omega
          rw [dif_neg h1, dif_neg h2, dif_pos h3, dif_neg h1', dif_neg h2', dif_pos h3']
        | inr h3 =>
          have h3' : ¬ (m + 1 = j + 1 + 1) := by omega
          rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h1', dif_neg h2', dif_neg h3']
          congr 1; apply Fin.ext; dsimp only; omega

private lemma finCons_finCons_eq_splice2 {n i : Nat} (a b : Fin n) (s : Fin i → Fin n) :
    finCons a (finCons b s) =
    splice2 0 (by omega) Fin.elim0 a b (fun k => s ⟨k.val, by omega⟩) := by
  funext k
  rcases k with ⟨_ | _ | m, hk⟩
  · rfl
  · rfl
  · simp only [finCons, splice2]
    rw [dif_neg (Nat.not_lt_zero _), dif_neg (Nat.succ_ne_zero _),
        dif_neg (fun h => Nat.succ_ne_zero m (Nat.succ.inj h))]
    rfl

/-! ### Part 1: Equivalence & Intertwining -/

private def phiEquiv {K : CommRingData} (A : AlgData K) (n i : Nat) :
    TensorTerm A n i ≃ HomTerm A n i where
  toFun := phiMap A n i
  invFun f I := f (finRev I)
  left_inv T := by funext I; simp only [phiMap, finRev_finRev]
  right_inv f := by funext J; simp only [phiMap, finRev_finRev]

private lemma phi_intertwine {K : CommRingData} (A : AlgData K) {n i : Nat}
    (x : Fin n → A.A) (T : TensorTerm A n (i + 1)) :
    phiMap A n i (diff1 A x T) = diff2 A x (phiMap A n (i + 1) T) := by
  funext J
  simp only [phiMap, diff1, diff2]
  congr 1
  funext r
  rw [finRev_finSnoc]

private lemma diff1_leftAct {K : CommRingData} (A : AlgData K) {n i : Nat}
    (x : Fin n → A.A) (a : A.A) (T : TensorTerm A n (i + 1)) :
    diff1 A x (leftAct A a T) = leftAct A a (diff1 A x T) := by
  funext I
  simp only [diff1, leftAct]
  rw [finSum_map A.zero A.add A.zero A.add (A.mul a) (A.mul_zero a) (A.left_distrib a)]
  congr 1
  funext r
  exact A.mul_assoc a (T (finCons r I)) (x r)

private lemma diff2_leftAct {K : CommRingData} (A : AlgData K) {n i : Nat}
    (x : Fin n → A.A) (a : A.A) (f : HomTerm A n (i + 1)) :
    diff2 A x (leftAct A a f) = leftAct A a (diff2 A x f) := by
  funext J
  simp only [diff2, leftAct]
  rw [finSum_map A.zero A.add A.zero A.add (A.mul a) (A.mul_zero a) (A.left_distrib a)]
  congr 1
  funext r
  exact A.mul_assoc a (f (finSnoc J r)) (x r)

private lemma part1 (K : CommRingData) (A : AlgData K) (n : Nat) (x : Fin n → A.A) :
    (∀ i : Nat, ∃ e : TensorTerm A n i ≃ HomTerm A n i,
      (∀ T, e T = phiMap A n i T) ∧
      (∀ a T, e (leftAct A a T) = leftAct A a (e T))) ∧
    (∀ (i : Nat) (T : TensorTerm A n (i + 1)),
      phiMap A n i (diff1 A x T) = diff2 A x (phiMap A n (i + 1) T)) ∧
    (∀ (i : Nat) (a : A.A) (T : TensorTerm A n (i + 1)),
      diff1 A x (leftAct A a T) = leftAct A a (diff1 A x T)) ∧
    (∀ (i : Nat) (a : A.A) (f : HomTerm A n (i + 1)),
      diff2 A x (leftAct A a f) = leftAct A a (diff2 A x f)) :=
  ⟨fun i => ⟨phiEquiv A n i, fun _ => rfl, fun _ _ => rfl⟩,
   fun _ T => phi_intertwine A x T,
   fun _ a T => diff1_leftAct A x a T,
   fun _ a f => diff2_leftAct A x a f⟩

/-! ### Part 2: Exact Correspondence of Koszul Submodules & Closure -/

private lemma inKoszul1_iff_inKoszul2 {K : CommRingData} (A : AlgData K) {n : Nat}
    (Q_perp : (Fin n → Fin n → K.R) → Prop) (i : Nat) (T : TensorTerm A n i) :
    InKoszul1 A Q_perp i T ↔ InKoszul2 A Q_perp i (phiMap A n i T) := by
  constructor
  · intro h1 j hj u v w hw
    simp only [phiMap]
    have hrev : ∀ a b,
        T (finRev (splice2 j hj u a b v)) =
        T (splice2 (i - j - 2) (by omega) (finRev v) b a
          (fun k => finRev u ⟨k.val, by omega⟩)) := by
      intro a b
      rw [finRev_splice2]
    simp_rw [hrev]
    rw [finSum_comm A.zero A.add A.add_assoc A.zero_add A.add_comm]
    exact h1 (i - j - 2) (by omega) (finRev v) (fun k => finRev u ⟨k.val, by omega⟩) w hw
  · intro h2 j hj p s w hw
    have hspec := h2 (i - j - 2) (by omega) (finRev s) (fun k => finRev p ⟨k.val, by omega⟩) w hw
    simp only [phiMap] at hspec
    have hrev : ∀ a b,
        finRev (splice2 (i - j - 2) (by omega) (finRev s) a b
          (fun k => finRev p ⟨k.val, by omega⟩)) =
        splice2 j hj p b a s := by
      intro a b
      rw [← finRev_splice2 j hj p b a s, finRev_finRev]
    simp_rw [hrev] at hspec
    rw [finSum_comm A.zero A.add A.add_assoc A.zero_add A.add_comm]
    exact hspec

private lemma diff1_preserves_inKoszul1 {K : CommRingData} (A : AlgData K) {n : Nat}
    (x : Fin n → A.A) (Q_perp : (Fin n → Fin n → K.R) → Prop)
    (i : Nat) (T : TensorTerm A n (i + 1)) (hT : InKoszul1 A Q_perp (i + 1) T) :
    InKoszul1 A Q_perp i (diff1 A x T) := by
  intro j hj p s w hw
  simp only [diff1]
  have hsmul : ∀ a b,
      A.smul (w b a) (finSum A.zero A.add (fun r => A.mul (T (finCons r (splice2 j hj p a b s))) (x r))) =
      finSum A.zero A.add (fun r => A.mul (A.smul (w b a) (T (finCons r (splice2 j hj p a b s)))) (x r)) := by
    intro a b
    rw [finSum_map A.zero A.add A.zero A.add (A.smul (w b a)) (A.smul_zero _) (A.smul_add _)]
    congr 1; funext r; exact (A.smul_mul_left _ _ _).symm
  simp_rw [hsmul]
  have hcomm1 : ∀ a,
      finSum A.zero A.add (fun b => finSum A.zero A.add (fun r =>
        A.mul (A.smul (w b a) (T (finCons r (splice2 j hj p a b s)))) (x r))) =
      finSum A.zero A.add (fun r => finSum A.zero A.add (fun b =>
        A.mul (A.smul (w b a) (T (finCons r (splice2 j hj p a b s)))) (x r))) :=
    fun a => finSum_comm A.zero A.add A.add_assoc A.zero_add A.add_comm _
  simp_rw [hcomm1]
  rw [finSum_comm A.zero A.add A.add_assoc A.zero_add A.add_comm]
  have hinner : ∀ r,
      finSum A.zero A.add (fun a => finSum A.zero A.add (fun b =>
        A.mul (A.smul (w b a) (T (finCons r (splice2 j hj p a b s)))) (x r))) = A.zero := by
    intro r
    have hmul : ∀ a,
        finSum A.zero A.add (fun b =>
          A.mul (A.smul (w b a) (T (finCons r (splice2 j hj p a b s)))) (x r)) =
        A.mul (finSum A.zero A.add (fun b =>
          A.smul (w b a) (T (finCons r (splice2 j hj p a b s))))) (x r) := by
      intro a
      exact (finSum_map A.zero A.add A.zero A.add (fun m => A.mul m (x r))
        (A.zero_mul _) (fun u v => A.right_distrib u v (x r)) _).symm
    simp_rw [hmul]
    rw [← finSum_map A.zero A.add A.zero A.add (fun m => A.mul m (x r))
      (A.zero_mul _) (fun u v => A.right_distrib u v (x r))]
    have hsplice : ∀ a b,
        finCons r (splice2 j hj p a b s) =
        splice2 (j + 1) (by omega) (finCons r p) a b (fun k => s ⟨k.val, by omega⟩) :=
      fun a b => finCons_splice2 r j hj p a b s
    simp_rw [hsplice]
    rw [hT (j + 1) (by omega) (finCons r p) (fun k => s ⟨k.val, by omega⟩) w hw, A.zero_mul]
  simp_rw [hinner]
  exact finSum_zero A.zero A.add A.zero_add

private lemma diff2_preserves_inKoszul2 {K : CommRingData} (A : AlgData K) {n : Nat}
    (x : Fin n → A.A) (Q_perp : (Fin n → Fin n → K.R) → Prop)
    (i : Nat) (f : HomTerm A n (i + 1)) (hf : InKoszul2 A Q_perp (i + 1) f) :
    InKoszul2 A Q_perp i (diff2 A x f) := by
  let T : TensorTerm A n (i + 1) := (phiEquiv A n (i + 1)).invFun f
  have hEq : phiMap A n (i + 1) T = f := (phiEquiv A n (i + 1)).right_inv f
  have hT1 : InKoszul1 A Q_perp (i + 1) T :=
    (inKoszul1_iff_inKoszul2 A Q_perp (i + 1) T).2 (by rw [hEq]; exact hf)
  have hdT : InKoszul1 A Q_perp i (diff1 A x T) :=
    diff1_preserves_inKoszul1 A x Q_perp i T hT1
  have h2 := (inKoszul1_iff_inKoszul2 A Q_perp i (diff1 A x T)).1 hdT
  rw [phi_intertwine, hEq] at h2
  exact h2

private lemma part2 (K : CommRingData) (A : AlgData K) (n : Nat) (x : Fin n → A.A)
    (Q_perp : (Fin n → Fin n → K.R) → Prop) :
    (∀ (i : Nat) (T : TensorTerm A n i),
      InKoszul1 A Q_perp i T ↔ InKoszul2 A Q_perp i (phiMap A n i T)) ∧
    (∀ (i : Nat) (T : TensorTerm A n (i + 1)),
      InKoszul1 A Q_perp (i + 1) T → InKoszul1 A Q_perp i (diff1 A x T)) ∧
    (∀ (i : Nat) (f : HomTerm A n (i + 1)),
      InKoszul2 A Q_perp (i + 1) f → InKoszul2 A Q_perp i (diff2 A x f)) :=
  ⟨inKoszul1_iff_inKoszul2 A Q_perp,
   diff1_preserves_inKoszul1 A x Q_perp,
   diff2_preserves_inKoszul2 A x Q_perp⟩

/-! ### Part 3: Chain Complex Property `d² = 0` -/

private lemma diff1_squared {K : CommRingData} (A : AlgData K) {n : Nat}
    (x : Fin n → A.A) (Q_perp : (Fin n → Fin n → K.R) → Prop)
    (hVan : VanishesOnRel A x Q_perp) (i : Nat) (T : TensorTerm A n (i + 2))
    (hT : InKoszul1 A Q_perp (i + 2) T) :
    diff1 A x (diff1 A x T) = fun _ => A.zero := by
  funext s
  simp only [diff1]
  have hmul : ∀ b,
      A.mul (finSum A.zero A.add (fun a => A.mul (T (finCons a (finCons b s))) (x a))) (x b) =
      finSum A.zero A.add (fun a => A.mul (T (finCons a (finCons b s))) (A.mul (x a) (x b))) := by
    intro b
    rw [finSum_map A.zero A.add A.zero A.add (fun m => A.mul m (x b))
      (A.zero_mul _) (fun u v => A.right_distrib u v (x b))]
    congr 1; funext a; exact A.mul_assoc _ _ _
  simp_rw [hmul]
  rw [finSum_comm A.zero A.add A.add_assoc A.zero_add A.add_comm]
  apply hVan (fun a b => T (finCons a (finCons b s)))
  intro w hw
  have hsplice : ∀ a b,
      finCons a (finCons b s) =
      splice2 0 (by omega) Fin.elim0 a b (fun k => s ⟨k.val, by omega⟩) :=
    fun a b => finCons_finCons_eq_splice2 a b s
  simp_rw [hsplice]
  exact hT 0 (by omega) Fin.elim0 (fun k => s ⟨k.val, by omega⟩) w hw

private lemma diff2_squared {K : CommRingData} (A : AlgData K) {n : Nat}
    (x : Fin n → A.A) (Q_perp : (Fin n → Fin n → K.R) → Prop)
    (hVan : VanishesOnRel A x Q_perp) (i : Nat) (f : HomTerm A n (i + 2))
    (hf : InKoszul2 A Q_perp (i + 2) f) :
    diff2 A x (diff2 A x f) = fun _ => A.zero := by
  let T : TensorTerm A n (i + 2) := (phiEquiv A n (i + 2)).invFun f
  have hEq : phiMap A n (i + 2) T = f := (phiEquiv A n (i + 2)).right_inv f
  have hT : InKoszul1 A Q_perp (i + 2) T :=
    (inKoszul1_iff_inKoszul2 A Q_perp (i + 2) T).2 (by rw [hEq]; exact hf)
  have h1 := diff1_squared A x Q_perp hVan i T hT
  have h2 : phiMap A n i (diff1 A x (diff1 A x T)) = diff2 A x (diff2 A x f) := by
    rw [phi_intertwine, phi_intertwine, hEq]
  rw [← h2, h1]
  rfl

private lemma part3 (K : CommRingData) (A : AlgData K) (n : Nat) (x : Fin n → A.A)
    (Q_perp : (Fin n → Fin n → K.R) → Prop) (hVan : VanishesOnRel A x Q_perp) :
    (∀ (i : Nat) (T : TensorTerm A n (i + 2)),
      InKoszul1 A Q_perp (i + 2) T →
      diff1 A x (diff1 A x T) = fun _ => A.zero) ∧
    (∀ (i : Nat) (f : HomTerm A n (i + 2)),
      InKoszul2 A Q_perp (i + 2) f →
      diff2 A x (diff2 A x f) = fun _ => A.zero) :=
  ⟨diff1_squared A x Q_perp hVan, diff2_squared A x Q_perp hVan⟩

/-! ### Part 4 & 5: Concrete Positive & Separating Counter-Witnesses -/

private def intCommRing : CommRingData where
  R := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

private def intAlg : AlgData intCommRing where
  A := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  smul := fun (r : Int) (a : Int) => Int.mul r a
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  mul_zero := Int.mul_zero
  zero_mul := Int.zero_mul
  smul_zero := fun (r : Int) => Int.mul_zero r
  smul_add := fun (r : Int) (a b : Int) => Int.mul_add r a b
  smul_mul_left := fun (r : Int) (a b : Int) => Int.mul_assoc r a b
  smul_mul_right := fun (r : Int) (a b : Int) => by
    change a * (r * b) = r * (a * b)
    rw [← Int.mul_assoc, Int.mul_comm a r, Int.mul_assoc]

private def genX : Fin 2 → intAlg.A
  | ⟨0, _⟩ => show Int from 2
  | ⟨1, _⟩ => show Int from 3

private def symQPerp (w : Fin 2 → Fin 2 → intCommRing.R) : Prop :=
  w ⟨0, by decide⟩ ⟨1, by decide⟩ = w ⟨1, by decide⟩ ⟨0, by decide⟩

private def witnessT : TensorTerm intAlg 2 2 := fun I =>
  show Int from
    match (I ⟨0, by decide⟩).val, (I ⟨1, by decide⟩).val with
    | 0, 1 => 1
    | 1, 0 => -1
    | _, _ => 0

private lemma witness_vanishes : VanishesOnRel intAlg genX symQPerp := by
  intro M hM
  have h00 := hM (fun a b => show Int from if a.val = 0 ∧ b.val = 0 then 1 else 0) rfl
  have h11 := hM (fun a b => show Int from if a.val = 1 ∧ b.val = 1 then 1 else 0) rfl
  have h01 := hM (fun a b => show Int from
    if (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) then 1 else 0) rfl
  dsimp only [finSum, intAlg, Fin.succ, genX] at h00 h11 h01 ⊢
  change Int.add (Int.add (Int.mul 1 (M ⟨0, by decide⟩ ⟨0, by decide⟩))
    (Int.add (Int.mul 0 (M ⟨0, by decide⟩ ⟨1, by decide⟩)) 0))
    (Int.add (Int.add (Int.mul 0 (M ⟨1, by decide⟩ ⟨0, by decide⟩))
      (Int.add (Int.mul 0 (M ⟨1, by decide⟩ ⟨1, by decide⟩)) 0)) 0) = 0 at h00
  change Int.add (Int.add (Int.mul 0 (M ⟨0, by decide⟩ ⟨0, by decide⟩))
    (Int.add (Int.mul 0 (M ⟨0, by decide⟩ ⟨1, by decide⟩)) 0))
    (Int.add (Int.add (Int.mul 0 (M ⟨1, by decide⟩ ⟨0, by decide⟩))
      (Int.add (Int.mul 1 (M ⟨1, by decide⟩ ⟨1, by decide⟩)) 0)) 0) = 0 at h11
  change Int.add (Int.add (Int.mul 0 (M ⟨0, by decide⟩ ⟨0, by decide⟩))
    (Int.add (Int.mul 1 (M ⟨0, by decide⟩ ⟨1, by decide⟩)) 0))
    (Int.add (Int.add (Int.mul 1 (M ⟨1, by decide⟩ ⟨0, by decide⟩))
      (Int.add (Int.mul 0 (M ⟨1, by decide⟩ ⟨1, by decide⟩)) 0)) 0) = 0 at h01
  change Int.add (Int.add (Int.mul (M ⟨0, by decide⟩ ⟨0, by decide⟩) (Int.mul 2 2))
    (Int.add (Int.mul (M ⟨0, by decide⟩ ⟨1, by decide⟩) (Int.mul 2 3)) 0))
    (Int.add (Int.add (Int.mul (M ⟨1, by decide⟩ ⟨0, by decide⟩) (Int.mul 3 2))
      (Int.add (Int.mul (M ⟨1, by decide⟩ ⟨1, by decide⟩) (Int.mul 3 3)) 0)) 0) = 0
  let m00 : Int := M ⟨0, by decide⟩ ⟨0, by decide⟩
  let m01 : Int := M ⟨0, by decide⟩ ⟨1, by decide⟩
  let m10 : Int := M ⟨1, by decide⟩ ⟨0, by decide⟩
  let m11 : Int := M ⟨1, by decide⟩ ⟨1, by decide⟩
  change (1 * m00 + (0 * m01 + 0)) + ((0 * m10 + (0 * m11 + 0)) + 0) = 0 at h00
  change (0 * m00 + (0 * m01 + 0)) + ((0 * m10 + (1 * m11 + 0)) + 0) = 0 at h11
  change (0 * m00 + (1 * m01 + 0)) + ((1 * m10 + (0 * m11 + 0)) + 0) = 0 at h01
  change (m00 * (2 * 2) + (m01 * (2 * 3) + 0)) + ((m10 * (3 * 2) + (m11 * (3 * 3) + 0)) + 0) = 0
  simp only [Int.zero_mul, Int.one_mul, Int.add_zero, Int.zero_add] at h00 h11 h01 ⊢
  rw [h00, h11, Int.zero_mul, Int.zero_mul, Int.zero_add, Int.add_zero]
  have h6 : (2 * 3 : Int) = 3 * 2 := rfl
  rw [h6, ← Int.add_mul, h01, Int.zero_mul]

private lemma witness_inKoszul1 : InKoszul1 intAlg symQPerp 2 witnessT := by
  intro j hj p s w hw
  have hj0 : j = 0 := Nat.le_zero.mp (Nat.le_of_add_le_add_right hj)
  subst hj0
  dsimp only [finSum, intAlg, Fin.succ, witnessT, splice2]
  let w00 : Int := w ⟨0, by decide⟩ ⟨0, by decide⟩
  let w01 : Int := w ⟨0, by decide⟩ ⟨1, by decide⟩
  let w10 : Int := w ⟨1, by decide⟩ ⟨0, by decide⟩
  let w11 : Int := w ⟨1, by decide⟩ ⟨1, by decide⟩
  have hw' : w01 = w10 := hw
  change (w00 * 0 + (w10 * 1 + 0)) + ((w01 * (-1) + (w11 * 0 + 0)) + 0) = 0
  simp only [Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add]
  rw [hw', Int.mul_neg, Int.mul_one, Int.add_right_neg]

private lemma part45 :
    ∃ (K : CommRingData) (A : AlgData K) (n : Nat) (x : Fin n → A.A)
      (Q_perp : (Fin n → Fin n → K.R) → Prop) (T : TensorTerm A n 2),
      VanishesOnRel A x Q_perp ∧
      InKoszul1 A Q_perp 2 T ∧
      diff1 A x T ≠ (fun _ => A.zero) ∧
      diff1 A x (diff1 A x T) = (fun _ => A.zero) ∧
      phiMap A n 1 (diff1 A x T) = diff2 A x (phiMap A n 2 T) ∧
      naiveMap A n 1 (diff1 A x T) ≠ diff2 A x (naiveMap A n 2 T) := by
  refine ⟨intCommRing, intAlg, 2, genX, symQPerp, witnessT,
    witness_vanishes, witness_inKoszul1, ?_,
    diff1_squared intAlg genX symQPerp witness_vanishes 0 witnessT witness_inKoszul1,
    phi_intertwine intAlg genX witnessT, ?_⟩
  · intro h
    have h0 := congrFun h (fun _ => ⟨0, by decide⟩)
    exact (by decide : (-3 : Int) ≠ 0) h0
  · intro h
    have h0 := congrFun h (fun _ => ⟨0, by decide⟩)
    exact (by decide : (-3 : Int) ≠ 3) h0

end OMA.P_mo_444190

theorem OMA.solution : type_of% @OMA.S_mo_444190.main :=
  ⟨OMA.P_mo_444190.part1,
   OMA.P_mo_444190.part2,
   OMA.P_mo_444190.part3,
   OMA.P_mo_444190.part45⟩
