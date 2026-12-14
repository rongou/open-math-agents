import OMAStatements.S_mo_341439

namespace OMA.S_mo_341439

/-! ### Constructive Membership & Basic `AbGrp` / `RAlg` / `RAlgHom` Lemmas -/

private def memDec {α : Type} (decEq : ∀ a b : α, Decidable (a = b)) (x : α) :
    (L : List α) → Decidable (x ∈ L)
  | [] => isFalse (fun h => by cases h)
  | y :: ys =>
    match decEq x y with
    | isTrue hxy => isTrue (by rw [hxy]; exact List.Mem.head ys)
    | isFalse hne =>
      match memDec decEq x ys with
      | isTrue hmem => isTrue (List.Mem.tail y hmem)
      | isFalse hnmem => isFalse (fun h => by
          cases h with
          | head => exact hne rfl
          | tail _ hm => exact hnmem hm)

private theorem ab_add_zero (M : AbGrp) (a : M.carrier) : M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

private theorem ab_add_right_neg (M : AbGrp) (a : M.carrier) : M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem ab_add_left_cancel (M : AbGrp) {a b c : M.carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have h2 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2
  exact h2

private theorem ab_sub_eq_iff (M : AbGrp) (a b c : M.carrier) :
    M.add a (M.neg b) = c ↔ a = M.add b c := by
  constructor
  · intro h
    have h2 := congrArg (M.add b) h
    rw [M.add_comm b (M.add a (M.neg b)), M.add_assoc, M.add_left_neg, ab_add_zero] at h2
    exact h2
  · intro h
    rw [h, M.add_comm b c, M.add_assoc, ab_add_right_neg, ab_add_zero]

private theorem abHom_neg {M1 M2 : AbGrp} (f : AbHom M1 M2) (a : M1.carrier) :
    f.fn (M1.neg a) = M2.neg (f.fn a) := by
  apply ab_add_left_cancel M2 (a := f.fn a)
  rw [← f.map_add, ab_add_right_neg, f.map_zero, ab_add_right_neg]

private theorem alg_add_zero {R : CRing} (A : RAlg R) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem alg_add_right_neg {R : CRing} (A : RAlg R) (a : A.carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem alg_add_left_cancel {R : CRing} (A : RAlg R) {a b c : A.carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h2 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2
  exact h2

private theorem alg_neg_unique {R : CRing} (A : RAlg R) {a b : A.carrier}
    (h : A.add a b = A.zero) : b = A.neg a := by
  apply alg_add_left_cancel A (a := a)
  rw [h, alg_add_right_neg]

private theorem alg_mul_one {R : CRing} (A : RAlg R) (a : A.carrier) : A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

private theorem alg_right_distrib {R : CRing} (A : RAlg R) (a b c : A.carrier) :
    A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm c a, A.mul_comm c b]

private theorem alg_mul_zero {R : CRing} (A : RAlg R) (a : A.carrier) : A.mul a A.zero = A.zero := by
  apply alg_add_left_cancel A (a := A.mul a A.zero)
  rw [← A.left_distrib, A.zero_add, alg_add_zero]

private theorem alg_zero_mul {R : CRing} (A : RAlg R) (a : A.carrier) : A.mul A.zero a = A.zero := by
  rw [A.mul_comm, alg_mul_zero]

private theorem alg_zero_smul {R : CRing} (A : RAlg R) (a : A.carrier) :
    A.smul R.zero a = A.zero := by
  apply alg_add_left_cancel A (a := A.smul R.zero a)
  rw [← A.add_smul, R.zero_add, alg_add_zero]

private theorem alg_smul_zero {R : CRing} (A : RAlg R) (r : R.carrier) :
    A.smul r A.zero = A.zero := by
  apply alg_add_left_cancel A (a := A.smul r A.zero)
  rw [← A.smul_add, A.zero_add, alg_add_zero]

private theorem alg_smul_eq_mul_one {R : CRing} (A : RAlg R) (r : R.carrier) (a : A.carrier) :
    A.smul r a = A.mul (A.smul r A.one) a := by
  rw [A.smul_mul_left, A.one_mul]

private theorem alg_add_neg_eq_zero {R : CRing} (A : RAlg R) {a b : A.carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h2 := congrArg (fun t => A.add t b) h
  rw [A.add_assoc, A.add_left_neg, alg_add_zero, A.zero_add] at h2
  exact h2

private theorem algHom_zero {R : CRing} {A B : RAlg R} (π : RAlgHom A B) :
    π.fn A.zero = B.zero := by
  apply alg_add_left_cancel B (a := π.fn A.zero)
  rw [← π.map_add, A.zero_add, alg_add_zero]

private theorem algHom_neg {R : CRing} {A B : RAlg R} (π : RAlgHom A B) (a : A.carrier) :
    π.fn (A.neg a) = B.neg (π.fn a) := by
  apply alg_neg_unique B
  rw [← π.map_add, alg_add_right_neg, algHom_zero]

/-! ### `algListSum` & Coaction Helper Lemmas -/

private theorem algListSum_map_zero {R : CRing} {α : Type} (A : RAlg R)
    (L : List α) (f : α → A.carrier) (h : ∀ x ∈ L, f x = A.zero) :
    algListSum A (L.map f) = A.zero := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map, algListSum]
    rw [h y (List.Mem.head ys), ih (fun x hx => h x (List.Mem.tail y hx)), A.zero_add]

private theorem algListSum_single {R : CRing} {α : Type} (A : RAlg R)
    (L : List α) (hND : NoDup L) (f : α → A.carrier) (x : α) (hx : x ∈ L)
    (hZero : ∀ y ∈ L, y ≠ x → f y = A.zero) :
    algListSum A (L.map f) = f x := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    rcases hND with _ | ⟨hNotMem, hNDys⟩
    simp only [List.map, algListSum]
    rcases hx with _ | ⟨_, hxys⟩
    · have hTail : algListSum A (ys.map f) = A.zero := by
        apply algListSum_map_zero A ys f
        intro z hz
        apply hZero z (List.Mem.tail _ hz)
        intro hzy
        rw [hzy] at hz
        exact hNotMem hz
      rw [hTail, alg_add_zero]
    · have hyne : y ≠ x := by
        intro hyx
        rw [hyx] at hNotMem
        exact hNotMem hxys
      rw [hZero y (List.Mem.head ys) hyne, A.zero_add]
      exact ih hNDys hxys (fun z hz hzx => hZero z (List.Mem.tail y hz) hzx)

private theorem algListSum_map_add {R : CRing} {A B : RAlg R}
    (g : A.carrier → B.carrier) (hZero : g A.zero = B.zero)
    (hAdd : ∀ x y, g (A.add x y) = B.add (g x) (g y)) :
    ∀ (L : List A.carrier), g (algListSum A L) = algListSum B (L.map g)
  | [] => hZero
  | x :: xs => by
    simp only [algListSum, List.map]
    rw [hAdd, algListSum_map_add g hZero hAdd xs]

private theorem algListSum_mul_left {R : CRing} (A : RAlg R) (a : A.carrier) :
    ∀ (L : List A.carrier), A.mul a (algListSum A L) = algListSum A (L.map (A.mul a))
  | [] => alg_mul_zero A a
  | x :: xs => by
    simp only [algListSum, List.map]
    rw [A.left_distrib, algListSum_mul_left A a xs]

private theorem coeff_zero {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A)
    (χ : M.carrier) : C.coeff A.zero χ = A.zero := by
  apply alg_add_left_cancel A (a := C.coeff A.zero χ)
  rw [← C.coeff_add, A.zero_add, alg_add_zero]

private theorem coeff_neg {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A)
    (a : A.carrier) (χ : M.carrier) : C.coeff (A.neg a) χ = A.neg (C.coeff a χ) := by
  apply alg_neg_unique A
  rw [← C.coeff_add, alg_add_right_neg, coeff_zero]

private theorem eigen_zero {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A)
    (χ : M.carrier) : IsEigen C χ A.zero := by
  intro ψ
  rw [coeff_zero]
  cases M.decEq ψ χ <;> rfl

private theorem eigen_add {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A)
    {χ : M.carrier} {a b : A.carrier} (ha : IsEigen C χ a) (hb : IsEigen C χ b) :
    IsEigen C χ (A.add a b) := by
  intro ψ
  rw [C.coeff_add, ha ψ, hb ψ]
  cases M.decEq ψ χ with
  | isTrue _ => rfl
  | isFalse _ => exact A.zero_add A.zero

private theorem eigen_neg {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A)
    {χ : M.carrier} {a : A.carrier} (ha : IsEigen C χ a) :
    IsEigen C χ (A.neg a) := by
  intro ψ
  rw [coeff_neg, ha ψ]
  cases M.decEq ψ χ with
  | isTrue _ => rfl
  | isFalse _ =>
    symm
    apply alg_neg_unique A
    exact A.zero_add A.zero

private theorem eigen_smul {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A)
    {χ : M.carrier} (r : R.carrier) {a : A.carrier} (ha : IsEigen C χ a) :
    IsEigen C χ (A.smul r a) := by
  intro ψ
  rw [C.coeff_smul, ha ψ]
  cases M.decEq ψ χ with
  | isTrue _ => rfl
  | isFalse _ => exact alg_smul_zero A r

private theorem eigen_self {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A)
    {χ : M.carrier} {a : A.carrier} (ha : IsEigen C χ a) : C.coeff a χ = a := by
  have h := ha χ
  cases hdec : M.decEq χ χ with
  | isTrue _ => rw [hdec] at h; exact h
  | isFalse hne => exact False.elim (hne rfl)

private theorem eigen_ne {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A)
    {χ ψ : M.carrier} {a : A.carrier} (ha : IsEigen C χ a) (hne : ψ ≠ χ) :
    C.coeff a ψ = A.zero := by
  have h := ha ψ
  cases hdec : M.decEq ψ χ with
  | isTrue heq => exact False.elim (hne heq)
  | isFalse _ => rw [hdec] at h; exact h

private theorem eigen_not_mem_supp_zero {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A)
    {χ : M.carrier} {a : A.carrier} (ha : IsEigen C χ a) (hNot : χ ∉ C.supp a) :
    a = A.zero := by
  rw [← C.counit a]
  apply algListSum_map_zero A (C.supp a) (C.coeff a)
  intro ψ hψ
  apply eigen_ne C ha
  intro heq
  rw [heq] at hψ
  exact hNot hψ

/-! ### Part 1: Character Eigenspace Direct-Sum Graded-Algebra Decomposition -/

private theorem eigen_mul {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A)
    {χ ψ : M.carrier} {a b : A.carrier} (ha : IsEigen C χ a) (hb : IsEigen C ψ b) :
    IsEigen C (M.add χ ψ) (A.mul a b) := by
  match memDec M.decEq χ (C.supp a) with
  | isFalse hNot =>
    have ha0 : a = A.zero := eigen_not_mem_supp_zero C ha hNot
    rw [ha0, alg_zero_mul]
    exact eigen_zero C (M.add χ ψ)
  | isTrue hMem =>
    intro δ
    rw [C.coeff_mul a b δ]
    have hSingle := algListSum_single A (C.supp a) (C.supp_nodup a)
      (fun γ => A.mul (C.coeff a γ) (C.coeff b (M.add δ (M.neg γ)))) χ hMem
      (fun γ _ hne => by rw [eigen_ne C ha hne, alg_zero_mul])
    rw [hSingle, eigen_self C ha, hb (M.add δ (M.neg χ))]
    cases h1 : M.decEq (M.add δ (M.neg χ)) ψ with
    | isTrue heq1 =>
      have heq2 : δ = M.add χ ψ := (ab_sub_eq_iff M δ χ ψ).mp heq1
      cases h2 : M.decEq δ (M.add χ ψ) with
      | isTrue _ => rfl
      | isFalse hne2 => exact False.elim (hne2 heq2)
    | isFalse hne1 =>
      have hne2 : δ ≠ M.add χ ψ := fun heq2 => hne1 ((ab_sub_eq_iff M δ χ ψ).mpr heq2)
      cases h2 : M.decEq δ (M.add χ ψ) with
      | isTrue heq2 => exact False.elim (hne2 heq2)
      | isFalse _ => exact alg_mul_zero A a

theorem part1 {R : CRing} {M : AbGrp} {A : RAlg R} (C : DiagCoaction M A) :
    (∀ a χ, IsEigen C χ (C.coeff a χ)) ∧
    (∀ (L : List M.carrier) (f : M.carrier → A.carrier),
       NoDup L →
       (∀ χ ∈ L, IsEigen C χ (f χ)) →
       (∀ χ ∈ L, C.coeff (algListSum A (L.map f)) χ = f χ) ∧
       (∀ χ, χ ∉ L → C.coeff (algListSum A (L.map f)) χ = A.zero)) ∧
    IsEigen C M.zero A.one ∧
    (∀ χ ψ a b, IsEigen C χ a → IsEigen C ψ b → IsEigen C (M.add χ ψ) (A.mul a b)) := by
  refine ⟨fun a χ ψ => by rw [C.coassoc a ψ χ]; cases M.decEq ψ χ <;> rfl, ?_,
          fun ψ => by rw [C.coeff_one ψ]; cases M.decEq ψ M.zero <;> rfl,
          fun _ _ _ _ ha hb => eigen_mul C ha hb⟩
  intro L f hND hEig
  have hMapCoeff : ∀ γ : M.carrier,
      C.coeff (algListSum A (L.map f)) γ = algListSum A (L.map (fun χ => C.coeff (f χ) γ)) := by
    intro γ
    rw [algListSum_map_add (fun x => C.coeff x γ) (coeff_zero C γ) (fun x y => C.coeff_add x y γ),
        List.map_map]
    rfl
  constructor
  · intro γ hγ
    rw [hMapCoeff γ]
    have hS := algListSum_single A L hND (fun χ => C.coeff (f χ) γ) γ hγ
      (fun χ hχ hne => eigen_ne C (hEig χ hχ) (fun heq => hne heq.symm))
    rw [hS, eigen_self C (hEig γ hγ)]
  · intro γ hNot
    rw [hMapCoeff γ]
    apply algListSum_map_zero A L (fun χ => C.coeff (f χ) γ)
    intro χ hχ
    apply eigen_ne C (hEig χ hχ)
    intro heq
    rw [heq] at hNot
    exact hNot hχ

/-! ### Part 2: Sub-Torsor Compatibility & Recovery of `L` and `L^{⊗ n}` -/

private theorem equivariant_eigen {R : CRing} {M1 M2 : AbGrp} {A1 A2 : RAlg R}
    (C1 : DiagCoaction M1 A1) (C2 : DiagCoaction M2 A2)
    (χ0 : AbHom M1 M2) (π : RAlgHom A1 A2)
    (hEq : IsEquivariantHom C1 C2 χ0 π)
    {χ : M1.carrier} {a : A1.carrier} (ha : IsEigen C1 χ a) :
    IsEigen C2 (χ0.fn χ) (π.fn a) := by
  match memDec M1.decEq χ (C1.supp a) with
  | isFalse hNot =>
    have ha0 : a = A1.zero := eigen_not_mem_supp_zero C1 ha hNot
    rw [ha0, algHom_zero]
    exact eigen_zero C2 (χ0.fn χ)
  | isTrue hMem =>
    intro ψ
    rw [hEq a ψ]
    refine Eq.trans (algListSum_single A2 (C1.supp a) (C1.supp_nodup a) _ χ hMem ?_) ?_
    · intro γ _ hne
      rw [eigen_ne C1 ha hne, algHom_zero]
      cases M2.decEq (χ0.fn γ) ψ <;> rfl
    · rw [eigen_self C1 ha]
      cases h1 : M2.decEq (χ0.fn χ) ψ with
      | isTrue heq1 =>
        cases h2 : M2.decEq ψ (χ0.fn χ) with
        | isTrue _ => rfl
        | isFalse hne2 => exact False.elim (hne2 heq1.symm)
      | isFalse hne1 =>
        cases h2 : M2.decEq ψ (χ0.fn χ) with
        | isTrue heq2 => exact False.elim (hne1 heq2.symm)
        | isFalse _ => rfl

private theorem torsor_surj_aux {R : CRing} {M : AbGrp} {AT AS : RAlg R}
    (CT : DiagCoaction intAbGrp AT) (CS : DiagCoaction M AS)
    (χ0 : AbHom intAbGrp M) (π : RAlgHom AT AS)
    (hEq : IsEquivariantHom CT CS χ0 π)
    (hCS0 : ∀ b : AS.carrier, IsEigen CS M.zero b → ∃ r : R.carrier, b = AS.smul r AS.one)
    (n : Int) (b : AS.carrier) (hb : IsEigen CS (χ0.fn n) b) :
    ∀ (L : List (AT.carrier × AT.carrier)),
      (∀ p ∈ L, IsEigen CT n p.1 ∧ IsEigen CT (intAbGrp.neg n) p.2) →
      ∃ a : AT.carrier, IsEigen CT n a ∧
        π.fn a = AS.mul b (π.fn (algListSum AT (L.map (fun p => AT.mul p.1 p.2))))
  | [], _ => ⟨AT.zero, eigen_zero CT n, by
      simp only [List.map, algListSum]
      rw [algHom_zero, alg_mul_zero]⟩
  | p :: ps, hL => by
    have hp : IsEigen CT n p.1 ∧ IsEigen CT (intAbGrp.neg n) p.2 := hL p (List.Mem.head ps)
    have hps : ∀ q ∈ ps, IsEigen CT n q.1 ∧ IsEigen CT (intAbGrp.neg n) q.2 :=
      fun q hq => hL q (List.Mem.tail p hq)
    rcases torsor_surj_aux CT CS χ0 π hEq hCS0 n b hb ps hps with ⟨a', ha', hπ'⟩
    have hp2S : IsEigen CS (M.neg (χ0.fn n)) (π.fn p.2) := by
      have h := equivariant_eigen CT CS χ0 π hEq hp.2
      rw [abHom_neg χ0 n] at h
      exact h
    have hbp2 : IsEigen CS M.zero (AS.mul b (π.fn p.2)) := by
      have h := eigen_mul CS hb hp2S
      rw [ab_add_right_neg M (χ0.fn n)] at h
      exact h
    rcases hCS0 (AS.mul b (π.fn p.2)) hbp2 with ⟨r, hr⟩
    refine ⟨AT.add (AT.smul r p.1) a', eigen_add CT (eigen_smul CT r hp.1) ha', ?_⟩
    simp only [List.map, algListSum]
    rw [π.map_add, π.map_smul, hπ', π.map_add, AS.left_distrib, π.map_mul]
    have hHead : AS.smul r (π.fn p.1) = AS.mul b (AS.mul (π.fn p.1) (π.fn p.2)) := by
      rw [alg_smul_eq_mul_one AS r (π.fn p.1), ← hr,
          AS.mul_assoc, AS.mul_comm (π.fn p.2) (π.fn p.1)]
    rw [hHead]

theorem part2 {R : CRing} {M : AbGrp} {AT AS : RAlg R}
    (CT : DiagCoaction intAbGrp AT) (CS : DiagCoaction M AS)
    (χ0 : AbHom intAbGrp M) (π : RAlgHom AT AS)
    (hEq : IsEquivariantHom CT CS χ0 π)
    (hT : IsTorsor CT) (hS : IsTorsor CS) (n : Int) :
    (∀ a, IsEigen CT n a → IsEigen CS (χ0.fn n) (π.fn a)) ∧
    (∀ a1 a2, IsEigen CT n a1 → IsEigen CT n a2 → π.fn a1 = π.fn a2 → a1 = a2) ∧
    (∀ b, IsEigen CS (χ0.fn n) b → ∃ a, IsEigen CT n a ∧ π.fn a = b) := by
  refine ⟨fun _ ha => equivariant_eigen CT CS χ0 π hEq ha, ?_, ?_⟩
  · intro a1 a2 ha1 ha2 hπEq
    let a : AT.carrier := AT.add a1 (AT.neg a2)
    have ha : IsEigen CT n a := eigen_add CT ha1 (eigen_neg CT ha2)
    have hπa : π.fn a = AS.zero := by
      simp only [a]
      rw [π.map_add, algHom_neg, hπEq, alg_add_right_neg]
    rcases hT.2.2 n with ⟨pairs, hPairs, hSumOne⟩
    have hKill : ∀ p ∈ pairs, AT.mul a (AT.mul p.1 p.2) = AT.zero := by
      intro p hp
      have hp2 : IsEigen CT (intAbGrp.neg n) p.2 := (hPairs p hp).2
      have hap2 : IsEigen CT intAbGrp.zero (AT.mul a p.2) := by
        have h := eigen_mul CT ha hp2
        rw [ab_add_right_neg intAbGrp n] at h
        exact h
      rcases hT.2.1 (AT.mul a p.2) hap2 with ⟨r, hr⟩
      have hr0 : r = R.zero := by
        apply hS.1 r
        have h1 := congrArg π.fn hr
        rw [π.map_mul, hπa, alg_zero_mul, π.map_smul, π.map_one] at h1
        exact h1.symm
      rw [hr0, alg_zero_smul] at hr
      rw [AT.mul_comm p.1 p.2, ← AT.mul_assoc, hr, alg_zero_mul]
    have ha0 : a = AT.zero := by
      rw [← alg_mul_one AT a, ← hSumOne, algListSum_mul_left, List.map_map]
      exact algListSum_map_zero AT pairs (fun p => AT.mul a (AT.mul p.1 p.2)) hKill
    exact alg_add_neg_eq_zero AT ha0
  · intro b hb
    rcases hT.2.2 n with ⟨pairs, hPairs, hSumOne⟩
    rcases torsor_surj_aux CT CS χ0 π hEq hS.2.1 n b hb pairs hPairs with ⟨a, ha, hπa⟩
    rw [hSumOne, π.map_one, alg_mul_one] at hπa
    exact ⟨a, ha, hπa⟩

/-! ### Part 3: Homogeneous Function Law `(λ · α)(s) = λ(χ) · α(s)` on `B`-Points -/

theorem part3 {R : CRing} {M : AbGrp} {A B : RAlg R} (C : DiagCoaction M A)
    (lam : GroupPoint M B) (α : RAlgHom A B) (χ : M.carrier) (s : A.carrier)
    (hs : IsEigen C χ s) :
    actEval C lam α s = B.mul (lam.val χ) (α.fn s) := by
  unfold actEval
  match memDec M.decEq χ (C.supp s) with
  | isFalse hNot =>
    have hs0 : s = A.zero := eigen_not_mem_supp_zero C hs hNot
    rw [hs0, algHom_zero, alg_mul_zero]
    apply algListSum_map_zero B (C.supp A.zero) (fun ψ => B.mul (lam.val ψ) (α.fn (C.coeff A.zero ψ)))
    intro ψ _
    rw [coeff_zero, algHom_zero, alg_mul_zero]
  | isTrue hMem =>
    have hS := algListSum_single B (C.supp s) (C.supp_nodup s)
      (fun ψ => B.mul (lam.val ψ) (α.fn (C.coeff s ψ))) χ hMem
      (fun ψ _ hne => by rw [eigen_ne C hs hne, algHom_zero, alg_mul_zero])
    rw [hS, eigen_self C hs]

/-! ### Part 4a: Concrete `μ_2`-Torsor `S = Spec F_3[t]/(t^2 - 1)` over `F_3` -/

private def f3Add (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Neg (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Mul (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

private def mu2Alg : RAlg f3Ring where
  carrier := Fin 3 × Fin 3
  zero := (⟨0, by decide⟩, ⟨0, by decide⟩)
  one := (⟨1, by decide⟩, ⟨0, by decide⟩)
  add := fun x y => (f3Add x.1 y.1, f3Add x.2 y.2)
  neg := fun x => (f3Neg x.1, f3Neg x.2)
  mul := fun x y => (f3Add (f3Mul x.1 y.1) (f3Mul x.2 y.2), f3Add (f3Mul x.1 y.2) (f3Mul x.2 y.1))
  smul := fun r x => (f3Mul r x.1, f3Mul r x.2)
  add_assoc := fun x y z => Prod.ext (f3Ring.add_assoc x.1 y.1 z.1) (f3Ring.add_assoc x.2 y.2 z.2)
  add_comm := fun x y => Prod.ext (f3Ring.add_comm x.1 y.1) (f3Ring.add_comm x.2 y.2)
  zero_add := fun x => Prod.ext (f3Ring.zero_add x.1) (f3Ring.zero_add x.2)
  add_left_neg := fun x => Prod.ext (f3Ring.add_left_neg x.1) (f3Ring.add_left_neg x.2)
  mul_assoc := fun x y z => by
    have h : ∀ a1 a2 b1 b2 c1 c2 : Fin 3,
        (f3Add (f3Mul (f3Add (f3Mul a1 b1) (f3Mul a2 b2)) c1) (f3Mul (f3Add (f3Mul a1 b2) (f3Mul a2 b1)) c2),
         f3Add (f3Mul (f3Add (f3Mul a1 b1) (f3Mul a2 b2)) c2) (f3Mul (f3Add (f3Mul a1 b2) (f3Mul a2 b1)) c1)) =
        (f3Add (f3Mul a1 (f3Add (f3Mul b1 c1) (f3Mul b2 c2))) (f3Mul a2 (f3Add (f3Mul b1 c2) (f3Mul b2 c1))),
         f3Add (f3Mul a1 (f3Add (f3Mul b1 c2) (f3Mul b2 c1))) (f3Mul a2 (f3Add (f3Mul b1 c1) (f3Mul b2 c2)))) := by
      decide
    exact h x.1 x.2 y.1 y.2 z.1 z.2
  mul_comm := fun x y => by
    have h : ∀ a1 a2 b1 b2 : Fin 3,
        (f3Add (f3Mul a1 b1) (f3Mul a2 b2), f3Add (f3Mul a1 b2) (f3Mul a2 b1)) =
        (f3Add (f3Mul b1 a1) (f3Mul b2 a2), f3Add (f3Mul b1 a2) (f3Mul b2 a1)) := by decide
    exact h x.1 x.2 y.1 y.2
  one_mul := fun x => by
    have h : ∀ a1 a2 : Fin 3,
        (f3Add (f3Mul ⟨1, by decide⟩ a1) (f3Mul ⟨0, by decide⟩ a2),
         f3Add (f3Mul ⟨1, by decide⟩ a2) (f3Mul ⟨0, by decide⟩ a1)) = (a1, a2) := by decide
    exact h x.1 x.2
  left_distrib := fun x y z => by
    have h : ∀ a1 a2 b1 b2 c1 c2 : Fin 3,
        (f3Add (f3Mul a1 (f3Add b1 c1)) (f3Mul a2 (f3Add b2 c2)),
         f3Add (f3Mul a1 (f3Add b2 c2)) (f3Mul a2 (f3Add b1 c1))) =
        (f3Add (f3Add (f3Mul a1 b1) (f3Mul a2 b2)) (f3Add (f3Mul a1 c1) (f3Mul a2 c2)),
         f3Add (f3Add (f3Mul a1 b2) (f3Mul a2 b1)) (f3Add (f3Mul a1 c2) (f3Mul a2 c1))) := by
      decide
    exact h x.1 x.2 y.1 y.2 z.1 z.2
  one_smul := fun x => Prod.ext (f3Ring.one_mul x.1) (f3Ring.one_mul x.2)
  mul_smul := fun r s x => Prod.ext (f3Ring.mul_assoc r s x.1) (f3Ring.mul_assoc r s x.2)
  smul_add := fun r x y => Prod.ext (f3Ring.left_distrib r x.1 y.1) (f3Ring.left_distrib r x.2 y.2)
  add_smul := fun r s x => by
    have h : ∀ r s a : Fin 3, f3Mul (f3Add r s) a = f3Add (f3Mul r a) (f3Mul s a) := by decide
    exact Prod.ext (h r s x.1) (h r s x.2)
  smul_mul_left := fun r x y => by
    have h : ∀ r a1 a2 b1 b2 : Fin 3,
        (f3Add (f3Mul (f3Mul r a1) b1) (f3Mul (f3Mul r a2) b2),
         f3Add (f3Mul (f3Mul r a1) b2) (f3Mul (f3Mul r a2) b1)) =
        (f3Mul r (f3Add (f3Mul a1 b1) (f3Mul a2 b2)),
         f3Mul r (f3Add (f3Mul a1 b2) (f3Mul a2 b1))) := by decide
    exact h r x.1 x.2 y.1 y.2

private def mu2Coaction : DiagCoaction z2AbGrp mu2Alg where
  coeff := fun x g => if g.val = 0 then (x.1, ⟨0, by decide⟩) else (⟨0, by decide⟩, x.2)
  supp := fun _ => [⟨0, by decide⟩, ⟨1, by decide⟩]
  supp_nodup := fun _ =>
    NoDup.cons (fun h => by
      cases h with
      | tail _ h2 => cases h2)
      (NoDup.cons (fun h => by cases h) NoDup.nil)
  supp_spec := fun _ χ hNot => by
    rcases χ with ⟨cv, hcv⟩
    match cv with
    | 0 => exact False.elim (hNot (List.Mem.head _))
    | 1 => exact False.elim (hNot (List.Mem.tail _ (List.Mem.head _)))
    | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hcv)))
  counit := fun x => by
    have h : ∀ a1 a2 : Fin 3,
        (f3Add a1 (f3Add ⟨0, by decide⟩ ⟨0, by decide⟩),
         f3Add ⟨0, by decide⟩ (f3Add a2 ⟨0, by decide⟩)) = (a1, a2) := by decide
    exact h x.1 x.2
  coassoc := fun x χ ψ => by
    rcases χ with ⟨cv, hcv⟩
    rcases ψ with ⟨pv, hpv⟩
    match cv, pv with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
    | _ + 2, _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hcv)))
    | _, _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hpv)))
  coeff_add := fun x y χ => by
    rcases χ with ⟨cv, hcv⟩
    match cv with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hcv)))
  coeff_smul := fun r x χ => by
    have h : ∀ r : Fin 3, f3Mul r ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    rcases χ with ⟨cv, hcv⟩
    match cv with
    | 0 => exact Prod.ext rfl (h r).symm
    | 1 => exact Prod.ext (h r).symm rfl
    | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hcv)))
  coeff_one := fun χ => by
    rcases χ with ⟨cv, hcv⟩
    match cv with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hcv)))
  coeff_mul := fun x y χ => by
    have h0 : ∀ a1 a2 b1 b2 : Fin 3,
        (f3Add (f3Mul a1 b1) (f3Mul a2 b2), (⟨0, by decide⟩ : Fin 3)) =
        (f3Add (f3Add (f3Mul a1 b1) (f3Mul ⟨0, by decide⟩ ⟨0, by decide⟩))
               (f3Add (f3Add (f3Mul ⟨0, by decide⟩ ⟨0, by decide⟩) (f3Mul a2 b2)) ⟨0, by decide⟩),
         f3Add (f3Add (f3Mul a1 ⟨0, by decide⟩) (f3Mul ⟨0, by decide⟩ b1))
               (f3Add (f3Add (f3Mul ⟨0, by decide⟩ b2) (f3Mul a2 ⟨0, by decide⟩)) ⟨0, by decide⟩)) := by
      decide
    have h1 : ∀ a1 a2 b1 b2 : Fin 3,
        ((⟨0, by decide⟩ : Fin 3), f3Add (f3Mul a1 b2) (f3Mul a2 b1)) =
        (f3Add (f3Add (f3Mul a1 ⟨0, by decide⟩) (f3Mul ⟨0, by decide⟩ b2))
               (f3Add (f3Add (f3Mul ⟨0, by decide⟩ b1) (f3Mul a2 ⟨0, by decide⟩)) ⟨0, by decide⟩),
         f3Add (f3Add (f3Mul a1 b2) (f3Mul ⟨0, by decide⟩ ⟨0, by decide⟩))
               (f3Add (f3Add (f3Mul ⟨0, by decide⟩ ⟨0, by decide⟩) (f3Mul a2 b1)) ⟨0, by decide⟩)) := by
      decide
    rcases χ with ⟨cv, hcv⟩
    match cv with
    | 0 =>
      change (f3Add (f3Mul x.1 y.1) (f3Mul x.2 y.2), (⟨0, by decide⟩ : Fin 3)) = _
      exact h0 x.1 x.2 y.1 y.2
    | 1 =>
      have h1eq : (⟨1, hcv⟩ : Fin 2) = ⟨1, by decide⟩ := rfl
      change _ = algListSum mu2Alg (List.map (fun ψ => mu2Alg.mul _ (if (z2AbGrp.add ⟨1, by decide⟩ (z2AbGrp.neg ψ)).val = 0 then _ else _)) [⟨0, by decide⟩, ⟨1, by decide⟩])
      exact h1 x.1 x.2 y.1 y.2
    | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hcv)))

theorem part4a :
    ∃ (A : RAlg f3Ring) (C : DiagCoaction z2AbGrp A),
      IsTorsor C ∧
      ∃ t : A.carrier, IsEigen C ⟨1, by decide⟩ t ∧ t ≠ A.zero ∧ A.mul t t = A.one := by
  refine ⟨mu2Alg, mu2Coaction, ?_, (⟨0, by decide⟩, ⟨1, by decide⟩), ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro r hr
      have h : ∀ r : Fin 3, (f3Mul r ⟨1, by decide⟩, f3Mul r ⟨0, by decide⟩) = (⟨0, by decide⟩, ⟨0, by decide⟩) →
          r = ⟨0, by decide⟩ := by decide
      exact h r hr
    · intro x hx
      have hx1 := hx ⟨1, by decide⟩
      have h2 : x.2 = ⟨0, by decide⟩ := congrArg Prod.snd hx1
      refine ⟨x.1, ?_⟩
      have h : ∀ a : Fin 3, (a, (⟨0, by decide⟩ : Fin 3)) = (f3Mul a ⟨1, by decide⟩, f3Mul a ⟨0, by decide⟩) := by
        decide
      have hxEq : x = (x.1, ⟨0, by decide⟩) := Prod.ext rfl h2
      rw [hxEq]
      exact h x.1
    · intro χ
      rcases χ with ⟨cv, hcv⟩
      match cv with
      | 0 =>
        refine ⟨[((⟨1, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩))], ?_, ?_⟩
        · intro p hp
          cases hp with
          | head =>
            constructor <;> (intro ψ; rcases ψ with ⟨pv, hpv⟩; match pv with
              | 0 => rfl
              | 1 => rfl
              | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hpv))))
          | tail _ h2 => cases h2
        · rfl
      | 1 =>
        refine ⟨[((⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨1, by decide⟩))], ?_, ?_⟩
        · intro p hp
          cases hp with
          | head =>
            constructor <;> (intro ψ; rcases ψ with ⟨pv, hpv⟩; match pv with
              | 0 => rfl
              | 1 => rfl
              | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hpv))))
          | tail _ h2 => cases h2
        · rfl
      | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hcv)))
  · intro ψ
    rcases ψ with ⟨pv, hpv⟩
    match pv with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hpv)))
  · intro h
    have h2 : (⟨1, by decide⟩ : Fin 3) = ⟨0, by decide⟩ := congrArg Prod.snd h
    exact absurd h2 (by decide)
  · rfl

/-! ### Part 4b: Non-Diagonalizability of the Abelian Group Scheme `G_a = Spec F_3[x]` -/

private theorem ga_groupLike_vanish_aux (f : PolyF3) (hf : IsGaGroupLike f) :
    ∀ N : Nat, (∀ k : Nat, N < k → f.coeff k = f3Ring.zero) →
      ∀ k : Nat, 0 < k → f.coeff k = f3Ring.zero
  | 0, hVan, k, hk => hVan k hk
  | N + 1, hVan, k, hk => by
    have hTop : f.coeff (N + 1) = f3Ring.zero := by
      have hGL := hf (N + 1) (N + 1)
      have hGt : N + 1 < (N + 1) + (N + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos N)
      have h2 := hVan ((N + 1) + (N + 1)) hGt
      rw [h2] at hGL
      have hZeroVal : (f3Ring.zero : Fin 3).val = 0 := rfl
      rw [hZeroVal, Nat.mul_zero, Nat.zero_mod] at hGL
      have hCheck : ∀ x : Fin 3, 0 = (x.val * x.val) % 3 → x = ⟨0, by decide⟩ := by decide
      exact hCheck (f.coeff (N + 1)) hGL
    have hVanN : ∀ m : Nat, N < m → f.coeff m = f3Ring.zero := by
      intro m hm
      match Nat.decEq m (N + 1) with
      | isTrue heq => rw [heq]; exact hTop
      | isFalse hne =>
        have hgt : N + 1 < m := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hm) (fun h => hne h.symm)
        exact hVan m hgt
    exact ga_groupLike_vanish_aux f hf N hVanN k hk

private theorem ga_linComb_coeff_one (terms : List (Fin 3 × PolyF3))
    (hGL : ∀ p ∈ terms, IsGaGroupLike p.2) :
    polyLinCombCoeff terms 1 = f3Ring.zero := by
  induction terms with
  | nil => rfl
  | cons p rest ih =>
    simp only [polyLinCombCoeff]
    have hp1 : p.2.coeff 1 = f3Ring.zero :=
      ga_groupLike_vanish_aux p.2 (hGL p (List.Mem.head rest)) p.2.bound p.2.vanish 1 (Nat.succ_pos 0)
    have hRest : polyLinCombCoeff rest 1 = f3Ring.zero :=
      ih (fun q hq => hGL q (List.Mem.tail p hq))
    rw [hp1, hRest]
    have hCheck : ∀ c : Fin 3, f3Ring.add (f3Ring.mul c f3Ring.zero) f3Ring.zero = f3Ring.zero := by
      intro c
      have h0 : f3Add (f3Mul c ⟨0, by decide⟩) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
        have hAll : ∀ x : Fin 3, f3Add (f3Mul x ⟨0, by decide⟩) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
        exact hAll c
      exact h0
    exact hCheck p.1

theorem part4b :
    (∀ f : PolyF3, IsGaGroupLike f → ∀ k : Nat, 0 < k → f.coeff k = f3Ring.zero) ∧
    (∀ terms : List (Fin 3 × PolyF3),
       (∀ p ∈ terms, IsGaGroupLike p.2) →
       ¬ (∀ k : Nat, polyLinCombCoeff terms k = polyX.coeff k)) := by
  refine ⟨fun f hf k hk => ga_groupLike_vanish_aux f hf f.bound f.vanish k hk, ?_⟩
  intro terms hGL hEq
  have h1 := hEq 1
  rw [ga_linComb_coeff_one terms hGL] at h1
  have hNe : (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ := by decide
  exact hNe h1

end OMA.S_mo_341439

theorem OMA.solution : type_of% @OMA.S_mo_341439.main :=
  ⟨fun C => OMA.S_mo_341439.part1 C,
   fun CT CS χ0 π hEq hT hS n => OMA.S_mo_341439.part2 CT CS χ0 π hEq hT hS n,
   fun C lam α χ s hs => OMA.S_mo_341439.part3 C lam α χ s hs,
   OMA.S_mo_341439.part4a,
   OMA.S_mo_341439.part4b⟩
