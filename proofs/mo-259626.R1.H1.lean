import OMAReductions.R_mo_259626_R1
import Mathlib

namespace OMA.S_mo_259626

private lemma eval_modEq {k : ℕ} {q : ℤ} (P : MvPolynomial (Fin k) ℤ)
    {u v : Fin k → ℤ} (h : ∀ j, u j ≡ v j [ZMOD q]) :
    MvPolynomial.eval u P ≡ MvPolynomial.eval v P [ZMOD q] := by
  refine MvPolynomial.induction_on (motive := fun P =>
      MvPolynomial.eval u P ≡ MvPolynomial.eval v P [ZMOD q]) P ?_ ?_ ?_
  · intro c
    simp
  · intro p₁ p₂ hp₁ hp₂
    simp only [map_add]
    exact hp₁.add hp₂
  · intro p i hp
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (h i)

private def modQ {k q : ℕ} (hq : 0 < q) (u : Fin k → ℤ) : Fin k → Fin q :=
  fun j => ⟨(u j % (q : ℤ)).toNat, by
    have h1 : 0 ≤ u j % (q : ℤ) := Int.emod_nonneg _ (by positivity)
    have h2 : u j % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by positivity)
    omega⟩

private lemma modQ_val {k q : ℕ} (hq : 0 < q) (u : Fin k → ℤ) (j : Fin k) :
    ((modQ hq u j : ℕ) : ℤ) = u j % (q : ℤ) := by
  dsimp [modQ]
  have h1 : 0 ≤ u j % (q : ℤ) := Int.emod_nonneg _ (by positivity)
  omega

private lemma modQ_add_diff {k q : ℕ} (hq : 0 < q) {u : Fin k → ℤ} {v w : Fin k → Fin q}
    (hv : modQ hq u = v) :
    modQ hq (fun j => u j + ((w j : ℤ) - (v j : ℤ))) = w := by
  funext j
  apply Fin.ext
  have hj : u j % (q : ℤ) = (v j : ℤ) := by
    have h1 := modQ_val hq u j
    rw [hv] at h1
    exact h1.symm
  have hmod : (u j + ((w j : ℤ) - (v j : ℤ))) % (q : ℤ) = (w j : ℤ) := by
    have hv_mod : u j ≡ (v j : ℤ) [ZMOD (q : ℤ)] := by
      change u j % (q : ℤ) = (v j : ℤ) % (q : ℤ)
      rw [hj, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (v j).isLt)]
    have h1 : u j + ((w j : ℤ) - (v j : ℤ)) ≡ (w j : ℤ) [ZMOD (q : ℤ)] := by
      have := hv_mod.add_right ((w j : ℤ) - (v j : ℤ))
      simpa using this
    change (u j + ((w j : ℤ) - (v j : ℤ))) % (q : ℤ) = (w j : ℤ) % (q : ℤ) at h1
    rw [h1, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (w j).isLt)]
  dsimp [modQ]
  rw [hmod]
  exact Int.toNat_natCast (w j).val

private lemma mem_ball_iff {k R : ℕ} {x : Fin k → ℤ} :
    x ∈ ball k R ↔ ∑ i, (x i)^2 ≤ (R : ℤ)^2 := by
  unfold ball
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    have hle : (x i)^2 ≤ ∑ j, (x j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hsq : (x i)^2 ≤ (R : ℤ)^2 := le_trans hle h
    constructor <;> nlinarith

private lemma card_interval_shift_out (R : ℕ) (M d : ℤ) :
    ((Finset.Icc (-(R : ℤ)) R).filter (fun t => t^2 ≤ M ∧ M < (t + d)^2)).card ≤ d.natAbs := by
  by_cases hM : M < 0
  · have hemp : (Finset.Icc (-(R : ℤ)) R).filter (fun t => t^2 ≤ M ∧ M < (t + d)^2) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ ht
      nlinarith [sq_nonneg t]
    rw [hemp]
    simp
  · push_neg at hM
    set m : ℤ := (Nat.sqrt M.toNat : ℤ)
    have hsq_iff : ∀ t : ℤ, t^2 ≤ M ↔ -m ≤ t ∧ t ≤ m := by
      intro t
      have hM_eq : (M.toNat : ℤ) = M := Int.toNat_of_nonneg hM
      have h1 : t^2 ≤ M ↔ t.natAbs * t.natAbs ≤ M.toNat := by
        constructor
        · intro ht
          have ht' : ((t.natAbs * t.natAbs : ℕ) : ℤ) ≤ (M.toNat : ℤ) := by
            rw [hM_eq]
            push_cast
            rw [← sq, sq_abs]
            exact ht
          exact_mod_cast ht'
        · intro ht
          have ht' : ((t.natAbs * t.natAbs : ℕ) : ℤ) ≤ (M.toNat : ℤ) := by exact_mod_cast ht
          rw [hM_eq] at ht'
          push_cast at ht'
          rw [← sq, sq_abs] at ht'
          exact ht'
      rw [h1, ← Nat.le_sqrt]
      dsimp [m]
      omega
    rcases lt_trichotomy d 0 with hd | rfl | hd
    · have hsub : (Finset.Icc (-(R : ℤ)) R).filter (fun t => t^2 ≤ M ∧ M < (t + d)^2) ⊆
          Finset.Icc (-m) (-m - d - 1) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
        have h1 := (hsq_iff t).mp ht.2.1
        have h2 : ¬ (-m ≤ t + d ∧ t + d ≤ m) := by
          intro htd
          have := (hsq_iff (t + d)).mpr htd
          omega
        omega
      calc ((Finset.Icc (-(R : ℤ)) R).filter (fun t => t^2 ≤ M ∧ M < (t + d)^2)).card
          ≤ (Finset.Icc (-m) (-m - d - 1)).card := Finset.card_le_card hsub
        _ = ((-m - d - 1) + 1 - (-m)).toNat := Int.card_Icc _ _
        _ = d.natAbs := by omega
    · have hemp : (Finset.Icc (-(R : ℤ)) R).filter (fun t => t^2 ≤ M ∧ M < (t + 0)^2) = ∅ := by
        ext t
        simp
      rw [hemp]
      simp
    · have hsub : (Finset.Icc (-(R : ℤ)) R).filter (fun t => t^2 ≤ M ∧ M < (t + d)^2) ⊆
          Finset.Icc (m - d + 1) m := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
        have h1 := (hsq_iff t).mp ht.2.1
        have h2 : ¬ (-m ≤ t + d ∧ t + d ≤ m) := by
          intro htd
          have := (hsq_iff (t + d)).mpr htd
          omega
        omega
      calc ((Finset.Icc (-(R : ℤ)) R).filter (fun t => t^2 ≤ M ∧ M < (t + d)^2)).card
          ≤ (Finset.Icc (m - d + 1) m).card := Finset.card_le_card hsub
        _ = (m + 1 - (m - d + 1)).toNat := Int.card_Icc _ _
        _ = d.natAbs := by omega

private lemma card_update_out {k R : ℕ} (j : Fin k) (d : ℤ) :
    ((ball k R).filter (fun x => Function.update x j (x j + d) ∉ ball k R)).card ≤
      d.natAbs * (2 * R + 1)^(k - 1) := by
  classical
  let B : Finset ({i : Fin k // i ≠ j} → ℤ) :=
    Fintype.piFinset (fun _ : {i : Fin k // i ≠ j} => Finset.Icc (-(R : ℤ)) R)
  let M (y : {i : Fin k // i ≠ j} → ℤ) : ℤ := (R : ℤ)^2 - ∑ i : {i : Fin k // i ≠ j}, (y i)^2
  let fiber (y : {i : Fin k // i ≠ j} → ℤ) : Finset ℤ :=
    (Finset.Icc (-(R : ℤ)) R).filter (fun t => t^2 ≤ M y ∧ M y < (t + d)^2)
  let S := (ball k R).filter (fun x => Function.update x j (x j + d) ∉ ball k R)
  let f : (Fin k → ℤ) → Σ _ : ({i : Fin k // i ≠ j} → ℤ), ℤ :=
    fun x => ⟨fun i => x i.1, x j⟩
  have hmaps : Set.MapsTo f (S : Set (Fin k → ℤ)) (B.sigma fiber : Set _) := by
    intro x hx
    simp only [S, Finset.mem_coe, Finset.mem_filter] at hx
    rcases hx with ⟨hxball, hxout⟩
    have hxbox : ∀ i, x i ∈ Finset.Icc (-(R : ℤ)) R := by
      unfold ball at hxball
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hxball
      exact hxball.1
    simp only [Finset.mem_coe, Finset.mem_sigma, B, fiber, Fintype.mem_piFinset, Finset.mem_filter]
    refine ⟨fun i => hxbox i.1, hxbox j, ?_, ?_⟩
    · have hsum := mem_ball_iff.mp hxball
      have hsplit : ∑ i : Fin k, (x i)^2 = (x j)^2 + ∑ i : {i : Fin k // i ≠ j}, (x i.1)^2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        congr 1
        refine Finset.sum_bij (fun i _ => ⟨i, (Finset.mem_erase.mp (by assumption)).1⟩) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · intro b _; exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩
        · intro i _; rfl
      dsimp [M, f]
      linarith
    · have hsum : ¬ (∑ i : Fin k, (Function.update x j (x j + d) i)^2 ≤ (R : ℤ)^2) := by
        rwa [← mem_ball_iff]
      have hsplit : ∑ i : Fin k, (Function.update x j (x j + d) i)^2 =
          (x j + d)^2 + ∑ i : {i : Fin k // i ≠ j}, (x i.1)^2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
        congr 1
        refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · intro b _; exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩
        · intro i hi
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      dsimp [M, f]
      linarith
  have hinj : Set.InjOn f (S : Set (Fin k → ℤ)) := by
    intro x₁ _ x₂ _ h
    funext i
    by_cases hij : i = j
    · subst hij
      exact congrArg Sigma.snd h
    · have hfst : (fun a : {a : Fin k // a ≠ j} => x₁ a.1) = (fun a => x₂ a.1) :=
        congrArg Sigma.fst h
      exact congrFun hfst ⟨i, hij⟩
  have hcard : S.card ≤ (B.sigma fiber).card := Finset.card_le_card_of_injOn f hmaps hinj
  have hsigma : (B.sigma fiber).card ≤ B.card * d.natAbs := by
    rw [Finset.card_sigma]
    calc ∑ y ∈ B, (fiber y).card
        ≤ ∑ _y ∈ B, d.natAbs := Finset.sum_le_sum (fun y _ => card_interval_shift_out R (M y) d)
      _ = B.card * d.natAbs := by simp
  have hB : B.card = (2 * R + 1)^(k - 1) := by
    dsimp [B]
    rw [Fintype.card_piFinset]
    have hIcc : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by
      rw [Int.card_Icc]
      omega
    simp only [hIcc, Finset.prod_const, Finset.card_univ]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  calc S.card ≤ B.card * d.natAbs := le_trans hcard hsigma
    _ = d.natAbs * (2 * R + 1)^(k - 1) := by rw [hB, Nat.mul_comm]

private def partialShift {k : ℕ} (δ : Fin k → ℤ) (m : ℕ) (u : Fin k → ℤ) : Fin k → ℤ :=
  fun i => if i.val < m then u i + δ i else u i

private lemma partialShift_zero {k : ℕ} (δ : Fin k → ℤ) (u : Fin k → ℤ) :
    partialShift δ 0 u = u := by
  funext i; simp [partialShift]

private lemma partialShift_full {k : ℕ} (δ : Fin k → ℤ) (u : Fin k → ℤ) :
    partialShift δ k u = fun i => u i + δ i := by
  funext i; simp [partialShift, i.isLt]

private lemma partialShift_succ {k : ℕ} (δ : Fin k → ℤ) (j : Fin k) (u : Fin k → ℤ) :
    partialShift δ (j.val + 1) u =
      Function.update (partialShift δ j.val u) j (partialShift δ j.val u j + δ j) := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [partialShift]
  · rw [Function.update_of_ne hij]
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hiff : i.val < j.val + 1 ↔ i.val < j.val := by omega
    simp [partialShift, hiff]

private lemma exists_step_out {k R : ℕ} (δ : Fin k → ℤ) (u : Fin k → ℤ) :
    ∀ m ≤ k, u ∈ ball k R → partialShift δ m u ∉ ball k R →
      ∃ j : Fin k, j.val < m ∧ partialShift δ j.val u ∈ ball k R ∧
        partialShift δ (j.val + 1) u ∉ ball k R := by
  intro m
  induction m with
  | zero =>
    intro _ hu hout
    rw [partialShift_zero] at hout
    exact (hout hu).elim
  | succ m ih =>
    intro hm hu hout
    by_cases hm_in : partialShift δ m u ∈ ball k R
    · exact ⟨⟨m, by omega⟩, Nat.lt_succ_self m, hm_in, hout⟩
    · rcases ih (by omega) hu hm_in with ⟨j, hjm, h1, h2⟩
      exact ⟨j, by omega, h1, h2⟩

private lemma card_shift_out {k R q : ℕ} (δ : Fin k → ℤ)
    (hδ : ∀ j, (δ j).natAbs ≤ q - 1) :
    ((ball k R).filter (fun u => (fun i => u i + δ i) ∉ ball k R)).card ≤
      k * (q - 1) * (2 * R + 1)^(k - 1) := by
  classical
  let E := (ball k R).filter (fun u => (fun i => u i + δ i) ∉ ball k R)
  let stepSet (j : Fin k) :=
    (ball k R).filter (fun u =>
      partialShift δ j.val u ∈ ball k R ∧ partialShift δ (j.val + 1) u ∉ ball k R)
  have hsub : E ⊆ Finset.univ.biUnion stepSet := by
    intro u hu
    simp only [E, Finset.mem_filter] at hu
    have hout : partialShift δ k u ∉ ball k R := by
      rw [partialShift_full]
      exact hu.2
    rcases exists_step_out δ u k le_rfl hu.1 hout with ⟨j, _, h1, h2⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hu.1, h1, h2⟩⟩
  have hstep : ∀ j : Fin k, (stepSet j).card ≤ (q - 1) * (2 * R + 1)^(k - 1) := by
    intro j
    let T_j := (ball k R).filter (fun x => Function.update x j (x j + δ j) ∉ ball k R)
    have hmaps : Set.MapsTo (partialShift δ j.val) (stepSet j : Set _) (T_j : Set _) := by
      intro u hu
      simp only [stepSet, T_j, Finset.mem_coe, Finset.mem_filter] at hu ⊢
      refine ⟨hu.2.1, ?_⟩
      rw [← partialShift_succ]
      exact hu.2.2
    have hinj : Set.InjOn (partialShift δ j.val) (stepSet j : Set _) := by
      intro u₁ _ u₂ _ h
      funext i
      have hi := congrFun h i
      dsimp [partialShift] at hi
      split_ifs at hi
      · omega
      · exact hi
    calc (stepSet j).card
        ≤ T_j.card := Finset.card_le_card_of_injOn (partialShift δ j.val) hmaps hinj
      _ ≤ (δ j).natAbs * (2 * R + 1)^(k - 1) := card_update_out j (δ j)
      _ ≤ (q - 1) * (2 * R + 1)^(k - 1) := Nat.mul_le_mul_right _ (hδ j)
  calc E.card
      ≤ (Finset.univ.biUnion stepSet).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin k, (stepSet j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin k, (q - 1) * (2 * R + 1)^(k - 1) := Finset.sum_le_sum (fun j _ => hstep j)
    _ = k * (q - 1) * (2 * R + 1)^(k - 1) := by simp [Nat.mul_assoc]

private lemma card_fiber_diff {k R q : ℕ} (hq : 0 < q) (v w : Fin k → Fin q) :
    |(((ball k R).filter (fun u => modQ hq u = v)).card : ℤ) -
      (((ball k R).filter (fun u => modQ hq u = w)).card : ℤ)| ≤
      (k : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1)^(k - 1) := by
  classical
  have hle : ∀ a b : Fin k → Fin q,
      (((ball k R).filter (fun u => modQ hq u = a)).card : ℤ) -
        (((ball k R).filter (fun u => modQ hq u = b)).card : ℤ) ≤
        (k : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1)^(k - 1) := by
    intro a b
    let δ : Fin k → ℤ := fun j => (b j : ℤ) - (a j : ℤ)
    have hδ : ∀ j, (δ j).natAbs ≤ q - 1 := by
      intro j
      have ha := (a j).isLt
      have hb := (b j).isLt
      dsimp [δ]
      omega
    let Fa := (ball k R).filter (fun u => modQ hq u = a)
    let Fb := (ball k R).filter (fun u => modQ hq u = b)
    let Out := (ball k R).filter (fun u => (fun i => u i + δ i) ∉ ball k R)
    let FaIn := Fa.filter (fun u => (fun i => u i + δ i) ∈ ball k R)
    let FaOut := Fa.filter (fun u => (fun i => u i + δ i) ∉ ball k R)
    have hpart : Fa.card = FaIn.card + FaOut.card := by
      have hunion : Fa = FaIn ∪ FaOut := by
        ext u
        simp only [FaIn, FaOut, Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint FaIn FaOut := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        simp only [FaIn, FaOut, Finset.mem_filter] at h1 h2
        exact h2.2 h1.2
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hin : FaIn.card ≤ Fb.card := by
      refine Finset.card_le_card_of_injOn (fun u i => u i + δ i) ?_ ?_
      · intro u hu
        simp only [FaIn, Fa, Fb, Finset.mem_coe, Finset.mem_filter] at hu ⊢
        exact ⟨hu.2, modQ_add_diff hq hu.1.2⟩
      · intro u₁ _ u₂ _ h
        funext i
        exact add_right_cancel (congrFun h i)
    have hout : FaOut.card ≤ Out.card := by
      refine Finset.card_le_card ?_
      intro u hu
      simp only [FaOut, Fa, Out, Finset.mem_filter] at hu ⊢
      exact ⟨hu.1.1, hu.2⟩
    have hbound : Fa.card ≤ Fb.card + k * (q - 1) * (2 * R + 1)^(k - 1) := by
      calc Fa.card = FaIn.card + FaOut.card := hpart
        _ ≤ Fb.card + Out.card := Nat.add_le_add hin hout
        _ ≤ Fb.card + k * (q - 1) * (2 * R + 1)^(k - 1) :=
            Nat.add_le_add_left (card_shift_out δ hδ) _
    have hboundZ : (Fa.card : ℤ) ≤ (Fb.card : ℤ) +
        (k : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1)^(k - 1) := by
      have h1 : (Fa.card : ℤ) ≤ ((Fb.card + k * (q - 1) * (2 * R + 1)^(k - 1) : ℕ) : ℤ) := by
        exact_mod_cast hbound
      push_cast at h1
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      rw [hq1] at h1
      exact h1
    linarith
  rw [abs_le]
  constructor
  · have h := hle w v
    linarith
  · exact hle v w

private lemma localBound_proof : LocalBound := by
  classical
  intro k R q hk hq P S
  dsimp only
  let G : Finset (Fin k → Fin q) :=
    Finset.univ.filter (fun v : Fin k → Fin q =>
      ∃ i ∈ S, MvPolynomial.eval (fun j => (v j : ℤ)) P % (q : ℤ) = i.val)
  let good (u : Fin k → ℤ) : Prop :=
    ∃ i ∈ S, MvPolynomial.eval u P % (q : ℤ) = i.val
  let T := ball k R
  let fiber (v : Fin k → Fin q) : Finset (Fin k → ℤ) := T.filter (fun u => modQ hq u = v)
  have hgood_iff : ∀ u : Fin k → ℤ, good u ↔ modQ hq u ∈ G := by
    intro u
    simp only [good, G, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcong : MvPolynomial.eval u P ≡
        MvPolynomial.eval (fun j => ((modQ hq u j : ℕ) : ℤ)) P [ZMOD (q : ℤ)] := by
      refine eval_modEq P (fun j => ?_)
      rw [modQ_val]
      exact (Int.mod_modEq (u j) (q : ℤ)).symm
    have hmod : MvPolynomial.eval u P % (q : ℤ) =
        MvPolynomial.eval (fun j => ((modQ hq u j : ℕ) : ℤ)) P % (q : ℤ) := hcong
    rw [hmod]
  have hT_card : T.card = ∑ v : Fin k → Fin q, (fiber v).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
      exact ⟨fun hu => ⟨modQ hq u, hu, rfl⟩, fun ⟨_, hu, _⟩ => hu⟩
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [fiber, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hgood_card : (T.filter good).card = ∑ v ∈ G, (fiber v).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_biUnion, fiber]
      constructor
      · intro ⟨hu, hg⟩
        exact ⟨modQ hq u, (hgood_iff u).mp hg, hu, rfl⟩
      · rintro ⟨v, hvG, hu, rfl⟩
        exact ⟨hu, (hgood_iff u).mpr hvG⟩
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [fiber, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hcard_univ : Fintype.card (Fin k → Fin q) = q^k := by
    simp
  have hident : (q : ℤ)^k * ((T.filter good).card : ℤ) - (G.card : ℤ) * (T.card : ℤ) =
      ∑ v ∈ G, ∑ w ∈ Gᶜ, (((fiber v).card : ℤ) - ((fiber w).card : ℤ)) := by
    have h1 : (q : ℤ)^k * ((T.filter good).card : ℤ) - (G.card : ℤ) * (T.card : ℤ) =
        ∑ v ∈ G, ∑ w : Fin k → Fin q, (((fiber v).card : ℤ) - ((fiber w).card : ℤ)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_univ,
        nsmul_eq_mul]
      rw [← Finset.mul_sum, hgood_card, hT_card]
      push_cast
      ring
    rw [h1]
    have hsplit : ∀ v ∈ G,
        ∑ w : Fin k → Fin q, (((fiber v).card : ℤ) - ((fiber w).card : ℤ)) =
        (∑ w ∈ G, (((fiber v).card : ℤ) - ((fiber w).card : ℤ))) +
        (∑ w ∈ Gᶜ, (((fiber v).card : ℤ) - ((fiber w).card : ℤ))) := by
      intro v _
      exact (Finset.sum_add_sum_compl G _).symm
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hzero : ∑ v ∈ G, ∑ w ∈ G, (((fiber v).card : ℤ) - ((fiber w).card : ℤ)) = 0 := by
      simp only [Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := G) (t := G) (f := fun v w => ((fiber w).card : ℤ))]
      ring
    rw [hzero, zero_add]
  let B : ℤ := (k : ℤ) * ((q : ℤ) - 1) * (2 * (R : ℤ) + 1)^(k - 1)
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    have hq1 : (0 : ℤ) ≤ (q : ℤ) - 1 := by omega
    positivity
  have hbound1 : |(q : ℤ)^k * ((T.filter good).card : ℤ) - (G.card : ℤ) * (T.card : ℤ)| ≤
      (G.card : ℤ) * (Gᶜ.card : ℤ) * B := by
    rw [hident]
    calc |∑ v ∈ G, ∑ w ∈ Gᶜ, (((fiber v).card : ℤ) - ((fiber w).card : ℤ))|
        ≤ ∑ v ∈ G, |∑ w ∈ Gᶜ, (((fiber v).card : ℤ) - ((fiber w).card : ℤ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ G, ∑ w ∈ Gᶜ, |((fiber v).card : ℤ) - ((fiber w).card : ℤ)| :=
          Finset.sum_le_sum (fun v _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _v ∈ G, ∑ _w ∈ Gᶜ, B :=
          Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => card_fiber_diff hq v w))
      _ = (G.card : ℤ) * (Gᶜ.card : ℤ) * B := by
          simp [mul_assoc]
  have hGc : Gᶜ.card = q^k - G.card := by
    rw [Finset.card_compl, hcard_univ]
  have hprod : G.card * Gᶜ.card ≤ q^k * min G.card (q^k - G.card) := by
    rw [hGc]
    have hGle : G.card ≤ q^k := by
      rw [← hcard_univ]
      exact Finset.card_le_univ G
    rcases le_total G.card (q^k - G.card) with hle | hle
    · rw [min_eq_left hle, Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    · rw [min_eq_right hle]
      exact Nat.mul_le_mul_right _ hGle
  have hprodZ : (G.card : ℤ) * (Gᶜ.card : ℤ) ≤ (q : ℤ)^k * (min G.card (q^k - G.card) : ℕ) := by
    have : ((G.card * Gᶜ.card : ℕ) : ℤ) ≤ ((q^k * min G.card (q^k - G.card) : ℕ) : ℤ) := by
      exact_mod_cast hprod
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at this
    exact this
  have hfinal := mul_le_mul_of_nonneg_right hprodZ hB_nonneg
  calc |(q : ℤ)^k * ((T.filter good).card : ℤ) - (G.card : ℤ) * (T.card : ℤ)|
      ≤ (G.card : ℤ) * (Gᶜ.card : ℤ) * B := hbound1
    _ ≤ (q : ℤ)^k * (min G.card (q^k - G.card) : ℕ) * B := hfinal
    _ = (q : ℤ)^k * ↑(min G.card (q^k - G.card)) * ↑k * (↑q - 1) * (2 * ↑R + 1)^(k - 1) := by
        dsimp [B]; ring

private lemma exists_prime_dvd_mod4_eq_3 :
    ∀ n : ℕ, n % 4 = 3 → ∃ p, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  intro n
  refine Nat.strongRecOn n (fun n ih hn => ?_)
  have hn1 : n ≠ 1 := by omega
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  by_cases hp3 : p % 4 = 3
  · exact ⟨p, hp, hpdvd, hp3⟩
  · have hp_odd : p % 2 = 1 := by
      by_contra heven
      have h2p : 2 ∣ p := by omega
      have h2n : 2 ∣ n := dvd_trans h2p hpdvd
      omega
    have hp1 : p % 4 = 1 := by omega
    let k := n / p
    have hpk : p * k = n := Nat.mul_div_cancel' hpdvd
    have hkn : k < n := Nat.div_lt_self (by omega) hp.one_lt
    have hk3 : k % 4 = 3 := by
      have : (p * k) % 4 = 3 := by rw [hpk]; exact hn
      rw [Nat.mul_mod, hp1] at this
      omega
    rcases ih k hkn hk3 with ⟨q, hq, hqkdvd, hq3⟩
    exact ⟨q, hq, dvd_trans hqkdvd (by rw [← hpk]; exact dvd_mul_left k p), hq3⟩

private lemma exists_prime_gt_mod4_eq_3 (m : ℕ) :
    ∃ p, m < p ∧ p.Prime ∧ p % 4 = 3 := by
  let m' := max m 1
  have hfact_pos : 0 < m'.factorial := Nat.factorial_pos m'
  let M := 4 * m'.factorial - 1
  have hM3 : M % 4 = 3 := by omega
  rcases exists_prime_dvd_mod4_eq_3 M hM3 with ⟨p, hp, hpM, hp3⟩
  refine ⟨p, ?_, hp, hp3⟩
  by_contra hle
  push_neg at hle
  have hpm' : p ≤ m' := le_trans hle (le_max_left m 1)
  have hpfact : p ∣ m'.factorial := Nat.dvd_factorial hp.pos hpm'
  have hp4fact : p ∣ 4 * m'.factorial := dvd_mul_of_dvd_right hpfact 4
  have hM1 : M + 1 = 4 * m'.factorial := by omega
  have hp1 : p ∣ 1 := by
    have hpM1 : p ∣ M + 1 := by rw [hM1]; exact hp4fact
    exact (Nat.dvd_add_right hpM).mp hpM1
  exact hp.not_dvd_one hp1

private noncomputable def seq3 : ℕ → ℕ
  | 0 => 3
  | n + 1 => (exists_prime_gt_mod4_eq_3 (seq3 n)).choose

private lemma seq3_spec (n : ℕ) : (seq3 n).Prime ∧ seq3 n % 4 = 3 := by
  cases n with
  | zero => exact ⟨Nat.prime_three, rfl⟩
  | succ n =>
    have h := (exists_prime_gt_mod4_eq_3 (seq3 n)).choose_spec
    exact ⟨h.2.1, h.2.2⟩

private lemma seq3_strictMono : StrictMono seq3 := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  exact (exists_prime_gt_mod4_eq_3 (seq3 n)).choose_spec.1

private lemma exists_crt (n : ℕ) (a m : ℕ → ℕ)
    (hcop : ∀ i < n, ∀ j < n, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ N : ℕ, ∀ i < n, N ≡ a i [MOD m i] := by
  induction n with
  | zero =>
    exact ⟨0, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    rcases ih (fun i hi j hj hne => hcop i (by omega) j (by omega) hne) with ⟨N₀, hN₀⟩
    let M := ∏ i ∈ Finset.range n, m i
    have hcopM : Nat.Coprime M (m n) := by
      refine Nat.Coprime.prod_left (fun i hi => ?_)
      have hin : i < n := Finset.mem_range.mp hi
      exact hcop i (by omega) n (Nat.lt_succ_self n) (by omega)
    let cr := Nat.chineseRemainder hcopM N₀ (a n)
    refine ⟨cr.val, fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin
      exact cr.property.2
    · have hi' : i < n := by omega
      have hdvd : m i ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_range.mpr hi')
      exact (cr.property.1.of_dvd hdvd).trans (hN₀ i hi')

private lemma prime_mod4_eq_3_dvd_sq_add_sq {p a b : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (h : p ∣ a^2 + b^2) : p ∣ a ∧ p ∣ b := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 : ((a : ZMod p)^2 + (b : ZMod p)^2) = 0 := by
    have hcast : (((a^2 + b^2 : ℕ) : ZMod p)) = 0 := (ZMod.natCast_eq_zero_iff (a^2 + b^2) p).mpr h
    simpa using hcast
  have hb0 : (b : ZMod p) = 0 := by
    by_contra hb
    let u : ZMod p := (a : ZMod p) * (b : ZMod p)⁻¹
    have hu2 : u^2 = -1 := by
      dsimp [u]
      have ha2 : (a : ZMod p)^2 = -(b : ZMod p)^2 := eq_neg_of_add_eq_zero_left h0
      rw [mul_pow, ha2, neg_mul, ← mul_pow, mul_inv_cancel₀ hb, one_pow]
    have hu : u ≠ 0 := by
      intro hu0
      rw [hu0, zero_pow (by norm_num)] at hu2
      have h10 : (1 : ZMod p) = 0 := by
        have := neg_eq_zero.mp hu2.symm
        exact this
      exact one_ne_zero h10
    have hfermat : u^(p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu
    have hp_eq : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
    have hneg : u^(p - 1) = -1 := by
      rw [hp_eq, pow_mul, hu2]
      exact Odd.neg_one_pow ⟨p / 4, rfl⟩
    have h2 : (2 : ZMod p) = 0 := by
      have h1 : (1 : ZMod p) = -1 := hfermat.symm.trans hneg
      have hadd : (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := congrArg (· + 1) h1
      rw [one_add_one_eq_two, neg_add_cancel] at hadd
      exact hadd
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
    omega
  have ha0 : (a : ZMod p) = 0 := by
    rw [hb0, zero_pow (by norm_num), add_zero] at h0
    exact eq_zero_of_pow_eq_zero h0
  exact ⟨(ZMod.natCast_eq_zero_iff a p).mp ha0, (ZMod.natCast_eq_zero_iff b p).mp hb0⟩

private lemma valueGaps_proof : ValueGaps := by
  intro L B
  let m : ℕ → ℕ := fun i => (seq3 i)^2
  let a : ℕ → ℕ := fun i => (m i - i % m i) + seq3 i
  have hcop : ∀ i < L, ∀ j < L, i ≠ j → Nat.Coprime (m i) (m j) := by
    intro i _ j _ hne
    have hpi := (seq3_spec i).1
    have hpj := (seq3_spec j).1
    have hne' : seq3 i ≠ seq3 j := fun h => hne (seq3_strictMono.injective h)
    exact ((Nat.coprime_primes hpi hpj).mpr hne').pow 2 2
  rcases exists_crt L a m hcop with ⟨N₀, hN₀⟩
  let Q := ∏ i ∈ Finset.range L, m i
  have hQpos : 0 < Q := by
    refine Finset.prod_pos (fun i _ => ?_)
    have hpi := (seq3_spec i).1
    dsimp [m]
    exact sq_pos_of_pos hpi.pos
  let N := N₀ + B * Q
  refine ⟨N, ?_, ?_⟩
  · have hBQ : B ≤ B * Q := Nat.le_mul_of_pos_right B hQpos
    omega
  · intro i x y heq
    have hNi : N + i.val = x.natAbs^2 + y.natAbs^2 := by
      have hZ : ((N + i.val : ℕ) : ℤ) = ((x.natAbs^2 + y.natAbs^2 : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, sq_abs]
        linarith
      exact_mod_cast hZ
    have hdvdQ : m i.val ∣ Q := Finset.dvd_prod_of_mem m (Finset.mem_range.mpr i.isLt)
    have hNmod : N ≡ N₀ [MOD m i.val] := by
      have hBQ0 : B * Q ≡ 0 [MOD m i.val] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdvdQ B)
      simpa [N] using hBQ0.add_left N₀
    have h1 : N + i.val ≡ a i.val + i.val [MOD m i.val] :=
      (hNmod.trans (hN₀ i.val i.isLt)).add_right i.val
    have hm_pos : 0 < m i.val := sq_pos_of_pos (seq3_spec i.val).1.pos
    have hle_mod : i.val % m i.val ≤ m i.val := le_of_lt (Nat.mod_lt i.val hm_pos)
    have ha_add : a i.val + i.val ≡ seq3 i.val [MOD m i.val] := by
      have hdiv : i.val = m i.val * (i.val / m i.val) + i.val % m i.val :=
        (Nat.div_add_mod i.val (m i.val)).symm
      have hsum : a i.val + i.val = m i.val * (1 + i.val / m i.val) + seq3 i.val := by
        dsimp [a]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hsum]
      simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (m i.val) (1 + i.val / m i.val))).add_right (seq3 i.val)
    have hmod : N + i.val ≡ seq3 i.val [MOD m i.val] := h1.trans ha_add
    have hp := (seq3_spec i.val).1
    have hp4 := (seq3_spec i.val).2
    have hp_dvd_m : seq3 i.val ∣ m i.val := by
      dsimp [m]
      exact dvd_pow_self _ (by norm_num)
    have hp_dvd_sum : seq3 i.val ∣ x.natAbs^2 + y.natAbs^2 := by
      rw [← hNi]
      have hmodp : N + i.val ≡ seq3 i.val [MOD seq3 i.val] := hmod.of_dvd hp_dvd_m
      exact Nat.dvd_of_mod_eq_zero (Eq.trans hmodp (Nat.mod_self _))
    rcases prime_mod4_eq_3_dvd_sq_add_sq hp hp4 hp_dvd_sum with ⟨hpx, hpy⟩
    have hm_dvd_sum : m i.val ∣ N + i.val := by
      rw [hNi]
      dsimp [m]
      exact dvd_add (pow_dvd_pow_of_dvd hpx 2) (pow_dvd_pow_of_dvd hpy 2)
    have hm_dvd_p : m i.val ∣ seq3 i.val := by
      have h0 : (N + i.val) % m i.val = 0 := Nat.mod_eq_zero_of_dvd hm_dvd_sum
      have hp0 : seq3 i.val % m i.val = 0 := Eq.trans hmod.symm h0
      exact Nat.dvd_of_mod_eq_zero hp0
    have hle : m i.val ≤ seq3 i.val := Nat.le_of_dvd hp.pos hm_dvd_p
    have hgt : seq3 i.val < m i.val := by
      dsimp [m]
      have h2 : 1 < seq3 i.val := hp.one_lt
      nlinarith
    omega

end OMA.S_mo_259626

theorem L10Leaf.rootMain : type_of% @OMA.S_mo_259626.main :=
  ⟨OMA.S_mo_259626.localBound_proof, OMA.S_mo_259626.valueGaps_proof⟩

theorem OMA.solution : OMA.R_mo_259626_R1.H1 :=
  L10Leaf.rootMain.1
