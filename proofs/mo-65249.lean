import OMAStatements.S_mo_65249

/-!
# Proof of MathOverflow 65249: Sheaf Cohomology and Inverse Limits (EGA $0_{\text{III}}$ 13.3.1 / Milnor $\varprojlim^1$ Exact Sequence)

With zero extra imports beyond `OMAStatements.S_mo_65249`, we prove:
1. Surjective transition maps imply Mittag-Leffler, and Mittag-Leffler implies `Subsingleton S.LimOne`
   (via recursive finite telescoping into the stable-image subsystem + surjective lifting).
2. `K.compareH 0` is always bijective.
3. Under degree-wise Mittag-Leffler on `(C_n^p)`, the explicit Milnor connecting homomorphism
   `ι : (K.cohomSys q).LimOne →+ K.limH (q + 1)` is injective with `ι.range = (K.compareH (q + 1)).ker`,
   and `K.compareH (q + 1)` is surjective.
4. Adding Mittag-Leffler on `(H^q(C_n))` forces `Subsingleton (K.cohomSys q).LimOne`, yielding
   bijectivity of `K.compareH (q + 1)` (EGA $0_{\text{III}}$ 13.3.1).
-/

namespace OMA.P_mo_65249

open OMA.S_mo_65249

private lemma t_cast (S : InvSystem) {n₁ n₂ : ℕ} (hn : n₁ = n₂) (hn' : n₁ + 1 = n₂ + 1)
    (x : S.A (n₁ + 1)) :
    hn ▸ S.t n₁ x = S.t n₂ (hn' ▸ x) := by
  subst hn
  rfl

private lemma cast_symm_cast {α : ℕ → Type} {a b : ℕ} (h : a = b) (x : α b) :
    h ▸ h.symm ▸ x = x := by
  subst h
  rfl

private lemma transStep_add (S : InvSystem) (m j k : ℕ) (x : S.A (m + j + k)) :
    S.transStep m (j + k) ((Nat.add_assoc m j k) ▸ x) =
      S.transStep m j (S.transStep (m + j) k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change S.transStep m (j + k) (S.t (m + (j + k)) ((Nat.add_assoc m j (k + 1)) ▸ x)) =
      S.transStep m j (S.transStep (m + j) k (S.t (m + j + k) x))
    rw [← t_cast S (Nat.add_assoc m j k) (Nat.add_assoc m j (k + 1)) x]
    exact ih (S.t (m + j + k) x)

private lemma transStep_succ_left (S : InvSystem) (m k : ℕ) (x : S.A (m + 1 + k)) :
    S.transStep m (k + 1) ((Nat.add_right_comm m 1 k) ▸ x) =
      S.t m (S.transStep (m + 1) k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change S.transStep m (k + 1) (S.t (m + (k + 1)) ((Nat.add_right_comm m 1 (k + 1)) ▸ x)) =
      S.t m (S.transStep (m + 1) k (S.t (m + 1 + k) x))
    have ht := t_cast S (by omega : m + 1 + k = m + (k + 1)) (Nat.add_right_comm m 1 (k + 1)) x
    rw [← ht]
    exact ih (S.t (m + 1 + k) x)

private lemma transStep_range_antitone (S : InvSystem) (m j k : ℕ) (hjk : j ≤ k) :
    (S.transStep m k).range ≤ (S.transStep m j).range := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rintro y ⟨x, rfl⟩
  let x' : S.A (m + j + d) := (Nat.add_assoc m j d).symm ▸ x
  have hx : x = (Nat.add_assoc m j d) ▸ x' := (cast_symm_cast (Nat.add_assoc m j d) x).symm
  rw [hx, transStep_add]
  exact ⟨S.transStep (m + j) d x', rfl⟩

private lemma transStep_surj (S : InvSystem) (hsurj : ∀ n, Function.Surjective (S.t n))
    (m k : ℕ) : Function.Surjective (S.transStep m k) := by
  induction k with
  | zero => exact Function.surjective_id
  | succ k ih => exact ih.comp (hsurj (m + k))

private lemma roosShift_surj_of_surj (S : InvSystem)
    (hsurj : ∀ n, Function.Surjective (S.t n)) :
    Function.Surjective S.roosShift := by
  intro b
  let step : ∀ n, S.A n → S.A (n + 1) :=
    fun n x => Classical.choose (hsurj n (x - b n))
  have hstep : ∀ n x, S.t n (step n x) = x - b n :=
    fun n x => Classical.choose_spec (hsurj n (x - b n))
  let a : ∀ n, S.A n := Nat.rec 0 step
  refine ⟨a, ?_⟩
  funext n
  change a n - S.t n (step n (a n)) = b n
  rw [hstep n (a n), sub_sub_cancel]

private def sumRange (S : InvSystem) (b : ∀ n, S.A n) (m : ℕ) : ℕ → S.A m
  | 0 => 0
  | k + 1 => sumRange S b m k + S.transStep m k (b (m + k))

private lemma sumRange_succ_eq (S : InvSystem) (b : ∀ n, S.A n) (m k : ℕ) :
    sumRange S b m (k + 1) = b m + S.t m (sumRange S b (m + 1) k) := by
  induction k with
  | zero =>
    change 0 + S.transStep m 0 (b (m + 0)) = b m + S.t m 0
    simp [InvSystem.transStep]
  | succ k ih =>
    change sumRange S b m (k + 1) + S.transStep m (k + 1) (b (m + (k + 1))) =
      b m + S.t m (sumRange S b (m + 1) k + S.transStep (m + 1) k (b (m + 1 + k)))
    rw [ih, map_add, add_assoc]
    congr 1
    have hb : b (m + (k + 1)) = (Nat.add_right_comm m 1 k) ▸ b (m + 1 + k) := by
      have h : ∀ {a c : ℕ} (hc : a = c), b c = hc ▸ b a := by
        intro a c hc; subst hc; rfl
      exact h (Nat.add_right_comm m 1 k)
    rw [hb, transStep_succ_left]

private lemma sumRange_sub_mem_range (S : InvSystem) (b : ∀ n, S.A n) (m k j : ℕ) (hkj : k ≤ j) :
    sumRange S b m j - sumRange S b m k ∈ (S.transStep m k).range := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  clear hkj
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : sumRange S b m (k + (d + 1)) - sumRange S b m k =
        (sumRange S b m (k + d) - sumRange S b m k) +
          S.transStep m (k + d) (b (m + (k + d))) := by
      change (sumRange S b m (k + d) + S.transStep m (k + d) (b (m + (k + d)))) -
          sumRange S b m k = _
      rw [add_sub_right_comm]
    rw [hsplit]
    refine add_mem ih ?_
    exact transStep_range_antitone S m k (k + d) (Nat.le_add_right k d)
      ⟨b (m + (k + d)), rfl⟩

private lemma roosShift_surj_of_ML (S : InvSystem) (hML : S.IsMittagLeffler) :
    Function.Surjective S.roosShift := by
  let k : ℕ → ℕ := fun m => Classical.choose (hML m)
  have hk : ∀ m j, k m ≤ j → (S.transStep m j).range = (S.transStep m (k m)).range :=
    fun m => Classical.choose_spec (hML m)
  let stab : ∀ m, AddSubgroup (S.A m) := fun m => (S.transStep m (k m)).range
  have hstab_map : ∀ m (x : S.A (m + 1)), x ∈ stab (m + 1) → S.t m x ∈ stab m := by
    intro m x hx
    let j := max (k m) (k (m + 1) + 1)
    have hj1 : k (m + 1) ≤ j - 1 := by omega
    have hx' : x ∈ (S.transStep (m + 1) (j - 1)).range := by
      rw [hk (m + 1) (j - 1) hj1]
      exact hx
    rcases hx' with ⟨y, rfl⟩
    have hj2 : k m ≤ (j - 1) + 1 := by omega
    change S.t m (S.transStep (m + 1) (j - 1) y) ∈ (S.transStep m (k m)).range
    rw [← hk m ((j - 1) + 1) hj2]
    exact ⟨(Nat.add_right_comm m 1 (j - 1)) ▸ y, transStep_succ_left S m (j - 1) y⟩
  have hstab_surj : ∀ m (y : S.A m), y ∈ stab m → ∃ x ∈ stab (m + 1), S.t m x = y := by
    intro m y hy
    let j := max (k m) (k (m + 1) + 1)
    have hj2 : k m ≤ (j - 1) + 1 := by omega
    have hy' : y ∈ (S.transStep m ((j - 1) + 1)).range := by
      rw [hk m ((j - 1) + 1) hj2]
      exact hy
    rcases hy' with ⟨z, rfl⟩
    let z' : S.A (m + 1 + (j - 1)) := (Nat.add_right_comm m 1 (j - 1)).symm ▸ z
    have hz : z = (Nat.add_right_comm m 1 (j - 1)) ▸ z' :=
      (cast_symm_cast (Nat.add_right_comm m 1 (j - 1)) z).symm
    rw [hz, transStep_succ_left]
    refine ⟨S.transStep (m + 1) (j - 1) z', ?_, rfl⟩
    have hj1 : k (m + 1) ≤ j - 1 := by omega
    change S.transStep (m + 1) (j - 1) z' ∈ (S.transStep (m + 1) (k (m + 1))).range
    rw [← hk (m + 1) (j - 1) hj1]
    exact ⟨z', rfl⟩
  let Sstab : InvSystem :=
    { A := fun m => stab m
      t := fun m =>
        { toFun := fun x => ⟨S.t m x.1, hstab_map m x.1 x.2⟩
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) } }
  have hSstab_surj : ∀ m, Function.Surjective (Sstab.t m) := by
    intro m ⟨y, hy⟩
    rcases hstab_surj m y hy with ⟨x, hx, htx⟩
    exact ⟨⟨x, hx⟩, Subtype.ext htx⟩
  intro b
  let N : ℕ → ℕ := Nat.rec (k 0 + 1) (fun m prev => max prev (m + 1 + k (m + 1) + 1))
  have hN_ge : ∀ m, m + k m + 1 ≤ N m := by
    intro m
    cases m with
    | zero => dsimp [N]; omega
    | succ m => exact le_max_right _ _
  have hN_mono : ∀ m, N m ≤ N (m + 1) := fun m => le_max_left _ _
  let u : ∀ m, S.A m := fun m => sumRange S b m (N m - m)
  have hb'_mem : ∀ m, b m - (u m - S.t m (u (m + 1))) ∈ stab m := by
    intro m
    have hu_eq : u m = b m + S.t m (sumRange S b (m + 1) (N m - m - 1)) := by
      have h1 : N m - m = (N m - m - 1) + 1 := by have := hN_ge m; omega
      change sumRange S b m (N m - m) = _
      conv_lhs => rw [h1]
      exact sumRange_succ_eq S b m (N m - m - 1)
    have hdiff : b m - (u m - S.t m (u (m + 1))) =
        S.t m (sumRange S b (m + 1) (N (m + 1) - (m + 1)) -
          sumRange S b (m + 1) (N m - m - 1)) := by
      rw [hu_eq, map_sub]
      change b m - (b m + S.t m (sumRange S b (m + 1) (N m - m - 1)) -
          S.t m (sumRange S b (m + 1) (N (m + 1) - (m + 1)))) = _
      rw [add_sub_assoc, sub_add_cancel_left, neg_sub]
    rw [hdiff]
    have hle : N m - m - 1 ≤ N (m + 1) - (m + 1) := by
      have := hN_mono m; have := hN_ge m; omega
    rcases sumRange_sub_mem_range S b (m + 1) (N m - m - 1) (N (m + 1) - (m + 1)) hle with ⟨z, hz⟩
    rw [← hz]
    have hkm : k m ≤ (N m - m - 1) + 1 := by have := hN_ge m; omega
    change S.t m (S.transStep (m + 1) (N m - m - 1) z) ∈ (S.transStep m (k m)).range
    rw [← hk m ((N m - m - 1) + 1) hkm]
    exact ⟨(Nat.add_right_comm m 1 (N m - m - 1)) ▸ z,
      transStep_succ_left S m (N m - m - 1) z⟩
  let b' : ∀ m, Sstab.A m := fun m => ⟨b m - (u m - S.t m (u (m + 1))), hb'_mem m⟩
  rcases roosShift_surj_of_surj Sstab hSstab_surj b' with ⟨v, hv⟩
  refine ⟨fun m => u m + (v m).1, ?_⟩
  funext m
  have hvm : (v m).1 - S.t m (v (m + 1)).1 = b m - (u m - S.t m (u (m + 1))) :=
    congrArg Subtype.val (congrFun hv m)
  change (u m + (v m).1) - S.t m (u (m + 1) + (v (m + 1)).1) = b m
  rw [map_add, add_sub_add_comm, hvm, add_sub_cancel]

private theorem part1 (S : InvSystem) :
    ((∀ n, Function.Surjective (S.t n)) → S.IsMittagLeffler) ∧
    (S.IsMittagLeffler → Subsingleton S.LimOne) := by
  constructor
  · intro hsurj m
    refine ⟨0, fun j _ => ?_⟩
    have h1 : (S.transStep m j).range = ⊤ :=
      AddMonoidHom.range_eq_top.mpr (transStep_surj S hsurj m j)
    have h2 : (S.transStep m 0).range = ⊤ :=
      AddMonoidHom.range_eq_top.mpr Function.surjective_id
    rw [h1, h2]
  · intro hML
    have htop : S.roosShift.range = ⊤ :=
      AddMonoidHom.range_eq_top.mpr (roosShift_surj_of_ML S hML)
    refine ⟨fun x y => ?_⟩
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      induction y using QuotientAddGroup.induction_on with
      | H b =>
        rw [QuotientAddGroup.eq, htop]
        trivial

private theorem part2 (K : InvCochainSystem) :
    Function.Bijective (K.compareH 0) := by
  constructor
  · refine (injective_iff_map_eq_zero (K.compareH 0)).mpr ?_
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      rw [QuotientAddGroup.eq_zero_iff]
      have hz0 : z = 0 := by
        apply Subtype.ext
        apply Subtype.ext
        funext n
        have hn := congrFun (congrArg Subtype.val hx) n
        change (QuotientAddGroup.mk ⟨z.1.1 n, _⟩ : K.H n 0) = 0 at hn
        rw [QuotientAddGroup.eq_zero_iff] at hn
        have hbot : (⟨z.1.1 n, _⟩ : K.Z n 0) = 0 := AddSubgroup.mem_bot.mp hn
        exact congrArg Subtype.val hbot
      rw [hz0]
      exact zero_mem _
  · intro h
    let z : ∀ n, K.Z n 0 := fun n => Classical.choose (QuotientAddGroup.mk_surjective (h.1 n))
    have hz : ∀ n, (QuotientAddGroup.mk (z n) : K.H n 0) = h.1 n :=
      fun n => Classical.choose_spec (QuotientAddGroup.mk_surjective (h.1 n))
    have hcompat : ∀ n, (z n).1 - K.t n 0 (z (n + 1)).1 = 0 := by
      intro n
      have hh : K.HMap n 0 (h.1 (n + 1)) = h.1 n :=
        (sub_eq_zero.mp (congrFun h.2 n)).symm
      rw [← hz (n + 1), ← hz n] at hh
      have hdiff : (QuotientAddGroup.mk ⟨K.t n 0 (z (n + 1)).1, by
            change K.d n 0 (K.t n 0 (z (n + 1)).1) = 0
            rw [← K.t_comm_d, (z (n + 1)).2, map_zero]⟩ : K.H n 0) =
          QuotientAddGroup.mk (z n) := hh
      rw [QuotientAddGroup.eq] at hdiff
      have hbot := AddSubgroup.mem_bot.mp hdiff
      have hval := congrArg Subtype.val hbot
      change -(K.t n 0 (z (n + 1)).1) + (z n).1 = 0 at hval
      rw [sub_eq_add_neg, add_comm]
      exact hval
    let x : (K.degSys 0).InvLim := ⟨fun n => (z n).1, funext hcompat⟩
    have hxZ : x ∈ K.limZ 0 := by
      apply Subtype.ext
      funext n
      exact (z n).2
    refine ⟨QuotientAddGroup.mk ⟨x, hxZ⟩, ?_⟩
    apply Subtype.ext
    funext n
    exact hz n

/-- The inverse system of coboundaries `B^{q+1}(C_n) ≤ Z^{q+1}(C_n)`. -/
private abbrev coboundarySys (K : InvCochainSystem) (q : ℕ) : InvSystem where
  A n := K.B n (q + 1)
  t n :=
    { toFun := fun b =>
        ⟨⟨K.t n (q + 1) b.1.1, by
            change K.d n (q + 1) (K.t n (q + 1) b.1.1) = 0
            rw [← K.t_comm_d, b.1.2, map_zero]⟩,
          by
            rcases b.2 with ⟨c, hc⟩
            refine ⟨K.t n q c, ?_⟩
            change K.d n q (K.t n q c) = K.t n (q + 1) b.1.1
            rw [← K.t_comm_d, hc]
            rfl⟩
      map_zero' := Subtype.ext (Subtype.ext (map_zero _))
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add _ x.1.1 y.1.1)) }

private lemma transStep_degSys_comm_d (K : InvCochainSystem) (q m j : ℕ) (x : K.C (m + j) q) :
    (K.degSys (q + 1)).transStep m j (K.d (m + j) q x) =
      K.d m q ((K.degSys q).transStep m j x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (K.degSys (q + 1)).transStep m j (K.t (m + j) (q + 1) (K.d (m + j + 1) q x)) =
      K.d m q ((K.degSys q).transStep m j (K.t (m + j) q x))
    rw [K.t_comm_d, ih]

private lemma transStep_coboundarySys_val (K : InvCochainSystem) (q m j : ℕ)
    (b : K.B (m + j) (q + 1)) :
    ((coboundarySys K q).transStep m j b).1.1 =
      (K.degSys (q + 1)).transStep m j b.1.1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact ih ((coboundarySys K q).t (m + j) b)

private lemma coboundarySys_isML (K : InvCochainSystem) (q : ℕ)
    (hML : (K.degSys q).IsMittagLeffler) :
    (coboundarySys K q).IsMittagLeffler := by
  intro m
  rcases hML m with ⟨k, hk⟩
  refine ⟨k, fun j hkj => ?_⟩
  apply le_antisymm (transStep_range_antitone (coboundarySys K q) m k j hkj)
  rintro y ⟨b, rfl⟩
  rcases b.2 with ⟨c, hc⟩
  have hc_mem : (K.degSys q).transStep m k c ∈ ((K.degSys q).transStep m j).range := by
    rw [hk j hkj]
    exact ⟨c, rfl⟩
  rcases hc_mem with ⟨c', hc'⟩
  let b' : K.B (m + j) (q + 1) :=
    ⟨⟨K.d (m + j) q c', K.d_comp_d (m + j) q c'⟩, ⟨c', rfl⟩⟩
  refine ⟨b', ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [transStep_coboundarySys_val K q m j b', transStep_coboundarySys_val K q m k b]
  have hb_eq : b.1.1 = K.d (m + k) q c := hc.symm
  change (K.degSys (q + 1)).transStep m j (K.d (m + j) q c') =
    (K.degSys (q + 1)).transStep m k b.1.1
  rw [hb_eq, transStep_degSys_comm_d, transStep_degSys_comm_d, hc']

private theorem part3 (K : InvCochainSystem)
    (hML : ∀ p : ℕ, (K.degSys p).IsMittagLeffler) (q : ℕ) :
    ∃ ι : (K.cohomSys q).LimOne →+ K.limH (q + 1),
      Function.Injective ι ∧
      Function.Surjective (K.compareH (q + 1)) ∧
      ι.range = (K.compareH (q + 1)).ker := by
  have hsurj_C : ∀ p, Function.Surjective (K.degSys p).roosShift :=
    fun p => roosShift_surj_of_ML (K.degSys p) (hML p)
  have hsurj_B : Function.Surjective (coboundarySys K q).roosShift :=
    roosShift_surj_of_ML (coboundarySys K q) (coboundarySys_isML K q (hML q))
  have hsurj_comp : Function.Surjective (K.compareH (q + 1)) := by
    intro h
    let z : ∀ n, K.Z n (q + 1) :=
      fun n => Classical.choose (QuotientAddGroup.mk_surjective (h.1 n))
    have hz : ∀ n, (QuotientAddGroup.mk (z n) : K.H n (q + 1)) = h.1 n :=
      fun n => Classical.choose_spec (QuotientAddGroup.mk_surjective (h.1 n))
    let tZ : ∀ n, K.Z n (q + 1) := fun n =>
      ⟨K.t n (q + 1) (z (n + 1)).1, by
        change K.d n (q + 1) (K.t n (q + 1) (z (n + 1)).1) = 0
        rw [← K.t_comm_d, (z (n + 1)).2, map_zero]⟩
    have hdiff_mem : ∀ n, z n - tZ n ∈ K.B n (q + 1) := by
      intro n
      have hh : K.HMap n (q + 1) (h.1 (n + 1)) = h.1 n :=
        (sub_eq_zero.mp (congrFun h.2 n)).symm
      rw [← hz (n + 1), ← hz n] at hh
      have heq : (QuotientAddGroup.mk (tZ n) : K.H n (q + 1)) = QuotientAddGroup.mk (z n) := hh
      rw [QuotientAddGroup.eq] at heq
      have hneg : -(tZ n) + z n = z n - tZ n := by
        rw [sub_eq_add_neg, add_comm]
      rw [← hneg]
      exact heq
    let b : ∀ n, (coboundarySys K q).A n := fun n => ⟨z n - tZ n, hdiff_mem n⟩
    rcases hsurj_B b with ⟨w, hw⟩
    let z' : ∀ n, K.C n (q + 1) := fun n => (z n).1 - (w n).1.1
    have hz'_lim : z' ∈ (K.degSys (q + 1)).roosShift.ker := by
      funext n
      have hwn : (w n).1.1 - K.t n (q + 1) (w (n + 1)).1.1 =
          (z n).1 - K.t n (q + 1) (z (n + 1)).1 :=
        congrArg (fun x => x.1.1) (congrFun hw n)
      change ((z n).1 - (w n).1.1) - K.t n (q + 1) ((z (n + 1)).1 - (w (n + 1)).1.1) = 0
      rw [map_sub, sub_sub_sub_comm, hwn, sub_self]
    have hz'_Z : (⟨z', hz'_lim⟩ : (K.degSys (q + 1)).InvLim) ∈ K.limZ (q + 1) := by
      apply Subtype.ext
      funext n
      change K.d n (q + 1) ((z n).1 - (w n).1.1) = 0
      rw [map_sub, (z n).2, (w n).1.2, sub_zero]
    refine ⟨QuotientAddGroup.mk ⟨⟨z', hz'_lim⟩, hz'_Z⟩, ?_⟩
    apply Subtype.ext
    funext n
    rw [← hz n]
    change (QuotientAddGroup.mk (z n - (w n).1) : K.H n (q + 1)) = QuotientAddGroup.mk (z n)
    rw [QuotientAddGroup.eq]
    have hsub : -(z n - (w n).1) + z n = (w n).1 := by
      rw [neg_sub, sub_add_cancel]
    rw [hsub]
    exact (w n).2
  have hB_shift : ∀ (b : ∀ n, K.Z n q), (∀ n, b n ∈ K.B n q) →
      ∃ r : ∀ n, K.C n q, (∀ n, K.d n q (r n) = 0) ∧
        ∀ n, r n - K.t n q (r (n + 1)) = (b n).1 := by
    intro b hb
    cases q with
    | zero =>
      refine ⟨0, fun n => map_zero _, fun n => ?_⟩
      have h0 : b n = 0 := AddSubgroup.mem_bot.mp (hb n)
      simp [h0]
    | succ q' =>
      let w : ∀ n, K.C n q' := fun n => Classical.choose (hb n)
      have hw : ∀ n, K.d n q' (w n) = (b n).1 := fun n => Classical.choose_spec (hb n)
      rcases hsurj_C q' w with ⟨e, he⟩
      refine ⟨fun n => K.d n q' (e n), fun n => K.d_comp_d n q' (e n), fun n => ?_⟩
      dsimp only
      rw [K.t_comm_d, ← map_sub]
      have hen : e n - K.t n q' (e (n + 1)) = w n := congrFun he n
      rw [hen, hw n]
  have hlift : ∀ h : ∀ n, K.H n q,
      ∃ (z : ∀ n, K.Z n q) (c : ∀ n, K.C n q),
        (∀ n, (QuotientAddGroup.mk (z n) : K.H n q) = h n) ∧
        (∀ n, c n - K.t n q (c (n + 1)) = (z n).1) := by
    intro h
    let z : ∀ n, K.Z n q := fun n => Classical.choose (QuotientAddGroup.mk_surjective (h n))
    have hz : ∀ n, (QuotientAddGroup.mk (z n) : K.H n q) = h n :=
      fun n => Classical.choose_spec (QuotientAddGroup.mk_surjective (h n))
    rcases hsurj_C q (fun n => (z n).1) with ⟨c, hc⟩
    exact ⟨z, c, hz, fun n => congrFun hc n⟩
  let mkLimH : ∀ (z : ∀ n, K.Z n q) (c : ∀ n, K.C n q),
      (∀ n, c n - K.t n q (c (n + 1)) = (z n).1) → K.limH (q + 1) :=
    fun z c hc =>
      QuotientAddGroup.mk
        ⟨⟨fun n => K.d n q (c n), by
            funext n
            change K.d n q (c n) - K.t n (q + 1) (K.d (n + 1) q (c (n + 1))) = 0
            rw [K.t_comm_d, ← map_sub, hc n, (z n).2]⟩,
         by
            apply Subtype.ext
            funext n
            exact K.d_comp_d n q (c n)⟩
  have hmkLimH_zero : mkLimH (fun _ => 0) (fun _ => 0) (fun _ => by simp) = 0 := by
    change QuotientAddGroup.mk _ = 0
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨0, ?_⟩
    apply Subtype.ext
    funext n
    rfl
  have hmkLimH_eq : ∀ {h₁ h₂ : ∀ n, K.H n q}
      {z₁ z₂ : ∀ n, K.Z n q} {c₁ c₂ : ∀ n, K.C n q}
      (hz₁ : ∀ n, (QuotientAddGroup.mk (z₁ n) : K.H n q) = h₁ n)
      (hz₂ : ∀ n, (QuotientAddGroup.mk (z₂ n) : K.H n q) = h₂ n)
      (hc₁ : ∀ n, c₁ n - K.t n q (c₁ (n + 1)) = (z₁ n).1)
      (hc₂ : ∀ n, c₂ n - K.t n q (c₂ (n + 1)) = (z₂ n).1),
      (∃ u : ∀ n, K.H n q, ∀ n, u n - K.HMap n q (u (n + 1)) = h₁ n - h₂ n) →
      mkLimH z₁ c₁ hc₁ = mkLimH z₂ c₂ hc₂ := by
    intro h₁ h₂ z₁ z₂ c₁ c₂ hz₁ hz₂ hc₁ hc₂ ⟨u, hu⟩
    let v : ∀ n, K.Z n q := fun n => Classical.choose (QuotientAddGroup.mk_surjective (u n))
    have hv : ∀ n, (QuotientAddGroup.mk (v n) : K.H n q) = u n :=
      fun n => Classical.choose_spec (QuotientAddGroup.mk_surjective (u n))
    let b : ∀ n, K.Z n q := fun n =>
      (z₁ n - z₂ n) - (v n - ⟨K.t n q (v (n + 1)).1, by
        change K.d n q (K.t n q (v (n + 1)).1) = 0
        rw [← K.t_comm_d, (v (n + 1)).2, map_zero]⟩)
    have hb : ∀ n, b n ∈ K.B n q := by
      intro n
      rw [← QuotientAddGroup.eq_zero_iff]
      change (QuotientAddGroup.mk (z₁ n) - QuotientAddGroup.mk (z₂ n)) -
          (QuotientAddGroup.mk (v n) - K.HMap n q (QuotientAddGroup.mk (v (n + 1)))) = 0
      rw [hz₁ n, hz₂ n, hv n, hv (n + 1), hu n, sub_self]
    rcases hB_shift b hb with ⟨r, hdr, hrr⟩
    let x : ∀ n, K.C n q := fun n => c₁ n - c₂ n - ((v n).1 + r n)
    have hx_lim : x ∈ (K.degSys q).roosShift.ker := by
      funext n
      change (c₁ n - c₂ n - ((v n).1 + r n)) -
          K.t n q (c₁ (n + 1) - c₂ (n + 1) - ((v (n + 1)).1 + r (n + 1))) = 0
      rw [map_sub, map_sub, map_add]
      have h1 : (c₁ n - c₂ n) - (K.t n q (c₁ (n + 1)) - K.t n q (c₂ (n + 1))) =
          (z₁ n).1 - (z₂ n).1 := by
        rw [sub_sub_sub_comm, hc₁ n, hc₂ n]
      have h2 : ((v n).1 + r n) - (K.t n q (v (n + 1)).1 + K.t n q (r (n + 1))) =
          (z₁ n).1 - (z₂ n).1 := by
        rw [add_sub_add_comm, hrr n]
        change ((v n).1 - K.t n q (v (n + 1)).1) +
            (((z₁ n).1 - (z₂ n).1) - ((v n).1 - K.t n q (v (n + 1)).1)) = _
        rw [add_sub_cancel]
      rw [sub_sub_sub_comm, h1, h2, sub_self]
    symm
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    rw [QuotientAddGroup.eq]
    refine ⟨⟨x, hx_lim⟩, ?_⟩
    apply Subtype.ext
    funext n
    change K.d n q (c₁ n - c₂ n - ((v n).1 + r n)) = -(K.d n q (c₂ n)) + K.d n q (c₁ n)
    rw [map_sub, map_sub, map_add, (v n).2, hdr n, add_zero, sub_zero, sub_eq_add_neg, add_comm]
  let ιPre : (∀ n, K.H n q) →+ K.limH (q + 1) :=
    { toFun := fun h =>
        let z := Classical.choose (hlift h)
        let hc := Classical.choose_spec (hlift h)
        let c := Classical.choose hc
        let hzc := Classical.choose_spec hc
        mkLimH z c hzc.2
      map_zero' := by
        dsimp only
        let z := Classical.choose (hlift 0)
        let hc := Classical.choose_spec (hlift 0)
        let c := Classical.choose hc
        let hzc := Classical.choose_spec hc
        rw [← hmkLimH_zero]
        exact hmkLimH_eq (h₂ := 0) hzc.1 (fun _ => rfl) hzc.2 (fun _ => by simp)
          ⟨0, fun n => by simp⟩
      map_add' := fun h₁ h₂ => by
        dsimp only
        let z₁ := Classical.choose (hlift h₁)
        let hc₁ := Classical.choose_spec (hlift h₁)
        let c₁ := Classical.choose hc₁
        let hzc₁ := Classical.choose_spec hc₁
        let z₂ := Classical.choose (hlift h₂)
        let hc₂ := Classical.choose_spec (hlift h₂)
        let c₂ := Classical.choose hc₂
        let hzc₂ := Classical.choose_spec hc₂
        let z₁₂ := Classical.choose (hlift (h₁ + h₂))
        let hc₁₂ := Classical.choose_spec (hlift (h₁ + h₂))
        let c₁₂ := Classical.choose hc₁₂
        let hzc₁₂ := Classical.choose_spec hc₁₂
        have hadd_eq : mkLimH (fun n => z₁ n + z₂ n) (fun n => c₁ n + c₂ n)
            (fun n => by
              change (c₁ n + c₂ n) - K.t n q (c₁ (n + 1) + c₂ (n + 1)) = (z₁ n).1 + (z₂ n).1
              rw [map_add, add_sub_add_comm, hzc₁.2 n, hzc₂.2 n]) =
            mkLimH z₁ c₁ hzc₁.2 + mkLimH z₂ c₂ hzc₂.2 := by
          change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
          rw [← QuotientAddGroup.mk_add]
          apply congrArg QuotientAddGroup.mk
          apply Subtype.ext
          apply Subtype.ext
          funext n
          exact map_add (K.d n q) (c₁ n) (c₂ n)
        rw [← hadd_eq]
        exact hmkLimH_eq (h₂ := h₁ + h₂) hzc₁₂.1
          (fun n => by
            change (QuotientAddGroup.mk (z₁ n) : K.H n q) + QuotientAddGroup.mk (z₂ n) = h₁ n + h₂ n
            rw [hzc₁.1 n, hzc₂.1 n])
          hzc₁₂.2
          (fun n => by
            change (c₁ n + c₂ n) - K.t n q (c₁ (n + 1) + c₂ (n + 1)) = (z₁ n).1 + (z₂ n).1
            rw [map_add, add_sub_add_comm, hzc₁.2 n, hzc₂.2 n])
          ⟨0, fun n => by simp⟩ }
  have hιPre_eq : ∀ (h : ∀ n, K.H n q) (z : ∀ n, K.Z n q) (c : ∀ n, K.C n q)
      (hz : ∀ n, (QuotientAddGroup.mk (z n) : K.H n q) = h n)
      (hc : ∀ n, c n - K.t n q (c (n + 1)) = (z n).1),
      ιPre h = mkLimH z c hc := by
    intro h z c hz hc
    dsimp [ιPre]
    let z0 := Classical.choose (hlift h)
    let hc0 := Classical.choose_spec (hlift h)
    let c0 := Classical.choose hc0
    let hzc0 := Classical.choose_spec hc0
    exact hmkLimH_eq hzc0.1 hz hzc0.2 hc ⟨0, fun n => by simp⟩
  have hιPre_ker : (K.cohomSys q).roosShift.range ≤ ιPre.ker := by
    rintro h ⟨u, rfl⟩
    change ιPre ((K.cohomSys q).roosShift u) = 0
    dsimp [ιPre]
    let z0 := Classical.choose (hlift ((K.cohomSys q).roosShift u))
    let hc0 := Classical.choose_spec (hlift ((K.cohomSys q).roosShift u))
    let c0 := Classical.choose hc0
    let hzc0 := Classical.choose_spec hc0
    rw [← hmkLimH_zero]
    let u' : ∀ n, K.H n q := u
    exact hmkLimH_eq (h₂ := 0) hzc0.1 (fun _ => rfl) hzc0.2 (fun _ => by simp)
      ⟨u', fun n => by
        change u' n - K.HMap n q (u' (n + 1)) = (u' n - K.HMap n q (u' (n + 1))) - 0
        rw [sub_zero]⟩
  let ι : (K.cohomSys q).LimOne →+ K.limH (q + 1) :=
    QuotientAddGroup.lift (K.cohomSys q).roosShift.range ιPre hιPre_ker
  refine ⟨ι, ?_, hsurj_comp, ?_⟩
  · refine (injective_iff_map_eq_zero ι).mpr ?_
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H h =>
      rw [QuotientAddGroup.eq_zero_iff]
      rcases hlift h with ⟨z, c, hz, hc⟩
      have hx' : mkLimH z c hc = 0 := by
        rw [← hιPre_eq h z c hz hc]
        exact hx
      change QuotientAddGroup.mk _ = 0 at hx'
      rw [QuotientAddGroup.eq_zero_iff] at hx'
      rcases hx' with ⟨a, ha⟩
      have hda : ∀ n, K.d n q (a.1 n) = K.d n q (c n) :=
        fun n => congrFun (congrArg Subtype.val ha) n
      let v : ∀ n, K.Z n q := fun n =>
        ⟨c n - a.1 n, by
          change K.d n q (c n - a.1 n) = 0
          rw [map_sub, hda n, sub_self]⟩
      refine ⟨fun n => QuotientAddGroup.mk (v n), ?_⟩
      funext n
      rw [← hz n]
      change (QuotientAddGroup.mk (v n) : K.H n q) -
          QuotientAddGroup.mk ⟨K.t n q (v (n + 1)).1, _⟩ = QuotientAddGroup.mk (z n)
      rw [← QuotientAddGroup.mk_sub]
      apply congrArg QuotientAddGroup.mk
      apply Subtype.ext
      have han : a.1 n - K.t n q (a.1 (n + 1)) = 0 := congrFun a.2 n
      change (c n - a.1 n) - K.t n q (c (n + 1) - a.1 (n + 1)) = (z n).1
      rw [map_sub, sub_sub_sub_comm, hc n, han, sub_zero]
  · apply le_antisymm
    · rintro y ⟨x, rfl⟩
      induction x using QuotientAddGroup.induction_on with
      | H h =>
        rcases hlift h with ⟨z, c, hz, hc⟩
        change K.compareH (q + 1) (ιPre h) = 0
        rw [hιPre_eq h z c hz hc]
        apply Subtype.ext
        funext n
        change (QuotientAddGroup.mk ⟨K.d n q (c n), _⟩ : K.H n (q + 1)) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨c n, rfl⟩
    · intro y hy
      induction y using QuotientAddGroup.induction_on with
      | H z =>
        have hmem : ∀ n, (⟨z.1.1 n, congrFun (congrArg Subtype.val z.2) n⟩ : K.Z n (q + 1)) ∈
            K.B n (q + 1) := by
          intro n
          have hn := congrFun (congrArg Subtype.val hy) n
          change (QuotientAddGroup.mk _ : K.H n (q + 1)) = 0 at hn
          exact (QuotientAddGroup.eq_zero_iff _).mp hn
        let c : ∀ n, K.C n q := fun n => Classical.choose (hmem n)
        have hc_d : ∀ n, K.d n q (c n) = z.1.1 n :=
          fun n => Classical.choose_spec (hmem n)
        let w : ∀ n, K.Z n q := fun n =>
          ⟨c n - K.t n q (c (n + 1)), by
            change K.d n q (c n - K.t n q (c (n + 1))) = 0
            rw [map_sub, ← K.t_comm_d, hc_d n, hc_d (n + 1)]
            exact congrFun z.1.2 n⟩
        let h : ∀ n, K.H n q := fun n => QuotientAddGroup.mk (w n)
        refine ⟨QuotientAddGroup.mk h, ?_⟩
        change ιPre h = QuotientAddGroup.mk z
        rw [hιPre_eq h w c (fun _ => rfl) (fun _ => rfl)]
        apply congrArg QuotientAddGroup.mk
        apply Subtype.ext
        apply Subtype.ext
        funext n
        exact hc_d n

private theorem part4 (K : InvCochainSystem)
    (hML : ∀ p : ℕ, (K.degSys p).IsMittagLeffler)
    (q : ℕ) (hHML : (K.cohomSys q).IsMittagLeffler) :
    Function.Bijective (K.compareH (q + 1)) := by
  rcases part3 K hML q with ⟨ι, _, hsurj, hrange⟩
  have hsub : Subsingleton (K.cohomSys q).LimOne := (part1 (K.cohomSys q)).2 hHML
  refine ⟨?_, hsurj⟩
  refine (injective_iff_map_eq_zero (K.compareH (q + 1))).mpr ?_
  intro x hx
  have hx_mem : x ∈ ι.range := by
    rw [hrange]
    exact hx
  rcases hx_mem with ⟨u, rfl⟩
  rw [Subsingleton.elim u 0, map_zero]

end OMA.P_mo_65249

theorem OMA.solution : type_of% @OMA.S_mo_65249.main :=
  ⟨OMA.P_mo_65249.part1,
   OMA.P_mo_65249.part2,
   OMA.P_mo_65249.part3,
   OMA.P_mo_65249.part4⟩
