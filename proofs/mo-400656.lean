import OMAStatements.S_mo_400656

namespace OMA.S_mo_400656

section BasicMod

private theorem mod_add_zero {R : RawRing} {M : RawMod R} (hM : IsMod M) (x : M.car) :
    M.add x M.zero = x := by
  rw [hM.add_comm, hM.zero_add]

private theorem mod_neg_add {R : RawRing} {M : RawMod R} (hM : IsMod M) (x : M.car) :
    M.add (M.neg x) x = M.zero := by
  rw [hM.add_comm, hM.add_neg]

private theorem mod_add_neg_cancel_right {R : RawRing} {M : RawMod R} (hM : IsMod M) (x y : M.car) :
    M.add (M.add x y) (M.neg y) = x := by
  rw [hM.add_assoc, hM.add_neg, mod_add_zero hM]

private theorem mod_neg_zero {R : RawRing} {M : RawMod R} (hM : IsMod M) :
    M.neg M.zero = M.zero := by
  have h := hM.add_neg M.zero
  rw [hM.zero_add] at h
  exact h

private theorem mod_smul_zero {R : RawRing} {M : RawMod R} (hM : IsMod M) (r : R.car) :
    M.smul r M.zero = M.zero := by
  have h1 := hM.smul_add r M.zero M.zero
  rw [hM.zero_add] at h1
  have h2 := congrArg (fun z => M.add z (M.neg (M.smul r M.zero))) h1
  rw [hM.add_neg, mod_add_neg_cancel_right hM] at h2
  exact h2.symm

private theorem mod_zero_smul {R : RawRing} {M : RawMod R} (hR : IsRing R) (hM : IsMod M) (x : M.car) :
    M.smul R.zero x = M.zero := by
  have h1 := hM.add_smul R.zero R.zero x
  rw [hR.zero_add] at h1
  have h2 := congrArg (fun z => M.add z (M.neg (M.smul R.zero x))) h1
  rw [hM.add_neg, mod_add_neg_cancel_right hM] at h2
  exact h2.symm

private theorem mod_neg_unique {R : RawRing} {M : RawMod R} (hM : IsMod M) {x y : M.car}
    (h : M.add x y = M.zero) : y = M.neg x := by
  have h1 := congrArg (fun z => M.add (M.neg x) z) h
  rw [← hM.add_assoc, mod_neg_add hM, hM.zero_add, mod_add_zero hM] at h1
  exact h1

private theorem mod_neg_add_distrib {R : RawRing} {M : RawMod R} (hM : IsMod M) (x y : M.car) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply mod_neg_unique hM
  rw [hM.add_assoc, ← hM.add_assoc y, hM.add_comm y (M.neg x), hM.add_assoc (M.neg x),
      hM.add_neg, mod_add_zero hM, hM.add_neg]

private theorem mod_neg_smul {R : RawRing} {M : RawMod R} (hR : IsRing R) (hM : IsMod M)
    (r : R.car) (x : M.car) : M.smul (R.neg r) x = M.neg (M.smul r x) := by
  apply mod_neg_unique hM
  rw [← hM.add_smul, hR.add_neg, mod_zero_smul hR hM]

private theorem lin_map_zero {R : RawRing} {M N : RawMod R} (hM : IsMod M) (hN : IsMod N)
    {f : M.car → N.car} (hf : IsLinMap M N f) : f M.zero = N.zero := by
  have h1 := hf.map_add M.zero M.zero
  rw [hM.zero_add] at h1
  have h2 := congrArg (fun z => N.add z (N.neg (f M.zero))) h1
  rw [hN.add_neg, mod_add_neg_cancel_right hN] at h2
  exact h2.symm

private theorem lin_map_neg {R : RawRing} {M N : RawMod R} (hM : IsMod M) (hN : IsMod N)
    {f : M.car → N.car} (hf : IsLinMap M N f) (x : M.car) : f (M.neg x) = N.neg (f x) := by
  apply mod_neg_unique hN
  rw [← hf.map_add, hM.add_neg, lin_map_zero hM hN hf]

private theorem selfMod_isMod {R : RawRing} (hR : IsRing R) : IsMod (selfMod R) where
  add_assoc := hR.add_assoc
  zero_add := hR.zero_add
  add_neg := hR.add_neg
  add_comm := hR.add_comm
  smul_add := hR.left_distrib
  add_smul := hR.right_distrib
  mul_smul := hR.mul_assoc
  one_smul := hR.one_mul

private theorem botSub_isSubmod {R : RawRing} {M : RawMod R} (hM : IsMod M) :
    IsSubmod M (botSub M) where
  zero_mem := rfl
  add_mem hx hy := by rw [hx, hy, hM.zero_add]
  neg_mem hx := by rw [hx, mod_neg_zero hM]
  smul_mem r {_} hx := by rw [hx, mod_smul_zero hM]

private theorem topSub_isSubmod {R : RawRing} (M : RawMod R) :
    IsSubmod M (topSub M) where
  zero_mem := trivial
  add_mem _ _ := trivial
  neg_mem _ := trivial
  smul_mem _ {_} _ := trivial

private def interSub {R : RawRing} {M : RawMod R} (A B : M.car → Prop) : M.car → Prop :=
  fun x => A x ∧ B x

private theorem interSub_isSubmod {R : RawRing} {M : RawMod R} {A B : M.car → Prop}
    (hA : IsSubmod M A) (hB : IsSubmod M B) : IsSubmod M (interSub A B) where
  zero_mem := ⟨hA.zero_mem, hB.zero_mem⟩
  add_mem hx hy := ⟨hA.add_mem hx.1 hy.1, hB.add_mem hx.2 hy.2⟩
  neg_mem hx := ⟨hA.neg_mem hx.1, hB.neg_mem hx.2⟩
  smul_mem r {_} hx := ⟨hA.smul_mem r hx.1, hB.smul_mem r hx.2⟩

private def sumSub {R : RawRing} {M : RawMod R} (A B : M.car → Prop) : M.car → Prop :=
  fun x => ∃ a b : M.car, A a ∧ B b ∧ x = M.add a b

private theorem sumSub_isSubmod {R : RawRing} {M : RawMod R} (hM : IsMod M)
    {A B : M.car → Prop} (hA : IsSubmod M A) (hB : IsSubmod M B) :
    IsSubmod M (sumSub A B) where
  zero_mem := ⟨M.zero, M.zero, hA.zero_mem, hB.zero_mem, (hM.zero_add M.zero).symm⟩
  add_mem := by
    rintro x y ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
    refine ⟨M.add a₁ a₂, M.add b₁ b₂, hA.add_mem ha₁ ha₂, hB.add_mem hb₁ hb₂, ?_⟩
    rw [hM.add_assoc, ← hM.add_assoc b₁, hM.add_comm b₁ a₂, hM.add_assoc a₂, ← hM.add_assoc]
  neg_mem := by
    rintro x ⟨a, b, ha, hb, rfl⟩
    exact ⟨M.neg a, M.neg b, hA.neg_mem ha, hB.neg_mem hb, mod_neg_add_distrib hM a b⟩
  smul_mem := by
    rintro r x ⟨a, b, ha, hb, rfl⟩
    exact ⟨M.smul r a, M.smul r b, hA.smul_mem r ha, hB.smul_mem r hb, hM.smul_add r a b⟩

private theorem subLe_sum_left {R : RawRing} {M : RawMod R} (hM : IsMod M)
    {A B : M.car → Prop} (hB : IsSubmod M B) : subLe A (sumSub A B) :=
  fun x hx => ⟨x, M.zero, hx, hB.zero_mem, (mod_add_zero hM x).symm⟩

private theorem subLe_sum_right {R : RawRing} {M : RawMod R} (hM : IsMod M)
    {A B : M.car → Prop} (hA : IsSubmod M A) : subLe B (sumSub A B) :=
  fun x hx => ⟨M.zero, x, hA.zero_mem, hx, (hM.zero_add x).symm⟩

private theorem sum_subLe {R : RawRing} {M : RawMod R}
    {A B C : M.car → Prop} (hC : IsSubmod M C) (hA : subLe A C) (hB : subLe B C) :
    subLe (sumSub A B) C := by
  rintro x ⟨a, b, ha, hb, rfl⟩
  exact hC.add_mem (hA a ha) (hB b hb)

private theorem subEq_to_eq {R : RawRing} {M : RawMod R} {A B : M.car → Prop}
    (h : subEq A B) : A = B := by
  funext x
  exact propext ⟨h.1 x, h.2 x⟩

private theorem modular_law {R : RawRing} {M : RawMod R} (hM : IsMod M)
    {A B C : M.car → Prop} (hC : IsSubmod M C) (hAC : subLe A C) :
    subEq (interSub (sumSub A B) C) (sumSub A (interSub B C)) := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨⟨a, b, ha, hb, rfl⟩, hxc⟩
    refine ⟨a, b, ha, ⟨hb, ?_⟩, rfl⟩
    have h1 := hC.add_mem (hC.neg_mem (hAC a ha)) hxc
    rw [← hM.add_assoc, mod_neg_add hM, hM.zero_add] at h1
    exact h1
  · rintro x ⟨a, b, ha, ⟨hb, hbc⟩, rfl⟩
    exact ⟨⟨a, b, ha, hb, rfl⟩, hC.add_mem (hAC a ha) hbc⟩

private theorem cover_inter_or_le {R : RawRing} {M : RawMod R} (hM : IsMod M)
    {A B C : M.car → Prop} (hcov : IsCover M A B) (hC : IsSubmod M C) (hCB : subLe C B) :
    subLe C A ∨ (subEq (sumSub C A) B ∧ IsCover M (interSub C A) C) := by
  have hA := hcov.1
  have hB := hcov.2.1
  have hsum : IsSubmod M (sumSub C A) := sumSub_isSubmod hM hC hA
  have hle1 : subLe A (sumSub C A) := subLe_sum_right hM hC
  have hle2 : subLe (sumSub C A) B := sum_subLe hB hCB hcov.2.2.1.1
  rcases hcov.2.2.2 (sumSub C A) hsum hle1 hle2 with hEqA | hEqB
  · left
    intro x hx
    exact hEqA.1 x (subLe_sum_left hM hA x hx)
  · right
    refine ⟨hEqB, interSub_isSubmod hC hA, hC, ?_, ?_⟩
    · refine ⟨fun _ hx => hx.1, ?_⟩
      rcases hcov.2.2.1.2 with ⟨b, hbB, hnbA⟩
      rcases hEqB.2 b hbB with ⟨c, a, hc, ha, rfl⟩
      refine ⟨c, hc, fun hca => hnbA (hA.add_mem hca.2 ha)⟩
    · intro D hD hleD1 hleD2
      have hsumD : IsSubmod M (sumSub D A) := sumSub_isSubmod hM hD hA
      have hAD : subLe A (sumSub D A) := subLe_sum_right hM hD
      have hDB : subLe (sumSub D A) B := sum_subLe hB (fun x hx => hCB x (hleD2 x hx)) hcov.2.2.1.1
      rcases hcov.2.2.2 (sumSub D A) hsumD hAD hDB with hDA | hDBeq
      · left
        refine ⟨fun x hx => ⟨hleD2 x hx, hDA.1 x (subLe_sum_left hM hA x hx)⟩, hleD1⟩
      · right
        refine ⟨hleD2, fun x hxC => ?_⟩
        have hxB : B x := hCB x hxC
        have hxDA : sumSub D A x := hDBeq.2 x hxB
        have hmod := modular_law hM (B := A) hC hleD2
        rcases hmod.1 x ⟨hxDA, hxC⟩ with ⟨d, a, hd, ⟨haA, haC⟩, rfl⟩
        exact hD.add_mem hd (hleD1 a ⟨haC, haA⟩)

private theorem hfl_of_le {R : RawRing} {M : RawMod R} (hM : IsMod M)
    {A B : M.car → Prop} (hB : HasFiniteLengthSub M B) (hA : IsSubmod M A) (hAB : subLe A B) :
    HasFiniteLengthSub M A := by
  induction hB generalizing A with
  | bot =>
    have hEq : A = botSub M := subEq_to_eq ⟨hAB, fun x hx => by rw [hx]; exact hA.zero_mem⟩
    rw [hEq]
    exact HasFiniteLengthSub.bot
  | @step A₀ B₀ _ hcov ih =>
    rcases cover_inter_or_le hM hcov hA hAB with hle | ⟨_, hcov'⟩
    · exact ih hA hle
    · exact HasFiniteLengthSub.step (ih (interSub_isSubmod hA hcov.1) (fun _ hx => hx.2)) hcov'

end BasicMod

section Part1

private inductive HasCompLen {R : RawRing} (M : RawMod R) : (M.car → Prop) → Nat → Prop where
  | bot : HasCompLen M (botSub M) 0
  | step {A B : M.car → Prop} {n : Nat} :
      HasCompLen M A n → IsCover M A B → HasCompLen M B (n + 1)

private theorem hfl_exists_len {R : RawRing} {M : RawMod R} {B : M.car → Prop}
    (hB : HasFiniteLengthSub M B) : ∃ n : Nat, HasCompLen M B n := by
  induction hB with
  | bot => exact ⟨0, HasCompLen.bot⟩
  | step _ hcov ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, HasCompLen.step hn hcov⟩

private theorem inter_lt_of_sum_eq {R : RawRing} {M : RawMod R} (hM : IsMod M)
    {A B C D : M.car → Prop} (hC : IsSubmod M C) (hD : IsSubmod M D)
    (hDC : subLt D C) (hsumD : subEq (sumSub D A) B) (hCB : subLe C B) :
    subLt (interSub D A) (interSub C A) := by
  refine ⟨fun x hx => ⟨hDC.1 x hx.1, hx.2⟩, ?_⟩
  rcases hDC.2 with ⟨c, hcC, hncD⟩
  rcases hsumD.2 c (hCB c hcC) with ⟨d, a, hdD, haA, hEq⟩
  refine ⟨a, ⟨?_, haA⟩, ?_⟩
  · have h1 := hC.add_mem (hC.neg_mem (hDC.1 d hdD)) hcC
    rw [hEq, ← hM.add_assoc, mod_neg_add hM, hM.zero_add] at h1
    exact h1
  · intro haDA
    apply hncD
    rw [hEq]
    exact hD.add_mem hdD haDA.1

private theorem desc_chain_bound {R : RawRing} {M : RawMod R} (hM : IsMod M) :
    ∀ (n : Nat) (B : M.car → Prop), HasCompLen M B n →
      ∀ (k : Nat) (f : Nat → (M.car → Prop)),
        (∀ i : Nat, IsSubmod M (f i)) →
        subLe (f 0) B →
        (∀ i : Nat, i < k → subLt (f (i + 1)) (f i)) →
        k ≤ n := by
  intro n
  induction n with
  | zero =>
    intro B hB k f hf hle hdesc
    cases hB
    cases k with
    | zero => exact Nat.le_refl 0
    | succ k' =>
      have hlt := hdesc 0 (Nat.zero_lt_succ k')
      rcases hlt.2 with ⟨x, hx0, hnx1⟩
      have hxzero : x = M.zero := hle x hx0
      exfalso
      apply hnx1
      rw [hxzero]
      exact (hf 1).zero_mem
  | succ n ih =>
    intro B hB k f hf hle hdesc
    cases hB with
    | @step A _ _ hA hcov =>
      have hle_all : ∀ i : Nat, i ≤ k → subLe (f i) B := by
        intro i hi
        induction i with
        | zero => exact hle
        | succ m ihm =>
          have hm : m < k := Nat.lt_of_succ_le hi
          exact fun x hx => ihm (Nat.le_of_lt hm) x ((hdesc m hm).1 x hx)
      have hdecide : ∀ i : Nat, i ≤ k →
          subLe (f i) A ∨ subEq (sumSub (f i) A) B := by
        intro i hi
        rcases cover_inter_or_le hM hcov (hf i) (hle_all i hi) with h1 | ⟨h2, _⟩
        · exact Or.inl h1
        · exact Or.inr h2
      have hcases : (∀ i : Nat, i ≤ k → subEq (sumSub (f i) A) B) ∨
          (∃ j : Nat, j ≤ k ∧ subLe (f j) A ∧ ∀ i : Nat, i < j → subEq (sumSub (f i) A) B) := by
        have haux : ∀ m : Nat, m ≤ k →
            (∀ i : Nat, i ≤ m → subEq (sumSub (f i) A) B) ∨
            (∃ j : Nat, j ≤ m ∧ subLe (f j) A ∧ ∀ i : Nat, i < j → subEq (sumSub (f i) A) B) := by
          intro m
          induction m with
          | zero =>
            intro hk0
            rcases hdecide 0 hk0 with h0 | h0
            · right
              exact ⟨0, Nat.le_refl 0, h0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
            · left
              intro i hi
              have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
              rw [hi0]
              exact h0
          | succ m ihm =>
            intro hmk
            rcases ihm (Nat.le_of_succ_le hmk) with hall | hex
            · rcases hdecide (m + 1) hmk with hle1 | hsum1
              · right
                refine ⟨m + 1, Nat.le_refl (m + 1), hle1, fun i hi => hall i (Nat.le_of_lt_succ hi)⟩
              · left
                intro i hi
                rcases Nat.eq_or_lt_of_le hi with rfl | hlt
                · exact hsum1
                · exact hall i (Nat.le_of_lt_succ hlt)
            · right
              rcases hex with ⟨j, hjle, hjA, hjprev⟩
              exact ⟨j, Nat.le_succ_of_le hjle, hjA, hjprev⟩
        exact haux k (Nat.le_refl k)
      rcases hcases with hall | ⟨j, _, hjA, hjprev⟩
      · have hk_le_n : k ≤ n := by
          apply ih A hA k (fun i => interSub (f i) A)
          · intro i; exact interSub_isSubmod (hf i) hcov.1
          · exact fun _ hx => hx.2
          · intro i hi
            exact inter_lt_of_sum_eq hM (hf i) (hf (i + 1))
              (hdesc i hi) (hall (i + 1) (Nat.succ_le_of_lt hi)) (hle_all i (Nat.le_of_lt hi))
        exact Nat.le_succ_of_le hk_le_n
      · cases j with
        | zero =>
          have hk_le_n : k ≤ n := ih A hA k f hf hjA hdesc
          exact Nat.le_succ_of_le hk_le_n
        | succ j' =>
          cases k with
          | zero => exact Nat.zero_le (n + 1)
          | succ k' =>
            let g : Nat → (M.car → Prop) :=
              fun i => if i < j' then interSub (f i) A else f (i + 1)
            have hg_sub : ∀ i : Nat, IsSubmod M (g i) := by
              intro i
              dsimp [g]
              split
              · exact interSub_isSubmod (hf i) hcov.1
              · exact hf (i + 1)
            have hg0 : subLe (g 0) A := by
              dsimp [g]
              split
              · exact fun _ hx => hx.2
              · next hnot =>
                have hj0 : j' = 0 := Nat.eq_zero_of_not_pos hnot
                rw [hj0] at hjA
                exact hjA
            have hg_desc : ∀ i : Nat, i < k' → subLt (g (i + 1)) (g i) := by
              intro i hi
              dsimp [g]
              by_cases h1 : i + 1 < j'
              · have h0 : i < j' := Nat.lt_of_succ_lt h1
                rw [if_pos h1, if_pos h0]
                exact inter_lt_of_sum_eq hM (hf i) (hf (i + 1))
                  (hdesc i (Nat.lt_succ_of_lt hi))
                  (hjprev (i + 1) (Nat.lt_succ_of_lt h1))
                  (hle_all i (Nat.le_of_lt (Nat.lt_succ_of_lt hi)))
              · by_cases h0 : i < j'
                · rw [if_neg h1, if_pos h0]
                  have heq : i + 1 = j' := Nat.le_antisymm (Nat.succ_le_of_lt h0) (Nat.le_of_not_lt h1)
                  have hlt1 := inter_lt_of_sum_eq hM (hf i) (hf (i + 1))
                    (hdesc i (Nat.lt_succ_of_lt hi))
                    (hjprev (i + 1) (by rw [heq]; exact Nat.lt_succ_self j'))
                    (hle_all i (Nat.le_of_lt (Nat.lt_succ_of_lt hi)))
                  have hle2 : subLe (f (i + 2)) (interSub (f (i + 1)) A) := by
                    intro x hx
                    refine ⟨(hdesc (i + 1) (Nat.succ_lt_succ hi)).1 x hx, ?_⟩
                    have hjeq : i + 2 = j' + 1 := by rw [← heq]
                    rw [hjeq] at hx
                    exact hjA x hx
                  refine ⟨fun x hx => hlt1.1 x (hle2 x hx), ?_⟩
                  rcases hlt1.2 with ⟨x, hx1, hnx2⟩
                  exact ⟨x, hx1, fun hx3 => hnx2 (hle2 x hx3)⟩
                · rw [if_neg h1, if_neg h0]
                  exact hdesc (i + 1) (Nat.succ_lt_succ hi)
            have hk'_le_n : k' ≤ n := ih A hA k' g hg_sub hg0 hg_desc
            exact Nat.succ_le_succ hk'_le_n

private theorem hfl_no_desc_chain {R : RawRing} {M : RawMod R} (hM : IsMod M)
    (hfl : HasFiniteLength M) :
    ¬ ∃ f : Nat → (M.car → Prop),
        (∀ k : Nat, IsSubmod M (f k)) ∧ ∀ k : Nat, subLt (f (k + 1)) (f k) := by
  rintro ⟨f, hf, hdesc⟩
  rcases hfl_exists_len hfl with ⟨n, hn⟩
  have hle : n + 1 ≤ n :=
    desc_chain_bound hM n (topSub M) hn (n + 1) f hf (fun _ _ => trivial) (fun i _ => hdesc i)
  exact Nat.not_succ_le_self n hle

private def cyclicSub {R : RawRing} {M : RawMod R} (b : M.car) : M.car → Prop :=
  fun x => ∃ r : R.car, x = M.smul r b

private theorem cyclicSub_isSubmod {R : RawRing} {M : RawMod R} (hR : IsRing R) (hM : IsMod M)
    (b : M.car) : IsSubmod M (cyclicSub b) where
  zero_mem := ⟨R.zero, (mod_zero_smul hR hM b).symm⟩
  add_mem := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨R.add r s, (hM.add_smul r s b).symm⟩
  neg_mem := by
    rintro _ ⟨r, rfl⟩
    exact ⟨R.neg r, (mod_neg_smul hR hM r b).symm⟩
  smul_mem := by
    rintro s _ ⟨r, rfl⟩
    exact ⟨R.mul s r, (hM.mul_smul s r b).symm⟩

private theorem inSpan_mem_submod {R : RawRing} {M : RawMod R} {A : M.car → Prop}
    (hA : IsSubmod M A) {L : List M.car} (hL : ∀ g ∈ L, A g) {x : M.car}
    (hx : InSpan L x) : A x := by
  induction hx with
  | zero => exact hA.zero_mem
  | @cons g tl y r _ ih =>
    exact hA.add_mem (hA.smul_mem r (hL g (List.mem_cons_self ..)))
      (ih (fun g' hg' => hL g' (List.mem_cons_of_mem g hg')))

private theorem hfl_finGenSub {R : RawRing} {M : RawMod R} (hR : IsRing R) (hM : IsMod M)
    {B : M.car → Prop} (hB : HasFiniteLengthSub M B) : FinGenSub M B := by
  induction hB with
  | bot =>
    refine ⟨botSub_isSubmod hM, [], (fun _ h => nomatch h), fun x hx => ?_⟩
    rw [hx]
    exact InSpan.zero []
  | @step A B _ hcov ih =>
    rcases ih with ⟨_, L, hLA, hLgen⟩
    rcases hcov.2.2.1.2 with ⟨b, hbB, hnbA⟩
    let C := sumSub (cyclicSub b) A
    have hCsub : IsSubmod M C := sumSub_isSubmod hM (cyclicSub_isSubmod hR hM b) hcov.1
    have hAC : subLe A C := subLe_sum_right hM (cyclicSub_isSubmod hR hM b)
    have hCB : subLe C B := sum_subLe hcov.2.1
      (by rintro x ⟨r, rfl⟩; exact hcov.2.1.smul_mem r hbB) hcov.2.2.1.1
    have hCEq : subEq C B := by
      rcases hcov.2.2.2 C hCsub hAC hCB with hEqA | hEqB
      · exfalso
        apply hnbA
        exact hEqA.1 b ⟨b, M.zero, ⟨R.one, (hM.one_smul b).symm⟩, hcov.1.zero_mem, (mod_add_zero hM b).symm⟩
      · exact hEqB
    refine ⟨hcov.2.1, b :: L, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hgl
      · exact hbB
      · exact hcov.2.2.1.1 g (hLA g hgl)
    · intro x hxB
      rcases hCEq.2 x hxB with ⟨_, a, ⟨r, rfl⟩, haA, rfl⟩
      exact InSpan.cons r (hLgen a haA)

private theorem hfl_finGen {R : RawRing} {M : RawMod R} (hR : IsRing R) (hM : IsMod M)
    (hfl : HasFiniteLength M) : FinGen M := by
  rcases hfl_finGenSub hR hM hfl with ⟨_, L, _, hL⟩
  exact ⟨L, fun x => hL x trivial⟩

private theorem not_forall_exists_not {α : Type} {P : α → Prop} (h : ¬ ∀ a : α, P a) :
    ∃ a : α, ¬ P a :=
  Classical.byContradiction (fun hne => h (fun a => Classical.byContradiction (fun hna => hne ⟨a, hna⟩)))

private theorem hfl_finCogenSub {R : RawRing} {M : RawMod R} (hM : IsMod M)
    {B : M.car → Prop} (hB : HasFiniteLengthSub M B) :
    ∀ {ι : Type} (F : ι → (M.car → Prop)),
      (∀ i : ι, IsSubmod M (F i)) →
      (∀ x : M.car, B x → (∀ i : ι, F i x) → x = M.zero) →
      ∃ L : List ι, ∀ x : M.car, B x → (∀ i ∈ L, F i x) → x = M.zero := by
  induction hB with
  | bot =>
    intro ι F _ _
    exact ⟨[], fun x hx _ => hx⟩
  | @step A B _ hcov ih =>
    intro ι F hF hzero
    have hzeroA : ∀ x : M.car, A x → (∀ i : ι, F i x) → x = M.zero :=
      fun x hxA hFx => hzero x (hcov.2.2.1.1 x hxA) hFx
    rcases ih F hF hzeroA with ⟨L₁, hL₁⟩
    let K : M.car → Prop := fun x => B x ∧ ∀ i ∈ L₁, F i x
    have hKsub : IsSubmod M K := by
      refine ⟨⟨hcov.2.1.zero_mem, fun i _ => (hF i).zero_mem⟩, ?_, ?_, ?_⟩
      · intro x y hx hy
        exact ⟨hcov.2.1.add_mem hx.1 hy.1, fun i hi => (hF i).add_mem (hx.2 i hi) (hy.2 i hi)⟩
      · intro x hx
        exact ⟨hcov.2.1.neg_mem hx.1, fun i hi => (hF i).neg_mem (hx.2 i hi)⟩
      · intro r x hx
        exact ⟨hcov.2.1.smul_mem r hx.1, fun i hi => (hF i).smul_mem r (hx.2 i hi)⟩
    rcases cover_inter_or_le hM hcov hKsub (fun _ hx => hx.1) with hKA | ⟨_, hKcov⟩
    · exact ⟨L₁, fun x hxB hxL => hL₁ x (hKA x ⟨hxB, hxL⟩) hxL⟩
    · have hKA_bot : subEq (interSub K A) (botSub M) := by
        refine ⟨fun x hx => hL₁ x hx.2 hx.1.2, fun x hx => ?_⟩
        rw [hx]
        exact ⟨hKsub.zero_mem, hcov.1.zero_mem⟩
      rcases hKcov.2.2.1.2 with ⟨k, hkK, hnkA⟩
      have hk_ne : k ≠ M.zero := fun hkz => hnkA (hKA_bot.2 k hkz)
      have hnotall : ¬ ∀ i : ι, F i k := fun hall => hk_ne (hzero k hkK.1 hall)
      rcases not_forall_exists_not hnotall with ⟨i₀, hi₀⟩
      refine ⟨i₀ :: L₁, fun x hxB hxL => ?_⟩
      have hxK : K x := ⟨hxB, fun i hi => hxL i (List.mem_cons_of_mem i₀ hi)⟩
      have hxFi₀ : F i₀ x := hxL i₀ (List.mem_cons_self ..)
      let D := interSub K (F i₀)
      have hDsub : IsSubmod M D := interSub_isSubmod hKsub (hF i₀)
      have hle1 : subLe (interSub K A) D := by
        intro y hy
        have hyz : y = M.zero := hKA_bot.1 y hy
        rw [hyz]
        exact hDsub.zero_mem
      have hle2 : subLe D K := fun _ hy => hy.1
      rcases hKcov.2.2.2 D hDsub hle1 hle2 with hDA | hDK
      · exact hKA_bot.1 x (hDA.1 x ⟨hxK, hxFi₀⟩)
      · exfalso
        exact hi₀ (hDK.2 k hkK).2

private theorem hfl_finCogen {R : RawRing} {M : RawMod R} (hM : IsMod M)
    (hfl : HasFiniteLength M) : FinCogen M := by
  intro ι F hF hzero
  rcases hfl_finCogenSub hM hfl F hF (fun x _ hFx => hzero x hFx) with ⟨L, hL⟩
  exact ⟨L, fun x hx => hL x trivial hx⟩

private theorem simple_essential_finCogen {R : RawRing} {M : RawMod R}
    {S : M.car → Prop} (hS : IsSimpleSub M S) (hEss : IsEssential M S) :
    FinCogen M := by
  intro ι F hF hzero
  rcases hS.2.2.1.2 with ⟨s, hsS, hns0⟩
  have hnotall : ¬ ∀ i : ι, F i s := fun hall => hns0 (hzero s hall)
  rcases not_forall_exists_not hnotall with ⟨i₀, hi₀⟩
  refine ⟨[i₀], fun x hxL => ?_⟩
  have hxFi₀ : F i₀ x := hxL i₀ (List.mem_cons_self ..)
  let D := interSub S (F i₀)
  have hDsub : IsSubmod M D := interSub_isSubmod hS.2.1 (hF i₀)
  have hle1 : subLe (botSub M) D := fun y hy => by rw [hy]; exact hDsub.zero_mem
  have hle2 : subLe D S := fun _ hy => hy.1
  rcases hS.2.2.2 D hDsub hle1 hle2 with hDbot | hDS
  · exact hEss.2 (F i₀) (hF i₀) (fun y hyS hyF => hDbot.1 y ⟨hyS, hyF⟩) x hxFi₀
  · exfalso
    exact hi₀ (hDS.2 s hsS).2

private def subAsMod {R : RawRing} {M : RawMod R} {B : M.car → Prop} (hB : IsSubmod M B) :
    RawMod R where
  car := { x : M.car // B x }
  zero := ⟨M.zero, hB.zero_mem⟩
  add x y := ⟨M.add x.1 y.1, hB.add_mem x.2 y.2⟩
  neg x := ⟨M.neg x.1, hB.neg_mem x.2⟩
  smul r x := ⟨M.smul r x.1, hB.smul_mem r x.2⟩

private theorem subAsMod_isMod {R : RawRing} {M : RawMod R} (hM : IsMod M)
    {B : M.car → Prop} (hB : IsSubmod M B) : IsMod (subAsMod hB) where
  add_assoc _ _ _ := Subtype.ext (hM.add_assoc _ _ _)
  zero_add _ := Subtype.ext (hM.zero_add _)
  add_neg _ := Subtype.ext (hM.add_neg _)
  add_comm _ _ := Subtype.ext (hM.add_comm _ _)
  smul_add _ _ _ := Subtype.ext (hM.smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (hM.add_smul _ _ _)
  mul_smul _ _ _ := Subtype.ext (hM.mul_smul _ _ _)
  one_smul _ := Subtype.ext (hM.one_smul _)

private def mapSub {R : RawRing} {M N : RawMod R} (f : M.car → N.car)
    (A : M.car → Prop) : N.car → Prop :=
  fun y => ∃ x : M.car, A x ∧ f x = y

private def preimageSub {R : RawRing} {M N : RawMod R} (f : M.car → N.car)
    (C : N.car → Prop) : M.car → Prop :=
  fun x => C (f x)

private theorem mapSub_isSubmod {R : RawRing} {M N : RawMod R} (hM : IsMod M) (hN : IsMod N)
    {f : M.car → N.car} (hf : IsLinMap M N f) {A : M.car → Prop} (hA : IsSubmod M A) :
    IsSubmod N (mapSub f A) where
  zero_mem := ⟨M.zero, hA.zero_mem, lin_map_zero hM hN hf⟩
  add_mem := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨M.add x y, hA.add_mem hx hy, hf.map_add x y⟩
  neg_mem := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨M.neg x, hA.neg_mem hx, lin_map_neg hM hN hf x⟩
  smul_mem := by
    rintro r _ ⟨x, hx, rfl⟩
    exact ⟨M.smul r x, hA.smul_mem r hx, hf.map_smul r x⟩

private theorem preimageSub_isSubmod {R : RawRing} {M N : RawMod R} (hM : IsMod M) (hN : IsMod N)
    {f : M.car → N.car} (hf : IsLinMap M N f) {C : N.car → Prop} (hC : IsSubmod N C) :
    IsSubmod M (preimageSub f C) where
  zero_mem := by
    change C (f M.zero)
    rw [lin_map_zero hM hN hf]
    exact hC.zero_mem
  add_mem hx hy := by
    change C (f (M.add _ _))
    rw [hf.map_add]
    exact hC.add_mem hx hy
  neg_mem hx := by
    change C (f (M.neg _))
    rw [lin_map_neg hM hN hf]
    exact hC.neg_mem hx
  smul_mem r {_} hx := by
    change C (f (M.smul r _))
    rw [hf.map_smul]
    exact hC.smul_mem r hx

private theorem inj_of_ker_zero {R : RawRing} {M N : RawMod R} (hM : IsMod M) (hN : IsMod N)
    {f : M.car → N.car} (hf : IsLinMap M N f) (hker : ∀ x : M.car, f x = N.zero → x = M.zero)
    {x y : M.car} (h : f x = f y) : x = y := by
  have h0 : f (M.add x (M.neg y)) = N.zero := by
    rw [hf.map_add, lin_map_neg hM hN hf, h, hN.add_neg]
  have h1 := hker _ h0
  have h2 := congrArg (fun z => M.add z y) h1
  rw [hM.add_assoc, mod_neg_add hM, mod_add_zero hM, hM.zero_add] at h2
  exact h2

private theorem hfl_pushforward {R : RawRing} {M N : RawMod R} (hM : IsMod M) (hN : IsMod N)
    {f : M.car → N.car} (hf : IsLinMap M N f) (hker : ∀ x : M.car, f x = N.zero → x = M.zero)
    {A : M.car → Prop} (hA : HasFiniteLengthSub M A) :
    HasFiniteLengthSub N (mapSub f A) := by
  induction hA with
  | bot =>
    have hEq : mapSub f (botSub M) = botSub N := by
      apply subEq_to_eq
      refine ⟨?_, ?_⟩
      · rintro y ⟨x, hx, rfl⟩
        rw [hx, lin_map_zero hM hN hf]
      · intro y hy
        rw [hy]
        exact ⟨M.zero, rfl, lin_map_zero hM hN hf⟩
    rw [hEq]
    exact HasFiniteLengthSub.bot
  | @step A B _ hcov ih =>
    apply HasFiniteLengthSub.step ih
    refine ⟨mapSub_isSubmod hM hN hf hcov.1, mapSub_isSubmod hM hN hf hcov.2.1, ?_, ?_⟩
    · refine ⟨by rintro y ⟨x, hx, rfl⟩; exact ⟨x, hcov.2.2.1.1 x hx, rfl⟩, ?_⟩
      rcases hcov.2.2.1.2 with ⟨b, hbB, hnbA⟩
      refine ⟨f b, ⟨b, hbB, rfl⟩, ?_⟩
      rintro ⟨a, haA, hfa⟩
      have heq : a = b := inj_of_ker_zero hM hN hf hker hfa
      rw [heq] at haA
      exact hnbA haA
    · intro C hC hle1 hle2
      let D := preimageSub f C
      have hD : IsSubmod M D := preimageSub_isSubmod hM hN hf hC
      have hAD : subLe A D := fun a ha => hle1 (f a) ⟨a, ha, rfl⟩
      have hDB : subLe D B := by
        intro x hx
        rcases hle2 (f x) hx with ⟨b, hbB, hfb⟩
        have heq : b = x := inj_of_ker_zero hM hN hf hker hfb
        rw [← heq]
        exact hbB
      rcases hcov.2.2.2 D hD hAD hDB with hDA | hDBeq
      · left
        refine ⟨?_, hle1⟩
        intro y hyC
        rcases hle2 y hyC with ⟨b, _, rfl⟩
        exact ⟨b, hDA.1 b hyC, rfl⟩
      · right
        refine ⟨hle2, ?_⟩
        rintro y ⟨b, hbB, rfl⟩
        exact hDBeq.2 b hbB

private theorem hfl_pullback_inj {R : RawRing} {M N : RawMod R} (hM : IsMod M) (hN : IsMod N)
    {f : M.car → N.car} (hf : IsLinMap M N f) (hker : ∀ x : M.car, f x = N.zero → x = M.zero)
    {C : N.car → Prop} (hC : HasFiniteLengthSub N C) :
    HasFiniteLengthSub M (preimageSub f C) := by
  induction hC with
  | bot =>
    have hEq : preimageSub f (botSub N) = botSub M := by
      apply subEq_to_eq
      refine ⟨fun x hx => hker x hx, fun x hx => ?_⟩
      change f x = N.zero
      rw [hx, lin_map_zero hM hN hf]
    rw [hEq]
    exact HasFiniteLengthSub.bot
  | @step A B _ hcov ih =>
    let pA := preimageSub f A
    let pB := preimageSub f B
    have hpA : IsSubmod M pA := preimageSub_isSubmod hM hN hf hcov.1
    have hpB : IsSubmod M pB := preimageSub_isSubmod hM hN hf hcov.2.1
    have hle : subLe pA pB := fun x hx => hcov.2.2.1.1 (f x) hx
    by_cases hlt : ∃ x : M.car, pB x ∧ ¬ pA x
    · apply HasFiniteLengthSub.step ih
      refine ⟨hpA, hpB, ⟨hle, hlt⟩, ?_⟩
      intro D hD hle1 hle2
      let S := sumSub (mapSub f D) A
      have hS : IsSubmod N S := sumSub_isSubmod hN (mapSub_isSubmod hM hN hf hD) hcov.1
      have hAS : subLe A S := subLe_sum_right hN (mapSub_isSubmod hM hN hf hD)
      have hSB : subLe S B := sum_subLe hcov.2.1
        (by rintro y ⟨x, hxD, rfl⟩; exact hle2 x hxD) hcov.2.2.1.1
      rcases hcov.2.2.2 S hS hAS hSB with hSA | hSBeq
      · left
        refine ⟨fun x hxD => hSA.1 (f x) (subLe_sum_left hN hcov.1 (f x) ⟨x, hxD, rfl⟩), hle1⟩
      · right
        refine ⟨hle2, fun x hxB => ?_⟩
        rcases hSBeq.2 (f x) hxB with ⟨_, a, ⟨d, hdD, rfl⟩, haA, hEq⟩
        have hdiff : A (f (M.add x (M.neg d))) := by
          rw [hf.map_add, lin_map_neg hM hN hf, hEq, hN.add_comm (f d) a,
              hN.add_assoc, hN.add_neg, mod_add_zero hN]
          exact haA
        have h1 := hD.add_mem (hle1 (M.add x (M.neg d)) hdiff) hdD
        rw [hM.add_assoc, mod_neg_add hM, mod_add_zero hM] at h1
        exact h1
    · have hEq : pB = pA := by
        apply subEq_to_eq
        refine ⟨fun x hxB => Classical.byContradiction (fun hnxA => hlt ⟨x, hxB, hnxA⟩), hle⟩
      change HasFiniteLengthSub M pB
      rw [hEq]
      exact ih

private theorem inSpan_lift_sub {R : RawRing} {M : RawMod R} {B : M.car → Prop} (hB : IsSubmod M B)
    {L : List M.car} (hLB : ∀ g ∈ L, B g) :
    ∃ L' : List (subAsMod hB).car,
      ∀ (x : M.car) (hx : B x), InSpan L x → InSpan (M := subAsMod hB) L' ⟨x, hx⟩ := by
  induction L with
  | nil =>
    refine ⟨[], fun x hx hsp => ?_⟩
    cases hsp
    exact InSpan.zero []
  | cons g tl ih =>
    have hgB : B g := hLB g (List.mem_cons_self ..)
    have htlB : ∀ g' ∈ tl, B g' := fun g' hg' => hLB g' (List.mem_cons_of_mem g hg')
    rcases ih htlB with ⟨L', hL'⟩
    refine ⟨⟨g, hgB⟩ :: L', fun x hx hsp => ?_⟩
    cases hsp with
    | zero => exact InSpan.zero _
    | @cons _ _ y r hspy =>
      have hyB : B y := inSpan_mem_submod hB htlB hspy
      exact InSpan.cons (M := subAsMod hB) r (hL' y hyB hspy)

private theorem condC_implies_locallyFinite {R : RawRing} (hR : IsRing R)
    {E : RawMod R} {S : E.car → Prop}
    (hC : SatisfiesConditionC R) (hE : IsMod E) (hS : IsSimpleSub E S) (hEss : IsEssential E S) :
    IsLocallyFinite E := by
  intro A ⟨hA, L, hLA, hLgen⟩
  rcases hS.2.2.1.2 with ⟨s, hsS, hns0⟩
  have hScyc : subEq (cyclicSub s) S := by
    have hcyc : IsSubmod E (cyclicSub s) := cyclicSub_isSubmod hR hE s
    have hle1 : subLe (botSub E) (cyclicSub s) := fun x hx => by rw [hx]; exact hcyc.zero_mem
    have hle2 : subLe (cyclicSub s) S := by rintro x ⟨r, rfl⟩; exact hS.2.1.smul_mem r hsS
    rcases hS.2.2.2 (cyclicSub s) hcyc hle1 hle2 with hbot | hEqS
    · exfalso
      exact hns0 (hbot.1 s ⟨R.one, (hE.one_smul s).symm⟩)
    · exact hEqS
  let B := sumSub S A
  have hB : IsSubmod E B := sumSub_isSubmod hE hS.2.1 hA
  have hSB : subLe S B := subLe_sum_left hE hA
  have hAB : subLe A B := subLe_sum_right hE hS.2.1
  let M := subAsMod hB
  have hM : IsMod M := subAsMod_isMod hE hB
  have hBL : ∀ g ∈ s :: L, B g := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hgl
    · exact hSB g hsS
    · exact hAB g (hLA g hgl)
  have hBgen : ∀ x : E.car, B x → InSpan (s :: L) x := by
    rintro x ⟨u, a, huS, haA, rfl⟩
    rcases hScyc.2 u huS with ⟨r, rfl⟩
    exact InSpan.cons r (hLgen a haA)
  rcases inSpan_lift_sub hB hBL with ⟨L', hL'⟩
  have hFinGenM : FinGen M := ⟨L', fun x => hL' x.1 x.2 (hBgen x.1 x.2)⟩
  let S' : M.car → Prop := preimageSub Subtype.val S
  have hvalLin : IsLinMap M E Subtype.val := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hS'sub : IsSubmod M S' := preimageSub_isSubmod hM hE hvalLin hS.2.1
  have hS'simple : IsSimpleSub M S' := by
    refine ⟨botSub_isSubmod hM, hS'sub, ?_, ?_⟩
    · refine ⟨fun x hx => by rw [hx]; exact hS'sub.zero_mem, ?_⟩
      refine ⟨⟨s, hSB s hsS⟩, hsS, fun h => hns0 (congrArg Subtype.val h)⟩
    · intro C hCsub _ hCS'
      let C' := mapSub (M := M) (N := E) Subtype.val C
      have hC'sub : IsSubmod E C' := mapSub_isSubmod hM hE hvalLin hCsub
      have hle1 : subLe (botSub E) C' := fun x hx => by rw [hx]; exact hC'sub.zero_mem
      have hle2 : subLe C' S := by rintro y ⟨x, hxC, rfl⟩; exact hCS' x hxC
      rcases hS.2.2.2 C' hC'sub hle1 hle2 with hbot | hEqS
      · left
        refine ⟨fun x hxC => Subtype.ext (hbot.1 x.1 ⟨x, hxC, rfl⟩), fun x hx => by rw [hx]; exact hCsub.zero_mem⟩
      · right
        refine ⟨hCS', fun x hxS' => ?_⟩
        rcases hEqS.2 x.1 hxS' with ⟨y, hyC, hyx⟩
        have hEqxy : y = x := Subtype.ext hyx
        rw [← hEqxy]
        exact hyC
  have hS'ess : IsEssential M S' := by
    refine ⟨hS'sub, fun T hT hdisj x hxT => ?_⟩
    let T' := mapSub (M := M) (N := E) Subtype.val T
    have hT'sub : IsSubmod E T' := mapSub_isSubmod hM hE hvalLin hT
    have hdisj' : ∀ y : E.car, S y → T' y → y = E.zero := by
      rintro y hyS ⟨z, hzT, rfl⟩
      exact congrArg Subtype.val (hdisj z hyS hzT)
    exact Subtype.ext (hEss.2 T' hT'sub hdisj' x.1 ⟨x, hxT, rfl⟩)
  have hFinCogenM : FinCogen M := simple_essential_finCogen hS'simple hS'ess
  have hflM : HasFiniteLength M := hC M hM hFinGenM hFinCogenM
  have hflMapB : HasFiniteLengthSub E (mapSub (M := M) (N := E) Subtype.val (topSub M)) :=
    hfl_pushforward hM hE hvalLin (fun _ h => Subtype.ext h) hflM
  have hMapEqB : mapSub (M := M) (N := E) Subtype.val (topSub M) = B := by
    apply subEq_to_eq
    refine ⟨by rintro y ⟨x, _, rfl⟩; exact x.2, fun y hyB => ⟨⟨y, hyB⟩, trivial, rfl⟩⟩
  rw [hMapEqB] at hflMapB
  exact hfl_of_le hE hflMapB hA hAB

private theorem inSpan_map {R : RawRing} {M N : RawMod R} (hM : IsMod M) (hN : IsMod N)
    {f : M.car → N.car} (hf : IsLinMap M N f) {L : List M.car} {x : M.car}
    (hx : InSpan L x) : InSpan (L.map f) (f x) := by
  induction hx with
  | zero =>
    rw [lin_map_zero hM hN hf]
    exact InSpan.zero _
  | @cons g tl y r _ ih =>
    rw [hf.map_add, hf.map_smul]
    exact InSpan.cons r ih

private theorem prodMod_isMod {R : RawRing} {M N : RawMod R} (hM : IsMod M) (hN : IsMod N) :
    IsMod (prodMod M N) where
  add_assoc _ _ _ := Prod.ext (hM.add_assoc _ _ _) (hN.add_assoc _ _ _)
  zero_add _ := Prod.ext (hM.zero_add _) (hN.zero_add _)
  add_neg _ := Prod.ext (hM.add_neg _) (hN.add_neg _)
  add_comm _ _ := Prod.ext (hM.add_comm _ _) (hN.add_comm _ _)
  smul_add _ _ _ := Prod.ext (hM.smul_add _ _ _) (hN.smul_add _ _ _)
  add_smul _ _ _ := Prod.ext (hM.add_smul _ _ _) (hN.add_smul _ _ _)
  mul_smul _ _ _ := Prod.ext (hM.mul_smul _ _ _) (hN.mul_smul _ _ _)
  one_smul _ := Prod.ext (hM.one_smul _) (hN.one_smul _)

private theorem unitModZero_isMod (R : RawRing) : IsMod (unitModZero R) where
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_neg _ := rfl
  add_comm _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

private theorem unitModZero_locallyFinite (R : RawRing) : IsLocallyFinite (unitModZero R) := by
  intro A ⟨hA, _, _, _⟩
  have hEq : A = botSub (unitModZero R) := by
    apply subEq_to_eq
    exact ⟨fun _ _ => rfl, fun _ _ => hA.zero_mem⟩
  rw [hEq]
  exact HasFiniteLengthSub.bot

private def prodSub {R : RawRing} {M N : RawMod R} (A : M.car → Prop) (B : N.car → Prop) :
    (prodMod M N).car → Prop :=
  fun x => A x.1 ∧ B x.2

private theorem prodSub_isSubmod {R : RawRing} {M N : RawMod R}
    {A : M.car → Prop} {B : N.car → Prop} (hA : IsSubmod M A) (hB : IsSubmod N B) :
    IsSubmod (prodMod M N) (prodSub A B) where
  zero_mem := ⟨hA.zero_mem, hB.zero_mem⟩
  add_mem hx hy := ⟨hA.add_mem hx.1 hy.1, hB.add_mem hx.2 hy.2⟩
  neg_mem hx := ⟨hA.neg_mem hx.1, hB.neg_mem hx.2⟩
  smul_mem r {_} hx := ⟨hA.smul_mem r hx.1, hB.smul_mem r hx.2⟩

private theorem prodSub_hfl {R : RawRing} {M N : RawMod R} (hM : IsMod M) (hN : IsMod N)
    {A : M.car → Prop} {B : N.car → Prop}
    (hA : HasFiniteLengthSub M A) (hB : HasFiniteLengthSub N B) :
    HasFiniteLengthSub (prodMod M N) (prodSub A B) := by
  have hA_sub : IsSubmod M A := by
    cases hA with
    | bot => exact botSub_isSubmod hM
    | step _ hcov => exact hcov.2.1
  induction hB with
  | bot =>
    have hinl : IsLinMap M (prodMod M N) (fun x => (x, N.zero)) :=
      ⟨fun _ _ => Prod.ext rfl (hN.zero_add _).symm,
       fun r _ => Prod.ext rfl (mod_smul_zero hN r).symm⟩
    have hpf := hfl_pushforward hM (prodMod_isMod hM hN) hinl (fun _ h => congrArg Prod.fst h) hA
    have hEq : mapSub (M := M) (N := prodMod M N) (fun x => (x, N.zero)) A = prodSub A (botSub N) := by
      apply subEq_to_eq
      refine ⟨by rintro ⟨a, b⟩ ⟨x, hxA, h⟩; cases h; exact ⟨hxA, rfl⟩, ?_⟩
      rintro ⟨a, b⟩ ⟨haA, hb0⟩
      exact ⟨a, haA, Prod.ext rfl hb0.symm⟩
    rw [hEq] at hpf
    exact hpf
  | @step B₁ B₂ _ hcov ih =>
    apply HasFiniteLengthSub.step ih
    refine ⟨prodSub_isSubmod hA_sub hcov.1, prodSub_isSubmod hA_sub hcov.2.1, ?_, ?_⟩
    · refine ⟨fun x hx => ⟨hx.1, hcov.2.2.1.1 x.2 hx.2⟩, ?_⟩
      rcases hcov.2.2.1.2 with ⟨b, hb2, hnb1⟩
      exact ⟨(M.zero, b), ⟨hA_sub.zero_mem, hb2⟩, fun h => hnb1 h.2⟩
    · intro C hC hle1 hle2
      have hsndLin : IsLinMap (prodMod M N) N Prod.snd := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      let C₂ := mapSub (M := prodMod M N) (N := N) Prod.snd C
      have hC₂ : IsSubmod N C₂ := mapSub_isSubmod (prodMod_isMod hM hN) hN hsndLin hC
      have hB₁C₂ : subLe B₁ C₂ := fun b hb => ⟨(M.zero, b), hle1 (M.zero, b) ⟨hA_sub.zero_mem, hb⟩, rfl⟩
      have hC₂B₂ : subLe C₂ B₂ := by rintro b ⟨x, hxC, rfl⟩; exact (hle2 x hxC).2
      rcases hcov.2.2.2 C₂ hC₂ hB₁C₂ hC₂B₂ with hEq1 | hEq2
      · left
        refine ⟨fun x hxC => ⟨(hle2 x hxC).1, hEq1.1 x.2 ⟨x, hxC, rfl⟩⟩, hle1⟩
      · right
        refine ⟨hle2, fun ⟨a, b⟩ ⟨haA, hb2⟩ => ?_⟩
        rcases hEq2.2 b hb2 with ⟨⟨a', b'⟩, hmemC, hb'eq⟩
        have hEqb : b' = b := hb'eq
        rw [hEqb] at hmemC
        have ha'A : A a' := (hle2 (a', b) hmemC).1
        have hdiff : C (M.add a (M.neg a'), N.zero) :=
          hle1 (M.add a (M.neg a'), N.zero) ⟨hA_sub.add_mem haA (hA_sub.neg_mem ha'A), hcov.1.zero_mem⟩
        have hsum := hC.add_mem hdiff hmemC
        have heq1 : M.add (M.add a (M.neg a')) a' = a := by
          rw [hM.add_assoc, mod_neg_add hM, mod_add_zero hM]
        have heq2 : N.add N.zero b = b := hN.zero_add b
        have heqp : (prodMod M N).add (M.add a (M.neg a'), N.zero) (a', b) = (a, b) :=
          Prod.ext heq1 heq2
        rw [heqp] at hsum
        exact hsum

private theorem prodMod_locallyFinite {R : RawRing} {M N : RawMod R}
    (hM : IsMod M) (hN : IsMod N) (hLFm : IsLocallyFinite M) (hLFn : IsLocallyFinite N) :
    IsLocallyFinite (prodMod M N) := by
  intro A ⟨hA, L, hLA, hLgen⟩
  have hMN := prodMod_isMod hM hN
  have hfstLin : IsLinMap (prodMod M N) M Prod.fst := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hsndLin : IsLinMap (prodMod M N) N Prod.snd := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let A₁ := mapSub (M := prodMod M N) (N := M) Prod.fst A
  let A₂ := mapSub (M := prodMod M N) (N := N) Prod.snd A
  have hfg₁ : FinGenSub M A₁ := by
    refine ⟨mapSub_isSubmod hMN hM hfstLin hA, L.map Prod.fst, ?_, ?_⟩
    · intro g hg
      rcases List.mem_map.mp hg with ⟨p, hpL, rfl⟩
      exact ⟨p, hLA p hpL, rfl⟩
    · rintro y ⟨p, hpA, rfl⟩
      exact inSpan_map hMN hM hfstLin (hLgen p hpA)
  have hfg₂ : FinGenSub N A₂ := by
    refine ⟨mapSub_isSubmod hMN hN hsndLin hA, L.map Prod.snd, ?_, ?_⟩
    · intro g hg
      rcases List.mem_map.mp hg with ⟨p, hpL, rfl⟩
      exact ⟨p, hLA p hpL, rfl⟩
    · rintro y ⟨p, hpA, rfl⟩
      exact inSpan_map hMN hN hsndLin (hLgen p hpA)
  have hfl₁ : HasFiniteLengthSub M A₁ := hLFm A₁ hfg₁
  have hfl₂ : HasFiniteLengthSub N A₂ := hLFn A₂ hfg₂
  have hflP : HasFiniteLengthSub (prodMod M N) (prodSub A₁ A₂) := prodSub_hfl hM hN hfl₁ hfl₂
  exact hfl_of_le hMN hflP hA (fun x hxA => ⟨⟨x, hxA, rfl⟩, ⟨x, hxA, rfl⟩⟩)

private theorem prodListMod_isMod_locallyFinite {R : RawRing} (Es : List (RawMod R))
    (hEs : ∀ E ∈ Es, IsMod E ∧ IsLocallyFinite E) :
    IsMod (prodListMod Es) ∧ IsLocallyFinite (prodListMod Es) := by
  induction Es with
  | nil =>
    exact ⟨unitModZero_isMod R, unitModZero_locallyFinite R⟩
  | cons E tl ih =>
    have hE := hEs E (List.mem_cons_self ..)
    have htl := ih (fun E' hE' => hEs E' (List.mem_cons_of_mem E hE'))
    exact ⟨prodMod_isMod hE.1 htl.1, prodMod_locallyFinite hE.1 htl.1 hE.2 htl.2⟩

private theorem proof_part1 : part1_general_theory := by
  intro R hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M hM hfl
    exact ⟨hfl_finGen hR hM hfl, hfl_finCogen hM hfl, hfl_no_desc_chain hM hfl⟩
  · intro M S _ hS hEss
    exact simple_essential_finCogen hS hEss
  · intro hC E S hE hS hEss
    exact condC_implies_locallyFinite hR hC hE hS hEss
  · intro Es hEs M f hM hf hker ⟨L, hLgen⟩
    rcases prodListMod_isMod_locallyFinite Es hEs with ⟨hPmod, hPlf⟩
    let ImF := mapSub f (topSub M)
    have hImFG : FinGenSub (prodListMod Es) ImF := by
      refine ⟨mapSub_isSubmod hM hPmod hf (topSub_isSubmod M), L.map f, ?_, ?_⟩
      · intro g hg
        rcases List.mem_map.mp hg with ⟨x, _, rfl⟩
        exact ⟨x, trivial, rfl⟩
      · rintro y ⟨x, _, rfl⟩
        exact inSpan_map hM hPmod hf (hLgen x)
    have hImFL : HasFiniteLengthSub (prodListMod Es) ImF := hPlf ImF hImFG
    have hPre := hfl_pullback_inj hM hPmod hf hker hImFL
    have hPreEq : preimageSub f ImF = topSub M := by
      apply subEq_to_eq
      exact ⟨fun _ _ => trivial, fun x _ => ⟨x, trivial, rfl⟩⟩
    rw [hPreEq] at hPre
    exact hPre

end Part1

section Part2

private theorem f2Ring_ok : IsRing f2Ring where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

private theorem inSpan_isSubmod {R : RawRing} {M : RawMod R} (hR : IsRing R) (hM : IsMod M)
    (L : List M.car) : IsSubmod M (InSpan L) where
  zero_mem := InSpan.zero L
  add_mem := by
    intro x y hx hy
    induction L generalizing x y with
    | nil =>
      cases hx; cases hy
      rw [hM.zero_add]
      exact InSpan.zero []
    | cons g tl ih =>
      cases hx with
      | zero =>
        rw [hM.zero_add]
        exact hy
      | @cons _ _ x' r hx' =>
        cases hy with
        | zero =>
          rw [mod_add_zero hM]
          exact InSpan.cons r hx'
        | @cons _ _ y' s hy' =>
          have hEq : M.add (M.add (M.smul r g) x') (M.add (M.smul s g) y') =
              M.add (M.smul (R.add r s) g) (M.add x' y') := by
            rw [hM.add_smul, hM.add_assoc, ← hM.add_assoc x', hM.add_comm x' (M.smul s g),
                hM.add_assoc (M.smul s g), ← hM.add_assoc]
          rw [hEq]
          exact InSpan.cons (R.add r s) (ih hx' hy')
  neg_mem := by
    intro x hx
    induction hx with
    | zero =>
      rw [mod_neg_zero hM]
      exact InSpan.zero _
    | @cons g tl y r _ ih =>
      rw [mod_neg_add_distrib hM, ← mod_neg_smul hR hM r g]
      exact InSpan.cons (R.neg r) ih
  smul_mem := by
    intro s x hx
    induction hx with
    | zero =>
      rw [mod_smul_zero hM]
      exact InSpan.zero _
    | @cons g tl y r _ ih =>
      rw [hM.smul_add, ← hM.mul_smul]
      exact InSpan.cons (R.mul s r) ih

private theorem f2_inSpan_hfl {M : RawMod f2Ring} (hM : IsMod M) (L : List M.car) :
    HasFiniteLengthSub M (InSpan L) := by
  induction L with
  | nil =>
    have hEq : InSpan (M := M) [] = botSub M := by
      apply subEq_to_eq
      refine ⟨fun x hx => by cases hx; rfl, fun x hx => by rw [hx]; exact InSpan.zero []⟩
    rw [hEq]
    exact HasFiniteLengthSub.bot
  | cons g tl ih =>
    have htlSub : IsSubmod M (InSpan tl) := inSpan_isSubmod f2Ring_ok hM tl
    have hglSub : IsSubmod M (InSpan (g :: tl)) := inSpan_isSubmod f2Ring_ok hM (g :: tl)
    have hle : subLe (InSpan tl) (InSpan (g :: tl)) := by
      intro x hx
      have h1 : M.add (M.smul false g) x = x := by
        rw [mod_zero_smul f2Ring_ok hM, hM.zero_add]
      rw [← h1]
      exact InSpan.cons false hx
    by_cases hg : InSpan tl g
    · have hEq : InSpan (g :: tl) = InSpan tl := by
        apply subEq_to_eq
        refine ⟨?_, hle⟩
        intro x hx
        cases hx with
        | zero => exact InSpan.zero tl
        | @cons _ _ y r hy => exact htlSub.add_mem (htlSub.smul_mem r hg) hy
      rw [hEq]
      exact ih
    · apply HasFiniteLengthSub.step ih
      refine ⟨htlSub, hglSub, ⟨hle, g, ?_, hg⟩, ?_⟩
      · have h2 : InSpan (g :: tl) (M.add (M.smul true g) M.zero) :=
          InSpan.cons true (InSpan.zero tl)
        rw [hM.one_smul, mod_add_zero hM] at h2
        exact h2
      · intro C hC hle1 hle2
        by_cases hCg : C g
        · right
          refine ⟨hle2, fun x hx => ?_⟩
          cases hx with
          | zero => exact hC.zero_mem
          | @cons _ _ y r hy => exact hC.add_mem (hC.smul_mem r hCg) (hle1 y hy)
        · left
          refine ⟨fun x hxC => ?_, hle1⟩
          cases hle2 x hxC with
          | zero => exact InSpan.zero tl
          | @cons _ _ y r hy =>
            cases r with
            | false =>
              rw [mod_zero_smul f2Ring_ok hM, hM.zero_add]
              exact hy
            | true =>
              exfalso
              apply hCg
              have h1 := hC.add_mem hxC (hC.neg_mem (hle1 y hy))
              rw [hM.one_smul, mod_add_neg_cancel_right hM] at h1
              exact h1

private theorem f2Ring_condC : SatisfiesConditionC f2Ring := by
  intro M hM ⟨L, hL⟩ _
  have hfl := f2_inSpan_hfl hM L
  have hEq : InSpan (M := M) L = topSub M := subEq_to_eq ⟨fun _ _ => trivial, fun x _ => hL x⟩
  rw [hEq] at hfl
  exact hfl

private theorem intRing_ok : IsRing intRing where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

private theorem int_self_finGen : FinGen (selfMod intRing) := by
  refine ⟨[1], fun x => ?_⟩
  have h : x = x * 1 + 0 := by
    rw [Int.mul_one, Int.add_zero]
  rw [h]
  exact InSpan.cons (M := selfMod intRing) x (InSpan.zero [])

private def intListProd : List Nat → Nat
  | [] => 1
  | n :: tl => (n + 1) * intListProd tl

private theorem intListProd_pos (L : List Nat) : 0 < intListProd L := by
  induction L with
  | nil => exact Nat.zero_lt_one
  | cons n tl ih => exact Nat.mul_pos (Nat.succ_pos n) ih

private theorem intListProd_dvd (L : List Nat) (n : Nat) (hn : n ∈ L) :
    ∃ q : Nat, intListProd L = (n + 1) * q := by
  induction L with
  | nil => cases hn
  | cons a tl ih =>
    rcases List.mem_cons.mp hn with rfl | htl
    · exact ⟨intListProd tl, rfl⟩
    · rcases ih htl with ⟨q, hq⟩
      refine ⟨(a + 1) * q, ?_⟩
      dsimp [intListProd]
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm (a + 1) (n + 1), Nat.mul_assoc]

private theorem int_self_not_finCogen : ¬ FinCogen (selfMod intRing) := by
  intro hfc
  let F : Nat → (Int → Prop) := fun n x => ∃ k : Int, x = (Int.ofNat (n + 1)) * k
  have hF : ∀ n : Nat, IsSubmod (selfMod intRing) (F n) := by
    intro n
    refine ⟨⟨0, (Int.mul_zero _).symm⟩, ?_, ?_, ?_⟩
    · rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
      exact ⟨k₁ + k₂, (Int.mul_add _ _ _).symm⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨-k, (Int.mul_neg _ _).symm⟩
    · rintro r _ ⟨k, rfl⟩
      refine ⟨r * k, ?_⟩
      change r * ((Int.ofNat (n + 1)) * k) = (Int.ofNat (n + 1)) * (r * k)
      rw [← Int.mul_assoc, Int.mul_comm r, Int.mul_assoc]
  have hzero : ∀ x : Int, (∀ n : Nat, F n x) → x = 0 := by
    intro x hx
    rcases hx x.natAbs with ⟨k, hk⟩
    have hnat : x.natAbs = (x.natAbs + 1) * k.natAbs := by
      have h1 := congrArg Int.natAbs hk
      rw [Int.natAbs_mul] at h1
      exact h1
    cases hkn : k.natAbs with
    | zero =>
      have hk0 : k = 0 := Int.natAbs_eq_zero.mp hkn
      rw [hk, hk0, Int.mul_zero]
    | succ m =>
      rw [hkn, Nat.mul_succ] at hnat
      have hle : x.natAbs + 1 ≤ (x.natAbs + 1) * m + (x.natAbs + 1) := Nat.le_add_left _ _
      rw [← hnat] at hle
      exact absurd hle (Nat.not_succ_le_self x.natAbs)
  rcases hfc F hF hzero with ⟨L, hL⟩
  let P := intListProd L
  have hPmem : ∀ n ∈ L, F n (Int.ofNat P) := by
    intro n hn
    rcases intListProd_dvd L n hn with ⟨q, hq⟩
    refine ⟨Int.ofNat q, ?_⟩
    change Int.ofNat (intListProd L) = (Int.ofNat (n + 1)) * (Int.ofNat q)
    rw [hq]
    rfl
  have hP0 : Int.ofNat P = 0 := hL (Int.ofNat P) hPmem
  have hPn0 : P = 0 := Int.ofNat.inj hP0
  exact Nat.ne_of_gt (intListProd_pos L) hPn0

private theorem proof_part2 : part2_positive_witnesses :=
  ⟨⟨f2Ring_ok, f2Ring_condC⟩, ⟨intRing_ok, int_self_finGen, int_self_not_finCogen⟩⟩

end Part2

section Part3

private def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => xor (xorRange n p) (p n)

private theorem xorRange_succ (n : Nat) (p : Nat → Bool) :
    xorRange (n + 1) p = xor (xorRange n p) (p n) := rfl

private theorem xorRange_false (n : Nat) (p : Nat → Bool) (h : ∀ i : Nat, i < n → p i = false) :
    xorRange n p = false := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [xorRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]
    rfl

private theorem xorRange_congr (n : Nat) (p q : Nat → Bool) (h : ∀ i : Nat, i < n → p i = q i) :
    xorRange n p = xorRange n q := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [xorRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem xorRange_xor (n : Nat) (p q : Nat → Bool) :
    xorRange n (fun i => xor (p i) (q i)) = xor (xorRange n p) (xorRange n q) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [xorRange]
    rw [ih, Bool.xor_assoc, ← Bool.xor_assoc (xorRange m q),
        Bool.xor_comm (xorRange m q) (p m), Bool.xor_assoc (p m), ← Bool.xor_assoc]

private theorem xorRange_shift (n : Nat) (p : Nat → Bool) :
    xorRange (n + 1) p = xor (p 0) (xorRange n (fun i => p (i + 1))) := by
  induction n with
  | zero =>
    dsimp [xorRange]
    rw [Bool.false_xor, Bool.xor_false]
  | succ m ih =>
    change xor (xorRange (m + 1) p) (p (m + 1)) =
      xor (p 0) (xor (xorRange m (fun i => p (i + 1))) (p (m + 1)))
    rw [ih, Bool.xor_assoc]

private theorem xorRange_rev (k : Nat) (p : Nat → Bool) :
    xorRange (k + 1) (fun i => p (k - i)) = xorRange (k + 1) p := by
  induction k generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [xorRange_shift]
    have h1 : (fun i => p (m + 1 - (i + 1))) = (fun i => p (m - i)) := by
      funext i
      rw [Nat.succ_sub_succ]
    rw [h1, ih p, Nat.sub_zero, Bool.xor_comm]
    rfl

private theorem testBit_mul2 (c k : Nat) :
    (c * 2).testBit k = match k with | 0 => false | m + 1 => c.testBit m := by
  cases k with
  | zero =>
    rw [Nat.testBit_zero]
    simp
  | succ m =>
    rw [Nat.testBit_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]

private theorem testBit_div2 (d k : Nat) :
    (d / 2).testBit k = d.testBit (k + 1) := by
  rw [Nat.testBit_succ]

private theorem clmul_succ (m c : Nat) :
    clmul (m + 1) c =
      if (m + 1) % 2 = 1 then clmul ((m + 1) / 2) (c * 2) ^^^ c else clmul ((m + 1) / 2) (c * 2) := by
  rw [clmul]

private theorem loHiMul_succ (m d : Nat) :
    loHiMul (m + 1) d =
      if (m + 1) % 2 = 1 then loHiMul ((m + 1) / 2) (d / 2) ^^^ d else loHiMul ((m + 1) / 2) (d / 2) := by
  rw [loHiMul]

private theorem testBit_clmul (a : Nat) :
    ∀ (c k : Nat), (clmul a c).testBit k =
      xorRange (k + 1) (fun i => a.testBit i && c.testBit (k - i)) := by
  refine Nat.strongRecOn a ?_
  intro n ih c k
  cases n with
  | zero =>
    rw [clmul]
    rw [Nat.zero_testBit]
    symm
    exact xorRange_false (k + 1) _ (fun _ _ => by rw [Nat.zero_testBit]; rfl)
  | succ m =>
    have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide : 1 < 2)
    have hrec := ih ((m + 1) / 2) hlt (c * 2) k
    have hbit0 : ((m + 1) % 2 = 1) ↔ (m + 1).testBit 0 = true := by
      rw [Nat.testBit_zero]
      simp
    rw [clmul_succ]
    by_cases hodd : (m + 1) % 2 = 1
    · rw [if_pos hodd, Nat.testBit_xor, hrec]
      have hb0 : (m + 1).testBit 0 = true := hbit0.mp hodd
      cases k with
      | zero =>
        dsimp [xorRange]
        rw [testBit_mul2, Bool.and_false, Bool.false_xor, Bool.false_xor, hb0, Bool.true_and, Bool.false_xor]
      | succ k' =>
        rw [xorRange_succ (k' + 1), Nat.sub_self, testBit_mul2, Bool.and_false, Bool.xor_false,
            xorRange_shift (k' + 1), Nat.sub_zero, hb0, Bool.true_and, Bool.xor_comm]
        apply congrArg (xor (c.testBit (k' + 1)))
        apply xorRange_congr (k' + 1)
        intro i hi
        have hsub : k' + 1 - i = (k' - i) + 1 := by omega
        rw [testBit_div2, hsub, testBit_mul2, Nat.succ_sub_succ]
    · rw [if_neg hodd, hrec]
      have hb0 : (m + 1).testBit 0 = false := by
        cases h : (m + 1).testBit 0
        · rfl
        · exact absurd (hbit0.mpr h) hodd
      cases k with
      | zero =>
        dsimp [xorRange]
        rw [testBit_mul2, Bool.and_false, Bool.false_xor, hb0, Bool.false_and, Bool.false_xor]
      | succ k' =>
        rw [xorRange_succ (k' + 1), Nat.sub_self, testBit_mul2, Bool.and_false, Bool.xor_false,
            xorRange_shift (k' + 1), hb0, Bool.false_and, Bool.false_xor]
        apply xorRange_congr (k' + 1)
        intro i hi
        have hsub : k' + 1 - i = (k' - i) + 1 := by omega
        rw [testBit_div2, hsub, testBit_mul2, Nat.succ_sub_succ]

private theorem testBit_loHiMul (N : Nat) :
    ∀ (a d k : Nat), (∀ i : Nat, N ≤ i → a.testBit i = false) →
      (loHiMul a d).testBit k = xorRange N (fun i => a.testBit i && d.testBit (k + i)) := by
  induction N with
  | zero =>
    intro a d k ha
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [ha i (Nat.zero_le i), Nat.zero_testBit]
    rw [ha0]
    rw [loHiMul]; dsimp [xorRange]
    exact Nat.zero_testBit k
  | succ m ih =>
    intro a d k ha
    cases a with
    | zero =>
      rw [loHiMul]
      rw [Nat.zero_testBit]
      symm
      exact xorRange_false (m + 1) _ (fun _ _ => by rw [Nat.zero_testBit]; rfl)
    | succ n =>
      have hdiv : ∀ i : Nat, m ≤ i → ((n + 1) / 2).testBit i = false := by
        intro i hi
        rw [testBit_div2]
        exact ha (i + 1) (Nat.succ_le_succ hi)
      have hrec := ih ((n + 1) / 2) (d / 2) k hdiv
      have hbit0 : ((n + 1) % 2 = 1) ↔ (n + 1).testBit 0 = true := by
        rw [Nat.testBit_zero]
        simp
      rw [loHiMul_succ, xorRange_shift m]
      have hshift : xorRange m (fun i => ((n + 1) / 2).testBit i && (d / 2).testBit (k + i)) =
          xorRange m (fun i => (n + 1).testBit (i + 1) && d.testBit (k + (i + 1))) := by
        apply xorRange_congr m
        intro i _
        rw [testBit_div2, testBit_div2, Nat.add_assoc]
      by_cases hodd : (n + 1) % 2 = 1
      · rw [if_pos hodd, Nat.testBit_xor, hrec, hshift, hbit0.mp hodd, Bool.true_and,
            Bool.xor_comm]; rfl
      · have hb0 : (n + 1).testBit 0 = false := by
          cases h : (n + 1).testBit 0
          · rfl
          · exact absurd (hbit0.mpr h) hodd
        rw [if_neg hodd, hrec, hshift, hb0, Bool.false_and, Bool.false_xor]

private theorem testBit_ge_eq_false (a i : Nat) (h : a ≤ i) : a.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  have hlt : a < 2 ^ a := Nat.lt_two_pow_self
  exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) h)

private theorem clmul_comm (a b : Nat) : clmul a b = clmul b a := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_clmul, testBit_clmul, ← xorRange_rev k (fun i => b.testBit i && a.testBit (k - i))]
  apply xorRange_congr (k + 1)
  intro i hi
  have hle : i ≤ k := Nat.le_of_lt_succ hi
  rw [Nat.sub_sub_self hle, Bool.and_comm]

private theorem clmul_zero_left (c : Nat) : clmul 0 c = 0 := by rw [clmul]

private theorem clmul_one_left (c : Nat) : clmul 1 c = c := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_clmul, xorRange_shift]
  have h1 : (1 : Nat).testBit 0 = true := rfl
  have hrest : xorRange k (fun i => (1 : Nat).testBit (i + 1) && c.testBit (k - (i + 1))) = false := by
    apply xorRange_false k
    intro i _
    have h0 : (1 : Nat).testBit (i + 1) = false := testBit_ge_eq_false 1 (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
    rw [h0]
    rfl
  rw [h1, Nat.sub_zero, Bool.true_and, hrest, Bool.xor_false]

private theorem clmul_one_right (a : Nat) : clmul a 1 = a := by
  rw [clmul_comm, clmul_one_left]

private theorem clmul_xor_right (a c₁ c₂ : Nat) :
    clmul a (c₁ ^^^ c₂) = clmul a c₁ ^^^ clmul a c₂ := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, testBit_clmul, testBit_clmul, testBit_clmul, ← xorRange_xor]
  apply xorRange_congr (k + 1)
  intro i _
  rw [Nat.testBit_xor, Bool.and_xor_distrib_left]

private theorem clmul_xor_left (a₁ a₂ c : Nat) :
    clmul (a₁ ^^^ a₂) c = clmul a₁ c ^^^ clmul a₂ c := by
  rw [clmul_comm, clmul_xor_right, clmul_comm c a₁, clmul_comm c a₂]

private theorem clmul_mul2_right (a c : Nat) : clmul a (c * 2) = clmul a c * 2 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_clmul, testBit_mul2]
  cases k with
  | zero =>
    dsimp [xorRange]
    rw [testBit_mul2, Bool.and_false, Bool.false_xor]
  | succ k' =>
    dsimp only
    rw [testBit_clmul, xorRange_succ (k' + 1), Nat.sub_self, testBit_mul2, Bool.and_false, Bool.xor_false]
    apply xorRange_congr (k' + 1)
    intro i hi
    have hsub : k' + 1 - i = (k' - i) + 1 := by omega
    rw [hsub, testBit_mul2]

private theorem clmul_mul2_left (a c : Nat) : clmul (a * 2) c = clmul a c * 2 := by
  rw [clmul_comm, clmul_mul2_right, clmul_comm]

private theorem clmul_assoc (a : Nat) :
    ∀ (b c : Nat), clmul (clmul a b) c = clmul a (clmul b c) := by
  refine Nat.strongRecOn a ?_
  intro n ih b c
  cases n with
  | zero => rw [clmul_zero_left, clmul_zero_left, clmul_zero_left]
  | succ m =>
    have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide : 1 < 2)
    have hrec := ih ((m + 1) / 2) hlt b c
    rw [clmul_succ, clmul_succ]
    by_cases hodd : (m + 1) % 2 = 1
    · rw [if_pos hodd, if_pos hodd, clmul_xor_left, clmul_mul2_right, clmul_mul2_left, hrec,
          clmul_mul2_right]
    · rw [if_neg hodd, if_neg hodd, clmul_mul2_right, clmul_mul2_left, hrec, clmul_mul2_right]

private theorem loHiMul_zero_left (d : Nat) : loHiMul 0 d = 0 := by rw [loHiMul]

private theorem loHiMul_zero_right (a : Nat) : loHiMul a 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_loHiMul a a 0 k (testBit_ge_eq_false a), Nat.zero_testBit]
  exact xorRange_false a _ (fun _ _ => by rw [Nat.zero_testBit, Bool.and_false])

private theorem loHiMul_one_left (d : Nat) : loHiMul 1 d = d := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_loHiMul 1 1 d k (testBit_ge_eq_false 1)]
  dsimp [xorRange]
  have h1 : (1 : Nat).testBit 0 = true := rfl
  rw [h1, Bool.true_and, Bool.false_xor]

private theorem loHiMul_xor_right (a d₁ d₂ : Nat) :
    loHiMul a (d₁ ^^^ d₂) = loHiMul a d₁ ^^^ loHiMul a d₂ := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, testBit_loHiMul a a (d₁ ^^^ d₂) k (testBit_ge_eq_false a),
      testBit_loHiMul a a d₁ k (testBit_ge_eq_false a),
      testBit_loHiMul a a d₂ k (testBit_ge_eq_false a), ← xorRange_xor]
  apply xorRange_congr a
  intro i _
  rw [Nat.testBit_xor, Bool.and_xor_distrib_left]

private theorem loHiMul_xor_left (a₁ a₂ d : Nat) :
    loHiMul (a₁ ^^^ a₂) d = loHiMul a₁ d ^^^ loHiMul a₂ d := by
  apply Nat.eq_of_testBit_eq
  intro k
  let N := max a₁ a₂
  have hN1 : ∀ i : Nat, N ≤ i → a₁.testBit i = false :=
    fun i hi => testBit_ge_eq_false a₁ i (Nat.le_trans (Nat.le_max_left a₁ a₂) hi)
  have hN2 : ∀ i : Nat, N ≤ i → a₂.testBit i = false :=
    fun i hi => testBit_ge_eq_false a₂ i (Nat.le_trans (Nat.le_max_right a₁ a₂) hi)
  have hNx : ∀ i : Nat, N ≤ i → (a₁ ^^^ a₂).testBit i = false := by
    intro i hi
    rw [Nat.testBit_xor, hN1 i hi, hN2 i hi]
    rfl
  rw [Nat.testBit_xor, testBit_loHiMul N (a₁ ^^^ a₂) d k hNx,
      testBit_loHiMul N a₁ d k hN1, testBit_loHiMul N a₂ d k hN2, ← xorRange_xor]
  apply xorRange_congr N
  intro i _
  rw [Nat.testBit_xor, Bool.and_xor_distrib_right]

private theorem loHiMul_mul2_left (a d : Nat) : loHiMul (a * 2) d = loHiMul a (d / 2) := by
  apply Nat.eq_of_testBit_eq
  intro k
  have ha2 : ∀ i : Nat, a + 1 ≤ i → (a * 2).testBit i = false := by
    intro i hi
    cases i with
    | zero => omega
    | succ i' =>
      rw [testBit_mul2]
      exact testBit_ge_eq_false a i' (Nat.le_of_succ_le_succ hi)
  rw [testBit_loHiMul (a + 1) (a * 2) d k ha2, xorRange_shift a, testBit_mul2, Bool.false_and,
      Bool.false_xor, testBit_loHiMul a a (d / 2) k (testBit_ge_eq_false a)]
  apply xorRange_congr a
  intro i _
  rw [testBit_mul2, testBit_div2, Nat.add_assoc]

private theorem loHiMul_div2_right (a d : Nat) : loHiMul a (d / 2) = loHiMul a d / 2 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_div2, testBit_loHiMul a a (d / 2) k (testBit_ge_eq_false a),
      testBit_loHiMul a a d (k + 1) (testBit_ge_eq_false a)]
  apply xorRange_congr a
  intro i _
  rw [testBit_div2, Nat.add_right_comm]

private theorem loHiMul_clmul (a : Nat) :
    ∀ (b d : Nat), loHiMul (clmul a b) d = loHiMul a (loHiMul b d) := by
  refine Nat.strongRecOn a ?_
  intro n ih b d
  cases n with
  | zero => rw [clmul_zero_left, loHiMul_zero_left, loHiMul_zero_left]
  | succ m =>
    have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide : 1 < 2)
    have hrec := ih ((m + 1) / 2) hlt b (d / 2)
    rw [clmul_succ, loHiMul_succ]
    by_cases hodd : (m + 1) % 2 = 1
    · rw [if_pos hodd, if_pos hodd, loHiMul_xor_left, clmul_mul2_right, loHiMul_mul2_left, hrec,
          loHiMul_div2_right]
    · rw [if_neg hodd, if_neg hodd, clmul_mul2_right, loHiMul_mul2_left, hrec, loHiMul_div2_right]

private theorem expRing_ok : IsRing expRing where
  add_assoc a b c := Prod.ext (Nat.xor_assoc _ _ _) (Nat.xor_assoc _ _ _)
  zero_add a := Prod.ext (Nat.zero_xor _) (Nat.zero_xor _)
  add_neg a := Prod.ext (Nat.xor_self _) (Nat.xor_self _)
  add_comm a b := Prod.ext (Nat.xor_comm _ _) (Nat.xor_comm _ _)
  mul_assoc a b c := by
    dsimp [expRing]
    refine Prod.ext (clmul_assoc a.1 b.1 c.1) ?_
    dsimp only
    rw [loHiMul_clmul, loHiMul_xor_right, loHiMul_xor_right,
        ← loHiMul_clmul c.1 a.1 b.2, clmul_comm c.1 a.1, loHiMul_clmul a.1 c.1 b.2,
        ← loHiMul_clmul c.1 b.1 a.2, clmul_comm c.1 b.1, loHiMul_clmul b.1 c.1 a.2,
        Nat.xor_assoc]
  one_mul a := by
    dsimp [expRing]
    exact Prod.ext (clmul_one_left a.1) (by rw [loHiMul_one_left, loHiMul_zero_right, Nat.xor_zero])
  mul_one a := by
    dsimp [expRing]
    exact Prod.ext (clmul_one_right a.1) (by rw [loHiMul_zero_right, loHiMul_one_left, Nat.zero_xor])
  left_distrib a b c := by
    dsimp [expRing]
    refine Prod.ext (clmul_xor_right a.1 b.1 c.1) ?_
    rw [loHiMul_xor_right, loHiMul_xor_left, Nat.xor_assoc,
        ← Nat.xor_assoc (loHiMul a.1 c.2), Nat.xor_comm (loHiMul a.1 c.2) (loHiMul b.1 a.2),
        Nat.xor_assoc (loHiMul b.1 a.2), ← Nat.xor_assoc]
  right_distrib a b c := by
    dsimp [expRing]
    refine Prod.ext (clmul_xor_left a.1 b.1 c.1) ?_
    rw [loHiMul_xor_left, loHiMul_xor_right, Nat.xor_assoc,
        ← Nat.xor_assoc (loHiMul b.1 c.2), Nat.xor_comm (loHiMul b.1 c.2) (loHiMul c.1 a.2),
        Nat.xor_assoc (loHiMul c.1 a.2), ← Nat.xor_assoc]

private theorem expRing_comm (a b : expRing.car) : expRing.mul a b = expRing.mul b a := by
  dsimp [expRing]
  exact Prod.ext (clmul_comm a.1 b.1) (Nat.xor_comm _ _)

private theorem expRing_finGen : FinGen (selfMod expRing) := by
  refine ⟨[(1, 0)], fun x => ?_⟩
  have h : x = expRing.add (expRing.mul x (1, 0)) (0, 0) := by
    rw [expRing_ok.mul_one, expRing_ok.add_comm, expRing_ok.zero_add]
  rw [h]
  exact InSpan.cons (M := selfMod expRing) x (InSpan.zero [])

private theorem exists_min_setBit (a : Nat) (ha : a ≠ 0) :
    ∃ k : Nat, a.testBit k = true ∧ ∀ i : Nat, i < k → a.testBit i = false := by
  have haux : ∀ (n : Nat), (∃ j : Nat, j < n ∧ a.testBit j = true) →
      ∃ k : Nat, a.testBit k = true ∧ ∀ i : Nat, i < k → a.testBit i = false := by
    intro n
    induction n with
    | zero =>
      rintro ⟨j, hj, _⟩
      exact absurd hj (Nat.not_lt_zero j)
    | succ m ih =>
      rintro ⟨j, hj, hjb⟩
      by_cases hprev : ∃ j' : Nat, j' < m ∧ a.testBit j' = true
      · exact ih hprev
      · have hjm : j = m := by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
          · exact absurd ⟨j, hlt, hjb⟩ hprev
          · rfl
        rw [hjm] at hjb
        refine ⟨m, hjb, fun i hi => ?_⟩
        cases h : a.testBit i
        · rfl
        · exact absurd ⟨i, hi, h⟩ hprev
  have hex : ∃ j : Nat, j < a ∧ a.testBit j = true := by
    apply Classical.byContradiction
    intro hne
    apply ha
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_cases hlt : j < a
    · cases h : a.testBit j
      · rfl
      · exact absurd ⟨j, hlt, h⟩ hne
    · exact testBit_ge_eq_false a j (Nat.le_of_not_lt hlt)
  exact haux a hex

private theorem exists_max_setBit (b : Nat) (hb : b ≠ 0) :
    ∃ k : Nat, b.testBit k = true ∧ ∀ i : Nat, k < i → b.testBit i = false := by
  have haux : ∀ (n : Nat), (∀ i : Nat, n ≤ i → b.testBit i = false) → b ≠ 0 →
      ∃ k : Nat, b.testBit k = true ∧ ∀ i : Nat, k < i → b.testBit i = false := by
    intro n
    induction n with
    | zero =>
      intro h0 hne
      exfalso
      apply hne
      apply Nat.eq_of_testBit_eq
      intro i
      rw [h0 i (Nat.zero_le i), Nat.zero_testBit]
    | succ m ih =>
      intro hm hne
      cases hbm : b.testBit m
      · apply ih _ hne
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · exact hbm
        · exact hm i (Nat.succ_le_of_lt hlt)
      · exact ⟨m, hbm, fun i hi => hm i (Nat.succ_le_of_lt hi)⟩
  exact haux b (testBit_ge_eq_false b) hb

private theorem loHiMul_pow2_right (a k : Nat)
    (hk : a.testBit k = true) (hmin : ∀ i : Nat, i < k → a.testBit i = false) :
    loHiMul a (2 ^ k) = 1 := by
  apply Nat.eq_of_testBit_eq
  intro m
  let N := max a (k + 1)
  have hNa : ∀ i : Nat, N ≤ i → a.testBit i = false :=
    fun i hi => testBit_ge_eq_false a i (Nat.le_trans (Nat.le_max_left _ _) hi)
  rw [testBit_loHiMul N a (2 ^ k) m hNa]
  cases m with
  | zero =>
    have h1 : (1 : Nat).testBit 0 = true := rfl
    rw [h1]
    have hsingle : ∀ (n : Nat), k < n →
        xorRange n (fun i => a.testBit i && (2 ^ k).testBit (0 + i)) = true := by
      intro n
      induction n with
      | zero => intro h; exact absurd h (Nat.not_lt_zero k)
      | succ r ih =>
        intro hkr
        dsimp [xorRange]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkr) with hlt | rfl
        · rw [ih hlt, Nat.zero_add, Nat.testBit_two_pow, decide_eq_false (Nat.ne_of_lt hlt),
              Bool.and_false, Bool.xor_false]
        · have hprev : xorRange k (fun i => a.testBit i && (2 ^ k).testBit (0 + i)) = false := by
            apply xorRange_false k
            intro i hi
            rw [hmin i hi, Bool.false_and]
          rw [hprev, Nat.zero_add, hk, Nat.testBit_two_pow, decide_eq_true rfl, Bool.true_and, Bool.false_xor]
    exact hsingle N (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_max_right _ _))
  | succ m' =>
    have h0 : (1 : Nat).testBit (m' + 1) = false :=
      testBit_ge_eq_false 1 (m' + 1) (Nat.succ_le_succ (Nat.zero_le m'))
    rw [h0]
    apply xorRange_false N
    intro i _
    rw [Nat.testBit_two_pow]
    by_cases heq : k = m' + 1 + i
    · have hik : i < k := by omega
      rw [hmin i hik, Bool.false_and]
    · rw [decide_eq_false heq, Bool.and_false]

private theorem loHiMul_pow2_left (b k : Nat)
    (hk : b.testBit k = true) (hmax : ∀ i : Nat, k < i → b.testBit i = false) :
    loHiMul (2 ^ k) b = 1 := by
  apply Nat.eq_of_testBit_eq
  intro m
  have hN : ∀ i : Nat, k + 1 ≤ i → (2 ^ k).testBit i = false := by
    intro i hi
    rw [Nat.testBit_two_pow]
    exact decide_eq_false (Nat.ne_of_lt (Nat.lt_of_succ_le hi))
  rw [testBit_loHiMul (k + 1) (2 ^ k) b m hN]
  dsimp [xorRange]
  have hprev : xorRange k (fun i => (2 ^ k).testBit i && b.testBit (m + i)) = false := by
    apply xorRange_false k
    intro i hi
    rw [Nat.testBit_two_pow, decide_eq_false (Nat.ne_of_gt hi), Bool.false_and]
  rw [hprev, Bool.false_xor, Nat.testBit_two_pow, decide_eq_true rfl, Bool.true_and]
  cases m with
  | zero =>
    rw [Nat.zero_add, hk]
    rfl
  | succ m' =>
    rw [hmax (m' + 1 + k) (by omega)]
    exact (testBit_ge_eq_false 1 (m' + 1) (Nat.succ_le_succ (Nat.zero_le m'))).symm

private theorem expRing_finCogen : FinCogen (selfMod expRing) := by
  have hM := selfMod_isMod expRing_ok
  let S : (Nat × Nat) → Prop := fun x => x = (0, 0) ∨ x = (0, 1)
  have hSsub : IsSubmod (selfMod expRing) S := by
    refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
    · rintro x y (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro x hx
      exact hx
    · rintro ⟨a, b⟩ x (rfl | rfl)
      · exact Or.inl (mod_smul_zero hM (a, b))
      · change S (clmul a 0, loHiMul a 1 ^^^ loHiMul 0 b)
        have hc0 : clmul a 0 = 0 := by rw [clmul_comm, clmul_zero_left]
        rw [hc0, loHiMul_zero_left, Nat.xor_zero]
        have hl1 : loHiMul a 1 = if a % 2 = 1 then 1 else 0 := by
          apply Nat.eq_of_testBit_eq
          intro m
          cases m with
          | zero =>
            cases a with
            | zero => rw [loHiMul_zero_left]; rfl
            | succ n =>
              have hlo : (loHiMul (n + 1) 1).testBit 0 = (n + 1).testBit 0 := by
                rw [testBit_loHiMul (n + 1) (n + 1) 1 0 (testBit_ge_eq_false (n + 1)), xorRange_shift]
                have hrest : xorRange n (fun i => (n + 1).testBit (i + 1) && (1 : Nat).testBit (0 + (i + 1))) = false := by
                  apply xorRange_false n
                  intro i _
                  rw [Nat.zero_add, testBit_ge_eq_false 1 (i + 1) (Nat.succ_le_succ (Nat.zero_le i)),
                      Bool.and_false]
                have h10 : (1 : Nat).testBit 0 = true := rfl
                rw [hrest, Bool.xor_false, Nat.add_zero, h10, Bool.and_true]
              rw [hlo, Nat.testBit_zero]
              by_cases hodd : (n + 1) % 2 = 1
              · rw [if_pos hodd]
                simp [hodd]
              · rw [if_neg hodd]
                simp [hodd]
          | succ m' =>
            have hlo : (loHiMul a 1).testBit (m' + 1) = false := by
              rw [testBit_loHiMul a a 1 (m' + 1) (testBit_ge_eq_false a)]
              apply xorRange_false a
              intro i _
              rw [testBit_ge_eq_false 1 (m' + 1 + i) (by omega), Bool.and_false]
            rw [hlo]
            by_cases hodd : a % 2 = 1
            · rw [if_pos hodd]
              exact (testBit_ge_eq_false 1 (m' + 1) (Nat.succ_le_succ (Nat.zero_le m'))).symm
            · rw [if_neg hodd]
              exact (Nat.zero_testBit _).symm
        rw [hl1]
        by_cases hodd : a % 2 = 1
        · rw [if_pos hodd]; exact Or.inr rfl
        · rw [if_neg hodd]; exact Or.inl rfl
  have hSsimple : IsSimpleSub (selfMod expRing) S := by
    refine ⟨botSub_isSubmod hM, hSsub, ?_, ?_⟩
    · refine ⟨fun x hx => Or.inl hx, (0, 1), Or.inr rfl, ?_⟩
      intro h; cases h
    · intro C hC hle1 hle2
      by_cases h01 : C (0, 1)
      · right
        refine ⟨hle2, fun x hxS => ?_⟩
        rcases hxS with rfl | rfl
        · exact hC.zero_mem
        · exact h01
      · left
        refine ⟨fun x hxC => ?_, hle1⟩
        rcases hle2 x hxC with rfl | rfl
        · rfl
        · exact absurd hxC h01
  have hSess : IsEssential (selfMod expRing) S := by
    refine ⟨hSsub, fun T hT hdisj ⟨a, b⟩ habT => ?_⟩
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · exact Prod.ext ha hb
      · exfalso
        rcases exists_max_setBit b hb with ⟨k, hk, hmax⟩
        have hmul : expRing.mul (2 ^ k, 0) (a, b) = (0, 1) := by
          rw [ha]
          dsimp [expRing]
          have hc0 : clmul (2 ^ k) 0 = 0 := by rw [clmul_comm, clmul_zero_left]
          rw [hc0, loHiMul_zero_left, Nat.xor_zero, loHiMul_pow2_left b k hk hmax]
        have hmemT : T (0, 1) := by
          rw [← hmul]
          exact hT.smul_mem (2 ^ k, 0) habT
        have h0 := hdisj (0, 1) (Or.inr rfl) hmemT
        cases h0
    · exfalso
      rcases exists_min_setBit a ha with ⟨k, hk, hmin⟩
      have hmul : expRing.mul (0, 2 ^ k) (a, b) = (0, 1) := by
        dsimp [expRing]
        rw [clmul_zero_left, loHiMul_zero_left, Nat.zero_xor, loHiMul_pow2_right a k hk hmin]
      have hmemT : T (0, 1) := by
        rw [← hmul]
        exact hT.smul_mem (0, 2 ^ k) habT
      have h0 := hdisj (0, 1) (Or.inr rfl) hmemT
      cases h0
  intro _ F hF hz; exact simple_essential_finCogen hSsimple hSess F hF hz

private theorem expRing_not_hfl : ¬ HasFiniteLength (selfMod expRing) := by
  intro hfl
  apply hfl_no_desc_chain (selfMod_isMod expRing_ok) hfl
  let I : Nat → ((Nat × Nat) → Prop) := fun k x => ∀ i : Nat, i < k → x.1.testBit i = false
  refine ⟨I, ?_, ?_⟩
  · intro k
    refine ⟨fun i _ => Nat.zero_testBit i, ?_, ?_, ?_⟩
    · intro x y hx hy i hi
      change (x.1 ^^^ y.1).testBit i = false
      rw [Nat.testBit_xor, hx i hi, hy i hi]
      rfl
    · intro x hx
      exact hx
    · intro r x hx i hi
      change (clmul r.1 x.1).testBit i = false
      rw [testBit_clmul]
      apply xorRange_false (i + 1)
      intro j hj
      have hsub : i - j < k := Nat.lt_of_le_of_lt (Nat.sub_le i j) hi
      rw [hx (i - j) hsub, Bool.and_false]
  · intro k
    refine ⟨fun x hx i hi => hx i (Nat.lt_succ_of_lt hi), (2 ^ k, 0), ?_, ?_⟩
    · intro i hi
      change (2 ^ k).testBit i = false
      rw [Nat.testBit_two_pow]
      exact decide_eq_false (Nat.ne_of_gt hi)
    · intro h
      have h1 := h k (Nat.lt_succ_self k)
      change (2 ^ k).testBit k = false at h1
      rw [Nat.testBit_two_pow, decide_eq_true rfl] at h1
      cases h1

private theorem expRing_not_condC : ¬ SatisfiesConditionC expRing := by
  intro hC
  exact expRing_not_hfl (hC (selfMod expRing) (selfMod_isMod expRing_ok) expRing_finGen expRing_finCogen)

private theorem proof_part3 : part3_counterexample :=
  ⟨expRing_ok, expRing_comm, expRing_finGen, expRing_finCogen, expRing_not_hfl, expRing_not_condC⟩

end Part3

end OMA.S_mo_400656

theorem OMA.solution : type_of% @OMA.S_mo_400656.main :=
  ⟨OMA.S_mo_400656.proof_part1, OMA.S_mo_400656.proof_part2, OMA.S_mo_400656.proof_part3⟩
