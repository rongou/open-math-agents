import OMAStatements.S_mo_428503

private lemma pow_mem_of_invariant {α : Type*} (f : Equiv.Perm α) (S : Set α)
    (hS : ∀ x ∈ S, f x ∈ S) {x : α} (hx : x ∈ S) (k : ℕ) : (f ^ k) x ∈ S := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hS _ ih

private lemma reach_of_step {α : Type*} (f : Equiv.Perm α) {x y z : α}
    (h1 : ∃ k : ℕ, (f ^ k) x = y) (h2 : ∃ m : ℕ, (f ^ m) y = z) :
    ∃ r : ℕ, (f ^ r) x = z := by
  rcases h1 with ⟨k, rfl⟩
  rcases h2 with ⟨m, rfl⟩
  refine ⟨m + k, ?_⟩
  rw [pow_add, Equiv.Perm.mul_apply]

private lemma reach_interval {n : ℕ} (f : Equiv.Perm (Fin n)) (u v : Fin n)
    (huv : u ≤ v)
    (hstep : ∀ x : Fin n, u ≤ x → x < v → (f x).val = x.val + 1) :
    ∀ w : Fin n, u ≤ w → w ≤ v → ∃ k : ℕ, (f ^ k) u = w := by
  intro w huw hwv
  have hdiff : ∀ d : ℕ, (hd : u.val + d ≤ v.val) →
      ∃ k : ℕ, (f ^ k) u = ⟨u.val + d, lt_of_le_of_lt hd v.isLt⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨0, by ext; simp⟩
    | succ d ih =>
      intro hd
      have hd' : u.val + d ≤ v.val := Nat.le_of_succ_le hd
      rcases ih hd' with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, hk]
      have hlt : (⟨u.val + d, lt_of_le_of_lt hd' v.isLt⟩ : Fin n) < v := by
        change u.val + d < v.val
        omega
      have hle : u ≤ (⟨u.val + d, lt_of_le_of_lt hd' v.isLt⟩ : Fin n) := by
        change u.val ≤ u.val + d
        omega
      have hs := hstep ⟨u.val + d, lt_of_le_of_lt hd' v.isLt⟩ hle hlt
      ext
      simpa [Nat.add_assoc] using hs
  have hle_val : u.val ≤ w.val := huw
  have hdw : u.val + (w.val - u.val) ≤ v.val := by
    have : w.val ≤ v.val := hwv
    omega
  rcases hdiff (w.val - u.val) hdw with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [hk]
  ext
  simp [Nat.add_sub_of_le hle_val]

private lemma finRotate_val_of_lt {n : ℕ} (x : Fin n) (hx : x.val + 1 < n) :
    (finRotate n x).val = x.val + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 1),
      Nat.mod_eq_of_lt hx]

theorem OMA.solution : type_of% @OMA.S_mo_428503.main := by
  intro n a b c d hab hcd hbd
  set f : Equiv.Perm (Fin n) := finRotate n * Equiv.swap a b * Equiv.swap c d
  have hf : ∀ x : Fin n, f x = finRotate n (Equiv.swap a b (Equiv.swap c d x)) := by
    intro x; rfl
  constructor
  · intro hcyc
    by_contra hnot
    let S : Set (Fin n) := {x | a < x ∧ x ≤ b}
    have hS : ∀ x ∈ S, f x ∈ S := by
      intro x hx
      rcases hx with ⟨hax, hxb⟩
      have hxc : x ≠ c := by
        intro heq; subst heq; exact hnot ⟨hax, hxb⟩
      have hxd : x ≠ d := ne_of_lt (lt_of_le_of_lt hxb hbd)
      rw [hf, Equiv.swap_apply_of_ne_of_ne hxc hxd]
      by_cases hxb_eq : x = b
      · rcases hxb_eq with rfl
        rw [Equiv.swap_apply_right]
        have ha1 : a.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hab) x.isLt
        have hval : (finRotate n a).val = a.val + 1 := finRotate_val_of_lt a ha1
        refine ⟨?_, ?_⟩
        · change a.val < (finRotate n a).val; omega
        · change (finRotate n a).val ≤ x.val; have : a.val < x.val := hab; omega
      · have hxa : x ≠ a := ne_of_gt hax
        rw [Equiv.swap_apply_of_ne_of_ne hxa hxb_eq]
        have hxlt : x < b := lt_of_le_of_ne hxb hxb_eq
        have hx1 : x.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hxlt) b.isLt
        have hval : (finRotate n x).val = x.val + 1 := finRotate_val_of_lt x hx1
        refine ⟨?_, ?_⟩
        · change a.val < (finRotate n x).val; have : a.val < x.val := hax; omega
        · change (finRotate n x).val ≤ b.val; have : x.val < b.val := hxlt; omega
    have hbS : b ∈ S := ⟨hab, le_rfl⟩
    rcases hcyc b a with ⟨k, hk⟩
    have haS : a ∈ S := hk ▸ pow_mem_of_invariant f S hS hbS k
    exact lt_irrefl a haS.1
  · rintro ⟨hac, hcb⟩
    -- Helper: every element is reachable from 0 and reaches 0
    -- Since f is a bijection on a finite type, if every y is reachable from 0, then f is transitive!
    have hfrom0 : ∀ y : Fin n, ∃ k : ℕ, (f ^ k) ⟨0, lt_of_le_of_lt (Nat.zero_le _) d.isLt⟩ = y := by
      have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) d.isLt
      let z0 : Fin n := ⟨0, hn⟩
      -- 1. Reach 0..a from z0
      have r_0_a : ∀ w : Fin n, z0 ≤ w → w ≤ a → ∃ k : ℕ, (f ^ k) z0 = w := by
        apply reach_interval f z0 a (Nat.zero_le _)
        intro x _ hxa
        have h1 : x ≠ c := ne_of_lt (lt_trans hxa hac)
        have h2 : x ≠ d := ne_of_lt (lt_trans (lt_trans hxa hab) hbd)
        have h3 : x ≠ a := ne_of_lt hxa
        have h4 : x ≠ b := ne_of_lt (lt_trans hxa hab)
        rw [hf, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
        exact finRotate_val_of_lt x (lt_of_le_of_lt (Nat.succ_le_of_lt hxa) a.isLt)
      -- Step from a to b+1
      have hb1_lt : b.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hbd) d.isLt
      let b1 : Fin n := ⟨b.val + 1, hb1_lt⟩
      have fa : f a = b1 := by
        have h1 : a ≠ c := ne_of_lt hac
        have h2 : a ≠ d := ne_of_lt (lt_trans hab hbd)
        rw [hf, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left]
        ext; exact finRotate_val_of_lt b hb1_lt
      have r_b1 : ∃ k : ℕ, (f ^ k) z0 = b1 :=
        reach_of_step f (r_0_a a (Nat.zero_le _) le_rfl) ⟨1, by simpa using fa⟩
      -- 2. Reach b+1..d from b+1
      have r_b1_d : ∀ w : Fin n, b1 ≤ w → w ≤ d → ∃ k : ℕ, (f ^ k) z0 = w := by
        intro w h1 h2
        refine reach_of_step f r_b1 (reach_interval f b1 d (Nat.succ_le_of_lt hbd) ?_ w h1 h2)
        intro x hbx hxd
        have hx_gt_b : b < x := Nat.lt_of_succ_le hbx
        have hx1 : x ≠ c := ne_of_gt (lt_of_le_of_lt hcb hx_gt_b)
        have hx2 : x ≠ d := ne_of_lt hxd
        have hx3 : x ≠ a := ne_of_gt (lt_trans hab hx_gt_b)
        have hx4 : x ≠ b := ne_of_gt hx_gt_b
        rw [hf, Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx3 hx4]
        exact finRotate_val_of_lt x (lt_of_le_of_lt (Nat.succ_le_of_lt hxd) d.isLt)
      have r_d : ∃ k : ℕ, (f ^ k) z0 = d := r_b1_d d (Nat.succ_le_of_lt hbd) le_rfl
      -- Now split on c = b vs c < b
      have ha1_lt : a.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hab) b.isLt
      let a1 : Fin n := ⟨a.val + 1, ha1_lt⟩
      by_cases hcb_eq : c = b
      · subst hcb_eq
        -- d → a+1
        have fd : f d = a1 := by
          rw [hf, Equiv.swap_apply_right, Equiv.swap_apply_right]
          ext; exact finRotate_val_of_lt a ha1_lt
        have r_a1 : ∃ k : ℕ, (f ^ k) z0 = a1 :=
          reach_of_step f r_d ⟨1, by simpa using fd⟩
        -- a+1..c (= b)
        have r_a1_c : ∀ w : Fin n, a1 ≤ w → w ≤ c → ∃ k : ℕ, (f ^ k) z0 = w := by
          intro w h1 h2
          refine reach_of_step f r_a1 (reach_interval f a1 c (Nat.succ_le_of_lt hab) ?_ w h1 h2)
          intro x hax hxc
          have hx_gt_a : a < x := Nat.lt_of_succ_le hax
          have hx1 : x ≠ c := ne_of_lt hxc
          have hx2 : x ≠ d := ne_of_lt (lt_trans hxc hcd)
          have hx3 : x ≠ a := ne_of_gt hx_gt_a
          rw [hf, Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx3 hx1]
          exact finRotate_val_of_lt x (lt_of_le_of_lt (Nat.succ_le_of_lt hxc) c.isLt)
        have r_c : ∃ k : ℕ, (f ^ k) z0 = c := r_a1_c c (Nat.succ_le_of_lt hab) le_rfl
        -- c → d+1 (if d+1 < n)
        intro y
        by_cases hy1 : y ≤ a
        · exact r_0_a y (Nat.zero_le _) hy1
        · by_cases hy2 : y ≤ c
          · exact r_a1_c y (Nat.succ_le_of_lt (lt_of_not_ge hy1)) hy2
          · by_cases hy3 : y ≤ d
            · exact r_b1_d y (Nat.succ_le_of_lt (lt_of_not_ge hy2)) hy3
            · have hd1_lt : d.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_not_ge hy3)) y.isLt
              let d1 : Fin n := ⟨d.val + 1, hd1_lt⟩
              have fc : f c = d1 := by
                have hda : d ≠ a := ne_of_gt (lt_trans hab hcd)
                have hdc : d ≠ c := ne_of_gt hcd
                rw [hf, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hda hdc]
                ext; exact finRotate_val_of_lt d hd1_lt
              have r_d1 : ∃ k : ℕ, (f ^ k) z0 = d1 :=
                reach_of_step f r_c ⟨1, by simpa using fc⟩
              refine reach_of_step f r_d1 (reach_interval f d1 y (Nat.succ_le_of_lt (lt_of_not_ge hy3)) ?_ y (Nat.succ_le_of_lt (lt_of_not_ge hy3)) le_rfl)
              intro x hdx hxy
              have hx_gt_d : d < x := Nat.lt_of_succ_le hdx
              have hx1 : x ≠ c := ne_of_gt (lt_trans hcd hx_gt_d)
              have hx2 : x ≠ d := ne_of_gt hx_gt_d
              have hx3 : x ≠ a := ne_of_gt (lt_trans (lt_trans hab hcd) hx_gt_d)
              rw [hf, Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx3 hx1]
              exact finRotate_val_of_lt x (lt_of_le_of_lt (Nat.succ_le_of_lt hxy) y.isLt)
      · have hcb_lt : c < b := lt_of_le_of_ne hcb hcb_eq
        have hc1_lt : c.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hcb_lt) b.isLt
        let c1 : Fin n := ⟨c.val + 1, hc1_lt⟩
        -- d → c+1
        have fd : f d = c1 := by
          have hca : c ≠ a := ne_of_gt hac
          have hcb' : c ≠ b := hcb_eq
          rw [hf, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hca hcb']
          ext; exact finRotate_val_of_lt c hc1_lt
        have r_c1 : ∃ k : ℕ, (f ^ k) z0 = c1 :=
          reach_of_step f r_d ⟨1, by simpa using fd⟩
        -- c+1..b
        have r_c1_b : ∀ w : Fin n, c1 ≤ w → w ≤ b → ∃ k : ℕ, (f ^ k) z0 = w := by
          intro w h1 h2
          refine reach_of_step f r_c1 (reach_interval f c1 b (Nat.succ_le_of_lt hcb_lt) ?_ w h1 h2)
          intro x hcx hxb
          have hx_gt_c : c < x := Nat.lt_of_succ_le hcx
          have hx1 : x ≠ c := ne_of_gt hx_gt_c
          have hx2 : x ≠ d := ne_of_lt (lt_trans hxb hbd)
          have hx3 : x ≠ a := ne_of_gt (lt_trans hac hx_gt_c)
          have hx4 : x ≠ b := ne_of_lt hxb
          rw [hf, Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx3 hx4]
          exact finRotate_val_of_lt x (lt_of_le_of_lt (Nat.succ_le_of_lt hxb) b.isLt)
        have r_b : ∃ k : ℕ, (f ^ k) z0 = b := r_c1_b b (Nat.succ_le_of_lt hcb_lt) le_rfl
        -- b → a+1
        have fb : f b = a1 := by
          have hbc : b ≠ c := Ne.symm hcb_eq
          have hbd' : b ≠ d := ne_of_lt hbd
          rw [hf, Equiv.swap_apply_of_ne_of_ne hbc hbd', Equiv.swap_apply_right]
          ext; exact finRotate_val_of_lt a ha1_lt
        have r_a1 : ∃ k : ℕ, (f ^ k) z0 = a1 :=
          reach_of_step f r_b ⟨1, by simpa using fb⟩
        -- a+1..c
        have r_a1_c : ∀ w : Fin n, a1 ≤ w → w ≤ c → ∃ k : ℕ, (f ^ k) z0 = w := by
          intro w h1 h2
          refine reach_of_step f r_a1 (reach_interval f a1 c (Nat.succ_le_of_lt hac) ?_ w h1 h2)
          intro x hax hxc
          have hx_gt_a : a < x := Nat.lt_of_succ_le hax
          have hx1 : x ≠ c := ne_of_lt hxc
          have hx2 : x ≠ d := ne_of_lt (lt_trans hxc hcd)
          have hx3 : x ≠ a := ne_of_gt hx_gt_a
          have hx4 : x ≠ b := ne_of_lt (lt_trans hxc hcb_lt)
          rw [hf, Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx3 hx4]
          exact finRotate_val_of_lt x (lt_of_le_of_lt (Nat.succ_le_of_lt hxc) c.isLt)
        have r_c : ∃ k : ℕ, (f ^ k) z0 = c := r_a1_c c (Nat.succ_le_of_lt hac) le_rfl
        intro y
        by_cases hy1 : y ≤ a
        · exact r_0_a y (Nat.zero_le _) hy1
        · by_cases hy2 : y ≤ c
          · exact r_a1_c y (Nat.succ_le_of_lt (lt_of_not_ge hy1)) hy2
          · by_cases hy3 : y ≤ b
            · exact r_c1_b y (Nat.succ_le_of_lt (lt_of_not_ge hy2)) hy3
            · by_cases hy4 : y ≤ d
              · exact r_b1_d y (Nat.succ_le_of_lt (lt_of_not_ge hy3)) hy4
              · have hd1_lt : d.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_not_ge hy4)) y.isLt
                let d1 : Fin n := ⟨d.val + 1, hd1_lt⟩
                have fc : f c = d1 := by
                  have hda : d ≠ a := ne_of_gt (lt_trans hab hbd)
                  have hdb : d ≠ b := ne_of_gt hbd
                  rw [hf, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hda hdb]
                  ext; exact finRotate_val_of_lt d hd1_lt
                have r_d1 : ∃ k : ℕ, (f ^ k) z0 = d1 :=
                  reach_of_step f r_c ⟨1, by simpa using fc⟩
                refine reach_of_step f r_d1 (reach_interval f d1 y (Nat.succ_le_of_lt (lt_of_not_ge hy4)) ?_ y (Nat.succ_le_of_lt (lt_of_not_ge hy4)) le_rfl)
                intro x hdx hxy
                have hx_gt_d : d < x := Nat.lt_of_succ_le hdx
                have hx1 : x ≠ c := ne_of_gt (lt_trans hcd hx_gt_d)
                have hx2 : x ≠ d := ne_of_gt hx_gt_d
                have hx3 : x ≠ a := ne_of_gt (lt_trans (lt_trans hab hbd) hx_gt_d)
                have hx4 : x ≠ b := ne_of_gt (lt_trans hbd hx_gt_d)
                rw [hf, Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx3 hx4]
                exact finRotate_val_of_lt x (lt_of_le_of_lt (Nat.succ_le_of_lt hxy) y.isLt)
    -- Now deduce transitivity from hfrom0 using finite order of f
    intro x y
    rcases hfrom0 x with ⟨kx, hkx⟩
    rcases hfrom0 y with ⟨ky, hky⟩
    have hord : 0 < orderOf f := orderOf_pos f
    -- Pick m such that m * orderOf f + ky ≥ kx
    refine ⟨kx * orderOf f + ky - kx, ?_⟩
    rw [← hkx, ← Equiv.Perm.mul_apply, ← pow_add]
    have hsum : kx * orderOf f + ky - kx + kx = kx * orderOf f + ky := by
      have : kx ≤ kx * orderOf f := Nat.le_mul_of_pos_right kx hord
      omega
    rw [hsum, pow_add, mul_comm kx, pow_mul, pow_orderOf_eq_one, one_pow, one_mul, hky]
