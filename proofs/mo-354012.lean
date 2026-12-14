import OMAStatements.S_mo_354012

namespace OMA.P_mo_354012

open OMA.S_mo_354012

/-! ## Part 1: Necessity of even dimension over any formally real field -/

private theorem one_ne_zero' {F : Type} [Field F] : (1 : F) ≠ 0 := by
  intro h
  rcases exists_pair_ne F with ⟨x, y, hxy⟩
  apply hxy
  calc x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = 0 := mul_zero x
    _ = y * 0 := (mul_zero y).symm
    _ = y * 1 := by rw [← h]
    _ = y := mul_one y

private theorem add_left_comm' {R : Type} [CommRing R] (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

private theorem mul_left_comm' {R : Type} [CommRing R] (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

private theorem add4_reassoc' {R : Type} [CommRing R] (a b c d : R) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc a b (c + d), add_left_comm' b c d, ← add_assoc a c (b + d)]

private theorem sub_zero' {R : Type} [CommRing R] (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private theorem sub_sub' {R : Type} [CommRing R] (a b c : R) : a - b - c = a - (b + c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, add_comm (-c) (-b), add_assoc]

private theorem sub_sub_cancel' {R : Type} [CommRing R] (a b : R) : a - (a - b) = b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm b (-a), ← add_assoc,
    add_neg_cancel, zero_add]

private theorem add_sub_cancel_left' {R : Type} [CommRing R] (a b : R) : a + b - a = b := by
  calc a + b - a = a + b + -a := sub_eq_add_neg _ _
    _ = a + (b + -a) := add_assoc _ _ _
    _ = a + (-a + b) := by rw [add_comm b (-a)]
    _ = (a + -a) + b := (add_assoc _ _ _).symm
    _ = 0 + b := by rw [add_neg_cancel]
    _ = b := zero_add _

private theorem add_sub_cancel_right' {R : Type} [CommRing R] (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

private theorem zero_div' {F : Type} [Field F] (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem add_div' {F : Type} [Field F] (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem sub_div' {F : Type} [Field F] (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem mul_div_assoc' {F : Type} [Field F] (a b c : F) : a * b / c = a * (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem div_mul_cancel' {F : Type} [Field F] (a : F) {b : F} (hb : b ≠ 0) : a / b * b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_comm b⁻¹ b, mul_inv_cancel₀ hb, mul_one]

private theorem mul_div_cancel_right' {F : Type} [Field F] (a : F) {b : F} (hb : b ≠ 0) :
    a * b / b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hb, mul_one]

private theorem fin_exists_nz_tail {F : Type} [Field F] :
    ∀ {n : Nat} (v : Fin (n + 1) → F),
      (∀ i : Fin (n + 1), i.val ≠ 0 → v i = 0) ∨
      (∃ i : Fin (n + 1), i.val ≠ 0 ∧ v i ≠ 0)
  | 0, _ => Or.inl (fun i hi => absurd (Fin.val_lt_of_le i (Nat.le_refl _)) (by omega))
  | n + 1, v => by
    let v' : Fin (n + 1) → F := fun j => v j.castSucc
    rcases fin_exists_nz_tail v' with h0 | ⟨j, hj0, hjnz⟩
    · by_cases hlast : v (Fin.last (n + 1)) = 0
      · left; intro i hi
        by_cases hli : i = Fin.last (n + 1)
        · subst hli; exact hlast
        · have hlt : i.val < n + 1 := by
            have := i.isLt; have hne : i.val ≠ n + 1 := fun h => hli (Fin.ext h); omega
          have hcast : (⟨i.val, hlt⟩ : Fin (n + 1)).castSucc = i := Fin.ext rfl
          rw [← hcast]
          exact h0 ⟨i.val, hlt⟩ (by simpa using hi)
      · right; exact ⟨Fin.last (n + 1), by simp, hlast⟩
    · right
      exact ⟨j.castSucc, by simpa using hj0, hjnz⟩

private def ins2 {d : Nat} (i₀ : Fin (d + 2)) (_hi₀ : i₀.val ≠ 0) (j : Fin d) : Fin (d + 2) :=
  let a := j.val + 1
  if _h : a < i₀.val then ⟨a, by have := i₀.isLt; omega⟩
  else ⟨a + 1, by have := j.isLt; omega⟩

private theorem ins2_val_lt {d : Nat} (i₀ : Fin (d + 2)) (hi₀ : i₀.val ≠ 0) (j : Fin d)
    (h : j.val + 1 < i₀.val) : (ins2 i₀ hi₀ j).val = j.val + 1 := by
  dsimp [ins2]
  rw [if_pos h]

private theorem ins2_val_ge {d : Nat} (i₀ : Fin (d + 2)) (hi₀ : i₀.val ≠ 0) (j : Fin d)
    (h : ¬(j.val + 1 < i₀.val)) : (ins2 i₀ hi₀ j).val = j.val + 2 := by
  dsimp [ins2]
  rw [if_neg h]

private theorem ins2_ne_zero {d : Nat} (i₀ : Fin (d + 2)) (hi₀ : i₀.val ≠ 0) (j : Fin d) :
    (ins2 i₀ hi₀ j).val ≠ 0 := by
  by_cases h : j.val + 1 < i₀.val
  · rw [ins2_val_lt i₀ hi₀ j h]; omega
  · rw [ins2_val_ge i₀ hi₀ j h]; omega

private theorem ins2_ne_i₀ {d : Nat} (i₀ : Fin (d + 2)) (hi₀ : i₀.val ≠ 0) (j : Fin d) :
    ins2 i₀ hi₀ j ≠ i₀ := by
  intro h
  have hv := congrArg Fin.val h
  by_cases hlt : j.val + 1 < i₀.val
  · rw [ins2_val_lt i₀ hi₀ j hlt] at hv; omega
  · rw [ins2_val_ge i₀ hi₀ j hlt] at hv; omega

private def del2' {d : Nat} (hd : 0 < d) (i₀ : Fin (d + 2)) (x : Fin (d + 2)) : Fin d :=
  if _h0 : x.val = 0 then ⟨0, hd⟩
  else if _hlt : x.val < i₀.val then
    if h1 : x.val - 1 < d then ⟨x.val - 1, h1⟩ else ⟨0, hd⟩
  else
    if h2 : x.val - 2 < d then ⟨x.val - 2, h2⟩ else ⟨0, hd⟩

private theorem del2'_val_lt {d : Nat} (hd : 0 < d) (i₀ : Fin (d + 2)) (x : Fin (d + 2))
    (hx0 : x.val ≠ 0) (hlt : x.val < i₀.val) (h1 : x.val - 1 < d) :
    (del2' hd i₀ x).val = x.val - 1 := by
  dsimp [del2']
  rw [if_neg hx0, if_pos hlt, dif_pos h1]

private theorem del2'_val_ge {d : Nat} (hd : 0 < d) (i₀ : Fin (d + 2)) (x : Fin (d + 2))
    (hx0 : x.val ≠ 0) (hlt : ¬(x.val < i₀.val)) (h2 : x.val - 2 < d) :
    (del2' hd i₀ x).val = x.val - 2 := by
  dsimp [del2']
  rw [if_neg hx0, if_neg hlt, dif_pos h2]

private theorem del2'_ins2 {d : Nat} (hd : 0 < d) (i₀ : Fin (d + 2)) (hi₀ : i₀.val ≠ 0) (j : Fin d) :
    del2' hd i₀ (ins2 i₀ hi₀ j) = j := by
  have hj := j.isLt
  apply Fin.ext
  by_cases h : j.val + 1 < i₀.val
  · have hv := ins2_val_lt i₀ hi₀ j h
    have hx0 : (ins2 i₀ hi₀ j).val ≠ 0 := by omega
    have hlt : (ins2 i₀ hi₀ j).val < i₀.val := by omega
    have h1 : (ins2 i₀ hi₀ j).val - 1 < d := by omega
    rw [del2'_val_lt hd i₀ _ hx0 hlt h1, hv]
    omega
  · have hv := ins2_val_ge i₀ hi₀ j h
    have hx0 : (ins2 i₀ hi₀ j).val ≠ 0 := by omega
    have hlt : ¬((ins2 i₀ hi₀ j).val < i₀.val) := by omega
    have h2 : (ins2 i₀ hi₀ j).val - 2 < d := by omega
    rw [del2'_val_ge hd i₀ _ hx0 hlt h2, hv]
    omega

private theorem ins2_del2' {d : Nat} (hd : 0 < d) (i₀ : Fin (d + 2)) (hi₀ : i₀.val ≠ 0)
    (x : Fin (d + 2)) (hx0 : x.val ≠ 0) (hxi : x ≠ i₀) :
    ins2 i₀ hi₀ (del2' hd i₀ x) = x := by
  have hx := x.isLt
  have hi := i₀.isLt
  have hxne : x.val ≠ i₀.val := fun h => hxi (Fin.ext h)
  apply Fin.ext
  by_cases hlt : x.val < i₀.val
  · have h1 : x.val - 1 < d := by omega
    have hv := del2'_val_lt hd i₀ x hx0 hlt h1
    have hlt' : (del2' hd i₀ x).val + 1 < i₀.val := by omega
    rw [ins2_val_lt i₀ hi₀ _ hlt', hv]
    omega
  · have h2 : x.val - 2 < d := by omega
    have hv := del2'_val_ge hd i₀ x hx0 hlt h2
    have hlt' : ¬((del2' hd i₀ x).val + 1 < i₀.val) := by omega
    rw [ins2_val_ge i₀ hi₀ _ hlt', hv]
    omega

private theorem even_dim_of_complex_str {F : Type} [Field F]
    (hpyth : ∀ a b : F, a * a + b * b = 0 → a = 0 ∧ b = 0) :
    ∀ (d : Nat) (J : (Fin d → F) → (Fin d → F)),
      (∀ u v, J (fun i => u i + v i) = fun i => J u i + J v i) →
      (∀ c v, J (fun i => c * v i) = fun i => c * J v i) →
      (∀ v, J (J v) = fun i => -v i) →
      d % 2 = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro J hadd hsmul hsq
    match d with
    | 0 => rfl
    | 1 =>
      let v₀ : Fin 1 → F := fun _ => 1
      let c : F := J v₀ 0
      have hJv : J v₀ = fun i => c * v₀ i := by
        funext i
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        simp [c, v₀, mul_one]
      have hJJ := hsq v₀
      rw [hJv, hsmul c v₀, hJv] at hJJ
      have h0 := congrFun hJJ 0
      simp only [v₀, mul_one] at h0
      have hsum : c * c + 1 * 1 = 0 := by
        rw [h0, mul_one, neg_add_cancel]
      have h10 := (hpyth c 1 hsum).2
      exact absurd h10 one_ne_zero'
    | d' + 2 =>
      let v₁ : Fin (d' + 2) → F := fun i => if i.val = 0 then 1 else 0
      let v₂ : Fin (d' + 2) → F := J v₁
      rcases fin_exists_nz_tail v₂ with htail0 | ⟨i₀, hi₀_nz, hv₂_i₀⟩
      · exfalso
        have hv₂_eq : v₂ = fun i => v₂ 0 * v₁ i := by
          funext i
          by_cases hi : i.val = 0
          · have hi0 : i = 0 := Fin.ext hi
            subst hi0; simp [v₁, mul_one]
          · simp only [v₁, if_neg hi, mul_zero]
            exact htail0 i hi
        have hJJ := hsq v₁
        change J v₂ = fun i => -v₁ i at hJJ
        rw [hv₂_eq, hsmul (v₂ 0) v₁] at hJJ
        change (fun i => v₂ 0 * v₂ i) = fun i => -v₁ i at hJJ
        rw [hv₂_eq] at hJJ
        have h0 := congrFun hJJ 0
        simp only [v₁, Fin.val_zero, ↓reduceIte, mul_one] at h0
        have hsum : v₂ 0 * v₂ 0 + 1 * 1 = 0 := by rw [h0, mul_one, neg_add_cancel]
        exact one_ne_zero' (hpyth (v₂ 0) 1 hsum).2
      · cases d' with
        | zero => rfl
        | succ d'' =>
          let d := d'' + 1
          have hd : 0 < d := Nat.succ_pos d''
          have hJ_sub : ∀ u v, J (fun i => u i - v i) = fun i => J u i - J v i := by
            intro u v
            have hneg : ∀ w, J (fun i => -w i) = fun i => -J w i := by
              intro w
              have := hsmul (-1) w
              simpa [neg_one_mul] using this
            have hsub : (fun i => u i - v i) = fun i => u i + (-v i) := by
              funext i; exact sub_eq_add_neg _ _
            rw [hsub, hadd, hneg]
            funext i; exact (sub_eq_add_neg _ _).symm
          let β : (Fin (d + 2) → F) → F := fun u => u i₀ / v₂ i₀
          let α : (Fin (d + 2) → F) → F := fun u => u 0 - β u * v₂ 0
          let π : (Fin (d + 2) → F) → (Fin (d + 2) → F) := fun u i =>
            u i - α u * v₁ i - β u * v₂ i
          have hπ_0 : ∀ u, π u 0 = 0 := by
            intro u
            simp only [π, α, β, v₁, Fin.val_zero, ↓reduceIte, mul_one]
            rw [sub_sub', sub_add_cancel, sub_self]
          have hπ_i₀ : ∀ u, π u i₀ = 0 := by
            intro u
            simp only [π, α, β, v₁, if_neg hi₀_nz, mul_zero, sub_zero']
            rw [div_mul_cancel' _ hv₂_i₀, sub_self]
          have hπ_W : ∀ u, u 0 = 0 → u i₀ = 0 → π u = u := by
            intro u hu0 hui
            funext i
            have hβ : β u = 0 := by simp [β, hui, zero_div']
            have hα : α u = 0 := by simp [α, hu0, hβ, zero_mul]
            simp [π, hα, hβ, zero_mul, sub_zero']
          have hπ_J_diff : ∀ u, π (J (fun i => u i - π u i)) = fun _ => 0 := by
            intro u
            have hdiff : (fun i => u i - π u i) = fun i => α u * v₁ i + β u * v₂ i := by
              funext i
              simp only [π]
              rw [sub_sub', sub_sub_cancel']
            rw [hdiff, hadd, hsmul, hsmul]
            change π (fun i => α u * v₂ i + β u * J v₂ i) = fun _ => 0
            have hJv₂ : J v₂ = fun i => -v₁ i := hsq v₁
            rw [hJv₂]
            have hlin : (fun i => α u * v₂ i + β u * -v₁ i) =
                fun i => (-β u) * v₁ i + α u * v₂ i := by
              funext i
              rw [mul_neg, ← neg_mul, add_comm]
            rw [hlin]
            have hβ_lin : β (fun i => (-β u) * v₁ i + α u * v₂ i) = α u := by
              simp only [β, v₁, if_neg hi₀_nz, mul_zero, zero_add]
              rw [mul_div_cancel_right' _ hv₂_i₀]
            have hα_lin : α (fun i => (-β u) * v₁ i + α u * v₂ i) = -β u := by
              simp only [α, hβ_lin, v₁, Fin.val_zero, ↓reduceIte, mul_one, add_sub_cancel_right']
            funext i
            dsimp only [π]
            rw [hβ_lin, hα_lin, add_sub_cancel_left', sub_self]
          let emb : (Fin d → F) → (Fin (d + 2) → F) := fun w i =>
            if _h0 : i.val = 0 then 0
            else if _hi : i = i₀ then 0
            else w (del2' hd i₀ i)
          let proj : (Fin (d + 2) → F) → (Fin d → F) := fun u j =>
            u (ins2 i₀ hi₀_nz j)
          have hemb_0 : ∀ w, emb w 0 = 0 := fun w => by simp [emb]
          have hemb_i₀ : ∀ w, emb w i₀ = 0 := fun w => by simp [emb]
          have hemb_proj : ∀ u, u 0 = 0 → u i₀ = 0 → emb (proj u) = u := by
            intro u hu0 hui
            funext i
            dsimp [emb, proj]
            by_cases h0 : i.val = 0
            · rw [if_pos h0]
              have hi0 : i = 0 := Fin.ext h0
              subst hi0; exact hu0.symm
            · rw [if_neg h0]
              by_cases hi : i = i₀
              · rw [if_pos hi]; subst hi; exact hui.symm
              · rw [if_neg hi, ins2_del2' hd i₀ hi₀_nz i h0 hi]
          let J' : (Fin d → F) → (Fin d → F) := fun w => proj (π (J (emb w)))
          have hJ'_add : ∀ a b, J' (fun j => a j + b j) = fun j => J' a j + J' b j := by
            intro a b
            have hemb_add : emb (fun j => a j + b j) = fun i => emb a i + emb b i := by
              funext i; dsimp [emb]; split <;> [simp; split <;> simp]
            have hπ_add : ∀ x y, π (fun i => x i + y i) = fun i => π x i + π y i := by
              intro x y
              have hβ : β (fun i => x i + y i) = β x + β y := by simp [β, add_div']
              have hα : α (fun i => x i + y i) = α x + α y := by
                simp only [α, hβ, add_mul, sub_eq_add_neg, neg_add_rev]
                rw [add_comm (-(β y * v₂ 0)) (-(β x * v₂ 0))]
                exact add4_reassoc' (x 0) (y 0) (-(β x * v₂ 0)) (-(β y * v₂ 0))
              funext i
              simp only [π, hβ, hα, add_mul, sub_eq_add_neg, neg_add_rev]
              rw [add_comm (-(α y * v₁ i)) (-(α x * v₁ i)),
                add_comm (-(β y * v₂ i)) (-(β x * v₂ i)),
                add4_reassoc' (x i) (y i) (-(α x * v₁ i)) (-(α y * v₁ i))]
              exact add4_reassoc' (x i + -(α x * v₁ i)) (y i + -(α y * v₁ i))
                (-(β x * v₂ i)) (-(β y * v₂ i))
            funext j; dsimp [J', proj]
            rw [hemb_add, hadd, hπ_add]
          have hJ'_smul : ∀ c a, J' (fun j => c * a j) = fun j => c * J' a j := by
            intro c a
            have hemb_smul : emb (fun j => c * a j) = fun i => c * emb a i := by
              funext i; dsimp [emb]; split <;> [simp; split <;> simp]
            have hπ_smul : ∀ c x, π (fun i => c * x i) = fun i => c * π x i := by
              intro c x
              have hβ : β (fun i => c * x i) = c * β x := by simp [β, mul_div_assoc']
              have hα : α (fun i => c * x i) = c * α x := by
                simp only [α, hβ, mul_sub, mul_assoc]
              funext i
              simp only [π, hβ, hα, mul_sub, mul_assoc]
            funext j; dsimp [J', proj]
            rw [hemb_smul, hsmul, hπ_smul]
          have hJ'_sq : ∀ w, J' (J' w) = fun j => -w j := by
            intro w
            dsimp [J']
            rw [hemb_proj _ (hπ_0 _) (hπ_i₀ _)]
            have hsub_id : π (J (emb w)) =
                fun i => J (emb w) i - (J (emb w) i - π (J (emb w)) i) := by
              funext i; exact (sub_sub_cancel' _ _).symm
            rw [hsub_id, hJ_sub]
            have hπ_sub : ∀ x y, π (fun i => x i - y i) = fun i => π x i - π y i := by
              intro x y
              have hβ : β (fun i => x i - y i) = β x - β y := by simp [β, sub_div']
              have hα : α (fun i => x i - y i) = α x - α y := by
                dsimp only [α]
                rw [hβ, sub_mul]
                simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
                rw [add_comm (β y * v₂ 0) (-(β x * v₂ 0)), add_comm (β y * v₂ 0) (-y 0)]
                exact add4_reassoc' (x 0) (-y 0) (-(β x * v₂ 0)) (β y * v₂ 0)
              funext i
              dsimp only [π]
              rw [hβ, hα]
              generalize α x = ax; generalize α y = ay
              generalize β x = bx; generalize β y = by'
              rw [sub_mul, sub_mul]
              simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
              rw [add_comm (ay * v₁ i) (-(ax * v₁ i)), add_comm (by' * v₂ i) (-(bx * v₂ i)),
                add4_reassoc' (x i) (-y i) (-(ax * v₁ i)) (ay * v₁ i),
                add4_reassoc' (x i + -(ax * v₁ i)) (-y i + ay * v₁ i) (-(bx * v₂ i)) (by' * v₂ i)]
              congr 1
              rw [add_comm (by' * v₂ i) (ay * v₁ i + -y i), add_comm (ay * v₁ i) (-y i)]
            have hneg0 : (fun i => -emb w i) 0 = 0 := by simp [hemb_0 w]
            have hnegi₀ : (fun i => -emb w i) i₀ = 0 := by simp [hemb_i₀ w]
            rw [hπ_sub, hπ_J_diff, hsq, hπ_W _ hneg0 hnegi₀]
            funext j
            dsimp [proj, emb]
            rw [if_neg (ins2_ne_zero i₀ hi₀_nz j), if_neg (ins2_ne_i₀ i₀ hi₀_nz j),
              del2'_ins2 hd i₀ hi₀_nz j]
            simp [sub_zero']
          have hd_even := ih d (by omega) J' hJ'_add hJ'_smul hJ'_sq
          change (d + 2) % 2 = 0
          omega

/-! ## Part 2: Dimension parities of classical simple Lie algebras -/

private theorem dimSL_even_iff : ∀ n : Nat, 1 ≤ n → (dimSL n % 2 = 0 ↔ n % 2 = 1) := by
  intro n hn
  simp only [dimSL]
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hk : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rcases hk with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by omega
    have hkk : 1 ≤ k * k := Nat.mul_pos hk1 hk1
    have hnn : 2 * k * (2 * k) = 4 * (k * k) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc 2 2]
    omega
  · have hk : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rcases hk with ⟨k, rfl⟩
    have hnn : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have : 2 * k * (2 * k) = 4 * (k * k) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc 2 2]
      omega
    omega

private theorem dimSO_even_iff : ∀ n : Nat, (dimSO n % 2 = 0 ↔ n % 4 = 0 ∨ n % 4 = 1) := by
  intro n
  simp only [dimSO]
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with r0 | r1 | r2 | r3
  · have hq : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
    rcases hq with ⟨q, rfl⟩
    cases q with
    | zero => simp
    | succ q' =>
      have h4 : 4 * (q' + 1) = 2 * (2 * (q' + 1)) := by omega
      have hprod : 4 * (q' + 1) * (4 * (q' + 1) - 1) = 2 * (2 * (q' + 1) * (4 * (q' + 1) - 1)) := by
        rw [h4, Nat.mul_assoc]
      rw [hprod, Nat.mul_div_cancel_left _ (by omega)]
      have hsub1 : 4 * (q' + 1) - 1 = 4 * q' + 3 := by omega
      have h2q : 2 * (q' + 1) * (4 * q' + 3) = 2 * ((q' + 1) * (4 * q' + 3)) := by
        rw [Nat.mul_assoc]
      rw [hsub1, h2q]
      omega
  · have hq : ∃ q, n = 4 * q + 1 := ⟨n / 4, by omega⟩
    rcases hq with ⟨q, rfl⟩
    have hsub1 : 4 * q + 1 - 1 = 2 * (2 * q) := by omega
    have hprod : (4 * q + 1) * (4 * q + 1 - 1) = 2 * ((4 * q + 1) * (2 * q)) := by
      rw [hsub1, Nat.mul_left_comm (4 * q + 1) 2 (2 * q)]
    rw [hprod, Nat.mul_div_cancel_left _ (by omega)]
    have h2q : (4 * q + 1) * (2 * q) = 2 * ((4 * q + 1) * q) := by
      rw [Nat.mul_left_comm (4 * q + 1) 2 q]
    rw [h2q]
    omega
  · have hq : ∃ q, n = 4 * q + 2 := ⟨n / 4, by omega⟩
    rcases hq with ⟨q, rfl⟩
    have hsub1 : 4 * q + 2 - 1 = 4 * q + 1 := by omega
    have hfac : 4 * q + 2 = 2 * (2 * q + 1) := by omega
    have hprod : (4 * q + 2) * (4 * q + 2 - 1) = 2 * ((2 * q + 1) * (4 * q + 1)) := by
      rw [hsub1, hfac, Nat.mul_assoc]
    rw [hprod, Nat.mul_div_cancel_left _ (by omega)]
    have hodd : (2 * q + 1) * (4 * q + 1) = 2 * (4 * (q * q) + 3 * q) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h8 : 2 * q * (4 * q) = 8 * (q * q) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm q 4 q, ← Nat.mul_assoc 2 4]
      omega
    omega
  · have hq : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
    rcases hq with ⟨q, rfl⟩
    have hsub1 : 4 * q + 3 - 1 = 2 * (2 * q + 1) := by omega
    have hprod : (4 * q + 3) * (4 * q + 3 - 1) = 2 * ((4 * q + 3) * (2 * q + 1)) := by
      rw [hsub1, Nat.mul_left_comm (4 * q + 3) 2 (2 * q + 1)]
    rw [hprod, Nat.mul_div_cancel_left _ (by omega)]
    have hodd : (4 * q + 3) * (2 * q + 1) = 2 * (4 * (q * q) + 5 * q + 1) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h41 : 4 * q * 1 = 4 * q := Nat.mul_one _
      have h31 : 3 * 1 = 3 := Nat.mul_one _
      have h8 : 4 * q * (2 * q) = 8 * (q * q) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm q 2 q, ← Nat.mul_assoc 4 2]
      rw [h41, h31, h8]
      omega
    omega

private theorem dimSp_even_iff : ∀ n : Nat, (dimSp n % 2 = 0 ↔ n % 2 = 0) := by
  intro n
  simp only [dimSp]
  have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hr with h0 | h1
  · have hk : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rcases hk with ⟨k, rfl⟩
    rw [Nat.mul_assoc]
    omega
  · have hk : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rcases hk with ⟨k, rfl⟩
    have hprod : (2 * k + 1) * (2 * (2 * k + 1) + 1) = 2 * (4 * (k * k) + 5 * k + 1) + 1 := by
      have h1' : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by omega
      rw [h1', Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
      have h8 : 2 * k * (4 * k) = 8 * (k * k) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm k 4 k, ← Nat.mul_assoc 2 4]
      omega
    omega

/-! ## Part 3: Nijenhuis integrability iff (+i)-eigenspace is a complex subalgebra -/

private theorem nijenhuis_iff_subalgebra
    {V : Type} (zero : V) (add sub : V → V → V) (neg : V → V) (br : V → V → V) (J : V → V)
    (hadd_zero : ∀ x : V, add x zero = x)
    (hzero_add : ∀ x : V, add zero x = x)
    (hadd_comm : ∀ x y : V, add x y = add y x)
    (hadd_assoc : ∀ x y z : V, add (add x y) z = add x (add y z))
    (hadd_neg : ∀ x : V, add x (neg x) = zero)
    (hsub : ∀ x y : V, sub x y = add x (neg y))
    (hneg_add : ∀ x y : V, neg (add x y) = add (neg x) (neg y))
    (hneg_neg : ∀ x : V, neg (neg x) = x)
    (_hJ_add : ∀ x y : V, J (add x y) = add (J x) (J y))
    (hJ_neg : ∀ x : V, J (neg x) = neg (J x))
    (hJ_sq : ∀ x : V, J (J x) = neg x)
    (_hbr_add_l : ∀ x y z : V, br (add x y) z = add (br x z) (br y z))
    (_hbr_add_r : ∀ x y z : V, br x (add y z) = add (br x y) (br x z))
    (hbr_neg_l : ∀ x y : V, br (neg x) y = neg (br x y))
    (hbr_neg_r : ∀ x y : V, br x (neg y) = neg (br x y)) :
    ∀ x y : V, nijenhuis add sub br J x y = zero ↔
      ∃ z : V, cplxBracket add sub br (x, neg (J x)) (y, neg (J y)) = (z, neg (J z)) := by
  have hsub_eq_zero : ∀ a b : V, sub a b = zero ↔ a = b := by
    intro a b
    constructor
    · intro h
      rw [hsub] at h
      calc a = add a zero := (hadd_zero _).symm
        _ = add a (add (neg b) b) := by rw [hadd_comm (neg b) b, hadd_neg]
        _ = add (add a (neg b)) b := by rw [hadd_assoc]
        _ = add zero b := by rw [h]
        _ = b := hzero_add _
    · intro h; subst h; rw [hsub, hadd_neg]
  intro x y
  have hcplx : cplxBracket add sub br (x, neg (J x)) (y, neg (J y)) =
      (sub (br x y) (br (J x) (J y)), neg (add (br x (J y)) (br (J x) y))) := by
    simp only [cplxBracket]
    rw [hbr_neg_l, hbr_neg_r, hneg_neg, hbr_neg_r, hbr_neg_l, hneg_add]
  rw [hcplx]
  constructor
  · intro hnij
    refine ⟨sub (br x y) (br (J x) (J y)), ?_⟩
    congr 1
    have h1 : add (br (J x) y) (br x (J y)) = add (br x (J y)) (br (J x) y) := hadd_comm _ _
    have hnij' : sub (br (J x) (J y)) (br x y) = J (add (br x (J y)) (br (J x) y)) :=
      (hsub_eq_zero _ _).mp hnij |>.trans (congrArg J h1)
    have hneg_sub : neg (sub (br x y) (br (J x) (J y))) = sub (br (J x) (J y)) (br x y) := by
      rw [hsub, hsub, hneg_add, hneg_neg, hadd_comm]
    calc neg (add (br x (J y)) (br (J x) y))
        = J (J (add (br x (J y)) (br (J x) y))) := (hJ_sq _).symm
      _ = J (sub (br (J x) (J y)) (br x y)) := by rw [← hnij']
      _ = J (neg (sub (br x y) (br (J x) (J y)))) := by rw [hneg_sub]
      _ = neg (J (sub (br x y) (br (J x) (J y)))) := hJ_neg _
  · rintro ⟨z, hz⟩
    have hz1 : sub (br x y) (br (J x) (J y)) = z := congrArg Prod.fst hz
    have hz2 : neg (add (br x (J y)) (br (J x) y)) = neg (J z) := congrArg Prod.snd hz
    have hJz : J z = add (br x (J y)) (br (J x) y) := by
      have := congrArg neg hz2
      rw [hneg_neg, hneg_neg] at this
      exact this.symm
    rw [← hz1] at hJz
    have hneg_sub : sub (br (J x) (J y)) (br x y) = neg (sub (br x y) (br (J x) (J y))) := by
      rw [hsub, hsub, hneg_add, hneg_neg, hadd_comm]
    have hJ2 : J (sub (br (J x) (J y)) (br x y)) = neg (add (br x (J y)) (br (J x) y)) := by
      rw [hneg_sub, hJ_neg, hJz]
    apply (hsub_eq_zero _ _).mpr
    calc sub (br (J x) (J y)) (br x y)
        = neg (neg (sub (br (J x) (J y)) (br x y))) := (hneg_neg _).symm
      _ = neg (J (J (sub (br (J x) (J y)) (br x y)))) := by rw [hJ_sq]
      _ = neg (J (neg (add (br x (J y)) (br (J x) y)))) := by rw [hJ2]
      _ = neg (neg (J (add (br x (J y)) (br (J x) y)))) := by rw [hJ_neg]
      _ = J (add (br x (J y)) (br (J x) y)) := hneg_neg _
      _ = J (add (br (J x) y) (br x (J y))) := by rw [hadd_comm]

/-! ## Part 4: Complex Lie algebras viewed as real Lie algebras have N_J = 0 -/

private theorem cplx_lie_nijenhuis_zero
    {V : Type} (zero : V) (add sub : V → V → V) (neg : V → V) (br : V → V → V)
    (hadd_zero : ∀ x : V, add x zero = x)
    (_hzero_add : ∀ x : V, add zero x = x)
    (hadd_comm : ∀ x y : V, add x y = add y x)
    (hadd_assoc : ∀ x y z : V, add (add x y) z = add x (add y z))
    (hadd_neg : ∀ x : V, add x (neg x) = zero)
    (hsub : ∀ x y : V, sub x y = add x (neg y))
    (hneg_add : ∀ x y : V, neg (add x y) = add (neg x) (neg y))
    (hneg_neg : ∀ x : V, neg (neg x) = x)
    (_hbr_add_l : ∀ x y z : V, br (add x y) z = add (br x z) (br y z))
    (_hbr_add_r : ∀ x y z : V, br x (add y z) = add (br x y) (br x z))
    (hbr_neg_l : ∀ x y : V, br (neg x) y = neg (br x y))
    (hbr_neg_r : ∀ x y : V, br x (neg y) = neg (br x y)) :
    ∀ z w : V × V,
      nijenhuis (fun a b => (add a.1 b.1, add a.2 b.2))
        (fun a b => (sub a.1 b.1, sub a.2 b.2))
        (cplxBracket add sub br) (cplxI neg) z w = (zero, zero) := by
  have add4_comm_mid : ∀ a b c d : V,
      add (add a b) (add c d) = add (add a c) (add b d) := by
    intro a b c d
    calc add (add a b) (add c d)
        = add a (add b (add c d)) := hadd_assoc _ _ _
      _ = add a (add (add b c) d) := by rw [← hadd_assoc b c d]
      _ = add a (add (add c b) d) := by rw [hadd_comm b c]
      _ = add a (add c (add b d)) := by rw [hadd_assoc c b d]
      _ = add (add a c) (add b d) := (hadd_assoc _ _ _).symm
  have add_pair_cancel : ∀ p q : V,
      add (add (add p (neg q)) (add p (neg q)))
          (add (add (neg p) q) (add (neg p) q)) = zero := by
    intro p q
    have h1 : add (add p (neg q)) (add (neg p) q) = zero := by
      calc add (add p (neg q)) (add (neg p) q)
          = add p (add (neg q) (add (neg p) q)) := hadd_assoc _ _ _
        _ = add p (add (neg p) (add (neg q) q)) := by
            rw [← hadd_assoc (neg q) (neg p) q, hadd_comm (neg q) (neg p), hadd_assoc]
        _ = add p (add (neg p) zero) := by rw [hadd_comm (neg q) q, hadd_neg]
        _ = add p (neg p) := by rw [hadd_zero]
        _ = zero := hadd_neg p
    rw [add4_comm_mid, h1, hadd_zero]
  intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [nijenhuis, cplxBracket, cplxI, hbr_neg_l, hbr_neg_r, hneg_neg]
  ext
  · dsimp only
    simp only [hsub, hneg_add, hneg_neg]
    rw [hadd_comm (neg (br x₁ y₁)) (br x₂ y₂), hadd_comm (br x₁ y₁) (neg (br x₂ y₂))]
    exact add_pair_cancel (br x₂ y₂) (br x₁ y₁)
  · dsimp only
    simp only [hsub, hneg_add, hneg_neg]
    have hA : add (add (neg (br x₁ y₂)) (neg (br x₂ y₁))) (add (br x₁ y₂) (br x₂ y₁)) = zero := by
      have := hadd_neg (add (br x₁ y₂) (br x₂ y₁))
      rw [hneg_add, hadd_comm] at this
      exact this
    have hB : add (add (neg (br x₂ y₁)) (neg (br x₁ y₂))) (add (br x₂ y₁) (br x₁ y₂)) = zero := by
      have := hadd_neg (add (br x₂ y₁) (br x₁ y₂))
      rw [hneg_add, hadd_comm] at this
      exact this
    rw [add4_comm_mid, hB, hA, hadd_zero]

/-! ## Part 5: Explicit su(3) and sl_3(R) Lie algebra + Nijenhuis verification -/

private theorem int_cast_ofNat' {R : Type} [CommRing R] (n : Nat) :
    ((Int.ofNat n : Int) : R) = (n : R) :=
  AddCommGroupWithOne.intCast_ofNat n

private theorem int_cast_negSucc' {R : Type} [CommRing R] (n : Nat) :
    ((Int.negSucc n : Int) : R) = -((n + 1 : Nat) : R) :=
  AddCommGroupWithOne.intCast_negSucc n

private theorem int_cast_zero {R : Type} [CommRing R] : ((0 : Int) : R) = 0 := by
  change ((Int.ofNat 0 : Int) : R) = 0
  rw [int_cast_ofNat', Nat.cast_zero]

private theorem int_cast_one {R : Type} [CommRing R] : ((1 : Int) : R) = 1 := by
  change ((Int.ofNat 1 : Int) : R) = 1
  rw [int_cast_ofNat', Nat.cast_one]

private theorem int_cast_neg {R : Type} [CommRing R] (a : Int) : ((-a : Int) : R) = -(a : R) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => simp [int_cast_zero, neg_zero]
    | succ n =>
      change ((Int.negSucc n : Int) : R) = -((Int.ofNat (n + 1) : Int) : R)
      rw [int_cast_negSucc', int_cast_ofNat']
  | negSucc n =>
    change ((Int.ofNat (n + 1) : Int) : R) = -((Int.negSucc n : Int) : R)
    rw [int_cast_ofNat', int_cast_negSucc', neg_neg]

private theorem int_cast_succ {R : Type} [CommRing R] (a : Int) :
    ((a + 1 : Int) : R) = (a : R) + 1 := by
  cases a with
  | ofNat n =>
    change ((Int.ofNat (n + 1) : Int) : R) = ((Int.ofNat n : Int) : R) + 1
    rw [int_cast_ofNat', int_cast_ofNat', Nat.cast_add, Nat.cast_one]
  | negSucc n =>
    cases n with
    | zero =>
      change ((Int.ofNat 0 : Int) : R) = ((Int.negSucc 0 : Int) : R) + 1
      rw [int_cast_ofNat', int_cast_negSucc', Nat.cast_zero, Nat.cast_one, neg_add_cancel]
    | succ n =>
      change ((Int.negSucc n : Int) : R) = ((Int.negSucc (n + 1) : Int) : R) + 1
      rw [int_cast_negSucc', int_cast_negSucc']
      have hcast : ((n + 1 + 1 : Nat) : R) = ((n + 1 : Nat) : R) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hcast, neg_add_rev, add_comm (-1 : R) _, add_assoc, neg_add_cancel, add_zero]

private theorem int_cast_pred {R : Type} [CommRing R] (a : Int) :
    ((a - 1 : Int) : R) = (a : R) - 1 := by
  have h1 := int_cast_succ (R := R) (-a)
  have h2 : (-a + 1 : Int) = -(a - 1) := by omega
  rw [h2, int_cast_neg, int_cast_neg] at h1
  have h3 := congrArg Neg.neg h1
  rw [neg_neg, neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg] at h3
  exact h3

private theorem int_cast_add {R : Type} [CommRing R] (a b : Int) :
    ((a + b : Int) : R) = (a : R) + (b : R) := by
  cases b with
  | ofNat n =>
    induction n generalizing a with
    | zero => simp [int_cast_zero, add_zero]
    | succ n ih =>
      have h1 : a + Int.ofNat (n + 1) = (a + Int.ofNat n) + 1 := by
        rw [show Int.ofNat (n + 1) = Int.ofNat n + 1 from rfl, Int.add_assoc]
      have h2 : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [h1, h2, int_cast_succ, int_cast_succ, ih, add_assoc]
  | negSucc n =>
    induction n generalizing a with
    | zero =>
      have h1 : a + Int.negSucc 0 = a - 1 := rfl
      have h2 : Int.negSucc 0 = (0 : Int) - 1 := rfl
      rw [h1, h2, int_cast_pred, int_cast_pred, int_cast_zero, zero_sub, sub_eq_add_neg]
    | succ n ih =>
      have h1 : a + Int.negSucc (n + 1) = (a + Int.negSucc n) - 1 := by
        rw [show Int.negSucc (n + 1) = Int.negSucc n - 1 from rfl,
          Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]
      have h2 : Int.negSucc (n + 1) = Int.negSucc n - 1 := rfl
      rw [h1, h2, int_cast_pred, int_cast_pred, ih, sub_eq_add_neg, sub_eq_add_neg, add_assoc]

private theorem int_cast_sub {R : Type} [CommRing R] (a b : Int) :
    ((a - b : Int) : R) = (a : R) - (b : R) := by
  rw [Int.sub_eq_add_neg, int_cast_add, int_cast_neg, sub_eq_add_neg]

private theorem int_cast_mul {R : Type} [CommRing R] (a b : Int) :
    ((a * b : Int) : R) = (a : R) * (b : R) := by
  cases b with
  | ofNat n =>
    induction n with
    | zero => simp [int_cast_zero, mul_zero]
    | succ n ih =>
      have h1 : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [h1, Int.mul_add, Int.mul_one, int_cast_add, ih, int_cast_succ, mul_add, mul_one]
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : Int.negSucc 0 = -1 := rfl
      rw [h1, Int.mul_neg, Int.mul_one, int_cast_neg, int_cast_neg, int_cast_one, mul_neg, mul_one]
    | succ n ih =>
      have h1 : Int.negSucc (n + 1) = Int.negSucc n - 1 := rfl
      rw [h1, Int.mul_sub, Int.mul_one, int_cast_sub, ih, int_cast_pred, mul_sub, mul_one]

private theorem finSumR_congr {R : Type} [Add R] (z : R) :
    ∀ {n : Nat} {f g : Fin n → R}, (∀ i, f i = g i) → finSumR z f = finSumR z g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [finSumR]
    rw [finSumR_congr z (fun i => h i.castSucc), h _]

private theorem finSumR_eq_zero {R : Type} [CommRing R] :
    ∀ {n : Nat} {f : Fin n → R}, (∀ i, f i = 0) → finSumR (0 : R) f = 0
  | 0, _, _ => rfl
  | _ + 1, _, h => by
    simp only [finSumR]
    rw [finSumR_eq_zero (fun i => h i.castSucc), h _, add_zero]

private theorem finSumR_add {R : Type} [CommRing R] :
    ∀ {n : Nat} (f g : Fin n → R),
      finSumR (0 : R) (fun i => f i + g i) = finSumR (0 : R) f + finSumR (0 : R) g
  | 0, _, _ => (add_zero 0).symm
  | _ + 1, f, g => by
    simp only [finSumR]
    rw [finSumR_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [add_assoc (finSumR 0 (fun i => f i.castSucc)),
      add_left_comm' (finSumR 0 (fun i => g i.castSucc)) (f (Fin.last _)),
      ← add_assoc (finSumR 0 (fun i => f i.castSucc))]

private theorem finSumR_neg {R : Type} [CommRing R] :
    ∀ {n : Nat} (f : Fin n → R),
      -finSumR (0 : R) f = finSumR (0 : R) (fun i => -f i)
  | 0, _ => neg_zero
  | _ + 1, f => by
    simp only [finSumR, neg_add_rev]
    rw [finSumR_neg (fun i => f i.castSucc), add_comm]

private theorem finSumR_mul_left {R : Type} [CommRing R] :
    ∀ {n : Nat} (c : R) (f : Fin n → R),
      c * finSumR (0 : R) f = finSumR (0 : R) (fun i => c * f i)
  | 0, _, _ => mul_zero _
  | _ + 1, c, f => by
    simp only [finSumR, left_distrib]
    rw [finSumR_mul_left c (fun i => f i.castSucc)]

private theorem finSumR_mul_right {R : Type} [CommRing R] :
    ∀ {n : Nat} (f : Fin n → R) (c : R),
      finSumR (0 : R) f * c = finSumR (0 : R) (fun i => f i * c)
  | 0, _, _ => zero_mul _
  | _ + 1, f, c => by
    simp only [finSumR, right_distrib]
    rw [finSumR_mul_right (fun i => f i.castSucc) c]

private theorem finSumR_swap {R : Type} [CommRing R] :
    ∀ {m n : Nat} (f : Fin m → Fin n → R),
      finSumR (0 : R) (fun i => finSumR (0 : R) (fun j => f i j)) =
      finSumR (0 : R) (fun j => finSumR (0 : R) (fun i => f i j))
  | 0, _, _ => (finSumR_eq_zero (fun _ => rfl)).symm
  | _ + 1, _, f => by
    simp only [finSumR]
    rw [finSumR_swap (fun i j => f i.castSucc j), ← finSumR_add]

private theorem int_cast_finSumR {R : Type} [CommRing R] :
    ∀ {n : Nat} (f : Fin n → Int),
      ((finSumR (0 : Int) f : Int) : R) = finSumR (0 : R) (fun i => (f i : R))
  | 0, _ => int_cast_zero
  | _ + 1, f => by
    simp only [finSumR, int_cast_add]
    rw [int_cast_finSumR (fun i => f i.castSucc)]

private theorem structBracket_antisymm {R : Type} [CommRing R]
    (c : Fin 8 → Fin 8 → Fin 8 → Int)
    (hc : ∀ i j k : Fin 8, c i j k + c j i k = 0)
    (x y : Fin 8 → R) (k : Fin 8) :
    structBracket c x y k + structBracket c y x k = 0 := by
  simp only [structBracket]
  rw [finSumR_swap (fun i j => y i * x j * (c i j k : R)), ← finSumR_add]
  apply finSumR_eq_zero; intro i
  rw [← finSumR_add]
  apply finSumR_eq_zero; intro j
  have hcij : (c i j k : R) + (c j i k : R) = 0 := by
    have h0 := hc i j k
    have : ((c i j k + c j i k : Int) : R) = ((0 : Int) : R) := congrArg Int.cast h0
    rwa [int_cast_add, int_cast_zero] at this
  calc x i * y j * (c i j k : R) + y j * x i * (c j i k : R)
      = (x i * y j) * ((c i j k : R) + (c j i k : R)) := by
          rw [mul_comm (y j) (x i), left_distrib]
    _ = (x i * y j) * 0 := by rw [hcij]
    _ = 0 := mul_zero _

private theorem structBracket_jacobi {R : Type} [CommRing R]
    (c : Fin 8 → Fin 8 → Fin 8 → Int)
    (hc : ∀ i j k l : Fin 8,
      finSumR (0 : Int) (fun m : Fin 8 =>
        c i j m * c m k l + c j k m * c m i l + c k i m * c m j l) = 0)
    (x y z : Fin 8 → R) (l : Fin 8) :
    structBracket c (structBracket c x y) z l +
      structBracket c (structBracket c y z) x l +
      structBracket c (structBracket c z x) y l = 0 := by
  have expand : ∀ u v w : Fin 8 → R,
      structBracket c (structBracket c u v) w l =
      finSumR (0 : R) (fun i => finSumR (0 : R) (fun j => finSumR (0 : R) (fun k =>
        u i * v j * w k * finSumR (0 : R) (fun m => (c i j m : R) * (c m k l : R))))) := by
    intro u v w
    simp only [structBracket]
    have h1 : finSumR (0 : R) (fun m => finSumR (0 : R) (fun k =>
        (finSumR (0 : R) (fun i => finSumR (0 : R) (fun j => u i * v j * (c i j m : R)))) *
          w k * (c m k l : R))) =
        finSumR (0 : R) (fun m => finSumR (0 : R) (fun k =>
          finSumR (0 : R) (fun i => finSumR (0 : R) (fun j =>
            u i * v j * w k * ((c i j m : R) * (c m k l : R)))))) := by
      apply finSumR_congr; intro m
      apply finSumR_congr; intro k
      rw [finSumR_mul_right, finSumR_mul_right]
      apply finSumR_congr; intro i
      rw [finSumR_mul_right, finSumR_mul_right]
      apply finSumR_congr; intro j
      rw [mul_assoc (u i * v j) (c i j m : R) (w k), mul_comm (c i j m : R) (w k),
        ← mul_assoc (u i * v j) (w k) (c i j m : R), mul_assoc (u i * v j * w k)]
    rw [h1]
    have h2 : finSumR (0 : R) (fun m => finSumR (0 : R) (fun k =>
        finSumR (0 : R) (fun i => finSumR (0 : R) (fun j =>
          u i * v j * w k * ((c i j m : R) * (c m k l : R)))))) =
        finSumR (0 : R) (fun k => finSumR (0 : R) (fun i =>
          finSumR (0 : R) (fun j => finSumR (0 : R) (fun m =>
            u i * v j * w k * ((c i j m : R) * (c m k l : R)))))) := by
      rw [finSumR_swap]
      apply finSumR_congr; intro k
      rw [finSumR_swap]
      apply finSumR_congr; intro i
      exact finSumR_swap _
    rw [h2, finSumR_swap]
    apply finSumR_congr; intro i
    rw [finSumR_swap]
    apply finSumR_congr; intro j
    apply finSumR_congr; intro k
    rw [finSumR_mul_left]
  rw [expand x y z, expand y z x, expand z x y]
  have h_yzx :
      finSumR (0 : R) (fun i => finSumR (0 : R) (fun j => finSumR (0 : R) (fun k =>
        y i * z j * x k * finSumR (0 : R) (fun m => (c i j m : R) * (c m k l : R))))) =
      finSumR (0 : R) (fun i => finSumR (0 : R) (fun j => finSumR (0 : R) (fun k =>
        x i * y j * z k * finSumR (0 : R) (fun m => (c j k m : R) * (c m i l : R))))) := by
    have hswap1 : finSumR (0 : R) (fun i => finSumR (0 : R) (fun j => finSumR (0 : R) (fun k =>
        y i * z j * x k * finSumR (0 : R) (fun m => (c i j m : R) * (c m k l : R))))) =
        finSumR (0 : R) (fun i => finSumR (0 : R) (fun k => finSumR (0 : R) (fun j =>
          y i * z j * x k * finSumR (0 : R) (fun m => (c i j m : R) * (c m k l : R))))) := by
      apply finSumR_congr; intro i; exact finSumR_swap _
    rw [hswap1, finSumR_swap]
    apply finSumR_congr; intro i
    apply finSumR_congr; intro j
    apply finSumR_congr; intro k
    rw [mul_comm (y j * z k) (x i), mul_assoc (x i) (y j) (z k)]
  have h_zxy :
      finSumR (0 : R) (fun i => finSumR (0 : R) (fun j => finSumR (0 : R) (fun k =>
        z i * x j * y k * finSumR (0 : R) (fun m => (c i j m : R) * (c m k l : R))))) =
      finSumR (0 : R) (fun i => finSumR (0 : R) (fun j => finSumR (0 : R) (fun k =>
        x i * y j * z k * finSumR (0 : R) (fun m => (c k i m : R) * (c m j l : R))))) := by
    rw [finSumR_swap]
    apply finSumR_congr; intro i
    rw [finSumR_swap]
    apply finSumR_congr; intro j
    apply finSumR_congr; intro k
    rw [mul_assoc (z k) (x i) (y j), mul_comm (z k) (x i * y j)]
  rw [h_yzx, h_zxy, ← finSumR_add, ← finSumR_add]
  apply finSumR_eq_zero; intro i
  rw [← finSumR_add, ← finSumR_add]
  apply finSumR_eq_zero; intro j
  rw [← finSumR_add, ← finSumR_add]
  apply finSumR_eq_zero; intro k
  have hinner :
      finSumR (0 : R) (fun m => (c i j m : R) * (c m k l : R)) +
        finSumR (0 : R) (fun m => (c j k m : R) * (c m i l : R)) +
        finSumR (0 : R) (fun m => (c k i m : R) * (c m j l : R)) = 0 := by
    rw [← finSumR_add, ← finSumR_add]
    have h0 := hc i j k l
    have hcast : finSumR (0 : R) (fun m : Fin 8 =>
        ((c i j m * c m k l + c j k m * c m i l + c k i m * c m j l : Int) : R)) = 0 := by
      rw [← int_cast_finSumR, h0, int_cast_zero]
    have heq : finSumR (0 : R) (fun m =>
        (c i j m : R) * (c m k l : R) + (c j k m : R) * (c m i l : R) + (c k i m : R) * (c m j l : R)) =
        finSumR (0 : R) (fun m : Fin 8 =>
          ((c i j m * c m k l + c j k m * c m i l + c k i m * c m j l : Int) : R)) := by
      apply finSumR_congr; intro m
      simp only [int_cast_add, int_cast_mul]
    rw [heq, hcast]
  calc x i * y j * z k * finSumR (0 : R) (fun m => (c i j m : R) * (c m k l : R)) +
        x i * y j * z k * finSumR (0 : R) (fun m => (c j k m : R) * (c m i l : R)) +
        x i * y j * z k * finSumR (0 : R) (fun m => (c k i m : R) * (c m j l : R))
      = x i * y j * z k * (
          finSumR (0 : R) (fun m => (c i j m : R) * (c m k l : R)) +
          finSumR (0 : R) (fun m => (c j k m : R) * (c m i l : R)) +
          finSumR (0 : R) (fun m => (c k i m : R) * (c m j l : R))) := by
          rw [← left_distrib, ← left_distrib]
    _ = x i * y j * z k * 0 := by rw [hinner]
    _ = 0 := mul_zero _

private def pairJIdx (k : Fin 8) : Fin 8 :=
  match k.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | 6 => 7
  | _ => 6

private def pairJSign (k : Fin 8) : Int :=
  match k.val with
  | 0 => -1
  | 1 => 1
  | 2 => -1
  | 3 => 1
  | 4 => -1
  | 5 => 1
  | 6 => -1
  | _ => 1

private theorem pairJIdx_invol : ∀ a : Fin 8, pairJIdx (pairJIdx a) = a := by decide

private theorem pairJSign_mul : ∀ a : Fin 8, pairJSign a * pairJSign (pairJIdx a) = -1 := by decide

private theorem pairComplexJ_eq {R : Type} [CommRing R] (x : Fin 8 → R) (k : Fin 8) :
    pairComplexJ x k = (pairJSign k : R) * x (pairJIdx k) := by
  match k with
  | ⟨0, _⟩ => simp [pairComplexJ, pairJSign, pairJIdx, int_cast_neg, int_cast_one]
  | ⟨1, _⟩ => simp [pairComplexJ, pairJSign, pairJIdx, int_cast_one]
  | ⟨2, _⟩ => simp [pairComplexJ, pairJSign, pairJIdx, int_cast_neg, int_cast_one]
  | ⟨3, _⟩ => simp [pairComplexJ, pairJSign, pairJIdx, int_cast_one]
  | ⟨4, _⟩ => simp [pairComplexJ, pairJSign, pairJIdx, int_cast_neg, int_cast_one]
  | ⟨5, _⟩ => simp [pairComplexJ, pairJSign, pairJIdx, int_cast_one]
  | ⟨6, _⟩ => simp [pairComplexJ, pairJSign, pairJIdx, int_cast_neg, int_cast_one]
  | ⟨7, _⟩ => simp [pairComplexJ, pairJSign, pairJIdx, int_cast_one]
  | ⟨k + 8, hk⟩ => exact absurd hk (by omega)

private theorem pairComplexJ_sq {R : Type} [CommRing R] (x : Fin 8 → R) (k : Fin 8) :
    pairComplexJ (pairComplexJ x) k = -x k := by
  rw [pairComplexJ_eq, pairComplexJ_eq, ← mul_assoc, ← int_cast_mul, pairJSign_mul,
    int_cast_neg, int_cast_one, neg_one_mul, pairJIdx_invol]

private theorem finSumR8_eq {R : Type} [CommRing R] (f : Fin 8 → R) :
    finSumR (0 : R) f =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [finSumR, zero_add]
  rfl

private theorem finSumR8_pairJIdx {R : Type} [CommRing R] (f : Fin 8 → R) :
    finSumR (0 : R) (fun i : Fin 8 => f (pairJIdx i)) = finSumR (0 : R) f := by
  rw [finSumR8_eq, finSumR8_eq]
  have h0 : pairJIdx 0 = 1 := rfl
  have h1 : pairJIdx 1 = 0 := rfl
  have h2 : pairJIdx 2 = 3 := rfl
  have h3 : pairJIdx 3 = 2 := rfl
  have h4 : pairJIdx 4 = 5 := rfl
  have h5 : pairJIdx 5 = 4 := rfl
  have h6 : pairJIdx 6 = 7 := rfl
  have h7 : pairJIdx 7 = 6 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rw [add_comm (f 1) (f 0)]
  rw [add_assoc (f 0 + f 1) (f 3) (f 2), add_comm (f 3) (f 2), ← add_assoc (f 0 + f 1)]
  rw [add_assoc (f 0 + f 1 + f 2 + f 3) (f 5) (f 4), add_comm (f 5) (f 4), ← add_assoc (f 0 + f 1 + f 2 + f 3)]
  rw [add_assoc (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) (f 7) (f 6), add_comm (f 7) (f 6),
    ← add_assoc (f 0 + f 1 + f 2 + f 3 + f 4 + f 5)]

private def nijConst (c : Fin 8 → Fin 8 → Fin 8 → Int) (i j l : Fin 8) : Int :=
  pairJSign (pairJIdx i) * pairJSign (pairJIdx j) * c (pairJIdx i) (pairJIdx j) l -
  c i j l -
  pairJSign l * pairJSign (pairJIdx i) * c (pairJIdx i) j (pairJIdx l) -
  pairJSign l * pairJSign (pairJIdx j) * c i (pairJIdx j) (pairJIdx l)

private theorem structBracket_nijenhuis {R : Type} [CommRing R]
    (c : Fin 8 → Fin 8 → Fin 8 → Int)
    (hc : ∀ i j l : Fin 8, nijConst c i j l = 0)
    (x y : Fin 8 → R) (l : Fin 8) :
    nijenhuis (fun u v i => u i + v i) (fun u v i => u i - v i)
      (structBracket c) pairComplexJ x y l = 0 := by
  simp only [nijenhuis]
  change (structBracket c (pairComplexJ x) (pairComplexJ y) l - structBracket c x y l) -
    pairComplexJ (fun k => structBracket c (pairComplexJ x) y k + structBracket c x (pairComplexJ y) k) l = 0
  rw [pairComplexJ_eq]
  have h_JJ : structBracket c (pairComplexJ x) (pairComplexJ y) l =
      finSumR (0 : R) (fun i => finSumR (0 : R) (fun j =>
        x i * y j * ((pairJSign (pairJIdx i) * pairJSign (pairJIdx j) *
          c (pairJIdx i) (pairJIdx j) l : Int) : R))) := by
    simp only [structBracket]
    have hswap1 : finSumR (0 : R) (fun i => finSumR (0 : R) (fun j =>
        pairComplexJ x i * pairComplexJ y j * (c i j l : R))) =
        finSumR (0 : R) (fun i => finSumR (0 : R) (fun j =>
          pairComplexJ x (pairJIdx i) * pairComplexJ y (pairJIdx j) * (c (pairJIdx i) (pairJIdx j) l : R))) := by
      rw [← finSumR8_pairJIdx (fun i => finSumR (0 : R) (fun j =>
        pairComplexJ x i * pairComplexJ y j * (c i j l : R)))]
      apply finSumR_congr; intro i
      exact (finSumR8_pairJIdx (fun j =>
        pairComplexJ x (pairJIdx i) * pairComplexJ y j * (c (pairJIdx i) j l : R))).symm
    rw [hswap1]
    apply finSumR_congr; intro i
    apply finSumR_congr; intro j
    rw [pairComplexJ_eq x (pairJIdx i), pairComplexJ_eq y (pairJIdx j),
      pairJIdx_invol i, pairJIdx_invol j]
    simp only [int_cast_mul]
    rw [mul_comm (pairJSign (pairJIdx i) : R) (x i),
      mul_comm (pairJSign (pairJIdx j) : R) (y j),
      mul_assoc (x i) (pairJSign (pairJIdx i) : R) (y j * (pairJSign (pairJIdx j) : R)),
      mul_left_comm' (pairJSign (pairJIdx i) : R) (y j) (pairJSign (pairJIdx j) : R),
      ← mul_assoc (x i) (y j),
      mul_assoc (x i * y j) ((pairJSign (pairJIdx i) : R) * (pairJSign (pairJIdx j) : R))
        (c (pairJIdx i) (pairJIdx j) l : R)]
  have h_Jx_y : structBracket c (pairComplexJ x) y (pairJIdx l) =
      finSumR (0 : R) (fun i => finSumR (0 : R) (fun j =>
        x i * y j * ((pairJSign (pairJIdx i) * c (pairJIdx i) j (pairJIdx l) : Int) : R))) := by
    simp only [structBracket]
    rw [← finSumR8_pairJIdx (fun i => finSumR (0 : R) (fun j =>
      pairComplexJ x i * y j * (c i j (pairJIdx l) : R)))]
    apply finSumR_congr; intro i
    apply finSumR_congr; intro j
    rw [pairComplexJ_eq x (pairJIdx i), pairJIdx_invol i]
    simp only [int_cast_mul]
    rw [mul_comm (pairJSign (pairJIdx i) : R) (x i),
      mul_assoc (x i) (pairJSign (pairJIdx i) : R) (y j),
      mul_comm (pairJSign (pairJIdx i) : R) (y j),
      ← mul_assoc (x i) (y j),
      mul_assoc (x i * y j)]
  have h_x_Jy : structBracket c x (pairComplexJ y) (pairJIdx l) =
      finSumR (0 : R) (fun i => finSumR (0 : R) (fun j =>
        x i * y j * ((pairJSign (pairJIdx j) * c i (pairJIdx j) (pairJIdx l) : Int) : R))) := by
    simp only [structBracket]
    apply finSumR_congr; intro i
    rw [← finSumR8_pairJIdx (fun j => x i * pairComplexJ y j * (c i j (pairJIdx l) : R))]
    apply finSumR_congr; intro j
    rw [pairComplexJ_eq y (pairJIdx j), pairJIdx_invol j]
    simp only [int_cast_mul]
    rw [mul_comm (pairJSign (pairJIdx j) : R) (y j),
      ← mul_assoc (x i) (y j),
      mul_assoc (x i * y j)]
  have h_xy : structBracket c x y l =
      finSumR (0 : R) (fun i => finSumR (0 : R) (fun j => x i * y j * (c i j l : R))) := rfl
  rw [h_JJ, h_xy, h_Jx_y, h_x_Jy]
  simp only [sub_eq_add_neg, left_distrib, neg_add_rev, finSumR_neg, finSumR_mul_left]
  rw [← finSumR_add, ← finSumR_add, ← finSumR_add]
  apply finSumR_eq_zero; intro i
  rw [← finSumR_add, ← finSumR_add, ← finSumR_add]
  apply finSumR_eq_zero; intro j
  have h0 := hc i j l
  have hcast : ((nijConst c i j l : Int) : R) = ((0 : Int) : R) := congrArg Int.cast h0
  simp only [nijConst, int_cast_sub, int_cast_mul, int_cast_zero] at hcast
  simp only [int_cast_mul]
  have hcomm :
      x i * y j * ((pairJSign (pairJIdx i) : R) * (pairJSign (pairJIdx j) : R) * (c (pairJIdx i) (pairJIdx j) l : R)) +
        -(x i * y j * (c i j l : R)) +
        (-((pairJSign l : R) * (x i * y j * ((pairJSign (pairJIdx j) : R) * (c i (pairJIdx j) (pairJIdx l) : R)))) +
        -((pairJSign l : R) * (x i * y j * ((pairJSign (pairJIdx i) : R) * (c (pairJIdx i) j (pairJIdx l) : R))))) =
      x i * y j * (
        (pairJSign (pairJIdx i) : R) * (pairJSign (pairJIdx j) : R) * (c (pairJIdx i) (pairJIdx j) l : R) +
        -(c i j l : R) +
        -((pairJSign l : R) * (pairJSign (pairJIdx i) : R) * (c (pairJIdx i) j (pairJIdx l) : R)) +
        -((pairJSign l : R) * (pairJSign (pairJIdx j) : R) * (c i (pairJIdx j) (pairJIdx l) : R))) := by
    rw [mul_left_comm' (pairJSign l : R) (x i * y j),
      mul_left_comm' (pairJSign l : R) (x i * y j),
      ← mul_assoc (pairJSign l : R), ← mul_assoc (pairJSign l : R),
      ← mul_neg (x i * y j), ← mul_neg (x i * y j), ← mul_neg (x i * y j),
      ← left_distrib, ← left_distrib, ← left_distrib]
    congr 1
    rw [← add_assoc, add_assoc _ (-((pairJSign l : R) * (pairJSign (pairJIdx j) : R) * (c i (pairJIdx j) (pairJIdx l) : R))),
      add_comm (-((pairJSign l : R) * (pairJSign (pairJIdx j) : R) * (c i (pairJIdx j) (pairJIdx l) : R))),
      ← add_assoc]
  rw [hcomm]
  simp only [← sub_eq_add_neg] at hcast ⊢
  rw [hcast, mul_zero]

private theorem su3_antisymm : ∀ i j k : Fin 8, su3Const i j k + su3Const j i k = 0 := by decide

private theorem su3_jacobi : ∀ i j k l : Fin 8,
    finSumR (0 : Int) (fun m : Fin 8 =>
      su3Const i j m * su3Const m k l + su3Const j k m * su3Const m i l + su3Const k i m * su3Const m j l) = 0 := by
  decide

private theorem su3_nij : ∀ i j l : Fin 8, nijConst su3Const i j l = 0 := by decide

private theorem sl3R_antisymm : ∀ i j k : Fin 8, sl3RConst i j k + sl3RConst j i k = 0 := by decide

private theorem sl3R_jacobi : ∀ i j k l : Fin 8,
    finSumR (0 : Int) (fun m : Fin 8 =>
      sl3RConst i j m * sl3RConst m k l + sl3RConst j k m * sl3RConst m i l + sl3RConst k i m * sl3RConst m j l) = 0 := by
  decide

private theorem sl3R_nij : ∀ i j l : Fin 8, nijConst sl3RConst i j l = 0 := by decide

end OMA.P_mo_354012

theorem OMA.solution : type_of% @OMA.S_mo_354012.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ hpyth d J hadd hsmul hsq
    exact OMA.P_mo_354012.even_dim_of_complex_str hpyth d J hadd hsmul hsq
  · exact OMA.P_mo_354012.dimSL_even_iff
  · exact OMA.P_mo_354012.dimSO_even_iff
  · exact OMA.P_mo_354012.dimSp_even_iff
  · intro V zero add sub neg br J h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    exact OMA.P_mo_354012.nijenhuis_iff_subalgebra zero add sub neg br J h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  · intro V zero add sub neg br h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact OMA.P_mo_354012.cplx_lie_nijenhuis_zero zero add sub neg br h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  · intro R _ x y z
    exact ⟨OMA.P_mo_354012.structBracket_antisymm OMA.S_mo_354012.su3Const OMA.P_mo_354012.su3_antisymm x y,
      OMA.P_mo_354012.structBracket_jacobi OMA.S_mo_354012.su3Const OMA.P_mo_354012.su3_jacobi x y z,
      OMA.P_mo_354012.pairComplexJ_sq x,
      OMA.P_mo_354012.structBracket_nijenhuis OMA.S_mo_354012.su3Const OMA.P_mo_354012.su3_nij x y⟩
  · intro R _ x y z
    exact ⟨OMA.P_mo_354012.structBracket_antisymm OMA.S_mo_354012.sl3RConst OMA.P_mo_354012.sl3R_antisymm x y,
      OMA.P_mo_354012.structBracket_jacobi OMA.S_mo_354012.sl3RConst OMA.P_mo_354012.sl3R_jacobi x y z,
      OMA.P_mo_354012.pairComplexJ_sq x,
      OMA.P_mo_354012.structBracket_nijenhuis OMA.S_mo_354012.sl3RConst OMA.P_mo_354012.sl3R_nij x y⟩
