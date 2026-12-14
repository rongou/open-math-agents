import OMAStatements.S_mo_509942

namespace OMA.S_mo_509942

/-! ## Section 1: Basic Group and Abelian Group Helpers -/

private theorem grp_map_one {G H : Grp} (f : GrpHom G H) : f.toFun G.one = H.one := by
  have h := f.map_mul G.one G.one
  rw [G.one_mul] at h
  have h2 := congrArg (H.mul (H.inv (f.toFun G.one))) h
  rw [H.inv_mul, ← H.mul_assoc, H.inv_mul, H.one_mul] at h2
  exact h2.symm

private theorem grp_map_inv {G H : Grp} (f : GrpHom G H) (g : G.Carrier) :
    f.toFun (G.inv g) = H.inv (f.toFun g) := by
  have h := f.map_mul (G.inv g) g
  rw [G.inv_mul, grp_map_one f] at h
  have h2 := congrArg (fun x => H.mul x (H.inv (f.toFun g))) h
  rw [H.one_mul, H.mul_assoc, H.mul_inv, H.mul_one] at h2
  exact h2.symm

private theorem ab_add_neg (A : AbGrp) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.neg_add]

private theorem ab_neg_neg (A : AbGrp) (x : A.Carrier) : A.neg (A.neg x) = x := by
  have h := A.neg_add x
  have h1 := congrArg (A.add (A.neg (A.neg x))) h
  rw [A.add_zero, ← A.add_assoc, A.neg_add, A.zero_add] at h1
  exact h1.symm

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.neg_add A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_neg_add (A : AbGrp) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x,
        A.add_assoc x, A.neg_add, A.add_zero, A.neg_add]
  have h1 := congrArg (A.add (A.neg (A.add x y))) h
  rw [A.add_zero, A.add_comm (A.neg (A.add x y)), A.add_assoc,
      A.add_comm (A.add x y), A.neg_add, A.add_zero] at h1
  exact h1.symm

private theorem ab_map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  have h1 := congrArg (B.add (B.neg (f.toFun A.zero))) h
  rw [B.neg_add, ← B.add_assoc, B.neg_add, B.zero_add] at h1
  exact h1.symm

private theorem ab_map_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h := f.map_add (A.neg x) x
  rw [A.neg_add, ab_map_zero f] at h
  have h1 := congrArg (fun z => B.add z (B.neg (f.toFun x))) h
  rw [B.zero_add, B.add_assoc, ab_add_neg B, B.add_zero] at h1
  exact h1.symm

private def abIsoRefl (A : AbGrp) : AbIso A A where
  toHom := ⟨id, fun _ _ => rfl⟩
  invHom := ⟨id, fun _ _ => rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def abIsoSymm {A B : AbGrp} (e : AbIso A B) : AbIso B A where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def abIsoTrans {A B C : AbGrp} (e₁ : AbIso A B) (e₂ : AbIso B C) : AbIso A C where
  toHom :=
    { toFun := fun a => e₂.toHom.toFun (e₁.toHom.toFun a)
      map_add := fun a₁ a₂ => by rw [e₁.toHom.map_add, e₂.toHom.map_add] }
  invHom :=
    { toFun := fun c => e₁.invHom.toFun (e₂.invHom.toFun c)
      map_add := fun c₁ c₂ => by rw [e₂.invHom.map_add, e₁.invHom.map_add] }
  left_inv a := by dsimp only; rw [e₂.left_inv, e₁.left_inv]
  right_inv c := by dsimp only; rw [e₁.right_inv, e₂.right_inv]

private def abIsoProd {A₁ A₂ B₁ B₂ : AbGrp} (e₁ : AbIso A₁ B₁) (e₂ : AbIso A₂ B₂) :
    AbIso (abProd A₁ A₂) (abProd B₁ B₂) where
  toHom :=
    { toFun := fun p => (e₁.toHom.toFun p.1, e₂.toHom.toFun p.2)
      map_add := fun p q => Prod.ext (e₁.toHom.map_add p.1 q.1) (e₂.toHom.map_add p.2 q.2) }
  invHom :=
    { toFun := fun p => (e₁.invHom.toFun p.1, e₂.invHom.toFun p.2)
      map_add := fun p q => Prod.ext (e₁.invHom.map_add p.1 q.1) (e₂.invHom.map_add p.2 q.2) }
  left_inv p := Prod.ext (e₁.left_inv p.1) (e₂.left_inv p.2)
  right_inv p := Prod.ext (e₁.right_inv p.1) (e₂.right_inv p.2)

private def abIsoPow {A B : AbGrp} (e : AbIso A B) (m : Nat) :
    AbIso (abPow A m) (abPow B m) where
  toHom :=
    { toFun := fun f i => e.toHom.toFun (f i)
      map_add := fun f g => funext fun i => e.toHom.map_add (f i) (g i) }
  invHom :=
    { toFun := fun f i => e.invHom.toFun (f i)
      map_add := fun f g => funext fun i => e.invHom.map_add (f i) (g i) }
  left_inv f := funext fun i => e.left_inv (f i)
  right_inv f := funext fun i => e.right_inv (f i)

private def abIsoProdZeroLeft (A : AbGrp) : AbIso (abProd (zmodAbGrp 1 (by omega)) A) A where
  toHom :=
    { toFun := fun p => p.2
      map_add := fun _ _ => rfl }
  invHom :=
    { toFun := fun a => (⟨0, by omega⟩, a)
      map_add := fun _ _ => rfl }
  left_inv p := by
    apply Prod.ext
    · apply Fin.ext; have := p.1.isLt; omega
    · rfl
  right_inv _ := rfl

private def abIsoProdAssoc (A B C : AbGrp) :
    AbIso (abProd (abProd A B) C) (abProd A (abProd B C)) where
  toHom := ⟨fun p => (p.1.1, (p.1.2, p.2)), fun _ _ => rfl⟩
  invHom := ⟨fun p => ((p.1, p.2.1), p.2.2), fun _ _ => rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def abIsoPowSucc (A : AbGrp) (m : Nat) :
    AbIso (abProd A (abPow A m)) (abPow A (m + 1)) where
  toHom :=
    { toFun := fun p i =>
        if h : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
      map_add := fun p q => by
        funext i; dsimp only [abProd, abPow]
        split <;> rfl }
  invHom :=
    { toFun := fun f => (f ⟨0, by omega⟩, fun i => f ⟨i.val + 1, by omega⟩)
      map_add := fun _ _ => rfl }
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext i; dsimp only
      have hne : ¬ (i.val + 1 = 0) := by omega
      rw [dif_neg hne]
      congr 1
  right_inv f := by
    funext i; dsimp only
    by_cases h : i.val = 0
    · rw [dif_pos h]; congr 1; apply Fin.ext; exact h.symm
    · rw [dif_neg h]; congr 1; apply Fin.ext; dsimp only; omega

private def abIsoPowEq (A : AbGrp) {m₁ m₂ : Nat} (h : m₁ = m₂) :
    AbIso (abPow A m₁) (abPow A m₂) :=
  h ▸ abIsoRefl (abPow A m₁)

/-! ## Section 2: Part 1 — Prime Divisibility and Commutativity of `Gamma_{L_0/k}` -/

private theorem prime_dvd_sq_sub_one (p d : Nat) (hp : IsPrime p) (hp3 : 3 < p)
    (hd : d = 3 ∨ d = 4) : d ∣ p * p - 1 := by
  rcases hd with rfl | rfl
  · have hndvd : ¬ (3 ∣ p) := by
      intro h3
      rcases hp.2 3 h3 with h1 | h2 <;> omega
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hdiv := Nat.div_add_mod p 3
    generalize p / 3 = q at hdiv
    rcases hmod with h1 | h2
    · have hp_eq : p = 3 * q + 1 := by omega
      refine ⟨3 * q * q + 2 * q, ?_⟩
      have hsq : p * p = 3 * (3 * q * q + 2 * q) + 1 := by
        rw [hp_eq]
        have h1' : (3 * q + 1) * (3 * q + 1) = (3 * q) * (3 * q) + 3 * q + 3 * q + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        have h2' : 3 * (3 * q * q + 2 * q) = 3 * (3 * q * q) + 3 * (2 * q) := Nat.mul_add 3 _ _
        have h3' : (3 * q) * (3 * q) = 3 * (3 * q * q) := by
          rw [Nat.mul_assoc 3 q (3 * q), Nat.mul_comm q (3 * q), Nat.mul_assoc 3 q q]
        omega
      omega
    · have hp_eq : p = 3 * q + 2 := by omega
      refine ⟨3 * q * q + 4 * q + 1, ?_⟩
      have hsq : p * p = 3 * (3 * q * q + 4 * q + 1) + 1 := by
        rw [hp_eq]
        have h1' : (3 * q + 2) * (3 * q + 2) = (3 * q) * (3 * q) + 3 * q * 2 + 2 * (3 * q) + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h2' : 3 * (3 * q * q + 4 * q + 1) = 3 * (3 * q * q) + 3 * (4 * q) + 3 := by
          rw [Nat.mul_add, Nat.mul_add]
        have h3' : (3 * q) * (3 * q) = 3 * (3 * q * q) := by
          rw [Nat.mul_assoc 3 q (3 * q), Nat.mul_comm q (3 * q), Nat.mul_assoc 3 q q]
        omega
      omega
  · have hndvd : ¬ (2 ∣ p) := by
      intro h2
      rcases hp.2 2 h2 with h1 | h2' <;> omega
    have hmod : p % 2 = 1 := by
      have : p % 2 ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hdiv := Nat.div_add_mod p 2
    generalize p / 2 = q at hdiv
    have hp_eq : p = 2 * q + 1 := by omega
    refine ⟨q * q + q, ?_⟩
    have hsq : p * p = 4 * (q * q + q) + 1 := by
      rw [hp_eq]
      have h1' : (2 * q + 1) * (2 * q + 1) = (2 * q) * (2 * q) + 2 * q + 2 * q + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      have h2' : 4 * (q * q + q) = 4 * (q * q) + 4 * q := Nat.mul_add 4 _ _
      have h3' : (2 * q) * (2 * q) = 4 * (q * q) := by
        rw [Nat.mul_assoc 2 q (2 * q), Nat.mul_comm q (2 * q),
            Nat.mul_assoc 2 q q, ← Nat.mul_assoc 2 2 (q * q)]
      omega
    omega

private theorem gammaL0k_comm_iff (p d : Nat) (hd : 1 ≤ d) (hd2 : 1 < d)
    (hp1 : 1 ≤ p) (hdvd : d ∣ p * p - 1) :
    (∀ x y : (gammaL0kGrp p d hd hp1 hdvd).Carrier,
      (gammaL0kGrp p d hd hp1 hdvd).mul x y = (gammaL0kGrp p d hd hp1 hdvd).mul y x) ↔
    p % d = 1 := by
  constructor
  · intro hcomm
    let x : (gammaL0kGrp p d hd hp1 hdvd).Carrier := (⟨0, hd⟩, ⟨1, by omega⟩)
    let y : (gammaL0kGrp p d hd hp1 hdvd).Carrier := (⟨1, hd2⟩, ⟨0, by omega⟩)
    have h := congrArg (fun z => z.1.val) (hcomm x y)
    dsimp only [gammaL0kGrp, x, y, frobFactor] at h
    rw [if_neg (by omega), if_pos (by omega), Nat.zero_add, Nat.mul_one,
        Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hd2] at h
    exact h
  · intro hpm x y
    apply Prod.ext
    · apply Fin.ext; dsimp only [gammaL0kGrp]
      have hf : ∀ b : Nat, frobFactor p b % d = 1 % d := by
        intro b; unfold frobFactor
        by_cases h : b % 2 = 0
        · rw [if_pos h]
        · rw [if_neg h, hpm, Nat.mod_eq_of_lt hd2]
      calc (x.1.val + frobFactor p x.2.val * y.1.val) % d
          = (x.1.val + (frobFactor p x.2.val % d) * y.1.val) % d := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = (x.1.val + (1 % d) * y.1.val) % d := by rw [hf x.2.val]
        _ = (x.1.val + 1 * y.1.val) % d := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = (y.1.val + 1 * x.1.val) % d := by rw [Nat.one_mul, Nat.one_mul, Nat.add_comm]
        _ = (y.1.val + (1 % d) * x.1.val) % d := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = (y.1.val + (frobFactor p y.2.val % d) * x.1.val) % d := by rw [← hf y.2.val]
        _ = (y.1.val + frobFactor p y.2.val * x.1.val) % d := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    · apply Fin.ext; dsimp only [gammaL0kGrp]; rw [Nat.add_comm]

/-! ## Section 3: Part 2 — Character Group Splitting `X_{n,d} ≅ Z/dZ ⊕ Z^{2n-1}` -/

private theorem finIntSum_add_aux : ∀ {m : Nat} (f g : Fin m → Int),
    finIntSum (fun i => f i + g i) = finIntSum f + finIntSum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      dsimp only [finIntSum]
      rw [finIntSum_add_aux (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                            (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      omega

private theorem finIntSum_sub_aux : ∀ {m : Nat} (f g : Fin m → Int),
    finIntSum (fun i => f i - g i) = finIntSum f - finIntSum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      dsimp only [finIntSum]
      rw [finIntSum_sub_aux (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                            (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      omega

private theorem finIntSum_const_aux : ∀ (m : Nat) (c : Int),
    finIntSum (fun _ : Fin m => c) = (m : Int) * c
  | 0, c => by dsimp only [finIntSum]; omega
  | m + 1, c => by
      dsimp only [finIntSum]
      rw [finIntSum_const_aux m c]
      have : ((m + 1 : Nat) : Int) * c = (m : Int) * c + c := by
        rw [Int.natCast_add, Int.add_mul]; change (m : Int) * c + 1 * c = (m : Int) * c + c; rw [Int.one_mul]
      omega

private theorem finIntSum_eq_congr : ∀ {m : Nat} {f g : Fin m → Int},
    (∀ i, f i = g i) → finIntSum f = finIntSum g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
      dsimp only [finIntSum]
      rw [finIntSum_eq_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨_, Nat.lt_succ_self _⟩]

private def tailSum {m : Nat} (y : Fin m → Int) : Int :=
  finIntSum (fun i : Fin m => if i.val = 0 then (0 : Int) else y i)

private theorem tailSum_add {m : Nat} (y₁ y₂ : Fin m → Int) :
    tailSum (fun i => y₁ i + y₂ i) = tailSum y₁ + tailSum y₂ := by
  unfold tailSum
  rw [← finIntSum_add_aux]
  apply finIntSum_eq_congr
  intro i
  dsimp only
  split <;> omega

private theorem finIntSum_split_zero : ∀ {m : Nat} (hm : 1 ≤ m) (f : Fin m → Int),
    finIntSum f = f ⟨0, hm⟩ + tailSum f := by
  intro m hm f
  unfold tailSum
  have hdiff : finIntSum (fun i : Fin m => f i - (if i.val = 0 then (0 : Int) else f i)) =
      f ⟨0, hm⟩ := by
    have haux : ∀ (k : Nat) (hk : k ≤ m) (hk1 : 1 ≤ k),
        finIntSum (fun i : Fin k => f ⟨i.val, by omega⟩ -
          (if i.val = 0 then (0 : Int) else f ⟨i.val, by omega⟩)) = f ⟨0, hm⟩ := by
      intro k
      induction k with
      | zero => intro _ hk1; omega
      | succ k ih =>
        intro hk hk1
        cases k with
        | zero =>
          dsimp only [finIntSum]
          simp
        | succ k' =>
          dsimp only [finIntSum]
          have hne : ¬ (k' + 1 = 0) := by omega
          rw [if_neg hne, Int.sub_self, Int.add_zero]
          exact ih (by omega) (by omega)
    exact haux m (Nat.le_refl m) hm
  rw [finIntSum_sub_aux] at hdiff
  omega

private theorem finIntSum_split_eq {k m : Nat} (h : k = m + 1) (f : Fin k → Int) :
    finIntSum f = finIntSum (fun j : Fin m => f ⟨j.val, by omega⟩) + f ⟨m, by omega⟩ := by
  subst h; rfl

private theorem finIntSum_2n_eq (n : Nat) (hn : 1 ≤ n) (a : Fin (2 * n) → Int) :
    finIntSum a =
      finIntSum (fun j : Fin (2 * n - 1) => a ⟨j.val, by omega⟩ - a ⟨2 * n - 1, by omega⟩) +
      ((2 * n : Nat) : Int) * a ⟨2 * n - 1, by omega⟩ := by
  rw [finIntSum_split_eq (m := 2 * n - 1) (by omega) a]
  rw [finIntSum_sub_aux, finIntSum_const_aux]
  have h2n : ((2 * n : Nat) : Int) = ((2 * n - 1 : Nat) : Int) + 1 := by omega
  have hmul : ((2 * n : Nat) : Int) * a ⟨2 * n - 1, by omega⟩ =
      ((2 * n - 1 : Nat) : Int) * a ⟨2 * n - 1, by omega⟩ + a ⟨2 * n - 1, by omega⟩ := by
    rw [h2n, Int.add_mul, Int.one_mul]
  omega

private def charDiffTuple (n : Nat) (hn : 1 ≤ n) (a : Fin (2 * n) → Int) : Fin (2 * n - 1) → Int :=
  fun j => a ⟨j.val, by omega⟩ - a ⟨2 * n - 1, by omega⟩

private theorem charDiff_even_sum (n : Nat) (hn : 1 ≤ n) (a : EvenSumTuple n) :
    2 ∣ finIntSum (charDiffTuple n hn a.1) := by
  have h := finIntSum_2n_eq n hn a.1
  rcases a.2 with ⟨k, hk⟩
  refine ⟨k - (n : Int) * a.1 ⟨2 * n - 1, by omega⟩, ?_⟩
  unfold charDiffTuple
  have h2n : ((2 * n : Nat) : Int) * a.1 ⟨2 * n - 1, by omega⟩ =
      2 * ((n : Int) * a.1 ⟨2 * n - 1, by omega⟩) := by
    rw [Int.natCast_mul, Int.mul_assoc]; rfl
  rw [Int.mul_sub]
  omega

private def charToZmod (n d : Nat) (hn : 1 ≤ n) (hd : 1 ≤ d) (a : EvenSumTuple n) : Fin d :=
  ⟨Int.toNat ((a.1 ⟨2 * n - 1, by omega⟩) % (d : Int)), by
    have hdpos : (0 : Int) < (d : Int) := by omega
    have hge : 0 ≤ (a.1 ⟨2 * n - 1, by omega⟩) % (d : Int) := Int.emod_nonneg _ (by omega)
    have hlt : (a.1 ⟨2 * n - 1, by omega⟩) % (d : Int) < (d : Int) := Int.emod_lt_of_pos _ hdpos
    omega⟩

private def charToFree (n : Nat) (hn : 1 ≤ n) (a : EvenSumTuple n) : Fin (2 * n - 1) → Int :=
  fun j =>
    if j.val = 0 then finIntSum (charDiffTuple n hn a.1) / 2
    else charDiffTuple n hn a.1 j

private def charInvTuple (n : Nat) (hn : 1 ≤ n) (r : Nat) (y : Fin (2 * n - 1) → Int) :
    Fin (2 * n) → Int :=
  fun i =>
    if _ : i.val = 2 * n - 1 then (r : Int)
    else if i.val = 0 then (r : Int) + (2 * y ⟨0, by omega⟩ - tailSum y)
    else (r : Int) + y ⟨i.val, by omega⟩

private theorem charInvTuple_even (n : Nat) (hn : 1 ≤ n) (r : Nat) (y : Fin (2 * n - 1) → Int) :
    2 ∣ finIntSum (charInvTuple n hn r y) := by
  have hsum := finIntSum_2n_eq n hn (charInvTuple n hn r y)
  have hlast : charInvTuple n hn r y ⟨2 * n - 1, by omega⟩ = (r : Int) := by
    unfold charInvTuple; rw [dif_pos rfl]
  have hdiff : finIntSum (fun j : Fin (2 * n - 1) =>
      charInvTuple n hn r y ⟨j.val, by omega⟩ - charInvTuple n hn r y ⟨2 * n - 1, by omega⟩) =
      2 * y ⟨0, by omega⟩ := by
    have h1 : finIntSum (fun j : Fin (2 * n - 1) =>
        charInvTuple n hn r y ⟨j.val, by omega⟩ - charInvTuple n hn r y ⟨2 * n - 1, by omega⟩) =
        finIntSum (fun j : Fin (2 * n - 1) =>
          if j.val = 0 then 2 * y ⟨0, by omega⟩ - tailSum y else y j) := by
      apply finIntSum_eq_congr
      intro j
      unfold charInvTuple
      have hne : j.val ≠ 2 * n - 1 := by omega
      rw [dif_neg hne, dif_pos rfl]
      by_cases hj0 : j.val = 0
      · rw [if_pos hj0, if_pos hj0]; omega
      · dsimp only; rw [if_neg hj0, if_neg hj0]
        have hj : (⟨j.val, by omega⟩ : Fin (2 * n - 1)) = j := Fin.ext rfl
        rw [hj]; omega
    rw [h1]
    have hsplit := finIntSum_split_zero (by omega : 1 ≤ 2 * n - 1)
      (fun j : Fin (2 * n - 1) => if j.val = 0 then 2 * y ⟨0, by omega⟩ - tailSum y else y j)
    rw [hsplit]; dsimp only; rw [if_pos rfl]
    have htail : tailSum (fun j : Fin (2 * n - 1) =>
        if j.val = 0 then 2 * y ⟨0, by omega⟩ - tailSum y else y j) = tailSum y := by
      unfold tailSum; apply finIntSum_eq_congr; intro j
      by_cases hj0 : j.val = 0
      · rw [if_pos hj0, if_pos hj0]
      · simp [hj0]
    rw [htail]; omega
  rw [hsum, hdiff, hlast]
  refine ⟨y ⟨0, by omega⟩ + (n : Int) * (r : Int), ?_⟩
  have h2n : ((2 * n : Nat) : Int) * (r : Int) = 2 * ((n : Int) * (r : Int)) := by
    rw [Int.natCast_mul, Int.mul_assoc]; rfl
  omega

private theorem int_emod_toNat_add (x y : Int) (d : Nat) (hd : 1 ≤ d) :
    Int.toNat ((x + y) % (d : Int)) = (Int.toNat (x % (d : Int)) + Int.toNat (y % (d : Int))) % d := by
  have h1 : 0 ≤ x % (d : Int) := Int.emod_nonneg _ (by omega)
  have h2 : 0 ≤ y % (d : Int) := Int.emod_nonneg _ (by omega)
  have h3 : 0 ≤ (x + y) % (d : Int) := Int.emod_nonneg _ (by omega)
  have hadd := Int.add_emod x y (d : Int)
  have hcast : (((Int.toNat (x % (d : Int)) + Int.toNat (y % (d : Int)) : Nat) : Int)) =
      x % (d : Int) + y % (d : Int) := by omega
  have hmod : (((Int.toNat (x % (d : Int)) + Int.toNat (y % (d : Int))) % d : Nat) : Int) =
      (((Int.toNat (x % (d : Int)) + Int.toNat (y % (d : Int)) : Nat) : Int)) % (d : Int) := rfl
  have heq : (x + y) % (d : Int) = (((Int.toNat (x % (d : Int)) + Int.toNat (y % (d : Int))) % d : Nat) : Int) := by
    rw [hadd, ← hcast, ← hmod]
  rw [heq]; omega

private def charSplitIso (n d : Nat) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    AbIso (charAbGrp n d) (abProd (zmodAbGrp d hd) (abPow intAbGrp (2 * n - 1))) where
  toHom :=
    { toFun := Quot.lift
        (fun a => (charToZmod n d hn hd a, charToFree n hn a))
        (fun a b ⟨k, hk⟩ => by
          apply Prod.ext
          · apply Fin.ext; dsimp only [charToZmod]
            have hlast : a.1 ⟨2 * n - 1, by omega⟩ = b.1 ⟨2 * n - 1, by omega⟩ + k * (d : Int) := by
              have := hk ⟨2 * n - 1, by omega⟩; omega
            rw [hlast, Int.add_mul_emod_self_right]
          · funext j; dsimp only [charToFree]
            have hdiff : charDiffTuple n hn a.1 = charDiffTuple n hn b.1 := by
              funext i; unfold charDiffTuple
              have hi := hk ⟨i.val, by omega⟩
              have hl := hk ⟨2 * n - 1, by omega⟩
              omega
            rw [hdiff])
      map_add := fun q₁ q₂ => by
        induction q₁ using Quot.ind with | _ a =>
        induction q₂ using Quot.ind with | _ b =>
        apply Prod.ext
        · apply Fin.ext; dsimp only [charAbGrp, abProd, zmodAbGrp, charToZmod]
          exact int_emod_toNat_add (a.1 ⟨2 * n - 1, by omega⟩) (b.1 ⟨2 * n - 1, by omega⟩) d hd
        · funext j; dsimp only [charAbGrp, abProd, abPow, intAbGrp, charToFree]
          have hdiff : charDiffTuple n hn (fun i => a.1 i + b.1 i) =
              fun i => charDiffTuple n hn a.1 i + charDiffTuple n hn b.1 i := by
            funext i; unfold charDiffTuple; dsimp only; omega
          change (if j.val = 0 then finIntSum (charDiffTuple n hn (fun i => a.1 i + b.1 i)) / 2
            else charDiffTuple n hn (fun i => a.1 i + b.1 i) j) =
            (if j.val = 0 then finIntSum (charDiffTuple n hn a.1) / 2 else charDiffTuple n hn a.1 j) +
            (if j.val = 0 then finIntSum (charDiffTuple n hn b.1) / 2 else charDiffTuple n hn b.1 j)
          rw [hdiff]
          by_cases hj0 : j.val = 0
          · rw [if_pos hj0, if_pos hj0, if_pos hj0, finIntSum_add_aux]
            rcases charDiff_even_sum n hn a with ⟨ka, hka⟩
            rcases charDiff_even_sum n hn b with ⟨kb, hkb⟩
            omega
          · simp [hj0] }
  invHom :=
    { toFun := fun p =>
        Quot.mk _ ⟨charInvTuple n hn p.1.val p.2, charInvTuple_even n hn p.1.val p.2⟩
      map_add := fun p q => by
        dsimp only [abProd, zmodAbGrp, abPow, intAbGrp, charAbGrp]
        have hq : ∃ k : Int, (((p.1.val + q.1.val) % d : Nat) : Int) -
            ((p.1.val : Int) + (q.1.val : Int)) = k * (d : Int) := by
          refine ⟨-(((p.1.val + q.1.val) / d : Nat) : Int), ?_⟩
          have hdiv := Nat.div_add_mod (p.1.val + q.1.val) d
          have hmul : (-(((p.1.val + q.1.val) / d : Nat) : Int)) * (d : Int) =
              -((((p.1.val + q.1.val) / d * d : Nat) : Int)) := by
            rw [Int.neg_mul, Int.natCast_mul]
          have hmul2 : (p.1.val + q.1.val) / d * d = d * ((p.1.val + q.1.val) / d) := Nat.mul_comm _ _
          rw [hmul, hmul2]; omega
        rcases hq with ⟨k, hk⟩
        apply Quot.sound
        refine ⟨k, fun i => ?_⟩
        let py : Fin (2 * n - 1) → Int := p.2
        let qy : Fin (2 * n - 1) → Int := q.2
        change charInvTuple n hn ((p.1.val + q.1.val) % d) (fun j => py j + qy j) i -
          (charInvTuple n hn p.1.val py i + charInvTuple n hn q.1.val qy i) = k * (d : Int)
        dsimp only [charInvTuple]
        by_cases hlast : i.val = 2 * n - 1
        · rw [dif_pos hlast, dif_pos hlast, dif_pos hlast]; exact hk
        · rw [dif_neg hlast, dif_neg hlast, dif_neg hlast]
          by_cases h0 : i.val = 0
          · rw [if_pos h0, if_pos h0, if_pos h0, tailSum_add]; omega
          · rw [if_neg h0, if_neg h0, if_neg h0]; omega }
  left_inv q := by
    induction q using Quot.ind with | _ a =>
    dsimp only
    apply Quot.sound
    let c : Int := a.1 ⟨2 * n - 1, by omega⟩
    refine ⟨-(c / (d : Int)), fun i => ?_⟩
    dsimp only [charInvTuple, charToZmod, charToFree]
    have hge : 0 ≤ c % (d : Int) := Int.emod_nonneg _ (by omega)
    have hdiv := Int.mul_ediv_add_emod c (d : Int)
    have htonat : ((Int.toNat (c % (d : Int)) : Nat) : Int) = c % (d : Int) := by omega
    have hmul : (-(c / (d : Int))) * (d : Int) = -((d : Int) * (c / (d : Int))) := by
      rw [Int.neg_mul, Int.mul_comm]
    change (if _ : i.val = 2 * n - 1 then ((Int.toNat (c % (d : Int)) : Nat) : Int)
      else if i.val = 0 then ((Int.toNat (c % (d : Int)) : Nat) : Int) +
        (2 * (if (0 : Nat) = 0 then finIntSum (charDiffTuple n hn a.1) / 2
              else charDiffTuple n hn a.1 ⟨0, by omega⟩) -
         tailSum (fun j : Fin (2 * n - 1) =>
           if j.val = 0 then finIntSum (charDiffTuple n hn a.1) / 2 else charDiffTuple n hn a.1 j))
      else ((Int.toNat (c % (d : Int)) : Nat) : Int) +
        (if i.val = 0 then finIntSum (charDiffTuple n hn a.1) / 2
         else charDiffTuple n hn a.1 ⟨i.val, by omega⟩)) - a.1 i = -(c / (d : Int)) * (d : Int)
    rw [htonat, hmul]
    by_cases hlast : i.val = 2 * n - 1
    · rw [dif_pos hlast]
      have hi : i = ⟨2 * n - 1, by omega⟩ := Fin.ext hlast
      rw [hi]; change c % (d : Int) - c = -((d : Int) * (c / (d : Int))); omega
    · rw [dif_neg hlast]
      by_cases h0 : i.val = 0
      · rw [if_pos h0, if_pos rfl]
        have hi : i = ⟨0, by omega⟩ := Fin.ext h0
        have htail : tailSum (fun j : Fin (2 * n - 1) =>
            if j.val = 0 then finIntSum (charDiffTuple n hn a.1) / 2
            else charDiffTuple n hn a.1 j) = tailSum (charDiffTuple n hn a.1) := by
          unfold tailSum; apply finIntSum_eq_congr; intro j
          by_cases hj0 : j.val = 0
          · rw [if_pos hj0, if_pos hj0]
          · simp [hj0]
        rw [htail]
        have hsplit := finIntSum_split_zero (by omega : 1 ≤ 2 * n - 1) (charDiffTuple n hn a.1)
        rcases charDiff_even_sum n hn a with ⟨k, hk⟩
        have h2div : 2 * (finIntSum (charDiffTuple n hn a.1) / 2) =
            finIntSum (charDiffTuple n hn a.1) := by omega
        have hdiff0 : charDiffTuple n hn a.1 ⟨0, by omega⟩ = a.1 ⟨0, by omega⟩ - c := rfl
        rw [hi]; omega
      · rw [if_neg h0, if_neg h0]
        unfold charDiffTuple
        have hi : (⟨i.val, by omega⟩ : Fin (2 * n)) = i := Fin.ext rfl
        rw [hi]; change c % (d : Int) + (a.1 i - c) - a.1 i = -((d : Int) * (c / (d : Int))); omega
  right_inv p := by
    apply Prod.ext
    · apply Fin.ext; dsimp only [charToZmod, charInvTuple]
      rw [dif_pos rfl]
      have hlt := p.1.isLt
      have he : ((p.1.val : Int)) % (d : Int) = (p.1.val : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [he]; omega
    · funext j; dsimp only [charToFree]
      let y : Fin (2 * n - 1) → Int := p.2
      have hdiff_eq : charDiffTuple n hn (charInvTuple n hn p.1.val y) =
          fun k : Fin (2 * n - 1) => if k.val = 0 then 2 * y ⟨0, by omega⟩ - tailSum y else y k := by
        funext k; unfold charDiffTuple charInvTuple
        have hne : k.val ≠ 2 * n - 1 := by omega
        rw [dif_neg hne, dif_pos rfl]
        by_cases hk0 : k.val = 0
        · rw [if_pos hk0, if_pos hk0]; omega
        · rw [if_neg hk0, if_neg hk0]
          have hk : (⟨k.val, by omega⟩ : Fin (2 * n - 1)) = k := Fin.ext rfl
          rw [hk]; omega
      change (if j.val = 0 then finIntSum (charDiffTuple n hn (charInvTuple n hn p.1.val y)) / 2
        else charDiffTuple n hn (charInvTuple n hn p.1.val y) j) = y j
      rw [hdiff_eq]
      by_cases hj0 : j.val = 0
      · rw [if_pos hj0]
        have hsplit := finIntSum_split_zero (by omega : 1 ≤ 2 * n - 1)
          (fun k : Fin (2 * n - 1) => if k.val = 0 then 2 * y ⟨0, by omega⟩ - tailSum y else y k)
        rw [hsplit]; dsimp only; rw [if_pos rfl]
        have htail : tailSum (fun k : Fin (2 * n - 1) =>
            if k.val = 0 then 2 * y ⟨0, by omega⟩ - tailSum y else y k) = tailSum y := by
          unfold tailSum; apply finIntSum_eq_congr; intro k
          by_cases hk0 : k.val = 0
          · rw [if_pos hk0, if_pos hk0]
          · simp [hk0]
        rw [htail]
        have hval : y j = y ⟨0, by omega⟩ := congrArg y (Fin.ext hj0)
        rw [hval]; omega
      · dsimp only; rw [if_neg hj0, if_neg hj0]

/-! ## Section 4: Functoriality of `H^1(G, signMod eps A)` and Equivalence of `CohomRel` -/

private theorem cohomRel_refl {G : Grp} {M : GMod G} (f : Cocycle1 G M) : CohomRel G M f f :=
  ⟨M.ab.zero, fun g => by
    have h0 : M.act g M.ab.zero = M.ab.zero := by
      have h := M.act_add g M.ab.zero M.ab.zero
      rw [M.ab.zero_add] at h
      have h1 := congrArg (M.ab.add (M.ab.neg (M.act g M.ab.zero))) h
      rw [M.ab.neg_add, ← M.ab.add_assoc, M.ab.neg_add, M.ab.zero_add] at h1
      exact h1.symm
    rw [ab_add_neg M.ab, h0, ab_neg_zero M.ab, M.ab.zero_add]⟩

private theorem cohomRel_symm {G : Grp} {M : GMod G} {f₁ f₂ : Cocycle1 G M}
    (h : CohomRel G M f₁ f₂) : CohomRel G M f₂ f₁ := by
  rcases h with ⟨m, hm⟩
  refine ⟨M.ab.neg m, fun g => ?_⟩
  have hact_neg : M.act g (M.ab.neg m) = M.ab.neg (M.act g m) := by
    have h0 : M.act g M.ab.zero = M.ab.zero := by
      have hh := M.act_add g M.ab.zero M.ab.zero
      rw [M.ab.zero_add] at hh
      have h1 := congrArg (M.ab.add (M.ab.neg (M.act g M.ab.zero))) hh
      rw [M.ab.neg_add, ← M.ab.add_assoc, M.ab.neg_add, M.ab.zero_add] at h1
      exact h1.symm
    have hh : M.ab.add (M.act g (M.ab.neg m)) (M.act g m) = M.ab.zero := by
      rw [← M.act_add, M.ab.neg_add, h0]
    have h1 := congrArg (fun z => M.ab.add z (M.ab.neg (M.act g m))) hh
    rw [M.ab.zero_add, M.ab.add_assoc, ab_add_neg M.ab, M.ab.add_zero] at h1
    exact h1
  have h1 := congrArg M.ab.neg (hm g)
  rw [ab_neg_add M.ab, ab_neg_add M.ab, ab_neg_neg M.ab, ab_neg_neg M.ab,
      M.ab.add_comm (M.ab.neg (f₁.toFun g))] at h1
  rw [hact_neg, ab_neg_neg M.ab]
  exact h1

private theorem cohomRel_trans {G : Grp} {M : GMod G} {f₁ f₂ f₃ : Cocycle1 G M}
    (h₁ : CohomRel G M f₁ f₂) (h₂ : CohomRel G M f₂ f₃) : CohomRel G M f₁ f₃ := by
  rcases h₁ with ⟨m₁, hm₁⟩
  rcases h₂ with ⟨m₂, hm₂⟩
  refine ⟨M.ab.add m₁ m₂, fun g => ?_⟩
  have hsum : M.ab.add (M.ab.add (f₁.toFun g) (M.ab.neg (f₂.toFun g)))
      (M.ab.add (f₂.toFun g) (M.ab.neg (f₃.toFun g))) =
      M.ab.add (M.ab.add (M.act g m₁) (M.ab.neg m₁))
        (M.ab.add (M.act g m₂) (M.ab.neg m₂)) := by
    rw [hm₁ g, hm₂ g]
  have hlhs : M.ab.add (M.ab.add (f₁.toFun g) (M.ab.neg (f₂.toFun g)))
      (M.ab.add (f₂.toFun g) (M.ab.neg (f₃.toFun g))) =
      M.ab.add (f₁.toFun g) (M.ab.neg (f₃.toFun g)) := by
    rw [M.ab.add_assoc (f₁.toFun g), ← M.ab.add_assoc (M.ab.neg (f₂.toFun g)),
        M.ab.neg_add, M.ab.zero_add]
  have hrhs : M.ab.add (M.ab.add (M.act g m₁) (M.ab.neg m₁))
      (M.ab.add (M.act g m₂) (M.ab.neg m₂)) =
      M.ab.add (M.act g (M.ab.add m₁ m₂)) (M.ab.neg (M.ab.add m₁ m₂)) := by
    rw [M.act_add, ab_neg_add M.ab, M.ab.add_assoc,
        ← M.ab.add_assoc (M.ab.neg m₁) (M.act g m₂),
        M.ab.add_comm (M.ab.neg m₁) (M.act g m₂),
        M.ab.add_assoc (M.act g m₂), ← M.ab.add_assoc]
  rw [← hlhs, ← hrhs]
  exact hsum

private theorem cohomRel_of_quot_eq {G : Grp} {M : GMod G} {f₁ f₂ : Cocycle1 G M}
    (h : Quot.mk (CohomRel G M) f₁ = Quot.mk (CohomRel G M) f₂) : CohomRel G M f₁ f₂ := by
  let P : Quot (CohomRel G M) → Prop :=
    Quot.lift (fun f => CohomRel G M f₁ f)
      (fun _ _ hxy => propext ⟨fun hx => cohomRel_trans hx hxy,
        fun hy => cohomRel_trans hy (cohomRel_symm hxy)⟩)
  have h1 : P (Quot.mk (CohomRel G M) f₁) := cohomRel_refl f₁
  rw [h] at h1
  exact h1

private theorem cocycle1_ext {G : Grp} {M : GMod G} {f₁ f₂ : Cocycle1 G M}
    (h : ∀ g, f₁.toFun g = f₂.toFun g) : f₁ = f₂ := by
  cases f₁; cases f₂
  congr
  exact funext h

private def cocycleMap {G : Grp} (eps : GrpHom G z2Grp) {A B : AbGrp} (φ : AbHom A B)
    (f : Cocycle1 G (signMod eps A)) : Cocycle1 G (signMod eps B) where
  toFun g := φ.toFun (f.toFun g)
  cocycle g h := by
    have hc := f.cocycle g h
    dsimp only [signMod] at hc ⊢
    rw [hc, φ.map_add]
    cases eps.toFun g
    · rfl
    · rw [ab_map_neg φ]

private def cohom1Map {G : Grp} (eps : GrpHom G z2Grp) {A B : AbGrp} (φ : AbHom A B) :
    AbHom (cohom1AbGrp G (signMod eps A)) (cohom1AbGrp G (signMod eps B)) where
  toFun := Quot.lift
    (fun f => Quot.mk _ (cocycleMap eps φ f))
    (fun f₁ f₂ ⟨m, hm⟩ => Quot.sound ⟨φ.toFun m, fun g => by
      have hg := hm g
      dsimp only [signMod] at hg
      have h := congrArg φ.toFun hg
      rw [φ.map_add, ab_map_neg φ (f₂.toFun g), φ.map_add, ab_map_neg φ m] at h
      dsimp only [cocycleMap, signMod]
      cases hval : eps.toFun g
      · rw [hval] at h; exact h
      · rw [hval, ab_map_neg φ m] at h; exact h⟩)
  map_add a b := by
    induction a using Quot.ind with | _ f₁ =>
    induction b using Quot.ind with | _ f₂ =>
    apply congrArg (Quot.mk _)
    apply cocycle1_ext
    intro g; exact φ.map_add (f₁.toFun g) (f₂.toFun g)

private def cohom1Iso {G : Grp} (eps : GrpHom G z2Grp) {A B : AbGrp} (e : AbIso A B) :
    AbIso (cohom1AbGrp G (signMod eps A)) (cohom1AbGrp G (signMod eps B)) where
  toHom := cohom1Map eps e.toHom
  invHom := cohom1Map eps e.invHom
  left_inv a := by
    induction a using Quot.ind with | _ f =>
    apply congrArg (Quot.mk _)
    apply cocycle1_ext
    intro g; exact e.left_inv (f.toFun g)
  right_inv b := by
    induction b using Quot.ind with | _ f =>
    apply congrArg (Quot.mk _)
    apply cocycle1_ext
    intro g; exact e.right_inv (f.toFun g)

private def cocycleProd {G : Grp} (eps : GrpHom G z2Grp) {A B : AbGrp}
    (f₁ : Cocycle1 G (signMod eps A)) (f₂ : Cocycle1 G (signMod eps B)) :
    Cocycle1 G (signMod eps (abProd A B)) where
  toFun g := (f₁.toFun g, f₂.toFun g)
  cocycle g h := by
    apply Prod.ext
    · have hc := f₁.cocycle g h
      dsimp only [signMod, abProd] at hc ⊢
      cases hval : eps.toFun g <;> rw [hval] at hc <;> exact hc
    · have hc := f₂.cocycle g h
      dsimp only [signMod, abProd] at hc ⊢
      cases hval : eps.toFun g <;> rw [hval] at hc <;> exact hc

private def cohom1ProdInvFun {G : Grp} (eps : GrpHom G z2Grp) (A B : AbGrp)
    (q₁ : (cohom1AbGrp G (signMod eps A)).Carrier)
    (q₂ : (cohom1AbGrp G (signMod eps B)).Carrier) :
    (cohom1AbGrp G (signMod eps (abProd A B))).Carrier :=
  Quot.lift
    (fun f₁ => Quot.lift (fun f₂ => Quot.mk _ (cocycleProd eps f₁ f₂))
      (fun f₂ f₂' ⟨m₂, hm₂⟩ => Quot.sound ⟨(A.zero, m₂), fun g => by
        apply Prod.ext
        · dsimp only [cocycleProd, signMod, abProd]
          rw [ab_add_neg A]
          cases eps.toFun g <;> rw [ab_neg_zero A, A.zero_add]
        · have h := hm₂ g
          dsimp only [cocycleProd, signMod, abProd] at h ⊢
          cases hval : eps.toFun g <;> rw [hval] at h <;> exact h⟩) q₂)
    (fun f₁ f₁' ⟨m₁, hm₁⟩ => by
      induction q₂ using Quot.ind with | _ f₂ =>
      exact Quot.sound ⟨(m₁, B.zero), fun g => by
        apply Prod.ext
        · have h := hm₁ g
          dsimp only [cocycleProd, signMod, abProd] at h ⊢
          cases hval : eps.toFun g <;> rw [hval] at h <;> exact h
        · dsimp only [cocycleProd, signMod, abProd]
          rw [ab_add_neg B]
          cases eps.toFun g <;> rw [ab_neg_zero B, B.zero_add]⟩) q₁

private def cohom1ProdIso {G : Grp} (eps : GrpHom G z2Grp) (A B : AbGrp) :
    AbIso (cohom1AbGrp G (signMod eps (abProd A B)))
      (abProd (cohom1AbGrp G (signMod eps A)) (cohom1AbGrp G (signMod eps B))) where
  toHom :=
    { toFun := fun q =>
        ((cohom1Map eps (A := abProd A B) (B := A) ⟨fun x => x.1, fun _ _ => rfl⟩).toFun q,
         (cohom1Map eps (A := abProd A B) (B := B) ⟨fun x => x.2, fun _ _ => rfl⟩).toFun q)
      map_add := fun a b => Prod.ext
        ((cohom1Map eps (A := abProd A B) (B := A) ⟨fun x => x.1, fun _ _ => rfl⟩).map_add a b)
        ((cohom1Map eps (A := abProd A B) (B := B) ⟨fun x => x.2, fun _ _ => rfl⟩).map_add a b) }
  invHom :=
    { toFun := fun p => cohom1ProdInvFun eps A B p.1 p.2
      map_add := fun p q => by
        rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
        induction p₁ using Quot.ind with | _ f₁ =>
        induction p₂ using Quot.ind with | _ f₂ =>
        induction q₁ using Quot.ind with | _ g₁ =>
        induction q₂ using Quot.ind with | _ g₂ =>
        apply congrArg (Quot.mk _)
        apply cocycle1_ext; intro g; rfl }
  left_inv q := by
    induction q using Quot.ind with | _ f =>
    apply congrArg (Quot.mk _)
    apply cocycle1_ext; intro g; rfl
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    induction p₁ using Quot.ind with | _ f₁ =>
    induction p₂ using Quot.ind with | _ f₂ =>
    apply Prod.ext <;> (apply congrArg (Quot.mk _); apply cocycle1_ext; intro g; rfl)

private def cohom1PowZeroIso {G : Grp} (eps : GrpHom G z2Grp) (A : AbGrp) :
    AbIso (cohom1AbGrp G (signMod eps (abPow A 0)))
      (abPow (cohom1AbGrp G (signMod eps A)) 0) where
  toHom := ⟨fun _ i => Fin.elim0 i, fun _ _ => funext fun i => Fin.elim0 i⟩
  invHom := ⟨fun _ => (cohom1AbGrp G (signMod eps (abPow A 0))).zero, fun _ _ => by
    apply congrArg (Quot.mk _); apply cocycle1_ext; intro _
    funext i; exact Fin.elim0 i⟩
  left_inv q := by
    induction q using Quot.ind with | _ f =>
    apply congrArg (Quot.mk _); apply cocycle1_ext; intro _
    funext i; exact Fin.elim0 i
  right_inv _ := funext fun i => Fin.elim0 i

private def cohom1PowIso {G : Grp} (eps : GrpHom G z2Grp) (A : AbGrp) :
    (m : Nat) → AbIso (cohom1AbGrp G (signMod eps (abPow A m)))
      (abPow (cohom1AbGrp G (signMod eps A)) m)
  | 0 => cohom1PowZeroIso eps A
  | m + 1 =>
    abIsoTrans (cohom1Iso eps (abIsoSymm (abIsoPowSucc A m)))
      (abIsoTrans (cohom1ProdIso eps A (abPow A m))
        (abIsoTrans (abIsoProd (abIsoRefl _) (cohom1PowIso eps A m))
          (abIsoPowSucc _ m)))

/-! ## Section 5: Part 3 — General Inflation Isomorphism Criterion and Proofs -/

private theorem inflation_injective_of_surj {G Q : Grp} (pi : GrpHom G Q) (M : GMod Q)
    (hsurj : Function.Surjective pi.toFun) :
    Function.Injective (inflationHom pi M).toFun := by
  intro a b hab
  induction a using Quot.ind with | _ f₁ =>
  induction b using Quot.ind with | _ f₂ =>
  have hrel := cohomRel_of_quot_eq hab
  rcases hrel with ⟨m, hm⟩
  apply Quot.sound
  refine ⟨m, fun q => ?_⟩
  rcases hsurj q with ⟨g, rfl⟩
  exact hm g

private theorem inflation_surjective_of_ker_trivial {G Q : Grp} (pi : GrpHom G Q) (M : GMod Q)
    (hsurj : Function.Surjective pi.toFun)
    (hker : ∀ f : Cocycle1 G (pullbackMod pi M), ∀ k : G.Carrier, InKer pi k → f.toFun k = M.ab.zero) :
    Function.Surjective (inflationHom pi M).toFun := by
  intro c
  induction c using Quot.ind with | _ f =>
  have hconst : ∀ g₁ g₂ : G.Carrier, pi.toFun g₁ = pi.toFun g₂ → f.toFun g₁ = f.toFun g₂ := by
    intro g₁ g₂ heq
    let k := G.mul (G.inv g₁) g₂
    have hk : InKer pi k := by
      change pi.toFun (G.mul (G.inv g₁) g₂) = Q.one
      rw [pi.map_mul, grp_map_inv pi, heq, Q.inv_mul]
    have hg2 : G.mul g₁ k = g₂ := by
      dsimp only [k]; rw [← G.mul_assoc, G.mul_inv, G.one_mul]
    have h0 : M.act (pi.toFun g₁) M.ab.zero = M.ab.zero := by
      have h := M.act_add (pi.toFun g₁) M.ab.zero M.ab.zero
      rw [M.ab.zero_add] at h
      have h1 := congrArg (M.ab.add (M.ab.neg (M.act (pi.toFun g₁) M.ab.zero))) h
      rw [M.ab.neg_add, ← M.ab.add_assoc, M.ab.neg_add, M.ab.zero_add] at h1
      exact h1.symm
    have hfk := hker f k hk
    have hcoc := f.cocycle g₁ k
    dsimp only [pullbackMod] at hcoc
    rw [hg2, hfk, h0, M.ab.add_zero] at hcoc
    exact hcoc.symm
  let s : Q.Carrier → G.Carrier := fun q => Classical.choose (hsurj q)
  have hs : ∀ q, pi.toFun (s q) = q := fun q => Classical.choose_spec (hsurj q)
  let fbar : Cocycle1 Q M :=
    { toFun := fun q => f.toFun (s q)
      cocycle := fun q₁ q₂ => by
        have hpi : pi.toFun (s (Q.mul q₁ q₂)) = pi.toFun (G.mul (s q₁) (s q₂)) := by
          rw [pi.map_mul, hs, hs, hs]
        rw [hconst _ _ hpi, f.cocycle (s q₁) (s q₂)]
        change M.ab.add (f.toFun (s q₁)) (M.act (pi.toFun (s q₁)) (f.toFun (s q₂))) =
          M.ab.add (f.toFun (s q₁)) (M.act q₁ (f.toFun (s q₂)))
        rw [hs q₁] }
  refine ⟨Quot.mk _ fbar, ?_⟩
  apply congrArg (Quot.mk _)
  cases f; dsimp only [inflationHom, fbar]
  congr 1; funext g
  exact hconst (s (pi.toFun g)) g (hs (pi.toFun g))

private theorem inflation_iso_of_ker_trivial {G Q : Grp} (pi : GrpHom G Q) (M : GMod Q)
    (hsurj : Function.Surjective pi.toFun)
    (hker : ∀ f : Cocycle1 G (pullbackMod pi M), ∀ k : G.Carrier, InKer pi k → f.toFun k = M.ab.zero) :
    IsAbIso (inflationHom pi M) :=
  ⟨inflation_injective_of_surj pi M hsurj,
   inflation_surjective_of_ker_trivial pi M hsurj hker⟩

private theorem inflation_L0_to_L_iso (p d : Nat) (hd : 1 ≤ d) (hd2 : 2 ≤ d)
    (hp1 : 1 ≤ p) (hdvd : d ∣ p * p - 1) (A : AbGrp) :
    IsAbIso (inflationHom (projLToL0 p d hd hp1 hdvd) (signMod (epsL0 p d hd hp1 hdvd) A)) := by
  have hsurj : Function.Surjective (projLToL0 p d hd hp1 hdvd).toFun := by
    intro ⟨a, b⟩
    refine ⟨(a, ⟨b.val, by omega⟩), ?_⟩
    apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp only [projLToL0]
      exact Nat.mod_eq_of_lt b.isLt
  apply inflation_iso_of_ker_trivial _ _ hsurj
  intro f ⟨a, b⟩ hk
  have ha0 : a.val = 0 := congrArg (fun x => x.1.val) hk
  have hb0 : b.val % 2 = 0 := congrArg (fun x => x.2.val) hk
  have htau2 : f.toFun (⟨0, hd⟩, ⟨2, by omega⟩) = A.zero := by
    let τ : (gammaLkGrp p d hd hp1 hdvd).Carrier := (⟨0, hd⟩, ⟨1, by omega⟩)
    have hmul : (gammaLkGrp p d hd hp1 hdvd).mul τ τ = (⟨0, hd⟩, ⟨2, by omega⟩) := by
      apply Prod.ext
      · apply Fin.ext; dsimp only [gammaLkGrp, τ]; rw [Nat.mul_zero, Nat.add_zero, Nat.zero_mod]
      · apply Fin.ext; dsimp only [gammaLkGrp, τ]
        exact Nat.mod_eq_of_lt (by omega)
    have hcoc := f.cocycle τ τ
    rw [hmul] at hcoc
    dsimp only [pullbackMod, signMod, epsL0, projLToL0, τ] at hcoc
    have hdec : decide (1 % 2 = 1) = true := rfl
    rw [hdec] at hcoc; dsimp only at hcoc
    rw [ab_add_neg A] at hcoc
    exact hcoc
  have hzero : f.toFun (⟨0, hd⟩, ⟨0, by omega⟩) = A.zero := by
    have hcoc := f.cocycle (gammaLkGrp p d hd hp1 hdvd).one (gammaLkGrp p d hd hp1 hdvd).one
    rw [(gammaLkGrp p d hd hp1 hdvd).one_mul,
        (pullbackMod (projLToL0 p d hd hp1 hdvd) (signMod (epsL0 p d hd hp1 hdvd) A)).act_one] at hcoc
    let z : A.Carrier := f.toFun (gammaLkGrp p d hd hp1 hdvd).one
    change z = A.add z z at hcoc
    have h1 := congrArg (A.add (A.neg z)) hcoc
    rw [A.neg_add, ← A.add_assoc, A.neg_add, A.zero_add] at h1
    exact h1.symm
  have heven : ∀ k : Nat, (hlt : 2 * k < 2 * d) → f.toFun (⟨0, hd⟩, ⟨2 * k, hlt⟩) = A.zero := by
    intro k
    induction k with
    | zero => intro _; exact hzero
    | succ k ih =>
      intro hlt
      let g₁ : (gammaLkGrp p d hd hp1 hdvd).Carrier := (⟨0, hd⟩, ⟨2 * k, by omega⟩)
      let g₂ : (gammaLkGrp p d hd hp1 hdvd).Carrier := (⟨0, hd⟩, ⟨2, by omega⟩)
      have hmul : (gammaLkGrp p d hd hp1 hdvd).mul g₁ g₂ = (⟨0, hd⟩, ⟨2 * (k + 1), hlt⟩) := by
        apply Prod.ext
        · apply Fin.ext; dsimp only [gammaLkGrp, g₁, g₂]; rw [Nat.mul_zero, Nat.add_zero, Nat.zero_mod]
        · apply Fin.ext; dsimp only [gammaLkGrp, g₁, g₂]
          have hsum : 2 * k + 2 = 2 * (k + 1) := by omega
          rw [hsum, Nat.mod_eq_of_lt hlt]
      have hcoc := f.cocycle g₁ g₂
      rw [hmul] at hcoc
      dsimp only [pullbackMod, signMod, epsL0, projLToL0, g₁] at hcoc
      have hmod : (2 * k) % 2 = 0 := by omega
      simp only [hmod] at hcoc
      rw [ih (by omega), htau2, A.zero_add] at hcoc
      exact hcoc
  have hb_lt : 2 * (b.val / 2) < 2 * d := by have := b.isLt; omega
  have hb_eq : (a, b) = (⟨0, hd⟩, ⟨2 * (b.val / 2), hb_lt⟩) := by
    apply Prod.ext
    · apply Fin.ext; exact ha0
    · apply Fin.ext; dsimp only; omega
  rw [hb_eq]
  exact heven (b.val / 2) hb_lt

private theorem inflation_iso_of_abIso {G Q : Grp} (pi : GrpHom G Q) (eps : GrpHom Q z2Grp)
    {A B : AbGrp} (e : AbIso A B)
    (hB : IsAbIso (inflationHom pi (signMod eps B))) :
    IsAbIso (inflationHom pi (signMod eps A)) := by
  let eQ := cohom1Iso eps e
  let eG := cohom1Iso (grpHomComp eps pi) e
  have hcomm : ∀ q,
      eG.toHom.toFun ((inflationHom pi (signMod eps A)).toFun q) =
      (inflationHom pi (signMod eps B)).toFun (eQ.toHom.toFun q) := by
    intro q
    induction q using Quot.ind with | _ f => rfl
  constructor
  · intro x y hxy
    have h1 : (inflationHom pi (signMod eps B)).toFun (eQ.toHom.toFun x) =
        (inflationHom pi (signMod eps B)).toFun (eQ.toHom.toFun y) := by
      rw [← hcomm x, ← hcomm y, hxy]
    have h2 := hB.1 h1
    have h3 := congrArg eQ.invHom.toFun h2
    rw [eQ.left_inv, eQ.left_inv] at h3
    exact h3
  · intro y
    rcases hB.2 (eG.toHom.toFun y) with ⟨z, hz⟩
    refine ⟨eQ.invHom.toFun z, ?_⟩
    have h1 := hcomm (eQ.invHom.toFun z)
    rw [eQ.right_inv, hz] at h1
    have h2 := congrArg eG.invHom.toFun h1
    have hL : eG.invHom.toFun (eG.toHom.toFun ((inflationHom pi (signMod eps A)).toFun (eQ.invHom.toFun z))) =
        (inflationHom pi (signMod eps A)).toFun (eQ.invHom.toFun z) := eG.left_inv _
    have hR : eG.invHom.toFun (eG.toHom.toFun y) = y := eG.left_inv y
    rw [hL, hR] at h2
    exact h2

private theorem inflation_iso_prod {G Q : Grp} (pi : GrpHom G Q) (eps : GrpHom Q z2Grp)
    (A B : AbGrp) (hsurj : Function.Surjective pi.toFun)
    (hA : ∀ f : Cocycle1 G (pullbackMod pi (signMod eps A)), ∀ k, InKer pi k → f.toFun k = A.zero)
    (hB : ∀ f : Cocycle1 G (pullbackMod pi (signMod eps B)), ∀ k, InKer pi k → f.toFun k = B.zero) :
    IsAbIso (inflationHom pi (signMod eps (abProd A B))) := by
  apply inflation_iso_of_ker_trivial _ _ hsurj
  intro f k hk
  let f₁ : Cocycle1 G (pullbackMod pi (signMod eps A)) :=
    { toFun := fun g => (f.toFun g).1
      cocycle := fun g h => by
        have hc := congrArg Prod.fst (f.cocycle g h)
        dsimp only [pullbackMod, signMod, abProd] at hc ⊢
        cases hval : eps.toFun (pi.toFun g) <;> rw [hval] at hc <;> exact hc }
  let f₂ : Cocycle1 G (pullbackMod pi (signMod eps B)) :=
    { toFun := fun g => (f.toFun g).2
      cocycle := fun g h => by
        have hc := congrArg Prod.snd (f.cocycle g h)
        dsimp only [pullbackMod, signMod, abProd] at hc ⊢
        cases hval : eps.toFun (pi.toFun g) <;> rw [hval] at hc <;> exact hc }
  exact Prod.ext (hA f₁ k hk) (hB f₂ k hk)

private theorem inflation_ker_trivial_pow {G Q : Grp} (pi : GrpHom G Q) (eps : GrpHom Q z2Grp)
    (A : AbGrp) (m : Nat)
    (hA : ∀ f : Cocycle1 G (pullbackMod pi (signMod eps A)), ∀ k, InKer pi k → f.toFun k = A.zero) :
    ∀ f : Cocycle1 G (pullbackMod pi (signMod eps (abPow A m))), ∀ k, InKer pi k → f.toFun k = (abPow A m).zero := by
  intro f k hk
  funext i
  let fi : Cocycle1 G (pullbackMod pi (signMod eps A)) :=
    { toFun := fun g => f.toFun g i
      cocycle := fun g h => by
        have hc := congrFun (f.cocycle g h) i
        dsimp only [pullbackMod, signMod, abPow] at hc ⊢
        cases hval : eps.toFun (pi.toFun g) <;> rw [hval] at hc <;> exact hc }
  exact hA fi k hk

/-! ## Section 6: Part 4 — Explicit Calculation of `H^1(Gamma_{L_0/k}, Z)` and `H^1(Gamma_{L_0/k}, Z/dZ)` -/

private theorem cocycle_L0_zero {p d : Nat} {hd : 1 ≤ d} {hp1 : 1 ≤ p} {hdvd : d ∣ p * p - 1}
    {A : AbGrp} (f : Cocycle1 (gammaL0kGrp p d hd hp1 hdvd) (signMod (epsL0 p d hd hp1 hdvd) A)) :
    f.toFun (⟨0, hd⟩, ⟨0, by omega⟩) = A.zero := by
  have hcoc := f.cocycle (gammaL0kGrp p d hd hp1 hdvd).one (gammaL0kGrp p d hd hp1 hdvd).one
  rw [(gammaL0kGrp p d hd hp1 hdvd).one_mul,
      (signMod (epsL0 p d hd hp1 hdvd) A).act_one] at hcoc
  let z : A.Carrier := f.toFun (gammaL0kGrp p d hd hp1 hdvd).one
  change z = A.add z z at hcoc
  have h1 := congrArg (A.add (A.neg z)) hcoc
  rw [A.neg_add, ← A.add_assoc, A.neg_add, A.zero_add] at h1
  exact h1.symm

private theorem cocycle_L0_split {p d : Nat} {hd : 1 ≤ d} {hp1 : 1 ≤ p} {hdvd : d ∣ p * p - 1}
    {A : AbGrp} (f : Cocycle1 (gammaL0kGrp p d hd hp1 hdvd) (signMod (epsL0 p d hd hp1 hdvd) A))
    (a : Fin d) :
    f.toFun (a, ⟨1, by omega⟩) =
      A.add (f.toFun (a, ⟨0, by omega⟩)) (f.toFun (⟨0, hd⟩, ⟨1, by omega⟩)) := by
  let g₁ : (gammaL0kGrp p d hd hp1 hdvd).Carrier := (a, ⟨0, by omega⟩)
  let g₂ : (gammaL0kGrp p d hd hp1 hdvd).Carrier := (⟨0, hd⟩, ⟨1, by omega⟩)
  have hmul : (gammaL0kGrp p d hd hp1 hdvd).mul g₁ g₂ = (a, ⟨1, by omega⟩) := by
    apply Prod.ext
    · apply Fin.ext; dsimp only [gammaL0kGrp, g₁, g₂]
      rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
    · apply Fin.ext; rfl
  have hcoc := f.cocycle g₁ g₂
  rw [hmul] at hcoc
  exact hcoc

/-! ### `H^1(Gamma_{L_0/k}, Z) ≅ Z/2Z` -/

private theorem cocycle_L0_int_sigma_zero {p d : Nat} {hd : 1 ≤ d} {hp1 : 1 ≤ p} {hdvd : d ∣ p * p - 1}
    (f : Cocycle1 (gammaL0kGrp p d hd hp1 hdvd) (signMod (epsL0 p d hd hp1 hdvd) intAbGrp))
    (a : Fin d) : f.toFun (a, ⟨0, by omega⟩) = intAbGrp.zero := by
  let F : (gammaL0kGrp p d hd hp1 hdvd).Carrier → Int := f.toFun
  have hpow : ∀ k : Nat, F (⟨(k * a.val) % d, Nat.mod_lt _ hd⟩, ⟨0, by omega⟩) =
      (k : Int) * F (a, ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      have heq : (⟨(0 * a.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = ⟨0, hd⟩ :=
        Fin.ext (by show (0 * a.val) % d = 0; rw [Nat.zero_mul, Nat.zero_mod])
      rw [heq]
      have hz : F (⟨0, hd⟩, ⟨0, by omega⟩) = 0 := cocycle_L0_zero f
      rw [hz]; omega
    | succ k ih =>
      let g₁ : (gammaL0kGrp p d hd hp1 hdvd).Carrier :=
        (⟨(k * a.val) % d, Nat.mod_lt _ hd⟩, ⟨0, by omega⟩)
      let g₂ : (gammaL0kGrp p d hd hp1 hdvd).Carrier := (a, ⟨0, by omega⟩)
      have hmul : (gammaL0kGrp p d hd hp1 hdvd).mul g₁ g₂ =
          (⟨((k + 1) * a.val) % d, Nat.mod_lt _ hd⟩, ⟨0, by omega⟩) := by
        apply Prod.ext
        · apply Fin.ext; dsimp only [gammaL0kGrp, g₁, g₂, frobFactor]
          rw [if_pos rfl, Nat.one_mul, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]
        · apply Fin.ext; rfl
      have hcoc : F (⟨((k + 1) * a.val) % d, Nat.mod_lt _ hd⟩, ⟨0, by omega⟩) = F g₁ + F g₂ := by
        have hc := f.cocycle g₁ g₂
        rw [hmul] at hc
        exact hc
      rw [hcoc, ih, Int.natCast_add, Int.add_mul]
      change (k : Int) * F (a, ⟨0, by omega⟩) + F (a, ⟨0, by omega⟩) =
        (k : Int) * F (a, ⟨0, by omega⟩) + 1 * F (a, ⟨0, by omega⟩)
      rw [Int.one_mul]
  have hd_eq := hpow d
  have hmod0 : (d * a.val) % d = 0 := Nat.mul_mod_right d a.val
  have h0 : F (⟨(d * a.val) % d, Nat.mod_lt _ hd⟩, ⟨0, by omega⟩) = 0 := by
    have heq : (⟨(d * a.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = ⟨0, hd⟩ := Fin.ext hmod0
    rw [heq]; exact cocycle_L0_zero f
  rw [h0] at hd_eq
  have hdpos : (d : Int) ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp hd_eq.symm with h | h
  · exact absurd h hdpos
  · exact h

private def cohom1_L0_int_iso (p d : Nat) (hd : 1 ≤ d) (hp1 : 1 ≤ p) (hdvd : d ∣ p * p - 1) :
    AbIso (cohom1AbGrp (gammaL0kGrp p d hd hp1 hdvd) (signMod (epsL0 p d hd hp1 hdvd) intAbGrp))
      (zmodAbGrp 2 (by omega)) where
  toHom :=
    { toFun := Quot.lift
        (fun f =>
          let v : Int := f.toFun (⟨0, hd⟩, ⟨1, by omega⟩)
          ⟨Int.toNat (v % 2), by
            have hge : 0 ≤ v % 2 := Int.emod_nonneg _ (by omega)
            have hlt : v % 2 < 2 := Int.emod_lt_of_pos _ (by omega)
            omega⟩)
        (fun f₁ f₂ ⟨m, hm⟩ => by
          apply Fin.ext; dsimp only
          let v₁ : Int := f₁.toFun (⟨0, hd⟩, ⟨1, by omega⟩)
          let v₂ : Int := f₂.toFun (⟨0, hd⟩, ⟨1, by omega⟩)
          let mi : Int := m
          have h : v₁ + (-v₂) = (-mi) + (-mi) := hm (⟨0, hd⟩, ⟨1, by omega⟩)
          have hdiff : v₁ = v₂ + (-mi) * 2 := by omega
          change Int.toNat (v₁ % 2) = Int.toNat (v₂ % 2)
          rw [hdiff, Int.add_mul_emod_self_right])
      map_add := fun a b => by
        induction a using Quot.ind with | _ f₁ =>
        induction b using Quot.ind with | _ f₂ =>
        apply Fin.ext; dsimp only [cohom1AbGrp, cocycleAdd, zmodAbGrp, signMod, intAbGrp]
        exact int_emod_toNat_add (f₁.toFun (⟨0, hd⟩, ⟨1, by omega⟩)) (f₂.toFun (⟨0, hd⟩, ⟨1, by omega⟩)) 2 (by omega) }
  invHom :=
    { toFun := fun r =>
        Quot.mk _ {
          toFun := fun g => if g.2.val = 1 then (r.val : Int) else (0 : Int)
          cocycle := fun g h => by
            dsimp only [gammaL0kGrp, signMod, epsL0, intAbGrp]
            have hg : g.2.val = 0 ∨ g.2.val = 1 := by omega
            have hh : h.2.val = 0 ∨ h.2.val = 1 := by omega
            rcases hg with hg0 | hg1 <;> rcases hh with hh0 | hh1
            · simp [hg0, hh0]
            · simp [hg0, hh1]
            · simp only [hg1, hh0, Nat.add_zero, decide_true, ↓reduceIte]
              change (r.val : Int) = (r.val : Int) + -(0 : Int); omega
            · simp only [hg1, hh1, decide_true, ↓reduceIte]
              change (if (1 + 1) % 2 = 1 then (r.val : Int) else (0 : Int)) = (r.val : Int) + -(r.val : Int)
              rw [if_neg (by omega)]; omega
        }
      map_add := fun r₁ r₂ => by
        apply Quot.sound
        refine ⟨(((r₁.val + r₂.val) / 2 : Nat) : Int), fun g => ?_⟩
        dsimp only [cocycleAdd, signMod, epsL0, zmodAbGrp, intAbGrp]
        have hg : g.2.val = 0 ∨ g.2.val = 1 := by omega
        rcases hg with hg0 | hg1
        · simp only [hg0]
          change (0 : Int) + -((0 : Int) + (0 : Int)) =
            (((r₁.val + r₂.val) / 2 : Nat) : Int) + -(((r₁.val + r₂.val) / 2 : Nat) : Int)
          omega
        · simp only [hg1, ↓reduceIte, decide_true]
          have hr1 := r₁.isLt; have hr2 := r₂.isLt
          change (((r₁.val + r₂.val) % 2 : Nat) : Int) + -((r₁.val : Int) + (r₂.val : Int)) =
            -(((r₁.val + r₂.val) / 2 : Nat) : Int) + -(((r₁.val + r₂.val) / 2 : Nat) : Int)
          omega }
  left_inv q := by
    induction q using Quot.ind with | _ f =>
    apply Quot.sound
    let F : (gammaL0kGrp p d hd hp1 hdvd).Carrier → Int := f.toFun
    let v : Int := F (⟨0, hd⟩, ⟨1, by omega⟩)
    refine ⟨v / 2, fun g => ?_⟩
    dsimp only [signMod, epsL0, intAbGrp]
    have hg : g.2.val = 0 ∨ g.2.val = 1 := by omega
    rcases hg with hg0 | hg1
    · have hg_eq : g = (g.1, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext hg0)
      rw [hg_eq]
      have hz : F (g.1, ⟨0, by omega⟩) = 0 := cocycle_L0_int_sigma_zero f g.1
      change (0 : Int) + -F (g.1, ⟨0, by omega⟩) = (v / 2) + -(v / 2)
      rw [hz]; omega
    · have hg_eq : g = (g.1, ⟨1, by omega⟩) := Prod.ext rfl (Fin.ext hg1)
      rw [hg_eq]
      have hsp := cocycle_L0_split f g.1
      have hz : F (g.1, ⟨0, by omega⟩) = 0 := cocycle_L0_int_sigma_zero f g.1
      have hfg : F (g.1, ⟨1, by omega⟩) = v := by
        change F (g.1, ⟨1, by omega⟩) = F (⟨0, hd⟩, ⟨1, by omega⟩)
        rw [show F (g.1, ⟨1, by omega⟩) = F (g.1, ⟨0, by omega⟩) + F (⟨0, hd⟩, ⟨1, by omega⟩) from hsp]
        rw [hz]; omega
      change ((Int.toNat (v % 2) : Nat) : Int) + -F (g.1, ⟨1, by omega⟩) = -(v / 2) + -(v / 2)
      rw [hfg]
      have hdiv := Int.mul_ediv_add_emod v 2
      have hge : 0 ≤ v % 2 := Int.emod_nonneg _ (by omega)
      omega
  right_inv r := by
    apply Fin.ext; dsimp only
    have hr := r.isLt
    change Int.toNat (((if (1 : Nat) = 1 then (r.val : Int) else 0) % 2)) = r.val
    rw [if_pos rfl]
    have he : ((r.val : Int)) % 2 = (r.val : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [he]; omega

/-! ### `H^1(Gamma_{L_0/k}, Z/dZ)` for `d ∈ {3, 4}` -/

private theorem cocycle_L0_zmod_formula {p d : Nat} {hd : 1 ≤ d} {hd2 : 1 < d}
    {hp1 : 1 ≤ p} {hdvd : d ∣ p * p - 1}
    (f : Cocycle1 (gammaL0kGrp p d hd hp1 hdvd) (signMod (epsL0 p d hd hp1 hdvd) (zmodAbGrp d hd))) :
    (∀ a : Fin d, (f.toFun (a, ⟨0, by omega⟩)).val =
      (a.val * (f.toFun (⟨1, hd2⟩, ⟨0, by omega⟩)).val) % d) ∧
    ((p + 1) * (f.toFun (⟨1, hd2⟩, ⟨0, by omega⟩)).val) % d = 0 := by
  let σ : (gammaL0kGrp p d hd hp1 hdvd).Carrier := (⟨1, hd2⟩, ⟨0, by omega⟩)
  let u := (f.toFun σ).val
  have hpow : ∀ k : Nat, (f.toFun (⟨k % d, Nat.mod_lt _ hd⟩, ⟨0, by omega⟩)).val = (k * u) % d := by
    intro k
    induction k with
    | zero =>
      have hz := cocycle_L0_zero f
      have hval : (f.toFun (⟨0, hd⟩, ⟨0, by omega⟩)).val = 0 := congrArg Fin.val hz
      simpa using hval
    | succ k ih =>
      let g₁ : (gammaL0kGrp p d hd hp1 hdvd).Carrier := (⟨k % d, Nat.mod_lt _ hd⟩, ⟨0, by omega⟩)
      have hmul : (gammaL0kGrp p d hd hp1 hdvd).mul g₁ σ =
          (⟨(k + 1) % d, Nat.mod_lt _ hd⟩, ⟨0, by omega⟩) := by
        apply Prod.ext
        · apply Fin.ext; dsimp only [gammaL0kGrp, g₁, σ, frobFactor]
          rw [if_pos rfl, Nat.one_mul, Nat.mod_add_mod]
        · apply Fin.ext; rfl
      have hcoc := congrArg Fin.val (f.cocycle g₁ σ)
      rw [hmul] at hcoc
      dsimp only [signMod, epsL0, zmodAbGrp, g₁] at hcoc
      have hdec0 : decide ((0 : Nat) = 1) = false := rfl
      rw [hdec0] at hcoc; dsimp only at hcoc
      rw [hcoc, ih, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]
  have ha_form : ∀ a : Fin d, (f.toFun (a, ⟨0, by omega⟩)).val = (a.val * u) % d := by
    intro a
    have h := hpow a.val
    have heq : (⟨a.val % d, Nat.mod_lt _ hd⟩ : Fin d) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [heq] at h
    exact h
  refine ⟨ha_form, ?_⟩
  let τ : (gammaL0kGrp p d hd hp1 hdvd).Carrier := (⟨0, hd⟩, ⟨1, by omega⟩)
  have hrel : (gammaL0kGrp p d hd hp1 hdvd).mul τ σ =
      (gammaL0kGrp p d hd hp1 hdvd).mul (⟨p % d, Nat.mod_lt _ hd⟩, ⟨0, by omega⟩) τ := by
    apply Prod.ext
    · apply Fin.ext; dsimp only [gammaL0kGrp, τ, σ, frobFactor]
      rw [if_neg (by omega), Nat.zero_add, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.mod_mod]
    · apply Fin.ext; rfl
  have h1 := f.cocycle τ σ
  have h2 := f.cocycle (⟨p % d, Nat.mod_lt _ hd⟩, ⟨0, by omega⟩) τ
  rw [hrel] at h1
  have heq := congrArg Fin.val (h1.symm.trans h2)
  dsimp only [signMod, epsL0, zmodAbGrp, τ] at heq
  have hdec1 : decide ((1 : Nat) = 1) = true := rfl
  have hdec0 : decide ((0 : Nat) = 1) = false := rfl
  rw [hdec1, hdec0] at heq; dsimp only at heq
  rw [hpow p] at heq
  have hu_lt := (f.toFun σ).isLt
  have hadd : ((f.toFun τ).val + (d - u % d) % d + u) % d =
      ((p * u) % d + (f.toFun τ).val + u) % d := by
    calc ((f.toFun τ).val + (d - u % d) % d + u) % d
        = (((f.toFun τ).val + (d - u % d) % d) % d + u) % d := by rw [Nat.mod_add_mod]
      _ = (((p * u) % d + (f.toFun τ).val) % d + u) % d := by rw [heq]
      _ = ((p * u) % d + (f.toFun τ).val + u) % d := by rw [Nat.mod_add_mod]
  have hlhs : ((f.toFun τ).val + (d - u % d) % d + u) % d = (f.toFun τ).val % d := by
    rw [Nat.mod_eq_of_lt hu_lt]
    calc ((f.toFun τ).val + (d - u) % d + u) % d
        = ((f.toFun τ).val + (d - u) + u) % d := by
          simp only [Nat.add_mod, Nat.mod_mod]
      _ = ((f.toFun τ).val + d) % d := by congr 1; omega
      _ = (f.toFun τ).val % d := Nat.add_mod_right _ d
  have hrhs : ((p * u) % d + (f.toFun τ).val + u) % d =
      (((p + 1) * u) % d + (f.toFun τ).val % d) % d := by
    calc ((p * u) % d + (f.toFun τ).val + u) % d
        = ((p * u) % d + u + (f.toFun τ).val) % d := by congr 1; omega
      _ = (p * u + u + (f.toFun τ).val) % d := by
          rw [Nat.add_assoc, Nat.mod_add_mod, ← Nat.add_assoc]
      _ = ((p + 1) * u + (f.toFun τ).val) % d := by rw [Nat.add_mul, Nat.one_mul]
      _ = (((p + 1) * u) % d + (f.toFun τ).val % d) % d := Nat.add_mod _ _ d
  rw [hlhs, hrhs] at hadd
  have hr : ((p + 1) * u) % d < d := Nat.mod_lt _ hd
  have hs : (f.toFun τ).val % d < d := Nat.mod_lt _ hd
  generalize ((p + 1) * u) % d = r at hadd hr ⊢
  generalize (f.toFun τ).val % d = s at hadd hs
  by_cases hlt' : r + s < d
  · rw [Nat.mod_eq_of_lt hlt'] at hadd; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd; omega

private def mkZmodCocycle {p d : Nat} (hd : 1 ≤ d) (hp1 : 1 ≤ p) (hdvd : d ∣ p * p - 1)
    (u v : Nat) (hpu : ((p + 1) * u) % d = 0) :
    Cocycle1 (gammaL0kGrp p d hd hp1 hdvd) (signMod (epsL0 p d hd hp1 hdvd) (zmodAbGrp d hd)) where
  toFun g := ⟨(g.1.val * u + g.2.val * v) % d, Nat.mod_lt _ hd⟩
  cocycle x y := by
    apply Fin.ext; dsimp only [gammaL0kGrp, signMod, epsL0, zmodAbGrp]
    have hx : x.2.val = 0 ∨ x.2.val = 1 := by omega
    have hy : y.2.val = 0 ∨ y.2.val = 1 := by omega
    rcases hx with hx0 | hx1
    · dsimp only [frobFactor]
      rw [hx0, if_pos rfl, Nat.one_mul, Nat.zero_add, Nat.zero_mul, Nat.add_zero,
          Nat.mod_eq_of_lt y.2.isLt]
      have hdec0 : decide ((0 : Nat) = 1) = false := rfl
      rw [hdec0]; dsimp only
      calc (((x.1.val + y.1.val) % d) * u + y.2.val * v) % d
          = ((x.1.val + y.1.val) * u + y.2.val * v) % d := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = (x.1.val * u + (y.1.val * u + y.2.val * v)) % d := by
            rw [Nat.add_mul, Nat.add_assoc]
        _ = ((x.1.val * u) % d + (y.1.val * u + y.2.val * v) % d) % d := by
            simp only [Nat.add_mod, Nat.mod_mod]
    · dsimp only [frobFactor]
      rw [hx1, if_neg (by omega), Nat.one_mul]
      have hdec1 : decide ((1 : Nat) = 1) = true := rfl
      rw [hdec1]; dsimp only
      have hpu_sub : ∀ k : Nat, ((p * k) * u + k * u) % d = 0 := by
        intro k
        have h1 : (p * k) * u + k * u = k * ((p + 1) * u) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_comm p k, Nat.mul_assoc]
        rw [h1, Nat.mul_mod, hpu, Nat.mul_zero, Nat.zero_mod]
      have hmod_cancel : ∀ A B : Nat, (A + B) % d = 0 →
          (A % d) = (d - B % d) % d := by
        intro A B hAB
        have h1 : (A % d + B % d) % d = 0 := by rw [← Nat.add_mod]; exact hAB
        have hA : A % d < d := Nat.mod_lt _ hd
        have hB : B % d < d := Nat.mod_lt _ hd
        generalize A % d = r at h1 hA ⊢
        generalize B % d = s at h1 hB ⊢
        by_cases hs0 : s = 0
        · subst hs0; rw [Nat.add_zero, Nat.mod_eq_of_lt hA] at h1
          rw [Nat.sub_zero, Nat.mod_self]; exact h1
        · rw [Nat.mod_eq_of_lt (by omega)]
          by_cases hlt : r + s < d
          · rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      rcases hy with hy0 | hy1
      · rw [hy0, Nat.add_zero, Nat.zero_mul, Nat.add_zero]
        have h1 : (1 % 2) * v = v := by simp
        rw [h1]
        have hneg : (p * y.1.val * u) % d = (d - (y.1.val * u) % d) % d :=
          hmod_cancel _ _ (hpu_sub y.1.val)
        calc (((x.1.val + p * y.1.val) % d) * u + v) % d
            = ((x.1.val + p * y.1.val) * u + v) % d := by
              rw [Nat.add_mod, Nat.mul_mod ((x.1.val + p * y.1.val) % d), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          _ = (x.1.val * u + v + p * y.1.val * u) % d := by
              congr 1; rw [Nat.add_mul]; omega
          _ = (x.1.val * u + v + (p * y.1.val * u) % d) % d := by
              rw [Nat.add_mod_mod]
          _ = (x.1.val * u + v + (d - (y.1.val * u) % d) % d) % d := by rw [hneg]
          _ = ((x.1.val * u + v) % d + (d - ((y.1.val * u) % d) % d) % d) % d := by
              simp only [Nat.add_mod, Nat.mod_mod]
      · rw [hy1, Nat.one_mul]
        have h2 : (1 + 1) % 2 = 0 := rfl
        rw [h2, Nat.zero_mul, Nat.add_zero]
        have hneg : (p * y.1.val * u) % d = (d - (y.1.val * u) % d) % d :=
          hmod_cancel _ _ (hpu_sub y.1.val)
        have hv_cancel : (v + (d - (y.1.val * u + v) % d) % d) % d =
            (d - (y.1.val * u) % d) % d := by
          apply hmod_cancel
          have hsum : v + (d - (y.1.val * u + v) % d) % d + y.1.val * u =
              (y.1.val * u + v) + (d - (y.1.val * u + v) % d) % d := by omega
          rw [hsum]
          have hlt : (y.1.val * u + v) % d < d := Nat.mod_lt _ hd
          calc ((y.1.val * u + v) + (d - (y.1.val * u + v) % d) % d) % d
              = ((y.1.val * u + v) % d + (d - (y.1.val * u + v) % d)) % d := by
                simp only [Nat.add_mod, Nat.mod_mod]
            _ = d % d := by congr 1; omega
            _ = 0 := Nat.mod_self d
        calc (((x.1.val + p * y.1.val) % d) * u) % d
            = ((x.1.val + p * y.1.val) * u) % d := by
              rw [Nat.mul_mod ((x.1.val + p * y.1.val) % d), Nat.mod_mod, ← Nat.mul_mod]
          _ = (x.1.val * u + p * y.1.val * u) % d := by rw [Nat.add_mul]
          _ = (x.1.val * u + (p * y.1.val * u) % d) % d := by rw [Nat.add_mod_mod]
          _ = (x.1.val * u + (d - (y.1.val * u) % d) % d) % d := by rw [hneg]
          _ = (x.1.val * u + (v + (d - (y.1.val * u + v) % d) % d) % d) % d := by rw [← hv_cancel]
          _ = (x.1.val * u + (v + (d - (y.1.val * u + v) % d) % d)) % d := by rw [Nat.add_mod_mod]
          _ = (x.1.val * u + v + (d - (y.1.val * u + v) % d) % d) % d := by rw [Nat.add_assoc]
          _ = ((x.1.val * u + v) % d + (d - ((y.1.val * u + v) % d) % d) % d) % d := by
              rw [Nat.mod_add_mod, Nat.mod_mod]

/-! ### Four Cases for `H^1(Gamma_{L_0/k}, Z/dZ)` -/

private def cohom1_L0_zmod3_p1 (p : Nat) (hp1 : 1 ≤ p) (hdvd : 3 ∣ p * p - 1) (hp3 : p % 3 = 1) :
    AbIso (cohom1AbGrp (gammaL0kGrp p 3 (by omega) hp1 hdvd)
        (signMod (epsL0 p 3 (by omega) hp1 hdvd) (zmodAbGrp 3 (by omega))))
      (zmodAbGrp 1 (by omega)) where
  toHom := ⟨fun _ => ⟨0, by omega⟩, fun _ _ => rfl⟩
  invHom := ⟨fun _ => (cohom1AbGrp _ _).zero, fun _ _ => by
    dsimp only [cohom1AbGrp, zmodAbGrp]; apply congrArg (Quot.mk _); rfl⟩
  left_inv q := by
    induction q using Quot.ind with | _ f =>
    apply Quot.sound
    have ⟨hform, hpu⟩ := cocycle_L0_zmod_formula (hd2 := by omega) f
    have hu0 : (f.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).val = 0 := by
      let u := (f.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).val
      have hlt : u < 3 := (f.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).isLt
      have hmod : (p + 1) % 3 = 2 := by omega
      have h1 : (2 * u) % 3 = ((p + 1) * u) % 3 := by
        rw [Nat.mul_mod (p + 1), hmod, Nat.mul_mod_mod]
      have h2 : (2 * u) % 3 = 0 := by rw [h1]; exact hpu
      omega
    let v := (f.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).val
    have hv_lt := (f.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).isLt
    refine ⟨⟨(3 - v) % 3, by omega⟩, fun g => ?_⟩
    apply Fin.ext; dsimp only [cocycleZero, signMod, epsL0, zmodAbGrp]
    have hg : g.2.val = 0 ∨ g.2.val = 1 := by omega
    rcases hg with hg0 | hg1
    · have hg_eq : g = (g.1, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext hg0)
      have hdec0 : decide ((0 : Nat) = 1) = false := rfl
      rw [hg_eq, hdec0]; dsimp only
      have h0 := hform g.1
      rw [hu0, Nat.mul_zero, Nat.zero_mod] at h0
      rw [h0]; omega
    · have hg_eq : g = (g.1, ⟨1, by omega⟩) := Prod.ext rfl (Fin.ext hg1)
      have hdec1 : decide ((1 : Nat) = 1) = true := rfl
      rw [hg_eq, hdec1]; dsimp only
      have hsp := congrArg Fin.val (cocycle_L0_split f g.1)
      dsimp only [zmodAbGrp] at hsp
      have h0 := hform g.1
      rw [hu0, Nat.mul_zero, Nat.zero_mod] at h0
      rw [hsp, h0]; omega
  right_inv r := by apply Fin.ext; have := r.isLt; omega

private def cohom1_L0_zmod3_p2 (p : Nat) (hp1 : 1 ≤ p) (hdvd : 3 ∣ p * p - 1) (hp3 : p % 3 = 2) :
    AbIso (cohom1AbGrp (gammaL0kGrp p 3 (by omega) hp1 hdvd)
        (signMod (epsL0 p 3 (by omega) hp1 hdvd) (zmodAbGrp 3 (by omega))))
      (zmodAbGrp 3 (by omega)) where
  toHom :=
    { toFun := Quot.lift
        (fun f => f.toFun (⟨1, by omega⟩, ⟨0, by omega⟩))
        (fun f₁ f₂ ⟨m, hm⟩ => by
          have h := congrArg Fin.val (hm (⟨1, by omega⟩, ⟨0, by omega⟩))
          dsimp only [signMod, epsL0, zmodAbGrp] at h
          have hdec0 : decide ((0 : Nat) = 1) = false := rfl
          rw [hdec0] at h; dsimp only at h
          have hm_lt := m.isLt
          have h1 := (f₁.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).isLt
          have h2 := (f₂.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).isLt
          apply Fin.ext; omega)
      map_add := fun a b => by
        induction a using Quot.ind with | _ f₁ =>
        induction b using Quot.ind with | _ f₂ => rfl }
  invHom :=
    { toFun := fun u =>
        Quot.mk _ (mkZmodCocycle (by omega) hp1 hdvd u.val 0 (by
          have : (p + 1) % 3 = 0 := by omega
          rw [Nat.mul_mod, this, Nat.zero_mul, Nat.zero_mod]))
      map_add := fun u₁ u₂ => by
        apply congrArg (Quot.mk _)
        simp only [cocycleAdd, mkZmodCocycle, zmodAbGrp, signMod, Cocycle1.mk.injEq]
        funext g; apply Fin.ext; dsimp only
        simp only [Nat.mul_zero, Nat.add_zero]
        calc (g.1.val * ((u₁.val + u₂.val) % 3)) % 3
            = (g.1.val * (u₁.val + u₂.val)) % 3 := by simp only [Nat.mul_mod, Nat.mod_mod]
          _ = (g.1.val * u₁.val + g.1.val * u₂.val) % 3 := by rw [Nat.mul_add]
          _ = ((g.1.val * u₁.val) % 3 + (g.1.val * u₂.val) % 3) % 3 := by
              simp only [Nat.add_mod, Nat.mod_mod] }
  left_inv q := by
    induction q using Quot.ind with | _ f =>
    apply Quot.sound
    have ⟨hform, _⟩ := cocycle_L0_zmod_formula (hd2 := by omega) f
    let u := (f.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).val
    let v := (f.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).val
    have hv_lt := (f.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).isLt
    refine ⟨⟨(3 - v) % 3, by omega⟩, fun g => ?_⟩
    apply Fin.ext; dsimp only [mkZmodCocycle, signMod, epsL0, zmodAbGrp]
    have hg : g.2.val = 0 ∨ g.2.val = 1 := by omega
    rcases hg with hg0 | hg1
    · have hg_eq : g = (g.1, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext hg0)
      have hdec0 : decide ((0 : Nat) = 1) = false := rfl
      rw [hg_eq, hdec0]; dsimp only
      simp only [Nat.mul_zero, Nat.add_zero]
      have h0 := hform g.1
      rw [h0]; omega
    · have hg_eq : g = (g.1, ⟨1, by omega⟩) := Prod.ext rfl (Fin.ext hg1)
      have hdec1 : decide ((1 : Nat) = 1) = true := rfl
      rw [hg_eq, hdec1]; dsimp only
      simp only [Nat.mul_zero, Nat.add_zero]
      have hsp := congrArg Fin.val (cocycle_L0_split f g.1)
      dsimp only [zmodAbGrp] at hsp
      have h0 := hform g.1
      rw [hsp, h0]
      have hr : (g.1.val * u) % 3 < 3 := Nat.mod_lt _ (by omega)
      generalize (g.1.val * u) % 3 = r at hr ⊢
      omega
  right_inv u := by
    apply Fin.ext; dsimp only [mkZmodCocycle]
    rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt u.isLt]

private theorem mod4_cancel_fin : ∀ (a b : Fin 4) (s1 s2 : Fin 2),
    (((a.val + b.val) % 4 + (s1.val + s2.val) % 2) % 4 +
      (4 - ((a.val + s1.val) % 4 + (b.val + s2.val) % 4) % 4 % 4) % 4) % 4 =
    ((4 - ((s1.val + s2.val) / 2) % 4 % 4) % 4 + (4 - ((s1.val + s2.val) / 2) % 4 % 4) % 4) % 4 := by
  decide

private theorem mod4_left_inv_fin : ∀ (r v : Fin 4),
    ((r.val + v.val % 2) % 4 + (4 - (r.val + v.val) % 4 % 4) % 4) % 4 =
    ((4 - (v.val / 2) % 4 % 4) % 4 + (4 - (v.val / 2) % 4 % 4) % 4) % 4 := by
  decide

private theorem mod4_cancel_aux (A B s1 s2 : Nat) (hs1 : s1 < 2) (hs2 : s2 < 2) :
    (((A + B) % 4 + (s1 + s2) % 2) % 4 +
      (4 - ((A + s1) % 4 + (B + s2) % 4) % 4 % 4) % 4) % 4 =
    ((4 - ((s1 + s2) / 2) % 4 % 4) % 4 + (4 - ((s1 + s2) / 2) % 4 % 4) % 4) % 4 := by
  have h1 : (A + B) % 4 = (A % 4 + B % 4) % 4 := Nat.add_mod A B 4
  have h2 : (A + s1) % 4 = (A % 4 + s1) % 4 := by rw [Nat.mod_add_mod]
  have h3 : (B + s2) % 4 = (B % 4 + s2) % 4 := by rw [Nat.mod_add_mod]
  rw [h1, h2, h3]
  exact mod4_cancel_fin ⟨A % 4, Nat.mod_lt _ (by omega)⟩ ⟨B % 4, Nat.mod_lt _ (by omega)⟩
    ⟨s1, hs1⟩ ⟨s2, hs2⟩

private def cohom1_L0_zmod4_p1_toHom (p : Nat) (hp1 : 1 ≤ p) (hdvd : 4 ∣ p * p - 1) (hp4 : p % 4 = 1) :
    AbHom (cohom1AbGrp (gammaL0kGrp p 4 (by omega) hp1 hdvd)
        (signMod (epsL0 p 4 (by omega) hp1 hdvd) (zmodAbGrp 4 (by omega))))
      (abProd (zmodAbGrp 2 (by omega)) (zmodAbGrp 2 (by omega))) :=
    { toFun := Quot.lift
        (fun f =>
          (⟨(f.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).val / 2, by
            have := (f.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).isLt; omega⟩,
           ⟨(f.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).val % 2, Nat.mod_lt _ (by omega)⟩))
        (fun f₁ f₂ ⟨m, hm⟩ => by
          apply Prod.ext
          · apply Fin.ext; dsimp only
            have h := congrArg Fin.val (hm (⟨1, by omega⟩, ⟨0, by omega⟩))
            dsimp only [signMod, epsL0, zmodAbGrp] at h
            have hdec0 : decide ((0 : Nat) = 1) = false := rfl
            rw [hdec0] at h; dsimp only at h
            have hm_lt := m.isLt
            have h1 := (f₁.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).isLt
            have h2 := (f₂.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).isLt
            omega
          · apply Fin.ext; dsimp only
            have h := congrArg Fin.val (hm (⟨0, by omega⟩, ⟨1, by omega⟩))
            dsimp only [signMod, epsL0, zmodAbGrp] at h
            have hdec1 : decide ((1 : Nat) = 1) = true := rfl
            rw [hdec1] at h; dsimp only at h
            have hm_lt := m.isLt
            have h1 := (f₁.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).isLt
            have h2 := (f₂.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).isLt
            omega)
      map_add := fun a b => by
        induction a using Quot.ind with | _ f₁ =>
        induction b using Quot.ind with | _ f₂ =>
        have ⟨_, hpu₁⟩ := cocycle_L0_zmod_formula (hd2 := by omega) f₁
        have ⟨_, hpu₂⟩ := cocycle_L0_zmod_formula (hd2 := by omega) f₂
        have hu1_even : (f₁.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).val % 2 = 0 := by
          let u := (f₁.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).val
          have hlt : u < 4 := (f₁.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).isLt
          have hmod : (p + 1) % 4 = 2 := by omega
          have h1 : (2 * u) % 4 = ((p + 1) * u) % 4 := by
            rw [Nat.mul_mod (p + 1), hmod, Nat.mul_mod_mod]
          have h2 : (2 * u) % 4 = 0 := by rw [h1]; exact hpu₁
          omega
        have hu2_even : (f₂.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).val % 2 = 0 := by
          let u := (f₂.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).val
          have hlt : u < 4 := (f₂.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).isLt
          have hmod : (p + 1) % 4 = 2 := by omega
          have h1 : (2 * u) % 4 = ((p + 1) * u) % 4 := by
            rw [Nat.mul_mod (p + 1), hmod, Nat.mul_mod_mod]
          have h2 : (2 * u) % 4 = 0 := by rw [h1]; exact hpu₂
          omega
        apply Prod.ext
        · apply Fin.ext; dsimp only [cohom1AbGrp, cocycleAdd, abProd, zmodAbGrp, signMod]
          have h1 := (f₁.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).isLt
          have h2 := (f₂.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).isLt
          omega
        · apply Fin.ext; dsimp only [cohom1AbGrp, cocycleAdd, abProd, zmodAbGrp, signMod]
          have h1 := (f₁.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).isLt
          have h2 := (f₂.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).isLt
          omega }

private def cohom1_L0_zmod4_p1_invHom (p : Nat) (hp1 : 1 ≤ p) (hdvd : 4 ∣ p * p - 1) (hp4 : p % 4 = 1) :
    AbHom (abProd (zmodAbGrp 2 (by omega)) (zmodAbGrp 2 (by omega)))
      (cohom1AbGrp (gammaL0kGrp p 4 (by omega) hp1 hdvd)
        (signMod (epsL0 p 4 (by omega) hp1 hdvd) (zmodAbGrp 4 (by omega)))) :=
    { toFun := fun r =>
        Quot.mk _ (mkZmodCocycle (by omega) hp1 hdvd (2 * r.1.val) r.2.val (by
          have hmod : (p + 1) % 4 = 2 := by omega
          have hr1 := r.1.isLt
          rw [Nat.mul_mod, hmod]; omega))
      map_add := fun r₁ r₂ => by
        apply Quot.sound
        refine ⟨⟨((r₁.2.val + r₂.2.val) / 2) % 4, Nat.mod_lt _ (by omega)⟩, fun g => ?_⟩
        apply Fin.ext; dsimp only [cocycleAdd, mkZmodCocycle, signMod, epsL0, abProd, zmodAbGrp]
        have hr1 := r₁.1.isLt; have hr2 := r₂.1.isLt
        have hs1 := r₁.2.isLt; have hs2 := r₂.2.isLt
        have h1 : (g.1.val * (2 * ((r₁.1.val + r₂.1.val) % 2))) % 4 =
            ((g.1.val * (2 * r₁.1.val)) % 4 + (g.1.val * (2 * r₂.1.val)) % 4) % 4 := by
          have h2 : (2 * ((r₁.1.val + r₂.1.val) % 2)) % 4 = (2 * r₁.1.val + 2 * r₂.1.val) % 4 := by omega
          calc (g.1.val * (2 * ((r₁.1.val + r₂.1.val) % 2))) % 4
              = (g.1.val * ((2 * ((r₁.1.val + r₂.1.val) % 2)) % 4)) % 4 := by
                simp only [Nat.mul_mod, Nat.mod_mod]
            _ = (g.1.val * ((2 * r₁.1.val + 2 * r₂.1.val) % 4)) % 4 := by rw [h2]
            _ = (g.1.val * (2 * r₁.1.val) + g.1.val * (2 * r₂.1.val)) % 4 := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
            _ = ((g.1.val * (2 * r₁.1.val)) % 4 + (g.1.val * (2 * r₂.1.val)) % 4) % 4 := by
                simp only [Nat.add_mod, Nat.mod_mod]
        have hg : g.2.val = 0 ∨ g.2.val = 1 := by omega
        rcases hg with hg0 | hg1
        · have hdec0 : decide ((0 : Nat) = 1) = false := rfl
          rw [hg0, hdec0]; dsimp only
          simp only [Nat.zero_mul, Nat.add_zero]
          rw [h1]; omega
        · have hdec1 : decide ((1 : Nat) = 1) = true := rfl
          rw [hg1, hdec1]; dsimp only
          simp only [Nat.one_mul]
          have hA : (g.1.val * (2 * r₁.1.val) + r₁.2.val) % 4 =
              ((g.1.val * (2 * r₁.1.val)) % 4 + r₁.2.val) % 4 := by rw [Nat.mod_add_mod]
          have hB : (g.1.val * (2 * r₂.1.val) + r₂.2.val) % 4 =
              ((g.1.val * (2 * r₂.1.val)) % 4 + r₂.2.val) % 4 := by rw [Nat.mod_add_mod]
          have hC : (g.1.val * (2 * ((r₁.1.val + r₂.1.val) % 2)) + (r₁.2.val + r₂.2.val) % 2) % 4 =
              (((g.1.val * (2 * r₁.1.val)) % 4 + (g.1.val * (2 * r₂.1.val)) % 4) % 4 +
                (r₁.2.val + r₂.2.val) % 2) % 4 := by
            rw [Nat.add_mod, h1, Nat.add_mod_mod]
          rw [hA, hB, hC]
          exact mod4_cancel_aux _ _ r₁.2.val r₂.2.val hs1 hs2 }

private def cohom1_L0_zmod4_p1 (p : Nat) (hp1 : 1 ≤ p) (hdvd : 4 ∣ p * p - 1) (hp4 : p % 4 = 1) :
    AbIso (cohom1AbGrp (gammaL0kGrp p 4 (by omega) hp1 hdvd)
        (signMod (epsL0 p 4 (by omega) hp1 hdvd) (zmodAbGrp 4 (by omega))))
      (abProd (zmodAbGrp 2 (by omega)) (zmodAbGrp 2 (by omega))) where
  toHom := cohom1_L0_zmod4_p1_toHom p hp1 hdvd hp4
  invHom := cohom1_L0_zmod4_p1_invHom p hp1 hdvd hp4
  left_inv q := by
    dsimp only [cohom1_L0_zmod4_p1_toHom, cohom1_L0_zmod4_p1_invHom]
    induction q using Quot.ind with | _ f =>
    apply Quot.sound
    have ⟨hform, hpu⟩ := cocycle_L0_zmod_formula (hd2 := by omega) f
    let u := (f.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).val
    let v := (f.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).val
    have hu_lt := (f.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).isLt
    have hv_lt := (f.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).isLt
    have hu_even : u % 2 = 0 := by
      have hmod : (p + 1) % 4 = 2 := by omega
      have h1 : (2 * u) % 4 = ((p + 1) * u) % 4 := by
        rw [Nat.mul_mod (p + 1), hmod, Nat.mul_mod_mod]
      have h2 : (2 * u) % 4 = 0 := by rw [h1]; exact hpu
      omega
    have hu_eq : 2 * (u / 2) = u := by omega
    refine ⟨⟨(v / 2) % 4, Nat.mod_lt _ (by omega)⟩, fun g => ?_⟩
    apply Fin.ext; dsimp only [mkZmodCocycle, signMod, epsL0, zmodAbGrp]
    rw [hu_eq]
    have hg : g.2.val = 0 ∨ g.2.val = 1 := by omega
    rcases hg with hg0 | hg1
    · have hg_eq : g = (g.1, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext hg0)
      have hdec0 : decide ((0 : Nat) = 1) = false := rfl
      rw [hg_eq, hdec0]; dsimp only
      simp only [Nat.zero_mul, Nat.add_zero]
      have h0 : (f.toFun (g.1, ⟨0, by omega⟩)).val = (g.1.val * u) % 4 := hform g.1
      rw [h0]; omega
    · have hg_eq : g = (g.1, ⟨1, by omega⟩) := Prod.ext rfl (Fin.ext hg1)
      have hdec1 : decide ((1 : Nat) = 1) = true := rfl
      rw [hg_eq, hdec1]; dsimp only
      simp only [Nat.one_mul]
      have hsp := congrArg Fin.val (cocycle_L0_split f g.1)
      dsimp only [zmodAbGrp] at hsp
      rw [hsp, hform g.1]
      have hA : (g.1.val * u + v % 2) % 4 = ((g.1.val * u) % 4 + v % 2) % 4 := by
        rw [Nat.mod_add_mod]
      rw [hA]
      exact mod4_left_inv_fin ⟨(g.1.val * u) % 4, Nat.mod_lt _ (by omega)⟩ ⟨v, hv_lt⟩
  right_inv r := by
    dsimp only [cohom1_L0_zmod4_p1_toHom, cohom1_L0_zmod4_p1_invHom]
    apply Prod.ext
    · apply Fin.ext; dsimp only [mkZmodCocycle]
      have hr1 := r.1.isLt; rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]; omega
    · apply Fin.ext; dsimp only [mkZmodCocycle]
      have hr2 := r.2.isLt; rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]; omega

private def cohom1_L0_zmod4_p3_toHom (p : Nat) (hp1 : 1 ≤ p) (hdvd : 4 ∣ p * p - 1) :
    AbHom (cohom1AbGrp (gammaL0kGrp p 4 (by omega) hp1 hdvd)
        (signMod (epsL0 p 4 (by omega) hp1 hdvd) (zmodAbGrp 4 (by omega))))
      (abProd (zmodAbGrp 4 (by omega)) (zmodAbGrp 2 (by omega))) :=
    { toFun := Quot.lift
        (fun f =>
          (f.toFun (⟨1, by omega⟩, ⟨0, by omega⟩),
           ⟨(f.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).val % 2, Nat.mod_lt _ (by omega)⟩))
        (fun f₁ f₂ ⟨m, hm⟩ => by
          apply Prod.ext
          · apply Fin.ext; dsimp only
            have h := congrArg Fin.val (hm (⟨1, by omega⟩, ⟨0, by omega⟩))
            dsimp only [signMod, epsL0, zmodAbGrp] at h
            have hdec0 : decide ((0 : Nat) = 1) = false := rfl
            rw [hdec0] at h; dsimp only at h
            have hm_lt := m.isLt
            have h1 := (f₁.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).isLt
            have h2 := (f₂.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).isLt
            omega
          · apply Fin.ext; dsimp only
            have h := congrArg Fin.val (hm (⟨0, by omega⟩, ⟨1, by omega⟩))
            dsimp only [signMod, epsL0, zmodAbGrp] at h
            have hdec1 : decide ((1 : Nat) = 1) = true := rfl
            rw [hdec1] at h; dsimp only at h
            have hm_lt := m.isLt
            have h1 := (f₁.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).isLt
            have h2 := (f₂.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).isLt
            omega)
      map_add := fun a b => by
        induction a using Quot.ind with | _ f₁ =>
        induction b using Quot.ind with | _ f₂ =>
        apply Prod.ext
        · rfl
        · apply Fin.ext; dsimp only [cohom1AbGrp, cocycleAdd, abProd, zmodAbGrp, signMod]
          have h1 := (f₁.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).isLt
          have h2 := (f₂.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).isLt
          omega }

private def cohom1_L0_zmod4_p3_invHom (p : Nat) (hp1 : 1 ≤ p) (hdvd : 4 ∣ p * p - 1) (hp4 : p % 4 = 3) :
    AbHom (abProd (zmodAbGrp 4 (by omega)) (zmodAbGrp 2 (by omega)))
      (cohom1AbGrp (gammaL0kGrp p 4 (by omega) hp1 hdvd)
        (signMod (epsL0 p 4 (by omega) hp1 hdvd) (zmodAbGrp 4 (by omega)))) :=
    { toFun := fun r =>
        Quot.mk _ (mkZmodCocycle (by omega) hp1 hdvd r.1.val r.2.val (by
          have : (p + 1) % 4 = 0 := by omega
          rw [Nat.mul_mod, this, Nat.zero_mul, Nat.zero_mod]))
      map_add := fun r₁ r₂ => by
        apply Quot.sound
        refine ⟨⟨((r₁.2.val + r₂.2.val) / 2) % 4, Nat.mod_lt _ (by omega)⟩, fun g => ?_⟩
        apply Fin.ext; dsimp only [cocycleAdd, mkZmodCocycle, signMod, epsL0, abProd, zmodAbGrp]
        have hs1 := r₁.2.isLt; have hs2 := r₂.2.isLt
        have h1 : (g.1.val * ((r₁.1.val + r₂.1.val) % 4)) % 4 =
            ((g.1.val * r₁.1.val) % 4 + (g.1.val * r₂.1.val) % 4) % 4 := by
          calc (g.1.val * ((r₁.1.val + r₂.1.val) % 4)) % 4
              = (g.1.val * (r₁.1.val + r₂.1.val)) % 4 := by simp only [Nat.mul_mod, Nat.mod_mod]
            _ = (g.1.val * r₁.1.val + g.1.val * r₂.1.val) % 4 := by rw [Nat.mul_add]
            _ = ((g.1.val * r₁.1.val) % 4 + (g.1.val * r₂.1.val) % 4) % 4 := by
                simp only [Nat.add_mod, Nat.mod_mod]
        have hg : g.2.val = 0 ∨ g.2.val = 1 := by omega
        rcases hg with hg0 | hg1
        · have hdec0 : decide ((0 : Nat) = 1) = false := rfl
          rw [hg0, hdec0]; dsimp only
          simp only [Nat.zero_mul, Nat.add_zero]
          rw [h1]; omega
        · have hdec1 : decide ((1 : Nat) = 1) = true := rfl
          rw [hg1, hdec1]; dsimp only
          simp only [Nat.one_mul]
          have hA : (g.1.val * r₁.1.val + r₁.2.val) % 4 =
              ((g.1.val * r₁.1.val) % 4 + r₁.2.val) % 4 := by rw [Nat.mod_add_mod]
          have hB : (g.1.val * r₂.1.val + r₂.2.val) % 4 =
              ((g.1.val * r₂.1.val) % 4 + r₂.2.val) % 4 := by rw [Nat.mod_add_mod]
          have hC : (g.1.val * ((r₁.1.val + r₂.1.val) % 4) + (r₁.2.val + r₂.2.val) % 2) % 4 =
              (((g.1.val * r₁.1.val) % 4 + (g.1.val * r₂.1.val) % 4) % 4 +
                (r₁.2.val + r₂.2.val) % 2) % 4 := by
            rw [Nat.add_mod, h1, Nat.add_mod_mod]
          rw [hA, hB, hC]
          exact mod4_cancel_aux _ _ r₁.2.val r₂.2.val hs1 hs2 }

private def cohom1_L0_zmod4_p3 (p : Nat) (hp1 : 1 ≤ p) (hdvd : 4 ∣ p * p - 1) (hp4 : p % 4 = 3) :
    AbIso (cohom1AbGrp (gammaL0kGrp p 4 (by omega) hp1 hdvd)
        (signMod (epsL0 p 4 (by omega) hp1 hdvd) (zmodAbGrp 4 (by omega))))
      (abProd (zmodAbGrp 4 (by omega)) (zmodAbGrp 2 (by omega))) where
  toHom := cohom1_L0_zmod4_p3_toHom p hp1 hdvd
  invHom := cohom1_L0_zmod4_p3_invHom p hp1 hdvd hp4
  left_inv q := by
    dsimp only [cohom1_L0_zmod4_p3_toHom, cohom1_L0_zmod4_p3_invHom]
    induction q using Quot.ind with | _ f =>
    apply Quot.sound
    have ⟨hform, _⟩ := cocycle_L0_zmod_formula (hd2 := by omega) f
    let u := (f.toFun (⟨1, by omega⟩, ⟨0, by omega⟩)).val
    let v := (f.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).val
    have hv_lt := (f.toFun (⟨0, by omega⟩, ⟨1, by omega⟩)).isLt
    refine ⟨⟨(v / 2) % 4, Nat.mod_lt _ (by omega)⟩, fun g => ?_⟩
    apply Fin.ext; dsimp only [mkZmodCocycle, signMod, epsL0, zmodAbGrp]
    have hg : g.2.val = 0 ∨ g.2.val = 1 := by omega
    rcases hg with hg0 | hg1
    · have hg_eq : g = (g.1, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext hg0)
      have hdec0 : decide ((0 : Nat) = 1) = false := rfl
      rw [hg_eq, hdec0]; dsimp only
      simp only [Nat.zero_mul, Nat.add_zero]
      rw [hform g.1]; omega
    · have hg_eq : g = (g.1, ⟨1, by omega⟩) := Prod.ext rfl (Fin.ext hg1)
      have hdec1 : decide ((1 : Nat) = 1) = true := rfl
      rw [hg_eq, hdec1]; dsimp only
      simp only [Nat.one_mul]
      have hsp := congrArg Fin.val (cocycle_L0_split f g.1)
      dsimp only [zmodAbGrp] at hsp
      rw [hsp, hform g.1]
      have hA : (g.1.val * u + v % 2) % 4 = ((g.1.val * u) % 4 + v % 2) % 4 := by
        rw [Nat.mod_add_mod]
      rw [hA]
      exact mod4_left_inv_fin ⟨(g.1.val * u) % 4, Nat.mod_lt _ (by omega)⟩ ⟨v, hv_lt⟩
  right_inv r := by
    dsimp only [cohom1_L0_zmod4_p3_toHom, cohom1_L0_zmod4_p3_invHom]
    apply Prod.ext
    · apply Fin.ext; dsimp only [mkZmodCocycle]
      rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt r.1.isLt]
    · apply Fin.ext; dsimp only [mkZmodCocycle]
      have hr2 := r.2.isLt; rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]; omega

/-! ## Section 7: Main Theorem Assembly -/

private theorem main_proof : type_of% @OMA.S_mo_509942.main := by
  intro p n d hp_prime hp3 hn1 hd34
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hp1 : 1 ≤ p := by omega
  have hdvd : d ∣ p * p - 1 := prime_dvd_sq_sub_one p d hp_prime hp3 hd34
  refine ⟨hd1, hp1, hdvd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) Structure of Gamma_{L_0/k}
  · exact gammaL0k_comm_iff p d hd1 (by omega) hp1 hdvd
  -- (2) Character group splitting X_{n, d} ≅ Z/dZ ⊕ Z^{2n-1}
  · exact ⟨charSplitIso n d hn1 hd1⟩
  -- (3a) Inflation H^1(Gamma_{L_0/k}, X) -> H^1(Gamma_{L/k}, X)
  · exact inflation_L0_to_L_iso p d hd1 hd2 hp1 hdvd (charAbGrp n d)
  -- (3b) Inflation H^1(Gamma_{L/k}, X) -> H^1(Gamma, X)
  · intro Gamma pi hsurj hkummer hint
    apply inflation_iso_of_abIso pi (epsL p d hd1 hp1 hdvd) (charSplitIso n d hn1 hd1)
    apply inflation_iso_prod pi (epsL p d hd1 hp1 hdvd) _ _ hsurj
    · intro f k hk
      let φ : GrpHom (kerGrp (grpHomComp (epsL p d hd1 hp1 hdvd) pi)) (abToGrp (zmodAbGrp d hd1)) :=
        { toFun := fun x => f.toFun x.1
          map_mul := fun x y => by
            dsimp only [kerGrp, abToGrp]
            have hc := f.cocycle x.1 y.1
            have hact : (pullbackMod pi (signMod (epsL p d hd1 hp1 hdvd) (zmodAbGrp d hd1))).act
                x.1 (f.toFun y.1) = f.toFun y.1 := by
              dsimp only [pullbackMod, signMod]
              have hx : (epsL p d hd1 hp1 hdvd).toFun (pi.toFun x.1) = false := x.2
              rw [hx]
            rw [hact] at hc
            exact hc }
      exact hkummer φ k hk
    · apply inflation_ker_trivial_pow pi (epsL p d hd1 hp1 hdvd) intAbGrp (2 * n - 1)
      intro f k hk
      let ψ : GrpHom (kerGrp pi) (abToGrp intAbGrp) :=
        { toFun := fun x => f.toFun x.1
          map_mul := fun x y => by
            dsimp only [kerGrp, abToGrp]
            have hc := f.cocycle x.1 y.1
            have hact : (pullbackMod pi (signMod (epsL p d hd1 hp1 hdvd) intAbGrp)).act
                x.1 (f.toFun y.1) = f.toFun y.1 := by
              dsimp only [pullbackMod, signMod]
              have hx : pi.toFun x.1 = (gammaLkGrp p d hd1 hp1 hdvd).one := x.2
              rw [hx]; rfl
            rw [hact] at hc
            exact hc }
      exact hint ψ ⟨k, hk⟩
  -- (4a) d = 3, p % 3 = 1
  · intro hd3 hp3mod
    subst hd3
    let e0 := cohom1Iso (epsL0 p 3 hd1 hp1 hdvd) (charSplitIso n 3 hn1 hd1)
    let e1 := cohom1ProdIso (epsL0 p 3 hd1 hp1 hdvd) (zmodAbGrp 3 hd1) (abPow intAbGrp (2 * n - 1))
    let e2 := abIsoProd (cohom1_L0_zmod3_p1 p hp1 hdvd hp3mod)
      (abIsoTrans (cohom1PowIso (epsL0 p 3 hd1 hp1 hdvd) intAbGrp (2 * n - 1))
        (abIsoPow (cohom1_L0_int_iso p 3 hd1 hp1 hdvd) (2 * n - 1)))
    let e3 := abIsoProdZeroLeft (abPow (zmodAbGrp 2 (by omega)) (2 * n - 1))
    exact ⟨abIsoTrans e0 (abIsoTrans e1 (abIsoTrans e2 e3))⟩
  -- (4b) d = 3, p % 3 = 2
  · intro hd3 hp3mod
    subst hd3
    let e0 := cohom1Iso (epsL0 p 3 hd1 hp1 hdvd) (charSplitIso n 3 hn1 hd1)
    let e1 := cohom1ProdIso (epsL0 p 3 hd1 hp1 hdvd) (zmodAbGrp 3 hd1) (abPow intAbGrp (2 * n - 1))
    let e2 := abIsoProd (cohom1_L0_zmod3_p2 p hp1 hdvd hp3mod)
      (abIsoTrans (cohom1PowIso (epsL0 p 3 hd1 hp1 hdvd) intAbGrp (2 * n - 1))
        (abIsoPow (cohom1_L0_int_iso p 3 hd1 hp1 hdvd) (2 * n - 1)))
    exact ⟨abIsoTrans e0 (abIsoTrans e1 e2)⟩
  -- (4c) d = 4, p % 4 = 1
  · intro hd4 hp4mod
    subst hd4
    let e0 := cohom1Iso (epsL0 p 4 hd1 hp1 hdvd) (charSplitIso n 4 hn1 hd1)
    let e1 := cohom1ProdIso (epsL0 p 4 hd1 hp1 hdvd) (zmodAbGrp 4 hd1) (abPow intAbGrp (2 * n - 1))
    let e2 := abIsoProd (cohom1_L0_zmod4_p1 p hp1 hdvd hp4mod)
      (abIsoTrans (cohom1PowIso (epsL0 p 4 hd1 hp1 hdvd) intAbGrp (2 * n - 1))
        (abIsoPow (cohom1_L0_int_iso p 4 hd1 hp1 hdvd) (2 * n - 1)))
    let e3 := abIsoProdAssoc (zmodAbGrp 2 (by omega)) (zmodAbGrp 2 (by omega))
      (abPow (zmodAbGrp 2 (by omega)) (2 * n - 1))
    let e4 := abIsoProd (abIsoRefl (zmodAbGrp 2 (by omega)))
      (abIsoPowSucc (zmodAbGrp 2 (by omega)) (2 * n - 1))
    let e5 := abIsoPowSucc (zmodAbGrp 2 (by omega)) (2 * n - 1 + 1)
    let e6 := abIsoPowEq (zmodAbGrp 2 (by omega)) (by omega : 2 * n - 1 + 1 + 1 = 2 * n + 1)
    exact ⟨abIsoTrans e0 (abIsoTrans e1 (abIsoTrans e2 (abIsoTrans e3 (abIsoTrans e4 (abIsoTrans e5 e6)))))⟩
  -- (4d) d = 4, p % 4 = 3
  · intro hd4 hp4mod
    subst hd4
    let e0 := cohom1Iso (epsL0 p 4 hd1 hp1 hdvd) (charSplitIso n 4 hn1 hd1)
    let e1 := cohom1ProdIso (epsL0 p 4 hd1 hp1 hdvd) (zmodAbGrp 4 hd1) (abPow intAbGrp (2 * n - 1))
    let e2 := abIsoProd (cohom1_L0_zmod4_p3 p hp1 hdvd hp4mod)
      (abIsoTrans (cohom1PowIso (epsL0 p 4 hd1 hp1 hdvd) intAbGrp (2 * n - 1))
        (abIsoPow (cohom1_L0_int_iso p 4 hd1 hp1 hdvd) (2 * n - 1)))
    let e3 := abIsoProdAssoc (zmodAbGrp 4 (by omega)) (zmodAbGrp 2 (by omega))
      (abPow (zmodAbGrp 2 (by omega)) (2 * n - 1))
    let e4 := abIsoProd (abIsoRefl (zmodAbGrp 4 (by omega)))
      (abIsoTrans (abIsoPowSucc (zmodAbGrp 2 (by omega)) (2 * n - 1))
        (abIsoPowEq (zmodAbGrp 2 (by omega)) (by omega : 2 * n - 1 + 1 = 2 * n)))
    exact ⟨abIsoTrans e0 (abIsoTrans e1 (abIsoTrans e2 (abIsoTrans e3 e4)))⟩

end OMA.S_mo_509942

theorem OMA.solution : type_of% @OMA.S_mo_509942.main :=
  OMA.S_mo_509942.main_proof
