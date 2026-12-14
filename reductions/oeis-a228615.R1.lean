import OMAStatements.S_oeis_a228615
/-!
Reordering the rows and columns according to their residues modulo three gives three signed
determinant identities. If B(k) and C(k) denote the two shifted Hankel determinants below,
the original terms at 3k, 3k+1 and 3k+2 equal respectively
(-1)^k C(k) B(k)^2, (-1)^k C(k)^3 and (-1)^(k+1) C(k) B(k+1)^2.
The exceptional entry from the pair (3,5) becomes the unit block in the middle identity.
Nonvanishing of both tails for k at least 12 is necessary and sufficient.
-/

open Matrix
namespace OMA.R_oeis_a228615_R1

private lemma exchange_sign (α : Type) [Fintype α] [DecidableEq α] :
    Equiv.Perm.sign (Equiv.sumComm α α) = (-1 : ℤˣ)^Fintype.card α := by
  let e : (α ⊕ α) ≃ α × Bool :=
    { toFun := Sum.elim (fun a => (a,false)) (fun a => (a,true))
      invFun := fun (a,b) => if b then Sum.inr a else Sum.inl a
      left_inv := by rintro (a|a) <;> rfl
      right_inv := by rintro ⟨a,b⟩; cases b <;> rfl }
  let g := Equiv.prodCongrRight (fun _ : α => Equiv.swap false true)
  have he : ∀ v, e (Equiv.sumComm α α v) = g (e v) := by
    rintro (a|a) <;> rfl
  rw [Equiv.Perm.sign_eq_sign_of_equiv _ _ e he]
  simp [g,Equiv.Perm.sign_prodCongrRight]

private lemma reordered_det {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix β β ℤ) (e : α ≃ β) (s : Equiv.Perm α) (k : ℕ)
    (hs : Equiv.Perm.sign s = (-1 : ℤˣ)^k) :
    M.det = (-1 : ℤ)^k * (M.submatrix e (s.trans e)).det := by
  change M.det = _ * ((M.submatrix e e).submatrix id s).det
  rw [Matrix.det_permute',Matrix.det_submatrix_equiv_self,hs]
  push_cast
  rw [← mul_assoc,← mul_pow]
  norm_num

/-- If 2s±1 are both prime then s=2 or 3 divides s. -/
private lemma twin_off {s : ℕ} (hs : 2 < s) (hm : s % 3 ≠ 0) :
    ¬ ((2*s-1).Prime ∧ (2*s+1).Prime) := by
  rintro ⟨hl,hr⟩
  have hc : 3 ∣ 2*s-1 ∨ 3 ∣ 2*s+1 := by
    rcases (by omega : s%3=1 ∨ s%3=2) with h | h
    · exact Or.inr ⟨2*(s/3)+1, by omega⟩
    · exact Or.inl ⟨2*(s/3)+1, by omega⟩
  rcases hc with h | h
  · have := hl.eq_one_or_self_of_dvd 3 h
    omega
  · have := hr.eq_one_or_self_of_dvd 3 h
    omega

/-- For n = 3k or 3k+2 the other two residue classes have equal size l. -/
theorem regular_det (h : ℕ → ℤ)
    (zero_off : ∀ s, 2 < s → s%3 ≠ 0 → h s = 0)
    {n k l : ℕ} (sizes : (n=3*k ∧ l=k) ∨ (n=3*k+2 ∧ l=k+1)) :
    (Matrix.of (fun i j : Fin n => h (i.val+j.val+2))).det =
      (-1 : ℤ)^l * (Matrix.of (fun i j : Fin k => h (3*(i.val+j.val+2)))).det *
      (Matrix.of (fun i j : Fin l => h (3*(i.val+j.val+1)))).det^2 := by
  classical
  let T := Fin k ⊕ (Fin l ⊕ Fin l)
  let raw : T → ℕ := Sum.elim (fun i => 3*i.val+2)
    (Sum.elim (fun i => 3*i.val) (fun i => 3*i.val+1))
  let f (z : T) : Fin n := ⟨raw z, by
    rcases z with i | i | i <;> dsimp [raw] <;> have := i.isLt <;> omega⟩
  have hinj : Function.Injective f := by
    intro x y he
    have e := congrArg Fin.val he
    rcases x with x | x | x <;> rcases y with y | y | y <;> dsimp [f,raw] at e
    all_goals first | (congr 1; apply Fin.ext; omega) | (congr 2; apply Fin.ext; omega) | omega
  let e : T ≃ Fin n := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj,by dsimp [T]; simp only [Fintype.card_sum,Fintype.card_fin]; omega⟩)
  let swap : T ≃ T := Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)
  let c := swap.trans e
  let M := Matrix.of (fun i j : Fin n => h (i.val+j.val+2))
  let A := Matrix.of (fun i j : Fin k => h (3*(i.val+j.val+2)))
  let B := Matrix.of (fun i j : Fin l => h (3*(i.val+j.val+1)))
  let E := Matrix.of (fun i j : Fin l => h (3*i.val+3*j.val+2))
  have block : M.submatrix e c = Matrix.fromBlocks A 0 0 (Matrix.fromBlocks B E 0 B) := by
    ext x y
    rcases x with x | x | x <;> rcases y with y | y | y
    · change h ((3*x.val+2)+(3*y.val+2)+2) = h (3*(x.val+y.val+2))
      first | rfl | (congr 1; omega)
    · change h ((3*x.val+2)+(3*y.val+1)+2) = 0
      apply zero_off <;> omega
    · change h ((3*x.val+2)+(3*y.val)+2) = 0
      apply zero_off <;> omega
    · change h ((3*x.val)+(3*y.val+2)+2) = 0
      apply zero_off <;> omega
    · change h ((3*x.val)+(3*y.val+1)+2) = h (3*(x.val+y.val+1))
      first | rfl | (congr 1; omega)
    · change h ((3*x.val)+(3*y.val)+2) = h (3*x.val+3*y.val+2)
      rfl
    · change h ((3*x.val+1)+(3*y.val+2)+2) = 0
      apply zero_off <;> omega
    · change h ((3*x.val+1)+(3*y.val+1)+2) = 0
      apply zero_off <;> omega
    · change h ((3*x.val+1)+(3*y.val)+2) = h (3*(x.val+y.val+1))
      first | rfl | (congr 1; omega)
  have sgn : Equiv.Perm.sign swap = (-1 : ℤˣ)^l := by
    change Equiv.Perm.sign ((Equiv.refl (Fin k)).sumCongr (Equiv.sumComm (Fin l) (Fin l))) = _
    rw [Equiv.Perm.sign_sumCongr]
    simp [exchange_sign]
  have eq := reordered_det M e swap l sgn
  change M.det = (-1 : ℤ)^l * (M.submatrix e c).det at eq
  rw [eq,block,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₂₁]
  ring


/-- For size 3k+1 the exceptional pair at sum 2 leaves a unit between two Hankel blocks. -/
theorem exceptional_det (h : ℕ → ℤ)
    (zero_off : ∀ s, 2 < s → s%3 ≠ 0 → h s = 0) (entry : h 2=1) (k : ℕ) :
    (Matrix.of (fun i j : Fin (3*k+1) => h (i.val+j.val+2))).det =
      (-1 : ℤ)^k * (Matrix.of (fun i j : Fin k => h (3*(i.val+j.val+2)))).det^3 := by
  classical
  let T := Fin k ⊕ (Fin k ⊕ (Unit ⊕ Fin k))
  let raw : T → ℕ := Sum.elim (fun i => 3*i.val+2)
    (Sum.elim (fun i => 3*i.val+3) (Sum.elim (fun _ => 0) (fun i => 3*i.val+1)))
  let f (z : T) : Fin (3*k+1) := ⟨raw z, by
    rcases z with i | i | i | i <;> dsimp [raw] <;> omega⟩
  have hinj : Function.Injective f := by
    intro x y he
    have e := congrArg Fin.val he
    rcases x with x | x | x | x <;> rcases y with y | y | y | y <;> dsimp [f,raw] at e
    all_goals first | (cases x; cases y; rfl) | (congr 1; apply Fin.ext; omega) | (congr 2; apply Fin.ext; omega) |
      (congr 3; apply Fin.ext; omega) | omega
  let e : T ≃ Fin (3*k+1) := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj,by dsimp [T]; simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]; omega⟩)
  let swapFun : T → T := Sum.elim Sum.inl (Sum.elim (fun v => Sum.inr (Sum.inr (Sum.inr v)))
    (Sum.elim (fun v => Sum.inr (Sum.inr (Sum.inl v))) (fun v => Sum.inr (Sum.inl v))))
  have inv : Function.Involutive swapFun := by rintro (v|v|v|v) <;> rfl
  let c := (inv.toPerm swapFun).trans e
  let M := Matrix.of (fun i j : Fin (3*k+1) => h (i.val+j.val+2))
  let B := Matrix.of (fun i j : Fin k => h (3*(i.val+j.val+2)))
  let V := Matrix.of (fun i : Unit ⊕ Fin k => fun j : Fin k =>
    Sum.elim (fun _ => h (3*j.val+3)) (fun _ => 0) i)
  let W := Matrix.of (fun i : Fin k => fun _ : Unit => h (3*i.val+3))
  have block : M.submatrix e c = Matrix.fromBlocks B 0 0
      (Matrix.fromBlocks B 0 V (Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) 0 W B)) := by
    ext x y
    rcases x with x | x | x | x <;> rcases y with y | y | y | y
    · change h ((3*x.val+2)+(3*y.val+2)+2) = h (3*(x.val+y.val+2))
      first | rfl | (congr 1; omega)
    · change h ((3*x.val+2)+(3*y.val+1)+2) = 0
      apply zero_off <;> omega
    · change h ((3*x.val+2)+(0)+2) = 0
      apply zero_off <;> omega
    · change h ((3*x.val+2)+(3*y.val+3)+2) = 0
      apply zero_off <;> omega
    · change h ((3*x.val+3)+(3*y.val+2)+2) = 0
      apply zero_off <;> omega
    · change h ((3*x.val+3)+(3*y.val+1)+2) = h (3*(x.val+y.val+2))
      first | rfl | (congr 1; omega)
    · change h ((3*x.val+3)+(0)+2) = 0
      apply zero_off <;> omega
    · change h ((3*x.val+3)+(3*y.val+3)+2) = 0
      apply zero_off <;> omega
    · change h ((0)+(3*y.val+2)+2) = 0
      apply zero_off <;> omega
    · change h ((0)+(3*y.val+1)+2) = h (3*y.val+3)
      first | rfl | (congr 1; omega)
    · cases x; cases y
      change h 2 = 1
      exact entry
    · change h ((0)+(3*y.val+3)+2) = 0
      apply zero_off <;> omega
    · change h ((3*x.val+1)+(3*y.val+2)+2) = 0
      apply zero_off <;> omega
    · change h ((3*x.val+1)+(3*y.val+1)+2) = 0
      apply zero_off <;> omega
    · change h ((3*x.val+1)+(0)+2) = h (3*x.val+3)
      rfl
    · change h ((3*x.val+1)+(3*y.val+3)+2) = h (3*(x.val+y.val+2))
      first | rfl | (congr 1; omega)
  let t : T ≃ (Fin k ⊕ Unit) ⊕ (Fin k ⊕ Fin k) :=
    { toFun := Sum.elim (fun v => Sum.inl (Sum.inl v))
        (Sum.elim (fun v => Sum.inr (Sum.inl v)) (Sum.elim (fun v => Sum.inl (Sum.inr v))
          (fun v => Sum.inr (Sum.inr v))))
      invFun := Sum.elim (Sum.elim Sum.inl (fun v => Sum.inr (Sum.inr (Sum.inl v))))
        (Sum.elim (fun v => Sum.inr (Sum.inl v)) (fun v => Sum.inr (Sum.inr (Sum.inr v))))
      left_inv := by rintro (v|v|v|v) <;> rfl
      right_inv := by rintro ((v|v)|(v|v)) <;> rfl }
  let s := Equiv.sumCongr (Equiv.refl (Fin k ⊕ Unit)) (Equiv.sumComm (Fin k) (Fin k))
  have sgn : Equiv.Perm.sign (inv.toPerm swapFun) = (-1 : ℤˣ)^k := by
    rw [Equiv.Perm.sign_eq_sign_of_equiv _ s t (by rintro (v|v|v|v) <;> rfl)]
    simp [s,Equiv.Perm.sign_sumCongr,exchange_sign]
  have eq := reordered_det M e (inv.toPerm swapFun) k sgn
  change M.det = (-1 : ℤ)^k * (M.submatrix e c).det at eq
  rw [eq,block,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fromBlocks_zero₁₂,Matrix.det_one]
  ring


/-- The unshifted indicator for which the signed block identities apply. -/
private lemma source_det (n : ℕ) :
    OMA.S_oeis_a228615.a n =
      (Matrix.of (fun i j : Fin n =>
        if (2*(i.val+j.val+2)-1).Prime ∧ (2*(i.val+j.val+2)+1).Prime then (1:ℤ) else 0)).det := by
  unfold OMA.S_oeis_a228615.a
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [show i.val+1+(j.val+1)=i.val+j.val+2 by omega]

/-- First shifted Hankel determinant of the indicator of the twin pairs (6s-1,6s+1). -/
def H1 : Prop := ∀ k : ℕ, 12 ≤ k →
  (Matrix.of (fun i j : Fin k =>
    if (2*(3*(i.val+j.val+1))-1).Prime ∧ (2*(3*(i.val+j.val+1))+1).Prime then (1:ℤ) else 0)).det ≠ 0

/-- Second shifted Hankel determinant of the same indicator. -/
def H2 : Prop := ∀ k : ℕ, 12 ≤ k →
  (Matrix.of (fun i j : Fin k =>
    if (2*(3*(i.val+j.val+2))-1).Prime ∧ (2*(3*(i.val+j.val+2))+1).Prime then (1:ℤ) else 0)).det ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228615.main := by
  intro h1 h2 n hn
  let h (s : ℕ) : ℤ := if (2*s-1).Prime ∧ (2*s+1).Prime then 1 else 0
  have off : ∀ s, 2 < s → s%3 ≠ 0 → h s = 0 := by
    intro s hs hp
    simp [h,twin_off hs hp]
  have entry : h 2=1 := by decide
  let k := n/3
  have hk : 12 ≤ k := by dsimp [k]; omega
  rw [source_det]
  change (Matrix.of (fun i j : Fin n => h (i.val+j.val+2))).det ≠ 0
  rcases (by dsimp [k]; omega : n=3*k ∨ n=3*k+1 ∨ n=3*k+2) with e | e | e
  · rw [regular_det h off (k:=k) (l:=k) (Or.inl ⟨e,rfl⟩)]
    exact mul_ne_zero (mul_ne_zero (by positivity) (h2 k hk)) (pow_ne_zero _ (h1 k hk))
  · have eq := exceptional_det h off entry k
    rw [show n=3*k+1 from e,eq]
    exact mul_ne_zero (by positivity) (pow_ne_zero _ (h2 k hk))
  · rw [regular_det h off (k:=k) (l:=k+1) (Or.inr ⟨e,rfl⟩)]
    exact mul_ne_zero (mul_ne_zero (by positivity) (h2 k hk)) (pow_ne_zero _ (h1 _ (by omega)))

/-- Both reduced conditions are necessary already on the subsequence n=3k. -/
theorem necessary (hmain : type_of% @OMA.S_oeis_a228615.main) : H1 ∧ H2 := by
  let h (s : ℕ) : ℤ := if (2*s-1).Prime ∧ (2*s+1).Prime then 1 else 0
  have off : ∀ s, 2 < s → s%3 ≠ 0 → h s = 0 := by
    intro s hs hp
    simp [h,twin_off hs hp]
  have hboth (k : ℕ) (hk : 12 ≤ k) := hmain (3*k) (by omega)
  constructor <;> intro k hk he <;> have bad := hboth k hk
  all_goals rw [source_det] at bad
  all_goals change (Matrix.of (fun i j : Fin (3*k) => h (i.val+j.val+2))).det ≠ 0 at bad
  all_goals rw [regular_det h off (k:=k) (l:=k) (Or.inl ⟨rfl,rfl⟩)] at bad
  · exact bad (by simp [h,he])
  · exact bad (by simp [h,he])

/-- Nonvanishing entails a twin-prime pair with center 2s for n+1 ≤ s ≤ 2n,
at every scale n > 35. -/
theorem twin_in_interval (hyp : type_of% @OMA.S_oeis_a228615.main) {n : ℕ} (hn : 35 < n) :
    ∃ s : ℕ, n < s ∧ s ≤ 2*n ∧ (2*s-1).Prime ∧ (2*s+1).Prime := by
  by_contra! h
  have hd := hyp n hn
  rw [source_det] at hd
  let i : Fin n := ⟨n-1,by omega⟩
  apply hd (Matrix.det_eq_zero_of_row_eq_zero i ?_)
  intro j
  simp only [Matrix.of_apply]
  have hs : n < i.val+j.val+2 := by dsimp [i]; omega
  have ht : i.val+j.val+2 ≤ 2*n := by dsimp [i]; have := j.isLt; omega
  apply if_neg
  rintro ⟨hl,hr⟩
  exact h _ hs ht hl hr

end OMA.R_oeis_a228615_R1
