import OMAStatements.S_mo_398032

/-!
# A 12-element counterexample with a prescribed initial order

Prepared for Tsuff Bismuth (@tsuff10-max) with ChatGPT.
Original question by Alex Ravsky, https://mathoverflow.net/questions/398032
Firman, Kindermann, Klemz, Ravsky, Wolff and Zink already refuted the
conjecture computationally using 16 wires (Proposition 6, JGAA 2025,
https://doi.org/10.7155/jgaa.v29i1.3053). The site also records this fact.
An earlier statement proposal, open-math-agents PR 236960, mentions
convexity of inversion times. We give an explicit three-witness argument.

Retain masks 1..6 and 9..14 in this order. At the witness for bit i,
every mask lacking i precedes every mask with i. Among the witnesses for
bits 1, 2, 4 one is in the middle. A corresponding complementary pair of
two-element subsets must be inverted at both outer times and straight in
the middle. It starts straight, so at least three swaps are necessary.
The final return to the prescribed order is not needed.
-/

namespace TsuffBismuth.CyclicOrders

open OMA.S_mo_398032

variable {n : ℕ} {L : ℕ → Equiv.Perm (Fin n)} {s : ℕ}

/-- Each point moves by at most one rank during an adjacent swap. -/
private theorem moves {m : ℕ} (h : IsAdjSwapStep L m) (x : Fin n) :
    (L (m+1) x).val ≤ (L m x).val + 1 ∧
    (L m x).val ≤ (L (m+1) x).val + 1 := by
  obtain ⟨i,j,hij,he⟩ := h
  rw [he, Equiv.trans_apply, Equiv.swap_apply_def]
  split
  · subst x
    omega
  · split
    · subst x
      omega
    · omega

/-- A change in relative order forces both ranks to change. -/
private theorem crossing {m : ℕ} {x y : Fin n}
    (h : IsAdjSwapStep L m) (h₀ : L m x < L m y)
    (h₁ : L (m+1) y < L (m+1) x) :
    L (m+1) x ≠ L m x ∧ L (m+1) y ≠ L m y := by
  have hx := moves h x
  have hy := moves h y
  constructor <;> intro he <;> omega

/-- Between two opposite orientations there is a counted swap. -/
private theorem event (steps : ∀ m < s, IsAdjSwapStep L m)
    {x y : Fin n} {a b : ℕ} (hab : a ≤ b) (hs : b ≤ s)
    (first : L a x < L a y) (last : L b y < L b x) :
    ∃ m, a ≤ m ∧ m < b ∧ L (m+1) x ≠ L m x ∧ L (m+1) y ≠ L m y := by
  have xy : x ≠ y := by intro he; subst y; exact lt_irrefl _ first
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact False.elim (lt_asymm first last)
  | succ b ih =>
    by_cases eq : a = b+1
    · subst a
      exact False.elim (lt_asymm first last)
    have ne := (L b).injective.ne xy
    rcases lt_or_gt_of_ne ne with f | g
    · exact ⟨b, by omega, Nat.lt_succ_self _, crossing (steps b (by omega)) f last⟩
    · obtain ⟨m,lo,hi,e⟩ := ih (by omega) (by omega) g
      exact ⟨m,lo,by omega,e⟩

/-- If a pair starts in increasing order and is swapped at most twice,
its times of inversion cannot have a gap. -/
private theorem noGap (steps : ∀ m < s, IsAdjSwapStep L m)
    (cap : ∀ i j : Fin n, i ≠ j → swapCount L s i j ≤ 2)
    {x y : Fin n} {a b c : ℕ} (zero : L 0 x < L 0 y)
    (ab : a ≤ b) (bc : b ≤ c) (cs : c ≤ s)
    (ha : L a y < L a x) (hb : L b x < L b y) (hc : L c y < L c x) :
    False := by
  have xy : x ≠ y := by intro he; subst y; exact lt_irrefl _ zero
  obtain ⟨i,_,ia,ix,iy⟩ := event steps (Nat.zero_le a) (by omega) zero ha
  obtain ⟨j,aj,jb,jy,jx⟩ := event steps ab (by omega) ha hb
  obtain ⟨k,bk,kc,kx,ky⟩ := event steps bc cs hb hc
  apply (Nat.not_lt.mpr (cap x y xy))
  unfold swapCount
  refine Finset.two_lt_card.mpr ⟨i, ?_, j, ?_, k, ?_, by omega, by omega, by omega⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ix,iy⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),jx,jy⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),kx,ky⟩

/-- A missing comparison supplies a time separating two entire cones. -/
private theorem witness {P : Fin n → Fin n → Prop}
    (exactRep : ∀ x y, P x y ↔ ∀ t ≤ s, L t x ≤ L t y)
    {u v : Fin n} (miss : ¬ P u v) :
    ∃ t ≤ s, ∀ x y, P x v → P u y → L t x < L t y := by
  have h : ¬ ∀ t ≤ s, L t u ≤ L t v := mt (exactRep u v).mpr miss
  obtain ⟨t,ht⟩ := not_forall.mp h
  have ts : t ≤ s := by
    by_contra bad
    exact ht (fun z => False.elim (bad z))
  have rev : L t v < L t u := lt_of_not_ge (fun le => ht (fun _ => le))
  refine ⟨t,ts,?_⟩
  intro x y hx hy
  exact lt_of_le_of_lt ((exactRep x v).mp hx t ts)
    (lt_of_lt_of_le rev ((exactRep u y).mp hy t ts))

private def mask (x : Fin 12) : ℕ :=
  if x.val < 6 then x.val + 1 else x.val + 3

/-- The first conjunct makes the compatibility of the initial order explicit. -/
private def sub (x y : Fin 12) : Prop :=
  x ≤ y ∧ mask x &&& mask y = mask x

private instance (x y : Fin 12) : Decidable (sub x y) := by
  unfold sub
  infer_instance

private theorem transSub (x y z : Fin 12) (h : sub x y) (k : sub y z) :
    sub x z := by
  refine ⟨le_trans h.1 k.1, ?_⟩
  calc
    mask x &&& mask z = (mask x &&& mask y) &&& mask z := by rw [h.2]
    _ = mask x &&& (mask y &&& mask z) := Nat.and_assoc _ _ _
    _ = mask x := by rw [k.2,h.2]

/-- The prescribed start supplies the fourth bit cut for free. -/
private theorem impossible {T : ℕ → Equiv.Perm (Fin 12)} {N : ℕ}
    (init : T 0 = Equiv.refl (Fin 12))
    (steps : ∀ m < N, IsAdjSwapStep T m)
    (cap : ∀ i j : Fin 12, i ≠ j → swapCount T N i j ≤ 2)
    (rep : ∀ x y, sub x y ↔ ∀ t ≤ N, T t x ≤ T t y) : False := by
  obtain ⟨a,as',A⟩ := witness rep (u := 0) (v := 11) (by decide)
  obtain ⟨b,bs,B⟩ := witness rep (u := 1) (v := 10) (by decide)
  obtain ⟨c,cs,C⟩ := witness rep (u := 3) (v := 8) (by decide)
  have a0 : T 0 5 < T 0 6 := by rw [init]; decide
  have b0 : T 0 4 < T 0 7 := by rw [init]; decide
  have c0 : T 0 2 < T 0 9 := by rw [init]; decide
  have a1 := A 5 6 (by decide) (by decide)
  have a2 := B 6 5 (by decide) (by decide)
  have a3 := C 6 5 (by decide) (by decide)
  have b1 := A 7 4 (by decide) (by decide)
  have b2 := B 4 7 (by decide) (by decide)
  have b3 := C 7 4 (by decide) (by decide)
  have c1 := A 9 2 (by decide) (by decide)
  have c2 := B 9 2 (by decide) (by decide)
  have c3 := C 2 9 (by decide) (by decide)
  rcases le_total a b with ab | ba
  · rcases le_total b c with bc | cb
    · exact noGap steps cap b0 ab bc cs b1 b2 b3
    · rcases le_total a c with ac | ca
      · exact noGap steps cap c0 ac cb bs c1 c3 c2
      · exact noGap steps cap a0 ca ab bs a3 a1 a2
  · rcases le_total a c with ac | ca
    · exact noGap steps cap a0 ba ac cs a2 a1 a3
    · rcases le_total b c with bc | cb
      · exact noGap steps cap c0 bc ca as' c2 c3 c1
      · exact noGap steps cap b0 cb ba as' b3 b2 b1

theorem refute : ¬ (type_of% @OMA.S_mo_398032.main) := by
  intro allOrders
  obtain ⟨s,L,start,_,steps,cap,rep⟩ :=
    allOrders 12 sub (Equiv.refl (Fin 12))
      (fun a => ⟨le_rfl,Nat.and_self _⟩)
      (fun _ _ h k => le_antisymm h.1 k.1)
      transSub (fun _ _ h => h.1)
  exact impossible start steps cap rep

end TsuffBismuth.CyclicOrders

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398032.main) :=
  TsuffBismuth.CyclicOrders.refute
