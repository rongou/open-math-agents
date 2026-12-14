-- Upstream: statements/mo-83944.lean (declaration OMA.S_mo_83944.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_83944
import Mathlib.Tactic

namespace OMA.S_mo_83944

theorem mul_unit_right' (Q : CommQuantale) (a : Q.V) : Q.mul a Q.unit = a := by
  rw [Q.mul_comm, Q.mul_unit_left]

theorem unit_le_adj {Q : CommQuantale} {lam : LaxMonEndo Q} (hlam : LaxLeftAdj lam)
    (X : VSpace Q) (x : X.X) : Q.le Q.unit (hlam.adj.fn (X.d x x)) :=
  Q.le_trans hlam.adj.lax_unit (hlam.adj.mono (X.d_refl x))

section curry
variable {Q : CommQuantale} {lam mu : LaxMonEndo Q}
  (hlam : LaxLeftAdj lam) (hmu : LaxLeftAdj mu) (X Y Z : VSpace Q)

def curryF (f : {f : X.X × Y.X → Z.X // IsLip (idEndo Q) (twistedTensor X Y hlam hmu) Z f}) :
    {g : X.X → {h : Y.X → Z.X // IsLip mu Y Z h} // IsLip lam X (lipSpace mu Y Z) g} :=
  ⟨fun x => ⟨fun y => f.1 (x, y), fun y₁ y₂ => by
      apply (hmu.iff_le _ _).1
      have h1 : Q.le (Q.mul (hlam.adj.fn (X.d x x)) (hmu.adj.fn (Y.d y₁ y₂)))
          (Z.d (f.1 (x, y₁)) (f.1 (x, y₂))) := f.2 (x, y₁) (x, y₂)
      have h2 := Q.mul_mono (unit_le_adj hlam X x) (Q.le_refl (hmu.adj.fn (Y.d y₁ y₂)))
      rw [Q.mul_unit_left] at h2
      exact Q.le_trans h2 h1⟩,
    fun x₁ x₂ => by
      apply (hlam.iff_le _ _).1
      apply Q.le_sInf
      rintro v ⟨y, rfl⟩
      have h1 : Q.le (Q.mul (hlam.adj.fn (X.d x₁ x₂)) (hmu.adj.fn (Y.d y y)))
          (Z.d (f.1 (x₁, y)) (f.1 (x₂, y))) := f.2 (x₁, y) (x₂, y)
      have h2 := Q.mul_mono (Q.le_refl (hlam.adj.fn (X.d x₁ x₂))) (unit_le_adj hmu Y y)
      rw [mul_unit_right'] at h2
      exact Q.le_trans h2 h1⟩

def uncurryF (g : {g : X.X → {h : Y.X → Z.X // IsLip mu Y Z h} // IsLip lam X (lipSpace mu Y Z) g}) :
    {f : X.X × Y.X → Z.X // IsLip (idEndo Q) (twistedTensor X Y hlam hmu) Z f} :=
  ⟨fun p => (g.1 p.1).1 p.2, fun p q => by
    have hb : Q.le (hmu.adj.fn (Y.d p.2 q.2)) (Z.d ((g.1 p.1).1 p.2) ((g.1 p.1).1 q.2)) :=
      (hmu.iff_le _ _).2 ((g.1 p.1).2 p.2 q.2)
    have ha : Q.le (hlam.adj.fn (X.d p.1 q.1)) (Z.d ((g.1 p.1).1 q.2) ((g.1 q.1).1 q.2)) :=
      Q.le_trans ((hlam.iff_le _ _).2 (g.2 p.1 q.1)) (Q.sInf_le ⟨q.2, rfl⟩)
    show Q.le (Q.mul (hlam.adj.fn (X.d p.1 q.1)) (hmu.adj.fn (Y.d p.2 q.2)))
      (Z.d ((g.1 p.1).1 p.2) ((g.1 q.1).1 q.2))
    rw [Q.mul_comm]
    exact Q.le_trans (Q.mul_mono hb ha) (Z.d_trans _ _ _)⟩

def curryEquiv :
    {f : X.X × Y.X → Z.X // IsLip (idEndo Q) (twistedTensor X Y hlam hmu) Z f} ≃
      {g : X.X → {h : Y.X → Z.X // IsLip mu Y Z h} // IsLip lam X (lipSpace mu Y Z) g} where
  toFun := curryF hlam hmu X Y Z
  invFun := uncurryF hlam hmu X Y Z
  left_inv := fun f => Subtype.ext (funext fun _ => rfl)
  right_inv := fun g => Subtype.ext (funext fun _ => Subtype.ext rfl)

end curry

/-! The quantale of extended natural distances. -/

theorem nle_refl (a : Option Nat) : natInfLe a a := by
  rcases a with _ | a <;> simp [natInfLe]

theorem nle_trans {a b c : Option Nat} (h1 : natInfLe a b) (h2 : natInfLe b c) :
    natInfLe a c := by
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp_all [natInfLe] <;> omega

theorem nle_antisymm {a b : Option Nat} (h1 : natInfLe a b) (h2 : natInfLe b a) : a = b := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp_all [natInfLe] <;> omega

theorem nmul_assoc (a b c : Option Nat) :
    natInfMul (natInfMul a b) c = natInfMul a (natInfMul b c) := by
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
    simp [natInfMul, Nat.add_assoc]

theorem nmul_comm (a b : Option Nat) : natInfMul a b = natInfMul b a := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [natInfMul, Nat.add_comm]

theorem nmul_unit (a : Option Nat) : natInfMul (some 0) a = a := by
  rcases a with _ | a <;> simp [natInfMul]

theorem nmul_mono {a b c d : Option Nat} (h1 : natInfLe a b) (h2 : natInfLe c d) :
    natInfLe (natInfMul a c) (natInfMul b d) := by
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;> rcases d with _ | d <;>
    simp_all [natInfLe, natInfMul] <;> omega

theorem nle_unit (a : Option Nat) : natInfLe a (some 0) := by
  rcases a with _ | a <;> simp [natInfLe]

open Classical in
noncomputable def nInf (S : Option Nat → Prop) : Option Nat :=
  if h : ¬ S none ∧ ∃ n : Nat, ∀ m, S (some m) → m ≤ n then
    some (Nat.find h.2)
  else none

theorem nInf_le {S : Option Nat → Prop} {a : Option Nat} (ha : S a) : natInfLe (nInf S) a := by
  classical
  unfold nInf
  split_ifs with h
  · rcases a with _ | a
    · exact absurd ha h.1
    · exact Nat.find_spec h.2 a ha
  · simp [natInfLe]

theorem le_nInf {S : Option Nat → Prop} {b : Option Nat} (hb : ∀ a, S a → natInfLe b a) :
    natInfLe b (nInf S) := by
  classical
  rcases b with _ | k
  · simp [natInfLe]
  · have h : ¬ S none ∧ ∃ n : Nat, ∀ m, S (some m) → m ≤ n :=
      ⟨fun hn => by simpa [natInfLe] using hb none hn, ⟨k, fun m hm => hb (some m) hm⟩⟩
    unfold nInf
    rw [dif_pos h]
    exact Nat.find_min' h.2 (fun m hm => hb (some m) hm)

noncomputable def QN : CommQuantale where
  V := Option Nat
  le := natInfLe
  le_refl := nle_refl
  le_trans := nle_trans
  le_antisymm := nle_antisymm
  mul := natInfMul
  unit := some 0
  mul_assoc := nmul_assoc
  mul_comm := nmul_comm
  mul_unit_left := nmul_unit
  mul_mono := nmul_mono
  le_unit := nle_unit
  sInf := nInf
  sInf_le := nInf_le
  le_sInf := le_nInf

theorem keyDiv {k : Nat} (hk : 0 < k) (m n : Nat) : (m + k - 1) / k ≤ n ↔ m ≤ k * n := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk, Nat.succ_mul, Nat.mul_comm n k]
  omega

theorem ceil_mono {k : Nat} (a b : Nat) (h : b ≤ a) : (b + k - 1) / k ≤ (a + k - 1) / k :=
  Nat.div_le_div_right (by omega)

noncomputable def lamK (k : Nat) (hk : 0 < k) : LaxMonEndo QN where
  fn := ceilDivOpt k
  mono := by
    intro a b h
    change natInfLe a b at h
    change natInfLe (ceilDivOpt k a) (ceilDivOpt k b)
    rcases a with _ | a <;> rcases b with _ | b <;> simp_all [natInfLe, ceilDivOpt]
    exact ceil_mono a b h
  lax_unit := by
    change natInfLe (some 0) (ceilDivOpt k (some 0))
    simp only [natInfLe, ceilDivOpt]
    exact (keyDiv hk 0 0).2 (Nat.zero_le _)
  lax_mul := by
    intro a b
    change natInfLe (natInfMul (ceilDivOpt k a) (ceilDivOpt k b)) (ceilDivOpt k (natInfMul a b))
    rcases a with _ | a <;> rcases b with _ | b <;> simp [natInfLe, natInfMul, ceilDivOpt]
    have ha := (keyDiv hk a ((a + k - 1) / k)).1 le_rfl
    have hb := (keyDiv hk b ((b + k - 1) / k)).1 le_rfl
    apply (keyDiv hk _ _).2
    rw [Nat.mul_add]
    omega

noncomputable def adjK (k : Nat) : LaxMonEndo QN where
  fn := mulOpt k
  mono := by
    intro a b h
    change natInfLe a b at h
    change natInfLe (mulOpt k a) (mulOpt k b)
    rcases a with _ | a <;> rcases b with _ | b <;> simp_all [natInfLe, mulOpt]
    exact Nat.mul_le_mul_left k h
  lax_unit := by
    change natInfLe (some 0) (mulOpt k (some 0))
    simp [natInfLe, mulOpt]
  lax_mul := by
    intro a b
    change natInfLe (natInfMul (mulOpt k a) (mulOpt k b)) (mulOpt k (natInfMul a b))
    rcases a with _ | a <;> rcases b with _ | b <;> simp [natInfLe, natInfMul, mulOpt, Nat.mul_add]

noncomputable def adjLK (k : Nat) (hk : 0 < k) : LaxLeftAdj (lamK k hk) where
  adj := adjK k
  iff_le := by
    intro a b
    change natInfLe (mulOpt k a) b ↔ natInfLe a (ceilDivOpt k b)
    rcases a with _ | a <;> rcases b with _ | b <;> simp [natInfLe, mulOpt, ceilDivOpt]
    exact (keyDiv hk b a).symm

end OMA.S_mo_83944

open OMA.S_mo_83944 in
theorem OMA.solution : type_of% @OMA.S_mo_83944.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q lam mu X Y Z f g hf hg x₁ x₂
    exact Q.le_trans (hf x₁ x₂) (lam.mono (hg (f x₁) (f x₂)))
  · intro Q lam mu hlam hmu X Y Z
    exact ⟨curryEquiv hlam hmu X Y Z⟩
  · intro Q lam mu nu hlam hmu hnu X Y Z p q
    exact Q.mul_assoc _ _ _
  · refine ⟨QN, rfl, fun a b => Iff.rfl, fun k hk => ⟨lamK k hk, adjLK k hk, fun a => rfl,
      fun a => rfl⟩⟩
