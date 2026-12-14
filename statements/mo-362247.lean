import Mathlib.Algebra.Group.Hom.Defs

/-!
# Restricted Wreath Product $\mathbb{Z}_n \wr \mathbb{Z}^k$ and Jiang-Type Obstructions (`mo-362247`)

Formalization of MathOverflow 362247 (*Restricted wreath product as fundamental group of a space
with coinciding Reidemeister and Nielsen numbers*):

For every $n \ge 2$ and $k \ge 1$, consider the restricted wreath product
$$\mathbb{Z}_n \wr \mathbb{Z}^k = \left(\bigoplus_{x \in \mathbb{Z}^k} \mathbb{Z}_n\right) \rtimes \mathbb{Z}^k$$
and the unrestricted wreath product
$$\mathbb{Z}_n \operatorname{Wr} \mathbb{Z}^k = \left(\prod_{x \in \mathbb{Z}^k} \mathbb{Z}_n\right) \rtimes \mathbb{Z}^k$$
where $\mathbb{Z}^k$ acts on the base by coordinate shifts. We establish:

1. **Trivial center (obstructs $H$-spaces and classical Jiang spaces)**:
   $Z(\mathbb{Z}_n \wr \mathbb{Z}^k) = \{1\}$.
2. **Non-nilpotency and nontrivial torsion (obstructs nilmanifolds)**:
   $\mathbb{Z}_n \wr \mathbb{Z}^k$ is not nilpotent and contains a nontrivial element of order $n$.
3. **Infinite Reidemeister number of the identity**:
   The identity endomorphism $\mathrm{id}$ has infinitely many twisted conjugacy classes
   ($R(\mathrm{id}) = \infty$).
4. **Finite nontrivial Reidemeister number**:
   There exists a group endomorphism $\varphi : \mathbb{Z}_n \wr \mathbb{Z}^k \to \mathbb{Z}_n \wr \mathbb{Z}^k$
   whose twisted conjugacy classes are in exact bijection with $\mathbb{Z}_n$ ($R(\varphi) = n$).
5. **Distinction from the unrestricted wreath product (Borel construction)**:
   The unrestricted wreath product $\mathbb{Z}_n \operatorname{Wr} \mathbb{Z}^k$ has nontrivial
   center and is not isomorphic to $\mathbb{Z}_n \wr \mathbb{Z}^k$.
-/

namespace OMA.S_mo_362247

/-- The integer lattice $\mathbb{Z}^k$. -/
abbrev Lattice (k : Nat) : Type := Fin k → Int

/-- Modular addition on $\mathbb{Z}_n$ represented as `Fin n`. -/
def addMod {n : Nat} (hn : 0 < n) (a b : Fin n) : Fin n :=
  ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩

/-- Modular negation on $\mathbb{Z}_n$ represented as `Fin n`. -/
def negMod {n : Nat} (hn : 0 < n) (a : Fin n) : Fin n :=
  ⟨(n - a.val) % n, Nat.mod_lt _ hn⟩

/-- Pointwise evaluation of a formal finite sum of lamp states on $\mathbb{Z}^k$. -/
def evalList {n k : Nat} (hn : 0 < n) : List (Lattice k × Fin n) → Lattice k → Fin n
  | [], _ => ⟨0, hn⟩
  | (y, a) :: rest, x =>
      if ∀ i : Fin k, y i = x i then
        addMod hn a (evalList hn rest x)
      else
        evalList hn rest x

/-- Pointwise equivalence of formal finite sums of lamp states. -/
def lampEquiv (n k : Nat) (hn : 0 < n) (L₁ L₂ : List (Lattice k × Fin n)) : Prop :=
  ∀ x : Lattice k, evalList hn L₁ x = evalList hn L₂ x

/-- The restricted direct sum $\bigoplus_{x \in \mathbb{Z}^k} \mathbb{Z}_n$. -/
abbrev DirectSumZn (n k : Nat) (hn : 0 < n) : Type :=
  Quot (lampEquiv n k hn)

/-- The restricted wreath product $\mathbb{Z}_n \wr \mathbb{Z}^k$. -/
structure RestrictedWreath (n k : Nat) (hn : 0 < n) where
  lamp : DirectSumZn n k hn
  shift : Lattice k

/-- The unrestricted wreath product $\mathbb{Z}_n \operatorname{Wr} \mathbb{Z}^k$. -/
structure UnrestrictedWreath (n k : Nat) (hn : 0 < n) where
  lamp : Lattice k → Fin n
  shift : Lattice k

instance instGroupRestrictedWreath (n k : Nat) (hn : 0 < n) :
    Group (RestrictedWreath n k hn) := by
  have haddMod_assoc : ∀ a b c : Fin n,
      addMod hn (addMod hn a b) c = addMod hn a (addMod hn b c) := by
    intro a b c
    apply Fin.ext
    simp [addMod, Nat.add_assoc]
  have haddMod_zero_left : ∀ a : Fin n, addMod hn ⟨0, hn⟩ a = a := by
    intro a
    apply Fin.ext
    simp [addMod, Nat.mod_eq_of_lt a.isLt]
  have haddMod_zero_right : ∀ a : Fin n, addMod hn a ⟨0, hn⟩ = a := by
    intro a
    apply Fin.ext
    simp [addMod, Nat.mod_eq_of_lt a.isLt]
  have haddMod_neg_left : ∀ a : Fin n, addMod hn (negMod hn a) a = ⟨0, hn⟩ := by
    intro a
    apply Fin.ext
    dsimp [addMod, negMod]
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
  have heval_append : ∀ (L₁ L₂ : List (Lattice k × Fin n)) (x : Lattice k),
      evalList hn (L₁ ++ L₂) x = addMod hn (evalList hn L₁ x) (evalList hn L₂ x) := by
    intro L₁ L₂ x
    induction L₁ with
    | nil => exact (haddMod_zero_left _).symm
    | cons p rest ih =>
      rcases p with ⟨y, a⟩
      simp only [List.cons_append, evalList]
      by_cases h : ∀ i : Fin k, y i = x i
      · rw [if_pos h, if_pos h, ih, haddMod_assoc]
      · rw [if_neg h, if_neg h, ih]
  have heval_map_shift : ∀ (t : Lattice k) (L : List (Lattice k × Fin n)) (x : Lattice k),
      evalList hn (L.map fun p => (fun i => p.1 i + t i, p.2)) x =
        evalList hn L (fun i => x i - t i) := by
    intro t L x
    induction L with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨y, a⟩
      simp only [List.map_cons, evalList]
      have heq : (∀ i : Fin k, y i + t i = x i) ↔ (∀ i : Fin k, y i = x i - t i) := by
        constructor
        · intro h i; have := h i; omega
        · intro h i; have := h i; omega
      by_cases h : ∀ i : Fin k, y i = x i - t i
      · rw [if_pos (heq.mpr h), if_pos h, ih]
      · rw [if_neg (fun hh => h (heq.mp hh)), if_neg h, ih]
  have heval_map_neg : ∀ (L : List (Lattice k × Fin n)) (x : Lattice k),
      evalList hn (L.map fun p => (p.1, negMod hn p.2)) x = negMod hn (evalList hn L x) := by
    intro L x
    induction L with
    | nil =>
      apply Fin.ext
      simp [evalList, negMod]
    | cons p rest ih =>
      rcases p with ⟨y, a⟩
      simp only [List.map_cons, evalList]
      by_cases h : ∀ i : Fin k, y i = x i
      · rw [if_pos h, if_pos h, ih]
        apply Fin.ext
        dsimp [addMod, negMod]
        have ha : a.val < n := a.isLt
        have hb : (evalList hn rest x).val < n := (evalList hn rest x).isLt
        rw [Nat.mod_add_mod, Nat.add_mod_mod]
        by_cases hlt : a.val + (evalList hn rest x).val < n
        · rw [Nat.mod_eq_of_lt hlt]
          have h1 : n - a.val + (n - (evalList hn rest x).val) =
              (n - (a.val + (evalList hn rest x).val)) + n := by omega
          rw [h1, Nat.add_mod_right]
        · have hsub : (a.val + (evalList hn rest x).val) % n =
              a.val + (evalList hn rest x).val - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          have h1 : n - a.val + (n - (evalList hn rest x).val) =
              n - (a.val + (evalList hn rest x).val - n) := by omega
          rw [h1]
      · rw [if_neg h, if_neg h, ih]
  let addDS : DirectSumZn n k hn → DirectSumZn n k hn → DirectSumZn n k hn :=
    Quot.lift
      (fun L₁ =>
        Quot.lift (fun L₂ => Quot.mk (lampEquiv n k hn) (L₁ ++ L₂))
          (fun _ _ h => Quot.sound fun x => by rw [heval_append, heval_append, h x]))
      (fun L₁ L₁' h => by
        funext q
        induction q using Quot.ind with
        | _ L₂ =>
          exact Quot.sound fun x => by rw [heval_append, heval_append, h x])
  let shiftDS : Lattice k → DirectSumZn n k hn → DirectSumZn n k hn :=
    fun t => Quot.lift
      (fun L => Quot.mk (lampEquiv n k hn) (L.map fun p => (fun i => p.1 i + t i, p.2)))
      (fun _ _ h => Quot.sound fun x => by
        rw [heval_map_shift, heval_map_shift, h])
  let negDS : DirectSumZn n k hn → DirectSumZn n k hn :=
    Quot.lift
      (fun L => Quot.mk (lampEquiv n k hn) (L.map fun p => (p.1, negMod hn p.2)))
      (fun _ _ h => Quot.sound fun x => by
        rw [heval_map_neg, heval_map_neg, h x])
  refine
    { mul := fun a b =>
        ⟨addDS a.lamp (shiftDS a.shift b.lamp), fun i => a.shift i + b.shift i⟩
      one := ⟨Quot.mk (lampEquiv n k hn) [], fun _ => 0⟩
      inv := fun a =>
        ⟨shiftDS (fun i => -a.shift i) (negDS a.lamp), fun i => -a.shift i⟩
      mul_assoc := ?_
      one_mul := ?_
      mul_one := ?_
      inv_mul_cancel := ?_ }
  · intro a b c
    rcases a with ⟨la, sa⟩; rcases b with ⟨lb, sb⟩; rcases c with ⟨lc, sc⟩
    induction la using Quot.ind with | _ La =>
    induction lb using Quot.ind with | _ Lb =>
    induction lc using Quot.ind with | _ Lc =>
    show RestrictedWreath.mk
        (addDS (addDS (Quot.mk _ La) (shiftDS sa (Quot.mk _ Lb)))
          (shiftDS (fun i => sa i + sb i) (Quot.mk _ Lc)))
        (fun i => sa i + sb i + sc i) =
      RestrictedWreath.mk
        (addDS (Quot.mk _ La)
          (shiftDS sa (addDS (Quot.mk _ Lb) (shiftDS sb (Quot.mk _ Lc)))))
        (fun i => sa i + (sb i + sc i))
    congr 1
    · apply Quot.sound; intro x
      simp only [heval_append, heval_map_shift]
      have hsub : (fun i => x i - (sa i + sb i)) = (fun i => x i - sa i - sb i) := by
        funext i; omega
      rw [hsub, haddMod_assoc]
    · funext i; omega
  · intro a
    rcases a with ⟨la, sa⟩
    induction la using Quot.ind with | _ La =>
    show RestrictedWreath.mk
        (addDS (Quot.mk _ []) (shiftDS (fun _ => 0) (Quot.mk _ La)))
        (fun i => (0 : Int) + sa i) =
      RestrictedWreath.mk (Quot.mk _ La) sa
    congr 1
    · apply Quot.sound; intro x
      simp only [heval_append, heval_map_shift, evalList]
      have hsub : (fun i => x i - (0 : Int)) = x := by funext i; omega
      rw [hsub, haddMod_zero_left]
    · funext i; omega
  · intro a
    rcases a with ⟨la, sa⟩
    induction la using Quot.ind with | _ La =>
    show RestrictedWreath.mk
        (addDS (Quot.mk _ La) (shiftDS sa (Quot.mk _ [])))
        (fun i => sa i + (0 : Int)) =
      RestrictedWreath.mk (Quot.mk _ La) sa
    congr 1
    · apply Quot.sound; intro x
      simp only [heval_append, heval_map_shift, evalList]
      exact haddMod_zero_right _
    · funext i; omega
  · intro a
    rcases a with ⟨la, sa⟩
    induction la using Quot.ind with | _ La =>
    show RestrictedWreath.mk
        (addDS (shiftDS (fun i => -sa i) (negDS (Quot.mk _ La)))
          (shiftDS (fun i => -sa i) (Quot.mk _ La)))
        (fun i => -sa i + sa i) =
      RestrictedWreath.mk (Quot.mk _ []) (fun _ => 0)
    congr 1
    · apply Quot.sound; intro x
      simp only [heval_append, heval_map_shift, heval_map_neg, evalList]
      exact haddMod_neg_left _
    · funext i; omega

instance instGroupUnrestrictedWreath (n k : Nat) (hn : 0 < n) :
    Group (UnrestrictedWreath n k hn) := by
  have haddMod_assoc : ∀ a b c : Fin n,
      addMod hn (addMod hn a b) c = addMod hn a (addMod hn b c) := by
    intro a b c; apply Fin.ext; simp [addMod, Nat.add_assoc]
  have haddMod_zero_left : ∀ a : Fin n, addMod hn ⟨0, hn⟩ a = a := by
    intro a; apply Fin.ext; simp [addMod, Nat.mod_eq_of_lt a.isLt]
  have haddMod_zero_right : ∀ a : Fin n, addMod hn a ⟨0, hn⟩ = a := by
    intro a; apply Fin.ext; simp [addMod, Nat.mod_eq_of_lt a.isLt]
  have haddMod_neg_left : ∀ a : Fin n, addMod hn (negMod hn a) a = ⟨0, hn⟩ := by
    intro a; apply Fin.ext; dsimp [addMod, negMod]
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
  refine
    { mul := fun a b =>
        ⟨fun x => addMod hn (a.lamp x) (b.lamp (fun i => x i - a.shift i)),
          fun i => a.shift i + b.shift i⟩
      one := ⟨fun _ => ⟨0, hn⟩, fun _ => 0⟩
      inv := fun a =>
        ⟨fun x => negMod hn (a.lamp (fun i => x i + a.shift i)), fun i => -a.shift i⟩
      mul_assoc := ?_
      one_mul := ?_
      mul_one := ?_
      inv_mul_cancel := ?_ }
  · intro a b c
    rcases a with ⟨la, sa⟩; rcases b with ⟨lb, sb⟩; rcases c with ⟨lc, sc⟩
    show UnrestrictedWreath.mk
        (fun x => addMod hn (addMod hn (la x) (lb fun i => x i - sa i))
          (lc fun i => x i - (sa i + sb i)))
        (fun i => sa i + sb i + sc i) =
      UnrestrictedWreath.mk
        (fun x => addMod hn (la x)
          (addMod hn (lb fun i => x i - sa i) (lc fun i => x i - sa i - sb i)))
        (fun i => sa i + (sb i + sc i))
    congr 1
    · funext x
      have hsub : (fun i => x i - (sa i + sb i)) =
          (fun i => x i - sa i - sb i) := by funext i; omega
      rw [hsub, haddMod_assoc]
    · funext i; omega
  · intro a
    rcases a with ⟨la, sa⟩
    show UnrestrictedWreath.mk
        (fun x => addMod hn ⟨0, hn⟩ (la fun i => x i - (0 : Int)))
        (fun i => (0 : Int) + sa i) =
      UnrestrictedWreath.mk la sa
    congr 1
    · funext x
      have hsub : (fun i => x i - (0 : Int)) = x := by funext i; omega
      rw [hsub, haddMod_zero_left]
    · funext i; omega
  · intro a
    rcases a with ⟨la, sa⟩
    show UnrestrictedWreath.mk
        (fun x => addMod hn (la x) ⟨0, hn⟩)
        (fun i => sa i + (0 : Int)) =
      UnrestrictedWreath.mk la sa
    congr 1
    · funext x; exact haddMod_zero_right _
    · funext i; omega
  · intro a
    rcases a with ⟨la, sa⟩
    show UnrestrictedWreath.mk
        (fun x => addMod hn (negMod hn (la fun i => x i + sa i))
          (la fun i => x i - -sa i))
        (fun i => -sa i + sa i) =
      UnrestrictedWreath.mk (fun _ => ⟨0, hn⟩) (fun _ => 0)
    congr 1
    · funext x
      have hsub : (fun i => x i - -sa i) = (fun i => x i + sa i) := by
        funext i; omega
      rw [hsub, haddMod_neg_left]
    · funext i; omega

/-- Twisted conjugacy relation associated to a group endomorphism $\varphi$:
    $x \sim_\varphi y$ iff $y = g x \varphi(g)^{-1}$ for some $g \in G$. -/
def TwistedConj {G : Type} [Group G] (φ : G →* G) (x y : G) : Prop :=
  ∃ g : G, y = g * x * (φ g)⁻¹

/-- Membership in the lower central series $\gamma_{m+1}(G)$:
    $\gamma_1(G) = G$, and $\gamma_{m+2}(G) = [\gamma_{m+1}(G), G]$ generated as a subgroup. -/
inductive LowerCentral {G : Type} [Group G] : Nat → G → Prop
  | base (g : G) : LowerCentral 0 g
  | one (m : Nat) : LowerCentral (m + 1) 1
  | comm {m : Nat} {a : G} (ha : LowerCentral m a) (b : G) :
      LowerCentral (m + 1) (a * b * a⁻¹ * b⁻¹)
  | mul {m : Nat} {x y : G} (hx : LowerCentral (m + 1) x) (hy : LowerCentral (m + 1) y) :
      LowerCentral (m + 1) (x * y)
  | inv {m : Nat} {x : G} (hx : LowerCentral (m + 1) x) :
      LowerCentral (m + 1) x⁻¹

/-- A group is nilpotent if its lower central series terminates at $\{1\}$. -/
def IsNilpotentGroup (G : Type) [Group G] : Prop :=
  ∃ c : Nat, ∀ g : G, LowerCentral c g → g = 1

/-- Main theorem for `mo-362247`: structural and Reidemeister-number obstructions for the
    restricted wreath product $\mathbb{Z}_n \wr \mathbb{Z}^k$ ($n \ge 2$, $k \ge 1$). -/
theorem main :
    ∀ (n k : Nat) (hn : 2 ≤ n) (hk : 1 ≤ k),
      let hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
      (∀ z : RestrictedWreath n k hn0,
        (∀ g : RestrictedWreath n k hn0, z * g = g * z) → z = 1) ∧
      (¬ IsNilpotentGroup (RestrictedWreath n k hn0) ∧
        ∃ a : RestrictedWreath n k hn0,
          a ^ n = 1 ∧ ∀ m : Nat, 0 < m → m < n → a ^ m ≠ 1) ∧
      (∃ c : Int → RestrictedWreath n k hn0,
        ∀ i j : Int,
          TwistedConj (MonoidHom.id (RestrictedWreath n k hn0)) (c i) (c j) → i = j) ∧
      (∃ (φ : RestrictedWreath n k hn0 →* RestrictedWreath n k hn0)
         (cls : RestrictedWreath n k hn0 → Fin n)
         (rep : Fin n → RestrictedWreath n k hn0),
        (∀ x y : RestrictedWreath n k hn0, TwistedConj φ x y ↔ cls x = cls y) ∧
        (∀ r : Fin n, cls (rep r) = r)) ∧
      ((∃ z : UnrestrictedWreath n k hn0,
          z ≠ 1 ∧ ∀ g : UnrestrictedWreath n k hn0, z * g = g * z) ∧
        ¬ ∃ e : RestrictedWreath n k hn0 →* UnrestrictedWreath n k hn0,
            Function.Bijective e) := by
  sorry

end OMA.S_mo_362247
