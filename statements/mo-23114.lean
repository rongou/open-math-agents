import Mathlib.Algebra.Field.Basic

/-!
# MO 23114: Embedding Solvable Groups into M-Groups

Formalization of MathOverflow 23114 (Embedding Solvable Groups into M-Groups):
1. Structural theory of finite M-groups (monomial groups) over an algebraically closed
   field of characteristic zero: closure under quotients, direct products, abelian groups,
   abelian-by-prime-index groups, prime-order regular wreath products (Dade's key lemma),
   and the index-divisibility obstruction.
2. Constructive Dade embedding theorem with explicit index bounds: Kaloujnine-Krasner
   embedding of extensions into wreath products, and iterated wreath product embedding
   over any base M-group (with explicit tower order `dadeOrder`).
3. Concrete analysis of `SL(2,3)` (order 24): solvability via a prime series `[2,2,2,3]`,
   non-existence of an index-2 subgroup, failure to be an M-group, sharp index lower bound
   `[G' : SL(2,3)] ≥ 4` for any containing M-group `G'`, and a constructive index-16
   embedding into an M-group of order 384 (beating `Q_8 ≀ C_3` of index 64 and the naive
   prime-order Dade tower of index 262,144).
-/

namespace OMA.S_mo_23114

-- ============================================================================
-- Section 1: Finite Groups, Subgroups, Quotients, Products, and Wreath Products
-- ============================================================================

structure FinGrp (G : Type) (n : Nat) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_left_inv : ∀ a : G, mul (inv a) a = one
  mul_right_inv : ∀ a : G, mul a (inv a) = one
  toFin : G → Fin n
  ofFin : Fin n → G
  toFin_ofFin : ∀ i : Fin n, toFin (ofFin i) = i
  ofFin_toFin : ∀ a : G, ofFin (toFin a) = a

structure GrpHom {G H : Type} {n m : Nat} (grpG : FinGrp G n) (grpH : FinGrp H m) where
  toFun : G → H
  map_one : toFun grpG.one = grpH.one
  map_mul : ∀ a b : G, toFun (grpG.mul a b) = grpH.mul (toFun a) (toFun b)

def IsGrpEmbed {G H : Type} {n m : Nat} {grpG : FinGrp G n} {grpH : FinGrp H m}
    (f : GrpHom grpG grpH) : Prop :=
  Function.Injective f.toFun

def IsGrpSurj {G H : Type} {n m : Nat} {grpG : FinGrp G n} {grpH : FinGrp H m}
    (f : GrpHom grpG grpH) : Prop :=
  Function.Surjective f.toFun

def IsAbelian {G : Type} {n : Nat} (grp : FinGrp G n) : Prop :=
  ∀ a b : G, grp.mul a b = grp.mul b a

structure Subgroup {G : Type} {n : Nat} (grp : FinGrp G n) where
  mem : G → Prop
  one_mem : mem grp.one
  mul_mem : ∀ a b : G, mem a → mem b → mem (grp.mul a b)
  inv_mem : ∀ a : G, mem a → mem (grp.inv a)

def IsNormal {G : Type} {n : Nat} {grp : FinGrp G n} (H : Subgroup grp) : Prop :=
  ∀ g h : G, H.mem h → H.mem (grp.mul (grp.mul g h) (grp.inv g))

structure Transversal {G : Type} {n : Nat} {grp : FinGrp G n}
    (H : Subgroup grp) (m : Nat) where
  rep : Fin m → G
  idx : G → Fin m
  sub : G → G
  sub_mem : ∀ g : G, H.mem (sub g)
  decomp : ∀ g : G, g = grp.mul (rep (idx g)) (sub g)
  unique : ∀ (i : Fin m) (h : G), H.mem h →
    idx (grp.mul (rep i) h) = i ∧ sub (grp.mul (rep i) h) = h

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def cyclicGrp (p : Nat) (hp : 1 ≤ p) : FinGrp (Fin p) p where
  one := ⟨0, hp⟩
  mul a b := ⟨(a.1 + b.1) % p, Nat.mod_lt _ hp⟩
  inv a := ⟨(p - a.1) % p, Nat.mod_lt _ hp⟩
  mul_assoc a b c := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul a := by
    apply Fin.ext
    dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.2]
  mul_one a := by
    apply Fin.ext
    dsimp only
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.2]
  mul_left_inv a := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.2), Nat.mod_self]
  mul_right_inv a := by
    apply Fin.ext
    dsimp only
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt a.2), Nat.mod_self]
  toFin i := i
  ofFin i := i
  toFin_ofFin _ := rfl
  ofFin_toFin _ := rfl

def prodGrp {G H : Type} {n m : Nat} (grpG : FinGrp G n) (grpH : FinGrp H m) :
    FinGrp (G × H) (n * m) where
  one := (grpG.one, grpH.one)
  mul a b := (grpG.mul a.1 b.1, grpH.mul a.2 b.2)
  inv a := (grpG.inv a.1, grpH.inv a.2)
  mul_assoc a b c := Prod.ext (grpG.mul_assoc a.1 b.1 c.1) (grpH.mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (grpG.one_mul a.1) (grpH.one_mul a.2)
  mul_one a := Prod.ext (grpG.mul_one a.1) (grpH.mul_one a.2)
  mul_left_inv a := Prod.ext (grpG.mul_left_inv a.1) (grpH.mul_left_inv a.2)
  mul_right_inv a := Prod.ext (grpG.mul_right_inv a.1) (grpH.mul_right_inv a.2)
  toFin p :=
    let i := grpG.toFin p.1
    let j := grpH.toFin p.2
    ⟨i.1 * m + j.1, by
      have h1 : (i.1 + 1) * m ≤ n * m := Nat.mul_le_mul_right m i.2
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 (i.1 * m)) h1⟩
  ofFin k :=
    have hnm : 0 < n * m := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
    have hm : 0 < m := Nat.pos_of_mul_pos_left hnm
    (grpG.ofFin ⟨k.1 / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm n m))⟩,
     grpH.ofFin ⟨k.1 % m, Nat.mod_lt k.1 hm⟩)
  toFin_ofFin k := by
    apply Fin.ext
    dsimp only
    rw [grpG.toFin_ofFin, grpH.toFin_ofFin]
    dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]
  ofFin_toFin p := by
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (grpH.toFin p.2).2
    dsimp only
    apply Prod.ext
    · have hd : ((grpG.toFin p.1).1 * m + (grpH.toFin p.2).1) / m = (grpG.toFin p.1).1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (grpH.toFin p.2).2, Nat.add_zero]
      have hfin : (⟨((grpG.toFin p.1).1 * m + (grpH.toFin p.2).1) / m,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by
            have h1 : ((grpG.toFin p.1).1 + 1) * m ≤ n * m :=
              Nat.mul_le_mul_right m (grpG.toFin p.1).2
            rw [Nat.add_mul, Nat.one_mul] at h1
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (grpH.toFin p.2).2 _) h1)
            (Nat.mul_comm n m))⟩ : Fin n) =
          grpG.toFin p.1 := Fin.ext hd
      rw [hfin, grpG.ofFin_toFin]
    · have hr : ((grpG.toFin p.1).1 * m + (grpH.toFin p.2).1) % m = (grpH.toFin p.2).1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (grpH.toFin p.2).2]
      have hfin : (⟨((grpG.toFin p.1).1 * m + (grpH.toFin p.2).1) % m,
          Nat.mod_lt _ hm⟩ : Fin m) = grpH.toFin p.2 := Fin.ext hr
      rw [hfin, grpH.ofFin_toFin]

def encodeDigits (n : Nat) : (k : Nat) → (Fin k → Fin n) → Fin (n ^ k)
  | 0, _ => ⟨0, by simp⟩
  | k + 1, f =>
    let rest := encodeDigits n k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    let last := f ⟨k, Nat.lt_succ_self k⟩
    ⟨rest.1 * n + last.1, by
      rw [Nat.pow_succ]
      have h1 : (rest.1 + 1) * n ≤ n ^ k * n := Nat.mul_le_mul_right n rest.2
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left last.2 _) h1⟩

def decodeDigits (n : Nat) : (k : Nat) → Fin (n ^ k) → (Fin k → Fin n)
  | 0, _, i => Fin.elim0 i
  | k + 1, x, i =>
    have hn : 0 < n := by
      have hpos : 0 < n ^ (k + 1) := Nat.lt_of_le_of_lt (Nat.zero_le _) x.2
      rw [Nat.pow_succ] at hpos
      exact Nat.pos_of_mul_pos_left hpos
    if h : i.1 < k then
      decodeDigits n k ⟨x.1 / n, Nat.div_lt_of_lt_mul
        (Nat.lt_of_lt_of_eq x.2 (by rw [Nat.pow_succ, Nat.mul_comm]))⟩ ⟨i.1, h⟩
    else
      ⟨x.1 % n, Nat.mod_lt x.1 hn⟩

def wreathGrp {N Q : Type} {n m : Nat} (grpN : FinGrp N n) (grpQ : FinGrp Q m) :
    FinGrp ((Q → N) × Q) (n ^ m * m) where
  one := (fun _ => grpN.one, grpQ.one)
  mul a b := (fun x => grpN.mul (a.1 x) (b.1 (grpQ.mul (grpQ.inv a.2) x)), grpQ.mul a.2 b.2)
  inv a := (fun x => grpN.inv (a.1 (grpQ.mul a.2 x)), grpQ.inv a.2)
  mul_assoc a b c := by
    apply Prod.ext
    · funext x
      dsimp only
      have hinv : grpQ.inv (grpQ.mul a.2 b.2) = grpQ.mul (grpQ.inv b.2) (grpQ.inv a.2) := by
        have h1 : grpQ.mul (grpQ.mul (grpQ.inv b.2) (grpQ.inv a.2)) (grpQ.mul a.2 b.2) = grpQ.one := by
          rw [grpQ.mul_assoc, ← grpQ.mul_assoc (grpQ.inv a.2), grpQ.mul_left_inv, grpQ.one_mul, grpQ.mul_left_inv]
        have h2 := congrArg (fun z => grpQ.mul z (grpQ.inv (grpQ.mul a.2 b.2))) h1
        rw [grpQ.mul_assoc, grpQ.mul_right_inv, grpQ.mul_one, grpQ.one_mul] at h2
        exact h2.symm
      rw [hinv, grpQ.mul_assoc, grpN.mul_assoc]
    · exact grpQ.mul_assoc a.2 b.2 c.2
  one_mul a := by
    apply Prod.ext
    · funext x
      dsimp only
      have hinv1 : grpQ.inv grpQ.one = grpQ.one := by
        have h := grpQ.mul_one (grpQ.inv grpQ.one)
        rw [grpQ.mul_left_inv] at h
        exact h.symm
      rw [hinv1, grpQ.one_mul, grpN.one_mul]
    · exact grpQ.one_mul a.2
  mul_one a := by
    apply Prod.ext
    · funext x; exact grpN.mul_one (a.1 x)
    · exact grpQ.mul_one a.2
  mul_left_inv a := by
    apply Prod.ext
    · funext x
      dsimp only
      have hinv2 : grpQ.inv (grpQ.inv a.2) = a.2 := by
        have h1 := grpQ.mul_left_inv a.2
        have h2 := congrArg (grpQ.mul (grpQ.inv (grpQ.inv a.2))) h1
        rw [← grpQ.mul_assoc, grpQ.mul_left_inv, grpQ.one_mul, grpQ.mul_one] at h2
        exact h2.symm
      rw [hinv2, grpN.mul_left_inv]
    · exact grpQ.mul_left_inv a.2
  mul_right_inv a := by
    apply Prod.ext
    · funext x
      dsimp only
      rw [← grpQ.mul_assoc, grpQ.mul_right_inv, grpQ.one_mul, grpN.mul_right_inv]
    · exact grpQ.mul_right_inv a.2
  toFin p :=
    let baseIdx := encodeDigits n m (fun i => grpN.toFin (p.1 (grpQ.ofFin i)))
    let qIdx := grpQ.toFin p.2
    ⟨baseIdx.1 * m + qIdx.1, by
      have h1 : (baseIdx.1 + 1) * m ≤ n ^ m * m := Nat.mul_le_mul_right m baseIdx.2
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left qIdx.2 _) h1⟩
  ofFin k :=
    have hpos : 0 < n ^ m * m := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
    have hm : 0 < m := Nat.pos_of_mul_pos_left hpos
    let baseIdx : Fin (n ^ m) :=
      ⟨k.1 / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm (n ^ m) m))⟩
    let qIdx : Fin m := ⟨k.1 % m, Nat.mod_lt k.1 hm⟩
    (fun x => grpN.ofFin (decodeDigits n m baseIdx (grpQ.toFin x)), grpQ.ofFin qIdx)
  toFin_ofFin k := by
    have enc_dec : ∀ (t : Nat) (x : Fin (n ^ t)),
        encodeDigits n t (decodeDigits n t x) = x := by
      intro t
      induction t with
      | zero =>
        intro x; apply Fin.ext; dsimp only [encodeDigits]
        exact (Nat.lt_one_iff.mp x.2).symm
      | succ t ih =>
        intro x
        apply Fin.ext
        dsimp only [encodeDigits]
        have hfun : (fun i : Fin t => decodeDigits n (t + 1) x ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
            decodeDigits n t ⟨x.1 / n, Nat.div_lt_of_lt_mul
              (Nat.lt_of_lt_of_eq x.2 (by rw [Nat.pow_succ, Nat.mul_comm]))⟩ := by
          funext i
          dsimp only [decodeDigits]
          rw [dif_pos i.2]
        rw [hfun, ih]
        have hlast : (decodeDigits n (t + 1) x ⟨t, Nat.lt_succ_self t⟩).1 = x.1 % n := by
          dsimp only [decodeDigits]
          rw [dif_neg (Nat.lt_irrefl t)]
        rw [hlast]
        dsimp only
        rw [Nat.mul_comm, Nat.div_add_mod]
    apply Fin.ext
    dsimp only
    have hfun : (fun i : Fin m => grpN.toFin (grpN.ofFin (decodeDigits n m
        ⟨k.1 / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm (n ^ m) m))⟩
        (grpQ.toFin (grpQ.ofFin i))))) =
        decodeDigits n m ⟨k.1 / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm (n ^ m) m))⟩ := by
      funext i
      rw [grpQ.toFin_ofFin, grpN.toFin_ofFin]
    rw [hfun, enc_dec, grpQ.toFin_ofFin]
    dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]
  ofFin_toFin p := by
    have dec_enc : ∀ (t : Nat) (f : Fin t → Fin n),
        decodeDigits n t (encodeDigits n t f) = f := by
      intro t
      induction t with
      | zero => intro f; funext i; exact Fin.elim0 i
      | succ t ih =>
        intro f
        funext i
        have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (f ⟨t, Nat.lt_succ_self t⟩).2
        dsimp only [decodeDigits, encodeDigits]
        by_cases hi : i.1 < t
        · rw [dif_pos hi]
          have hd : ((encodeDigits n t (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).1 * n +
              (f ⟨t, Nat.lt_succ_self t⟩).1) / n =
              (encodeDigits n t (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hn,
              Nat.div_eq_of_lt (f ⟨t, Nat.lt_succ_self t⟩).2, Nat.add_zero]
          have hfin : (⟨((encodeDigits n t (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).1 * n +
              (f ⟨t, Nat.lt_succ_self t⟩).1) / n,
              Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq
                (encodeDigits n (t + 1) f).2 (by rw [Nat.pow_succ, Nat.mul_comm]))⟩ : Fin (n ^ t)) =
              encodeDigits n t (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := Fin.ext hd
          rw [hfin, ih]
        · rw [dif_neg hi]
          have hi_eq : i = ⟨t, Nat.lt_succ_self t⟩ := by
            apply Fin.ext
            exact Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.not_lt.mp hi)
          rw [hi_eq]
          apply Fin.ext
          dsimp only
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (f ⟨t, Nat.lt_succ_self t⟩).2]
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (grpQ.toFin p.2).2
    dsimp only
    apply Prod.ext
    · funext x
      have hd : ((encodeDigits n m (fun i => grpN.toFin (p.1 (grpQ.ofFin i)))).1 * m +
          (grpQ.toFin p.2).1) / m =
          (encodeDigits n m (fun i => grpN.toFin (p.1 (grpQ.ofFin i)))).1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (grpQ.toFin p.2).2, Nat.add_zero]
      have hfin : (⟨((encodeDigits n m (fun i => grpN.toFin (p.1 (grpQ.ofFin i)))).1 * m +
          (grpQ.toFin p.2).1) / m,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by
            have h1 : ((encodeDigits n m (fun i => grpN.toFin (p.1 (grpQ.ofFin i)))).1 + 1) * m ≤
                n ^ m * m :=
              Nat.mul_le_mul_right m (encodeDigits n m (fun i => grpN.toFin (p.1 (grpQ.ofFin i)))).2
            rw [Nat.add_mul, Nat.one_mul] at h1
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (grpQ.toFin p.2).2 _) h1)
            (Nat.mul_comm (n ^ m) m))⟩ : Fin (n ^ m)) =
          encodeDigits n m (fun i => grpN.toFin (p.1 (grpQ.ofFin i))) := Fin.ext hd
      rw [hfin, dec_enc]
      dsimp only
      rw [grpQ.ofFin_toFin, grpN.ofFin_toFin]
    · have hr : ((encodeDigits n m (fun i => grpN.toFin (p.1 (grpQ.ofFin i)))).1 * m +
          (grpQ.toFin p.2).1) % m = (grpQ.toFin p.2).1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (grpQ.toFin p.2).2]
      have hfin : (⟨((encodeDigits n m (fun i => grpN.toFin (p.1 (grpQ.ofFin i)))).1 * m +
          (grpQ.toFin p.2).1) % m, Nat.mod_lt _ hm⟩ : Fin m) = grpQ.toFin p.2 := Fin.ext hr
      rw [hfin, grpQ.ofFin_toFin]

-- ============================================================================
-- Section 2: Matrix Representations, Irreducibility, Monomiality, and M-Groups
-- ============================================================================

abbrev Vec (K : Type) (d : Nat) : Type := Fin d → K
abbrev Mat (K : Type) (d : Nat) : Type := Fin d → Fin d → K

def finSum {K : Type} [Field K] {d : Nat} (f : Fin d → K) : K :=
  (List.finRange d).foldl (fun acc i => acc + f i) 0

def vecZero {K : Type} [Field K] {d : Nat} : Vec K d := fun _ => 0
def vecAdd {K : Type} [Field K] {d : Nat} (u v : Vec K d) : Vec K d := fun i => u i + v i
def vecScale {K : Type} [Field K] {d : Nat} (c : K) (v : Vec K d) : Vec K d := fun i => c * v i

def matId {K : Type} [Field K] (d : Nat) : Mat K d :=
  fun i j => if i = j then 1 else 0

def matMul {K : Type} [Field K] {d : Nat} (A B : Mat K d) : Mat K d :=
  fun i j => finSum (fun k => A i k * B k j)

def matVec {K : Type} [Field K] {d : Nat} (A : Mat K d) (v : Vec K d) : Vec K d :=
  fun i => finSum (fun j => A i j * v j)

structure IsAlgClosedChar0 (K : Type) [Field K] : Prop where
  char_zero : ∀ n : Nat, n ≠ 0 → (n : K) ≠ 0
  has_eigenvalue : ∀ {d : Nat}, 1 ≤ d → ∀ A : Mat K d,
    ∃ (lam : K) (v : Vec K d), v ≠ vecZero ∧ matVec A v = vecScale lam v

structure MatRep (K : Type) [Field K] {G : Type} {n : Nat} (grp : FinGrp G n) (d : Nat) where
  mat : G → Mat K d
  map_one : mat grp.one = matId d
  map_mul : ∀ g h : G, mat (grp.mul g h) = matMul (mat g) (mat h)

structure VecSubspace (K : Type) [Field K] (d : Nat) where
  mem : Vec K d → Prop
  zero_mem : mem vecZero
  add_mem : ∀ u v : Vec K d, mem u → mem v → mem (vecAdd u v)
  smul_mem : ∀ (c : K) (v : Vec K d), mem v → mem (vecScale c v)

def IsGInvSubspace {K G : Type} [Field K] {n d : Nat} {grp : FinGrp G n}
    (ρ : MatRep K grp d) (W : VecSubspace K d) : Prop :=
  ∀ (g : G) (v : Vec K d), W.mem v → W.mem (matVec (ρ.mat g) v)

def IsIrred {K G : Type} [Field K] {n d : Nat} {grp : FinGrp G n}
    (ρ : MatRep K grp d) : Prop :=
  1 ≤ d ∧ ∀ W : VecSubspace K d, IsGInvSubspace ρ W →
    (∀ v : Vec K d, W.mem v → v = vecZero) ∨ (∀ v : Vec K d, W.mem v)

structure RepIso {K G : Type} [Field K] {n d₁ d₂ : Nat} {grp : FinGrp G n}
    (ρ₁ : MatRep K grp d₁) (ρ₂ : MatRep K grp d₂) where
  toFun : Vec K d₁ → Vec K d₂
  invFun : Vec K d₂ → Vec K d₁
  left_inv : ∀ v : Vec K d₁, invFun (toFun v) = v
  right_inv : ∀ w : Vec K d₂, toFun (invFun w) = w
  map_add : ∀ u v : Vec K d₁, toFun (vecAdd u v) = vecAdd (toFun u) (toFun v)
  map_smul : ∀ (c : K) (v : Vec K d₁), toFun (vecScale c v) = vecScale c (toFun v)
  intertwine : ∀ (g : G) (v : Vec K d₁),
    toFun (matVec (ρ₁.mat g) v) = matVec (ρ₂.mat g) (toFun v)

structure LinearChar (K : Type) [Field K] {G : Type} {n : Nat} {grp : FinGrp G n}
    (H : Subgroup grp) where
  val : G → K
  val_one : val grp.one = 1
  val_mul : ∀ a b : G, H.mem a → H.mem b → val (grp.mul a b) = val a * val b

def indMat {K G : Type} [Field K] {n m : Nat} {grp : FinGrp G n}
    (H : Subgroup grp) (T : Transversal H m) (χ : LinearChar K H)
    (g : G) : Mat K m :=
  fun i j =>
    if T.idx (grp.mul g (T.rep j)) = i then
      χ.val (T.sub (grp.mul g (T.rep j)))
    else 0

def IsMonomial {K G : Type} [Field K] {n d : Nat} {grp : FinGrp G n}
    (ρ : MatRep K grp d) : Prop :=
  ∃ (H : Subgroup grp) (m : Nat) (T : Transversal H m) (χ : LinearChar K H)
    (ρ_ind : MatRep K grp m),
    (∀ g : G, ρ_ind.mat g = indMat H T χ g) ∧ Nonempty (RepIso ρ ρ_ind)

def IsMGroup (K : Type) [Field K] {G : Type} {n : Nat} (grp : FinGrp G n) : Prop :=
  ∀ (d : Nat) (ρ : MatRep K grp d), IsIrred ρ → IsMonomial ρ

-- ============================================================================
-- Section 3: Solvable Prime Series and Dade Tower Order
-- ============================================================================

def IsShortExact {N G Q : Type} {n g q : Nat}
    (grpN : FinGrp N n) (grpG : FinGrp G g) (grpQ : FinGrp Q q)
    (ι : GrpHom grpN grpG) (π : GrpHom grpG grpQ) : Prop :=
  IsGrpEmbed ι ∧ IsGrpSurj π ∧
  ∀ x : G, π.toFun x = grpQ.one ↔ ∃ a : N, ι.toFun a = x

inductive HasPrimeSeriesOver {N : Type} {n : Nat} (grpN : FinGrp N n) :
    ∀ {G : Type} {g : Nat}, FinGrp G g → List Nat → Prop where
  | base : HasPrimeSeriesOver grpN grpN []
  | step {M G : Type} {m g p : Nat}
      (grpM : FinGrp M m) (grpG : FinGrp G g) (hp : IsPrimeNat p) (ps : List Nat) :
      HasPrimeSeriesOver grpN grpM ps →
      (∃ (ι : GrpHom grpM grpG)
         (π : GrpHom grpG (cyclicGrp p (Nat.le_trans (by decide) hp.1))),
        IsShortExact grpM grpG (cyclicGrp p (Nat.le_trans (by decide) hp.1)) ι π) →
      HasPrimeSeriesOver grpN grpG (ps ++ [p])

def HasPrimeSeries {G : Type} {g : Nat} (grpG : FinGrp G g) (ps : List Nat) : Prop :=
  HasPrimeSeriesOver (cyclicGrp 1 (Nat.le_refl 1)) grpG ps

def dadeOrder : Nat → List Nat → Nat
  | base, [] => base
  | base, p :: ps => dadeOrder (base ^ p * p) ps

-- ============================================================================
-- Section 4: Concrete Group SL(2,3) (Order 24)
-- ============================================================================

def isSL23Tuple (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Bool :=
  decide ((t.1.1 * t.2.2.2.1 + 2 * (t.2.1.1 * t.2.2.1.1)) % 3 = 1)

abbrev SL23Elem : Type := { t : Fin 3 × Fin 3 × Fin 3 × Fin 3 // isSL23Tuple t = true }

def sl23MulTuple (x y : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  (⟨(x.1.1 * y.1.1 + x.2.1.1 * y.2.2.1.1) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(x.1.1 * y.2.1.1 + x.2.1.1 * y.2.2.2.1) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(x.2.2.1.1 * y.1.1 + x.2.2.2.1 * y.2.2.1.1) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(x.2.2.1.1 * y.2.1.1 + x.2.2.2.1 * y.2.2.2.1) % 3, Nat.mod_lt _ (by decide)⟩)

def sl23InvTuple (x : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  (x.2.2.2,
   ⟨(3 - x.2.1.1) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(3 - x.2.2.1.1) % 3, Nat.mod_lt _ (by decide)⟩,
   x.1)

def allFin3 : List (Fin 3) := [0, 1, 2]

def allSL23Tuples : List (Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
  (allFin3.flatMap fun a =>
    allFin3.flatMap fun b =>
      allFin3.flatMap fun c =>
        allFin3.map fun d => (a, b, c, d)).filter isSL23Tuple

def sl23IdxOf (t : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Nat :=
  allSL23Tuples.idxOf t

def sl23Grp : FinGrp SL23Elem 24 where
  one := ⟨(1, 0, 0, 1), by decide⟩
  mul x y := ⟨sl23MulTuple x.1 y.1, by
    have hall : allSL23Tuples.all (fun a => allSL23Tuples.all (fun b => isSL23Tuple (sl23MulTuple a b))) = true := by
      decide
    have mem3 : ∀ z : Fin 3, z ∈ allFin3 := fun ⟨v, hv⟩ =>
      match v, hv with | 0, _ => List.mem_cons_self | 1, _ => List.mem_cons_of_mem _ List.mem_cons_self | 2, _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmem : ∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, isSL23Tuple t = true → t ∈ allSL23Tuples := by
      rintro ⟨a, b, c, d⟩ ht
      exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a, mem3 a,
        List.mem_flatMap.mpr ⟨b, mem3 b, List.mem_flatMap.mpr ⟨c, mem3 c,
          List.mem_map.mpr ⟨d, mem3 d, rfl⟩⟩⟩⟩, ht⟩
    have hx := List.all_eq_true.mp hall x.1 (hmem x.1 x.2)
    exact List.all_eq_true.mp hx y.1 (hmem y.1 y.2)⟩
  inv x := ⟨sl23InvTuple x.1, by
    have hall : allSL23Tuples.all (fun a => isSL23Tuple (sl23InvTuple a)) = true := by decide
    have mem3 : ∀ z : Fin 3, z ∈ allFin3 := fun ⟨v, hv⟩ =>
      match v, hv with | 0, _ => List.mem_cons_self | 1, _ => List.mem_cons_of_mem _ List.mem_cons_self | 2, _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmem : ∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, isSL23Tuple t = true → t ∈ allSL23Tuples := by
      rintro ⟨a, b, c, d⟩ ht
      exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a, mem3 a,
        List.mem_flatMap.mpr ⟨b, mem3 b, List.mem_flatMap.mpr ⟨c, mem3 c,
          List.mem_map.mpr ⟨d, mem3 d, rfl⟩⟩⟩⟩, ht⟩
    exact List.all_eq_true.mp hall x.1 (hmem x.1 x.2)⟩
  mul_assoc x y z := by
    apply Subtype.ext
    rcases x with ⟨⟨a1, a2, a3, a4⟩, _⟩
    rcases y with ⟨⟨b1, b2, b3, b4⟩, _⟩
    rcases z with ⟨⟨c1, c2, c3, c4⟩, _⟩
    have hmod : ∀ u v w t : Nat, ((u % 3) * w + (v % 3) * t) % 3 = (u * w + v * t) % 3 := by
      intro u v w t
      rw [Nat.add_mod, Nat.mul_mod (u % 3), Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod (v % 3), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hmod2 : ∀ u v w t : Nat, (w * (u % 3) + t * (v % 3)) % 3 = (w * u + t * v) % 3 := by
      intro u v w t
      rw [Nat.add_mod, Nat.mul_mod w, Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod t, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    dsimp only [sl23MulTuple]
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
    · dsimp only
      rw [hmod, hmod2]
      congr 1
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.add_left_comm]
  one_mul x := by
    apply Subtype.ext
    have hall : allSL23Tuples.all (fun a => decide (sl23MulTuple (1, 0, 0, 1) a = a)) = true := by
      decide
    have mem3 : ∀ w : Fin 3, w ∈ allFin3 := fun ⟨v, hv⟩ =>
      match v, hv with | 0, _ => List.mem_cons_self | 1, _ => List.mem_cons_of_mem _ List.mem_cons_self | 2, _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmem : ∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, isSL23Tuple t = true → t ∈ allSL23Tuples := by
      rintro ⟨a, b, c, d⟩ ht
      exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a, mem3 a,
        List.mem_flatMap.mpr ⟨b, mem3 b, List.mem_flatMap.mpr ⟨c, mem3 c,
          List.mem_map.mpr ⟨d, mem3 d, rfl⟩⟩⟩⟩, ht⟩
    exact of_decide_eq_true (List.all_eq_true.mp hall x.1 (hmem x.1 x.2))
  mul_one x := by
    apply Subtype.ext
    have hall : allSL23Tuples.all (fun a => decide (sl23MulTuple a (1, 0, 0, 1) = a)) = true := by
      decide
    have mem3 : ∀ w : Fin 3, w ∈ allFin3 := fun ⟨v, hv⟩ =>
      match v, hv with | 0, _ => List.mem_cons_self | 1, _ => List.mem_cons_of_mem _ List.mem_cons_self | 2, _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmem : ∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, isSL23Tuple t = true → t ∈ allSL23Tuples := by
      rintro ⟨a, b, c, d⟩ ht
      exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a, mem3 a,
        List.mem_flatMap.mpr ⟨b, mem3 b, List.mem_flatMap.mpr ⟨c, mem3 c,
          List.mem_map.mpr ⟨d, mem3 d, rfl⟩⟩⟩⟩, ht⟩
    exact of_decide_eq_true (List.all_eq_true.mp hall x.1 (hmem x.1 x.2))
  mul_left_inv x := by
    apply Subtype.ext
    have hall : allSL23Tuples.all (fun a => decide (sl23MulTuple (sl23InvTuple a) a = (1, 0, 0, 1))) = true := by
      decide
    have mem3 : ∀ w : Fin 3, w ∈ allFin3 := fun ⟨v, hv⟩ =>
      match v, hv with | 0, _ => List.mem_cons_self | 1, _ => List.mem_cons_of_mem _ List.mem_cons_self | 2, _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmem : ∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, isSL23Tuple t = true → t ∈ allSL23Tuples := by
      rintro ⟨a, b, c, d⟩ ht
      exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a, mem3 a,
        List.mem_flatMap.mpr ⟨b, mem3 b, List.mem_flatMap.mpr ⟨c, mem3 c,
          List.mem_map.mpr ⟨d, mem3 d, rfl⟩⟩⟩⟩, ht⟩
    exact of_decide_eq_true (List.all_eq_true.mp hall x.1 (hmem x.1 x.2))
  mul_right_inv x := by
    apply Subtype.ext
    have hall : allSL23Tuples.all (fun a => decide (sl23MulTuple a (sl23InvTuple a) = (1, 0, 0, 1))) = true := by
      decide
    have mem3 : ∀ w : Fin 3, w ∈ allFin3 := fun ⟨v, hv⟩ =>
      match v, hv with | 0, _ => List.mem_cons_self | 1, _ => List.mem_cons_of_mem _ List.mem_cons_self | 2, _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmem : ∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, isSL23Tuple t = true → t ∈ allSL23Tuples := by
      rintro ⟨a, b, c, d⟩ ht
      exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a, mem3 a,
        List.mem_flatMap.mpr ⟨b, mem3 b, List.mem_flatMap.mpr ⟨c, mem3 c,
          List.mem_map.mpr ⟨d, mem3 d, rfl⟩⟩⟩⟩, ht⟩
    exact of_decide_eq_true (List.all_eq_true.mp hall x.1 (hmem x.1 x.2))
  toFin x := ⟨sl23IdxOf x.1, by
    have hall : allSL23Tuples.all (fun a => decide (sl23IdxOf a < 24)) = true := by decide
    have mem3 : ∀ w : Fin 3, w ∈ allFin3 := fun ⟨v, hv⟩ =>
      match v, hv with | 0, _ => List.mem_cons_self | 1, _ => List.mem_cons_of_mem _ List.mem_cons_self | 2, _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmem : ∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, isSL23Tuple t = true → t ∈ allSL23Tuples := by
      rintro ⟨a, b, c, d⟩ ht
      exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a, mem3 a,
        List.mem_flatMap.mpr ⟨b, mem3 b, List.mem_flatMap.mpr ⟨c, mem3 c,
          List.mem_map.mpr ⟨d, mem3 d, rfl⟩⟩⟩⟩, ht⟩
    exact of_decide_eq_true (List.all_eq_true.mp hall x.1 (hmem x.1 x.2))⟩
  ofFin i := ⟨allSL23Tuples.get ⟨i.1, by
    have hlen : allSL23Tuples.length = 24 := by decide
    rw [hlen]; exact i.2⟩, by
    have hall : (List.finRange 24).all (fun j => isSL23Tuple (allSL23Tuples.get ⟨j.1, by
      have hlen : allSL23Tuples.length = 24 := by decide
      rw [hlen]; exact j.2⟩)) = true := by decide
    exact List.all_eq_true.mp hall i (List.mem_finRange i)⟩
  toFin_ofFin i := by
    apply Fin.ext
    have hall : (List.finRange 24).all (fun j => decide (sl23IdxOf (allSL23Tuples.get ⟨j.1, by
      have hlen : allSL23Tuples.length = 24 := by decide
      rw [hlen]; exact j.2⟩) = j.1)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_finRange i))
  ofFin_toFin x := by
    apply Subtype.ext
    have hall : allSL23Tuples.all (fun a =>
        if h : sl23IdxOf a < allSL23Tuples.length then decide (allSL23Tuples.get ⟨sl23IdxOf a, h⟩ = a)
        else false) = true := by decide
    have mem3 : ∀ w : Fin 3, w ∈ allFin3 := fun ⟨v, hv⟩ =>
      match v, hv with | 0, _ => List.mem_cons_self | 1, _ => List.mem_cons_of_mem _ List.mem_cons_self | 2, _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmem : ∀ t : Fin 3 × Fin 3 × Fin 3 × Fin 3, isSL23Tuple t = true → t ∈ allSL23Tuples := by
      rintro ⟨a, b, c, d⟩ ht
      exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a, mem3 a,
        List.mem_flatMap.mpr ⟨b, mem3 b, List.mem_flatMap.mpr ⟨c, mem3 c,
          List.mem_map.mpr ⟨d, mem3 d, rfl⟩⟩⟩⟩, ht⟩
    have hx := List.all_eq_true.mp hall x.1 (hmem x.1 x.2)
    have hlt : sl23IdxOf x.1 < allSL23Tuples.length := by
      by_cases h : sl23IdxOf x.1 < allSL23Tuples.length
      · exact h
      · rw [dif_neg h] at hx; contradiction
    rw [dif_pos hlt] at hx
    exact of_decide_eq_true hx

-- ============================================================================
-- Section 5: Main Theorem
-- ============================================================================

theorem main :
    ∀ (K : Type) [Field K], IsAlgClosedChar0 K →
      -- Part 1: General M-group structure, closure properties, and wreath product theorem
      (∀ {G H : Type} {n m : Nat} (grpG : FinGrp G n) (grpH : FinGrp H m)
         (f : GrpHom grpG grpH),
         IsGrpSurj f → IsMGroup K grpG → IsMGroup K grpH) ∧
      (∀ {G H : Type} {n m : Nat} (grpG : FinGrp G n) (grpH : FinGrp H m),
         IsMGroup K grpG → IsMGroup K grpH → IsMGroup K (prodGrp grpG grpH)) ∧
      (∀ {G : Type} {n : Nat} (grpG : FinGrp G n),
         IsAbelian grpG → IsMGroup K grpG) ∧
      (∀ {G : Type} {n p : Nat} (grpG : FinGrp G n) (A : Subgroup grpG),
         IsPrimeNat p → IsNormal A →
         (∀ a b : G, A.mem a → A.mem b → grpG.mul a b = grpG.mul b a) →
         Nonempty (Transversal A p) → IsMGroup K grpG) ∧
      (∀ {N : Type} {n p : Nat} (grpN : FinGrp N n) (hp : IsPrimeNat p),
         IsMGroup K grpN →
         IsMGroup K (wreathGrp grpN (cyclicGrp p (Nat.le_trans (by decide) hp.1)))) ∧
      (∀ {G : Type} {n d : Nat} (grpG : FinGrp G n) (ρ : MatRep K grpG d),
         IsMGroup K grpG → IsIrred ρ → ∃ H : Subgroup grpG, Nonempty (Transversal H d)) ∧
      -- Part 2: Kaloujnine-Krasner and Constructive Dade Embedding with Explicit Index Bounds
      (∀ {N G Q : Type} {n g q : Nat}
         (grpN : FinGrp N n) (grpG : FinGrp G g) (grpQ : FinGrp Q q)
         (ι : GrpHom grpN grpG) (π : GrpHom grpG grpQ),
         IsShortExact grpN grpG grpQ ι π →
         ∃ f : GrpHom grpG (wreathGrp grpN grpQ), IsGrpEmbed f) ∧
      (∀ {N G : Type} {n g : Nat} (grpN : FinGrp N n) (grpG : FinGrp G g) (ps : List Nat),
         IsMGroup K grpN → HasPrimeSeriesOver grpN grpG ps →
         ∃ (M : Type) (grpM : FinGrp M (dadeOrder n ps)) (f : GrpHom grpG grpM),
           IsMGroup K grpM ∧ IsGrpEmbed f) ∧
      (∀ {G : Type} {g : Nat} (grpG : FinGrp G g) (ps : List Nat),
         HasPrimeSeries grpG ps →
         ∃ (M : Type) (grpM : FinGrp M (dadeOrder 1 ps)) (f : GrpHom grpG grpM),
           IsMGroup K grpM ∧ IsGrpEmbed f) ∧
      -- Part 3: Concrete SL(2,3) Analysis — Non-M Solvable Group, Lower Bound ≥ 4, Upper Bound 16
      HasPrimeSeries sl23Grp [2, 2, 2, 3] ∧
      (∀ H : Subgroup sl23Grp, ¬ Nonempty (Transversal H 2)) ∧
      ¬ IsMGroup K sl23Grp ∧
      (∀ {M : Type} {m : Nat} (grpM : FinGrp M m) (f : GrpHom sl23Grp grpM),
         IsMGroup K grpM → IsGrpEmbed f → 4 * 24 ≤ m) ∧
      (∃ (M : Type) (grpM : FinGrp M (16 * 24)) (f : GrpHom sl23Grp grpM),
         IsMGroup K grpM ∧ IsGrpEmbed f) := by
  sorry

end OMA.S_mo_23114
