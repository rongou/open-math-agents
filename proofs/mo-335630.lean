import OMAStatements.S_mo_335630
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/- Crux. For every commutative ring R, R-modules L and N, n k : ℕ,
   μ : L [⋀^Fin (n+1)]→ₗ[R] L, w : L [⋀^Fin (k+1)]→ₗ[R] N, and
   x : Fin ((k+n)+(n+1)) → L, if Even (n+1), then
     insertion μ (insMap μ w) x =
       ((-1 : ℤ)^k) • ∑ s ∈ unshuffles k (n+(n+1)), (sign s : ℤ) •
         w (Fin.cons (jacobiSh μ (x ∘ Fin.cast (Nat.add_assoc k n (n+1)).symm
           ∘ s ∘ Fin.natAdd k))
           (x ∘ Fin.cast (Nat.add_assoc k n (n+1)).symm ∘ s ∘ Fin.castAdd (n+(n+1)))). -/

namespace OMA.Mo335630
open OMA.S_mo_335630 Function Equiv Equiv.Perm
open scoped BigOperators
noncomputable section

private def good {k m : ℕ} (p : Perm (Fin (k+m))) : Prop :=
  StrictMono (p ∘ Fin.castAdd m) ∧ StrictMono (p ∘ Fin.natAdd k)

private abbrev Sh (k m : ℕ) := {p : Perm (Fin (k+m)) // good p}

private instance (k m : ℕ) : Fintype (Sh k m) := by
  classical
  exact Fintype.ofFinite _

private theorem mem_good {k m : ℕ} (p : Perm (Fin (k+m))) :
    p ∈ unshuffles k m ↔ good p := by
  simp [unshuffles, good, StrictMono, Function.comp_def]

private abbrev BP (k m : ℕ) := Perm (Fin k) × Perm (Fin m)

private def block {k m : ℕ} (q : BP k m) : Perm (Fin (k+m)) :=
  finSumFinEquiv.permCongr (q.1.sumCongr q.2)

@[simp] private theorem block_left {k m : ℕ} (q : BP k m) (i : Fin k) :
    block q (Fin.castAdd m i) = Fin.castAdd m (q.1 i) := by
  simp [block, Equiv.permCongr_apply]

@[simp] private theorem block_right {k m : ℕ} (q : BP k m) (i : Fin m) :
    block q (Fin.natAdd k i) = Fin.natAdd k (q.2 i) := by
  simp [block, Equiv.permCongr_apply]

@[simp] private theorem sign_block {k m : ℕ} (q : BP k m) :
    sign (block q) = sign q.1 * sign q.2 := by
  simp [block, sign_sumCongr]

private def sorting {k m : ℕ} (p : Perm (Fin (k+m))) : BP k m :=
  (Tuple.sort (p ∘ Fin.castAdd m), Tuple.sort (p ∘ Fin.natAdd k))

private def normalize {k m : ℕ} (p : Perm (Fin (k+m))) : Sh k m :=
  ⟨p * block (sorting p), by
    constructor
    · have h := (Tuple.monotone_sort (p ∘ Fin.castAdd m)).strictMono_of_injective
        (p.injective.comp ((Fin.castAddOrderEmb m).injective.comp (sorting p).1.injective))
      simpa [Function.comp_def, sorting, StrictMono] using h
    · have h := (Tuple.monotone_sort (p ∘ Fin.natAdd k)).strictMono_of_injective
        (p.injective.comp ((Fin.natAddOrderEmb k).injective.comp (sorting p).2.injective))
      simpa [Function.comp_def, sorting, StrictMono] using h⟩

private theorem sort_block {a b : ℕ} (p : Sh a b) (q : BP a b) :
    sorting (p.1 * block q) = (q.1⁻¹, q.2⁻¹) := by
  have aux {d : ℕ} (f : Fin d → Fin (a+b)) (hf : StrictMono f) (s : Perm (Fin d)) :
      Tuple.sort (f ∘ s) = s⁻¹ := by
    apply Equiv.ext
    intro i
    have h : (f ∘ s) ∘ ⇑(s⁻¹) = (f ∘ s) ∘ ⇑(Tuple.sort (f ∘ s)) :=
      Tuple.comp_sort_eq_comp_iff_monotone.mpr (by
        simpa only [comp_assoc, Equiv.Perm.coe_inv, Equiv.self_comp_symm, comp_id] using hf.monotone)
    exact (s.injective (hf.injective (congrFun h i))).symm
  apply Prod.ext
  · simpa [sorting, Function.comp_def] using aux _ p.2.1 q.1
  · simpa [sorting, Function.comp_def] using aux _ p.2.2 q.2

private def shuffleEquiv (a b : ℕ) : Perm (Fin (a+b)) ≃ Sh a b × BP a b where
  toFun p := (normalize p, ((sorting p).1⁻¹, (sorting p).2⁻¹))
  invFun q := q.1.1 * block q.2
  left_inv p := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [normalize, Equiv.Perm.coe_inv]
  right_inv := by
    rintro ⟨p,q⟩
    have hs := sort_block p q
    apply Prod.ext
    · apply Subtype.ext
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [normalize, hs, Equiv.Perm.coe_inv]
    · simp [hs]

variable {R L N : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup N] [Module R N]

private def body {a b : ℕ} (f : L [⋀^Fin b]→ₗ[R] L)
    (w : L [⋀^Fin (a+1)]→ₗ[R] N) (x : Fin (a+b) → L) : N :=
  w (Fin.cons (f (x ∘ Fin.natAdd a)) (x ∘ Fin.castAdd b))

private theorem intSign_sq {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) :
    (sign p : ℤ) * (sign p : ℤ) = 1 := by
  rcases Int.units_eq_one_or (sign p) with h | h <;> simp [h]

private def liftHead {a : ℕ} (s : Perm (Fin a)) : Perm (Fin (a+1)) :=
  (finCongr (Nat.add_comm 1 a)).permCongr (block (Equiv.refl (Fin 1), s))

@[simp] private theorem liftHead_zero {a : ℕ} (s : Perm (Fin a)) : liftHead s 0 = 0 := by
  change finCongr (Nat.add_comm 1 a) (block (Equiv.refl (Fin 1), s) (Fin.castAdd a 0)) = _
  rw [block_left]
  rfl

@[simp] private theorem liftHead_succ {a : ℕ} (s : Perm (Fin a)) (i : Fin a) :
    liftHead s i.succ = (s i).succ := by
  change finCongr (Nat.add_comm 1 a) (block (Equiv.refl (Fin 1), s)
    ((finCongr (Nat.add_comm 1 a)).symm i.succ)) = _
  rw [show (finCongr (Nat.add_comm 1 a)).symm i.succ = Fin.natAdd 1 i from
    Fin.ext (by simp; omega), block_right]
  apply Fin.ext
  simp

@[simp] private theorem sign_liftHead {a : ℕ} (s : Perm (Fin a)) :
    sign (liftHead s) = sign s := by simp [liftHead]

private theorem body_block {a b : ℕ} (f : L [⋀^Fin b]→ₗ[R] L)
    (w : L [⋀^Fin (a+1)]→ₗ[R] N) (x : Fin (a+b) → L) (q : BP a b) :
    body f w (x ∘ block q) = ((sign q.1 : ℤ) * (sign q.2 : ℤ)) • body f w x := by
  have h₁ : (x ∘ block q) ∘ Fin.natAdd a = (x ∘ Fin.natAdd a) ∘ q.2 := by
    funext i; simp [Function.comp_def]
  have h₂ : (x ∘ block q) ∘ Fin.castAdd b = (x ∘ Fin.castAdd b) ∘ q.1 := by
    funext i; simp [Function.comp_def]
  have hc (y : L) (z : Fin a → L) :
      Fin.cons y (z ∘ q.1) = Fin.cons y z ∘ liftHead q.1 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
  unfold body
  rw [h₁, h₂, AlternatingMap.map_perm, hc, AlternatingMap.map_perm, sign_liftHead]
  change (sign q.1 : ℤ) • w (Fin.cons ((sign q.2 : ℤ) • _) _) = _
  change (sign q.1 : ℤ) • w.curryLeft ((sign q.2 : ℤ) • f _) _ = _
  rw [map_zsmul]
  change (sign q.1 : ℤ) • ((sign q.2 : ℤ) • w.curryLeft (f _) _) = _
  rw [smul_smul]
  rfl

private def insertion {a b : ℕ} (f : L [⋀^Fin b]→ₗ[R] L)
    (w : L [⋀^Fin (a+1)]→ₗ[R] N) (x : Fin (a+b) → L) : N :=
  ∑ s : Sh a b, (sign s.1 : ℤ) • body f w (x ∘ s.1)

private theorem insertion_eq {a b : ℕ} (f : L [⋀^Fin b]→ₗ[R] L)
    (w : L [⋀^Fin (a+1)]→ₗ[R] N) (x : Fin (a+b) → L) :
    insertion f w x = ∑ s ∈ unshuffles a b, (sign s : ℤ) • body f w (x ∘ s) :=
  (Finset.sum_subtype (unshuffles a b) mem_good
    (fun s => (sign s : ℤ) • body f w (x ∘ s))).symm

private theorem fullAlt {a b : ℕ} (f : L [⋀^Fin b]→ₗ[R] L)
    (w : L [⋀^Fin (a+1)]→ₗ[R] N) (x : Fin (a+b) → L) :
    ∑ p : Perm (Fin (a+b)), (sign p : ℤ) • body f w (x ∘ p) =
      (a.factorial * b.factorial) • insertion f w x := by
  classical
  calc
    _ = ∑ q : Sh a b × BP a b, (sign q.1.1 : ℤ) • body f w (x ∘ q.1.1) := by
      symm
      apply Fintype.sum_equiv (shuffleEquiv a b).symm
      rintro ⟨s, q₁, q₂⟩
      symm
      change (sign (s.1 * block (q₁,q₂)) : ℤ) • body f w
        (x ∘ ⇑(s.1 * block (q₁,q₂))) = _
      rw [show x ∘ ⇑(s.1 * block (q₁,q₂)) = (x ∘ s.1) ∘ block (q₁,q₂) from rfl,
        body_block, Perm.sign_mul, sign_block, Units.val_mul, Units.val_mul, smul_smul]
      congr 1
      simp only [Prod.fst, Prod.snd]
      calc
        (sign s.1 : ℤ) * ((sign q₁ : ℤ) * (sign q₂ : ℤ)) *
            ((sign q₁ : ℤ) * (sign q₂ : ℤ)) =
            (sign s.1 : ℤ) * ((sign q₁ : ℤ) * (sign q₁ : ℤ)) *
              ((sign q₂ : ℤ) * (sign q₂ : ℤ)) := by ring
        _ = _ := by rw [intSign_sq, intSign_sq, mul_one, mul_one]
    _ = _ := by
      simp [Fintype.sum_prod_type, Fintype.card_perm, insertion, ← Finset.smul_sum]


private def castPerm {a b : ℕ} (h : a = b) (p : Perm (Fin a)) : Perm (Fin b) :=
  (finCongr h).permCongr p

@[simp] private theorem castPerm_apply {a b : ℕ} (h : a = b) (p : Perm (Fin a)) (i : Fin b) :
    castPerm h p i = Fin.cast h (p (Fin.cast h.symm i)) := rfl

@[simp] private theorem sign_castPerm {a b : ℕ} (h : a = b) (p : Perm (Fin a)) :
    sign (castPerm h p) = sign p := sign_permCongr _ _

private def leftPack {a b c : ℕ} (p : Sh (a+b) c) (q : Sh a b) :
    Perm (Fin ((a+b)+c)) :=
  p.1 * block (q.1, 1)

private def rightPack {a b c : ℕ} (p : Sh a (b+c)) (q : Sh b c) :
    Perm (Fin ((a+b)+c)) :=
  castPerm (Nat.add_assoc a b c).symm (p.1 * block (1, q.1))

private def tripleGood {a b c : ℕ} (p : Perm (Fin ((a+b)+c))) : Prop :=
  StrictMono (p ∘ Fin.castAdd c ∘ Fin.castAdd b) ∧
  StrictMono (p ∘ Fin.castAdd c ∘ Fin.natAdd a) ∧
  StrictMono (p ∘ Fin.natAdd (a+b))

private abbrev Tri (a b c : ℕ) := {p : Perm (Fin ((a+b)+c)) // tripleGood p}

private instance (a b c : ℕ) : Fintype (Tri a b c) := by
  classical
  exact Fintype.ofFinite _

@[simp] private theorem leftPack_a {a b c : ℕ} (p : Sh (a+b) c) (q : Sh a b) (i : Fin a) :
    leftPack p q (Fin.castAdd c (Fin.castAdd b i)) = p.1 (Fin.castAdd c (q.1 (Fin.castAdd b i))) := by
  simp [leftPack]

@[simp] private theorem leftPack_b {a b c : ℕ} (p : Sh (a+b) c) (q : Sh a b) (i : Fin b) :
    leftPack p q (Fin.castAdd c (Fin.natAdd a i)) = p.1 (Fin.castAdd c (q.1 (Fin.natAdd a i))) := by
  simp [leftPack]

@[simp] private theorem leftPack_c {a b c : ℕ} (p : Sh (a+b) c) (q : Sh a b) (i : Fin c) :
    leftPack p q (Fin.natAdd (a+b) i) = p.1 (Fin.natAdd (a+b) i) := by
  simp [leftPack]

private theorem cast_assoc_a {a b c : ℕ} (i : Fin a) :
    Fin.cast (Nat.add_assoc a b c) (Fin.castAdd c (Fin.castAdd b i)) = Fin.castAdd (b+c) i :=
  Fin.ext rfl

private theorem cast_assoc_b {a b c : ℕ} (i : Fin b) :
    Fin.cast (Nat.add_assoc a b c) (Fin.castAdd c (Fin.natAdd a i)) =
      Fin.natAdd a (Fin.castAdd c i) := Fin.ext rfl

private theorem cast_assoc_c {a b c : ℕ} (i : Fin c) :
    Fin.cast (Nat.add_assoc a b c) (Fin.natAdd (a+b) i) =
      Fin.natAdd a (Fin.natAdd b i) := Fin.ext (by simp [Nat.add_assoc])

@[simp] private theorem rightPack_a {a b c : ℕ} (p : Sh a (b+c)) (q : Sh b c) (i : Fin a) :
    rightPack p q (Fin.castAdd c (Fin.castAdd b i)) =
      Fin.cast (Nat.add_assoc a b c).symm (p.1 (Fin.castAdd (b+c) i)) := by
  simp [rightPack, cast_assoc_a]

@[simp] private theorem rightPack_b {a b c : ℕ} (p : Sh a (b+c)) (q : Sh b c) (i : Fin b) :
    rightPack p q (Fin.castAdd c (Fin.natAdd a i)) =
      Fin.cast (Nat.add_assoc a b c).symm (p.1 (Fin.natAdd a (q.1 (Fin.castAdd c i)))) := by
  simp [rightPack, cast_assoc_b]

@[simp] private theorem rightPack_c {a b c : ℕ} (p : Sh a (b+c)) (q : Sh b c) (i : Fin c) :
    rightPack p q (Fin.natAdd (a+b) i) =
      Fin.cast (Nat.add_assoc a b c).symm (p.1 (Fin.natAdd a (q.1 (Fin.natAdd b i)))) := by
  simp [rightPack, cast_assoc_c]

private theorem sign_leftPack {a b c : ℕ} (p : Sh (a+b) c) (q : Sh a b) :
    sign (leftPack p q) = sign p.1 * sign q.1 := by simp [leftPack]

private theorem sign_rightPack {a b c : ℕ} (p : Sh a (b+c)) (q : Sh b c) :
    sign (rightPack p q) = sign p.1 * sign q.1 := by simp [rightPack]

private def leftTriple (a b c : ℕ) : Sh (a+b) c × Sh a b ≃ Tri a b c :=
  Equiv.ofBijective (fun ⟨p,q⟩ => ⟨leftPack p q, by
    obtain ⟨hp₁,hp₂⟩ := p.2
    obtain ⟨hq₁,hq₂⟩ := q.2
    refine ⟨?_,?_,?_⟩
    · simpa [StrictMono, Function.comp_def] using hp₁.comp hq₁
    · simpa [StrictMono, Function.comp_def] using hp₁.comp hq₂
    · simpa [StrictMono, Function.comp_def] using hp₂⟩) (by
    constructor
    · rintro ⟨p,q⟩ ⟨r,s⟩ h
      have h' := congrArg (fun x : Tri a b c => shuffleEquiv (a+b) c x.1) h
      change shuffleEquiv (a+b) c ((shuffleEquiv (a+b) c).symm (p,(q.1,1))) =
        shuffleEquiv (a+b) c ((shuffleEquiv (a+b) c).symm (r,(s.1,1))) at h'
      simpa [Prod.ext_iff, Subtype.ext_iff] using h'
    · intro p
      generalize hq : shuffleEquiv (a+b) c p.1 = qs
      rcases qs with ⟨⟨s,hs⟩,u,v⟩
      have he : s * block (u,v) = p.1 := by
        have hh := (shuffleEquiv (a+b) c).symm_apply_apply p.1
        rw [hq] at hh
        exact hh
      have hv : v = 1 := by
        have hm : StrictMono (s ∘ Fin.natAdd (a+b) ∘ v) := by
          simpa [← he, tripleGood, Function.comp_def, StrictMono] using p.2.2.2
        have hn : StrictMono v := fun i j h =>
          hs.2.lt_iff_lt.mp (hm h)
        exact (Tuple.sort_perm v).symm.trans ((Tuple.sort_eq_refl_iff_monotone.mpr
          hn.monotone) : Tuple.sort (⇑v) = _ ) |> fun h => inv_eq_one.mp h
      have hu : good (k:=a) (m:=b) u := by
        constructor
        · intro i j hij
          apply hs.1.lt_iff_lt.mp
          simpa [Function.comp_def, ← he] using p.2.1 hij
        · intro i j hij
          apply hs.1.lt_iff_lt.mp
          simpa [Function.comp_def, ← he] using p.2.2.1 hij
      refine ⟨(⟨s,hs⟩,⟨u,hu⟩), Subtype.ext ?_⟩
      simpa [leftPack, hv] using he)

private theorem castPerm_cancel {a b : ℕ} (h : a = b) (p : Perm (Fin a)) :
    castPerm h.symm (castPerm h p) = p := by subst b; rfl

private def rightTriple (a b c : ℕ) : Sh a (b+c) × Sh b c ≃ Tri a b c :=
  Equiv.ofBijective (fun ⟨p,q⟩ => ⟨rightPack p q, by
    obtain ⟨hp₁,hp₂⟩ := p.2
    obtain ⟨hq₁,hq₂⟩ := q.2
    refine ⟨?_,?_,?_⟩
    · intro i j h
      simpa only [Function.comp_apply, rightPack_a, Fin.lt_def, Fin.val_cast] using hp₁ h
    · intro i j h
      simpa only [Function.comp_apply, rightPack_b, Fin.lt_def, Fin.val_cast] using hp₂ (hq₁ h)
    · intro i j h
      simpa only [Function.comp_apply, rightPack_c, Fin.lt_def, Fin.val_cast] using hp₂ (hq₂ h)⟩) (by
    constructor
    · rintro ⟨p,q⟩ ⟨r,s⟩ h
      have h' : rightPack p q = rightPack r s := congrArg Subtype.val h
      have he : p.1 * block (1,q.1) = r.1 * block (1,s.1) := by
        have hh := congrArg (castPerm (Nat.add_assoc a b c)) h'
        exact (castPerm_cancel (Nat.add_assoc a b c).symm _).symm.trans
          (hh.trans (castPerm_cancel (Nat.add_assoc a b c).symm _))
      have h'' : (p,((1 : Perm (Fin a)),q.1)) = (r,(1,s.1)) :=
        (shuffleEquiv a (b+c)).symm.injective he
      exact Prod.ext (congrArg (fun t : Sh a (b+c) × BP a (b+c) => t.1) h'')
        (Subtype.ext (congrArg (fun t : Sh a (b+c) × BP a (b+c) => t.2.2) h''))
    · intro p
      let t := castPerm (Nat.add_assoc a b c) p.1
      generalize hq : shuffleEquiv a (b+c) t = qs
      rcases qs with ⟨⟨s,hs⟩,u,v⟩
      have he : s * block (u,v) = t := by
        have hh := (shuffleEquiv a (b+c)).symm_apply_apply t
        rw [hq] at hh
        exact hh
      have ea (i : Fin a) : Fin.cast (Nat.add_assoc a b c).symm (Fin.castAdd (b+c) i) =
          Fin.castAdd c (Fin.castAdd b i) := Fin.ext rfl
      have eb (i : Fin b) : Fin.cast (Nat.add_assoc a b c).symm
          (Fin.natAdd a (Fin.castAdd c i)) = Fin.castAdd c (Fin.natAdd a i) := by
        exact Fin.ext rfl
      have ec (i : Fin c) : Fin.cast (Nat.add_assoc a b c).symm
          (Fin.natAdd a (Fin.natAdd b i)) = Fin.natAdd (a+b) i := by
        exact Fin.ext (by simp [Nat.add_assoc])
      have hu : u = 1 := by
        have hm : StrictMono (s ∘ Fin.castAdd (b+c) ∘ u) := by
          intro i j hij
          have h (i : Fin a) : s (Fin.castAdd (b+c) (u i)) = t (Fin.castAdd (b+c) i) := by
            rw [← he, mul_apply, block_left]
          simpa only [Function.comp_apply, h, t, castPerm_apply, ea, Fin.lt_def, Fin.val_cast]
            using p.2.1 hij
        have hn : StrictMono u := fun i j h => hs.1.lt_iff_lt.mp (hm h)
        exact inv_eq_one.mp ((Tuple.sort_perm u).symm.trans
          (Tuple.sort_eq_refl_iff_monotone.mpr hn.monotone))
      have hv : good (k:=b) (m:=c) v := by
        constructor
        · intro i j hij
          apply hs.2.lt_iff_lt.mp
          have h (i : Fin (b+c)) : s (Fin.natAdd a (v i)) = t (Fin.natAdd a i) := by
            rw [← he, mul_apply, block_right]
          simpa only [h, t, castPerm_apply, eb, Fin.lt_def, Fin.val_cast, Function.comp_apply]
            using p.2.2.1 hij
        · intro i j hij
          apply hs.2.lt_iff_lt.mp
          have h (i : Fin (b+c)) : s (Fin.natAdd a (v i)) = t (Fin.natAdd a i) := by
            rw [← he, mul_apply, block_right]
          simpa only [h, t, castPerm_apply, ec, Fin.lt_def, Fin.val_cast, Function.comp_apply]
            using p.2.2.2 hij
      refine ⟨(⟨s,hs⟩,⟨v,hv⟩), Subtype.ext ?_⟩
      change castPerm (Nat.add_assoc a b c).symm (s * block (1,v)) = p.1
      rw [← hu, he]
      exact castPerm_cancel (Nat.add_assoc a b c) p.1)



private def lowerHead {a : ℕ} (p : Perm (Fin (a+1))) (hp : p 0 = 0) :
    Perm (Fin a) where
  toFun i := (p i.succ).pred (by
    intro h
    exact Fin.succ_ne_zero i (p.injective (h.trans hp.symm)))
  invFun i := (p.symm i.succ).pred (by
    intro h
    have he := congrArg p h
    exact Fin.succ_ne_zero i (by simpa [hp] using he))
  left_inv i := by simp [Fin.succ_pred, Fin.pred_succ]
  right_inv i := by simp [Fin.succ_pred, Fin.pred_succ]

private theorem lift_lower {a : ℕ} (p : Perm (Fin (a+1))) (hp : p 0 = 0) :
    liftHead (lowerHead p hp) = p := by
  apply Equiv.ext
  intro i
  refine Fin.cases (by simp [hp]) (fun j => ?_) i
  rw [liftHead_succ]
  exact Fin.succ_pred _ (fun h => Fin.succ_ne_zero j (p.injective (h.trans hp.symm)))

private theorem cast_lh_a {a b : ℕ} (i : Fin a) :
    Fin.cast (by omega : (a+1)+b = (a+b)+1) (Fin.castAdd b i.succ) =
      (Fin.castAdd b i).succ := Fin.ext rfl

private theorem cast_lh_b {a b : ℕ} (i : Fin b) :
    Fin.cast (by omega : (a+1)+b = (a+b)+1) (Fin.natAdd (a+1) i) =
      (Fin.natAdd a i).succ := Fin.ext (by simp; omega)

private def lh {a b : ℕ} (p : Perm (Fin (a+b))) : Perm (Fin ((a+1)+b)) :=
  castPerm (by omega : (a+b)+1 = (a+1)+b) (liftHead p)

@[simp] private theorem lh_zero {a b : ℕ} (p : Perm (Fin (a+b))) :
    lh p (Fin.castAdd b 0) = 0 := by
  simp only [lh, castPerm_apply, show Fin.cast (by omega : (a+1)+b = (a+b)+1)
    (Fin.castAdd b 0) = 0 from rfl, liftHead_zero]
  rfl

@[simp] private theorem lh_a {a b : ℕ} (p : Perm (Fin (a+b))) (i : Fin a) :
    lh p (Fin.castAdd b i.succ) = Fin.cast (by omega) (p (Fin.castAdd b i)).succ := by
  simp only [lh, castPerm_apply, cast_lh_a, liftHead_succ]

@[simp] private theorem lh_b {a b : ℕ} (p : Perm (Fin (a+b))) (i : Fin b) :
    lh p (Fin.natAdd (a+1) i) = Fin.cast (by omega) (p (Fin.natAdd a i)).succ := by
  rw [lh, castPerm_apply, cast_lh_b, liftHead_succ]

private def rh {a b : ℕ} (p : Perm (Fin (a+b))) : Perm (Fin (a+(b+1))) :=
  liftHead p * (Fin.natAdd a (0 : Fin (b+1))).cycleRange

@[simp] private theorem rh_zero {a b : ℕ} (p : Perm (Fin (a+b))) :
    rh p (Fin.natAdd a 0) = 0 := by simp [rh, Fin.cycleRange_self]

@[simp] private theorem rh_a {a b : ℕ} (p : Perm (Fin (a+b))) (i : Fin a) :
    rh p (Fin.castAdd (b+1) i) = (p (Fin.castAdd b i)).succ := by
  rw [rh, mul_apply, Fin.cycleRange_of_lt (by change i.val < a+0; omega)]
  rw [show Fin.castAdd (b+1) i + 1 = (Fin.castAdd b i).succ by
    apply Fin.ext
    have hi := i.isLt
    change (i.val + 1 % ((a+b)+1)) % ((a+b)+1) = i.val+1
    rw [Nat.mod_eq_of_lt (by omega : 1 < (a+b)+1), Nat.mod_eq_of_lt (by omega)]]
  exact liftHead_succ p _

@[simp] private theorem rh_b {a b : ℕ} (p : Perm (Fin (a+b))) (i : Fin b) :
    rh p (Fin.natAdd a i.succ) = (p (Fin.natAdd a i)).succ := by
  rw [rh, mul_apply, Fin.cycleRange_of_gt (by change a+0 < a+(i.val+1); omega)]
  exact liftHead_succ p (Fin.natAdd a i)

private def leftHead {a b : ℕ} (p : Sh a b) : Sh (a+1) b :=
  ⟨lh p.1, by
    constructor
    · intro i j
      revert j
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.cases (fun h => False.elim (lt_irrefl _ h)) (fun j' _ => ?_) j
        simpa only [comp_apply, lh_zero, lh_a, Fin.lt_def, Fin.val_zero, Fin.val_cast,
          Fin.val_succ] using Nat.zero_lt_succ _
      · intro j
        refine Fin.cases (fun h => False.elim ((Fin.not_lt_zero _) h)) (fun j' h => ?_) j
        simp only [comp_apply, lh_a, Fin.lt_def, Fin.val_cast, Fin.val_succ]
        exact Nat.succ_lt_succ (p.2.1 (Fin.succ_lt_succ_iff.mp h))
    · intro i j h
      simp only [comp_apply, lh_b, Fin.lt_def, Fin.val_cast, Fin.val_succ]
      exact Nat.succ_lt_succ (p.2.2 h)⟩

private def rightHead {a b : ℕ} (p : Sh a b) : Sh a (b+1) :=
  ⟨rh p.1, by
    constructor
    · intro i j h
      simp only [comp_apply, rh_a, Fin.lt_def, Fin.val_succ]
      exact Nat.succ_lt_succ (p.2.1 h)
    · intro i j
      revert j
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.cases (fun h => False.elim (lt_irrefl _ h)) (fun j' _ => ?_) j
        simpa only [comp_apply, rh_zero, rh_b, Fin.lt_def, Fin.val_zero, Fin.val_succ]
          using Nat.zero_lt_succ _
      · intro j
        refine Fin.cases (fun h => False.elim ((Fin.not_lt_zero _) h)) (fun j' h => ?_) j
        simp only [comp_apply, rh_b, Fin.lt_def, Fin.val_succ]
        exact Nat.succ_lt_succ (p.2.2 (Fin.succ_lt_succ_iff.mp h))⟩

private theorem lh_sign {a b : ℕ} (p : Sh a b) :
    sign (leftHead p).1 = sign p.1 := by simp [leftHead, lh]

private theorem rh_sign {a b : ℕ} (p : Sh a b) :
    sign (rightHead p).1 = sign p.1 * (-1)^a := by simp [rightHead, rh, Fin.sign_cycleRange]

private theorem lh_inj {a b : ℕ} : Injective (@leftHead a b) := by
  intro p q h
  apply Subtype.ext
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have he := congrArg (fun s : Sh (a+1) b => (s.1 (Fin.castAdd b j.succ)).val) h
    simpa only [leftHead, lh_a, Fin.val_cast, Fin.val_succ, Nat.succ.injEq, Fin.val_inj] using he
  · have he := congrArg (fun s : Sh (a+1) b => (s.1 (Fin.natAdd (a+1) j)).val) h
    simpa only [leftHead, lh_b, Fin.val_cast, Fin.val_succ, Nat.succ.injEq, Fin.val_inj] using he

private theorem rh_inj {a b : ℕ} : Injective (@rightHead a b) := by
  intro p q h
  apply Subtype.ext
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have he := congrArg (fun s : Sh a (b+1) => (s.1 (Fin.castAdd (b+1) j)).val) h
    simpa only [rightHead, rh_a, Fin.val_succ, Nat.succ.injEq, Fin.val_inj] using he
  · have he := congrArg (fun s : Sh a (b+1) => (s.1 (Fin.natAdd a j.succ)).val) h
    simpa only [rightHead, rh_b, Fin.val_succ, Nat.succ.injEq, Fin.val_inj] using he

private theorem lh_surj {a b : ℕ} (p : Sh (a+1) b) (hp : p.1 (Fin.castAdd b 0) = 0) :
    ∃ q, leftHead q = p := by
  let h : (a+1)+b = (a+b)+1 := by omega
  let u := castPerm h p.1
  have hu : u 0 = 0 := by
    change Fin.cast h (p.1 (Fin.castAdd b 0)) = 0
    rw [hp]
    rfl
  let v := lowerHead u hu
  have hv : lh v = p.1 := by
    change castPerm h.symm (liftHead v) = p.1
    rw [lift_lower]
    exact castPerm_cancel h p.1
  have hg : good (k:=a) (m:=b) v := by
    constructor
    · intro i j hij
      have hs := p.2.1 (Fin.succ_lt_succ_iff.mpr hij)
      simpa only [← hv, comp_apply, lh_a, Fin.lt_def, Fin.val_cast, Fin.val_succ,
        Nat.add_lt_add_iff_right] using hs
    · intro i j hij
      have hs := p.2.2 hij
      simpa only [← hv, comp_apply, lh_b, Fin.lt_def, Fin.val_cast, Fin.val_succ,
        Nat.add_lt_add_iff_right] using hs
  exact ⟨⟨v,hg⟩, Subtype.ext hv⟩

private theorem rh_surj {a b : ℕ} (p : Sh a (b+1)) (hp : p.1 (Fin.natAdd a 0) = 0) :
    ∃ q, rightHead q = p := by
  let e := (Fin.natAdd a (0 : Fin (b+1))).cycleRange
  let u := p.1 * e⁻¹
  have hu : u 0 = 0 := by
    have h : e (Fin.natAdd a (0 : Fin (b+1))) = 0 := Fin.cycleRange_self _
    change p.1 (e.symm 0) = 0
    have he : e.symm 0 = Fin.natAdd a (0 : Fin (b+1)) := e.symm_apply_eq.mpr h.symm
    rw [he, hp]
  let v := lowerHead u hu
  have hv : rh v = p.1 := by
    change liftHead v * e = p.1
    rw [lift_lower]
    simp [u]
  have hg : good (k:=a) (m:=b) v := by
    constructor
    · intro i j hij
      have hs := p.2.1 hij
      simpa only [← hv, comp_apply, rh_a, Fin.lt_def, Fin.val_succ,
        Nat.add_lt_add_iff_right] using hs
    · intro i j hij
      have hs := p.2.2 (Fin.succ_lt_succ_iff.mpr hij)
      simpa only [← hv, comp_apply, rh_b, Fin.lt_def, Fin.val_succ,
        Nat.add_lt_add_iff_right] using hs
  exact ⟨⟨v,hg⟩, Subtype.ext hv⟩

private theorem head_case {a b : ℕ} (p : Sh a (b+1)) :
    (∃ i : Fin a, p.1 (Fin.castAdd (b+1) i) = 0 ∧ i.val = 0) ∨
      p.1 (Fin.natAdd a 0) = 0 := by
  let i := p.1.symm 0
  have hi : p.1 i = 0 := p.1.apply_symm_apply _
  revert hi
  generalize i = j
  refine Fin.addCases (fun u hu => ?_) (fun v hv => ?_) j
  · left
    refine ⟨u, hu, Nat.eq_zero_of_not_pos ?_⟩
    intro hh
    have hz := p.2.1 (show (⟨0, by omega⟩ : Fin a) < u from hh)
    have hc : p.1 (Fin.castAdd (b+1) (⟨0, by omega⟩ : Fin a)) < (0 : Fin (a+(b+1))) := by
      simpa only [Function.comp_apply, hu] using hz
    exact Fin.not_lt_zero _ hc
  · right
    by_contra hn
    have hh : (0 : Fin (b+1)) < v := Fin.pos_iff_ne_zero.mpr (by
      intro h
      exact hn (h ▸ hv))
    have hz := p.2.2 hh
    have hc : p.1 (Fin.natAdd a (0 : Fin (b+1))) < (0 : Fin (a+(b+1))) := by
      simpa only [Function.comp_apply, hv] using hz
    exact Fin.not_lt_zero _ hc

private def splitHead (a b : ℕ) : Sh a (b+1) ⊕ Sh (a+1) b ≃ Sh (a+1) (b+1) :=
  Equiv.ofBijective (Sum.elim leftHead rightHead) (by
    constructor
    · intro p q h
      cases p with
      | inl p =>
        cases q with
        | inl q => exact congrArg Sum.inl (lh_inj h)
        | inr q =>
          exfalso
          have hh := congrArg (fun t : Sh (a+1) (b+1) => t.1 (Fin.natAdd (a+1) 0)) h
          simp only [Sum.elim_inl, Sum.elim_inr, rightHead, leftHead, rh_zero, lh_b,
            Fin.ext_iff, Fin.val_cast, Fin.val_succ, Fin.val_zero] at hh
          omega
      | inr p =>
        cases q with
        | inr q => exact congrArg Sum.inr (rh_inj h)
        | inl q =>
          exfalso
          have hh := congrArg (fun t : Sh (a+1) (b+1) => t.1 (Fin.natAdd (a+1) 0)) h
          simp only [Sum.elim_inl, Sum.elim_inr, rightHead, leftHead, rh_zero, lh_b,
            Fin.ext_iff, Fin.val_cast, Fin.val_succ, Fin.val_zero] at hh
          omega
    · intro p
      rcases head_case p with ⟨i, hi, hz⟩ | hz
      · have he : i = 0 := Fin.ext hz
        rw [he] at hi
        obtain ⟨q,hq⟩ := lh_surj p hi
        exact ⟨Sum.inl q,hq⟩
      · obtain ⟨q,hq⟩ := rh_surj p hz
        exact ⟨Sum.inr q,hq⟩)

private def splitHeadZero (b : ℕ) : Sh 0 b ≃ Sh 0 (b+1) :=
  Equiv.ofBijective rightHead ⟨rh_inj, by
    intro p
    rcases head_case p with ⟨i,_,_⟩ | h
    · exact Fin.elim0 i
    · exact rh_surj p h⟩

private theorem rotation_sign (n : ℕ) (r : Fin (n+(n+1))) :
    sign (Equiv.addRight r) = 1 := by
  let d := n+(n+1)
  haveI : NeZero d := ⟨by dsimp [d]; omega⟩
  have hn (j : ℕ) : Fin.ofNat d (j+1) = Fin.ofNat d j + 1 := by
    apply Fin.ext
    exact Nat.add_mod j 1 d
  have hpow (j : ℕ) (i : Fin d) : ((finRotate d)^j) i = i + Fin.ofNat d j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply, finRotate_apply, ih, hn, add_assoc]
  have hr : Equiv.addRight r = (finRotate d)^r.val := by
    apply Equiv.ext
    intro i
    rw [hpow]
    change i + r = i + _
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt r.isLt).symm
  rw [hr, map_pow, sign_finRotate, ← pow_mul]
  have h : d-1 = 2*n := by dsimp [d]; omega
  rw [h, mul_assoc, pow_mul]
  norm_num

private theorem cyclicAlt {n : ℕ} (f : L [⋀^Fin (n+1)]→ₗ[R] L)
    (x : Fin (n+(n+1)) → L) :
    ∑ p : Perm (Fin (n+(n+1))), (sign p : ℤ) • jacobiCyc f (x ∘ p) =
      ((n+(n+1))*n.factorial*(n+1).factorial : ℕ) • jacobiSh f x := by
  classical
  let t := n+(n+1)
  change (∑ p : Perm (Fin t), (sign p : ℤ) •
    ∑ r : Fin t, body f f ((x ∘ p) ∘ Equiv.addRight r)) = _
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  have hr (r : Fin t) :
      (∑ p : Perm (Fin t), (sign p : ℤ) • body f f ((x ∘ p) ∘ Equiv.addRight r)) =
      ∑ p : Perm (Fin t), (sign p : ℤ) • body f f (x ∘ p) := by
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.addRight r))
    intro p
    change _ = (sign (p * Equiv.addRight r) : ℤ) • body f f (x ∘ ⇑(p * Equiv.addRight r))
    rw [Perm.sign_mul, rotation_sign, mul_one]
    rfl
  simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [fullAlt f f x, smul_smul, insertion_eq, Nat.mul_assoc]
  rfl

private theorem ratJacobi {L : Type*} [AddCommGroup L] [Module ℚ L] {n : ℕ}
    (f : L [⋀^Fin (n+1)]→ₗ[ℚ] L) (h : ∀ z, jacobiCyc f z = 0) :
    ∀ z, jacobiSh f z = 0 := by
  intro z
  have hz := cyclicAlt f z
  simp only [h, smul_zero, Finset.sum_const_zero] at hz
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hz
  exact (smul_eq_zero.mp hz.symm).resolve_left (by positivity)


private def asSum {a b : ℕ} (p : Perm (Fin (a+b))) : Perm (Fin a ⊕ Fin b) :=
  finSumFinEquiv.symm.permCongr p

private theorem asSum_mul {a b : ℕ} (p : Perm (Fin (a+b))) (q : BP a b) :
    asSum (p * block q) = asSum p * q.1.sumCongr q.2 := by
  ext i
  cases i <;> simp [asSum, Equiv.permCongr_apply]

private theorem block_one {a b : ℕ} : block ((1,1) : BP a b) = 1 := by
  apply Equiv.ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

private def cosets (a b : ℕ) : Sh a b ≃ Perm.ModSumCongr (Fin a) (Fin b) :=
  Equiv.ofBijective (fun p => (QuotientGroup.mk (asSum p.1))) (by
    constructor
    · intro p q h
      obtain ⟨s, hs⟩ := QuotientGroup.eq.mp h
      have he : asSum q.1 = asSum p.1 * s.1.sumCongr s.2 := by
        change s.1.sumCongr s.2 = (asSum p.1)⁻¹ * asSum q.1 at hs
        rw [hs, mul_inv_cancel_left]
      have hp : q.1 = p.1 * block s :=
        finSumFinEquiv.symm.permCongr.injective (he.trans (asSum_mul p.1 s).symm)
      have hq : (shuffleEquiv a b).symm (q,(1,1)) =
          (shuffleEquiv a b).symm (p,s) := by
        change q.1 * block (1,1) = p.1 * block s
        simpa only [block_one, mul_one] using hp
      exact (congrArg Prod.fst ((shuffleEquiv a b).symm.injective hq)).symm
    · intro c
      induction c using Quotient.inductionOn' with
      | h p =>
        let q := finSumFinEquiv.permCongr p
        have hq : asSum q = p := by
          ext i <;> simp [q, asSum, Equiv.permCongr_apply]
        refine ⟨normalize q, QuotientGroup.eq.mpr ?_⟩
        change (asSum (q * block (sorting q)))⁻¹ * p ∈ _
        rw [asSum_mul, hq, mul_inv_rev, inv_mul_cancel_right]
        exact ⟨(((sorting q).1)⁻¹, ((sorting q).2)⁻¹), by
          ext i; cases i <;> rfl⟩)

private def tailMap {a : ℕ} (w : L [⋀^Fin (a+1)]→ₗ[R] N) :
    L [⋀^Fin a]→ₗ[R] (L →ₗ[R] N) where
  toFun z :=
    { toFun := fun y => w.curryLeft y z
      map_add' := fun y y' => by rw [map_add]; rfl
      map_smul' := fun r y => by rw [map_smul]; rfl }
  map_update_add' z i u v := by
    ext y
    exact (w.curryLeft y).map_update_add z i u v
  map_update_smul' z i c u := by
    ext y
    exact (w.curryLeft y).map_update_smul z i c u
  map_eq_zero_of_eq' z i j hij hne := by
    ext y
    exact (w.curryLeft y).map_eq_zero_of_eq z hij hne

private def evalTensor : TensorProduct R (L →ₗ[R] N) L →ₗ[R] N :=
  TensorProduct.lift (LinearMap.id : (L →ₗ[R] N) →ₗ[R] (L →ₗ[R] N))

private def insMap {a b : ℕ} (f : L [⋀^Fin b]→ₗ[R] L)
    (w : L [⋀^Fin (a+1)]→ₗ[R] N) : L [⋀^Fin (a+b)]→ₗ[R] N :=
  evalTensor.compAlternatingMap (((tailMap w).domCoprod f).domDomCongr finSumFinEquiv)

private theorem insMap_apply {a b : ℕ} (f : L [⋀^Fin b]→ₗ[R] L)
    (w : L [⋀^Fin (a+1)]→ₗ[R] N) (x : Fin (a+b) → L) :
    insMap f w x = insertion f w x := by
  classical
  change evalTensor (((tailMap w).domCoprod f) (x ∘ finSumFinEquiv)) = _
  rw [AlternatingMap.domCoprod_apply, MultilinearMap.sum_apply, map_sum]
  symm
  apply Fintype.sum_equiv (cosets a b)
  intro p
  change _ = evalTensor (AlternatingMap.domCoprod.summand (tailMap w) f
    (Quotient.mk'' (asSum p.1)) (x ∘ finSumFinEquiv))
  rw [AlternatingMap.domCoprod.summand_mk'']
  simp only [MultilinearMap.smul_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, map_smul, sign_permCongr, asSum, Equiv.permCongr_apply]
  change (sign p.1 : ℤ) • body f w (x ∘ p.1) = (sign p.1 : ℤ) • _
  congr 1
  change body f w (x ∘ p.1) = evalTensor (TensorProduct.tmul R
    (tailMap w _) (f _))
  rw [show ∀ (z : Fin a → L) (y : L), evalTensor
      (TensorProduct.tmul R (tailMap w z) y) = w (Fin.cons y z) from by intros; rfl]
  simp [body, Function.comp_def]

private def diffMap {a b : ℕ} (f : L [⋀^Fin b]→ₗ[R] L) :
    (L [⋀^Fin (a+1)]→ₗ[R] N) →ₗ[R] (L [⋀^Fin (a+b)]→ₗ[R] N) where
  toFun := insMap f
  map_add' u v := by
    ext x
    simp only [AlternatingMap.add_apply, insMap_apply, insertion, body, smul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    ext x
    simp only [RingHom.id_apply, AlternatingMap.smul_apply, insMap_apply, insertion, body,
      smul_comm (sign _ : ℤ) r, Finset.smul_sum]

private theorem diffMap_apply {a b : ℕ} (f : L [⋀^Fin b]→ₗ[R] L)
    (w : L [⋀^Fin (a+1)]→ₗ[R] R) (x : Fin (a+b) → L) :
    diffMap f w x = cochainDiffEval f w x := by
  change insMap f w x = _
  rw [insMap_apply, insertion_eq]
  rfl


private theorem body_rh {a b : ℕ} (f : L [⋀^Fin (b+1)]→ₗ[R] L)
    (w : L [⋀^Fin (a+1)]→ₗ[R] N)
    (y : L) (z : Fin (a+b) → L) (q : Sh a b) :
    body f w (Fin.cons y z ∘ (rightHead q).1) =
      w (Fin.cons (f (Fin.cons y (z ∘ q.1 ∘ Fin.natAdd a))) (z ∘ q.1 ∘ Fin.castAdd b)) := by
  have h₁ : (Fin.cons y z ∘ (rightHead q).1) ∘ Fin.natAdd a =
      Fin.cons y (z ∘ q.1 ∘ Fin.natAdd a) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [Function.comp_apply, rightHead, rh_zero, rh_b, Fin.cons_zero, Fin.cons_succ]
  have h₂ : (Fin.cons y z ∘ (rightHead q).1) ∘ Fin.castAdd (b+1) =
      z ∘ q.1 ∘ Fin.castAdd b := by
    funext i
    simp only [Function.comp_apply, rightHead, rh_a, Fin.cons_succ]
  rw [body, h₁, h₂]

private theorem body_lh {a n : ℕ} (f : L [⋀^Fin (n+1)]→ₗ[R] L)
    (w : L [⋀^Fin ((a+1)+1)]→ₗ[R] N)
    (y : L) (z : Fin ((a+1)+n) → L) (q : Sh a (n+1)) :
    body f w (Fin.cons y z ∘ (leftHead q).1) =
      w (Fin.cons (f ((z ∘ Fin.cast (by omega)) ∘ q.1 ∘ Fin.natAdd a))
        (Fin.cons y ((z ∘ Fin.cast (by omega)) ∘ q.1 ∘ Fin.castAdd (n+1)))) := by
  have h (j : Fin (a+(n+1))) :
      Fin.cast (by omega : (a+(n+1))+1 = (a+1)+(n+1)) j.succ =
        (Fin.cast (by omega : a+(n+1) = (a+1)+n) j).succ := Fin.ext rfl
  have h₁ : (Fin.cons y z ∘ (leftHead q).1) ∘ Fin.natAdd (a+1) =
      (z ∘ Fin.cast (by omega)) ∘ q.1 ∘ Fin.natAdd a := by
    funext i
    simp only [Function.comp_apply, leftHead, lh_b, h, Fin.cons_succ]
  have h₂ : (Fin.cons y z ∘ (leftHead q).1) ∘ Fin.castAdd (n+1) =
      Fin.cons y ((z ∘ Fin.cast (by omega)) ∘ q.1 ∘ Fin.castAdd (n+1)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [Function.comp_apply, leftHead, lh_zero, lh_a, h, Fin.cons_zero, Fin.cons_succ]
  rw [body, h₁, h₂]

private def nestedTerm {a n : ℕ} (f : L [⋀^Fin (n+1)]→ₗ[R] L)
    (w : L [⋀^Fin (a+1)]→ₗ[R] N) (x : Fin ((a+n)+(n+1)) → L)
    (t : Tri a n (n+1)) : N :=
  (sign t.1 : ℤ) • w (Fin.cons
    (f (Fin.cons (f (x ∘ t.1 ∘ Fin.natAdd (a+n)))
      (x ∘ t.1 ∘ Fin.castAdd (n+1) ∘ Fin.natAdd a)))
    (x ∘ t.1 ∘ Fin.castAdd (n+1) ∘ Fin.castAdd n))

private theorem nested_zero {k n : ℕ} (f : L [⋀^Fin (n+1)]→ₗ[R] L)
    (w : L [⋀^Fin (k+1)]→ₗ[R] N)
    (x : Fin ((k+n)+(n+1)) → L) (hj : ∀ z, jacobiSh f z = 0) :
    ∑ t : Tri k n (n+1), nestedTerm f w x t = 0 := by
  classical
  let x' := x ∘ Fin.cast (Nat.add_assoc k n (n+1)).symm
  calc
    _ = ∑ p : Sh k (n+(n+1)), ∑ q : Sh n (n+1),
        (sign p.1 : ℤ) • (sign q.1 : ℤ) •
          w (Fin.cons (body f f (x' ∘ p.1 ∘ Fin.natAdd k ∘ q.1))
            (x' ∘ p.1 ∘ Fin.castAdd (n+(n+1)))) := by
      rw [← Fintype.sum_prod_type']
      symm
      apply Fintype.sum_equiv (rightTriple k n (n+1))
      rintro ⟨p,q⟩
      have hp : ((rightTriple k n (n+1)) (p,q)).1 = rightPack p q := rfl
      simp only [nestedTerm, hp, sign_rightPack,
        Units.val_mul, mul_smul, body, Function.comp_def, rightPack_a, rightPack_b, rightPack_c, x']
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      let z := x' ∘ p.1 ∘ Fin.natAdd k
      let yz := x' ∘ p.1 ∘ Fin.castAdd (n+(n+1))
      let ev : L →ₗ[R] N :=
        { toFun := fun y => w.curryLeft y yz
          map_add' := fun u v => by rw [map_add]; rfl
          map_smul' := fun r u => by rw [map_smul]; rfl }
      rw [← Finset.smul_sum]
      change (sign p.1 : ℤ) • (∑ q : Sh n (n+1), (sign q.1 : ℤ) •
        ev (body f f (z ∘ q.1))) = 0
      simp only [← map_zsmul ev, ← map_sum]
      rw [map_zsmul]
      change (sign p.1 : ℤ) • ev (insertion f f z) = 0
      rw [insertion_eq]
      change (sign p.1 : ℤ) • ev (jacobiSh f z) = 0
      rw [hj, map_zero, smul_zero]

private theorem nested_expansion {k n : ℕ} (f : L [⋀^Fin (n+1)]→ₗ[R] L)
    (w : L [⋀^Fin (k+1)]→ₗ[R] N)
    (x : Fin ((k+n)+(n+1)) → L) (hj : ∀ z, jacobiSh f z = 0) :
    (∑ p : Sh (k+n) (n+1), ∑ q : Sh k n, (sign p.1 : ℤ) •
        (sign (rightHead q).1 : ℤ) • body f w
          (Fin.cons (f (x ∘ p.1 ∘ Fin.natAdd (k+n)))
            (x ∘ p.1 ∘ Fin.castAdd (n+1)) ∘ (rightHead q).1)) = 0 := by
  calc
    _ = ((-1 : ℤ)^k) • ∑ t : Tri k n (n+1), nestedTerm f w x t := by
      rw [Finset.smul_sum, ← Fintype.sum_prod_type']
      apply Fintype.sum_equiv (leftTriple k n (n+1))
      rintro ⟨p,q⟩
      have hpow (u : ℕ) : (((-1 : ℤˣ)^u : ℤˣ) : ℤ) = (-1)^u := by
        induction u with
        | zero => rfl
        | succ k ih => rw [pow_succ, Units.val_mul, ih, pow_succ]; rfl
      rw [rh_sign, body_rh, Units.val_mul, hpow]
      have hp : ((leftTriple k n (n+1)) (p,q)).1 = leftPack p q := rfl
      simp only [nestedTerm, hp, sign_leftPack,
        Units.val_mul, Units.val_neg, Units.val_one, Function.comp_def,
        leftPack_a, leftPack_b, leftPack_c]
      simp only [smul_smul]
      congr 1
      ring
    _ = 0 := by rw [nested_zero f w x hj, smul_zero]

private def boolBlocks (b : ℕ) : Fin b ⊕ Fin b ≃ Fin b × Bool where
  toFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  invFun i := if i.2 then Sum.inr i.1 else Sum.inl i.1
  left_inv i := by cases i <;> rfl
  right_inv := by rintro ⟨i, _ | _⟩ <;> rfl

private def flipBlocks (b : ℕ) : Perm (Fin (b+b)) :=
  (boolBlocks b).symm.trans finSumFinEquiv |>.permCongr
    (Equiv.prodCongrRight fun _ => Equiv.swap false true)

@[simp] private theorem flipBlocks_left {b : ℕ} (i : Fin b) :
    flipBlocks b (Fin.castAdd b i) = Fin.natAdd b i := by
  simp only [flipBlocks, Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.symm_symm]
  change finSumFinEquiv ((boolBlocks b).symm (i, Equiv.swap false true false)) = _
  rw [Equiv.swap_apply_left]
  rfl

@[simp] private theorem flipBlocks_right {b : ℕ} (i : Fin b) :
    flipBlocks b (Fin.natAdd b i) = Fin.castAdd b i := by
  simp only [flipBlocks, Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply,
    finSumFinEquiv_symm_apply_natAdd, Equiv.symm_symm]
  change finSumFinEquiv ((boolBlocks b).symm (i, Equiv.swap false true true)) = _
  rw [Equiv.swap_apply_right]
  rfl

private theorem sign_flipBlocks (b : ℕ) :
    sign (flipBlocks b) = (-1)^b := by
  simp [flipBlocks, sign_prodCongrRight, sign_swap]

private def tripleFlip (a b : ℕ) : Perm (Fin ((a+b)+b)) :=
  castPerm (Nat.add_assoc a b b).symm (block (1,flipBlocks b))

@[simp] private theorem tripleFlip_a {a b : ℕ} (i : Fin a) :
    tripleFlip a b (Fin.castAdd b (Fin.castAdd b i)) = Fin.castAdd b (Fin.castAdd b i) := by
  simp only [tripleFlip, castPerm_apply, cast_assoc_a, block_left, one_apply]
  exact Fin.ext rfl

@[simp] private theorem tripleFlip_b {a b : ℕ} (i : Fin b) :
    tripleFlip a b (Fin.castAdd b (Fin.natAdd a i)) = Fin.natAdd (a+b) i := by
  simp only [tripleFlip, castPerm_apply, cast_assoc_b, block_right, flipBlocks_left]
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]
  omega

@[simp] private theorem tripleFlip_c {a b : ℕ} (i : Fin b) :
    tripleFlip a b (Fin.natAdd (a+b) i) = Fin.castAdd b (Fin.natAdd a i) := by
  simp only [tripleFlip, castPerm_apply, cast_assoc_c, block_right, flipBlocks_right]
  exact Fin.ext rfl

private def swapTriple {a b : ℕ} (p : Tri a b b) : Tri a b b :=
  ⟨p.1 * tripleFlip a b, by
    have ⟨h₁,h₂,h₃⟩ := p.2
    refine ⟨?_,?_,?_⟩ <;> intro i j h <;>
      simp only [Function.comp_apply, mul_apply, tripleFlip_a, tripleFlip_b, tripleFlip_c]
    · exact h₁ h
    · exact h₃ h
    · exact h₂ h⟩

private theorem swapTriple_twice {a b : ℕ} (p : Tri a b b) : swapTriple (swapTriple p) = p := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  refine Fin.addCases (fun j => Fin.addCases (fun k => ?_) (fun k => ?_) j) (fun j => ?_) i <;>
    simp only [swapTriple, mul_apply, tripleFlip_a, tripleFlip_b, tripleFlip_c]

private theorem swapTwoHeads {a : ℕ} (w : L [⋀^Fin ((a+1)+1)]→ₗ[R] N)
    (u v : L) (z : Fin a → L) :
    w (Fin.cons u (Fin.cons v z)) = -w (Fin.cons v (Fin.cons u z)) := by
  let j₀ : Fin ((a+1)+1) := (0 : Fin (a+1)).succ
  have hj : (0 : Fin ((a+1)+1)) ≠ j₀ := (Fin.succ_ne_zero _).symm
  let s := Equiv.swap (0 : Fin ((a+1)+1)) j₀
  have h : Fin.cons u (Fin.cons v z) = Fin.cons v (Fin.cons u z) ∘ s := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp only [Function.comp_apply, s, swap_apply_left, j₀, Fin.cons_zero, Fin.cons_succ]
    · simp only [Function.comp_apply, ← show j₀ = (0 : Fin (a+1)).succ from rfl,
        s, swap_apply_right, j₀, Fin.cons_zero, Fin.cons_succ]
    · have h₀ : k.succ.succ ≠ (0 : Fin ((a+1)+1)) := Fin.succ_ne_zero _
      have h₁ : k.succ.succ ≠ j₀ := by
        intro h
        exact Fin.succ_ne_zero k (Fin.succ_injective _ h)
      simp [Function.comp_def, s, Equiv.swap_apply_of_ne_of_ne h₀ h₁]
  conv_lhs => rw [h]
  rw [AlternatingMap.map_perm, show sign s = -1 from sign_swap hj]
  simp

private def disjointTerm {a b : ℕ} (f : L [⋀^Fin b]→ₗ[R] L)
    (w : L [⋀^Fin ((a+1)+1)]→ₗ[R] N) (x : Fin ((a+b)+b) → L)
    (t : Tri a b b) : N :=
  (sign t.1 : ℤ) • w (Fin.cons
    (f (x ∘ t.1 ∘ Fin.castAdd b ∘ Fin.natAdd a))
    (Fin.cons (f (x ∘ t.1 ∘ Fin.natAdd (a+b)))
      (x ∘ t.1 ∘ Fin.castAdd b ∘ Fin.castAdd b)))

private theorem disjoint_zero {a b : ℕ} (f : L [⋀^Fin b]→ₗ[R] L)
    (w : L [⋀^Fin ((a+1)+1)]→ₗ[R] N) (x : Fin ((a+b)+b) → L) (he : Even b) :
    ∑ t : Tri a b b, disjointTerm f w x t = 0 := by
  classical
  have hs : sign (tripleFlip a b) = 1 := by
    simp [tripleFlip, sign_flipBlocks, he.neg_one_pow]
  refine Finset.sum_involution (fun p _ => swapTriple p) (fun p _ => ?_)
    (fun p _ hp h => ?_) (fun _ _ => Finset.mem_univ _) (fun p _ => swapTriple_twice p)
  · unfold disjointTerm
    simp only [swapTriple, Function.comp_def, Perm.sign_mul, hs, mul_one, mul_apply,
      tripleFlip_a, tripleFlip_b, tripleFlip_c]
    rw [swapTwoHeads w, smul_neg, neg_add_cancel]
  · apply hp
    have hfun : (x ∘ p.1 ∘ Fin.castAdd b ∘ Fin.natAdd a) =
        (x ∘ p.1 ∘ Fin.natAdd (a+b)) := by
      funext i
      have ht := congrArg (fun t : Tri a b b => t.1 (Fin.natAdd (a+b) i)) h
      simpa only [swapTriple, mul_apply, tripleFlip_c, Function.comp_apply] using congrArg x ht
    unfold disjointTerm
    rw [hfun, w.map_eq_zero_of_eq _ (i:=0) (j:=(0 : Fin (a+1)).succ) rfl
      (Fin.succ_ne_zero _).symm, smul_zero]


private def shiftSh {a a' : ℕ} (h : a = a') (b : ℕ) : Sh a b ≃ Sh a' b := by
  subst a'
  exact Equiv.refl _

private theorem shiftSh_val {a a' b : ℕ} (h : a = a') (p : Sh a b) :
    (shiftSh h b p).1 = castPerm (congrArg (·+b) h) p.1 := by subst a'; rfl

private theorem disjoint_expansion {a n : ℕ} (f : L [⋀^Fin (n+1)]→ₗ[R] L)
    (w : L [⋀^Fin ((a+1)+1)]→ₗ[R] N)
    (x : Fin (((a+1)+n)+(n+1)) → L) (he : Even (n+1)) :
    (∑ p : Sh ((a+1)+n) (n+1), ∑ q : Sh a (n+1), (sign p.1 : ℤ) •
        (sign (leftHead q).1 : ℤ) • body f w
          (Fin.cons (f (x ∘ p.1 ∘ Fin.natAdd ((a+1)+n)))
            (x ∘ p.1 ∘ Fin.castAdd (n+1)) ∘ (leftHead q).1)) = 0 := by
  let h : (a+1)+n = a+(n+1) := by omega
  let x' := x ∘ Fin.cast (congrArg (·+(n+1)) h.symm)
  calc
    _ = ∑ t : Tri a (n+1) (n+1), disjointTerm f w x' t := by
      rw [← Fintype.sum_prod_type']
      apply Fintype.sum_equiv (((shiftSh h (n+1)).prodCongr (Equiv.refl _)).trans
        (leftTriple a (n+1) (n+1)))
      rintro ⟨p,q⟩
      change _ = disjointTerm f w x' ((leftTriple a (n+1) (n+1)) (shiftSh h (n+1) p,q))
      have hp : ((leftTriple a (n+1) (n+1)) (shiftSh h (n+1) p,q)).1 =
          leftPack (shiftSh h (n+1) p) q := rfl
      have hs : sign (leftPack (shiftSh h (n+1) p) q) = sign p.1 * sign q.1 := by
        rw [sign_leftPack, shiftSh_val, sign_castPerm]
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, lh_sign,
        body_lh, disjointTerm, hp, hs,
        Units.val_mul, mul_smul]
      apply congrArg (fun v => (sign p.1 : ℤ) • (sign q.1 : ℤ) • w v)
      congr 1
      · apply congrArg (fun v : Fin (n+1) → L => f v)
        funext i
        simp only [Function.comp_apply, leftPack_b, x', shiftSh_val, castPerm_apply, Fin.cast_cast]
        apply congrArg (fun j => x (p.1 j))
        exact Fin.ext rfl
      · funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero, Function.comp_apply, leftPack_c, x', shiftSh_val,
            castPerm_apply, Fin.cast_cast]
          apply congrArg (fun v : Fin (n+1) → L => f v)
          funext i
          simp only [Function.comp_apply, leftPack_c, x', shiftSh_val,
            castPerm_apply, Fin.cast_cast]
          apply congrArg (fun j => x (p.1 j))
          apply Fin.ext
          simp only [Fin.val_cast, Fin.val_natAdd]
          omega
        · simp only [Fin.cons_succ, Function.comp_apply, leftPack_a, x', shiftSh_val,
            castPerm_apply, Fin.cast_cast]
          apply congrArg (fun j => x (p.1 j))
          exact Fin.ext rfl
    _ = 0 := disjoint_zero f w x' he

private theorem diffSquare {k n : ℕ} (he : Even (n+1)) (f : L [⋀^Fin (n+1)]→ₗ[R] L)
    (w : L [⋀^Fin (k+1)]→ₗ[R] R) (dw : L [⋀^Fin ((k+n)+1)]→ₗ[R] R)
    (hd : ∀ y, dw y = cochainDiffEval f w y) (hj : ∀ z, jacobiSh f z = 0)
    (x : Fin ((k+n)+(n+1)) → L) : cochainDiffEval f dw x = 0 := by
  have hd' : ∀ y, dw y = insertion f w y := fun y => (hd y).trans (insertion_eq f w y).symm
  change (∑ s ∈ unshuffles (k+n) (n+1), (sign s : ℤ) • body f dw (x ∘ s)) = 0
  rw [← insertion_eq]
  simp only [insertion, body, hd', Finset.smul_sum]
  change (∑ p : Sh (k+n) (n+1), ∑ q : Sh k (n+1), (sign p.1 : ℤ) •
    (sign q.1 : ℤ) • body f w
      (Fin.cons (f (x ∘ p.1 ∘ Fin.natAdd (k+n)))
        (x ∘ p.1 ∘ Fin.castAdd (n+1)) ∘ q.1)) = 0
  cases k with
  | zero =>
    simp only [← (splitHeadZero n).sum_comp]
    exact nested_expansion f w x hj
  | succ a =>
    simp only [← (splitHead a n).sum_comp, Fintype.sum_sum_type]
    rw [Finset.sum_add_distrib]
    exact (add_eq_zero_iff_eq_neg.mpr
      ((disjoint_expansion f w x he).trans (neg_eq_zero.mpr (nested_expansion f w x hj)).symm))


private theorem alt2 {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (f : L [⋀^Fin 2]→ₗ[R] L) (a b : L) : f ![a,b] = -f ![b,a] := by
  have he : ![a,b] = ![b,a] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i
    fin_cases i <;> rfl
  rw [he, AlternatingMap.map_perm, sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp


private theorem binBody {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (f : L [⋀^Fin 2]→ₗ[R] L) (x : Fin 3 → L) (p : Perm (Fin 3)) :
    f (Fin.cons (f (x ∘ p ∘ Fin.natAdd 1)) (x ∘ p ∘ Fin.castAdd 2)) =
      f ![f ![x (p 1), x (p 2)], x (p 0)] := by
  have hi : x ∘ p ∘ Fin.natAdd 1 = ![x (p 1), x (p 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [hi]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem binCyc {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (f : L [⋀^Fin 2]→ₗ[R] L) (x : Fin 3 → L) :
    jacobiCyc f x = f ![f ![x 1,x 2], x 0] + f ![f ![x 2,x 0], x 1] +
      f ![f ![x 0,x 1], x 2] := by
  rw [jacobiCyc, Fin.sum_univ_three]
  rw [binBody f x (Equiv.addRight (0 : Fin 3)),
    binBody f x (Equiv.addRight (1 : Fin 3)),
    binBody f x (Equiv.addRight (2 : Fin 3))]
  rfl

private theorem binSh {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (f : L [⋀^Fin 2]→ₗ[R] L) (x : Fin 3 → L) : jacobiSh f x = jacobiCyc f x := by
  let s := Equiv.swap (0 : Fin 3) 1
  let r := Equiv.addRight (2 : Fin 3)
  have hu : unshuffles 1 2 = {1,s,r} := by decide
  have h₁ : (1 : Perm (Fin 3)) ∉ ({s,r} : Finset _) := by decide
  have h₂ : s ∉ ({r} : Finset _) := by decide
  have hs : sign s = -1 := sign_swap (by decide : (0 : Fin 3) ≠ 1)
  have hr : sign r = 1 := by
    have h : r = Equiv.swap (0 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2 := by decide
    rw [h, Perm.sign_mul, sign_swap (by decide : (0 : Fin 3) ≠ 2),
      sign_swap (by decide : (1 : Fin 3) ≠ 2)]
    decide
  rw [jacobiSh, hu, Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton,
    hs, hr, Perm.sign_one, binCyc]
  simp only [Units.val_neg, Units.val_one, one_zsmul, neg_one_zsmul]
  rw [binBody f x 1, binBody f x s, binBody f x r]
  change f ![f ![x 1,x 2],x 0] + (-f ![f ![x 0,x 2],x 1] + f ![f ![x 0,x 1],x 2]) =
    f ![f ![x 1,x 2],x 0] + f ![f ![x 2,x 0],x 1] + f ![f ![x 0,x 1],x 2]
  rw [alt2 f (x 2) (x 0)]
  change _ = _ + f.curryLeft (- f ![x 0,x 2]) ![x 1] + _
  rw [map_neg]
  change _ = _ + -f ![f ![x 0,x 2],x 1] + _
  abel

private theorem binary {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (f : L [⋀^Fin 2]→ₗ[R] L) :
    (∀ x, jacobiSh f x = jacobiCyc f x) ∧
      ((∀ x, jacobiCyc f x = 0) ↔
        ∀ a b c : L, f ![a, f ![b, c]] = f ![f ![a, b], c] + f ![b, f ![a, c]]) := by
  refine ⟨binSh f, ?_⟩
  have h (x : Fin 3 → L) : jacobiCyc f x =
      -f ![x 0, f ![x 1,x 2]] + (f ![f ![x 0,x 1], x 2] + f ![x 1, f ![x 0,x 2]]) := by
    rw [binCyc, alt2 f (f ![x 1,x 2]) (x 0), alt2 f (f ![x 2,x 0]) (x 1),
      alt2 f (x 2) (x 0)]
    have he : f ![x 1, -f ![x 0,x 2]] = - f ![x 1, f ![x 0,x 2]] := by
      let v := ![x 1,f ![x 0,x 2]]
      have hv : ![x 1,-f ![x 0,x 2]] = Function.update v 1 ((-1:R) • f ![x 0,x 2]) := by
        funext i
        fin_cases i <;> simp [v, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hv, f.map_update_smul]
      rw [neg_one_smul]
      apply congrArg Neg.neg
      apply congrArg (fun v : Fin 2 → L => f v)
      funext i
      fin_cases i <;> simp [v, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [he]
    abel
  constructor
  · intro hz a b c
    have hx := hz ![a,b,c]
    rw [h, neg_add_eq_zero] at hx
    exact hx
  · intro hz x
    rw [h, hz, neg_add_cancel]

private def e {d : ℕ} (i : Fin d) : Fin d → ℚ := fun j => if i=j then 1 else 0
private def eval3 (v : Fin 3 → Fin 3 → ℚ) : ℚ :=
    v 0 0 * (v 1 1 * v 2 2 - v 1 2 * v 2 1) -
    v 0 1 * (v 1 0 * v 2 2 - v 1 2 * v 2 0) +
    v 0 2 * (v 1 0 * v 2 1 - v 1 1 * v 2 0)
private theorem det3 (v : Fin 3 → Fin 3 → ℚ) : Matrix.det (Matrix.of v) = eval3 v := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, eval3]
  ring
private def eval4 (v : Fin 4 → Fin 4 → ℚ) : ℚ :=
  ∑ j : Fin 4, (-1)^j.val * v 0 j * eval3 (fun r c => v r.succ (j.succAbove c))
private theorem det4 (v : Fin 4 → Fin 4 → ℚ) : Matrix.det (Matrix.of v) = eval4 v := by
  rw [Matrix.det_succ_row_zero]
  unfold eval4
  apply Finset.sum_congr rfl
  intro j _
  change _ * _ * Matrix.det (Matrix.of _) = _
  rw [det3]
  rfl
private def quart : (Fin 4 → ℚ) [⋀^Fin 4]→ₗ[ℚ] (Fin 4 → ℚ) :=
  Matrix.detRowAlternating.smulRight (e 0)
private def qfun (v : Fin 4 → Fin 4 → ℚ) (i : Fin 4) : ℚ := eval4 v * e 0 i
private theorem quart_eq : ⇑quart = qfun := by
  funext v i
  change Matrix.det (Matrix.of v) * e 0 i = _
  rw [det4]
  rfl
private def quartX : Fin 7 → Fin 4 → ℚ := ![e 0,e 1,e 1,e 2,e 3,e 2,e 3]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3500 in
private theorem quarticCalc : jacobiCyc (n:=3) quart quartX 0 = 1 := by
  simp only [jacobiCyc, Finset.sum_apply]
  change (∑ r : Fin 7, quart (Fin.cons (quart (quartX ∘ Equiv.addRight r ∘ Fin.natAdd 3))
    (quartX ∘ Equiv.addRight r ∘ Fin.castAdd 4)) 0) = 1
  simp only [quart_eq]
  decide +kernel

private def coord {d m : ℕ} (idx : Fin m → Fin d) :
    (Fin d → ℚ) [⋀^Fin m]→ₗ[ℚ] ℚ :=
  Matrix.detRowAlternating.compLinearMap
    {toFun := fun z => z ∘ idx
     map_add' := by intros; rfl
     map_smul' := by intros; rfl}
private def tr : (Fin 8 → ℚ) [⋀^Fin 3]→ₗ[ℚ] (Fin 8 → ℚ) :=
  (coord ![0,1,2]).smulRight (e 6) + (coord ![3,4,5]).smulRight (e 7)
private def om : (Fin 8 → ℚ) [⋀^Fin 2]→ₗ[ℚ] ℚ := coord ![6,7]
private def tfun (z : Fin 3 → Fin 8 → ℚ) (j : Fin 8) : ℚ :=
  eval3 (fun r c => z r (![0,1,2] c)) * e 6 j + eval3 (fun r c => z r (![3,4,5] c)) * e 7 j
private def ofun (z : Fin 2 → Fin 8 → ℚ) : ℚ := z 0 6 * z 1 7 - z 0 7 * z 1 6
private theorem tr_eq : ⇑tr = tfun := by
  funext z j
  change Matrix.det (Matrix.of (fun (r c : Fin 3) => z r (![0,1,2] c))) * e 6 j +
    Matrix.det (Matrix.of (fun (r c : Fin 3) => z r (![3,4,5] c))) * e 7 j = _
  rw [det3, det3]
  rfl
private theorem om_eq : ⇑om = ofun := by
  funext z
  change Matrix.det (Matrix.of (fun (r c : Fin 2) => z r (![6,7] c))) = _
  rw [Matrix.det_fin_two]
  rfl
private theorem sig {n : ℕ} (p : Perm (Fin n)) : sign p = signAux p := by
  induction p using Equiv.Perm.swap_induction_on with
  | one => simp [signAux_one]
  | swap_mul s i j h ih => rw [Perm.sign_mul, signAux_mul, ih, sign_swap h, signAux_swap h]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4000 in
private theorem ternaryCalc :
    (∑ s ∈ unshuffles 3 3, (sign s : ℤ) •
      cochainDiffEval tr om (Fin.cons (tr (e ∘ (Fin.castLE (by decide : 6 ≤ 8)) ∘ s ∘ Fin.natAdd 3))
        (e ∘ (Fin.castLE (by decide : 6 ≤ 8)) ∘ s ∘ Fin.castAdd 3))) ≠ (0 : ℚ) := by
  simp only [cochainDiffEval, tr_eq, sig]
  change (∑ s ∈ unshuffles 3 3, (signAux s : ℤ) •
    ∑ r ∈ unshuffles 1 3, (signAux r : ℤ) •
      om (Fin.cons (tfun (Fin.cons (tfun (e ∘ Fin.castLE (by decide : 6 ≤ 8) ∘ s ∘ Fin.natAdd 3))
        (e ∘ Fin.castLE (by decide : 6 ≤ 8) ∘ s ∘ Fin.castAdd 3) ∘ r ∘ Fin.natAdd 1))
        (Fin.cons (tfun (e ∘ Fin.castLE (by decide : 6 ≤ 8) ∘ s ∘ Fin.natAdd 3))
        (e ∘ Fin.castLE (by decide : 6 ≤ 8) ∘ s ∘ Fin.castAdd 3) ∘ r ∘ Fin.castAdd 3))) ≠ 0
  simp only [om_eq]
  decide +kernel


set_option maxRecDepth 3000 in
private theorem quarticExample :
    ∃ f : (Fin 4 → ℚ) [⋀^Fin 4]→ₗ[ℚ] (Fin 4 → ℚ),
      (∀ z, jacobiSh f z = 0) ∧ ∃ z, jacobiCyc f z ≠ 0 := by
  refine ⟨quart, ?_, quartX, ?_⟩
  · intro z
    have hz : (insMap quart quart) z = 0 :=
      (insMap quart quart).map_linearDependent z (fun h => by
        have hc := h.fintype_card_le_finrank
        simpa [Module.finrank_pi] using hc)
    rw [insMap_apply, insertion_eq] at hz
    exact hz
  · intro h
    have hh := congrFun h (0 : Fin 4)
    rw [quarticCalc] at hh
    exact one_ne_zero hh

private theorem tr_low (z : Fin 3 → Fin 8 → ℚ) (i : Fin 8) (hi : i.val < 6) :
    tr z i = 0 := by
  have h6 : (6 : Fin 8) ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    change 6 = i.val at hv
    omega
  have h7 : (7 : Fin 8) ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    change 7 = i.val at hv
    omega
  simp [tr_eq, tfun, e, h6, h7]

private theorem eval3_row_zero (v : Fin 3 → Fin 3 → ℚ) (h : ∀ j, v 0 j = 0) : eval3 v = 0 := by
  simp [eval3,h]

private theorem tr_nested (u : Fin 3 → Fin 8 → ℚ) (v : Fin 2 → Fin 8 → ℚ) :
    tr (Fin.cons (tr u) v) = 0 := by
  funext i
  have ha : eval3 (fun r c => (Fin.cons (α := fun _ => Fin 8 → ℚ) (tr u) v) r (![0,1,2] c)) = 0 :=
    eval3_row_zero _ (fun j => tr_low u _ (by fin_cases j <;> decide))
  have hb : eval3 (fun r c => (Fin.cons (α := fun _ => Fin 8 → ℚ) (tr u) v) r (![3,4,5] c)) = 0 :=
    eval3_row_zero _ (fun j => tr_low u _ (by fin_cases j <;> decide))
  rw [congrFun (congrFun tr_eq _) i]
  simp only [tfun, ha, hb, zero_mul, add_zero, Pi.zero_apply]

private theorem ternaryExample :
    ∃ (f : (Fin 8 → ℚ) [⋀^Fin 3]→ₗ[ℚ] (Fin 8 → ℚ))
      (w : (Fin 8 → ℚ) [⋀^Fin 2]→ₗ[ℚ] ℚ)
      (dw : (Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ),
      (∀ y, dw y = cochainDiffEval f w y) ∧ (∀ z, jacobiCyc f z = 0) ∧
      (∀ z, jacobiSh f z = 0) ∧ ∃ x, cochainDiffEval f dw x ≠ 0 := by
  refine ⟨tr, om, diffMap tr om, diffMap_apply tr om, ?_, ?_,
    e ∘ Fin.castLE (by decide : 6 ≤ 8), ?_⟩
  · intro z
    unfold jacobiCyc
    exact Finset.sum_eq_zero (fun r _ => tr_nested _ _)
  · intro z
    unfold jacobiSh
    apply Finset.sum_eq_zero
    intro r _
    rw [tr_nested, smul_zero]
  · unfold cochainDiffEval
    convert ternaryCalc using 2
    rw [diffMap_apply]
    rfl

end
end OMA.Mo335630

theorem OMA.solution : type_of% @OMA.S_mo_335630.main := by
  open OMA.Mo335630 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R L _ _ _ m k f
    exact ⟨diffMap f, diffMap_apply f⟩
  · intro R L _ _ _ n f x
    exact cyclicAlt f x
  · intro R L _ _ _ n k he f w dw hd hj x
    exact diffSquare he f w dw hd hj x
  · intro L _ _ n k he f w dw hd hj x
    exact diffSquare he f w dw hd (ratJacobi f hj) x
  · intro R L _ _ _ f
    exact binary f
  · exact quarticExample
  · exact ternaryExample
