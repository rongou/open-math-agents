import OMAStatements.S_mo_254665

-- Crux. On Fin 81 put x ≡ᵢ y if x.val / (3 ^ (i.val + 1)) =
-- y.val / (3 ^ (i.val + 1)), for each i : Fin 3. For every subgroup K of
-- the alternating group on Fin 81 containing the simultaneous stabilizer
-- of these three equivalence relations, each g in the alternating group
-- belongs to K if and only if, for every i : Fin 3 such that K preserves
-- ≡ᵢ, the permutation g preserves ≡ᵢ.
-- Lucchini, Moscatiello, Palcoux and Spiga, arXiv:1911.04516, section 8.

namespace MO254665

open Equiv Equiv.Perm OMA.S_mo_254665
open scoped Nat Pointwise

private abbrev Points (n : ℕ) := Fin (3 ^ n)

private def bRel (n k : ℕ) (x y : Points n) : Prop :=
  x.val / 3 ^ k = y.val / 3 ^ k

private abbrev pres (n k : ℕ) (g : Perm (Points n)) : Prop :=
  ∀ x y, bRel n k (g x) (g y) ↔ bRel n k x y

private def sLev (n k : ℕ) : Subgroup (Perm (Points n)) where
  carrier := {g | pres n k g}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun ha hb x y => (ha _ _).trans (hb x y)
  inv_mem' := by
    intro a ha x y
    simpa using (ha (a⁻¹ x) (a⁻¹ y)).symm

private abbrev tree (n : ℕ) : Subgroup (Perm (Points n)) := ⨅ k : ℕ, sLev n k

private theorem bRel_trans {n k : ℕ} {x y z : Points n}
    (hxy : bRel n k x y) (hyz : bRel n k y z) : bRel n k x z :=
  hxy.trans hyz

private theorem bRel_mono {n i j : ℕ} (hij : i ≤ j) {x y : Points n}
    (h : bRel n i x y) : bRel n j x y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  unfold bRel at *
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

private theorem bRel_top {n : ℕ} (x y : Points n) : bRel n n x y := by
  unfold bRel
  rw [Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt]

private theorem bRel_zero {n : ℕ} (x y : Points n) : bRel n 0 x y ↔ x = y := by
  simp [bRel, Fin.ext_iff]

private theorem split_mul {n j : ℕ} (hj : j ≤ n) :
    3 ^ (n - j) * 3 ^ j = 3 ^ n := by rw [← pow_add, Nat.sub_add_cancel hj]

private def split {n j : ℕ} (hj : j ≤ n) : Points n ≃ Points (n - j) × Points j :=
  (finCongr (split_mul hj)).symm.trans finProdFinEquiv.symm

private theorem split_fst {n j : ℕ} (hj : j ≤ n) (x : Points n) :
    (split hj x).1.val = x.val / 3 ^ j := rfl

private theorem split_snd {n j : ℕ} (hj : j ≤ n) (x : Points n) :
    (split hj x).2.val = x.val % 3 ^ j := rfl

private theorem join_val {n j : ℕ} (hj : j ≤ n) (x : Points (n-j) × Points j) :
    ((split hj).symm x).val = x.2.val + 3 ^ j * x.1.val := rfl

private theorem split_eq {n j : ℕ} (hj : j ≤ n) (x y : Points n) :
    (split hj x).1 = (split hj y).1 ↔ bRel n j x y := by
  simp only [Fin.ext_iff, split_fst, bRel]

private theorem upperRel {n j : ℕ} (hj : j ≤ n) (k : ℕ) (x y : Points n) :
    bRel n (j+k) x y ↔ bRel (n-j) k (split hj x).1 (split hj y).1 := by
  simp only [bRel, split_fst, pow_add, Nat.div_div_eq_div_mul]

private theorem lowerRel {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ j) (x y : Points n) :
    bRel n k x y ↔ (split hj x).1 = (split hj y).1 ∧
      bRel j k (split hj x).2 (split hj y).2 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have div_add (a b : ℕ) : (a + 3 ^ j * b) / 3 ^ k = a / 3 ^ k + 3 ^ d * b := by
    rw [show 3 ^ j = 3 ^ d * 3 ^ k by rw [← pow_add, add_comm, ← hd], mul_comm (3 ^ d)
      (3 ^ k), mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
  have hx := join_val hj (split hj x)
  have hy := join_val hj (split hj y)
  rw [Equiv.symm_apply_apply] at hx hy
  constructor
  · intro h
    have hf := (split_eq hj x y).mpr (bRel_mono hk h)
    refine ⟨hf, ?_⟩
    unfold bRel at h ⊢
    rw [hx, hy, hf, div_add, div_add] at h
    exact Nat.add_right_cancel h
  · rintro ⟨hf, hs⟩
    unfold bRel at hs ⊢
    rw [hx, hy, hf, div_add, div_add, hs]

private def liftOuter {n j : ℕ} (hj : j ≤ n) : Perm (Points (n-j)) →* Perm (Points n) where
  toFun g := (split hj).symm.permCongr (g.prodCongr (Equiv.refl _))
  map_one' := by ext x; simp [Equiv.permCongr]
  map_mul' a b := by ext x; simp [Equiv.permCongr, Perm.mul_apply]; rfl

private theorem liftOuter_split {n j : ℕ} (hj : j ≤ n)
    (g : Perm (Points (n-j))) (x : Points n) :
    split hj (liftOuter hj g x) = (g (split hj x).1, (split hj x).2) := by
  simp [liftOuter, Equiv.permCongr]
  rfl

private theorem liftOuter_upper {n j : ℕ} (hj : j ≤ n)
    (g : Perm (Points (n-j))) (k : ℕ) :
    liftOuter hj g ∈ sLev n (j+k) ↔ g ∈ sLev (n-j) k := by
  change pres n (j+k) (liftOuter hj g) ↔ pres (n-j) k g
  simp only [pres, upperRel hj, liftOuter_split]
  exact ⟨fun h x y => by
    simpa using h ((split hj).symm (x, 0)) ((split hj).symm (y, 0)),
    fun h x y => h _ _⟩

private theorem liftOuter_lower {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ j)
    (g : Perm (Points (n-j))) : liftOuter hj g ∈ sLev n k := by
  intro x y
  simp only [lowerRel hj hk, liftOuter_split, Equiv.apply_eq_iff_eq]

private theorem liftOuter_tree {n j : ℕ} (hj : j ≤ n)
    {g : Perm (Points (n-j))} (hg : g ∈ tree (n-j)) : liftOuter hj g ∈ tree n := by
  apply Subgroup.mem_iInf.mpr
  intro k
  by_cases hk : k ≤ j
  · exact liftOuter_lower hj hk g
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ k by omega)
    exact (liftOuter_upper hj g d).mpr (Subgroup.mem_iInf.mp hg d)

private def inner {n j : ℕ} (hj : j ≤ n) (family : Points (n-j) → Perm (Points j)) :
    Perm (Points n) :=
  (split hj).symm.permCongr (Equiv.prodCongrRight family)

private theorem inner_split {n j : ℕ} (hj : j ≤ n)
    (f : Points (n-j) → Perm (Points j)) (x : Points n) :
    split hj (inner hj f x) = ((split hj x).1, f (split hj x).1 (split hj x).2) := by
  simp [inner, Equiv.permCongr]
  rfl

private theorem inner_mem_tree {n j : ℕ} (hj : j ≤ n)
    (f : Points (n-j) → Perm (Points j)) (hf : ∀ i, f i ∈ tree j) : inner hj f ∈ tree n := by
  apply Subgroup.mem_iInf.mpr
  intro k x y
  by_cases hk : k ≤ j
  · simp only [lowerRel hj hk, inner_split]
    by_cases he : (split hj x).1 = (split hj y).1
    · simp only [he, true_and]
      exact (Subgroup.mem_iInf.mp (hf _) k) _ _
    · simp [he]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ k by omega)
    simp only [upperRel hj, inner_split]

private def quotientPerm {n j : ℕ} (hj : j ≤ n) (g : sLev n j) :
    Perm (Points (n-j)) where
  toFun x := (split hj (g.val ((split hj).symm (x, 0)))).1
  invFun x := (split hj (g.val⁻¹ ((split hj).symm (x, 0)))).1
  left_inv := by
    intro x
    have heq : ∀ y z, (split hj (g.val⁻¹ y)).1 = (split hj (g.val⁻¹ z)).1 ↔
        (split hj y).1 = (split hj z).1 := by
      simp only [split_eq]
      exact ((g⁻¹ : sLev n j).prop : pres n j g.val⁻¹)
    let y := g.val ((split hj).symm (x, 0))
    have hh := (heq ((split hj).symm ((split hj y).1, 0)) y).mpr (by simp)
    simpa [y] using hh
  right_inv := by
    intro x
    have heq : ∀ y z, (split hj (g.val y)).1 = (split hj (g.val z)).1 ↔
        (split hj y).1 = (split hj z).1 := by
      simp only [split_eq]
      exact g.prop
    let y := g.val⁻¹ ((split hj).symm (x, 0))
    have hh := (heq ((split hj).symm ((split hj y).1, 0)) y).mpr (by simp)
    simpa [y] using hh

private theorem quotientPerm_apply {n j : ℕ} (hj : j ≤ n) (g : sLev n j) (x : Points n) :
    quotientPerm hj g (split hj x).1 = (split hj (g.val x)).1 := by
  apply (split_eq hj _ _).mpr
  apply (g.prop _ _).mpr
  exact (split_eq hj _ _).mp (by simp)

private theorem quotientPerm_upper {n j : ℕ} (hj : j ≤ n) (g : sLev n j) (k : ℕ) :
    quotientPerm hj g ∈ sLev (n-j) k ↔ g.val ∈ sLev n (j+k) := by
  change pres (n-j) k (quotientPerm hj g) ↔ pres n (j+k) g.val
  simp only [pres, upperRel hj, ← quotientPerm_apply hj g]
  exact ⟨fun h x y => h _ _, fun h x y => by
    simpa using h ((split hj).symm (x, 0)) ((split hj).symm (y, 0))⟩

private theorem treeSmall {n : ℕ} (hn : n ≤ 1) (g : Perm (Points n)) : g ∈ tree n := by
  apply Subgroup.mem_iInf.mpr
  intro k x y
  by_cases hk : k = 0
  · subst k
    simp only [bRel_zero, Equiv.apply_eq_iff_eq]
  · have hnk : n ≤ k := by omega
    exact iff_of_true (bRel_mono hnk (bRel_top (g x) (g y))) (bRel_mono hnk (bRel_top x y))

private theorem liftOuter_join {n j : ℕ} (hj : j ≤ n) (g : Perm (Points (n-j)))
    (a : Points (n-j)) (x : Points j) :
    liftOuter hj g ((split hj).symm (a,x)) = (split hj).symm (g a,x) := by
  apply (split hj).injective
  simp only [liftOuter_split, Equiv.apply_symm_apply]

private theorem inner_join {n j : ℕ} (hj : j ≤ n) (f : Points (n-j) → Perm (Points j))
    (a : Points (n-j)) (x : Points j) :
    inner hj f ((split hj).symm (a,x)) = (split hj).symm (a,f a x) := by
  apply (split hj).injective
  simp only [inner_split, Equiv.apply_symm_apply]

private theorem treeMoves (n : ℕ) (x y : Points n) :
    ∃ g ∈ tree n, g x = y := by
  induction n with
  | zero =>
    have hxy : x = y := Fin.eq_of_val_eq (by have hx : x.val < 1 := x.isLt; have hy : y.val < 1 := y.isLt; omega)
    exact ⟨1, one_mem _, hxy⟩
  | succ n ih =>
    have hj : n ≤ n+1 := by omega
    obtain ⟨g, hg, he⟩ := ih (split hj x).2 (split hj y).2
    let s := swap (split hj x).1 (split hj y).1
    refine ⟨inner hj (fun _ => g) * liftOuter hj s,
      mul_mem (inner_mem_tree hj _ (fun _ => hg)) (liftOuter_tree hj (treeSmall (by omega) s)), ?_⟩
    apply (split hj).injective
    simp [inner_split, liftOuter_split, Perm.mul_apply, s, he]

private theorem invariantRelation (n : ℕ) (R : Points n → Points n → Prop)
    (hR : Equivalence R)
    (hInvariant : ∀ g ∈ tree n, ∀ x y, R (g x) (g y) ↔ R x y) :
    ∃ k ≤ n, ∀ x y, R x y ↔ bRel n k x y := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun x y => ?_⟩
    have hxy : x = y := Fin.eq_of_val_eq (by have hx : x.val < 1 := x.isLt; have hy : y.val < 1 := y.isLt; omega)
    exact iff_of_true (hxy ▸ hR.refl x) (bRel_top _ _)
  | succ n ih =>
    have hj : n ≤ n+1 := by omega
    let J := (split hj).symm
    have outer (g : Perm (Points (n+1-n))) (a b : Points (n+1-n)) (x y : Points n) :
        R (J (g a,x)) (J (g b,y)) ↔ R (J (a,x)) (J (b,y)) := by
      simpa only [J, liftOuter_join] using
        hInvariant (liftOuter hj g) (liftOuter_tree hj (treeSmall (by omega) g)) (J (a,x)) (J (b,y))
    have inside (f : Points (n+1-n) → Perm (Points n)) (hf : ∀ i, f i ∈ tree n)
        (a b : Points (n+1-n)) (x y : Points n) :
        R (J (a,f a x)) (J (b,f b y)) ↔ R (J (a,x)) (J (b,y)) := by
      simpa only [J, inner_join] using
        hInvariant (inner hj f) (inner_mem_tree hj f hf) (J (a,x)) (J (b,y))
    by_cases cross : ∃ a b : Points (n+1-n), a ≠ b ∧ ∃ x y, R (J (a,x)) (J (b,y))
    · obtain ⟨a,b,hab,x,y,hxy⟩ := cross
      have across (x' y' : Points n) : R (J (a,x')) (J (b,y')) := by
        obtain ⟨gx,hgx,hx⟩ := treeMoves n x x'
        obtain ⟨gy,hgy,hy⟩ := treeMoves n y y'
        let f := fun i => if i = a then gx else gy
        have hf (i) : f i ∈ tree n := by
          by_cases h : i = a <;> simp [f, h, hgx, hgy]
        simpa [f, hab.symm, hx, hy] using (inside f hf a b x y).mpr hxy
      have anchor (c : Points (n+1-n)) (z : Points n) : R (J (a,x)) (J (c,z)) := by
        by_cases hc : c = a
        · subst c
          exact hR.trans (across x y) (hR.symm (across z y))
        · have := (outer (swap b c) a b x z).mpr (across x z)
          simpa [swap_apply_of_ne_of_ne hab (Ne.symm hc)] using this
      refine ⟨n+1, le_rfl, fun u v => iff_of_true ?_ (bRel_top u v)⟩
      have hh := hR.trans (hR.symm (anchor (split hj u).1 (split hj u).2))
        (anchor (split hj v).1 (split hj v).2)
      simpa [J] using hh
    · let c : Points (n+1-n) := 0
      let T : Points n → Points n → Prop := fun x y => R (J (c,x)) (J (c,y))
      have hT : Equivalence T := ⟨fun _ => hR.refl _, hR.symm, hR.trans⟩
      obtain ⟨k,hk,hkR⟩ := ih T hT (fun g hg x y => inside (fun _ => g) (fun _ => hg) c c x y)
      have localClass (a : Points (n+1-n)) (x y : Points n) :
          R (J (a,x)) (J (a,y)) ↔ bRel n k x y := by
        have h := outer (swap c a) c c x y
        simpa [T] using h.trans (hkR x y)
      refine ⟨k, by omega, fun u v => ?_⟩
      rw [lowerRel hj hk]
      by_cases he : (split hj u).1 = (split hj v).1
      · have h := localClass (split hj u).1 (split hj u).2 (split hj v).2
        have hu : J ((split hj u).1, (split hj u).2) = u := (split hj).symm_apply_apply u
        have hv : J ((split hj u).1, (split hj v).2) = v := by
          rw [he]
          exact (split hj).symm_apply_apply v
        rw [hu, hv] at h
        simpa only [he, true_and] using h
      · have h : ¬ R u v := by
          intro huv
          apply cross
          exact ⟨(split hj u).1, (split hj v).1, he, (split hj u).2, (split hj v).2,
            by simpa [J] using huv⟩
        simp [he, h]

private theorem swapWithin {n j : ℕ} {x y : Points n} (h : bRel n j x y) :
    swap x y ∈ sLev n j := by
  have hh (a : Points n) : bRel n j (swap x y a) a := by
    unfold bRel at *
    rw [swap_apply_def]
    split_ifs with h₁ h₂
    · rw [h₁]; exact h.symm
    · rw [h₂]; exact h
    · rfl
  intro a b
  have ha := hh a
  have hb := hh b
  unfold bRel at *
  rw [ha, hb]

private theorem swapRelation (n : ℕ) (K : Subgroup (Perm (Points n))) :
    Equivalence (fun x y => swap x y ∈ K) :=
  ⟨fun x => by rw [swap_self]; exact one_mem K,
   fun {x y} h => swap_comm x y ▸ h,
   fun {_ _ _} => SubmonoidClass.swap_mem_trans K⟩

private theorem swapInvariant {n : ℕ} {K : Subgroup (Perm (Points n))}
    {g : Perm (Points n)} (hg : g ∈ K) (x y : Points n) :
    swap (g x) (g y) ∈ K ↔ swap x y ∈ K := by
  have forward {f : Perm (Points n)} (hf : f ∈ K) {a b : Points n}
      (hab : swap a b ∈ K) : swap (f a) (f b) ∈ K := by
    rw [swap_apply_apply]
    exact mul_mem (mul_mem hf hab) (inv_mem hf)
  exact ⟨fun h => by simpa using forward (inv_mem hg) h, forward hg⟩

private theorem blockKernel {n j : ℕ} {K : Subgroup (Perm (Points n))}
    (hswap : ∀ x y, bRel n j x y → swap x y ∈ K)
    (f : Perm (Points n)) (hf : ∀ x, bRel n j (f x) x) : f ∈ K := by
  let S : Set (Perm (Points n)) := {s | s.IsSwap ∧ s ∈ K}
  have hS : ∀ s ∈ S, s.IsSwap := fun _ h => h.1
  have hle : Subgroup.closure S ≤ K := by
    rw [Subgroup.closure_le]
    exact fun _ h => h.2
  apply hle
  apply (mem_closure_isSwap hS).mpr
  refine ⟨Set.toFinite _, fun x => ?_⟩
  apply (swap_mem_closure_isSwap hS).mp
  by_cases he : f x = x
  · rw [he, swap_self]
    exact one_mem _
  · exact Subgroup.subset_closure ⟨⟨f x, x, he, rfl⟩, hswap _ _ (hf x)⟩

private theorem quotient_mem {n j : ℕ} (hj : j ≤ n) (K : Subgroup (Perm (Points n)))
    (hswap : ∀ x y, bRel n j x y → swap x y ∈ K) (f : sLev n j) :
    quotientPerm hj f ∈ K.comap (liftOuter hj) ↔ f.val ∈ K := by
  let q := quotientPerm hj f
  have h : (liftOuter hj q)⁻¹ * f.val ∈ K := by
    apply blockKernel hswap
    intro x
    apply (split_eq hj _ _).mp
    rw [Perm.mul_apply, ← map_inv, liftOuter_split]
    change q⁻¹ (split hj (f.val x)).1 = _
    rw [← quotientPerm_apply]
    exact q.symm_apply_apply _
  change liftOuter hj q ∈ K ↔ f.val ∈ K
  constructor
  · intro hq
    simpa [mul_assoc] using mul_mem hq h
  · intro hf
    have hg := mul_mem h (inv_mem hf)
    rw [mul_assoc, mul_inv_cancel, mul_one] at hg
    simpa only [inv_inv] using inv_mem hg

-- Form the equivalence relation generated by the transpositions of the overgroup.
-- Its blocks give a quotient of smaller depth, with the entire kernel present.
private theorem symOvergroupMem (n : ℕ) (K : Subgroup (Perm (Points n)))
    (hK : tree n ≤ K) (g : Perm (Points n))
    (hg : ∀ j : ℕ, K ≤ sLev n j → g ∈ sLev n j) : g ∈ K := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact hK (treeSmall (by omega) g)
    obtain ⟨j, hj, hR⟩ := invariantRelation n (fun x y => swap x y ∈ K)
      (swapRelation n K) (fun f hf x y => swapInvariant (hK hf) x y)
    have hpos : 0 < j := by
      by_contra! hz
      have hj0 : j = 0 := by omega
      subst j
      let x : Points n := ⟨0, by positivity⟩
      let y : Points n := ⟨1, Nat.one_lt_pow hn (by decide)⟩
      have hxy : bRel n 1 x y := by
        change (0 : ℕ) / 3 = 1 / 3
        decide
      have hs : swap x y ∈ tree n := by
        apply Subgroup.mem_iInf.mpr
        intro k
        by_cases hk : k = 0
        · subst k
          intro a b
          simp [bRel_zero]
        · exact swapWithin (bRel_mono (by omega) hxy)
      have he := (bRel_zero x y).mp ((hR x y).mp (hK hs))
      exact Nat.zero_ne_one (congrArg Fin.val he)
    have hlevel : K ≤ sLev n j := by
      intro f hf x y
      exact (hR _ _).symm.trans ((swapInvariant hf x y).trans (hR x y))
    have hswap (x y : Points n) := (hR x y).mpr
    let L := K.comap (liftOuter hj)
    have hL : tree (n-j) ≤ L := fun _ hf => hK (liftOuter_tree hj hf)
    let f : sLev n j := ⟨g, hg j hlevel⟩
    apply (quotient_mem hj K hswap f).mp
    apply ih (n-j) (by omega) L hL (quotientPerm hj f)
    intro k hk
    apply (quotientPerm_upper hj f k).mpr
    apply hg
    intro u hu
    let v : sLev n j := ⟨u, hlevel hu⟩
    exact (quotientPerm_upper hj v k).mp (hk ((quotient_mem hj K hswap v).mpr hu))

private abbrev A := alternatingGroup (Fin 81)
private abbrev P := Perm (Fin 81)

private def sameBlock (i : Fin 3) (x y : Fin 81) : Prop :=
  x.val / 3 ^ (i.val + 1) = y.val / 3 ^ (i.val + 1)

private instance (i : Fin 3) (x y : Fin 81) : Decidable (sameBlock i x y) :=
  inferInstanceAs (Decidable (_ = _))

private def sLevel (i : Fin 3) : Subgroup P where
  carrier := {g | ∀ x y, sameBlock i (g x) (g y) ↔ sameBlock i x y}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun ha hb x y => (ha _ _).trans (hb x y)
  inv_mem' := by
    intro a ha x y
    simpa using (ha (a⁻¹ x) (a⁻¹ y)).symm

private abbrev level (i : Fin 3) : Subgroup A := (sLevel i).comap A.subtype
private abbrev bottomGroup : Subgroup A := ⨅ i, level i
private abbrev treeGroup : Subgroup P := ⨅ i, sLevel i

private theorem sLevel_eq (i : Fin 3) : sLevel i = sLev 4 (i.val + 1) := rfl

private theorem tree_le_treeGroup : tree 4 ≤ treeGroup := by
  apply le_iInf
  intro i
  rw [sLevel_eq]
  exact iInf_le _ _

private theorem symOvergroups (K : Subgroup P) (hK : treeGroup ≤ K) (g : P) :
    g ∈ K ↔ ∀ i : Fin 3, K ≤ sLevel i → g ∈ sLevel i := by
  refine ⟨fun hg _ hi => hi hg, fun hg => ?_⟩
  apply symOvergroupMem 4 K (tree_le_treeGroup.trans hK) g
  intro k hk
  by_cases h0 : k = 0
  · subst k
    intro x y
    simp [bRel_zero]
  by_cases h4 : 4 ≤ k
  · intro x y
    exact iff_of_true (bRel_mono h4 (bRel_top _ _)) (bRel_mono h4 (bRel_top _ _))
  let i : Fin 3 := ⟨k - 1, by omega⟩
  have he : i.val + 1 = k := by dsimp [i]; omega
  rw [← he, ← sLevel_eq i] at hk ⊢
  exact hg i hk

private theorem block_swap_mem (i : Fin 3) {x y : Fin 81} (h : sameBlock i x y) :
    swap x y ∈ sLevel i := by
  have hh (a : Fin 81) : sameBlock i (swap x y a) a := by
    unfold sameBlock at *
    rw [swap_apply_def]
    split_ifs with h₁ h₂
    · rw [h₁]; exact h.symm
    · rw [h₂]; exact h
    · rfl
  intro a b
  have ha := hh a
  have hb := hh b
  unfold sameBlock at *
  rw [ha, hb]

private theorem fine_swap_mem {x y : Fin 81} (h : sameBlock 0 x y) :
    swap x y ∈ treeGroup := by
  apply Subgroup.mem_iInf.mpr
  intro i
  apply block_swap_mem
  change x.val / 3 = y.val / 3 at h
  fin_cases i
  · exact h
  · change x.val / 9 = y.val / 9
    omega
  · change x.val / 27 = y.val / 27
    omega

private theorem otherPoint (x : Fin 81) :
    ∃ y : Fin 81, y ≠ x ∧ sameBlock 0 y x := by
  let a : Fin 81 := ⟨3 * (x.val / 3), by omega⟩
  let b : Fin 81 := ⟨3 * (x.val / 3) + 1, by omega⟩
  by_cases h : a = x
  · refine ⟨b, ?_, ?_⟩
    · rw [← h]
      intro he
      have := congrArg Fin.val he
      change 3 * (x.val / 3) + 1 = 3 * (x.val / 3) at this
      omega
    · change (3 * (x.val / 3) + 1) / 3 = x.val / 3
      omega
  · refine ⟨a, h, ?_⟩
    change (3 * (x.val / 3)) / 3 = x.val / 3
    omega

private theorem freshSwap (S : Finset (Fin 81)) (hS : S.card ≤ 5) :
    ∃ x y : Fin 81, x ≠ y ∧ sameBlock 0 x y ∧ x ∉ S ∧ y ∉ S := by
  let T := S.image (fun x => x.val / 3)
  have hT : T.card < (Finset.range 27).card := by
    rw [Finset.card_range]
    exact (Finset.card_image_le.trans hS).trans_lt (by decide)
  obtain ⟨n, hn, hnT⟩ := Finset.exists_mem_notMem_of_card_lt_card hT
  rw [Finset.mem_range] at hn
  let x : Fin 81 := ⟨3*n, by omega⟩
  let y : Fin 81 := ⟨3*n+1, by omega⟩
  have hx : x.val / 3 = n := by change (3 * n) / 3 = n; omega
  have hy : y.val / 3 = n := by change (3 * n + 1) / 3 = n; omega
  refine ⟨x, y, ?_, hx.trans hy.symm, ?_, ?_⟩
  · intro h
    have := congrArg Fin.val h
    change 3 * n = 3 * n + 1 at this
    omega
  · intro h
    exact hnT (Finset.mem_image.mpr ⟨x, h, hx⟩)
  · intro h
    exact hnT (Finset.mem_image.mpr ⟨y, h, hy⟩)

private abbrev t : P := swap 0 1

private theorem tTree : t ∈ treeGroup :=
  fine_swap_mem (show (0 : ℕ) / 3 = 1 / 3 by decide)

private theorem tSign : sign t = -1 := sign_swap (by decide : (0 : Fin 81) ≠ 1)

private theorem paired (K : Subgroup A) (hK : bottomGroup ≤ K)
    {a b c d : Fin 81} (hab : a ≠ b) (hcd : c ≠ d)
    (hab' : sameBlock 0 a b) (hcd' : sameBlock 0 c d) :
    swap a b * swap c d ∈ K.map A.subtype := by
  have hs := mul_mem_alternatingGroup_of_isSwap
    (show IsSwap (swap a b) from ⟨a, b, hab, rfl⟩) ⟨c, d, hcd, rfl⟩
  refine Subgroup.mem_map.mpr ⟨⟨_, hs⟩, hK (Subgroup.mem_iInf.mpr fun i => ?_), rfl⟩
  exact mul_mem (Subgroup.mem_iInf.mp (fine_swap_mem hab') i)
    (Subgroup.mem_iInf.mp (fine_swap_mem hcd') i)

private theorem t_conj_pair (K : Subgroup A) (hK : bottomGroup ≤ K)
    (g : P) (hg : g ∈ K.map A.subtype) :
    t * swap (g 0) (g 1) ∈ K.map A.subtype := by
  have h01 : (0 : Fin 81) ≠ 1 := by decide
  let b := g 0
  let c := g 1
  have hbc : b ≠ c := g.injective.ne h01
  by_cases hbc' : sameBlock 0 b c
  · exact paired K hK h01 hbc (show (0 : ℕ) / 3 = 1 / 3 by decide) hbc'
  obtain ⟨a, hab, hab'⟩ := otherPoint b
  have hac : a ≠ c := by
    rintro rfl
    exact hbc' hab'.symm
  let S : Finset (Fin 81) := {a,b,c}
  obtain ⟨d,e,hde,hde',hd,he⟩ := freshSwap S (Finset.card_le_three.trans (by decide))
  let U : Finset (Fin 81) := {g⁻¹ a, g⁻¹ b, g⁻¹ c, g⁻¹ d, g⁻¹ e}
  obtain ⟨f,j,hfj,hfj',hf,hj⟩ := freshSwap U Finset.card_le_five
  have hd' : d ≠ a ∧ d ≠ b ∧ d ≠ c := by simpa [S] using hd
  have he' : e ≠ a ∧ e ≠ b ∧ e ≠ c := by simpa [S] using he
  have move_ne {x y : Fin 81} (h : x ≠ g⁻¹ y) : y ≠ g x :=
    fun heq => h (g.injective (heq.symm.trans (by simp)))
  simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hf hj
  have hf' : a ≠ g f ∧ b ≠ g f ∧ c ≠ g f ∧ d ≠ g f ∧ e ≠ g f := ⟨move_ne hf.1, move_ne hf.2.1, move_ne hf.2.2.1,
    move_ne hf.2.2.2.1, move_ne hf.2.2.2.2⟩
  have hj' : a ≠ g j ∧ b ≠ g j ∧ c ≠ g j ∧ d ≠ g j ∧ e ≠ g j := ⟨move_ne hj.1, move_ne hj.2.1, move_ne hj.2.2.1,
    move_ne hj.2.2.2.1, move_ne hj.2.2.2.2⟩
  let sr := swap a b * swap d e
  let uv := swap b c * swap (g f) (g j)
  have hsr : sr ∈ K.map A.subtype := paired K hK hab hde hab' hde'
  have huv : uv ∈ K.map A.subtype := by
    have h := mul_mem (mul_mem hg
      (paired K hK h01 hfj (show (0 : ℕ) / 3 = 1 / 3 by decide) hfj')) (inv_mem hg)
    change MulAut.conj g (swap 0 1 * swap f j) ∈ K.map A.subtype at h
    rw [map_mul, MulAut.conj_apply, MulAut.conj_apply, ← swap_apply_apply,
      ← swap_apply_apply] at h
    exact h
  have huva : uv a = a := by
    simp [uv, swap_apply_of_ne_of_ne, hf'.1, hj'.1, hab, hac]
  have huvb : uv b = c := by
    simp [uv, swap_apply_of_ne_of_ne, hf'.2.1, hj'.2.1]
  have huvd : uv d = d := by
    simp [uv, swap_apply_of_ne_of_ne, hf'.2.2.2.1, hj'.2.2.2.1, hd'.2.1, hd'.2.2]
  have huve : uv e = e := by
    simp [uv, swap_apply_of_ne_of_ne, hf'.2.2.2.2, hj'.2.2.2.2, he'.2.1, he'.2.2]
  have hconj : uv * sr * uv⁻¹ = swap a c * swap d e := by
    change MulAut.conj uv (swap a b * swap d e) = _
    rw [map_mul, MulAut.conj_apply, MulAut.conj_apply, ← swap_apply_apply,
      ← swap_apply_apply, huva, huvb, huvd, huve]
  have hsc : swap a c * swap d e ∈ K.map A.subtype :=
    hconj ▸ mul_mem (mul_mem huv hsr) (inv_mem huv)
  have hsu : swap a b * swap b c ∈ K.map A.subtype := by
    have h := mul_mem hsc (inv_mem hsr)
    change (swap a c * swap d e) * (swap a b * swap d e)⁻¹ ∈ K.map A.subtype at h
    rw [mul_inv_rev, swap_inv, swap_inv, mul_assoc, swap_mul_self_mul] at h
    have hswap : swap a b * swap b c = swap a c * swap a b := by
      rw [mul_swap_eq_swap_mul, swap_apply_right, swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)]
    rw [hswap]
    exact h
  have ht := mul_mem
    (paired K hK h01 hab (show (0 : ℕ) / 3 = 1 / 3 by decide) hab') hsu
  simpa only [mul_assoc, swap_mul_self_mul] using ht

private theorem t_normalizes (K : Subgroup A) (hK : bottomGroup ≤ K) :
    t ∈ Subgroup.normalizer (K.map A.subtype : Set P) := by
  have main (g : P) (hg : g ∈ K.map A.subtype) :
      t * g * t⁻¹ ∈ K.map A.subtype := by
    have h := mul_mem (t_conj_pair K hK g hg) hg
    rw [swap_apply_apply, ← mul_assoc t, mul_assoc (t * (g * t)), inv_mul_cancel, mul_one] at h
    simpa only [mul_assoc, swap_inv, t] using h
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  constructor
  · exact main g
  · intro hg
    have h := main _ hg
    simpa [t, swap_inv, mul_assoc, swap_mul_self_mul] using h

private theorem overgroups (K : Subgroup A) (hK : bottomGroup ≤ K) (g : A) :
    g ∈ K ↔ ∀ i : Fin 3, K ≤ level i → g ∈ level i := by
  let L := K.map A.subtype
  let M := L ⊔ Subgroup.zpowers t
  have hM : treeGroup ≤ M := by
    intro x hx
    rcases Int.units_eq_one_or (sign x) with hx' | hx'
    · have hxa : x ∈ A := mem_alternatingGroup.mpr hx'
      apply le_sup_left (a := L) (b := Subgroup.zpowers t)
      exact Subgroup.mem_map.mpr ⟨⟨x,hxa⟩, hK (Subgroup.mem_iInf.mpr
        fun i => Subgroup.mem_iInf.mp hx i), rfl⟩
    · have hxt : x * t ∈ A := by
        rw [mem_alternatingGroup, map_mul, hx', tSign]
        decide
      have hxt' := mul_mem hx tTree
      have hL : x * t ∈ L := Subgroup.mem_map.mpr
        ⟨⟨_,hxt⟩, hK (Subgroup.mem_iInf.mpr fun i => Subgroup.mem_iInf.mp hxt' i), rfl⟩
      simpa [t] using Subgroup.mul_mem_sup hL (Subgroup.mem_zpowers t)
  have hnorm : Subgroup.zpowers t ≤ Subgroup.normalizer (L : Set P) := Subgroup.zpowers_le.mpr (t_normalizes K hK)
  have hMalt : g.val ∈ M ↔ g ∈ K := by
    constructor
    · intro hg
      change g.val ∈ (M : Set P) at hg
      rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _ hnorm] at hg
      obtain ⟨x, hx, y, hy, hxy⟩ := hg
      have hxs : sign x = 1 := by
        obtain ⟨u, _, rfl⟩ := Subgroup.mem_map.mp hx
        exact mem_alternatingGroup.mp u.prop
      have hys : sign y = 1 := by
        simpa [map_mul, hxs, mem_alternatingGroup.mp g.prop] using congrArg sign hxy
      have hy' : y = 1 ∨ y = t := by
        obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        have ht : t ^ (2 : ℤ) = 1 := by simpa [t, pow_two] using swap_mul_self (0 : Fin 81) 1
        have hz : t ^ z = t ^ (z % 2) := by
          exact zpow_eq_zpow_emod z ht
        have hcases : z % 2 = 0 ∨ z % 2 = 1 := by omega
        rcases hcases with h | h <;> simp [hz, h]
      rcases hy' with rfl | rfl
      · simp only [mul_one] at hxy
        rw [hxy] at hx
        exact (Subgroup.mem_map_iff_mem Subtype.val_injective).mp hx
      · rw [tSign] at hys
        exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) hys)
    · intro hg
      exact (show L ≤ M from le_sup_left) (Subgroup.mem_map_of_mem A.subtype hg)
  rw [← hMalt, symOvergroups M hM g.val]
  constructor
  · intro h i hi
    apply h i
    apply sup_le
    · exact (Subgroup.map_le_iff_le_comap).mpr hi
    · exact Subgroup.zpowers_le.mpr (Subgroup.mem_iInf.mp tTree i)
  · intro h i hi
    exact h i fun x hx => hi ((show L ≤ M from le_sup_left) (Subgroup.mem_map_of_mem A.subtype hx))


private def evenTriple (a b c : Fin 81) : A :=
  if hab : a ≠ b then
    if hac : a ≠ c then
      ⟨swap a b * swap a c,
        mul_mem_alternatingGroup_of_isSwap ⟨a, b, hab, rfl⟩ ⟨a, c, hac, rfl⟩⟩
    else 1
  else 1

private def witness (i : Fin 3) : A :=
  let d := 3 ^ i.val
  ((List.range d).map fun j => evenTriple
    (Fin.ofNat 81 j) (Fin.ofNat 81 (d+j)) (Fin.ofNat 81 (3*d+j))).prod

private def blockOrigin (i : Fin 3) (x : Fin 81) : Fin 81 :=
  ⟨x.val / (3 ^ (i.val+1)) * (3 ^ (i.val+1)), (Nat.div_mul_le_self _ _).trans_lt x.isLt⟩

private theorem sameBlock_origin (i : Fin 3) (x : Fin 81) : sameBlock i x (blockOrigin i x) := by
  unfold sameBlock blockOrigin
  simp [Nat.mul_div_cancel, show 0 < 3 ^ (i.val+1) by positivity]

private theorem preserves_of_origin (i : Fin 3) (g : Equiv.Perm (Fin 81))
    (h : ∀ x, sameBlock i (g x) (g (blockOrigin i x))) :
    ∀ x y, sameBlock i x y → sameBlock i (g x) (g y) := by
  intro x y hxy
  have heq : blockOrigin i x = blockOrigin i y :=
    Fin.ext (congrArg (fun z => z * 3 ^ (i.val+1)) hxy)
  exact (h x).trans (heq.symm ▸ (h y).symm)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem witnessChecks :
    (∀ (i j : Fin 3), j ≠ i → ∀ x : Fin 81,
      sameBlock j ((witness i).val x) ((witness i).val (blockOrigin j x)) ∧
      sameBlock j ((witness i).val⁻¹ x) ((witness i).val⁻¹ (blockOrigin j x))) ∧
    (∀ i : Fin 3,
      let y := Fin.ofNat 81 (2 * 3 ^ i.val)
      sameBlock i 0 y ∧ ¬ sameBlock i ((witness i).val 0) ((witness i).val y)) := by
  decide

private theorem distinctLevel (i : Fin 3) :
    ∃ g : A, (∀ j : Fin 3, j ≠ i → g ∈ level j) ∧ g ∉ level i := by
  refine ⟨witness i, ?_, ?_⟩
  · intro j hj x y
    constructor
    · intro h
      have := preserves_of_origin j (witness i).val⁻¹ (fun x => (witnessChecks.1 i j hj x).2) _ _ h
      simpa using this
    · exact preserves_of_origin j (witness i).val (fun x => (witnessChecks.1 i j hj x).1) x y
  · intro h
    exact (witnessChecks.2 i).2 ((h 0 _).2 (witnessChecks.2 i).1)

private def intervalMap (S : Set (Fin 3)) : Set.Icc bottomGroup (⊤ : Subgroup A) :=
  ⟨⨅ i : {i // i ∉ S}, level i.val,
    ⟨le_iInf (fun i => iInf_le level i.val), le_top⟩⟩

private theorem intervalMap_order (S T : Set (Fin 3)) :
    intervalMap S ≤ intervalMap T ↔ S ≤ T := by
  constructor
  · intro h i hi
    by_contra hit
    obtain ⟨g, hg, hgi⟩ := distinctLevel i
    have hmem : g ∈ (intervalMap S).val := by
      apply Subgroup.mem_iInf.mpr
      intro j
      apply hg
      exact fun he => j.prop (he.symm ▸ hi)
    exact hgi ((Subgroup.mem_iInf.mp (h hmem)) ⟨i, hit⟩)
  · intro h
    change (intervalMap S).val ≤ ⨅ i : {i // i ∉ T}, level i.val
    apply le_iInf
    intro i
    exact iInf_le (fun j : {j // j ∉ S} => level j.val) ⟨i.val, fun hs => i.prop (h hs)⟩

private theorem intervalMap_surj : Function.Surjective intervalMap := by
  classical
  intro K
  refine ⟨{i | ¬ K.val ≤ level i}, ?_⟩
  apply Subtype.ext
  ext g
  rw [overgroups K.val K.prop.1 g]
  change (g ∈ ⨅ i : {i // ¬ ¬ K.val ≤ level i}, level i.val) ↔ _
  rw [Subgroup.mem_iInf]
  exact ⟨fun h i hi => h ⟨i, not_not_intro hi⟩, fun h i => h i.val (not_not.mp i.prop)⟩

private noncomputable def intervalIso : Set.Icc bottomGroup (⊤ : Subgroup A) ≃o Set (Fin 3) :=
  ({ toEquiv := Equiv.ofBijective intervalMap ⟨fun _ _ h => le_antisymm
      ((intervalMap_order _ _).1 h.le) ((intervalMap_order _ _).1 h.ge), intervalMap_surj⟩
     map_rel_iff' := intervalMap_order _ _ } : Set (Fin 3) ≃o _).symm

private def ord : ℕ := Nat.factorial 81 / 2

private theorem exponentBound {p a e d z : ℕ} (hp : p.Prime) (hd : p.Coprime d)
    (h : ord * d = (p ^ a) ^ e * z) :
    (p ^ (a * e) ∣ Nat.factorial 81) ∧ a * e ≤ 81 / (p - 1) := by
  have hdiv : p ^ (a * e) ∣ ord := by
    apply (hd.pow_left (a * e)).dvd_of_dvd_mul_right
    rw [h, pow_mul]
    exact dvd_mul_right _ _
  have hf : p ^ (a * e) ∣ Nat.factorial 81 :=
    hdiv.trans (Nat.div_dvd_of_dvd (Nat.dvd_factorial (by decide) (by decide)))
  exact ⟨hf, ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hf).trans
    (Nat.factorization_factorial_le_div_pred hp _)⟩

private theorem coprimeNeighbors {p q : ℕ} (hp : p.Prime) (hq : p ∣ q) (hq' : 1 ≤ q) :
    p.Coprime (q - 1) ∧ p.Coprime (q + 1) := by
  have hn : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  constructor
  · apply hp.coprime_iff_not_dvd.mpr
    intro h
    apply hn
    have hsum := Nat.dvd_sub hq h
    rwa [Nat.sub_sub_self hq'] at hsum
  · exact hp.coprime_iff_not_dvd.mpr
      ((Nat.dvd_add_iff_right hq).not.mp hn)

private def admissible (p a e : ℕ) : Prop := a * e ≤ 81 / (p - 1)
private instance (p a e : ℕ) : Decidable (admissible p a e) :=
  inferInstanceAs (Decidable (_ ≤ _))

private def rankChecks (p a m : ℕ) : Prop :=
  let q := p ^ a
  let e := m * (m - 1) / 2
  let f := fun twisted => ∏ i ∈ Finset.Icc 2 m, degreeFactor q i twisted
  let b := fun n => ∏ i ∈ Finset.Icc 1 n, (q ^ (2 * i) - 1)
  (2 ≤ m → admissible p a e →
    (ord * Nat.gcd m (q - 1) ≠ q ^ e * f false ∧
     ord * Nat.gcd m (q + 1) ≠ q ^ e * f true)) ∧
  (2 ≤ m → admissible p a (m ^ 2) →
    ord * Nat.gcd 2 (q - 1) ≠ q ^ (m ^ 2) * b m) ∧
  (4 ≤ m → admissible p a (m * (m - 1)) →
    (ord * Nat.gcd 4 (q ^ m - 1) ≠ q ^ (m * (m - 1)) * (q ^ m - 1) * b (m - 1) ∧
     ord * Nat.gcd 4 (q ^ m + 1) ≠ q ^ (m * (m - 1)) * (q ^ m + 1) * b (m - 1)))

private def exceptionalChecks (p a : ℕ) : Prop :=
  let q := p ^ a
  (admissible p a 36 →
    (ord * Nat.gcd 3 (q - 1) ≠
      q ^ 36 * ∏ i ∈ ({2, 5, 6, 8, 9, 12} : Finset ℕ), degreeFactor q i false) ∧
    (ord * Nat.gcd 3 (q + 1) ≠
      q ^ 36 * ∏ i ∈ ({2, 5, 6, 8, 9, 12} : Finset ℕ), degreeFactor q i true)) ∧
  (admissible p a 63 → ord * Nat.gcd 2 (q - 1) ≠
    q ^ 63 * ∏ i ∈ ({2, 6, 8, 10, 12, 14, 18} : Finset ℕ), degreeFactor q i false) ∧
  (admissible p a 120 → ord ≠
    q ^ 120 * ∏ i ∈ ({2, 8, 12, 14, 18, 20, 24, 30} : Finset ℕ), degreeFactor q i false) ∧
  (admissible p a 24 → ord ≠ q ^ 24 * (q ^ 2 - 1) * (q ^ 6 - 1) * (q ^ 8 - 1) * (q ^ 12 - 1)) ∧
  (admissible p a 6 → ord ≠ q ^ 6 * (q ^ 2 - 1) * (q ^ 6 - 1)) ∧
  (admissible p a 12 → ord ≠ q ^ 12 * (q ^ 8 + q ^ 4 + 1) * (q ^ 6 - 1) * (q ^ 2 - 1)) ∧
  (admissible p a 2 → ord ≠ q ^ 2 * (q ^ 2 + 1) * (q - 1)) ∧
  (admissible p a 12 → ord ≠ q ^ 12 * (q ^ 6 + 1) * (q ^ 4 - 1) * (q ^ 3 + 1) * (q - 1)) ∧
  (admissible p a 3 → ord ≠ q ^ 3 * (q ^ 3 + 1) * (q - 1))

private instance (p a m : ℕ) : Decidable (rankChecks p a m) := by
  unfold rankChecks
  infer_instance

private instance (p a : ℕ) : Decidable (exceptionalChecks p a) := by
  unfold exceptionalChecks
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem finiteChecks :
    ∀ p : Fin 82, p.val.Prime → ∀ a : Fin (81 / (p.val - 1) + 1), 1 ≤ a.val →
      (∀ m : Fin 14, rankChecks p.val a.val m.val) ∧ exceptionalChecks p.val a.val := by
  decide

private theorem orderNotLie : ¬ isLieTypeOrder ord := by
  rintro (hTits | ⟨p, a, hp, ha, h⟩)
  · exact (by decide : ord ≠ 17971200) hTits
  let q := p ^ a
  have hpd (j : ℕ) (hj : 1 ≤ j) : p ∣ q ^ j := by
    rw [show q ^ j = p ^ (a * j) from (pow_mul _ _ _).symm]
    simpa only [pow_one] using Nat.pow_dvd_pow p (show 1 ≤ a * j from Nat.mul_pos (by omega) (by omega))
  have hq (j : ℕ) : 1 ≤ q ^ j := by
    change 0 < (p ^ a) ^ j
    exact pow_pos (pow_pos hp.pos _) _
  have hminus (m j : ℕ) (hj : 1 ≤ j) : p.Coprime (Nat.gcd m (q ^ j - 1)) :=
    (coprimeNeighbors hp (hpd j hj) (hq j)).1.of_dvd_right (Nat.gcd_dvd_right _ _)
  have hplus (m j : ℕ) (hj : 1 ≤ j) : p.Coprime (Nat.gcd m (q ^ j + 1)) :=
    (coprimeNeighbors hp (hpd j hj) (hq j)).2.of_dvd_right (Nat.gcd_dvd_right _ _)
  have checks {e d z : ℕ} (he : 1 ≤ e) (hd : p.Coprime d) (heq : ord * d = q ^ e * z) :
      (∀ m : Fin 14, rankChecks p a m.val) ∧ exceptionalChecks p a := by
    obtain ⟨hf, hbound⟩ := exponentBound hp hd heq
    have hpdvd : p ∣ p ^ (a * e) := by
      simpa only [pow_one] using Nat.pow_dvd_pow p
        (show 1 ≤ a * e from Nat.mul_pos (by omega) (by omega))
    have hp' : p ≤ 81 := hp.dvd_factorial.mp (hpdvd.trans hf)
    have ha' : a ≤ 81 / (p - 1) := (Nat.le_mul_of_pos_right a (by omega)).trans hbound
    let P : Fin 82 := ⟨p, by omega⟩
    exact finiteChecks P hp ⟨a, Nat.lt_succ_of_le ha'⟩ ha
  have bound {e d z : ℕ} (hd : p.Coprime d) (heq : ord * d = q ^ e * z) :
      admissible p a e :=
    (exponentBound hp hd heq).2
  have rankBound {m e : ℕ} (hm : 2 ≤ m) (he : m * (m - 1) / 2 ≤ e)
      (hbound : admissible p a e) : m < 14 := by
    have hb : e ≤ 81 :=
      (Nat.le_mul_of_pos_left e (by omega)).trans (hbound.trans (Nat.div_le_self _ _))
    by_contra! hlarge
    have hm' : 13 ≤ m - 1 := by omega
    have hm'' := Nat.mul_le_mul hlarge hm'
    omega
  rcases h with hA | hU | hB | hD | hD' | hE | hE' | hE7 | hE8 | hF | hG | h3D | hS | hR
  · obtain ⟨m, hm, _, h⟩ := hA
    have hd : p.Coprime (Nat.gcd m (q - 1)) := by simpa using hminus m 1 (by decide)
    have he : 1 ≤ m * (m - 1) / 2 := by
      have := Nat.mul_le_mul hm (show 1 ≤ m - 1 by omega)
      omega
    exact ((checks he hd h).1 ⟨m, rankBound hm le_rfl (bound hd h)⟩).1 hm (bound hd h) |>.1 h
  · obtain ⟨m, hm, _, h⟩ := hU
    have hm' : 2 ≤ m := by omega
    have hd : p.Coprime (Nat.gcd m (q + 1)) := by simpa using hplus m 1 (by decide)
    have he : 1 ≤ m * (m - 1) / 2 := by
      have := Nat.mul_le_mul hm' (show 1 ≤ m - 1 by omega)
      omega
    exact ((checks he hd h).1 ⟨m, rankBound hm' le_rfl (bound hd h)⟩).1 hm' (bound hd h) |>.2 h
  · obtain ⟨m, hm, _, h⟩ := hB
    have hd : p.Coprime (Nat.gcd 2 (q - 1)) := by simpa using hminus 2 1 (by decide)
    have he : 1 ≤ m ^ 2 := pow_pos (show 0 < m from by omega) 2
    have hl : m * (m - 1) / 2 ≤ m ^ 2 :=
      (Nat.div_le_self _ _).trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    let M : Fin 14 := ⟨m, rankBound hm hl (bound hd h)⟩
    apply ((checks he hd h).1 M).2.1 hm (bound hd h)
    simpa [M] using h
  · obtain ⟨m, hm, h⟩ := hD
    have hd := hminus 4 m (by omega)
    have he : 1 ≤ m * (m - 1) := Nat.mul_pos (by omega) (by omega)
    have h₀ := h
    rw [mul_assoc] at h
    let M : Fin 14 := ⟨m, rankBound (by omega) (Nat.div_le_self _ _) (bound hd h)⟩
    exact ((checks he hd h).1 M).2.2
      hm (bound hd h) |>.1 (by simpa [M] using h₀)
  · obtain ⟨m, hm, h⟩ := hD'
    have hd := hplus 4 m (by omega)
    have he : 1 ≤ m * (m - 1) := Nat.mul_pos (by omega) (by omega)
    have h₀ := h
    rw [mul_assoc] at h
    let M : Fin 14 := ⟨m, rankBound (by omega) (Nat.div_le_self _ _) (bound hd h)⟩
    exact ((checks he hd h).1 M).2.2
      hm (bound hd h) |>.2 (by simpa [M] using h₀)
  · have hd : p.Coprime (Nat.gcd 3 (q - 1)) := by simpa using hminus 3 1 (by decide)
    exact ((checks (show 1 ≤ 36 by decide) hd hE).2.1 (bound hd hE)).1 hE
  · have hd : p.Coprime (Nat.gcd 3 (q + 1)) := by simpa using hplus 3 1 (by decide)
    exact ((checks (show 1 ≤ 36 by decide) hd hE').2.1 (bound hd hE')).2 hE'
  · have hd : p.Coprime (Nat.gcd 2 (q - 1)) := by simpa using hminus 2 1 (by decide)
    exact (checks (show 1 ≤ 63 by decide) hd hE7).2.2.1 (bound hd hE7) hE7
  · have h' : ord * 1 = _ := (mul_one _).trans hE8
    exact (checks (show 1 ≤ 120 by decide) (Nat.coprime_one_right _) h').2.2.2.1
      (bound (Nat.coprime_one_right _) h') hE8
  · have h' : ord * 1 = _ := (mul_one _).trans hF
    simp only [mul_assoc] at h'
    exact (checks (show 1 ≤ 24 by decide) (Nat.coprime_one_right _) h').2.2.2.2.1
      (bound (Nat.coprime_one_right _) h') hF
  · have h' : ord * 1 = _ := (mul_one _).trans hG.2
    simp only [mul_assoc] at h'
    exact (checks (show 1 ≤ 6 by decide) (Nat.coprime_one_right _) h').2.2.2.2.2.1
      (bound (Nat.coprime_one_right _) h') hG.2
  · have h' : ord * 1 = _ := (mul_one _).trans h3D
    simp only [mul_assoc] at h'
    exact (checks (show 1 ≤ 12 by decide) (Nat.coprime_one_right _) h').2.2.2.2.2.2.1
      (bound (Nat.coprime_one_right _) h') h3D
  · obtain ⟨k, hk, hkq, h | h⟩ := hS
    · have h' : ord * 1 = _ := (mul_one _).trans h
      simp only [mul_assoc] at h'
      exact (checks (show 1 ≤ 2 by decide) (Nat.coprime_one_right _) h').2.2.2.2.2.2.2.1
        (bound (Nat.coprime_one_right _) h') h
    · have h' : ord * 1 = _ := (mul_one _).trans h
      simp only [mul_assoc] at h'
      exact (checks (show 1 ≤ 12 by decide) (Nat.coprime_one_right _) h').2.2.2.2.2.2.2.2.1
        (bound (Nat.coprime_one_right _) h') h
  · obtain ⟨k, hk, hkq, h⟩ := hR
    have h' : ord * 1 = _ := (mul_one _).trans h
    simp only [mul_assoc] at h'
    exact (checks (show 1 ≤ 3 by decide) (Nat.coprime_one_right _) h').2.2.2.2.2.2.2.2.2
      (bound (Nat.coprime_one_right _) h') h


private def liftInterval {G : Type*} [Group G] (e : A ≃* G) :
    Set.Icc bottomGroup (⊤ : Subgroup A) ≃o
      Set.Icc (e.mapSubgroup bottomGroup) (⊤ : Subgroup G) where
  toFun K := ⟨e.mapSubgroup K.val, e.mapSubgroup.monotone K.prop.1, le_top⟩
  invFun K := ⟨e.mapSubgroup.symm K.val, by
    calc
      bottomGroup = e.mapSubgroup.symm (e.mapSubgroup bottomGroup) :=
        (e.mapSubgroup.symm_apply_apply bottomGroup).symm
      _ ≤ e.mapSubgroup.symm K.val := e.mapSubgroup.symm.monotone K.prop.1, le_top⟩
  left_inv K := Subtype.ext (e.mapSubgroup.symm_apply_apply K.val)
  right_inv K := Subtype.ext (e.mapSubgroup.apply_symm_apply K.val)
  map_rel_iff' := e.mapSubgroup.le_iff_le

end MO254665

open MO254665 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254665.main) := by
  intro h
  let G := ULift A
  let e : A ≃* G := MulEquiv.ulift.symm
  letI : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  letI : IsSimpleGroup G := e.symm.isSimpleGroup
  have hc : Nat.card G = Nat.factorial 81 / 2 := by
    rw [← Nat.card_congr e.toEquiv, nat_card_alternatingGroup]
    simp
  apply orderNotLie
  change OMA.S_mo_254665.isLieTypeOrder (Nat.factorial 81 / 2)
  rw [← hc]
  exact h G (e.mapSubgroup bottomGroup) 3 (by decide) ⟨(liftInterval e).symm.trans intervalIso⟩
