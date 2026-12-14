import OMAStatements.S_mo_173313
import Mathlib
-- Credit: @pankajarm

namespace OMA.X185W5B

open OMA.S_mo_173313

section P1

variable {R : GradedPointedRing} {n : Nat}
  {dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m)}

def mkW (dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m)) {d : Nat}
    (i : Fin n) (x : R.Level d) : WedgeElem n (R.Level d) (R.pt d) :=
  match dec x with
  | isTrue _ => WedgeElem.base
  | isFalse h => WedgeElem.summand i x h

theorem mkW_pt {d : Nat} (i : Fin n) (x : R.Level d) (h : x = R.pt d) :
    mkW (n := n) dec i x = WedgeElem.base := by
  unfold mkW
  split
  · rfl
  · contradiction

theorem mkW_ne {d : Nat} (i : Fin n) (x : R.Level d) (h : x ≠ R.pt d) :
    mkW (n := n) dec i x = WedgeElem.summand i x h := by
  unfold mkW
  split
  · contradiction
  · rfl

theorem cast_pt {a b : Nat} (e : a = b) :
    cast (congrArg R.Level e) (R.pt a) = R.pt b := by
  subst e; rfl

theorem cast_eq_pt_iff {a b : Nat} (e : a = b) (y : R.Level a) :
    cast (congrArg R.Level e) y = R.pt b ↔ y = R.pt a := by
  subst e; rfl

theorem summand_congr {d : Nat} (i : Fin n) (x y : R.Level d) (hx : x ≠ R.pt d)
    (hy : y ≠ R.pt d) (h : x = y) :
    (WedgeElem.summand i x hx : WedgeElem n (R.Level d) (R.pt d)) = WedgeElem.summand i y hy := by
  subst h; rfl

theorem castW_summand {a b : Nat} (e : a = b) (i : Fin n) (s : R.Level a) (hs : s ≠ R.pt a) :
    cast (congrArg (fun d => WedgeElem n (R.Level d) (R.pt d)) e) (WedgeElem.summand i s hs) =
      WedgeElem.summand i (cast (congrArg R.Level e) s)
        (by rw [Ne, cast_eq_pt_iff e]; exact hs) := by
  subst e; rfl

theorem castW_base {a b : Nat} (e : a = b) :
    cast (congrArg (fun d => WedgeElem n (R.Level d) (R.pt d)) e) WedgeElem.base =
      (WedgeElem.base : WedgeElem n (R.Level b) (R.pt b)) := by
  subst e; rfl

def actF {k : Nat} (f : MonomialMat R n k) {l : Nat}
    (w : WedgeElem n (R.Level l) (R.pt l)) : WedgeElem n (R.Level (k + l)) (R.pt (k + l)) :=
  match w with
  | WedgeElem.base => WedgeElem.base
  | WedgeElem.summand i x _ =>
    match f i with
    | WedgeElem.base => WedgeElem.base
    | WedgeElem.summand i' s _ => mkW dec i' (R.mul s x)

theorem actF_base' {k : Nat} (f : MonomialMat R n k) {l : Nat} (i : Fin n) (x : R.Level l)
    (hx : x ≠ R.pt l) (hf : f i = WedgeElem.base) :
    actF (dec := dec) f (WedgeElem.summand i x hx) = WedgeElem.base := by
  simp only [actF]; rw [hf]

theorem actF_sum {k : Nat} (f : MonomialMat R n k) {l : Nat} (i : Fin n) (x : R.Level l)
    (hx : x ≠ R.pt l) (i' : Fin n) (s : R.Level k) (hs : s ≠ R.pt k)
    (hf : f i = WedgeElem.summand i' s hs) :
    actF (dec := dec) f (WedgeElem.summand i x hx) = mkW dec i' (R.mul s x) := by
  simp only [actF]; rw [hf]

def ofMon {k : Nat} (f : MonomialMat R n k) : FreeModEnd R n k dec where
  act := fun w => actF (dec := dec) f w
  map_base := rfl
  right_linear := by
    intro l m i x hx y hxy
    rcases hf : f i with _ | ⟨i', s, hs⟩
    · rw [actF_base' f i _ _ hf, actF_base' f i _ _ hf]
    · rw [actF_sum f i _ _ i' s hs hf, actF_sum f i _ _ i' s hs hf]
      by_cases hsx : R.mul s x = R.pt (k + l)
      · rw [mkW_pt _ _ hsx, mkW_pt]
        rw [← R.mul_assoc, hsx, R.mul_pt_left, cast_pt (Nat.add_assoc k l m)]
      · rw [mkW_ne _ _ hsx]
        dsimp only
        split
        · rename_i hp _
          exact mkW_pt _ _ (by rw [← R.mul_assoc]; exact hp)
        · rename_i hp _
          rw [mkW_ne _ _ (by rw [← R.mul_assoc]; exact hp)]
          exact summand_congr _ _ _ _ _ (R.mul_assoc s x y).symm

def toMon (h1 : R.unit ≠ R.pt 0) {k : Nat} (φ : FreeModEnd R n k dec) : MonomialMat R n k :=
  fun j => φ.act (l := 0) (WedgeElem.summand j R.unit h1)

theorem transport {k : Nat} (φ : FreeModEnd R n k dec) {a b : Nat} (e : a = b) (i : Fin n)
    (x : R.Level b) (hx : x ≠ R.pt b) (y : R.Level a) (hy : y ≠ R.pt a)
    (hxy : cast (congrArg R.Level e) y = x) :
    φ.act (WedgeElem.summand i x hx) =
      cast (congrArg (fun d => WedgeElem n (R.Level d) (R.pt d)) (congrArg (k + ·) e))
        (φ.act (WedgeElem.summand i y hy)) := by
  subst e; subst hxy; rfl

theorem determined (h1 : R.unit ≠ R.pt 0) {k : Nat} (φ : FreeModEnd R n k dec) {l : Nat}
    (i : Fin n) (x : R.Level l) (hx : x ≠ R.pt l) :
    φ.act (WedgeElem.summand i x hx) = actF (dec := dec) (toMon h1 φ) (WedgeElem.summand i x hx) := by
  have hu := R.unit_mul x
  have hux : R.mul R.unit x ≠ R.pt (0 + l) := by
    intro h; apply hx; rw [← hu, h, cast_pt (Nat.zero_add l)]
  rw [transport φ (Nat.zero_add l) i x hx _ hux hu, φ.right_linear i R.unit h1 x hux]
  rcases hw : φ.act (WedgeElem.summand i R.unit h1) with _ | ⟨i', s, hs⟩
  · rw [actF_base' _ i _ _ hw, castW_base (congrArg (k + ·) (Nat.zero_add l))]
  · rw [actF_sum _ i _ _ i' s hs hw]
    dsimp only
    split
    · rename_i h _
      rw [castW_base (congrArg (k + ·) (Nat.zero_add l)), mkW_pt]
      exact (cast_eq_pt_iff (Nat.add_assoc k 0 l) _).1 h
    · rename_i h _
      rw [castW_summand (congrArg (k + ·) (Nat.zero_add l))]
      have h' : R.mul s x ≠ R.pt (k + l) := by
        intro h''; apply h; exact (cast_eq_pt_iff (Nat.add_assoc k 0 l) _).2 h''
      rw [mkW_ne _ _ h']
      apply summand_congr
      rw [cast_cast]
      rfl

theorem fme_ext {k : Nat} (φ ψ : FreeModEnd R n k dec)
    (h : ∀ {l : Nat} (w : WedgeElem n (R.Level l) (R.pt l)), φ.act w = ψ.act w) : φ = ψ := by
  cases φ with
  | mk a1 b1 c1 =>
    cases ψ with
    | mk a2 b2 c2 =>
      obtain rfl : @a1 = @a2 := by
        funext l w
        exact h w
      rfl

theorem part1 : ∀ (R : GradedPointedRing) (n : Nat)
        (dec : ∀ {m : Nat} (x : R.Level m), Decidable (x = R.pt m))
        (h1 : R.unit ≠ R.pt 0),
      ∃ (toMon : ∀ {k : Nat}, FreeModEnd R n k dec → MonomialMat R n k)
        (ofMon : ∀ {k : Nat}, MonomialMat R n k → FreeModEnd R n k dec),
        (∀ {k : Nat} (φ : FreeModEnd R n k dec), ofMon (toMon φ) = φ) ∧
        (∀ {k : Nat} (f : MonomialMat R n k), toMon (ofMon f) = f) ∧
        (∀ {k l : Nat} (φ : FreeModEnd R n k dec) (ψ : FreeModEnd R n l dec),
          freeModEndComp φ ψ h1 = monomialMul R n dec (toMon φ) (toMon ψ)) ∧
        (∀ j : Fin n, (ofMon (monomialOne R n h1)).act (WedgeElem.summand j R.unit h1) =
          WedgeElem.summand j (R.mul R.unit R.unit) (by rw [R.mul_unit]; exact h1)) := by
  intro R n dec h1
  refine ⟨@fun k φ => toMon h1 φ, @fun k f => ofMon f, ?_, ?_, ?_, ?_⟩
  · intro k φ
    apply fme_ext
    intro l w
    cases w with
    | base => exact φ.map_base.symm
    | summand i x hx => exact (determined h1 φ i x hx).symm
  · intro k f
    funext j
    show actF (dec := dec) f (WedgeElem.summand j R.unit h1) = f j
    rcases hf : f j with _ | ⟨i', s, hs⟩
    · exact actF_base' f j _ _ hf
    · rw [actF_sum f j _ _ i' s hs hf, mkW_ne _ _ (by rw [R.mul_unit]; exact hs)]
      exact summand_congr _ _ _ _ _ (R.mul_unit s)
  · intro k l φ ψ
    funext j
    show φ.act (ψ.act (WedgeElem.summand j R.unit h1)) =
      monomialMul R n dec (toMon h1 φ) (toMon h1 ψ) j
    have hψ' : toMon h1 ψ j = ψ.act (WedgeElem.summand j R.unit h1) := rfl
    rcases hψ : ψ.act (WedgeElem.summand j R.unit h1) with _ | ⟨i, r, hr⟩
    · rw [φ.map_base]
      unfold monomialMul
      rw [hψ', hψ]
    · rw [determined h1 φ i r hr]
      unfold monomialMul
      rw [hψ', hψ]
      dsimp only
      rcases hφ : toMon h1 φ i with _ | ⟨i', s, hs⟩
      · rw [actF_base' _ i _ _ hφ]
      · rw [actF_sum _ i _ _ i' s hs hφ]
        dsimp only
        split
        · rename_i hp _
          exact mkW_pt _ _ hp
        · rename_i hp _
          exact mkW_ne _ _ hp
  · intro j
    show actF (dec := dec) (monomialOne R n h1) (WedgeElem.summand j R.unit h1) = _
    rw [actF_sum _ j _ _ j R.unit h1 rfl, mkW_ne]

end P1

theorem part2 : ∀ (R : GradedPointedRing) (n k : Nat),
      (∀ f g : MonomialMat R n k, wedgeToFullMat R n k f = wedgeToFullMat R n k g → f = g) ∧
      (2 ≤ n → (∃ r : R.Level k, r ≠ R.pt k) →
        ∃ A : FullMat R n k, ∀ f : MonomialMat R n k, wedgeToFullMat R n k f ≠ A) := by
  intro R n k
  refine ⟨?_, ?_⟩
  · intro f g h
    funext j
    have hj : ∀ i, wedgeToFullMat R n k f i j = wedgeToFullMat R n k g i j :=
      fun i => congrFun (congrFun h i) j
    simp only [wedgeToFullMat] at hj
    rcases hf : f j with _ | ⟨i, r, hr⟩ <;> rcases hg : g j with _ | ⟨i', r', hr'⟩
    · rfl
    · have := hj i'
      rw [hf, hg] at this
      simp at this
      exact absurd this.symm hr'
    · have := hj i
      rw [hf, hg] at this
      simp at this
      exact absurd this hr
    · have := hj i
      rw [hf, hg] at this
      by_cases hii : i = i'
      · subst hii
        simp at this
        subst this
        rfl
      · simp [hii] at this
        exact absurd this hr
  · intro hn ⟨r, hr⟩
    refine ⟨fun _ _ => r, fun f hf => ?_⟩
    have h0 := congrFun (congrFun hf ⟨0, by omega⟩) ⟨0, by omega⟩
    have h1 := congrFun (congrFun hf ⟨1, by omega⟩) ⟨0, by omega⟩
    simp only [wedgeToFullMat] at h0 h1
    rcases hfj : f ⟨0, by omega⟩ with _ | ⟨i, r', hr'⟩
    · rw [hfj] at h0
      exact hr h0.symm
    · rw [hfj] at h0 h1
      by_cases hi : (⟨0, by omega⟩ : Fin n) = i
      · have : (⟨1, by omega⟩ : Fin n) ≠ i := by
          intro h; rw [← hi] at h; simp [Fin.ext_iff] at h
        simp [this] at h1
        exact hr h1.symm
      · simp [hi] at h0
        exact hr h0.symm

theorem part3 : ∀ (M : EnrichedHomModel) (W P : M.Obj) (j : M.Hom W P),
      M.WeakEquiv j →
      (M.Cofibrant W → M.Fibrant W → M.Cofibrant P → M.Fibrant P →
        SpecZigZag M (M.MapSpec W W) (M.MapSpec P P)) ∧
      (∀ (Wf Pc : M.Obj) (j' : M.Hom Wf P) (l : M.Hom W Pc),
        M.Cofibrant W → M.Fibrant Wf → M.Cofibrant Pc → M.Fibrant P →
        M.WeakEquiv j' → M.WeakEquiv l →
        SpecZigZag M (M.MapSpec W Wf) (M.MapSpec Pc P)) := by
  intro M W P j hj
  refine ⟨fun cW fW cP fP => ?_, fun Wf Pc j' l cW fWf cPc fP hj' hl => ?_⟩
  · exact ⟨M.MapSpec W P, M.postMap j, M.preMap j, M.postMap_we j cW fW fP hj,
      M.preMap_we j cW cP fP hj⟩
  · exact ⟨M.MapSpec W P, M.postMap j', M.preMap l, M.postMap_we j' cW fWf fP hj',
      M.preMap_we l cW cPc fP hl⟩

theorem intSumAux_eq {n : Nat} (h : Fin n → Int) :
    ∀ (m : Nat) (hm : m ≤ n), intSumAux h m hm = ∑ j : Fin m, h (Fin.castLE hm j) := by
  intro m
  induction m with
  | zero => intro hm; rfl
  | succ m ih =>
    intro hm
    rw [Fin.sum_univ_castSucc, intSumAux, ih]
    rfl

theorem intSumAux_full {n : Nat} (h : Fin n → Int) :
    intSumAux h n (Nat.le_refl n) = ∑ j, h j := by
  rw [intSumAux_eq]
  rfl

def toMat {n : Nat} (T : IntVecEnd n) : Fin n → Fin n → Int :=
  fun i j => T.toFun (fun j' => if j = j' then 1 else 0) i

def ofMat {n : Nat} (A : Fin n → Fin n → Int) : IntVecEnd n where
  toFun := fun v i => ∑ j, A i j * v j
  map_add := by
    intro u v i
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul := by
    intro c u i
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

def tlin {n : Nat} (T : IntVecEnd n) : (Fin n → Int) →ₗ[ℤ] (Fin n → Int) where
  toFun := T.toFun
  map_add' := fun u v => funext (T.map_add u v)
  map_smul' := fun c u => funext (T.map_smul c u)

theorem repr {n : Nat} (T : IntVecEnd n) (v : Fin n → Int) (i : Fin n) :
    T.toFun v i = ∑ j, toMat T i j * v j := by
  have := LinearMap.pi_apply_eq_sum_univ (tlin T) v
  have h2 := congrFun this i
  change T.toFun v i = _ at h2
  rw [h2, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem ive_ext {n : Nat} (S T : IntVecEnd n) (h : S.toFun = T.toFun) : S = T := by
  cases S
  cases T
  simp only at h
  subst h
  rfl

theorem part4 : ∀ n : Nat,
      ∃ (toMat : IntVecEnd n → (Fin n → Fin n → Int))
        (ofMat : (Fin n → Fin n → Int) → IntVecEnd n),
        (∀ T : IntVecEnd n, ofMat (toMat T) = T) ∧
        (∀ A : Fin n → Fin n → Int, toMat (ofMat A) = A) ∧
        (∀ T₁ T₂ : IntVecEnd n,
          toMat
            { toFun := fun v => T₁.toFun (T₂.toFun v)
              map_add := fun u v i => by
                have h2 : T₂.toFun (fun j => u j + v j) =
                    (fun j => T₂.toFun u j + T₂.toFun v j) :=
                  funext (fun j => T₂.map_add u v j)
                rw [h2]; exact T₁.map_add (T₂.toFun u) (T₂.toFun v) i
              map_smul := fun c u i => by
                have h2 : T₂.toFun (fun j => c * u j) =
                    (fun j => c * T₂.toFun u j) :=
                  funext (fun j => T₂.map_smul c u j)
                rw [h2]; exact T₁.map_smul c (T₂.toFun u) i } =
          intMatMul (toMat T₁) (toMat T₂)) := by
  intro n
  refine ⟨toMat, ofMat, ?_, ?_, ?_⟩
  · intro T
    have : (ofMat (toMat T)).toFun = T.toFun := by
      funext v i
      rw [repr T v i]
      rfl
    exact ive_ext _ _ this
  · intro A
    funext i j
    show ∑ j', A i j' * (if j = j' then 1 else 0) = A i j
    simp
  · intro T₁ T₂
    funext i j
    show T₁.toFun (T₂.toFun (fun j' => if j = j' then 1 else 0)) i = _
    rw [repr T₁, intMatMul, intSumAux_full]
    rfl

theorem all173313 : type_of% @OMA.S_mo_173313.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.X185W5B

theorem OMA.solution : type_of% @OMA.S_mo_173313.main := OMA.X185W5B.all173313
