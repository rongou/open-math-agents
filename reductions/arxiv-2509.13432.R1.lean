import OMAStatements.S_arxiv_2509_13432

open scoped BigOperators

namespace OMA.R_arxiv_2509_13432_R1

open OMA.S_arxiv_2509_13432

private theorem positive_word {V : Type} [Fintype V] (F : Fin 2 → Equiv.Perm V)
    {p : Equiv.Perm V} (hp : p ∈ Subgroup.closure (Set.range F)) :
    ∃ w : List (Fin 2), (w.map F).prod = p := by
  classical
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hp
  · intro g hg
    obtain ⟨i,rfl⟩ := hg
    exact ⟨[i], by simp⟩
  · exact ⟨[], rfl⟩
  · intro g h _ _ hg hh
    obtain ⟨a,ha⟩ := hg
    obtain ⟨b,hb⟩ := hh
    exact ⟨a++b, by simp [ha,hb]⟩
  · intro g _ hg
    obtain ⟨a,ha⟩ := hg
    have hpow (j : ℕ) : ∃ b : List (Fin 2), (b.map F).prod = g^j := by
      induction j with
      | zero => exact ⟨[], by simp⟩
      | succ j hj =>
        obtain ⟨b,hb⟩ := hj
        exact ⟨b++a, by simp [hb,ha,pow_succ]⟩
    have hfinite : IsOfFinOrder g := isOfFinOrder_of_finite g
    have hInv : g^(orderOf g-1) = g⁻¹ := by
      have h := hfinite.unit.inv_val
      change g^(orderOf g-1)*g=1 at h
      exact eq_inv_of_mul_eq_one_left h
    simpa only [hInv] using hpow (orderOf g-1)

private theorem sharp_words {V : Type} [Fintype V] [DecidableEq V]
    (F : Fin 2 → Equiv.Perm V) (P : Finset (Equiv.Perm V))
    (h1 : 1 ∈ P) (hF : ∀ a, F a ∈ P)
    (h0F : ∀ a, F a ≠ 1) (hFi : Function.Injective F)
    (hP : ∀ g ∈ P, g ∈ Subgroup.closure (Set.range F))
    (hs : ∀ v u : V, ∃! g, g ∈ P ∧ g v = u) :
    ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
      ∀ v u : V, ∃! w, w ∈ W ∧ (w.foldr (fun i v' => F i v') v) = u := by
  classical
  let rep (p : Equiv.Perm V) : List (Fin 2) :=
    if p = 1 then [] else if h : ∃ i, F i = p then [Classical.choose h]
    else if h : p ∈ P then Classical.choose (positive_word F (hP p h)) else []
  have hrep {p} (hp : p ∈ P) : ((rep p).map F).prod = p := by
    unfold rep
    split
    · simp_all
    · split
      · rename_i h
        simpa using Classical.choose_spec h
      · exact Classical.choose_spec (positive_word F (hP p hp))
  have hnil : rep 1 = [] := by simp [rep]
  have hone (i) : rep (F i) = [i] := by
    simp only [rep, if_neg (h0F i)]
    let h : ∃ j, F j = F i := ⟨i,rfl⟩
    rw [dif_pos h,hFi (Classical.choose_spec h)]
  have eval (w : List (Fin 2)) (v : V) :
      (w.map F).prod v = w.foldr (fun i v' => F i v') v := by
    induction w with
    | nil => rfl
    | cons i w ih => simp [ih, Equiv.Perm.mul_apply]
  refine ⟨P.image rep, Finset.mem_image.mpr ⟨1,h1,hnil⟩,
    fun i => Finset.mem_image.mpr ⟨F i,hF i,hone i⟩, ?_⟩
  intro v u
  obtain ⟨g,hg,hu⟩ := hs v u
  refine ⟨rep g,⟨Finset.mem_image.mpr ⟨g,hg.1,rfl⟩,by rw [← eval,hrep hg.1,hg.2]⟩,?_⟩
  intro w hw
  obtain ⟨g',hg',rfl⟩ := Finset.mem_image.mp hw.1
  exact congrArg rep (hu g' ⟨hg',by simpa only [← eval,hrep hg'] using hw.2⟩)

private theorem canonical {m k : ℕ} (hm : 2 ≤ m)
    [NeZero m] [NeZero k] {N : ℕ}
    (e : Fin N ≃ ZMod m × (ZMod k → ZMod 2))
    (edge : Fin N → Fin N → Prop)
    (he : ∀ v u, edge v u ↔
      (e u).1 = (e v).1 + 1 ∧
        ∀ i : ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) :
    ∃ F : Fin 2 → Equiv.Perm (Fin N),
      (∀ v i, edge v (F i v)) ∧
      (∀ v u, edge v u → ∃! i, F i v = u) ∧
      ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
        ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u := by
  classical
  let V := ZMod m × (ZMod k → ZMod 2)
  let bit := ZMod.finEquiv 2
  let unit (j : ZMod k) : ZMod k → ZMod 2 := fun i => if i=j then 1 else 0
  let T (a : ZMod k → ZMod 2) : Equiv.Perm V :=
    { toFun := fun v => (v.1, fun i => v.2 i+a i)
      invFun := fun v => (v.1, fun i => v.2 i-a i)
      left_inv := by intro v; ext <;> simp
      right_inv := by intro v; ext <;> simp }
  let R : Equiv.Perm V :=
    { toFun := fun v => (v.1+1, fun i => v.2 (i+1))
      invFun := fun v => (v.1-1, fun i => v.2 (i-1))
      left_inv := by intro v; ext <;> simp
      right_inv := by intro v; ext <;> simp }
  let F : Fin 2 → Equiv.Perm V := fun j => T (fun i => if i=0 then bit j else 0)*R
  let C := Subgroup.closure (Set.range F)
  have hF (j : Fin 2) : F j ∈ C := Subgroup.subset_closure ⟨j,rfl⟩
  have hf0 : F 0 = R := by
    apply Equiv.ext
    intro v
    apply Prod.ext
    · rfl
    · funext i
      have hb : bit 0 = 0 := by decide
      simp [F,T,R,hb,Equiv.Perm.mul_apply]
  have hf1 : F 1 = T (unit 0)*R := by
    have hb : bit 1 = 1 := by decide
    simp [F,unit,hb]
  have hR : R ∈ C := hf0 ▸ hF 0
  have hT0 : T (unit 0) ∈ C := by
    have h := mul_mem (hF 1) (inv_mem hR)
    rwa [hf1,mul_assoc,mul_inv_cancel,mul_one] at h
  have hTsucc (j : ZMod k) : R⁻¹*T (unit j)*R = T (unit (j+1)) := by
    apply Equiv.ext
    intro v
    apply Prod.ext
    · change v.1+1-1 = v.1
      exact add_sub_cancel_right _ _
    · funext i
      change v.2 (i-1+1) + unit j (i-1) = v.2 i + unit (j+1) i
      have heq : i-1=j ↔ i=j+1 := sub_eq_iff_eq_add
      simp [unit,heq]
  have hTnat (j : ℕ) : T (unit (j:ZMod k)) ∈ C := by
    induction j with
    | zero => simpa using hT0
    | succ j ih =>
      rw [Nat.cast_succ, ← hTsucc]
      exact mul_mem (mul_mem (inv_mem hR) ih) hR
  have hTunit (j : ZMod k) : T (unit j) ∈ C := by
    simpa only [ZMod.natCast_zmod_val] using hTnat j.val
  have hTadd (a b : ZMod k → ZMod 2) : T (a+b) = T a * T b := by
    apply Equiv.ext
    intro v
    apply Prod.ext
    · rfl
    · funext i
      change v.2 i + (a i+b i) = v.2 i+b i + a i
      ring
  have hTzero : T 0 = 1 := by
    apply Equiv.ext
    intro v
    apply Prod.ext
    · rfl
    · funext i
      change v.2 i + 0 = v.2 i
      exact add_zero _
  have hTall (a : ZMod k → ZMod 2) : T a ∈ C := by
    have unit_mem (j : ZMod k) : T (fun i => if i=j then a j else 0) ∈ C := by
      have h : ∀ b : ZMod 2, b=0 ∨ b=1 := by decide
      rcases h (a j) with hj|hj
      · simp [hj]
        change T 0 ∈ C
        rw [hTzero]
        exact C.one_mem
      · simpa only [hj,unit] using hTunit j
    have hs (U : Finset (ZMod k)) : T (∑ j ∈ U, (fun i => if i=j then a j else 0)) ∈ C := by
      induction U using Finset.induction_on with
      | empty => simp [hTzero]
      | insert j U hj ih => rw [Finset.sum_insert hj,hTadd]; exact mul_mem (unit_mem j) ih
    have hsum : (∑ j : ZMod k, (fun i => if i=j then a j else 0)) = a := by
      funext i
      simp [Finset.sum_apply]
    simpa only [hsum] using hs Finset.univ
  have hRpow (j : ℕ) (v : V) :
      (R^j) v = (v.1+(j:ZMod m), fun i => v.2 (i+(j:ZMod k))) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,ih]
      change ((v.1+(j:ZMod m))+1,fun i => v.2 (i+1+(j:ZMod k))) =
        (v.1+((j+1:ℕ):ZMod m), fun i => v.2 (i+((j+1:ℕ):ZMod k)))
      congr 1
      · push_cast
        ring
      · funext i
        congr 1
        push_cast
        ring
  let p (j : ZMod m) (a : ZMod k → ZMod 2) : Equiv.Perm V := T a * R^j.val
  have hp (j : ZMod m) (a : ZMod k → ZMod 2) : p j a ∈ C := mul_mem (hTall a) (pow_mem hR _)
  have happ (j : ZMod m) (a : ZMod k → ZMod 2) (v : V) :
      (p j a) v = (v.1+j, fun i=>v.2 (i+(j.val:ZMod k))+a i) := by
    unfold p
    rw [Equiv.Perm.mul_apply,hRpow,ZMod.natCast_zmod_val]
    rfl
  let P : Finset (Equiv.Perm V) :=
    Finset.univ.image (fun j : ZMod m × (ZMod k → ZMod 2) => p j.1 j.2)
  have hpP (j : ZMod m) (a : ZMod k → ZMod 2) : p j a ∈ P :=
    Finset.mem_image.mpr ⟨(j,a),Finset.mem_univ _,rfl⟩
  have h0val : (0:ZMod m).val=0 := ZMod.val_zero
  have h1val : (1:ZMod m).val=1 := ZMod.val_one'' (by omega)
  have hp1 (i : Fin 2) : p 1 (fun j => if j=0 then bit i else 0) = F i := by simp [p,F,h1val]
  have hP1 : 1 ∈ P := by simpa [p,hTzero,h0val] using hpP 0 0
  have hPF (i : Fin 2) : F i ∈ P := hp1 i ▸ hpP 1 _
  have hFC (i : Fin 2) : F i ≠ 1 := by
    intro h
    have hz := congrArg (fun g : Equiv.Perm V => (g (0,0)).1) h
    have h01 : (1:ZMod m) = 0 := by simpa [F,T,R,Equiv.Perm.mul_apply] using hz
    have heq := congrArg ZMod.val h01
    omega
  have hFi : Function.Injective F := by
    intro i j h
    apply bit.injective
    have heq := congrArg (fun g : Equiv.Perm V => (g (0,0)).2 0) h
    simpa [F,T,R,Equiv.Perm.mul_apply] using heq
  have hPC (g : Equiv.Perm V) (hg : g∈P) : g∈C := by
    obtain ⟨⟨j,a⟩,_,rfl⟩ := Finset.mem_image.mp hg
    exact hp j a
  have hSharp (v u : V) : ∃! g, g ∈ P ∧ g v = u := by
    let j := u.1-v.1
    let a (i : ZMod k) := u.2 i-v.2 (i+(j.val:ZMod k))
    have happ' : p j a v = u := by
      rw [happ]
      apply Prod.ext
      · dsimp [j]; ring
      · funext i; dsimp [a]; ring
    refine ⟨p j a,⟨hpP j a,happ'⟩,?_⟩
    intro g hg
    obtain ⟨⟨j',a'⟩,_,rfl⟩ := Finset.mem_image.mp hg.1
    have hδ : j'=j := by
      have h := congrArg Prod.fst (hg.2.trans happ'.symm)
      simpa [happ] using h
    subst j'
    congr 1
    funext i
    have h := congrArg (fun v : V => v.2 i) (hg.2.trans happ'.symm)
    simpa [happ] using h
  obtain ⟨W,hW0,hWi,hW⟩ := sharp_words F P hP1 hPF hFC hFi hPC hSharp
  let F' (i) : Equiv.Perm (Fin N) := (e.trans (F i)).trans e.symm
  have hF' (i v) : e (F' i v) = F i (e v) := by simp [F']
  refine ⟨F',?_,?_,W,hW0,hWi,?_⟩
  · intro v i
    rw [he,hF']
    constructor
    · rfl
    · intro j hj
      simp [F,T,R,Equiv.Perm.mul_apply,hj]
  · intro v u huv
    obtain ⟨hφ,hbits⟩ := (he v u).mp huv
    let b := (e u).2 0-(e v).2 (0+1)
    let a := bit.symm b
    have hab : bit a = b := bit.apply_symm_apply b
    have hey : F a (e v) = e u := by
      apply Prod.ext
      · exact hφ.symm
      · funext i
        by_cases hi : i = 0
        · subst i
          change (e v).2 (0+1) + (if (0:ZMod k)=0 then bit a else 0) = (e u).2 0
          simp [hab,b]
        · change (e v).2 (i+1) + (if i=0 then bit a else 0) = (e u).2 i
          simpa [hi] using (hbits i hi).symm
    refine ⟨a, e.injective (by rw [hF',hey]),?_⟩
    intro a' ha'
    apply bit.injective
    have hh := congrArg (fun v : V => v.2 (0:ZMod k)) ((hF' a' v).symm.trans ((congrArg e ha').trans hey.symm))
    simpa [F,T,R,Equiv.Perm.mul_apply] using hh
  · intro v u
    have transport (w : List (Fin 2)) (a : Fin N) :
        e (endpoint F' w a) = w.foldr (fun i b => F i b) (e a) := by
      induction w with
      | nil => rfl
      | cons i w ih =>
        change e (F' i (endpoint F' w a)) = F i (w.foldr (fun j b => F j b) (e a))
        rw [hF',ih]
    obtain ⟨w,hw,hwuniq⟩ := hW (e v) (e u)
    refine ⟨w,⟨hw.1,e.injective (by rw [transport,hw.2])⟩,?_⟩
    intro w' hw'
    exact hwuniq w' ⟨hw'.1, (transport w' v).symm.trans (congrArg e hw'.2)⟩

/-- The remaining graphs whose adjacency is symmetric. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ edge : Fin n → Fin n → Prop,
    (∀ v, ¬ edge v v) →
    (∀ x y, Relation.ReflTransGen edge x y) →
    vertexTransitive edge →
    (∀ v, {u | edge v u}.ncard = 2) →
    (¬ ∃ (m k : ℕ), 2 ≤ m ∧ 0 < k ∧
      ∃ e : Fin n ≃ ZMod m × (ZMod k → ZMod 2),
        ∀ v u, edge v u ↔
          (e u).1 = (e v).1 + 1 ∧
            ∀ i : ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) →
    (∀ v u, edge v u → edge u v) →
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, edge v (F i v)) ∧
      (∀ v u, edge v u → ∃! i, F i v = u) ∧
      ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
        ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

/-- The remaining graphs that have an arc without its reverse. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ edge : Fin n → Fin n → Prop,
    (∀ v, ¬ edge v v) →
    (∀ x y, Relation.ReflTransGen edge x y) →
    vertexTransitive edge →
    (∀ v, {u | edge v u}.ncard = 2) →
    (¬ ∃ (m k : ℕ), 2 ≤ m ∧ 0 < k ∧
      ∃ e : Fin n ≃ ZMod m × (ZMod k → ZMod 2),
        ∀ v u, edge v u ↔
          (e u).1 = (e v).1 + 1 ∧
            ∀ i : ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) →
    (∃ v u, edge v u ∧ ¬ edge u v) →
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, edge v (F i v)) ∧
      (∀ v u, edge v u → ∃! i, F i v = u) ∧
      ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
        ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_13432.main := by
  intro h1 h2 n hn edge hloops hconn htrans hdegree
  by_cases hw : ∃ (m k : ℕ), 2 ≤ m ∧ 0 < k ∧
      ∃ e : Fin n ≃ ZMod m × (ZMod k → ZMod 2),
        ∀ v u, edge v u ↔
          (e u).1 = (e v).1 + 1 ∧
            ∀ i : ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)
  · obtain ⟨m,k,hm,hk,e,he⟩ := hw
    letI : NeZero m := ⟨by omega⟩
    letI : NeZero k := ⟨by omega⟩
    exact canonical hm e edge he
  · by_cases h : ∀ v u, edge v u → edge u v
    · exact h1 n hn edge hloops hconn htrans hdegree hw h
    · push Not at h
      exact h2 n hn edge hloops hconn htrans hdegree hw h

end OMA.R_arxiv_2509_13432_R1
