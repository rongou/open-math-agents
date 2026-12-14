import OMAReductions.R_mo_363834_R1_H2_R1

-- Step mo-363834.R1.H2.R1.H1
-- Credit: @lastguru-net

/-!
Lift a circular ordering with distinct neighboring sums through a projection
which is injective off one fiber. For a doubleton, split the two vertices
by one neighbor and choose their order to avoid a single forbidden color.
For larger fibers cut their own circular order at the only possible conflict.
If the image group is cyclic, we construct the quotient order as well.

The cyclic-group component below is our earlier proof for mo-363834.R1.H1.
Source: https://github.com/lefttosolve2/open-math-agents/pull/269170
The new projection argument does not depend on that PR being merged.
-/

namespace SunFiber

variable {G Q : Type} [AddCommGroup G] [AddCommGroup Q]

theorem lift [DecidableEq Q] (π : G →+ Q) (A : Finset G)
    (hi : Set.InjOn π ↑A)
    (h : ∃ f : Fin (A.image π).card ≃ (A.image π),
      Function.Injective (fun i => (f i : Q) + (f (finRotate _ i) : Q))) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  obtain ⟨f,hf⟩ := h
  let a : A → A.image π := fun u => ⟨π u, Finset.mem_image_of_mem π u.property⟩
  have ha : Function.Injective a := fun x y he =>
    Subtype.ext (hi x.property y.property (congrArg Subtype.val he))
  have size := Finset.card_image_of_injOn hi
  let E := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ha, by rw [Fintype.card_coe,Fintype.card_coe,size]⟩)
  have he (z : A.image π) : π (E.symm z) = (z : Q) :=
    congrArg Subtype.val (E.apply_symm_apply z)
  rw [← size]
  refine ⟨f.trans E.symm, ?_⟩
  intro i j h
  apply hf
  have hh := congrArg π h
  simp only [Equiv.trans_apply,map_add,he] at hh
  exact hh

end SunFiber

namespace SunFiber

private theorem duo_rot {n : ℕ} (hn : 1 < n) (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt hn]
  split <;> split <;> omega

private theorem duo_finish {G : Type} [AddCommGroup G] {A : Finset G} {n : ℕ}
    (f : Fin n ≃ A) (hf : Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))) :
    ∃ g : Fin A.card ≃ A, Function.Injective (fun i => (g i : G) + (g (finRotate _ i) : G)) := by
  have hn : n = A.card := by simpa using Fintype.card_congr f
  subst n
  exact ⟨f,hf⟩
set_option maxHeartbeats 800000 in

/-- Insert z between the first two external representatives. The
new edge at the first one can only project to the initial edge. -/
private theorem duo_insert {G Q : Type} [AddCommGroup G] [AddCommGroup Q]
    (π : G →+ Q) (A : Finset G) {k : ℕ} (hk : 2 ≤ k)
    (r : Fin (k+1) → G) (z : G) (q : Fin (k+1) → Q)
    (hi : Function.Injective q)
    (hs : Function.Injective (fun i => q i + q (finRotate _ i)))
    (hr : ∀ i, π (r i) = q i) (hp : π z = q 0) (hne : z ≠ r 0)
    (safe : ∀ i, z + r ⟨2,by omega⟩ ≠ r i + r (finRotate _ i))
    (hA : ∀ g, g ∈ A ↔ (∃ i, g = r i) ∨ g = z) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  let one : Fin (k+1) := ⟨1,by omega⟩
  let two : Fin (k+1) := ⟨2,by omega⟩
  have step : finRotate (k+1) 0 = one := by
    apply Fin.ext
    rw [duo_rot (by omega)]
    simp [one]
    omega
  have ri : Function.Injective r := by
    intro i j e
    apply hi
    rw [← hr,← hr,e]
  have rz (i : Fin (k+1)) : z ≠ r i := by
    intro h
    have h0 : i = 0 := hi (by rw [← hr,← h,hp])
    exact hne (h.trans (congrArg r h0))
  let old (i : Fin (k+1)) := r i + r (finRotate _ i)
  have oldinj : Function.Injective old := by
    intro i j e
    have hh := congrArg π e
    simp only [old,map_add,hr] at hh
    exact hs hh
  have safe1 (i : Fin (k+1)) : z + r one ≠ old i := by
    intro he
    have e := congrArg π he
    simp only [old,map_add,hr,hp,← step] at e
    have h : (0 : Fin (k+1)) = i := hs e
    subst i
    unfold old at he
    rw [step] at he
    exact hne (add_right_cancel he)
  have neq : z + r one ≠ z + r two := by
    intro he
    have e := congrArg Fin.val (ri (add_left_cancel he))
    exact absurd e (by simp [one,two])
  let b (i : Fin (k+2)) : Fin (k+1) :=
    ⟨if i.val < 2 then i.val else i.val-1, by split <;> omega⟩
  let v (i : Fin (k+2)) := if i.val = 2 then z else r (b i)
  have hv (i) : v i ∈ A := by
    apply (hA _).mpr
    unfold v
    split
    · exact .inr rfl
    · exact .inl ⟨_,rfl⟩
  let f (i : Fin (k+2)) : A := ⟨v i,hv i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j he
      have e : v i = v j := congrArg Subtype.val he
      apply Fin.ext
      unfold v at e
      split_ifs at e
      · omega
      · exact (rz _ e).elim
      · exact (rz _ e.symm).elim
      · have hb := congrArg Fin.val (ri e)
        simp only [b] at hb
        split_ifs at hb <;> omega
    · rintro ⟨g,hg⟩
      rcases (hA g).mp hg with ⟨i,rfl⟩|rfl
      · let j : Fin (k+2) := ⟨if i.val < 2 then i.val else i.val+1,by split <;> omega⟩
        have hne : j.val ≠ 2 := by simp only [j]; split <;> omega
        have hb : b j = i := by
          apply Fin.ext
          simp only [b,j]
          split_ifs <;> omega
        refine ⟨j,Subtype.ext ?_⟩
        change v j = r i
        rw [show v j = r (b j) from if_neg hne,hb]
      · refine ⟨⟨2,by omega⟩,Subtype.ext ?_⟩
        simp [f,v]
  let s (i : Fin (k+2)) := v i + v (finRotate _ i)
  have classify (i : Fin (k+2)) :
      (i.val = 1 ∧ s i = z+r one) ∨
      (i.val = 2 ∧ s i = z+r two) ∨
      (i.val ≠ 1 ∧ i.val ≠ 2 ∧ s i = old (b i)) := by
    have hn := duo_rot (show 1 < k+2 by omega) i
    by_cases h1 : i.val = 1
    · left
      have e : (finRotate _ i).val = 2 := by split at hn <;> omega
      have hb : b i = one := by apply Fin.ext; simp [b,one,h1]
      refine ⟨h1,?_⟩
      unfold s v
      rw [if_neg (by omega : i.val ≠ 2), if_pos e, hb,add_comm]
    by_cases h2 : i.val = 2
    · right; left
      have e : (finRotate _ i).val = 3 := by split at hn <;> omega
      have hb : b (finRotate _ i) = two := by apply Fin.ext; simp only [b,two,e]; rfl
      refine ⟨h2,?_⟩
      unfold s v
      rw [if_pos h2, if_neg (by omega : (finRotate _ i).val ≠ 2), hb]
    refine .inr (.inr ⟨h1,h2,?_⟩)
    have hne : (finRotate _ i).val ≠ 2 := by split at hn <;> omega
    have hb : b (finRotate _ i) = finRotate _ (b i) := by
      apply Fin.ext
      rw [duo_rot (by omega)]
      simp only [b,hn]
      split_ifs <;> omega
    simp only [s,v,old,if_neg h2,if_neg hne,hb]
  apply duo_finish (Equiv.ofBijective f hf)
  intro i j h
  change s i = s j at h
  apply Fin.ext
  rcases classify i with ⟨hi,ei⟩|⟨hi,ei⟩|⟨hi,hi',ei⟩ <;>
    rcases classify j with ⟨hj,ej⟩|⟨hj,ej⟩|⟨hj,hj',ej⟩ <;> rw [ei,ej] at h
  · omega
  · exact (neq h).elim
  · exact (safe1 _ h).elim
  · exact (neq h.symm).elim
  · omega
  · exact (safe _ h).elim
  · exact (safe1 _ h.symm).elim
  · exact (safe _ h.symm).elim
  · have hb := congrArg Fin.val (oldinj h)
    simp only [b] at hb
    split_ifs at hb <;> omega

/-- Lift a rainbow cycle with exactly one doubleton fiber. Choose one
representative for the old cycle and insert the other between the first
two singleton fibers. If both choices fail, their conflicting edge must
be the same by projection, forcing the two representatives to coincide. -/
theorem duo {G Q : Type} [AddCommGroup G] [AddCommGroup Q] (π : G →+ Q)
    (A : Finset G) {k : ℕ} (hk : 2 ≤ k) (a : Q) (x : Fin k → G) (y z : G)
    (q : Fin (k+1) → Q) (h0 : q 0 = a) (hq : ∀ i : Fin k, q i.succ = π (x i))
    (hi : Function.Injective q)
    (hs : Function.Injective (fun i => q i + q (finRotate _ i)))
    (hy : y ≠ z) (hz : π y = a) (hw : π z = a)
    (hA : ∀ g, g ∈ A ↔ (∃ i, g = x i) ∨ g = y ∨ g = z) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  let r (g : G) (i : Fin (k+1)) : G := Fin.cases g x i
  have hr {g : G} (hg : π g = a) (i : Fin (k+1)) : π (r g i) = q i := by
    cases i using Fin.cases with
    | zero => simp [r,hg,h0]
    | succ i => simp [r,hq]
  have same (i : Fin (k+1)) (h : i ≠ 0) : r y i = r z i := by
    cases i using Fin.cases with
    | zero => contradiction
    | succ i => rfl
  have mem (g t : G) : (∃ i, t = r g i) ↔ t = g ∨ ∃ i, t = x i := by
    constructor
    · rintro ⟨i,hi⟩
      cases i using Fin.cases with
      | zero => exact .inl hi
      | succ i => exact .inr ⟨i,hi⟩
    · rintro (e|⟨i,e⟩)
      · exact ⟨0,e⟩
      · exact ⟨i.succ,e⟩
  let two : Fin (k+1) := ⟨2,by omega⟩
  by_cases safe : ∀ i, z + r y two ≠ r y i + r y (finRotate _ i)
  · apply duo_insert π A hk (r y) z q hi hs (hr hz) (hw.trans h0.symm) hy.symm safe
    intro g
    rw [hA,mem]
    tauto
  apply duo_insert π A hk (r z) y q hi hs (hr hw) (hz.trans h0.symm) hy
  · intro j hj
    push Not at safe
    obtain ⟨i,he⟩ := safe
    have ep := congrArg π he
    have ep' := congrArg π hj
    simp only [map_add,hr hz,hw] at ep
    simp only [map_add,hr hw,hz] at ep'
    have eq : i = j := hs (ep.symm.trans ep')
    subst j
    have hn0 : i ≠ 0 := by
      intro ee
      rw [ee,h0] at ep
      have hh := hi (add_left_cancel ep)
      rw [ee,← hh] at he
      exact hy.symm (add_right_cancel he)
    have hn' : finRotate _ i ≠ 0 := by
      intro ee
      rw [ee,h0,add_comm (q i)] at ep
      have hh := hi (add_left_cancel ep)
      rw [ee,← hh,add_comm (r y two) (r y 0)] at he
      exact hy.symm (add_right_cancel he)
    rw [same i hn0,same _ hn',same two (by simp [two])] at he
    exact hy (add_right_cancel (hj.trans he.symm))
  · intro g
    rw [hA,mem]
    tauto

end SunFiber

namespace SunFiber

private theorem splice_rotate {n : ℕ} (hn : 1 < n) (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt hn]
  split <;> split <;> omega

private theorem splice_card {G : Type} [AddCommGroup G] {A : Finset G} {n : ℕ}
    (f : Fin n ≃ A) (hf : Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))) :
    ∃ g : Fin A.card ≃ A, Function.Injective (fun i => (g i : G) + (g (finRotate _ i) : G)) := by
  have hn : n = A.card := by simpa using Fintype.card_congr f
  subst n
  exact ⟨f,hf⟩

/-- Only one edge of the cycle of representatives can have its sum in
the doubled heavy coset. Thus at most one edge has to be cut. -/
private theorem splice_cut {G Q : Type} [AddCommGroup G] [AddCommGroup Q] (π : G →+ Q)
    {k m : ℕ} (hm : 3 ≤ m) (a : Q) (r : Fin (k+1) → G) (y : Fin m → G)
    (q : Fin (k+1) → Q) (hr : ∀ i, π (r i) = q i)
    (hs : Function.Injective (fun i => q i + q (finRotate _ i)))
    (hz : ∀ j, π (y j) = a) (ht : Function.Injective (fun j => y j + y (finRotate m j))) :
    ∃ c : Fin m, ∀ (u : Fin (k+1)) (j : Fin m),
      y j + y (finRotate _ j) = r u + r (finRotate _ u) → j = c := by
  by_cases h : ∃ (u : Fin (k+1)) (j : Fin m),
      y j + y (finRotate _ j) = r u + r (finRotate _ u)
  · obtain ⟨u,c,hc⟩ := h
    refine ⟨c,?_⟩
    intro v j he
    have hu := congrArg π hc
    have hv := congrArg π he
    simp only [map_add,hr,hz] at hu hv
    have heq : v = u := hs (hv.symm.trans hu)
    subst v
    exact ht (he.trans hc.symm)
  exact ⟨⟨0,by omega⟩,fun u j he => (h ⟨u,j,he⟩).elim⟩

/-- Replace a single vertex of the quotient cycle by a cycle in its
fiber, cutting the potentially conflicting edge. -/
theorem splice {G Q : Type} [AddCommGroup G] [AddCommGroup Q] (π : G →+ Q) (A : Finset G)
    {k m : ℕ} (hk : 2 ≤ k) (hm : 3 ≤ m) (a : Q) (x : Fin k → G) (y : Fin m → G)
    (q : Fin (k+1) → Q) (h0 : q 0 = a) (hq : ∀ i : Fin k, q i.succ = π (x i))
    (hi : Function.Injective q)
    (hs : Function.Injective (fun i => q i + q (finRotate _ i)))
    (hy : Function.Injective y) (hz : ∀ j, π (y j) = a)
    (ht : Function.Injective (fun j => y j + y (finRotate m j)))
    (hA : ∀ g, g ∈ A ↔ (∃ i, g = x i) ∨ ∃ j, g = y j) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  have : NeZero m := ⟨by omega⟩
  let r (i : Fin (k+1)) : G := Fin.cases (y 0) x i
  have hr (i : Fin (k+1)) : π (r i) = q i := by
    cases i using Fin.cases with
    | zero => simp [r,hz,h0]
    | succ i => simp [r,hq]
  obtain ⟨c,hc⟩ := splice_cut π hm a r y q hr hs hz ht
  let σ : Fin m → Fin m := fun j => c + finRotate _ j
  have hσ : Function.Injective σ := by
    intro i j he
    exact (finRotate m).injective (add_left_cancel he)
  have σrot (j : Fin m) : σ (finRotate _ j) = finRotate _ (σ j) := by
    simp [σ,finRotate_apply,add_assoc]
  have σcut (j : Fin m) (hj : j.val+1 < m) : σ j ≠ c := by
    intro he
    have eq : finRotate m j = 0 := add_left_cancel (show c + finRotate m j = c + 0 from
      he.trans (add_zero _).symm)
    have he' := congrArg Fin.val eq
    rw [splice_rotate (by omega),Fin.val_zero,if_neg (by omega)] at he'
    omega
  let b (i : Fin (m+k)) : Fin (k+1) := ⟨i.val+1-m,by omega⟩
  let v (i : Fin (m+k)) : G := if h : i.val < m then y (σ ⟨i.val,h⟩) else r (b i)
  have b0 (i : Fin (m+k)) : b i = 0 ↔ i.val < m := by
    rw [Fin.ext_iff]
    simp only [b,Fin.val_zero]
    omega
  have hv (i : Fin (m+k)) : π (v i) = q (b i) := by
    unfold v
    split
    · rename_i h
      rw [hz,(b0 i).mpr h,h0]
    · exact hr _
  have vm (i : Fin (m+k)) : v i ∈ A := by
    apply (hA _).mpr
    unfold v
    split
    · exact .inr ⟨_,rfl⟩
    · cases b i using Fin.cases with
      | zero => exact .inr ⟨0,rfl⟩
      | succ j => exact .inl ⟨j,rfl⟩
  let w (i : Fin (m+k)) : A := ⟨v i,vm i⟩
  have hw : Function.Bijective w := by
    constructor
    · intro i j e
      have hh : v i = v j := congrArg Subtype.val e
      have hh' := congrArg π hh
      rw [hv,hv] at hh'
      have be := hi hh'
      apply Fin.ext
      by_cases h : i.val < m
      · have h' := (b0 j).mp (be.symm.trans ((b0 i).mpr h))
        unfold v at hh
        rw [dif_pos h,dif_pos h'] at hh
        exact congrArg (fun z : Fin m => z.val) (hσ (hy hh))
      · have := congrArg Fin.val be
        dsimp only [b] at this
        omega
    · rintro ⟨g,hg⟩
      rcases (hA _).mp hg with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · let i : Fin (m+k) := ⟨m+j.val,by omega⟩
        have h : ¬ i.val < m := by dsimp only [i]; omega
        have hb : b i = j.succ := by ext; dsimp [b,i]; omega
        refine ⟨i,Subtype.ext ?_⟩
        change v i = x j
        unfold v
        rw [dif_neg h,hb]
        rfl
      · obtain ⟨l,rfl⟩ := Finite.surjective_of_injective hσ j
        let i : Fin (m+k) := ⟨l.val,by omega⟩
        refine ⟨i,Subtype.ext ?_⟩
        change v i = y (σ l)
        unfold v
        rw [dif_pos (show i.val < m from l.isLt)]
  have rot (i : Fin (m+k)) (h : m ≤ i.val+1) :
      b (finRotate _ i) = finRotate _ (b i) := by
    apply Fin.ext
    rw [splice_rotate (by omega : 1 < k+1)]
    dsimp only [b]
    rw [splice_rotate (by omega)]
    split_ifs <;> omega
  let e (i : Fin (m+k)) := v i + v (finRotate _ i)
  have external (i : Fin (m+k)) (h : m ≤ i.val+1) :
      π (e i) = q (b i) + q (finRotate _ (b i)) := by
    unfold e
    rw [map_add,hv,hv,rot i h]
  have internal (i : Fin (m+k)) (h : i.val+1 < m) :
      e i = y (σ ⟨i.val,by omega⟩) + y (finRotate _ (σ ⟨i.val,by omega⟩)) := by
    let j : Fin m := ⟨i.val,by omega⟩
    have h' : (finRotate (m+k) i).val < m := by
      rw [splice_rotate (by omega),if_neg (by omega)]
      omega
    have hi' : (⟨(finRotate (m+k) i).val,h'⟩ : Fin m) = finRotate m j := by
      apply Fin.ext
      dsimp only [j]
      rw [splice_rotate (by omega),splice_rotate (by omega)]
      dsimp only
      split_ifs <;> omega
    unfold e v
    rw [dif_pos (show i.val < m by omega),dif_pos h',hi',σrot]
  have separate (i j : Fin (m+k)) (hi' : i.val+1 < m) (hj' : m ≤ j.val+1) : e i ≠ e j := by
    intro he
    rw [internal i hi'] at he
    have hp := congrArg π he
    rw [external j hj',map_add,hz,hz] at hp
    have dif : q (b j) ≠ q (finRotate _ (b j)) := by
      intro heq
      have he' := congrArg Fin.val (hi heq)
      rw [splice_rotate (by omega)] at he'
      split at he' <;> omega
    have h₁ : q (b j) ≠ a := by
      intro ha
      rw [ha] at hp
      exact dif (ha.trans (add_left_cancel hp))
    have h₂ : q (finRotate _ (b j)) ≠ a := by
      intro ha
      rw [ha] at hp
      exact dif ((add_right_cancel hp).symm.trans ha.symm)
    have nv (l : Fin (m+k)) (h : q (b l) ≠ a) : v l = r (b l) := by
      apply dif_neg
      intro hh
      exact h (by rw [(b0 l).mpr hh,h0])
    have hv' : q (b (finRotate _ j)) ≠ a := by rwa [rot _ hj']
    unfold e at he
    rw [nv _ h₁,nv _ hv',rot _ hj'] at he
    exact σcut _ hi' (hc _ _ he)
  refine splice_card (Equiv.ofBijective w hw) ?_
  change Function.Injective e
  intro i j he
  rcases lt_or_ge (i.val+1) m with h|h <;> rcases lt_or_ge (j.val+1) m with h'|h'
  · rw [internal i h,internal j h'] at he
    exact Fin.ext (congrArg (fun z : Fin m => z.val) (hσ (ht he)))
  · exact (separate i j h h' he).elim
  · exact (separate j i h' h he.symm).elim
  · have hh := congrArg π he
    rw [external i h,external j h'] at hh
    have he' := congrArg Fin.val (hs hh)
    dsimp only [b] at he'
    omega

end SunFiber

namespace SunFiber

/-- Rotate a quotient cycle to put the chosen value at position zero. -/
private theorem oneLift_order {Q : Type} [AddCommGroup Q] (T : Finset Q)
    (hk : 3 ≤ T.card) (hq : ∃ f : Fin T.card ≃ T, Function.Injective
      (fun i => (f i : Q) + (f (finRotate _ i) : Q)))
    (a : Q) (ha : a ∈ T) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ q : Fin (k+1) → Q, q 0 = a ∧ Function.Injective q ∧
      Function.Injective (fun i => q i + q (finRotate _ i)) ∧
      (∀ i, q i ∈ T) ∧ (∀ b ∈ T, ∃ i, q i = b) := by
  generalize T.card = n at hk hq
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨f,hf⟩ := hq
    let j := f.symm ⟨a,ha⟩
    let q (i : Fin (k+1)) := (f (j+i) : Q)
    refine ⟨k,by omega,q,?_,?_,?_,fun i => (f (j+i)).property,?_⟩
    · simp [q,j]
    · intro u v he
      exact add_left_cancel (f.injective (Subtype.ext he) : j + u = j + v)
    · intro u v he
      have rot (i : Fin (k+1)) : j + finRotate _ i = finRotate _ (j+i) := by
        rw [finRotate_apply,finRotate_apply,add_assoc]
      dsimp only [q] at he
      rw [rot,rot] at he
      exact add_left_cancel (hf he)
    · intro b hb
      exact ⟨f.symm ⟨b,hb⟩ - j,by simp [q]⟩

/-- A quotient cycle lifts if at most one fiber has more than one
element, given a cycle on that fiber when its size is at least three. -/
theorem oneLift {G Q : Type} [AddCommGroup G] [AddCommGroup Q] [DecidableEq Q]
    (π : G →+ Q) (A : Finset G) (hk : 3 ≤ (A.image π).card)
    (hq : ∃ f : Fin (A.image π).card ≃ (A.image π), Function.Injective
      (fun i => (f i : Q) + (f (finRotate _ i) : Q)))
    (a : Q) (hi : ∀ x ∈ A, ∀ y ∈ A, π x = π y → π x ≠ a → x = y)
    (hf : ∀ B : Finset G, (∀ g, g ∈ B ↔ g ∈ A ∧ π g = a) → 3 ≤ B.card →
      ∃ f : Fin B.card ≃ B, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  classical
  by_cases inj : Set.InjOn π (↑A : Set G)
  · exact lift π A inj hq
  let B := A.filter (fun g => π g = a)
  have hB (g : G) : g ∈ B ↔ g ∈ A ∧ π g = a := Finset.mem_filter
  have hb : 1 < B.card := by
    by_contra hl
    apply inj
    intro x hx y hy he
    by_cases h : π x = a
    · exact Finset.card_le_one.mp (show B.card ≤ 1 by omega)
        x ((hB x).mpr ⟨hx,h⟩) y ((hB y).mpr ⟨hy,he.symm.trans h⟩)
    exact hi x hx y hy he h
  have ha : a ∈ A.image π := by
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    exact Finset.mem_image.mpr ⟨g,(hB g).mp hg⟩
  obtain ⟨k,hk',q,h0,qi,qs,qm,qe⟩ := oneLift_order (A.image π) hk hq a ha
  have choose_rep (i : Fin k) : ∃ g ∈ A, π g = q i.succ := Finset.mem_image.mp (qm _)
  choose x xm xp using choose_rep
  have xq (i : Fin k) : q i.succ = π (x i) := (xp i).symm
  have cover (g : G) : g ∈ A ↔ (∃ i, g = x i) ∨ g ∈ B := by
    constructor
    · intro hg
      obtain ⟨u,hu⟩ := qe (π g) (Finset.mem_image_of_mem π hg)
      cases u using Fin.cases with
      | zero => exact .inr ((hB g).mpr ⟨hg,hu.symm.trans h0⟩)
      | succ i =>
        refine .inl ⟨i,hi g hg (x i) (xm i) (hu.symm.trans (xq i)) ?_⟩
        exact fun e => Fin.succ_ne_zero i (qi (hu.trans (e.trans h0.symm)))
    · rintro (⟨i,rfl⟩|h)
      · exact xm i
      · exact ((hB g).mp h).1
  by_cases h2 : B.card = 2
  · obtain ⟨y,z,hyz,e⟩ := Finset.card_eq_two.mp h2
    have py := ((hB y).mp (by simp [e])).2
    have pz := ((hB z).mp (by simp [e])).2
    refine duo π A hk' a x y z q h0 xq qi qs hyz py pz ?_
    intro g
    rw [cover,e,Finset.mem_insert,Finset.mem_singleton]
  obtain ⟨f,hs⟩ := hf B hB (by omega)
  refine splice π A hk' (by omega : 3 ≤ B.card) a x (fun j => (f j : G)) q h0 xq qi qs
    (fun _ _ he => f.injective (Subtype.ext he)) (fun j => ((hB _).mp (f j).property).2) hs ?_
  intro g
  rw [cover]
  apply or_congr_right
  constructor
  · intro hg
    exact ⟨f.symm ⟨g,hg⟩,by simp⟩
  · rintro ⟨j,rfl⟩
    exact (f j).property

end SunFiber

/-! ## Odd cardinality -/

namespace SunOdd

/-- Two sums spanning the median have the same residue only if their natural
number sums agree, because all such sums lie in an interval of length below p. -/
lemma odd_span {p : ℕ} [NeZero p] {x y u v : ZMod p}
    (h₁ : x.val ≤ v.val) (h₂ : u.val ≤ y.val) (he : x + y = u + v) :
    x.val + y.val = u.val + v.val := by
  have ht := congrArg ZMod.val he
  have hy := y.val_lt
  have hv := v.val_lt
  rcases lt_or_ge (x.val + y.val) p with hxy | hxy
  · rw [ZMod.val_add_of_lt hxy] at ht
    rcases lt_or_ge (u.val + v.val) p with huv | huv
    · rwa [ZMod.val_add_of_lt huv] at ht
    · rw [ZMod.val_add_of_le huv] at ht
      omega
  · rw [ZMod.val_add_of_le hxy] at ht
    rcases lt_or_ge (u.val + v.val) p with huv | huv
    · rw [ZMod.val_add_of_lt huv] at ht
      omega
    · rw [ZMod.val_add_of_le huv] at ht
      omega

/-- The unordered pairs of indices at distances k or k+1 form a chain in the
componentwise order. Every such pair spans index k. -/
lemma odd_pair {p k : ℕ} [NeZero p] {x : Fin (2*k+1) → ZMod p}
    (hx : StrictMono (fun i => (x i).val)) {a b u v : Fin (2*k+1)}
    (hab : a.val + k ≤ b.val ∧ b.val ≤ a.val + k + 1)
    (huv : u.val + k ≤ v.val ∧ v.val ≤ u.val + k + 1)
    (he : x a + x b = x u + x v) : a = u ∧ b = v := by
  have hh := odd_span (hx.monotone (show a ≤ v by omega))
    (hx.monotone (show u ≤ b by omega)) he
  rcases lt_trichotomy a u with hau|hau|hau
  · have hb : b ≤ v := by omega
    exact False.elim ((add_lt_add_of_lt_of_le (hx hau) (hx.monotone hb)).ne hh)
  · subst u
    exact ⟨rfl,hx.injective (Nat.add_left_cancel hh)⟩
  · have hb : v ≤ b := by omega
    exact False.elim ((add_lt_add_of_lt_of_le (hx hau) (hx.monotone hb)).ne hh.symm)

open scoped Fin.CommRing

lemma odd_labels {p k : ℕ} [NeZero p] (hk : 0 < k) (x : Fin (2*k+1) → ZMod p)
    (hx : StrictMono (fun i => (x i).val)) :
    ∃ e : Equiv.Perm (Fin (2*k+1)),
      Function.Injective (fun i => x (e i) + x (e (finRotate _ i))) := by
  let t : Fin (2*k+1) := ⟨k+1, by omega⟩
  have htt : t+t = 1 := by
    apply Fin.ext
    rw [Fin.val_add_eq_ite,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2*k+1)]
    dsimp [t]
    split <;> omega
  have hi : Function.Injective (fun i => t*i) := by
    intro i j h
    change t*i = t*j at h
    have hh := congrArg (fun z => z + z) h
    simpa only [← add_mul,htt,one_mul] using hh
  let e := Equiv.ofBijective (fun i => t*i)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  let a := fun i => min i (i+t)
  let b := fun i => max i (i+t)
  have he (i : Fin (2*k+1)) : e (finRotate _ i) = e i + t := by
    change t * finRotate _ i = t*i + t
    rw [finRotate_apply,mul_add,mul_one]
  have hsum (i : Fin (2*k+1)) : x i + x (i+t) = x (a i) + x (b i) := by
    rcases le_total i (i+t) with h|h
    · rw [show a i = i from min_eq_left h,show b i = i+t from max_eq_right h]
    · rw [show a i = i+t from min_eq_right h,show b i = i from max_eq_left h,add_comm]
  have hcoord (i : Fin (2*k+1)) :
      ((a i).val = i.val ∧ (b i).val = i.val+k+1) ∨
      ((a i).val+k = i.val ∧ (b i).val = i.val) := by
    have hu := Fin.val_add_eq_ite i t
    change (i+t).val = if 2*k+1 ≤ i.val+(k+1) then i.val+(k+1)-(2*k+1)
      else i.val+(k+1) at hu
    rcases le_total i (i+t) with h|h
    · rw [show a i = i from min_eq_left h,show b i = i+t from max_eq_right h]
      split at hu <;> omega
    · rw [show a i = i+t from min_eq_right h,show b i = i from max_eq_left h]
      split at hu <;> omega
  have hab (i : Fin (2*k+1)) :
      (a i).val+k ≤ (b i).val ∧ (b i).val ≤ (a i).val+k+1 := by
    have := hcoord i
    omega
  refine ⟨e,?_⟩
  intro i j h
  dsimp only at h
  rw [he i, he j, hsum, hsum] at h
  obtain ⟨ha,hb⟩ := odd_pair hx (hab (e i)) (hab (e j)) h
  apply e.injective
  have hi' := hcoord (e i)
  have hj' := hcoord (e j)
  rw [ha,hb] at hi'
  omega

theorem odd_case {G : Type} [AddCommGroup G] [Fintype G]
    (hp : IsAddCyclic G) (A : Finset G) (hn : 5 ≤ A.card)
    (ho : Odd A.card) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let e := (zmodAddCyclicAddEquiv hp).symm
  let : LinearOrder A := LinearOrder.lift' (fun a : A => (e a).val)
    ((ZMod.val_injective _).comp (e.injective.comp Subtype.val_injective))
  obtain ⟨k,hk⟩ := ho
  let s : Fin (2*k+1) ≃o A := Fintype.orderIsoFinOfCardEq A ((Fintype.card_coe A).trans hk)
  obtain ⟨r,hr⟩ := odd_labels (by omega : 0 < k) (fun i => e (s i)) s.strictMono
  rw [hk]
  refine ⟨r.trans s.toEquiv, ?_⟩
  intro i j h
  apply hr
  have h' := congrArg e h
  rw [map_add, map_add] at h'
  exact h'

end SunOdd

/-! ## Periodic integer lifts and the two sequences of edge sums -/

namespace SunGap
def fine (k : ℤ) (x : ℤ → ℤ) (l : ℤ) := x ((l+1)/2) + x (l/2+k)
def coarse (p : ℤ) (x : ℤ → ℤ) (l : ℤ) := x (l/2) + x (l/2+1+l%2) + p
def gap (x : ℤ → ℤ) (i : ℤ) := x (i+1)-x i
def hit (k : ℤ) (x : ℤ → ℤ) (y : ℤ) := ∃ l, fine k x l = y
structure Lift (k p : ℤ) (x : ℤ → ℤ) : Prop where
  hk : 3 ≤ k
  hp : 2*k+1 ≤ p
  odd : p % 2 = 1
  mono : StrictMono x
  period : ∀ i, x (i+2*k) = x i + p
theorem f0 (k : ℤ) (x : ℤ → ℤ) (i : ℤ) :
    fine k x (2*i) = x i + x (i+k) := by
  unfold fine
  congr 2 <;> omega
theorem f1 (k : ℤ) (x : ℤ → ℤ) (i : ℤ) :
    fine k x (2*i+1) = x (i+1) + x (i+k) := by
  unfold fine
  congr 2 <;> omega
theorem e0 (p : ℤ) (x : ℤ → ℤ) (i : ℤ) :
    coarse p x (2*i) = x i + x (i+1) + p := by
  unfold coarse
  congr 3 <;> omega
theorem e1 (p : ℤ) (x : ℤ → ℤ) (i : ℤ) :
    coarse p x (2*i+1) = x i + x (i+2) + p := by
  unfold coarse
  congr 3 <;> omega
variable {k p : ℤ} {x : ℤ → ℤ}
theorem Lift.fm (h : Lift k p x) : StrictMono (fine k x) := by
  intro i j lt
  unfold fine
  by_cases e : (i+1)/2 < (j+1)/2
  · exact add_lt_add_of_lt_of_le (h.mono e) (h.mono.monotone (by omega))
  · exact add_lt_add_of_le_of_lt (h.mono.monotone (by omega)) (h.mono (by omega))
theorem Lift.em (h : Lift k p x) : StrictMono (coarse p x) := by
  intro i j lt
  unfold coarse
  apply add_lt_add_left
  by_cases e : i/2 < j/2
  · exact add_lt_add_of_lt_of_le (h.mono e) (h.mono.monotone (by omega))
  · exact add_lt_add_of_le_of_lt (h.mono.monotone (by omega)) (h.mono (by omega))
theorem Lift.fp (h : Lift k p x) (i : ℤ) : fine k x (i+4*k) = fine k x i + 2*p := by
  unfold fine
  rw [show (i+4*k+1)/2 = (i+1)/2 + 2*k by omega,
      show (i+4*k)/2+k = i/2+k + 2*k by omega,h.period,h.period]
  omega
theorem Lift.ep (h : Lift k p x) (i : ℤ) : coarse p x (i+4*k) = coarse p x i + 2*p := by
  unfold coarse
  rw [show (i+4*k)/2+1+(i+4*k)%2 = i/2+1+i%2 + 2*k by omega,
      show (i+4*k)/2 = i/2 + 2*k by omega,h.period,h.period]
  omega
end SunGap

/-! ## Partial paths with distinct sums -/

namespace SunGap
open Finset
def Bad (k p : ℤ) (x : ℤ → ℤ) :=
  ∀ f : Fin (2*k).toNat → ℤ, (∀ i, ∃ l, f i = x l) →
    Function.Injective (fun i => (f i : ZMod p.toNat)) →
    ¬Function.Injective (fun i => ((f i + f (finRotate _ i) : ℤ) : ZMod p.toNat))
noncomputable def block (k r : ℤ) := Icc 0 r ∪ Icc k (k+r)
inductive Walk (k p : ℤ) (x : ℤ → ℤ) : ℤ → Finset ℤ → Finset ℤ → Prop where
| base : Walk k p x k {k} ∅
| step {b V S} (w : Walk k p x b V S) (i y : ℤ) (hi : i ∉ V) (hy : y ∉ S)
    (e : y = x b + x i ∨ y = x b + x i + p) :
    Walk k p x i (insert i V) (insert y S)
def Blocked (k p : ℤ) (x : ℤ → ℤ) :=
  ∀ (r : ℤ), 2 ≤ r → r < k → ∀ S, Walk k p x (k+r) (block k r) S →
    (∀ y ∈ S, y = coarse p x 1 ∨ (fine k x 0 ≤ y ∧ y ≤ fine k x (2*r))) → False
def PairUniform (k : ℤ) (x : ℤ → ℤ) (i a : ℤ) := gap x i = a ∧ gap x (k+i) = a
def Regular (k : ℤ) (x : ℤ → ℤ) (J a : ℤ) :=
  ∀ i, 0 ≤ i → i < J → PairUniform k x i a
end SunGap
namespace SunGap
def Primitive (k p : ℤ) := ∀ y : ℤ → ℤ, Lift k p y → Bad k p y →
  ∀ a : ℤ, 0 < a → a ∣ p → (∀ i, 0 ≤ i → i < 2*k → a ∣ gap y i) → a = 1
end SunGap

/-! ## Descent to gaps with no common factor -/

namespace SunGap

/-- A common divisor of the cyclic gaps divides every difference from
    the first representative, including those outside the first period. -/
private theorem prim_difference {k p a : ℤ} {y : ℤ → ℤ} (h : Lift k p y)
    (hg : ∀ i, 0 ≤ i → i < 2*k → a ∣ gap y i) (i : ℤ) : a ∣ y i - y 0 := by
  have hp : Function.Periodic (gap y) (2*k) := by
    intro j
    unfold gap
    rw [add_right_comm j, h.period, h.period]
    omega
  have hk : 0 < 2*k := by have := h.hk; omega
  have hall (j : ℤ) : a ∣ gap y j := by
    have e := hp.int_mul (j / (2*k)) (j % (2*k))
    rw [Int.cast_id, mul_comm (j / (2*k)), Int.emod_add_mul_ediv] at e
    rw [e]
    exact hg _ (Int.emod_nonneg _ hk.ne') (Int.emod_lt_of_pos _ hk)
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have hd := dvd_add ih (hall i)
    unfold gap at hd
    rwa [show y i - y 0 + (y (i+1) - y i) = y (i+1) - y 0 by abel] at hd
  | pred i ih =>
    have hd := dvd_sub ih (hall (-(i : ℤ) - 1))
    unfold gap at hd
    rw [sub_add_cancel] at hd
    rwa [show y (-i) - y 0 - (y (-i) - y (-i-1)) = y (-i-1) - y 0 by abel] at hd

/-- After division the period is still strictly larger than the number of
    labels, since it is odd and traverses 2k positive gaps. -/
private theorem prim_scale {k p a q : ℤ} {y : ℤ → ℤ} (h : Lift k p y)
    (ha : 0 < a) (hq : p = a*q) (hg : ∀ i, 0 ≤ i → i < 2*k → a ∣ gap y i) :
    ∃ z : ℤ → ℤ, Lift k q z ∧ ∀ i, y i = a*z i + y 0 := by
  let z (i : ℤ) := (y i - y 0)/a
  have he (i : ℤ) : a*z i = y i - y 0 := Int.mul_ediv_cancel' (prim_difference h hg i)
  have hm : StrictMono z := by
    intro i j hij
    apply lt_of_mul_lt_mul_left _ ha.le
    rw [he,he]
    exact sub_lt_sub_right (h.mono hij) _
  have per (i : ℤ) : z (i+2*k) = z i + q := by
    apply mul_left_cancel₀ ha.ne'
    rw [mul_add,he,he,h.period,← hq]
    omega
  have ho : q % 2 = 1 := by
    by_contra hn
    have hdq : 2 ∣ q := Int.dvd_of_emod_eq_zero (by omega)
    have hdp : 2 ∣ p := hq.symm ▸ dvd_mul_of_dvd_right hdq a
    have := Int.emod_eq_zero_of_dvd hdp
    have := h.odd
    omega
  have hl (n : ℕ) : z 0 + n ≤ z n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hm (show (n : ℤ) < (↑(n+1 : ℕ) : ℤ) by omega)
      omega
  have hk := h.hk
  have hl' := hl (2*k).toNat
  have he' := per 0
  rw [zero_add] at he'
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ 2*k),he'] at hl'
  exact ⟨z,⟨hk,by omega,ho,hm,per⟩,fun i => by rw [he]; omega⟩

private theorem prim_cancel {p q a c u v : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 < a) (he : p = a*q)
    (h : ((a*u+c : ℤ) : ZMod p.toNat) = ((a*v+c : ℤ) : ZMod p.toNat)) :
    (u : ZMod q.toNat) = (v : ZMod q.toNat) := by
  have hd : (p.toNat : ℤ) ∣ a*u+c-(a*v+c) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,h,sub_self]
  rw [Int.toNat_of_nonneg hp,he,show a*u+c-(a*v+c) = a*(u-v) by ring] at hd
  apply sub_eq_zero.mp
  rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.toNat_of_nonneg hq]
  exact (mul_dvd_mul_iff_left ha.ne').mp hd

/-- Any good cycle modulo q would lift to a good cycle modulo aq. -/
private theorem prim_bad {k p q a c : ℤ} {y z : ℤ → ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 < a) (he : p = a*q) (hy : ∀ i, y i = a*z i+c)
    (hb : Bad k p y) : Bad k q z := by
  intro f hf hi hs
  let g (i : Fin (2*k).toNat) := a*f i+c
  apply hb g
  · intro i
    obtain ⟨l,hl⟩ := hf i
    exact ⟨l,by unfold g; rw [hl,hy]⟩
  · intro i j hij
    exact hi (prim_cancel hp hq ha he hij)
  · intro i j hij
    apply hs
    apply prim_cancel (c := c+c) hp hq ha he
    have hg (i j : Fin (2*k).toNat) : a*(f i+f j)+(c+c) = g i + g j := by
      unfold g
      ring
    rw [hg,hg]
    exact hij

theorem prim_solve
    (solver : ∀ (k p : ℤ) (x : ℤ → ℤ), Lift k p x → Primitive k p → ¬ Bad k p x)
    (k p : ℤ) (x : ℤ → ℤ) (h : Lift k p x) : ¬Bad k p x := by
  induction hd : p.toNat using Nat.strong_induction_on generalizing p x with
  | h n ih =>
    apply solver k p x h
    intro y hy hb a ha hdiv hg
    by_contra hn
    obtain ⟨q,hq⟩ := hdiv
    obtain ⟨z,hz,he⟩ := prim_scale hy ha hq hg
    have hk := h.hk
    have hp := h.hp
    have hq' := hz.hp
    have hlt : q < p := by
      rw [hq]
      exact lt_mul_of_one_lt_left (by omega) (by omega)
    exact ih q.toNat (by omega) q z hz rfl (prim_bad (by omega) (by omega) ha hq he hb)

end SunGap

/-! ## Reflection about the middle of a skipped pair -/

namespace SunGap

def rev (x : ℤ → ℤ) (i : ℤ) := -x (2-i)

def Mid (k p : ℤ) (x : ℤ → ℤ) (J a : ℤ) :=
  (gap x J = 2*a ∧ coarse p x 1 = fine k x (2*J) + a) ∨
  (gap x (k+J) = 2*a ∧ coarse p x 1 = fine k x (2*J+1) + a)

variable {k p : ℤ} {x : ℤ → ℤ}

theorem Lift.flip (h : Lift k p x) : Lift k p (rev x) := by
  refine ⟨h.hk,h.hp,h.odd,?_,?_⟩
  · intro i j ij
    exact neg_lt_neg (h.mono (show 2-j < 2-i by omega))
  · intro i
    have H := h.period (2-(i+2*k))
    rw [show 2-(i+2*k)+2*k = 2-i by omega] at H
    unfold rev
    omega

theorem Lift.flipFine (h : Lift k p x) (l : ℤ) :
    fine k (rev x) l = 2*p - fine k x (2*k+4-l) := by
  unfold fine rev
  rw [show (2*k+4-l+1)/2 = 2-(l/2+k)+2*k by omega,
      show (2*k+4-l)/2+k = 2-((l+1)/2)+2*k by omega,
      h.period,h.period]
  omega

theorem Lift.flipT (h : Lift k p x) :
    coarse p (rev x) 1 = 2*p - coarse p x 1 := by
  cases h
  norm_num [coarse,rev]
  omega

theorem Lift.flipGap (h : Lift k p x) (i : ℤ) :
    gap (rev x) i = gap x (1-i) := by
  cases h
  unfold gap rev
  rw [show 2-(i+1)=1-i by omega,show 1-i+1=2-i by omega]
  omega

theorem Lift.flipMiss (h : Lift k p x) (hm : ¬hit k x (coarse p x 1)) :
    ¬hit k (rev x) (coarse p (rev x) 1) := by
  rintro ⟨i,hi⟩
  rw [h.flipT,h.flipFine] at hi
  exact hm ⟨_,sub_right_inj.mp hi⟩

theorem Lift.flipMid (h : Lift k p x) (a J : ℤ) (hm : Mid k p x J a) :
    Mid k p (rev x) (k+1-J) a := by
  have pg (i : ℤ) : gap x (i+2*k) = gap x i := by
    unfold gap
    rw [show i+2*k+1=i+1+2*k by omega,h.period,h.period]
    omega
  rcases hm with ⟨hg,ht⟩|⟨hg,ht⟩
  · right
    constructor
    · rw [h.flipGap,← pg,show 1-(k+(k+1-J))+2*k=J by omega,hg]
    · rw [h.flipT,h.flipFine,show 2*k+4-(2*(k+1-J)+1)=2*J+1 by omega,ht,f0,f1]
      unfold gap at hg
      omega
  · left
    constructor
    · rw [h.flipGap,← pg,show 1-(k+1-J)+2*k=k+J by omega,hg]
    · rw [h.flipT,h.flipFine,show 2*k+4-2*(k+1-J)=2*(J+1) by omega,ht,f0,f1,
        show J+1+k=k+J+1 by omega,show J+k=k+J by omega]
      unfold gap at hg
      omega

end SunGap

/-! ## The interleaving path and the closing edge -/

namespace SunGap

private theorem eq_of_close {a b p : ℤ} (hp : 0 ≤ p) (h1 : a < b+p) (h2 : b < a+p)
    (he : (a : ZMod p.toNat) = (b : ZMod p.toNat)) : a = b := by
  have hd : (p.toNat : ℤ) ∣ a-b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, he, sub_self]
  rw [Int.toNat_of_nonneg hp] at hd
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega))

theorem Lift.inj {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) {i j : ℤ}
    (hij : i < j) (hji : j < i+2*k) : (x i : ZMod p.toNat) ≠ (x j : ZMod p.toNat) := by
  have hl := h.mono hij
  have hu := h.mono hji
  rw [h.period] at hu
  exact fun he => hl.ne (eq_of_close (by omega) (by omega) hu he)

private theorem next_index {k : ℤ} (hk : 3 ≤ k) (j : Fin (2*k).toNat) :
    ((finRotate _ j).val : ℤ) = if (j.val : ℤ)+1 < 2*k then (j.val : ℤ)+1 else 0 := by
  have : NeZero (2*k).toNat := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < (2*k).toNat)]
  split <;> split <;> omega

/-- Starting at i+1, alternate the two halves of the sorted labels.
    All sums lie in one window of width p, and only the closing edge
    can repeat a sum. -/
theorem seam {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (bad : ∀ f : Fin (2*k).toNat → ℤ, (∀ i, ∃ l, f i = x l) →
      Function.Injective (fun i => (f i : ZMod p.toNat)) →
      ¬Function.Injective (fun i => ((f i + f (finRotate _ i) : ℤ) : ZMod p.toNat)))
    (i : ℤ) : hit k x (coarse p x (2*i)) := by
  have hk := h.hk
  have hp := h.hp
  let idx (j : Fin (2*k).toNat) : ℤ :=
    i+1 + (j.val : ℤ)/2 + if (j.val : ℤ)%2 = 0 then 0 else k
  let f (j : Fin (2*k).toNat) := x (idx j)
  have hidx (j : Fin (2*k).toNat) :
      i+1 ≤ idx j ∧ idx j ≤ i+2*k := by
    unfold idx
    split <;> omega
  have hinj : Function.Injective (fun j => (f j : ZMod p.toNat)) := by
    intro a b hab
    have ha := hidx a
    have hb := hidx b
    have he : idx a = idx b := by
      rcases lt_trichotomy (idx a) (idx b) with hlt | he | hlt
      · exact (h.inj hlt (by omega) hab).elim
      · exact he
      · exact (h.inj hlt (by omega) hab.symm).elim
    unfold idx at he
    split_ifs at he <;> omega
  let s (j : Fin (2*k).toNat) := f j + f (finRotate _ j)
  have hsum (j : Fin (2*k).toNat) :
      ((j.val : ℤ)+1 = 2*k ∧ s j = coarse p x (2*i)) ∨
      ((j.val : ℤ)+1 < 2*k ∧ s j = fine k x (2*i+2+j.val)) := by
    have hr := next_index hk j
    split at hr
    · rename_i hlt
      refine .inr ⟨hlt,?_⟩
      unfold s f idx fine
      by_cases hpar : (j.val : ℤ)%2 = 0
      · congr 2 <;> split_ifs <;> omega
      · rw [add_comm (x _)]
        congr 2 <;> split_ifs <;> omega
    · refine .inl ⟨by omega,?_⟩
      have hlast : idx j = i+2*k := by unfold idx; split <;> omega
      have hfirst : idx (finRotate _ j) = i+1 := by unfold idx; split <;> omega
      unfold s f
      rw [hlast,hfirst,h.period,e0]
      omega
  have hw (j : Fin (2*k).toNat) :
      fine k x (2*i) < s j ∧ s j ≤ fine k x (2*i) + p := by
    rcases hsum j with ⟨_,he⟩ | ⟨hj,he⟩
    · rw [he,e0,f0]
      have h1 := h.mono (show i+k < i+1+2*k by omega)
      have h2 := h.mono (show i+1 < i+k by omega)
      rw [h.period] at h1
      omega
    · rw [he]
      refine ⟨h.fm (by omega),?_⟩
      have ht := h.fm.monotone (show 2*i+2+j.val ≤ 2*(i+k) by omega)
      rw [f0,show i+k+k = i+2*k by omega,h.period] at ht
      rw [f0]
      omega
  by_contra hn
  apply bad f (fun j => ⟨idx j,rfl⟩) hinj
  intro a b hab
  have ha := hw a
  have hb := hw b
  have he : s a = s b := eq_of_close (p := p) (by omega) (by omega) (by omega) hab
  rcases hsum a with ⟨hal,ea⟩ | ⟨_,ea⟩ <;> rcases hsum b with ⟨hbl,eb⟩ | ⟨_,eb⟩
  · omega
  · exact (hn ⟨_,eb.symm.trans (he.symm.trans ea)⟩).elim
  · exact (hn ⟨_,ea.symm.trans (he.trans eb)⟩).elim
  · have := h.fm.injective (ea.symm.trans (he.trans eb))
    omega

end SunGap

/-! ## Transferring cyclic orders back to the original set -/

namespace SunGap

/-- List the residues in increasing order and repeat the list, increasing
    every representative by p after each full period. -/
private theorem sorted_lift {p : ℕ} [NeZero p] (oddp : p % 2 = 1) (S : Finset (ZMod p))
    {m : ℕ} (hm : S.card = m+m) (hn : 6 ≤ S.card) (hp : S.card + 1 ≤ p) :
    ∃ x : ℤ → ℤ, Lift m p x ∧ ∀ l, (x l : ZMod p) ∈ S := by
  let n : ℤ := S.card
  have hn0 : 0 < n := by unfold n; omega
  have hn2 : 2*(m : ℤ) = n := by unfold n; omega
  let idx (i : ℤ) : Fin S.card := ⟨(i % n).toNat, by
    have hu := Int.emod_lt_of_pos i hn0
    unfold n at *
    omega⟩
  let : LinearOrder S := LinearOrder.lift' (fun a : S => a.val.val)
    (fun _ _ h => Subtype.ext (ZMod.val_injective p h))
  let s : Fin S.card ≃o S := Fintype.orderIsoFinOfCardEq S (Fintype.card_coe S)
  let x (i : ℤ) := ((s (idx i)).val.val : ℤ) + (i/n) * p
  refine ⟨x, ⟨by omega, by omega, by omega, ?_, ?_⟩, ?_⟩
  · intro i j hij
    rcases lt_or_eq_of_le (Int.ediv_le_ediv hn0 hij.le) with hlt | he
    · have hq := mul_le_mul_of_nonneg_right (show i/n+1 ≤ j/n by omega)
        (Int.natCast_nonneg p)
      rw [add_mul,one_mul] at hq
      have hv := ZMod.val_lt (s (idx i)).val
      unfold x
      omega
    · have hidx : idx i < idx j := by
        have hi := Int.emod_add_mul_ediv i n
        have hj := Int.emod_add_mul_ediv j n
        have hl := Int.emod_nonneg i hn0.ne'
        rw [he] at hi
        change (i%n).toNat < (j%n).toNat
        omega
      have hv : (s (idx i)).val.val < (s (idx j)).val.val := s.strictMono hidx
      unfold x
      rw [he]
      omega
  · intro i
    have hi : idx (i+n) = idx i := by
      apply Fin.ext
      simp only [idx,Int.add_emod_right]
    unfold x
    rw [hn2,hi,Int.add_ediv_of_dvd_right (dvd_refl n),Int.ediv_self hn0.ne',add_mul,one_mul]
    omega
  · intro l
    simp [x]

/-- Apply an integer-lift ordering theorem to the sorted lift of a finite
    residue set, then read the resulting cycle in the original set. -/
theorem from_lifts (solve : ∀ (k p : ℤ) (x : ℤ → ℤ), Lift k p x → ¬ Bad k p x)
    {p : ℕ} [NeZero p] (oddp : p % 2 = 1) (S : Finset (ZMod p)) (hn : 6 ≤ S.card)
    (ev : Even S.card) (hp : S.card + 1 ≤ p) :
    ∃ f : Fin S.card ≃ S, Function.Injective (fun i =>
      (f i : ZMod p) + (f (finRotate _ i) : ZMod p)) := by
  obtain ⟨m,hm⟩ := ev
  obtain ⟨x,hx,hs⟩ := sorted_lift oddp S hm hn hp
  have good := solve _ _ x hx
  unfold Bad at good
  rw [show (2*(m : ℤ)).toNat = S.card by omega, Int.toNat_natCast] at good
  by_contra hbad
  apply good
  intro f hf hinj hedge
  have hmem (i : Fin S.card) : (f i : ZMod p) ∈ S := by
    obtain ⟨l,hl⟩ := hf i
    rw [hl]
    exact hs l
  let g (i : Fin S.card) : S := ⟨(f i : ZMod p), hmem i⟩
  have hg : Function.Injective g := fun i j he => hinj (congrArg Subtype.val he)
  let e : Fin S.card ≃ S := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg,by simp⟩)
  apply hbad
  refine ⟨e,?_⟩
  intro i j he
  apply hedge
  simp only [Int.cast_add]
  exact he

end SunGap

/-! ## Two cosets, traversed in opposite directions -/

namespace SunGap

private theorem tp_next {k : ℤ} (hk : 3 ≤ k) (j : Fin (2*k).toNat) :
    ((finRotate _ j).val : ℤ) = if (j.val : ℤ)+1 < 2*k then (j.val : ℤ)+1 else 0 := by
  have : NeZero (2*k).toNat := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < (2*k).toNat)]
  split <;> split <;> omega

/-- Two consecutive gaps always sum to the same length. -/
private theorem tp_stride {x : ℤ → ℤ}
    (per : ∀ i, gap x (i+2) = gap x i) (j : ℤ) (hj : 0 ≤ j) :
    x (j+2) = x j + (x 2-x 0) := by
  induction j, hj using Int.leInduction with
  | base => norm_num
  | succ i _ ih =>
    have h := per i
    unfold gap at h
    rw [show i+1+2 = i+2+1 by omega]
    omega

private theorem tp_rows {x : ℤ → ℤ} {C : ℤ}
    (stride : ∀ i, 0 ≤ i → x (i+2) = x i + C) (j : ℤ) (hj : 0 ≤ j) :
    x (2*j) = x 0 + j*C ∧ x (2*j+1) = x 1 + j*C := by
  induction j, hj using Int.leInduction with
  | base => simp
  | succ i _ ih =>
    rw [show 2*(i+1) = 2*i+2 by omega, show 2*i+2+1 = 2*i+1+2 by omega,
      stride (2*i) (by omega), stride (2*i+1) (by omega), ih.1, ih.2, add_mul, one_mul]
    omega

private theorem tp_dvd {a b p : ℤ} (hp : 0 ≤ p)
    (e : (a : ZMod p.toNat) = (b : ZMod p.toNat)) : p ∣ a-b := by
  have h : (p.toNat : ℤ) ∣ a-b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,e,sub_self]
  rwa [Int.toNat_of_nonneg hp] at h

/-- Cancellation of the factor two in an odd cyclic group. -/
private theorem tp_cancel {p a b e : ℤ} (hp : 0 ≤ p) (ho : p % 2 = 1)
    (h : ((2*a+e : ℤ) : ZMod p.toNat) = ((2*b+e : ℤ) : ZMod p.toNat)) :
    (a : ZMod p.toNat) = (b : ZMod p.toNat) := by
  obtain ⟨q,hq⟩ := tp_dvd hp h
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.toNat_of_nonneg hp]
  refine ⟨(a-b) - (p/2)*q,?_⟩
  have hodd : p = 2*(p/2)+1 := by omega
  linear_combination -(p/2)*hq - (a-b)*hodd

/-- An edge within a row cannot have the sum of an edge joining the rows:
reduce modulo C, where each row consists of a single residue. -/
private theorem tp_separate {p C a b z w : ℤ} (hp : 0 ≤ p) (hC : C ∣ p)
    (hab : a < b) (hbc : b < a+C)
    (hz : ∃ t, z = a+t*C ∨ z = b+t*C) (hw : ∃ u, w = a+u*C) :
    ((2*z+C : ℤ) : ZMod p.toNat) ≠ ((2*w+(b-a) : ℤ) : ZMod p.toNat) := by
  intro h
  obtain ⟨q,hq⟩ := dvd_trans hC (tp_dvd hp h)
  obtain ⟨u,rfl⟩ := hw
  obtain ⟨t,rfl|rfl⟩ := hz
  · have hd : C ∣ b-a := ⟨2*t-2*u+1-q,by linear_combination -hq⟩
    exact (sub_ne_zero.mpr hab.ne') (Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega))
  · have hd : C ∣ b-a := ⟨q-2*t+2*u-1,by linear_combination hq⟩
    exact (sub_ne_zero.mpr hab.ne') (Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega))

private theorem tp_residue {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    {i j : ℤ} (hi : 0 ≤ i ∧ i < 2*k) (hj : 0 ≤ j ∧ j < 2*k)
    (e : (x i : ZMod p.toNat) = (x j : ZMod p.toNat)) : i = j := by
  rcases lt_trichotomy i j with ht|ht|ht
  · exact (h.inj ht (by omega) e).elim
  · exact ht
  · exact (h.inj ht (by omega) e.symm).elim

/-- Traverse the even indices in increasing order and then the odd
indices in decreasing order. All ordinary edges have color twice their
lower entry plus C. The two joining edges have color twice their
lower entry plus the initial gap. -/
theorem twoPeriodic {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (bad : Bad k p x)
    (per : ∀ i, gap x (i+2) = gap x i) : False := by
  have hk := h.hk
  have hp := h.hp
  have hpos : 0 ≤ p := by omega
  let C := x 2 - x 0
  have stride : ∀ i, 0 ≤ i → x (i+2) = x i + C := tp_stride per
  have rows := tp_rows stride
  have hC : C ∣ p := by
    refine ⟨k,?_⟩
    have eq := h.period 0
    rw [zero_add] at eq
    rw [(rows k (by omega)).1,mul_comm k] at eq
    omega
  have hab := h.mono (show (0:ℤ) < 1 by decide)
  have hbc : x 1 < x 0 + C := by
    have := h.mono (show (1:ℤ) < 2 by decide)
    unfold C
    omega
  let idx (j : Fin (2*k).toNat) : ℤ :=
    if (j.val : ℤ) < k then 2*j.val else 4*k-1-2*j.val
  let f (j : Fin (2*k).toNat) := x (idx j)
  have idx_lt (j : Fin (2*k).toNat) : 0 ≤ idx j ∧ idx j < 2*k := by
    unfold idx
    split <;> omega
  have inj : Function.Injective (fun j => (f j : ZMod p.toNat)) := by
    intro i j e
    have eq := tp_residue h (idx_lt i) (idx_lt j) e
    apply Fin.ext
    unfold idx at eq
    split_ifs at eq <;> omega
  let base (j : Fin (2*k).toNat) : ℤ :=
    if (j.val : ℤ) < k then 2*j.val else
      if (j.val : ℤ)+1 < 2*k then 4*k-3-2*j.val else 0
  let join (j : Fin (2*k).toNat) := (j.val : ℤ)+1 = k ∨ (j.val : ℤ)+1 = 2*k
  let s (j : Fin (2*k).toNat) := f j + f (finRotate _ j)
  have base_lt (j : Fin (2*k).toNat) : 0 ≤ base j ∧ base j < 2*k := by
    unfold base
    split_ifs <;> omega
  have base_inj (i j : Fin (2*k).toNat) (he : join i ↔ join j)
      (hc : (x (base i) : ZMod p.toNat) = (x (base j) : ZMod p.toNat)) : i = j := by
    have eq := tp_residue h (base_lt i) (base_lt j) hc
    apply Fin.ext
    unfold join at he
    unfold base at eq
    split_ifs at eq <;> omega
  have at_join (j : Fin (2*k).toNat) (hj : join j) : ∃ t, x (base j) = x 0 + t*C := by
    rcases hj with hj|hj
    · have eq : base j = 2*(k-1) := by unfold base; split_ifs <;> omega
      exact ⟨k-1, by rw [eq]; exact (rows _ (by omega)).1⟩
    · have eq : base j = 0 := by unfold base; split_ifs <;> omega
      exact ⟨0, by simp [eq]⟩
  have at_base (j : Fin (2*k).toNat) :
      ∃ t, x (base j) = x 0 + t*C ∨ x (base j) = x 1 + t*C := by
    have hb := base_lt j
    obtain ⟨t,ht,he|he⟩ : ∃ t, 0 ≤ t ∧ (base j = 2*t ∨ base j = 2*t+1) :=
      ⟨base j/2, by omega, by omega⟩
    · exact ⟨t,.inl (by rw [he]; exact (rows t ht).1)⟩
    · exact ⟨t,.inr (by rw [he]; exact (rows t ht).2)⟩
  have form (j : Fin (2*k).toNat) :
      (join j ∧ s j = 2*x (base j) + (x 1-x 0)) ∨
      (¬join j ∧ s j = 2*x (base j) + C) := by
    have next := tp_next hk j
    by_cases hj : join j
    · left
      refine ⟨hj,?_⟩
      rcases hj with hj|hj
      · have a : idx j = 2*(k-1) := by unfold idx; split_ifs <;> omega
        have b : idx (finRotate _ j) = 2*(k-1)+1 := by
          unfold idx
          split_ifs at next ⊢ <;> omega
        have c : base j = 2*(k-1) := by unfold base; split_ifs <;> omega
        obtain ⟨h0,h1⟩ := rows (k-1) (by omega)
        unfold s f
        rw [a,b,c,h0,h1]
        omega
      · have a : idx j = 1 := by unfold idx; split_ifs <;> omega
        have b : idx (finRotate _ j) = 0 := by
          unfold idx
          split_ifs at next ⊢ <;> omega
        have c : base j = 0 := by unfold base; split_ifs <;> omega
        unfold s f
        rw [a,b,c]
        omega
    · right
      refine ⟨hj,?_⟩
      unfold join at hj
      have hh := stride (base j) (base_lt j).1
      unfold s f
      by_cases hj' : (j.val : ℤ) < k
      · have a : idx j = base j := by simp [idx,base,hj']
        have b : idx (finRotate _ j) = base j+2 := by
          unfold idx base
          split_ifs at next ⊢ <;> omega
        rw [a,b,hh]
        omega
      · have a : idx j = base j+2 := by unfold idx base; split_ifs <;> omega
        have b : idx (finRotate _ j) = base j := by
          unfold idx base
          split_ifs at next ⊢ <;> omega
        rw [a,b,hh]
        omega
  apply bad f (fun j => ⟨idx j,rfl⟩) inj
  intro i j e
  change (s i : ZMod p.toNat) = (s j : ZMod p.toNat) at e
  rcases form i with ⟨hi,ei⟩|⟨hi,ei⟩ <;> rcases form j with ⟨hj,ej⟩|⟨hj,ej⟩ <;>
    rw [ei,ej] at e
  · exact base_inj i j (iff_of_true hi hj) (tp_cancel hpos h.odd e)
  · exact (tp_separate hpos hC hab hbc (at_base j) (at_join i hi) e.symm).elim
  · exact (tp_separate hpos hC hab hbc (at_base i) (at_join j hj) e).elim
  · exact base_inj i j (iff_of_false hi hj) (tp_cancel hpos h.odd e)

end SunGap

/-! ## Four cosets, traversed in translated blocks -/

namespace SunGap
variable {k p : ℤ} {x : ℤ → ℤ}

private theorem fp_double {n : ℤ} (hn : 0 < n) (ho : n % 2 = 1)
    {a b : ZMod n.toNat} (hh : a+a=b+b) : a=b := by
  let z : ZMod n.toNat := ((-(n/2) : ℤ) : ZMod n.toNat)
  have hz : z*2=1 := by
    have H : (n : ZMod n.toNat) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      rw [Int.toNat_of_nonneg hn.le]
    have h : (-(n/2) : ℤ)*2 = 1-n := by omega
    unfold z
    rw [← Int.cast_ofNat (R:=ZMod n.toNat) 2, ← Int.cast_mul,h,Int.cast_sub,H,sub_zero,Int.cast_one]
  calc
    a = z*(a+a) := by rw [← two_mul,← mul_assoc,hz,one_mul]
    _ = z*(b+b) := by rw [hh]
    _ = b := by rw [← two_mul,← mul_assoc,hz,one_mul]

private theorem fp_good {n : ℤ} (f : Fin 4 → ZMod n.toNat)
    (hf : Function.Injective f) (h02 : f 0+f 1 ≠ f 2+f 3) (h13 : f 1+f 2 ≠ f 3+f 0) :
    Function.Injective (fun i => f i + f (i+1)) := by
  let g (i : Fin 4) := f i + f (i+1)
  have h01 : g 0 ≠ g 1 := fun he => hf.ne (by decide : (0:Fin 4) ≠ 2)
    (add_right_cancel (he.trans (add_comm (f 1) (f 2))))
  have h12 : g 1 ≠ g 2 := fun he => hf.ne (by decide : (1:Fin 4) ≠ 3)
    (add_right_cancel (he.trans (add_comm (f 2) (f 3))))
  have h23 : g 2 ≠ g 3 := fun he => hf.ne (by decide : (2:Fin 4) ≠ 0)
    (add_right_cancel (he.trans (add_comm (f 3) (f 0))))
  have h30 : g 3 ≠ g 0 := fun he => hf.ne (by decide : (3:Fin 4) ≠ 1)
    (add_right_cancel (he.trans (add_comm (f 0) (f 1))))
  change g 0 ≠ g 2 at h02
  change g 1 ≠ g 3 at h13
  intro i j
  change g i = g j → i = j
  fin_cases i <;> fin_cases j <;> intro he <;> first
    | rfl
    | exact (h01 he).elim
    | exact (h12 he).elim
    | exact (h23 he).elim
    | exact (h30 he).elim
    | exact (h02 he).elim
    | exact (h13 he).elim
    | exact (h01 he.symm).elim
    | exact (h12 he.symm).elim
    | exact (h23 he.symm).elim
    | exact (h30 he.symm).elim
    | exact (h02 he.symm).elim
    | exact (h13 he.symm).elim

/-- Among the three pairings of four distinct labels in a cyclic group of
odd order, at most one gives equal sums. Choose it as the two diagonals. -/
private theorem fp_order {n : ℤ} (hn : 0 < n) (ho : n%2=1)
    (f : Fin 4 → ZMod n.toNat) (hf : Function.Injective f) :
    ∃ b : Fin 4 → Fin 4, Function.Injective b ∧
      Function.Injective (fun i => f (b i) + f (b (i+1))) := by
  by_cases h1 : f 0+f 1 = f 2+f 3
  · let b : Fin 4 → Fin 4 := ![0,2,1,3]
    have bi : Function.Injective b := by unfold Function.Injective b; decide
    refine ⟨b,bi,fp_good (n:=n) (f ∘ b) (hf.comp bi) ?_ ?_⟩
    · change f 0+f 2 ≠ f 1+f 3
      intro he
      apply hf.ne (by decide : (1:Fin 4) ≠ 2)
      apply fp_double hn ho
      linear_combination h1 - he
    · change f 2+f 1 ≠ f 3+f 0
      intro he
      apply hf.ne (by decide : (0:Fin 4) ≠ 2)
      apply fp_double hn ho
      linear_combination h1 - he
  by_cases h2 : f 1+f 2 = f 3+f 0
  · let b : Fin 4 → Fin 4 := ![0,1,3,2]
    have bi : Function.Injective b := by unfold Function.Injective b; decide
    refine ⟨b,bi,fp_good (n:=n) (f ∘ b) (hf.comp bi) ?_ ?_⟩
    · change f 0+f 1 ≠ f 3+f 2
      rw [add_comm (f 3)]
      exact h1
    · change f 1+f 3 ≠ f 2+f 0
      intro he
      apply hf.ne (by decide : (2:Fin 4) ≠ 3)
      apply fp_double hn ho
      linear_combination h2 - he
  exact ⟨id,Function.injective_id,fp_good (n:=n) f hf h1 h2⟩

private theorem fp_increment (per : ∀ i, gap x (i+4) = gap x i) (i j : ℤ) :
    x (i+4*j) = x i + j*(x 4-x 0) := by
  have step (i : ℤ) : x (i+4) - x i = x 4 - x 0 := by
    induction i using Int.induction_on with
    | zero => rw [zero_add]
    | succ i ih =>
      have h := per i
      unfold gap at h
      rw [show (i:ℤ)+1+4=i+4+1 by omega]
      omega
    | pred i ih =>
      have h := per (-(i:ℤ)-1)
      unfold gap at h
      rw [show -(i:ℤ)-1+4+1 = -i+4 by omega,sub_add_cancel] at h
      omega
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [mul_add,mul_one,← add_assoc,add_mul,one_mul]
    have := step (i+4*j)
    omega
  | pred j ih =>
    rw [mul_sub,mul_one,← add_sub_assoc,sub_mul,one_mul]
    have H := step (i+4*(-(j:ℤ))-4)
    rw [sub_add_cancel] at H
    omega

private theorem fp_reps (h : Lift k p x) (C : ℤ) (hc : C=x 4-x 0) :
    Function.Injective (fun i : Fin 4 => (x (i.val:ℤ) : ZMod C.toNat)) := by
  intro i j he
  dsimp only at he
  have h0 := h.mono.monotone (show 0 ≤ (i.val:ℤ) by omega)
  have h1 := h.mono.monotone (show 0 ≤ (j.val:ℤ) by omega)
  have h2 := h.mono (show (i.val:ℤ) < 4 by omega)
  have h3 := h.mono (show (j.val:ℤ) < 4 by omega)
  have hd : (C.toNat:ℤ) ∣ x (i.val:ℤ) - x (j.val:ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,he,sub_self]
  have hh := h.mono.injective (sub_eq_zero.mp
    (Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)))
  exact Fin.ext (by omega)

private theorem fp_project {C a b : ℤ} (hc : 0 < C) (hp : 0 < p) (hd : C ∣ p)
    (he : (a : ZMod p.toNat) = (b : ZMod p.toNat)) :
    (a : ZMod C.toNat) = (b : ZMod C.toNat) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Int.toNat_of_nonneg hp.le] at he
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Int.toNat_of_nonneg hc.le]
  exact hd.trans he

private theorem fp_rotate (hk : 3 ≤ k) (j : Fin (2*k).toNat) :
    ((finRotate _ j).val : ℤ) = if (j.val : ℤ)+1 < 2*k then (j.val : ℤ)+1 else 0 := by
  have : NeZero (2*k).toNat := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < (2*k).toNat)]
  split <;> split <;> omega

/-- Repeat the four chosen representatives in translated blocks, advancing
by C at each block. Projection modulo C recovers the edge within the block,
and doubling is injective modulo p. -/
private theorem fp_tiles (h : Lift k p x) (bad : Bad k p x)
    (hk : k % 2 = 0) (C : ℤ) (hc : 0 < C) (he : p = k/2*C)
    (step : ∀ i j : ℤ, x (i+4*j) = x i + j*C)
    (b : Fin 4 → Fin 4) (bi : Function.Injective b)
    (bs : Function.Injective (fun i => (x ((b i).val:ℤ) : ZMod C.toNat) +
      (x ((b (i+1)).val:ℤ) : ZMod C.toNat))) : False := by
  have hk3 := h.hk
  have hp0 := h.hp
  have hp : 0 < p := by omega
  have hd : C ∣ p := he.symm ▸ dvd_mul_left _ _
  let idx (s : ℤ) : Fin 4 := ⟨(s%4).toNat,by omega⟩
  have nxt (s : ℤ) : idx (s+1) = idx s + 1 := by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_one']
    unfold idx
    simp only
    omega
  let f (s : ℤ) := x ((b (idx s)).val:ℤ) + s/4*C
  let g (i : Fin (2*k).toNat) := f i.val
  let pos (i : Fin (2*k).toNat) : ℤ := (b (idx i.val)).val + 4*((i.val:ℤ)/4)
  have hg (i : Fin (2*k).toNat) : g i = x (pos i) := (step _ _).symm
  have inj : Function.Injective (fun i => (g i : ZMod p.toNat)) := by
    intro i j hij
    change (g i : ZMod p.toNat) = (g j : ZMod p.toNat) at hij
    rw [hg,hg] at hij
    have hi : 0 ≤ pos i ∧ pos i < 2*k := by unfold pos; omega
    have hj : 0 ≤ pos j ∧ pos j < 2*k := by unfold pos; omega
    have eq : pos i = pos j := by
      rcases lt_trichotomy (pos i) (pos j) with lt|eq|lt
      · exact (h.inj lt (by omega) hij).elim
      · exact eq
      · exact (h.inj lt (by omega) hij.symm).elim
    unfold pos at eq
    have hidx : idx i.val = idx j.val := bi (Fin.ext (by omega))
    have hr := congrArg Fin.val hidx
    dsimp [idx] at hr
    exact Fin.ext (by omega)
  have rot (i : Fin (2*k).toNat) :
      (g (finRotate _ i) : ZMod p.toNat) = (f (i.val+1) : ZMod p.toNat) := by
    unfold g
    rw [fp_rotate hk3]
    split
    · rfl
    · rename_i hle
      have hh : idx (2*k) = idx 0 := by apply Fin.ext; dsimp [idx]; omega
      have hz : (p : ZMod p.toNat) = 0 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        rw [Int.toNat_of_nonneg hp.le]
      rw [show (i.val:ℤ)+1 = 2*k by omega]
      unfold f
      rw [hh,show (2*k)/4=k/2 by omega,← he,Int.cast_add _ p,hz]
      simp
  apply bad g (fun i => ⟨pos i,hg i⟩) inj
  intro i j hij
  change ((g i + g (finRotate _ i) : ℤ) : ZMod p.toNat) =
    ((g j + g (finRotate _ j) : ℤ) : ZMod p.toNat) at hij
  rw [Int.cast_add (g i) (g _),Int.cast_add (g j) (g _),rot i,rot j] at hij
  have hsum : ((f i.val + f (i.val+1) : ℤ) : ZMod p.toNat) =
      ((f j.val + f (j.val+1) : ℤ) : ZMod p.toNat) := by
    rw [Int.cast_add (f i.val) (f _),Int.cast_add (f j.val) (f _)]
    exact hij
  have proj (s : ℤ) : (f s : ZMod C.toNat) = (x ((b (idx s)).val:ℤ) : ZMod C.toNat) := by
    have hz : (C : ZMod C.toNat) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      rw [Int.toNat_of_nonneg hc.le]
    unfold f
    rw [Int.cast_add,Int.cast_mul,hz,mul_zero,add_zero]
  have hs := fp_project hc hp hd hsum
  rw [Int.cast_add (f i.val) (f _),Int.cast_add (f j.val) (f _),proj,proj,proj,proj,nxt,nxt] at hs
  have hi : idx i.val = idx j.val := bs hs
  have hq : ((i.val:ℤ)+1)/4 - i.val/4 = ((j.val:ℤ)+1)/4 - j.val/4 := by
    have hr := congrArg Fin.val hi
    dsimp [idx] at hr
    omega
  have shift : f (i.val+1) - g i = f (j.val+1) - g j := by
    unfold g f
    rw [nxt,nxt,hi]
    linear_combination C * hq
  have shift' := congrArg (Int.cast : ℤ → ZMod p.toNat) shift
  rw [Int.cast_sub,Int.cast_sub] at shift'
  apply inj
  apply fp_double hp h.odd
  change (g i : ZMod p.toNat) + g i = (g j : ZMod p.toNat) + g j
  linear_combination hij - shift'

theorem fourPeriodic (h : Lift k p x) (bad : Bad k p x)
    (per : ∀ i, gap x (i+4) = gap x i) (hk : k % 2 = 0) : False := by
  let C := x 4 - x 0
  have hc : 0 < C := sub_pos.mpr (h.mono (by decide))
  have he : p = k/2*C := by
    have H := fp_increment per 0 (k/2)
    rw [show 4*(k/2)=2*k by omega,h.period] at H
    exact add_left_cancel H
  have ho : C%2=1 := by
    have hp := h.odd
    rw [he,Int.mul_emod] at hp
    by_contra hn
    rw [show C%2=0 by omega,mul_zero] at hp
    omega
  obtain ⟨b,bi,bs⟩ := fp_order hc ho _ (fp_reps h C rfl)
  exact fp_tiles h bad hk C hc he (fp_increment per) b bi bs

end SunGap

/-! ## Locating the missing residue -/

namespace SunGap
/-- If there is a single missing residue, the increasing lift contains
k consecutive labels on each side of the corresponding gap. -/
theorem one_missing {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (hp : p = 2*k+1) :
    ∃ t : ℤ, ∀ i : ℤ, 1 ≤ i → i ≤ k → (∃ j, x j = t+i) ∧ (∃ j, x j = t-i) := by
  classical
  have hk := h.hk
  let y (i : ℤ) := x i - i
  have ym : Monotone y := by
    apply monotone_int_of_le_succ
    intro i
    have := h.mono (show i < i+1 by omega)
    unfold y
    omega
  have yp (i : ℤ) : y (i+2*k) = y i + 1 := by
    unfold y
    rw [h.period]
    omega
  have hex : ∃ n : ℕ, y 0 < y n := by
    refine ⟨(2*k).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ 2*k)]
    have := yp 0
    rw [zero_add] at this
    omega
  let j : ℤ := Nat.find hex
  have jh : y 0 < y j := Nat.find_spec hex
  have jl : 0 ≤ j := Int.natCast_nonneg _
  have jpos : 0 < j := lt_of_not_ge (fun e => jh.not_ge (ym e))
  have je : y (j-1) < y j := by
    have hh := Nat.find_min hex (m := (j-1).toNat) (by unfold j at *; omega)
    rw [Int.toNat_of_nonneg (show 0 ≤ j-1 by omega)] at hh
    omega
  have ey : y j = y (j-1)+1 := by
    have h₁ := ym (show j ≤ j-1+2*k by omega)
    rw [yp] at h₁
    omega
  refine ⟨j + y (j-1),?_⟩
  intro i hi hu
  constructor
  · refine ⟨j+i-1,?_⟩
    have h₁ := ym (show j ≤ j+i-1 by omega)
    have h₂ := ym (show j+i-1 ≤ j-1+2*k by omega)
    rw [yp] at h₂
    unfold y at h₁ h₂ ey ⊢
    omega
  · refine ⟨j-i,?_⟩
    have h₁ := ym (show j ≤ j-i+2*k by omega)
    have h₂ := ym (show j-i ≤ j-1 by omega)
    rw [yp] at h₁
    unfold y at h₁ h₂ ey ⊢
    omega

end SunGap

/-! ## A symmetric ordering for one or three missing residues -/

namespace SunGap

private theorem symmetric_close {a b p : ℤ} (hp : 0 ≤ p) (h1 : a < b+p) (h2 : b < a+p)
    (he : (a : ZMod p.toNat) = (b : ZMod p.toNat)) : a = b := by
  have hd : (p.toNat : ℤ) ∣ a-b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, he, sub_self]
  rw [Int.toNat_of_nonneg hp] at hd
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega))

private theorem symmetric_next {k : ℤ} (hk : 3 ≤ k) (j : Fin (2*k).toNat) :
    ((finRotate _ j).val : ℤ) = if (j.val : ℤ)+1 < 2*k then (j.val : ℤ)+1 else 0 := by
  have : NeZero (2*k).toNat := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < (2*k).toNat)]
  split <;> split <;> omega

/-- Extending a block by its opposites preserves injectivity when the block
contains at most one element of each opposite pair. -/
private theorem symmetric_neg {k p : ℤ} (u : ℤ → ℤ)
    (hi : ∀ i j, 0 ≤ i → i < k → 0 ≤ j → j < k →
      (u i = u j → i = j) ∧ u i + u j ≠ p) :
    let v := fun i : ℤ => if i < k then u i else p - u (i-k)
    ∀ i j, 0 ≤ i → i < 2*k → 0 ≤ j → j < 2*k → v i = v j → i = j := by
  intro v i j a b c d he
  unfold v at he
  split_ifs at he
  · exact (hi i j a (by omega) c (by omega)).1 he
  · exact ((hi i (j-k) a (by omega) (by omega) (by omega)).2 (by omega)).elim
  · exact ((hi (i-k) j (by omega) (by omega) c (by omega)).2 (by omega)).elim
  · have := (hi (i-k) (j-k) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
    omega

/-- Start with the cyclic shift r+1,...,k,1,...,r, then take the negatives in
the same order. The ordinary first-half sums are 2i+1, 1 ≤ i < k and i ≠ r.
The two other sums are k+1 and -1. Up to sign, k+1 replaces precisely
the skipped sum 2r+1. -/
private theorem symmetric_order {k p r : ℤ} (hk : 3 ≤ k) (hp : 2*k+1 ≤ p) (ho : p % 2 = 1)
    (hr : 1 ≤ r) (hrk : r < k) (hs : 2*r+1 = k+1 ∨ 2*r+1 + (k+1) = p) :
    ∃ f g : ℤ → ℤ,
      (∀ i, 0 ≤ i → i < 2*k → -k ≤ f i ∧ f i ≤ k ∧ f i ≠ 0 ∧ 1 ≤ g i ∧ g i < p) ∧
      (∀ i j, 0 ≤ i → i < 2*k → 0 ≤ j → j < 2*k → f i = f j → i = j) ∧
      (∀ i j, 0 ≤ i → i < 2*k → 0 ≤ j → j < 2*k → g i = g j → i = j) ∧
      (∀ i j, 0 ≤ i → i < 2*k → j = (if i+1 < 2*k then i+1 else 0) →
        f i + f j = g i ∨ f i + f j = g i - p) := by
  let u (i : ℤ) := if i < k-r then r+1+i else i-(k-r)+1
  let v (i : ℤ) := if i+1 = k then p-1 else if i+1 = k-r then k+1 else 2*u i+1
  let f (i : ℤ) := if i < k then u i else 0-u (i-k)
  let g (i : ℤ) := if i < k then v i else p-v (i-k)
  refine ⟨f, g, ?_, symmetric_neg (p:=0) u ?_, symmetric_neg (p:=p) v ?_, ?_⟩
  · intro i a b
    unfold f g v u
    split_ifs <;> omega
  · intro i j a b c d
    unfold u
    split_ifs <;> omega
  · intro i j a b c d
    unfold v u
    split_ifs <;> omega
  · intro i j a b he
    unfold f g v u
    split at he <;> split_ifs <;> omega

theorem symmetric {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (bad : Bad k p x)
    (t : ℤ) (hs : ∀ i : ℤ, 1 ≤ i → i ≤ k → (∃ j, x j = t+i) ∧ (∃ j, x j = t-i))
    (hp : p = 2*k+1 ∨ p = 2*k+3) : False := by
  have hk := h.hk
  have hp' := h.hp
  have cut : ∃ r : ℤ, 1 ≤ r ∧ r < k ∧ (2*r+1 = k+1 ∨ 2*r+1 + (k+1) = p) := by
    rcases hp with h1 | h3
    · exact ⟨k/2, by omega, by omega, by omega⟩
    · exact ⟨(k+1)/2, by omega, by omega, by omega⟩
  obtain ⟨r, hr, hrk, he⟩ := cut
  obtain ⟨f, g, bound, fi, gi, step⟩ := symmetric_order hk hp' h.odd hr hrk he
  let F (i : Fin (2*k).toNat) := t + f i.val
  have mem (i : Fin (2*k).toNat) : ∃ j, F i = x j := by
    have := bound i.val (by omega) (by omega)
    unfold F
    by_cases hpos : 1 ≤ f i.val
    · obtain ⟨j, hj⟩ := (hs (f i.val) hpos (by omega)).1
      exact ⟨j, hj.symm⟩
    · obtain ⟨j, hj⟩ := (hs (-f i.val) (by omega) (by omega)).2
      exact ⟨j, by omega⟩
  have inj : Function.Injective (fun i => (F i : ZMod p.toNat)) := by
    intro i j hij
    have hi := bound i.val (by omega) (by omega)
    have hj := bound j.val (by omega) (by omega)
    have hF : F i = F j :=
      symmetric_close (p := p) (by omega) (by unfold F; omega) (by unfold F; omega) hij
    unfold F at hF
    have := fi i.val j.val (by omega) (by omega) (by omega) (by omega) (by omega)
    exact Fin.ext (by omega)
  have hz : (p : ZMod p.toNat) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    rw [Int.toNat_of_nonneg (by omega)]
  have sumEq (i : Fin (2*k).toNat) :
      ((F i + F (finRotate _ i) : ℤ) : ZMod p.toNat) =
        ((t + t + g i.val : ℤ) : ZMod p.toNat) := by
    rcases step i.val _ (by omega) (by omega) (symmetric_next hk i) with heq | heq
    · rw [show F i + F (finRotate _ i) = t + t + g i.val by unfold F; omega]
    · rw [show F i + F (finRotate _ i) = t + t + g i.val - p by unfold F; omega,
          Int.cast_sub, hz, sub_zero]
  apply bad F mem inj
  intro i j hij
  have hi := bound i.val (by omega) (by omega)
  have hj := bound j.val (by omega) (by omega)
  have eq : t + t + g i.val = t + t + g j.val :=
    symmetric_close (p := p) (by omega) (by omega) (by omega)
      ((sumEq i).symm.trans (hij.trans (sumEq j)))
  have := gi i.val j.val (by omega) (by omega) (by omega) (by omega) (by omega)
  exact Fin.ext (by omega)

end SunGap

/-! ## A missing distance-two sum unless the gaps have a short period -/

namespace SunGap
variable {k p : ℤ} {x : ℤ → ℤ}

private theorem missed_const {f : ℤ → ℤ} (hf : ∀ i, f (i+1) = f i) (i : ℤ) :
    f i = f 0 := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ i ih => exact (hf _).trans ih
  | pred i ih =>
    have h := hf (- (i:ℤ) - 1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

private theorem gap_period (h : Lift k p x) (i : ℤ) :
    gap x (i+2*k) = gap x i := by
  unfold gap
  rw [show i+2*k+1=i+1+2*k by omega,h.period,h.period]
  omega

/-- If the gaps repeat every four indices and k is odd, the
full period 2k reduces that repetition to a period of two. -/
private theorem two_of_four (h : Lift k p x)
    (per : ∀ i, gap x (i+4) = gap x i) (hk : k%2 ≠ 0) :
    ∀ i, gap x (i+2) = gap x i := by
  have hk' := h.hk
  intro i
  have iter (n : ℕ) : gap x (i+2+4*n) = gap x (i+2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show i+2+4*((n+1 : ℕ) : ℤ) = i+2+4*n+4 by omega,per,ih]
  have e := iter (k/2).toNat
  rw [show i+2+4*(((k/2).toNat : ℕ) : ℤ) = i+2*k by omega,gap_period h] at e
  exact e.symm

/-- An inclusion between the two strictly increasing sequences must
be an index shift, since they advance by the same amount in one period. -/
private theorem missed_shift (h : Lift k p x)
    (he : ∀ i, hit k x (coarse p x i)) :
    ∃ s : ℤ, ∀ i, fine k x (i+s) = coarse p x i := by
  unfold hit at he
  choose f hf using he
  have fm : StrictMono f := by
    intro i j ij
    apply h.fm.lt_iff_lt.mp
    rw [hf,hf]
    exact h.em ij
  have fp (i : ℤ) : f (i+4*k) = f i + 4*k := by
    apply h.fm.injective
    rw [hf,h.fp,h.ep,hf]
  have mm : Monotone (fun i => f i - i) := by
    apply monotone_int_of_le_succ
    intro i
    have := fm (show i < i+1 by omega)
    omega
  have hh (i : ℤ) : f (i+1) - (i+1) = f i - i := by
    have hk := h.hk
    have h1 := mm (show i ≤ i+1 by omega)
    have h2 := mm (show i+1 ≤ i+4*k by omega)
    dsimp at h1 h2
    rw [fp] at h2
    omega
  refine ⟨f 0,fun i => ?_⟩
  have eq := missed_const (f:=fun i => f i - i) hh i
  rw [show i+f 0=f i by omega,hf]

private theorem missed_gaps (k p : ℤ) (x : ℤ → ℤ) (i : ℤ) :
    gap (fine k x) (2*i) = gap x i ∧
    gap (fine k x) (2*i+1) = gap x (i+k) ∧
    gap (coarse p x) (2*i) = gap x (i+1) ∧
    gap (coarse p x) (2*i+1) = gap x i := by
  unfold gap
  rw [show 2*i+1+1=2*(i+1) by omega,f0,f1,f0,e0,e1,e0,
    show i+1+k=i+k+1 by omega,show i+1+1=i+2 by omega]
  omega

theorem missed (h : Lift k p x)
    (n2 : (∀ i, gap x (i+2) = gap x i) → False)
    (n4 : (∀ i, gap x (i+4) = gap x i) → k%2 = 0 → False)
    (G : ∀ i, hit k x (coarse p x (2*i))) :
    ∃ i, ¬hit k x (coarse p x (2*i+1)) := by
  by_contra! no
  have he (i : ℤ) : hit k x (coarse p x i) := by
    rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with e|e
    · rw [e]; exact G _
    · rw [e]; exact no _
  obtain ⟨s,hs⟩ := missed_shift h he
  have inc (i : ℤ) : gap (fine k x) (i+s) = gap (coarse p x) i := by
    unfold gap
    rw [show i+s+1=i+1+s by omega,hs,hs]
  have hk := h.hk
  let r := s/2
  rcases (show s=2*r ∨ s=2*r+1 by unfold r; omega) with e|e
  · have pt (i : ℤ) : gap x (i+(k+1)) = gap x i := by
      have hi := inc (2*(i+k))
      have hj := inc (2*i+1)
      rw [show 2*(i+k)+s=2*(i+r+k) by omega,(missed_gaps k p x _).1,
        (missed_gaps k p x _).2.2.1,add_assoc i k 1] at hi
      rw [show 2*i+1+s=2*(i+r)+1 by omega,(missed_gaps k p x _).2.1,
        (missed_gaps k p x _).2.2.2] at hj
      exact hi.symm.trans hj
    apply n2
    intro i
    have H := pt (i+(k+1))
    rw [pt i,show i+(k+1)+(k+1)=i+2+2*k by omega,gap_period h] at H
    exact H
  · have pt (i : ℤ) : gap x (i+(k-2)) = gap x i := by
      have hi := inc (2*(i-1))
      have hj := inc (2*(i+(k-2))+1)
      rw [show 2*(i-1)+s=2*(i-1+r)+1 by omega,(missed_gaps k p x _).2.1,
        (missed_gaps k p x _).2.2.1,sub_add_cancel] at hi
      rw [show 2*(i+(k-2))+1+s=2*(i-1+r+k) by omega,(missed_gaps k p x _).1,
        (missed_gaps k p x _).2.2.2] at hj
      exact hj.symm.trans hi
    have per (i : ℤ) : gap x (i+4) = gap x i := by
      have H := gap_period h i
      rw [show i+2*k=i+4+(k-2)+(k-2) by omega,pt,pt] at H
      exact H
    by_cases par : k%2 = 0
    · exact n4 per par
    exact n2 (two_of_four h per par)

end SunGap

/-! ## Reading a complete path as a permutation -/

namespace SunGap
open Finset

private theorem walk_append {f : ℕ → ℤ} {n : ℕ} {S : Finset ℤ} {a : ℤ}
    (hm : ∀ i, i < n → f i ∈ S)
    (hi : ∀ i j, i < n → j < n → f i = f j → i = j) (ha : a ∉ S) :
    let g := fun i => if i = n then a else f i
    (∀ i, i < n+1 → g i ∈ insert a S) ∧
    (∀ i j, i < n+1 → j < n+1 → g i = g j → i = j) := by
  intro g
  constructor
  · intro i h
    unfold g
    split
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hm i (by omega))
  · intro i j h h' he
    unfold g at he
    split at he <;> split at he
    · omega
    · exact (ha (he.symm ▸ hm j (by omega))).elim
    · exact (ha (he ▸ hm i (by omega))).elim
    · exact hi i j (by omega) (by omega) he

/-- Recover the ordered indices and the chosen representatives of their
consecutive sums. Each sequence is injective on its own index range. -/
private theorem walk_sequence {k p : ℤ} {x : ℤ → ℤ} {b : ℤ} {V S : Finset ℤ}
    (w : Walk k p x b V S) :
    ∃ v s : ℕ → ℤ, 0 < V.card ∧ v 0 = k ∧ v (V.card-1) = b ∧
      (∀ i, i < V.card → v i ∈ V) ∧
      (∀ i j, i < V.card → j < V.card → v i = v j → i = j) ∧
      (∀ i, i < V.card-1 → s i ∈ S) ∧
      (∀ i j, i < V.card-1 → j < V.card-1 → s i = s j → i = j) ∧
      (∀ i, i < V.card-1 → s i = x (v i) + x (v (i+1)) ∨
        s i = x (v i) + x (v (i+1)) + p) := by
  induction w with
  | base =>
    refine ⟨fun _ => k,fun _ => 0,?_⟩
    simp
  | @step b V S w a y ha hy he ih =>
    obtain ⟨v,s,hp,hk,hb,vm,vi,sm,si,hs⟩ := ih
    obtain ⟨vm',vi'⟩ := walk_append vm vi ha
    obtain ⟨sm',si'⟩ := walk_append sm si hy
    rw [show V.card-1+1 = V.card by omega] at sm' si'
    rw [card_insert_of_notMem ha,Nat.add_sub_cancel]
    refine ⟨fun i => if i = V.card then a else v i,
      fun i => if i = V.card-1 then y else s i,
      by omega,by simp [hp.ne,hk],by simp,vm',vi',sm',si',?_⟩
    intro i hi
    dsimp only
    by_cases h : i = V.card-1
    · rw [if_pos h,if_neg hi.ne,if_pos (by omega),h,hb]
      exact he
    · rw [if_neg h,if_neg hi.ne,if_neg (by omega)]
      exact hs i (by omega)

/-- Close a spanning walk. All chosen sums are distinct residues because
they lie in one half-open interval of length p. -/
theorem full_walk {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (bad : Bad k p x)
    {b : ℤ} {S : Finset ℤ} (w : Walk k p x b (Finset.Ico 0 (2*k)) S)
    (hn : x b + x k ∉ S)
    (hw : ∀ y ∈ insert (x b + x k) S, fine k x 0 ≤ y ∧ y < fine k x 0 + p) : False := by
  have hk := h.hk
  have hp := h.hp
  have ht := walk_sequence w
  rw [Int.card_Ico,sub_zero] at ht
  obtain ⟨v,s,hpos,hfirst,hlast,vm,vi,sm,si,hs⟩ := ht
  obtain ⟨em,ei⟩ := walk_append sm si hn
  rw [show (2*k).toNat-1+1 = (2*k).toNat by omega] at em ei
  let f (i : Fin (2*k).toNat) := x (v i.val)
  let e (i : Fin (2*k).toNat) := if i.val = (2*k).toNat-1 then x b + x k else s i.val
  have hinj : Function.Injective (fun i => (f i : ZMod p.toNat)) := by
    intro i j he
    have hi := mem_Ico.mp (vm i.val i.isLt)
    have hj := mem_Ico.mp (vm j.val j.isLt)
    rcases lt_trichotomy (v i.val) (v j.val) with hl | hq | hl
    · exact (h.inj hl (by omega) he).elim
    · exact Fin.ext (vi _ _ i.isLt j.isLt hq)
    · exact (h.inj hl (by omega) he.symm).elim
  have edge (i : Fin (2*k).toNat) :
      ((f i + f (finRotate _ i) : ℤ) : ZMod p.toNat) = (e i : ZMod p.toNat) := by
    have : NeZero (2*k).toNat := ⟨by omega⟩
    unfold f e
    rw [finRotate_apply,Fin.val_add_eq_ite,Fin.val_one',
      Nat.mod_eq_of_lt (by omega : 1 < (2*k).toNat)]
    by_cases hi : i.val = (2*k).toNat-1
    · rw [if_pos (by omega),if_pos hi,show i.val+1-(2*k).toNat = 0 by omega,hi,hfirst,hlast]
    · rw [if_neg (by omega),if_neg hi]
      rcases hs i.val (by omega) with hh|hh
      · rw [hh]
      · have hp0 : (p : ZMod p.toNat) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [Int.toNat_of_nonneg (by omega)])
        rw [hh,Int.cast_add _ p,hp0,add_zero]
  apply bad f (fun i => ⟨v i.val,rfl⟩) hinj
  intro i j he
  dsimp only at he
  rw [edge,edge] at he
  have hi := hw (e i) (em _ i.isLt)
  have hj := hw (e j) (em _ j.isLt)
  have hd : (p.toNat : ℤ) ∣ e i - e j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,he,sub_self]
  rw [Int.toNat_of_nonneg (by omega)] at hd
  have heq := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega))
  exact Fin.ext (ei _ _ i.isLt j.isLt heq)

end SunGap

/-! ## Extending a local repair to the entire cycle -/

namespace SunGap
open Finset

private theorem next_fine_free {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (hm : ¬hit k x (coarse p x 1)) {r : ℤ} {S : Finset ℤ}
    (hs : ∀ y ∈ S, y = coarse p x 1 ∨ (fine k x 0 ≤ y ∧ y ≤ fine k x (2*r)))
    {j : ℤ} (hj : 2*r < j) : fine k x j ∉ S := by
  intro hy
  rcases hs _ hy with he | he
  · exact hm ⟨j,he⟩
  · exact (h.fm hj).not_ge he.2

/-- After a repaired segment, append alternating labels from the two halves.
    The two new sums are consecutive fine sums strictly beyond the old block. -/
private theorem extend_block {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (hm : ¬hit k x (coarse p x 1)) {r : ℤ} (hr : 2 ≤ r) (hlt : r+1 < k)
    {S : Finset ℤ} (w : Walk k p x (k+r) (block k r) S)
    (hs : ∀ y ∈ S, y = coarse p x 1 ∨ (fine k x 0 ≤ y ∧ y ≤ fine k x (2*r))) :
    ∃ T, Walk k p x (k+(r+1)) (block k (r+1)) T ∧
      ∀ y ∈ T, y = coarse p x 1 ∨ (fine k x 0 ≤ y ∧ y ≤ fine k x (2*(r+1))) := by
  have w1 := w.step (r+1) (fine k x (2*r+1))
    (by simp only [block,mem_union,mem_Icc]; omega)
    (next_fine_free h hm hs (by omega))
    (.inl (by rw [f1,add_comm r k,add_comm (x _)]))
  have w2 := w1.step (k+(r+1)) (fine k x (2*(r+1)))
    (by simp only [mem_insert,block,mem_union,mem_Icc]; omega)
    (by
      rw [mem_insert]
      exact not_or.mpr ⟨(h.fm (show 2*r+1 < 2*(r+1) by omega)).ne',
        next_fine_free h hm hs (by omega)⟩)
    (.inl (by rw [f0,add_comm (r+1) k]))
  have hblock : insert (k+(r+1)) (insert (r+1) (block k r)) = block k (r+1) := by
    ext a
    simp only [mem_insert, block, mem_union, mem_Icc]
    omega
  rw [hblock] at w2
  refine ⟨_,w2,?_⟩
  intro y hy
  simp only [mem_insert] at hy
  rcases hy with rfl | rfl | hy
  · exact .inr ⟨h.fm.monotone (by omega), le_rfl⟩
  · exact .inr ⟨h.fm.monotone (by omega), h.fm.monotone (by omega)⟩
  · exact (hs y hy).imp_right fun hy => ⟨hy.1,hy.2.trans (h.fm.monotone (by omega))⟩

/-- A repaired walk extends through the remaining columns and closes
    with the last fine sum. Every representative lies in [F₀,F₀+p). -/
theorem blocked {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (bad : Bad k p x)
    (hm : ¬hit k x (coarse p x 1)) : Blocked k p x := by
  intro r hr hrk S w hs
  have hk := h.hk
  induction hd : (k-1-r).toNat generalizing r S with
  | succ d ih =>
    obtain ⟨T,wt,ht⟩ := extend_block h hm hr (by omega) w hs
    exact ih (r+1) (by omega) (by omega) T wt ht (by omega)
  | zero =>
    have he : r+1 = k := by omega
    have hu : fine k x (2*k) = fine k x 0 + p := by
      have hzero : fine k x 0 = x 0 + x k := by simpa using f0 k x 0
      rw [f0,show k+k = 0+2*k by omega,h.period,hzero]
      omega
    have hc : x (k+r) + x k = fine k x (2*r+1) := by
      rw [f1,he,add_comm r k,add_comm]
    have hall : block k r = Ico 0 (2*k) := by
      ext a
      simp only [block,mem_union,mem_Icc,mem_Ico]
      omega
    rw [hall] at w
    apply full_walk h bad w
    · rw [hc]
      exact next_fine_free h hm hs (by omega)
    · intro y hy
      rw [hc,mem_insert] at hy
      rw [← hu]
      rcases hy with rfl | hy
      · exact ⟨h.fm.monotone (by omega), h.fm (by omega)⟩
      rcases hs y hy with rfl | hy
      · have hm1 := h.mono (show (2 : ℤ) < k by omega)
        have hm2 := h.mono (show k < 2+2*k by omega)
        rw [h.period] at hm2
        rw [hu]
        unfold fine coarse
        norm_num
        omega
      exact ⟨hy.1, hy.2.trans_lt (h.fm (by omega))⟩

end SunGap

/-! ## The first two columns -/

namespace SunGap
open Finset

private theorem start_finish {k p : ℤ} {x : ℤ → ℤ} (B : Blocked k p x) (hk : 3 ≤ k)
    {V S : Finset ℤ} (w : Walk k p x (k+2) V S)
    (hv : V = block k 2)
    (hs : ∀ y ∈ S, y = x 0+x 2+p ∨ (x 0+x k ≤ y ∧ y ≤ x 2+x (k+2))) : False := by
  rw [hv] at w
  apply B 2 le_rfl (by omega) _ w
  simpa [fine,coarse,add_comm] using hs

/-- The path v₀ u₀ u₂ v₁ u₁ v₂ forces the two gaps in column one to agree. -/
theorem start1 {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (B : Blocked k p x) :
    gap x 1 = gap x (k+1) := by
  have hk := h.hk
  have u := h.mono (show (0:ℤ) < 1 by decide)
  have v := h.mono (show (1:ℤ) < 2 by decide)
  have s := h.mono (show k < k+1 by omega)
  have t := h.mono (show k+1 < k+2 by omega)
  have z := h.mono (show k+2 < 0+2*k by omega)
  rw [h.period] at z
  by_contra he
  unfold gap at he
  rw [show (1:ℤ)+1=2 by rfl,show k+1+1=k+2 by omega] at he
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 0 (x k+x 0) (by simp; omega) (by simp) (.inl rfl)
  have w := w.step 2 (x 0+x 2+p) (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+1) (x 2+x (k+1)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 1 (x (k+1)+x 1) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+2) (x 1+x (k+2)) (by simp; omega) (by simp; omega) (.inl rfl)
  refine start_finish B hk w ?_ ?_
  · ext i; simp [block]; omega
  · intro y hy; simp at hy; omega

/-- The path v₀ u₁ v₁ u₂ u₀ v₂ then equates columns zero and one. -/
theorem start2 {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (B : Blocked k p x)
    (e0 : gap x 0 = gap x k) (e1 : gap x 1 = gap x (k+1)) :
    gap x 0 = gap x 1 := by
  have hk := h.hk
  have u := h.mono (show (0:ℤ) < 1 by decide)
  have v := h.mono (show (1:ℤ) < 2 by decide)
  have s := h.mono (show k < k+1 by omega)
  have t := h.mono (show k+1 < k+2 by omega)
  have z := h.mono (show k+2 < 0+2*k by omega)
  rw [h.period] at z
  by_contra he
  unfold gap at he e0 e1
  rw [zero_add] at he e0
  rw [show (1:ℤ)+1=2 by rfl] at he e1
  rw [show k+1+1=k+2 by omega] at e1
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 1 (x k+x 1) (by simp; omega) (by simp) (.inl rfl)
  have w := w.step (k+1) (x 1+x (k+1)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 2 (x (k+1)+x 2) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 0 (x 2+x 0+p) (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+2) (x 0+x (k+2)) (by simp; omega) (by simp; omega) (.inl rfl)
  refine start_finish B hk w ?_ ?_
  · ext i; simp [block]; omega
  · intro y hy; simp at hy; omega

end SunGap

/-! ## Matching the shorter gaps by counting over one period -/

namespace SunGap
open Finset

private theorem pin_last (f : ℤ → ℕ) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Ico a (b+1), f i = (∑ i ∈ Ico a b, f i) + f b := by
  have he : Ico a (b+1) = insert b (Ico a b) := by
    ext x
    simp only [mem_insert, mem_Ico]
    omega
  rw [he, sum_insert (by simp), add_comm]

private theorem pin_pairs (f : ℤ → ℕ) {n : ℤ} (hn : 0 ≤ n) :
    ∑ i ∈ Ico 0 (2*n), f i = ∑ i ∈ Ico 0 n, (f (2*i) + f (2*i+1)) := by
  induction n, hn using Int.leInduction with
  | base => simp
  | succ n hn ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,
        pin_last f (by omega), pin_last f (by omega), ih, pin_last _ hn, add_assoc]

/-- Every translate of a full period has the same sum. -/
private theorem pin_period (f : ℤ → ℕ) {n : ℤ} (hn : 0 < n)
    (hp : ∀ i, f (i+n) = f i) (a : ℤ) :
    ∑ i ∈ Ico a (a+n), f i = ∑ i ∈ Ico 0 n, f i := by
  have step (t : ℤ) : ∑ i ∈ Ico (t+1) (t+1+n), f i = ∑ i ∈ Ico t (t+n), f i := by
    have he : Ico t (t+n) = insert t (Ico (t+1) (t+n)) :=
      (insert_Ico_add_one_left_eq_Ico (by omega)).symm
    rw [show t+1+n = t+n+1 by omega, pin_last f (by omega), hp, he,
      sum_insert (by simp), add_comm]
  induction a using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ t _ ih => exact (step t).trans ih
  | pred t _ ih =>
    have h := step (t-1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

private theorem pin_count {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (l a : ℤ) :
    ((Ico l (l+4*k)).filter fun i => gap (fine k x) i < a).card =
      ((Ico 0 (4*k)).filter fun i => gap (coarse p x) i < a).card := by
  have hk := h.hk
  let s (t : ℤ) : ℕ := if t < a then 1 else 0
  have gp (i : ℤ) : s (gap x (i+2*k)) = s (gap x i) := by
    unfold gap
    rw [show i+2*k+1 = i+1+2*k by omega, h.period, h.period, add_sub_add_right_eq_sub]
  have fp (i : ℤ) : s (gap (fine k x) (i+4*k)) = s (gap (fine k x) i) := by
    unfold gap
    rw [show i+4*k+1 = i+1+4*k by omega, h.fp, h.fp, add_sub_add_right_eq_sub]
  have shift (b : ℤ) : (∑ i ∈ Ico 0 (2*k), s (gap x (i+b))) =
      ∑ i ∈ Ico 0 (2*k), s (gap x i) := by
    rw [sum_Ico_add' (fun i => s (gap x i)), zero_add, add_comm (2*k)]
    exact pin_period _ (by omega) gp b
  have fe (i : ℤ) : gap (fine k x) (2*i) = gap x i := by
    unfold gap
    rw [f1,f0]
    omega
  have fo (i : ℤ) : gap (fine k x) (2*i+1) = gap x (i+k) := by
    unfold gap
    rw [show 2*i+1+1 = 2*(i+1) by omega, f0, f1,
      show i+1+k = i+k+1 by omega]
    omega
  have ce (i : ℤ) : gap (coarse p x) (2*i) = gap x (i+1) := by
    unfold gap
    rw [e1,e0,show i+1+1 = i+2 by omega]
    omega
  have co (i : ℤ) : gap (coarse p x) (2*i+1) = gap x i := by
    unfold gap
    rw [show 2*i+1+1 = 2*(i+1) by omega,e0,e1,show i+1+1 = i+2 by omega]
    omega
  rw [card_filter,card_filter]
  change ∑ i ∈ Ico l (l+4*k), s (gap (fine k x) i) =
    ∑ i ∈ Ico 0 (4*k), s (gap (coarse p x) i)
  rw [pin_period _ (by omega) fp, show 4*k = 2*(2*k) by omega,
      pin_pairs (n := 2*k) _ (by omega), pin_pairs (n := 2*k) _ (by omega)]
  simp only [fe,fo,ce,co,sum_add_distrib]
  rw [shift,shift]

/-- Both endpoints of any sufficiently short coarse gap appear in the fine list. -/
private theorem pin_endpoints {k p : ℤ} {x : ℤ → ℤ}
    (G : ∀ i, hit k x (coarse p x (2*i)))
    (L : ∀ i, ¬hit k x (coarse p x (2*i+1)) →
      gap x i = gap x (i+1) ∧ gap x 0 ≤ gap x i)
    {j : ℤ} (hj : gap (coarse p x) j < gap x 0) :
    hit k x (coarse p x j) ∧ hit k x (coarse p x (j+1)) := by
  obtain ⟨i, rfl|rfl⟩ : ∃ i, j = 2*i ∨ j = 2*i+1 := ⟨j/2, by omega⟩
  · refine ⟨G i, ?_⟩
    by_contra hm
    obtain ⟨he,hle⟩ := L i hm
    unfold gap at he hle hj
    rw [e1,e0] at hj
    rw [show i+1+1 = i+2 by omega] at he
    omega
  · rw [show 2*i+1+1 = 2*(i+1) by omega]
    refine ⟨?_,G (i+1)⟩
    by_contra hm
    have hle := (L i hm).2
    unfold gap at hle hj
    rw [show 2*i+1+1 = 2*(i+1) by omega,e0,e1,show i+1+1 = i+2 by omega] at hj
    omega

/-- Inject short coarse gaps into short fine gaps by matching their left
endpoints. Equality of the two counts makes the map surjective. -/
private theorem pin_surj {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (G : ∀ i, hit k x (coarse p x (2*i)))
    (L : ∀ i, ¬hit k x (coarse p x (2*i+1)) →
      gap x i = gap x (i+1) ∧ gap x 0 ≤ gap x i)
    {l : ℤ} (hl : fine k x l = coarse p x 0) :
    ∀ j ∈ Ico l (l+4*k), gap (fine k x) j < gap x 0 →
      ∃ i, gap (coarse p x) i < gap x 0 ∧ fine k x j = coarse p x i := by
  let S := (Ico 0 (4*k)).filter fun i => gap (coarse p x) i < gap x 0
  let T := (Ico l (l+4*k)).filter fun j => gap (fine k x) j < gap x 0
  have pick : ∀ i ∈ S, ∃ j ∈ T, fine k x j = coarse p x i := by
    intro i hi
    obtain ⟨hI,hg⟩ := mem_filter.mp hi
    obtain ⟨hi0,hik⟩ := mem_Ico.mp hI
    obtain ⟨⟨j,hj⟩,⟨r,hr⟩⟩ := pin_endpoints G L hg
    have hlt : j < r := h.fm.lt_iff_lt.mp (by rw [hj,hr]; exact h.em (by omega))
    refine ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,?_⟩,hj⟩
    · apply h.fm.le_iff_le.mp
      rw [hl,hj]
      exact h.em.monotone hi0
    · apply h.fm.lt_iff_lt.mp
      rw [hj,h.fp,hl,← h.ep 0,zero_add]
      exact h.em hik
    · have hle : fine k x (j+1) ≤ fine k x r := h.fm.monotone (by omega)
      unfold gap at hg ⊢
      omega
  choose! f hf he using pick
  have hinj : Set.InjOn f ↑S := by
    intro i hi j hj hij
    apply h.em.injective
    rw [← he i hi,← he j hj,hij]
  have hsurj := surjOn_of_injOn_of_card_le f
    (show Set.MapsTo f ↑S ↑T from fun i hi => hf i hi) hinj
    (pin_count h l (gap x 0)).le
  intro j hj hg
  obtain ⟨i,hi,heq⟩ := hsurj (show j ∈ T from mem_filter.mpr ⟨hj,hg⟩)
  exact ⟨i,(mem_filter.mp hi).2,by rw [← heq,he i hi]⟩

/-- For a missed odd term minimizing its adjacent gap, the surrounding
even terms are consecutive in the fine sequence. -/
theorem pinned {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (G : ∀ i, hit k x (coarse p x (2*i)))
    (L : ∀ i, ¬hit k x (coarse p x (2*i+1)) →
      gap x i = gap x (i+1) ∧ gap x 0 ≤ gap x i)
    (M : ¬hit k x (coarse p x 1)) :
    ∃ l, fine k x l = coarse p x 0 ∧ fine k x (l+1) = coarse p x 2 := by
  have hk := h.hk
  obtain ⟨l,hl⟩ : hit k x (coarse p x 0) := by simpa using G 0
  obtain ⟨u,hu⟩ : hit k x (coarse p x 2) := by simpa using G 1
  have hg : gap x 0 = gap x (0+1) := (L 0 (by simpa using M)).1
  have h0 : gap (coarse p x) 0 = gap x 0 := by
    norm_num [gap,coarse] at hg ⊢
    omega
  have h1 : gap (coarse p x) 1 = gap x 0 := by
    norm_num [gap,coarse]
  have hlu : l < u := h.fm.lt_iff_lt.mp (by rw [hl,hu]; exact h.em (by decide))
  have hut : u < l+4*k := by
    apply h.fm.lt_iff_lt.mp
    rw [hu,h.fp,hl,← h.ep 0]
    exact h.em (by omega)
  -- A short fine gap here would correspond to one of the two coarse
  -- gaps in the interval, but both have exactly the threshold length.
  have long (j : ℤ) (hj : l ≤ j) (hj' : j < u) : gap x 0 ≤ gap (fine k x) j := by
    by_contra! hsmall
    obtain ⟨i,hi,he⟩ := pin_surj h G L hl j
      (mem_Ico.mpr ⟨hj,hj'.trans hut⟩) hsmall
    have hi0 : 0 ≤ i := h.em.le_iff_le.mp (by rw [← hl,← he]; exact h.fm.monotone hj)
    have hi2 : i < 2 := h.em.lt_iff_lt.mp (by rw [← he,← hu]; exact h.fm hj')
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> omega
  refine ⟨l,hl,?_⟩
  by_cases e : l+1 = u
  · rw [e,hu]
  -- A second fine gap forces the missing midpoint to occur.
  have hfirst := long l le_rfl hlu
  have hsecond := long (l+1) (by omega) (by omega)
  have hle : fine k x (l+1+1) ≤ fine k x u := h.fm.monotone (by omega)
  exfalso
  apply M
  refine ⟨l+1,?_⟩
  unfold gap at h0 h1 hfirst hsecond
  norm_num at h0 h1 hfirst hsecond
  omega

end SunGap

/-! ## Centering the lift at a minimum missed gap -/

namespace SunGap
variable {k p : ℤ} {x : ℤ → ℤ}
def shift (x : ℤ → ℤ) (i j : ℤ) := x (i+j)
theorem Lift.shift (h : Lift k p x) (i : ℤ) : Lift k p (SunGap.shift x i) := by
  refine ⟨h.hk,h.hp,h.odd,?_,?_⟩
  · intro j l lt
    exact h.mono (show i+j < i+l by omega)
  · intro j
    unfold SunGap.shift
    rw [←add_assoc,h.period]
theorem Bad.shift (b : Bad k p x) (i : ℤ) : Bad k p (SunGap.shift x i) := by
  intro f hf
  apply b f
  intro j
  obtain ⟨l,hl⟩ := hf j
  exact ⟨i+l,hl⟩

theorem Bad.flip (b : Bad k p x) : Bad k p (rev x) := by
  intro f hf hi hs
  apply b (fun j => -f j)
  · intro j
    obtain ⟨l,hl⟩ := hf j
    exact ⟨2-l,by rw [hl,rev,neg_neg]⟩
  · intro i j he
    simp only [Int.cast_neg,neg_inj] at he
    exact hi he
  · intro i j he
    simp only [←neg_add,Int.cast_neg,neg_inj] at he
    exact hs he

theorem gap_shift (i j : ℤ) : gap (shift x i) j = gap x (i+j) := by
  simp [shift,gap,add_assoc]
theorem miss_shift (i j : ℤ) (hm : ¬hit k (shift x i) (coarse p (shift x i) (2*j+1))) :
    ¬hit k x (coarse p x (2*(i+j)+1)) := by
  rintro ⟨l,hl⟩
  apply hm
  refine ⟨l-2*i,?_⟩
  rw [e1] at hl ⊢
  unfold fine at hl
  unfold fine shift
  rw [show i+((l-2*i+1)/2) = (l+1)/2 by omega,
      show i+((l-2*i)/2+k) = l/2+k by omega,hl,add_assoc i j 2]
theorem miss_zero (i : ℤ) (hm : ¬hit k x (coarse p x (2*i+1))) :
    ¬hit k (shift x i) (coarse p (shift x i) 1) := by
  rintro ⟨l,hl⟩
  apply hm
  refine ⟨l+2*i,?_⟩
  rw [e1]
  change fine k (shift x i) l = shift x i 0 + shift x i 2 + p at hl
  unfold fine shift at hl
  unfold fine
  rw [show (l+2*i+1)/2 = i+((l+1)/2) by omega,
      show (l+2*i)/2+k = i+(l/2+k) by omega]
  simpa only [add_zero] using hl

def Initial (k p : ℤ) := ∀ y : ℤ → ℤ, Lift k p y → Bad k p y →
  ¬hit k y (coarse p y 1) → Regular k y 2 (gap y 0)

/-- Center a counterexample at a missed midpoint of minimum gap. -/
theorem center (h : Lift k p x) (b : Bad k p x) (init : Initial k p)
    (mis : ∃ i, ¬hit k x (coarse p x (2*i+1))) :
    ∃ (y : ℤ → ℤ) (a J : ℤ), Lift k p y ∧ Bad k p y ∧
    ¬hit k y (coarse p y 1) ∧ Regular k y 2 a ∧ 0 < a ∧
    2 ≤ J ∧ J < k ∧ Mid k p y J a := by
  classical
  have P : ∃ t : ℕ, ∃ i, ¬hit k x (coarse p x (2*i+1)) ∧ (gap x i).toNat = t := by
    obtain ⟨i,hi⟩ := mis
    exact ⟨_,i,hi,rfl⟩
  obtain ⟨i,hi,he⟩ := Nat.find_spec P
  let y := shift x i
  have H : Lift k p y := h.shift i
  have B : Bad k p y := b.shift i
  have M := miss_zero i hi
  have U := init y H B M
  have L (j : ℤ) (hj : ¬hit k y (coarse p y (2*j+1))) :
      gap y j = gap y (j+1) ∧ gap y 0 ≤ gap y j := by
    have V := init (shift y j) (H.shift j) (B.shift j) (miss_zero j hj)
    have hv := (V 1 (by decide) (by decide)).1
    rw [gap_shift (x := y) j 1,gap_shift (x := y) j 0,add_zero] at hv
    have hh := Nat.find_min' P (m := (gap x (i+j)).toNat) ⟨_,miss_shift i j hj,rfl⟩
    rw [← he] at hh
    refine ⟨hv.symm,?_⟩
    unfold y
    rw [gap_shift,gap_shift,add_zero]
    have hl := h.mono (show i+j < i+j+1 by omega)
    unfold gap at hh ⊢
    omega
  obtain ⟨l,h0,h1⟩ := pinned H (seam H B) L M
  have hk := H.hk
  have pos := H.mono (show 0 < (0:ℤ)+1 by decide)
  have heq := (U 1 (by decide) (by decide)).1
  have foo : coarse p y 1 = fine k y l + gap y 0 ∧
      fine k y (l+1) = fine k y l + 2 * gap y 0 := by
    change fine k y l = coarse p y 0 at h0
    change fine k y (l+1) = coarse p y 2 at h1
    rw [h0,h1]
    norm_num [coarse,gap] at heq ⊢
    omega
  have lt0 : fine k y (2*2) < coarse p y 1 := by
    rw [f0]
    have tmp := H.mono (show 2+k < 0+2*k by omega)
    rw [H.period] at tmp
    change y 2 + y (2+k) < y 0 + y 2 + p
    omega
  have lt1 : coarse p y 1 < fine k y (2*k) := by
    rw [f0, show k+k=0+2*k by omega,H.period]
    have tmp := H.mono (show 2<k by omega)
    change y 0 + y 2 + p < y k + (y 0+p)
    omega
  have hl : 4 ≤ l := by
    by_contra! hlt
    have := H.fm.monotone (show l+1 ≤ 2*2 by omega)
    unfold gap at foo
    omega
  have hu : l < 2*k := by
    by_contra! hlt
    have := H.fm.monotone hlt
    unfold gap at foo
    omega
  refine ⟨y,gap y 0,l/2,H,B,M,U,sub_pos.mpr pos,by omega,by omega,?_⟩
  generalize heJ : l/2 = J
  by_cases ev : l=2*J
  · left
    rw [←ev]
    refine ⟨?_,foo.1⟩
    have hf := foo.2
    rw [show l+1=2*J+1 by omega,f1,ev,f0] at hf
    unfold gap at hf ⊢
    omega
  · right
    have hv : l=2*J+1 := by omega
    rw [←hv]
    refine ⟨?_,foo.1⟩
    have hf := foo.2
    rw [show l+1=2*(J+1) by omega, f0,hv,f1,
        show J+1+k=k+J+1 by omega,show J+k=k+J by omega] at hf
    unfold gap at hf ⊢
    omega

end SunGap

/-! ## Extending the repair by two columns at a time -/

namespace SunGap
open Finset

private theorem pp_Z (k : ℤ) (x : ℤ → ℤ) (j : ℤ) :
    fine k x (2*j) = x j + x (k+j) := by
  rw [f0, add_comm j k]

/-- Auxiliary path through columns 0,...,m, ending just before the
last column in the second row. Only a gap below its largest cross sum
is needed for propagation. -/
private def PP (k p : ℤ) (x : ℤ → ℤ) (m a : ℤ) : Prop :=
  ∃ S, Walk k p x (k+(m-1)) (block k m) S ∧
    ∀ y ∈ S, y = coarse p x 1 ∨ (fine k x 0 ≤ y ∧
      (y ≤ fine k x (2*m)-a ∨ y = fine k x (2*m)))

private theorem pp_base2 {k p a : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (ha : 0 < a) (lt : fine k x (2*2) < coarse p x 1)
    (u : Regular k x 2 a) : PP k p x 2 a := by
  have hk := h.hk
  have h0 := u 0 (by decide) (by decide)
  have h1 := u 1 (by decide) (by decide)
  norm_num [PairUniform,gap,add_assoc] at h0 h1
  rw [pp_Z] at lt
  norm_num [coarse] at lt
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 0 (x k+x 0)
    (by simp; omega) (by simp) (.inl rfl)
  have w := w.step 2 (x 0+x 2+p)
    (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+2) (x 2+x (k+2))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 1 (x (k+2)+x 1)
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+1) (x 1+x (k+1))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have hv : insert (k+1) (insert 1 (insert (k+2) (insert 2 (insert 0 ({k}))))) = block k 2 := by
    ext i
    simp [block]
    omega
  rw [hv] at w
  refine ⟨_,w,?_⟩
  intro y hy
  simp at hy
  rw [pp_Z]
  norm_num [fine,coarse]
  omega

private theorem pp_base3 {k p a : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (hk3 : 3 < k) (ha : 0 < a) (lt : fine k x (2*3) < coarse p x 1)
    (u : Regular k x 3 a) : PP k p x 3 a := by
  have hk := h.hk
  have h0 := u 0 (by decide) (by decide)
  have h1 := u 1 (by decide) (by decide)
  have h2 := u 2 (by decide) (by decide)
  norm_num [PairUniform,gap,add_assoc] at h0 h1 h2
  rw [pp_Z] at lt
  norm_num [coarse] at lt
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 0 (x k+x 0)
    (by simp; omega) (by simp) (.inl rfl)
  have w := w.step 2 (x 0+x 2+p)
    (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+1) (x 2+x (k+1))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 1 (x (k+1)+x 1)
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+3) (x 1+x (k+3))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 3 (x (k+3)+x 3)
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+2) (x 3+x (k+2))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have hv : insert (k+2) (insert 3 (insert (k+3) (insert 1 (insert (k+1) (insert 2 (insert 0 ({k}))))))) = block k 3 := by
    ext i
    simp [block]
    omega
  rw [hv] at w
  refine ⟨_,w,?_⟩
  intro y hy
  simp at hy
  rw [pp_Z]
  norm_num [fine,coarse]
  omega

private theorem pp_exception {k p a : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (hk3 : 3 < k) (B : Blocked k p x) (ha : 0 < a)
    (lt : fine k x (2*3) < coarse p x 1) (u : Regular k x 2 a)
    (hu : gap x 2 = a) (hn : gap x (k+2) ≠ a) :
    gap x (k+2) = 2*a := by
  by_contra he
  have hd := h.mono (show k+2 < k+3 by omega)
  norm_num [gap,add_assoc] at he hu hn
  have hk := h.hk
  have h0 := u 0 (by decide) (by decide)
  have h1 := u 1 (by decide) (by decide)
  norm_num [PairUniform,gap,add_assoc] at h0 h1
  rw [pp_Z] at lt
  norm_num [coarse] at lt
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 2 (x k+x 2)
    (by simp; omega) (by simp) (.inl rfl)
  have w := w.step 0 (x 2+x 0+p)
    (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+1) (x 0+x (k+1))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 3 (x (k+1)+x 3)
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+2) (x 3+x (k+2))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 1 (x (k+2)+x 1)
    (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+3) (x 1+x (k+3))
    (by simp; omega) (by simp; omega) (.inl rfl)
  have hv : insert (k+3) (insert 1 (insert (k+2) (insert 3 (insert (k+1) (insert 0 (insert 2 ({k}))))))) = block k 3 := by
    ext i
    simp [block]
    omega
  rw [hv] at w
  apply B 3 (by decide) (by omega) _ w
  intro y hy
  simp at hy
  rw [pp_Z]
  norm_num [fine,coarse]
  omega


/-- Append the columns m+2 and m+1 in reverse order. -/
private theorem pp_add_two {k p a m : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (hm : 2 ≤ m) (hk : m+2 < k) (ha : 0 < a)
    (lt : fine k x (2*(m+2)) < coarse p x 1)
    (u : Regular k x (m+2) a) (prev : PP k p x m a) : PP k p x (m+2) a := by
  obtain ⟨S,w,hs⟩ := prev
  have hb := h.fm.monotone (show 0 ≤ 2*m by omega)
  simp only [pp_Z] at hb hs lt
  have h0 := (u (m-1) (by omega) (by omega)).2
  obtain ⟨h1,h2⟩ := u m (by omega) (by omega)
  obtain ⟨h3,h4⟩ := u (m+1) (by omega) (by omega)
  unfold gap at h0 h1 h2 h3 h4
  rw [show k+(m-1)+1 = k+m by omega] at h0
  rw [add_assoc] at h2
  rw [show m+1+1 = m+2 by omega] at h3
  rw [show k+(m+1)+1 = k+(m+2) by omega] at h4
  have free (y : ℤ) (hl : x m+x (k+m) < y) (hu : y ≤ x (m+2)+x (k+(m+2))) :
      y ∉ S := by
    intro hy
    have := hs y hy
    omega
  have w := w.step (m+2) (x (k+(m-1))+x (m+2))
    (by simp only [block, mem_union, mem_Icc]; omega)
    (free (x (k+(m-1))+x (m+2)) (by omega) (by omega)) (.inl rfl)
  have w := w.step (k+(m+2)) (x (m+2)+x (k+(m+2)))
    (by simp only [block, mem_insert, mem_union, mem_Icc]; omega)
    (by simp only [mem_insert, not_or]; exact ⟨by omega, free (x (m+2)+x (k+(m+2))) (by omega) (by omega)⟩) (.inl rfl)
  have w := w.step (m+1) (x (k+(m+2))+x (m+1))
    (by simp only [block, mem_insert, mem_union, mem_Icc]; omega)
    (by simp only [mem_insert, not_or]; exact ⟨by omega, ⟨by omega, free (x (k+(m+2))+x (m+1)) (by omega) (by omega)⟩⟩) (.inl rfl)
  have w := w.step (k+(m+1)) (x (m+1)+x (k+(m+1)))
    (by simp only [block, mem_insert, mem_union, mem_Icc]; omega)
    (by simp only [mem_insert, not_or]; exact ⟨by omega, ⟨by omega, ⟨by omega, free (x (m+1)+x (k+(m+1))) (by omega) (by omega)⟩⟩⟩) (.inl rfl)
  have hv : (insert (k+(m+1)) (insert (m+1) (insert (k+(m+2)) (insert (m+2) (block k m))))) = block k (m+2) := by
    ext i
    simp only [block, mem_insert, mem_union, mem_Icc]
    omega
  rw [hv] at w
  nth_rw 1 [show k+(m+1) = k+(m+2-1) by omega] at w
  refine ⟨_,w,?_⟩
  intro y hy
  rw [pp_Z]
  simp only [mem_insert] at hy
  rcases hy with rfl|rfl|rfl|rfl|hy
  all_goals first | omega | have := hs y hy; omega


private theorem pp_build {k p a m : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (hm : 2 ≤ m) (hk : m < k) (ha : 0 < a)
    (lt : fine k x (2*m) < coarse p x 1)
    (u : Regular k x m a) : PP k p x m a := by
  generalize he : (m-2).toNat = n
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases h2 : m = 2
    · subst m
      exact pp_base2 h ha lt u
    by_cases h3 : m = 3
    · subst m
      exact pp_base3 h hk ha lt u
    have prev : PP k p x (m-2) a := ih (m-2-2).toNat (by omega) (by omega) (by omega)
      ((h.fm (show 2*(m-2) < 2*m by omega)).trans lt)
      (fun i hi hi' => u i hi (by omega)) rfl
    have eq : m-2+2 = m := by omega
    rw [← eq]
    apply pp_add_two h (by omega) (by omega) ha
    · rwa [eq]
    · rwa [eq]
    · exact prev

/-- Extending the auxiliary path by the next column forces the first
gap of that column to be a. -/
private theorem pp_first {k p a m : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (B : Blocked k p x)
    (hm : 2 ≤ m) (hk : m+1 < k) (ha : 0 < a)
    (lt : fine k x (2*(m+1)) < coarse p x 1)
    (u : Regular k x m a) : gap x m = a := by
  by_contra hn
  obtain ⟨S,w,hs⟩ := pp_build h hm (by omega) ha
    ((h.fm (show 2*m < 2*(m+1) by omega)).trans lt) u
  have hb := h.fm.monotone (show 0 ≤ 2*m by omega)
  simp only [pp_Z] at hb hs lt
  have hd := (u (m-1) (by omega) (by omega)).2
  unfold gap at hd hn
  rw [show k+(m-1)+1 = k+m by omega] at hd
  have hc := h.mono (show m < m+1 by omega)
  have he := h.mono (show k+m < k+(m+1) by omega)
  have w := w.step (m+1) (x (k+(m-1))+x (m+1))
    (by simp only [block, mem_union, mem_Icc]; omega)
    (by intro hy; have := hs _ hy; omega) (.inl rfl)
  have w := w.step (k+(m+1)) (x (m+1)+x (k+(m+1)))
    (by simp only [block, mem_insert, mem_union, mem_Icc]; omega)
    (by rw [mem_insert]; rintro (e|hy); · omega
        have := hs _ hy
        omega) (.inl rfl)
  have hv : insert (k+(m+1)) (insert (m+1) (block k m)) = block k (m+1) := by
    ext i
    simp only [block, mem_insert, mem_union, mem_Icc]
    omega
  rw [hv] at w
  apply B (m+1) (by omega) hk _ w
  intro y hy
  rw [pp_Z]
  simp only [mem_insert] at hy
  rcases hy with rfl|rfl|hy
  · omega
  · have hb' := h.fm.monotone (show 0 ≤ 2*(m-1) by omega)
    rw [pp_Z] at hb'
    have := h.mono (show m-1 < m+1 by omega)
    omega
  · have := hs _ hy
    omega

/-- Starting with the auxiliary path one column earlier forces the
second gap of the next column. -/
private theorem pp_second {k p a m : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (B : Blocked k p x)
    (hm : 3 ≤ m) (hk : m+1 < k) (ha : 0 < a)
    (lt : fine k x (2*(m+1)) < coarse p x 1)
    (u : Regular k x m a) (hc : gap x m = a) : gap x (k+m) = a := by
  by_contra hn
  obtain ⟨S,w,hs⟩ := pp_build h (show 2 ≤ m-1 by omega) (by omega) ha
    ((h.fm (show 2*(m-1) < 2*(m+1) by omega)).trans lt)
    (fun i hi hi' => u i hi (by omega))
  have hb := h.fm.monotone (show 0 ≤ 2*(m-1) by omega)
  simp only [pp_Z] at hb hs lt
  have h0 := (u (m-1-1) (by omega) (by omega)).2
  obtain ⟨h1,h2⟩ := u (m-1) (by omega) (by omega)
  unfold gap at h0 h1 h2 hc hn
  rw [show k+(m-1-1)+1 = k+(m-1) by omega] at h0
  rw [show m-1+1 = m by omega] at h1
  rw [show k+(m-1)+1 = k+m by omega] at h2
  rw [add_assoc] at hn
  have hd := h.mono (show k+m < k+(m+1) by omega)
  have free (y : ℤ) (hl : x (m-1)+x (k+(m-1)) < y) (hu : y ≤ x (m+1)+x (k+(m+1))) :
      y ∉ S := by
    intro hy
    have := hs y hy
    omega
  have w := w.step (m+1) (x (k+(m-1-1))+x (m+1))
    (by simp only [block, mem_union, mem_Icc]; omega)
    (free (x (k+(m-1-1))+x (m+1)) (by omega) (by omega)) (.inl rfl)
  have w := w.step (k+m) (x (m+1)+x (k+m))
    (by simp only [block, mem_insert, mem_union, mem_Icc]; omega)
    (by simp only [mem_insert, not_or]; exact ⟨by omega, free (x (m+1)+x (k+m)) (by omega) (by omega)⟩) (.inl rfl)
  have w := w.step m (x (k+m)+x m)
    (by simp only [block, mem_insert, mem_union, mem_Icc]; omega)
    (by simp only [mem_insert, not_or]; exact ⟨by omega, ⟨by omega, free (x (k+m)+x m) (by omega) (by omega)⟩⟩) (.inl rfl)
  have w := w.step (k+(m+1)) (x m+x (k+(m+1)))
    (by simp only [block, mem_insert, mem_union, mem_Icc]; omega)
    (by simp only [mem_insert, not_or]; exact ⟨by omega, ⟨by omega, ⟨by omega, free (x m+x (k+(m+1))) (by omega) (by omega)⟩⟩⟩) (.inl rfl)
  have hv : (insert (k+(m+1)) (insert m (insert (k+m) (insert (m+1) (block k (m-1)))))) = block k (m+1) := by
    ext i
    simp only [block, mem_insert, mem_union, mem_Icc]
    omega
  rw [hv] at w
  apply B (m+1) (by omega) hk _ w
  intro y hy
  rw [pp_Z]
  simp only [mem_insert] at hy
  rcases hy with rfl|rfl|rfl|rfl|hy
  all_goals first | omega | have := hs y hy; omega


/-- Uniformity continues up to the pinned column unless the very first
extension has second gap twice as large as usual. -/
theorem propagate {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (B : Blocked k p x)
    (J a : ℤ) (hj : 2 ≤ J) (hu : J < k) (ha : 0 < a)
    (lt : fine k x (2*J) < coarse p x 1) (u : Regular k x 2 a) :
    Regular k x J a ∨ (3 ≤ J ∧ gap x 2 = a ∧ gap x (k+2) = 2*a) := by
  suffices H : ∀ m : ℤ, 2 ≤ m → m ≤ J →
      Regular k x m a ∨ (3 ≤ m ∧ gap x 2 = a ∧ gap x (k+2) = 2*a) from H J hj le_rfl
  intro m hm
  induction m, hm using Int.leInduction with
  | base => exact fun _ => .inl u
  | succ m hm ih =>
    intro hle
    rcases ih (by omega) with reg | ⟨hl,he,hf⟩
    · have hlt : fine k x (2*(m+1)) < coarse p x 1 :=
        (h.fm.monotone (show 2*(m+1) ≤ 2*J by omega)).trans_lt lt
      have hc := pp_first h B hm (by omega) ha hlt reg
      by_cases hd : gap x (k+m) = a
      · left
        intro i hi hi'
        rcases lt_or_eq_of_le (show i ≤ m by omega) with h'|rfl
        · exact reg _ hi h'
        · exact ⟨hc,hd⟩
      have he : m = 2 := by
        by_contra hn
        exact hd (pp_second h B (by omega) (by omega) ha hlt reg hc)
      subst m
      exact .inr ⟨by omega,hc,pp_exception h (by omega) B ha hlt reg hc hd⟩
    · exact .inr ⟨by omega,he,hf⟩

end SunGap

/-! ## Repairs through column four -/

namespace SunGap
open Finset
variable {k p : ℤ} {x : ℤ → ℤ}

private theorem four_finish (B : Blocked k p x) (hk : 4 < k)
    {V S : Finset ℤ} (w : Walk k p x (k+4) V S)
    (hv : V = block k 4)
    (hs : ∀ y ∈ S, y = x 0+x 2+p ∨ (x 0+x k ≤ y ∧ y ≤ x 4+x (k+4))) : False := by
  rw [hv] at w
  apply B 4 (by decide) hk _ w
  simpa [fine,coarse,add_comm] using hs

private theorem fourA (hk : 4 < k) (B : Blocked k p x) (a C D : ℤ)
    (ha : 0 < a) (hc : 0 < C) (hd : 0 < D)
    (u1 : x 1 = x 0 + a) (u2 : x 2 = x 0 + 2*a) (u3 : x 3 = x 0 + 3*a)
    (u4 : x 4 = x 0 + 3*a + C)
    (v1 : x (k+1) = x k + a) (v2 : x (k+2) = x k + 2*a)
    (v3 : x (k+3) = x k + 4*a) (v4 : x (k+4) = x k + 4*a + D)
    (h1 : C ≠ a) (h2 : C ≠ 2*a)
    (T : x 0+x 2+p = x 0+x k+8*a+C ∧ D=2*a ∨
      x 0+x k+7*a+C+D < x 0+x 2+p) : False := by
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 0 (x k+x 0) (by simp; omega) (by simp) (.inl rfl)
  have w := w.step 2 (x 0+x 2+p) (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+3) (x 2+x (k+3)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 3 (x (k+3)+x 3) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+1) (x 3+x (k+1)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 1 (x (k+1)+x 1) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+2) (x 1+x (k+2)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 4 (x (k+2)+x 4) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+4) (x 4+x (k+4)) (by simp; omega) (by simp; omega) (.inl rfl)
  refine four_finish B hk w ?_ ?_
  · ext i; simp [block]; omega
  · intro y hy; simp at hy; omega

private theorem fourB (hk : 4 < k) (B : Blocked k p x) (a C D : ℤ)
    (ha : 0 < a) (hc : 0 < C) (hd : 0 < D)
    (u1 : x 1 = x 0 + a) (u2 : x 2 = x 0 + 2*a) (u3 : x 3 = x 0 + 3*a)
    (u4 : x 4 = x 0 + 3*a + C)
    (v1 : x (k+1) = x k + a) (v2 : x (k+2) = x k + 2*a)
    (v3 : x (k+3) = x k + 4*a) (v4 : x (k+4) = x k + 4*a + D)
    (h1 : C = a ∨ C = 2*a) (h2 : C ≠ D)
    (T : x 0+x 2+p = x 0+x k+8*a ∧ C=2*a ∧ D≠a ∨
      x 0+x k+7*a+C+D < x 0+x 2+p) : False := by
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 0 (x k+x 0) (by simp; omega) (by simp) (.inl rfl)
  have w := w.step 2 (x 0+x 2+p) (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+2) (x 2+x (k+2)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 1 (x (k+2)+x 1) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+1) (x 1+x (k+1)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 4 (x (k+1)+x 4) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+3) (x 4+x (k+3)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 3 (x (k+3)+x 3) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+4) (x 3+x (k+4)) (by simp; omega) (by simp; omega) (.inl rfl)
  refine four_finish B hk w ?_ ?_
  · ext i; simp [block]; omega
  · intro y hy; simp at hy; omega

private theorem fourC (hk : 4 < k) (B : Blocked k p x) (a C D : ℤ)
    (ha : 0 < a) (hd : 0 < D)
    (u1 : x 1 = x 0 + a) (u2 : x 2 = x 0 + 2*a) (u3 : x 3 = x 0 + 3*a)
    (u4 : x 4 = x 0 + 3*a + C)
    (v1 : x (k+1) = x k + a) (v2 : x (k+2) = x k + 2*a)
    (v3 : x (k+3) = x k + 4*a) (v4 : x (k+4) = x k + 4*a + D)
    (h1 : C = a) (h2 : D = a)
    (T : x 0+x k+7*a+C+D < x 0+x 2+p) : False := by
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 1 (x k+x 1) (by simp; omega) (by simp) (.inl rfl)
  have w := w.step (k+2) (x 1+x (k+2)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 0 (x (k+2)+x 0) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 2 (x 0+x 2+p) (by simp; omega) (by simp; omega) (.inr rfl)
  have w := w.step (k+3) (x 2+x (k+3)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 3 (x (k+3)+x 3) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+1) (x 3+x (k+1)) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step 4 (x (k+1)+x 4) (by simp; omega) (by simp; omega) (.inl rfl)
  have w := w.step (k+4) (x 4+x (k+4)) (by simp; omega) (by simp; omega) (.inl rfl)
  refine four_finish B hk w ?_ ?_
  · ext i; simp [block]; omega
  · intro y hy; simp at hy; omega

theorem fourPath (h : Lift k p x) (B : Blocked k p x) (J a : ℤ)
    (hj : 3 ≤ J) (hu : J < k) (ha : 0 < a) (u : Regular k x 2 a)
    (c : gap x 2 = a) (d : gap x (k+2) = 2*a) (hm : Mid k p x J a) :
    (J = 3 ∧ (gap x J = a ∨ gap x J = 2*a) ∧ (gap x (k+J) = a ∨ gap x (k+J) = 2*a)) ∨
    (4 ≤ J ∧ gap x 3 = 2*a ∧ gap x (k+3) = 2*a) := by
  let C := gap x 3
  let D := gap x (k+3)
  have hc : 0 < C := sub_pos.mpr (h.mono (by omega))
  have hd : 0 < D := sub_pos.mpr (h.mono (by omega))
  obtain ⟨l0,r0⟩ := u 0 le_rfl (by decide)
  obtain ⟨l1,r1⟩ := u 1 (by decide) (by decide)
  norm_num [gap,add_assoc] at l0 l1 r0 r1 c d
  have u1 : x 1 = x 0 + a := by omega
  have u2 : x 2 = x 0 + 2*a := by omega
  have u3 : x 3 = x 0 + 3*a := by omega
  have u4 : x 4 = x 0 + 3*a + C := by
    have H : C = x 4 - x 3 := rfl
    omega
  have v1 : x (k+1) = x k + a := by omega
  have v2 : x (k+2) = x k + 2*a := by omega
  have v3 : x (k+3) = x k + 4*a := by omega
  have v4 : x (k+4) = x k + 4*a + D := by
    have H : D = x (k+4) - x (k+3) := by
      unfold D gap
      rw [show k+3+1=k+4 by omega]
    omega
  rcases hj.eq_or_lt with hJ|hJ
  · subst J
    left
    refine ⟨rfl,?_⟩
    change (C=a ∨ C=2*a) ∧ (D=a ∨ D=2*a)
    have H : (C=2*a ∧ x 0+x 2+p = x 0+x k+8*a) ∨
        (D=2*a ∧ x 0+x 2+p = x 0+x k+8*a+C) := by
      rcases hm with ⟨he,ht⟩|⟨he,ht⟩
      · refine Or.inl ⟨he,?_⟩
        rw [f0,add_comm 3 k] at ht
        norm_num [coarse] at ht
        omega
      · refine Or.inr ⟨he,?_⟩
        rw [f1,add_comm 3 k] at ht
        norm_num [coarse] at ht
        omega
    by_cases hk : k = 4
    · have hlast := h.period 0
      rw [show 0+2*k=k+4 by omega] at hlast
      omega
    have hk' : 4 < k := by omega
    rcases H with ⟨hC,hT⟩|⟨hD,hT⟩
    · refine ⟨Or.inr hC,?_⟩
      by_contra! hne
      exact fourB hk' B a C D ha hc hd u1 u2 u3 u4 v1 v2 v3 v4
        (Or.inr hC) (by omega) (Or.inl ⟨hT,hC,hne.1⟩)
    · refine ⟨?_,Or.inr hD⟩
      by_contra! hne
      exact fourA hk' B a C D ha hc hd u1 u2 u3 u4 v1 v2 v3 v4
        hne.1 hne.2 (Or.inl ⟨hT,hD⟩)
  · have hk : 4 < k := by omega
    have hT : x 0+x k+7*a+C+D < x 0+x 2+p := by
      have hF : fine k x (2*4) < coarse p x 1 := by
        rcases hm with ⟨_,ht⟩|⟨_,ht⟩
        · exact lt_of_le_of_lt (h.fm.monotone (by omega : 2*4 ≤ 2*J)) (by omega)
        · exact lt_of_le_of_lt (h.fm.monotone (by omega : 2*4 ≤ 2*J+1)) (by omega)
      rw [f0,add_comm 4 k] at hF
      norm_num [coarse] at hF
      omega
    have hC : C=a ∨ C=2*a := by
      by_contra! hne
      exact fourA hk B a C D ha hc hd u1 u2 u3 u4 v1 v2 v3 v4
        hne.1 hne.2 (Or.inr hT)
    have hD : C=D := by
      by_contra hne
      exact fourB hk B a C D ha hc hd u1 u2 u3 u4 v1 v2 v3 v4
        hC hne (Or.inr hT)
    right
    change 4 ≤ J ∧ C=2*a ∧ D=2*a
    rcases hC with hC|hC
    · exact (fourC hk B a C D ha hd u1 u2 u3 u4 v1 v2 v3 v4
        hC (hD.symm.trans hC) hT).elim
    · omega

end SunGap

/-! ## Repairs through column five -/

namespace SunGap
open Finset
variable {k p : ℤ} {x : ℤ → ℤ}

private theorem five_finish (B : Blocked k p x) (hk : 5 < k)
    {V S : Finset ℤ} (w : Walk k p x (k+5) V S)
    (hv : V = block k 5)
    (hs : ∀ y ∈ S, y = x 0+x 2+p ∨ (x 0+x k ≤ y ∧ y ≤ x 5+x (k+5))) : False := by
  rw [hv] at w
  apply B 5 (by decide) hk _ w
  simpa [fine,coarse,add_comm] using hs

/- The two paths differ in the penultimate cross sum, which has offset
6a+e or 7a+e from the initial sum. Their forbidden values of e are disjoint. -/
set_option maxHeartbeats 1500000 in
private theorem five_walks (hk : 5 < k) (B : Blocked k p x) (a e : ℤ)
    (ha : 0 < a) (he : 0 < e) (hf : x (k+4) < x (k+5))
    (u1 : x 1 = x 0 + a) (u2 : x 2 = x 0 + 2*a) (u3 : x 3 = x 0 + 3*a)
    (u4 : x 4 = x 0 + 5*a) (u5 : x 5 = x 4 + e)
    (v1 : x (k+1) = x k + a) (v2 : x (k+2) = x k + 2*a)
    (v3 : x (k+3) = x k + 4*a) (v4 : x (k+4) = x k + 6*a)
    (ht4 : x 4 + x (k+4) < x 0+x 2+p) (ht2 : x 5 + x (k+2) < x 0+x 2+p)
    (ht5 : x 5 + x (k+5) ≠ x 0+x 2+p) : False := by
  have w : Walk k p x k {k} ∅ := .base
  have w := w.step 0 (x k+x 0) (by simp; omega) (by simp) (.inl rfl)
  have w := w.step 2 (x 0+x 2+p) (by simp; omega) (by simp; omega) (.inr rfl)
  by_cases h : e = a ∨ e = 3*a ∨ e = 5*a
  · -- E
    have w := w.step (k+3) (x 2+x (k+3)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 1 (x (k+3)+x 1) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+1) (x 1+x (k+1)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 3 (x (k+1)+x 3) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+4) (x 3+x (k+4)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 4 (x (k+4)+x 4) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+2) (x 4+x (k+2)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 5 (x (k+2)+x 5) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+5) (x 5+x (k+5)) (by simp; omega) (by simp; omega) (.inl rfl)
    refine five_finish B hk w ?_ ?_
    · ext i; simp [block]; omega
    · clear h; intro y hy; simp at hy; omega
  · -- D
    have w := w.step (k+2) (x 2+x (k+2)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 1 (x (k+2)+x 1) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+3) (x 1+x (k+3)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 3 (x (k+3)+x 3) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+4) (x 3+x (k+4)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 4 (x (k+4)+x 4) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+1) (x 4+x (k+1)) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step 5 (x (k+1)+x 5) (by simp; omega) (by simp; omega) (.inl rfl)
    have w := w.step (k+5) (x 5+x (k+5)) (by simp; omega) (by simp; omega) (.inl rfl)
    refine five_finish B hk w ?_ ?_
    · ext i; simp [block]; omega
    · clear h; intro y hy; simp at hy; omega

/-- For five columns the seam sum indexed by two falls strictly between the ninth
and tenth fine sums. For more columns one of the two paths closes the cycle. -/
theorem fivePath {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x) (B : Blocked k p x)
    (G : ∀ i, hit k x (coarse p x (2*i))) (J a : ℤ)
    (hj : 4 ≤ J) (hu : J < k) (ha : 0 < a) (u : Regular k x 2 a)
    (c : gap x 2 = a) (d : gap x (k+2) = 2*a)
    (c3 : gap x 3 = 2*a) (d3 : gap x (k+3) = 2*a) (hm : Mid k p x J a) : False := by
  obtain ⟨c0,d0⟩ := u 0 le_rfl (by decide)
  obtain ⟨c1,d1⟩ := u 1 (by decide) (by decide)
  norm_num [gap,add_assoc] at c0 d0 c1 d1 c d c3 d3
  have u2 : x 2 = x 0 + 2*a := by omega
  have u3 : x 3 = x 0 + 3*a := by omega
  have u4 : x 4 = x 0 + 5*a := by omega
  have v2 : x (k+2) = x k + 2*a := by omega
  have v3 : x (k+3) = x k + 4*a := by omega
  have v4 : x (k+4) = x k + 6*a := by omega
  have e := h.mono (show (4:ℤ) < 5 by decide)
  have f := h.mono (show k+4 < k+5 by omega)
  rcases eq_or_lt_of_le (show 5 ≤ k by omega) with he|hk
  · subst k
    have hJ : J = 4 := by omega
    subst J
    have per := h.period 0
    norm_num [Mid,gap,coarse,fine] at hm per v4
    obtain ⟨l,hl⟩ := G 2
    rcases lt_or_ge l 10 with hr|hr
    · have hle := h.fm.monotone (show l ≤ 9 by omega)
      rw [hl] at hle
      norm_num [coarse,fine] at hle
      omega
    · have hle := h.fm.monotone hr
      rw [hl] at hle
      norm_num [coarse,fine] at hle
      omega
  have hh : x 4 + x (k+4) < x 0+x 2+p ∧ x 5 + x (k+2) < x 0+x 2+p ∧
      x 5 + x (k+5) ≠ x 0+x 2+p := by
    rcases eq_or_lt_of_le hj with he|hl
    · subst J
      norm_num [Mid,gap,coarse,fine,add_assoc,add_comm 4 k] at hm
      omega
    · have hlt : fine k x (2*5) < coarse p x 1 := by
        rcases hm with ⟨_,ht⟩|⟨_,ht⟩
        · have hh := h.fm.monotone (show 2*5 ≤ 2*J by omega)
          omega
        · have hh := h.fm.monotone (show 2*5 ≤ 2*J+1 by omega)
          omega
      rw [f0, add_comm 5 k] at hlt
      norm_num [coarse] at hlt
      omega

  exact five_walks hk B a (x 5-x 4) ha (by omega) f (by omega) u2 u3 u4
    (by omega) (by omega) v2 v3 v4 hh.1 hh.2.1 hh.2.2

end SunGap

/-! ## A single pair of opposite exceptional gaps -/

namespace SunGap
variable {k p : ℤ} {x : ℤ → ℤ}

/-- A string of equal gaps gives the distance between its endpoints. -/
private theorem normal_run (a i j : ℤ) (hij : i ≤ j)
    (hu : ∀ z, i ≤ z → z < j → gap x z = a) : x j = x i + (j-i)*a := by
  induction j, hij using Int.leInduction with
  | base => simp
  | succ j hij ih =>
    have hg := hu j hij (by omega)
    unfold gap at hg
    have hh := ih (fun z hz h => hu z hz (by omega))
    linear_combination hg + hh

/-- A gap of size at least five cannot be the only gap larger than two.
The even coarse sums cannot jump over this fine interval. -/
private theorem normal_jump (h : Lift k p x) (G : ∀ i, hit k x (coarse p x (2*i)))
    (t : ℤ) (ht : 0 ≤ t) (ht' : t < 2*k) (big : 4 < gap x t)
    (hs : ∀ i, 0 ≤ i → i < 2*k → i ≠ t → gap x i ≤ 2) : False := by
  have hk := h.hk
  have small (i : ℤ) (lo : t - 2*k < i) (hi : i < t) : gap x i ≤ 2 := by
    by_cases hz : 0 ≤ i
    · exact hs i hz (by omega) (by omega)
    have h' := hs (i+2*k) (by omega) (by omega) (by omega)
    unfold gap at h' ⊢
    rw [show i+2*k+1 = i+1+2*k by omega,h.period,h.period] at h'
    omega
  have start : coarse p x (2*(t-2*k+1)) ≤ fine k x (2*t) := by
    rw [e0,f0]
    have h₁ := h.mono (show t - 2*k + 1 < t by omega)
    have h₂ := h.mono (show t - 2*k + 1 + 1 + 2*k < t+k by omega)
    rw [h.period] at h₂
    omega
  have step (i : ℤ) (lo : t-2*k+1 ≤ i) (hi : i ≤ t-1) :
      coarse p x (2*i) ≤ fine k x (2*t) := by
    induction i, lo using Int.leInduction with
    | base => exact start
    | succ i lo ih =>
      have prev := ih (by omega)
      have s₁ := small i (by omega) (by omega)
      have s₂ := small (i+1) (by omega) (by omega)
      have bound : coarse p x (2*(i+1)) < fine k x (2*t+1) := by
        unfold gap at big s₁ s₂
        rw [e0,f0] at prev
        rw [e0,f1]
        omega
      obtain ⟨l,hl⟩ := G (i+1)
      rw [← hl] at bound ⊢
      exact h.fm.monotone (Int.lt_add_one_iff.mp (h.fm.lt_iff_lt.mp bound))
  have last := step (t-1) (by omega) (by omega)
  rw [e0,f0,show t-1+1=t by omega] at last
  have hh := h.mono (show t+k < t-1+2*k by omega)
  rw [h.period] at hh
  omega

/-- Around a gap of length two, the next k labels in either direction
are consecutive if the only other exceptional gap lies opposite it. -/
private theorem normal_center (h : Lift k p x) (J t : ℤ) (hj : 0 ≤ J) (hu : J < k)
    (ht : t = J ∨ t = k+J) (hc : gap x t = 2)
    (reg : ∀ i, 0 ≤ i → i < 2*k → i ≠ J → i ≠ k+J → gap x i = 1) :
    ∀ i : ℤ, 1 ≤ i → i ≤ k →
      (∃ j, x j = x t + 1 + i) ∧ (∃ j, x j = x t + 1 - i) := by
  have pg (z : ℤ) : gap x (z+2*k) = gap x z := by
    unfold gap
    rw [show z+2*k+1=z+1+2*k by omega,h.period,h.period]
    omega
  have one (z : ℤ) (lo : t-k < z) (hi : z < t+k) (hne : z ≠ t) : gap x z = 1 := by
    by_cases h0 : z < 0
    · rw [← pg]
      exact reg _ (by omega) (by omega) (by omega) (by omega)
    by_cases h2 : z < 2*k
    · exact reg z (by omega) h2 (by omega) (by omega)
    have he := pg (z-2*k)
    rw [sub_add_cancel] at he
    rw [he]
    exact reg _ (by omega) (by omega) (by omega) (by omega)
  intro i hi hik
  refine ⟨⟨t+i,?_⟩,⟨t+1-i,?_⟩⟩
  · have hh := normal_run 1 (t+1) (t+i) (by omega)
      (fun z hz h' => one z (by omega) (by omega) (by omega))
    unfold gap at hc
    omega
  · have hh := normal_run 1 (t+1-i) t (by omega)
      (fun z hz h' => one z (by omega) (by omega) (by omega))
    omega

theorem normal_impossible (h : Lift k p x) (bad : Bad k p x) (prim : Primitive k p)
    (hp1 : 2*k+3 ≤ p) (G : ∀ i, hit k x (coarse p x (2*i)))
    (special : ∀ t : ℤ, (∀ i : ℤ, 1 ≤ i → i ≤ k →
      (∃ j, x j = t+i) ∧ (∃ j, x j = t-i)) → p = 2*k+3 → False)
    (a J : ℤ) (ha : 0 < a) (hj : 2 ≤ J) (hu : J < k)
    (U : ∀ i, 0 ≤ i → i < k → i ≠ J → gap x i = a ∧ gap x (k+i) = a)
    (M : (gap x J = 2*a ∧ coarse p x 1 = fine k x (2*J) + a) ∨
      (gap x (k+J) = 2*a ∧ coarse p x 1 = fine k x (2*J+1) + a)) : False := by
  have hp := h.hp
  have hk := h.hk
  have x₂ := normal_run a 0 2 (by omega)
    (fun z hz h' => (U z hz (by omega) (by omega)).1)
  have xj := normal_run a 0 J (by omega)
    (fun z hz h' => (U z hz (by omega) (by omega)).1)
  have xk := normal_run a (J+1) k (by omega)
    (fun z hz h' => (U z (by omega) h' (by omega)).1)
  have xkj := normal_run (x:=x) a k (k+J) (by omega) (by
    intro z hz h'
    simpa using (U (z-k) (by omega) (by omega) (by omega)).2)
  have x2k := normal_run (x:=x) a (k+J+1) (2*k) (by omega) (by
    intro z hz h'
    simpa using (U (z-k) (by omega) (by omega) (by omega)).2)
  have xp : x (2*k) = x 0 + p := by simpa using h.period 0
  have sum : p = 2*(k-1)*a + gap x J + gap x (k+J) := by
    unfold gap
    linarith only [xj,xk,xkj,x2k,xp]
  have co : coarse p x 1 = x 0 + x 2 + p := by simpa using e1 p x 0
  have hd : a ∣ p := by
    rcases M with ⟨hc,hm⟩|⟨hc,hm⟩
    · rw [co,f0,show J+k = k+J by omega] at hm
      unfold gap at hc
      refine ⟨2*J+k,?_⟩
      linarith only [x₂,xj,xk,xkj,hc,hm]
    · rw [co,f1,show J+k = k+J by omega] at hm
      rw [hc] at sum
      unfold gap at sum
      refine ⟨3*k-2*J+2,?_⟩
      linarith only [x₂,xj,xk,xkj,sum,hm]
  have regular (i : ℤ) (hi : 0 ≤ i) (hi' : i < 2*k) (hne : i ≠ J) (hne' : i ≠ k+J) :
      gap x i = a := by
    by_cases hlt : i < k
    · exact (U i hi hlt hne).1
    simpa using (U (i-k) (by omega) (by omega) (by omega)).2
  have ha1 : a = 1 := by
    apply prim x h bad a ha hd
    have both : a ∣ gap x J ∧ a ∣ gap x (k+J) := by
      obtain ⟨q,hq⟩ := hd
      rcases M with ⟨hc,_⟩|⟨hc,_⟩
      · exact ⟨⟨2,by linarith only [hc]⟩,⟨q-2*k,by linarith only [sum,hq,hc]⟩⟩
      · exact ⟨⟨q-2*k,by linarith only [sum,hq,hc]⟩,⟨2,by linarith only [hc]⟩⟩
    intro i hi hi'
    by_cases he : i = J
    · exact he.symm ▸ both.1
    by_cases he' : i = k+J
    · rw [he']
      exact both.2
    rw [regular i hi hi' he he']
  subst a
  by_cases he : p = 2*k+3
  · rcases M with ⟨hc,_⟩|⟨hc,_⟩
    · exact special _ (normal_center h J J (by omega) hu (.inl rfl) (by omega) regular) he
    · exact special _ (normal_center h J (k+J) (by omega) hu (.inr rfl) (by omega) regular) he
  have ho := h.odd
  rcases M with ⟨hc,_⟩|⟨hc,_⟩
  · apply normal_jump h G (k+J) (by omega) (by omega) (by omega)
    intro i hi hi' hne
    by_cases he : i = J
    · rw [he,hc]; omega
    rw [regular i hi hi' he hne]
    omega
  · apply normal_jump h G J (by omega) (by omega) (by omega)
    intro i hi hi' hne
    by_cases he : i = k+J
    · rw [he,hc]; omega
    rw [regular i hi hi' hne he]
    omega

end SunGap

/-! ## The small configurations with an exceptional third column -/

namespace SunGap

private theorem skipped_G {k p : ℤ} {x : ℤ → ℤ}
    (h : Lift k p x) (G : ∀ i, hit k x (coarse p x (2*i))) (i j : ℤ)
    (lo : fine k x j < coarse p x (2*i))
    (hi : coarse p x (2*i) < fine k x (j+1)) : False := by
  obtain ⟨l,hl⟩ := G i
  rcases le_or_gt l j with le|gt
  · exact lo.not_ge (hl ▸ h.fm.monotone le)
  · exact hi.not_ge (hl ▸ h.fm.monotone (show j+1 ≤ l by omega))

set_option maxHeartbeats 600000 in
/-- If the exceptional third column occurs, the midpoint fixes the length
of the second row to at most six. For each remaining length, oddness of the
period and the given gaps place a seam sum strictly between two fine sums. -/
theorem exception_impossible {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (G : ∀ i, hit k x (coarse p x (2*i))) (a : ℤ) (ha : 0 < a)
    (hm : Mid k p x 3 a) (hk : 3 < k) (U : Regular k x 2 a)
    (c : gap x 2 = a) (d : gap x (k+2) = 2*a)
    (M : (gap x 3 = a ∨ gap x 3 = 2*a) ∧ (gap x (k+3) = a ∨ gap x (k+3) = 2*a))
    (R : ∀ i, 3 < i → i < k → (gap x i = a ∨ i = k-1 ∧ gap x i = 2*a) ∧
      gap x (k+i) = a) : False := by
  have hp := h.period 0
  have ho := h.odd
  obtain ⟨c0,d0⟩ := U 0 le_rfl (by decide)
  obtain ⟨c1,d1⟩ := U 1 (by decide) (by decide)
  have hk6 : k ≤ 6 := by
    by_contra! h7
    have d4 := (R 4 (by decide) (by omega)).2
    have d5 := (R 5 (by decide) (by omega)).2
    have d6 := (R 6 (by decide) (by omega)).2
    have hh := h.mono.monotone (show k+7 ≤ 0+2*k by omega)
    rw [hp] at hh
    norm_num [Mid,gap,coarse,fine,add_assoc,add_comm 3 k] at hm M c d4 d5 d6
    omega
  interval_cases k
  · -- G₅ lies between F₁₄ and F₁₅.
    have per := h.period 3
    norm_num [Mid,gap,coarse,fine] at hm M c d c0 d0 c1 d1 hp per
    apply skipped_G h G 5 14 <;> norm_num [fine,coarse] <;> omega
  · have r4 := R 4 (by decide) (by decide)
    have p2 := h.period 2
    have p4 := h.period 4
    have p5 := h.period 5
    norm_num [Mid,gap,coarse,fine] at hm M c d c0 d0 c1 d1 hp r4 p2 p4 p5
    rcases M.1 with h3|h3
    · -- G₇ lies between F₁₉ and F₂₀.
      apply skipped_G h G 7 19 <;> norm_num [fine,coarse] <;> omega
    · -- G₄ lies between F₁₄ and F₁₅.
      apply skipped_G h G 4 14 <;> norm_num [fine,coarse] <;> omega
  · -- G₆ lies between F₁₈ and F₁₉.
    have r4 := R 4 (by decide) (by decide)
    have r5 := R 5 (by decide) (by decide)
    have per := h.period 3
    norm_num [Mid,gap,coarse,fine] at hm M c d c0 d0 c1 d1 hp per r4 r5
    apply skipped_G h G 6 18 <;> norm_num [fine,coarse] <;> omega

end SunGap

/-! ## Combining the two directions of propagation -/

namespace SunGap

def Side (k : ℤ) (x : ℤ → ℤ) (J a : ℤ) :=
  Regular k x J a ∨ (J = 3 ∧ Regular k x 2 a ∧ gap x 2 = a ∧ gap x (k+2) = 2*a ∧
    (gap x J = a ∨ gap x J = 2*a) ∧ (gap x (k+J) = a ∨ gap x (k+J) = 2*a))

private theorem side_bound {k J a : ℤ} {x : ℤ → ℤ} (L : Side k x J a)
    (i : ℤ) (h0 : 0 ≤ i) (hi : i < J) :
    gap x i = a ∧ (gap x (k+i) = a ∨ i = 2 ∧ gap x (k+i) = 2*a) := by
  rcases L with reg|⟨hj,reg,hc,hd,_⟩
  · exact ⟨(reg i h0 hi).1,.inl (reg i h0 hi).2⟩
  by_cases he : i = 2
  · subst i
    exact ⟨hc,.inr ⟨rfl,hd⟩⟩
  obtain ⟨hc',hd'⟩ := reg i h0 (by omega)
  exact ⟨hc',.inl hd'⟩

private theorem reflected_bound {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    {J a : ℤ} (R : Side k (rev x) (k+1-J) a)
    (i : ℤ) (lo : J < i) (hi : i < k) :
    (gap x i = a ∨ i = k-1 ∧ gap x i = 2*a) ∧ gap x (k+i) = a := by
  have pg (i : ℤ) : gap x (i+2*k) = gap x i := by
    unfold gap
    rw [show i+2*k+1=i+1+2*k by omega,h.period,h.period]
    omega
  have left (i : ℤ) : gap (rev x) (k+1-i) = gap x (k+i) := by
    rw [h.flipGap,← pg,show 1-(k+1-i)+2*k=k+i by omega]
  have right (i : ℤ) : gap (rev x) (k+(k+1-i)) = gap x i := by
    rw [h.flipGap,← pg,show 1-(k+(k+1-i))+2*k=i by omega]
  obtain ⟨hd,hc⟩ := side_bound R (k+1-i) (by omega) (by omega)
  rw [left] at hd
  rw [right] at hc
  exact ⟨hc.imp_right (fun q => ⟨by omega,q.2⟩),hd⟩

/-- The nonuniform alternative on either side contradicts the seam condition. -/
private theorem regular_side {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (b : Bad k p x) (J a : ℤ) (ha : 0 < a) (hu : J < k) (hm : Mid k p x J a)
    (L : Side k x J a) (R : Side k (rev x) (k+1-J) a) : Regular k x J a := by
  rcases L with reg|⟨rfl,u,c,d,m⟩
  · exact reg
  exact False.elim (exception_impossible h (seam h b) a ha hm hu u c d m (reflected_bound h R))

theorem both {k p : ℤ} {x : ℤ → ℤ} (h : Lift k p x)
    (b : Bad k p x) (prim : Primitive k p) (hp1 : 2*k+3 ≤ p) (a J : ℤ)
    (ha : 0 < a) (hj : 2 ≤ J) (hu : J < k) (hm : Mid k p x J a)
    (L : Side k x J a) (R : Side k (rev x) (k+1-J) a) : False := by
  have regL := regular_side h b J a ha hu hm L R
  have regR := regular_side h.flip b.flip (k+1-J) a ha (by omega) (h.flipMid a J hm) R (by
    have H : rev (rev x) = x := by funext i; simp [rev]
    rw [H,show k+1-(k+1-J)=J by omega]
    exact L)
  apply normal_impossible h b prim hp1 (seam h b)
    (fun t ht hp => symmetric h b t ht (.inr hp)) a J ha hj hu _ hm
  intro i hi hik hij
  rcases lt_or_gt_of_ne hij with lt|gt
  · exact regL i hi lt
  have Hr := regR (k+1-i) (by omega) (by omega)
  have pg (z : ℤ) : gap x (z+2*k) = gap x z := by
    unfold gap
    rw [show z+2*k+1=z+1+2*k by omega,h.period,h.period]
    omega
  obtain ⟨hc,hd⟩ := Hr
  rw [h.flipGap,← pg,show 1-(k+1-i)+2*k=k+i by omega] at hc
  rw [h.flipGap,← pg,show 1-(k+(k+1-i))+2*k=i by omega] at hd
  exact ⟨hd,hc⟩

end SunGap

/-! ## Excluding all counterexamples of even size -/

namespace SunGap
variable {k p : ℤ} {x : ℤ → ℤ}
private theorem reflect_initial (h : Lift k p x) (B : Bad k p x)
    (M : ¬hit k x (coarse p x 1)) : Regular k x 2 (gap x 0) := by
  have b := blocked h B M
  have e := start1 h b
  have d := start1 h.flip (blocked h.flip B.flip (h.flipMiss M))
  rw [h.flipGap,h.flipGap,sub_self,show 1-(k+1) = -k by omega] at d
  have P : gap x (-k) = gap x k := by
    have h1 := h.period (-k+1)
    have h0 := h.period (-k)
    rw [show -k+1+2*k=k+1 by omega] at h1
    rw [show -k+2*k=k by omega] at h0
    unfold gap
    omega
  have d' := d.trans P
  have c := start2 h b d' e
  intro i hi hu
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact ⟨rfl,by rw [add_zero,d']⟩
  · exact ⟨c.symm,e.symm.trans c.symm⟩

private theorem left_side (h : Lift k p x) (b : Bad k p x)
    (M : ¬hit k x (coarse p x 1)) (J a : ℤ) (hj : 2 ≤ J) (hu : J < k) (ha : 0 < a)
    (u : Regular k x 2 a) (hm : Mid k p x J a) : Side k x J a := by
  have B := blocked h b M
  have lt : fine k x (2*J) < coarse p x 1 := by
    have := h.fm (show 2*J < 2*J+1 by omega)
    rcases hm with hm|hm <;> omega
  rcases propagate h B J a hj hu ha lt u with H|⟨j,c,d⟩
  · exact .inl H
  rcases fourPath h B J a j hu ha u c d hm with ⟨e,z⟩|⟨jf,c3,d3⟩
  · exact .inr ⟨e,u,c,d,z⟩
  exact False.elim (fivePath h B (seam h b) J a jf hu ha u c d c3 d3 hm)

/-- A minimal counterexample cannot have a gap pattern of period two
or four. A missed midpoint then forces both sides to be regular. -/
theorem solve (k p : ℤ) (x : ℤ → ℤ) (h : Lift k p x) : ¬Bad k p x := by
  refine prim_solve ?_ k p x h
  clear h x k p
  intro k p x h prim bad
  by_cases hp : p = 2*k+1
  · obtain ⟨t,ht⟩ := one_missing h hp
    exact symmetric h bad t ht (.inl hp)
  have hp1 : 2*k+3 ≤ p := by
    have := h.odd
    have := h.hp
    omega
  have mis := missed h (twoPeriodic h bad) (fourPeriodic h bad) (seam h bad)
  obtain ⟨y,a,J,H,B,M,U,ha,hj,hu,mid⟩ := center h bad (fun _ => reflect_initial) mis
  apply both H B prim hp1 a J ha hj hu mid (left_side H B M J a hj hu ha U mid)
  apply left_side H.flip B.flip (H.flipMiss M) _ _ (by omega) (by omega) ha _ (H.flipMid a J mid)
  have V := reflect_initial H.flip B.flip (H.flipMiss M)
  rwa [H.flipGap, sub_zero, (U 1 (by decide) (by decide)).1] at V

end SunGap

/-! ## Conclusion for the cyclic group hypothesis -/

theorem SunFiber.cyclic : OMA.R_mo_363834_R1.H1 := by
  classical
  intro G _ _ hpodd hcyclic A hn
  rcases Nat.even_or_odd A.card with ev | od
  case inr => exact SunOdd.odd_case hcyclic A hn od
  have hc := Finset.card_le_univ A
  let e : G ≃+ ZMod (Fintype.card G) :=
    (zmodAddCyclicAddEquiv hcyclic).symm.trans
      (ZMod.ringEquivCongr (Nat.card_eq_fintype_card (α := G))).toAddEquiv
  let S := A.image e
  have size : S.card = A.card := Finset.card_image_of_injective _ e.injective
  have hodd := Nat.odd_iff.mp hpodd
  have heven := Nat.even_iff.mp ev
  have : NeZero (Fintype.card G) := ⟨by omega⟩
  obtain ⟨f,hf⟩ := SunGap.from_lifts SunGap.solve hodd S (by omega)
    (by rw [size]; exact ev) (by omega)
  let a : A → S := fun u => ⟨e u, Finset.mem_image_of_mem e u.property⟩
  have ha : Function.Injective a := fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he))
  let E := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ha, by rw [Fintype.card_coe,Fintype.card_coe,size]⟩)
  have he (z : S) : e (E.symm z) = (z : ZMod (Fintype.card G)) :=
    congrArg Subtype.val (E.apply_symm_apply z)
  rw [← size]
  refine ⟨f.trans E.symm, ?_⟩
  intro i j h
  apply hf
  have hh := congrArg e h
  simp only [Equiv.trans_apply,map_add,he] at hh
  exact hh

theorem OMA.solution : OMA.R_mo_363834_R1_H2_R1.H1 := by
  intro G Q _ _ _ _ _ _ hodd π A hk image a hi hf
  apply SunFiber.oneLift π A hk _ a hi hf
  rcases image with cyc|order
  · rcases lt_or_ge (A.image π).card 5 with lt|ge
    · exact SunFiber.base hodd _ hk lt
    · exact SunFiber.cyclic Q hodd cyc _ ge
  · exact order
