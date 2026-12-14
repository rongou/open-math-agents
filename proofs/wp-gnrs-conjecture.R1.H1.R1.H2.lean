import OMAReductions.R_wp_gnrs_conjecture_R1_H1_R1
import Mathlib

-- Credit: @longvvy
open OMA.S_wp_gnrs_conjecture SimpleGraph

namespace IntegralPaths
variable {V W : Type} {t : ℕ}

abbrev Net (V : Type) := V → V → ℕ → Prop

def Link (E : Net V) (x y : V) := ∃ n, E x y n ∨ E y x n

def Joined (E : Net V) (B : V → Prop) :=
  ∀ P : V → Prop, (∀ x y n, E x y n → B x → B y → (P x ↔ P y)) →
    ∀ x y, B x → B y → (P x ↔ P y)

structure Model (E : Net V) (B : Fin t → V → Prop) : Prop where
  inhabited : ∀ i, ∃ x, B i x
  sep : ∀ i j x, B i x → B j x → i = j
  conn : ∀ i, Joined E (B i)
  cross : ∀ i j, i ≠ j → ∃ x y, B i x ∧ B j y ∧ Link E x y

def Free (t : ℕ) (E : Net V) := ∀ B : Fin t → V → Prop, Model E B → False

def Lip (E : Net V) (f : V → ℝ) :=
  ∀ x y n, E x y n → |f x - f y| ≤ (n : ℝ)

def Realizes (t : ℕ) (E : Net V) :=
  ∃ (m : ℕ) (Q : SimpleGraph (Fin m)) (j : V → Fin m), Q.Connected ∧
    ¬ IsMinor (⊤ : SimpleGraph (Fin t)) Q ∧
    (∀ x y n, E x y n → Q.dist (j x) (j y) ≤ n) ∧
    ∀ f, Lip E f → ∀ x y, |f x - f y| ≤ (Q.dist (j x) (j y) : ℝ)

def AddEdge (E : Net V) (a b : V) (d : ℕ) : Net V :=
  fun x y n => E x y n ∨ x = a ∧ y = b ∧ n = d

def Push (E : Net V) (j : V → W) : Net W :=
  fun x y n => ∃ u v, E u v n ∧ j u = x ∧ j v = y

-- A zero edge is contracted by a surjection with just one nontrivial fiber.
lemma contract {E : Net V} (a b : V) (j : V → W) (sur : Function.Surjective j)
    (eq : j a = j b) (ker : ∀ x y, j x = j y → x = y ∨ x = a ∧ y = b ∨ x = b ∧ y = a)
    (fr : Free t (AddEdge E a b 0)) (co : Joined (AddEdge E a b 0) (fun _ => True)) :
    Free t (Push E j) ∧ Joined (Push E j) (fun _ => True) ∧
    (Realizes t (Push E j) → Realizes t (AddEdge E a b 0)) := by
  classical
  let r := Function.surjInv sur
  have hr : ∀ x, j (r x) = x := Function.surjInv_eq sur
  refine ⟨?_,?_,?_⟩
  · intro B h
    apply fr (fun i x => B i (j x))
    constructor
    · intro i
      obtain ⟨x,hx⟩ := h.inhabited i
      exact ⟨r x, by simpa only [hr] using hx⟩
    · exact fun i k x => h.sep i k (j x)
    · intro i P hp x y hx hy
      have same (u v : V) (e : j u = j v) (hu : B i (j u)) (hv : B i (j v)) :
          P u ↔ P v := by
        rcases ker u v e with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rfl
        · exact hp _ _ 0 (.inr ⟨rfl,rfl,rfl⟩) hu hv
        · exact (hp _ _ 0 (.inr ⟨rfl,rfl,rfl⟩) hv hu).symm
      have rep (u : V) (hu : B i (j u)) : P u ↔ P (r (j u)) :=
        same _ _ (hr _).symm hu (by rwa [hr])
      refine (rep x hx).trans (Iff.trans ?_ (rep y hy).symm)
      apply h.conn i (fun w => P (r w)) _ _ _ hx hy
      rintro _ _ n ⟨u,v,e,rfl,rfl⟩ hu hv
      exact (rep u hu).symm.trans ((hp u v n (.inl e) hu hv).trans (rep v hv))
    · intro i k ne
      obtain ⟨x,y,hx,hy,n,e⟩ := h.cross i k ne
      rcases e with ⟨u,v,e,rfl,rfl⟩ | ⟨u,v,e,rfl,rfl⟩
      · exact ⟨u,v,hx,hy,n,.inl (.inl e)⟩
      · exact ⟨v,u,hx,hy,n,.inr (.inl e)⟩
  · intro P hp x y _ _
    obtain ⟨u,rfl⟩ := sur x
    obtain ⟨v,rfl⟩ := sur y
    apply co (fun z => P (j z)) _ u v trivial trivial
    rintro s w n (e | ⟨rfl,rfl,rfl⟩) _ _
    · exact hp _ _ n ⟨s,w,e,rfl,rfl⟩ trivial trivial
    · rw [eq]
  · rintro ⟨m,Q,k,c,hf,up,lo⟩
    refine ⟨m,Q,k ∘ j,c,hf,?_,?_⟩
    · rintro x y n (e | ⟨rfl,rfl,rfl⟩)
      · exact up _ _ n ⟨x,y,e,rfl,rfl⟩
      · simp [eq]
    · intro f hf x y
      have fab : f a = f b := sub_eq_zero.mp (abs_nonpos_iff.mp (by
        simpa using hf a b 0 (.inr ⟨rfl,rfl,rfl⟩)))
      have he (u : V) : f (r (j u)) = f u := by
        rcases ker _ _ (hr (j u)) with h | ⟨h,h'⟩ | ⟨h,h'⟩
        · rw [h]
        · rw [h,h',fab]
        · rw [h,h',fab]
      have hl : Lip (Push E j) (fun w => f (r w)) := by
        rintro _ _ n ⟨u,v,e,rfl,rfl⟩
        dsimp only
        rw [he,he]
        exact hf _ _ n (.inl e)
      simpa only [he, Function.comp_apply] using lo _ hl (j x) (j y)

def Split (E : Net V) (a b : V) (d : ℕ) :=
  AddEdge (AddEdge (Push E some) (some a) none 1) none (some b) d

lemma splitFree {E : Net V} {a b : V} {d : ℕ} (ht : 4 ≤ t)
    (fr : Free t (AddEdge E a b (d+1))) : Free t (Split E a b d) := by
  classical
  intro B h
  have near (y) (e : Link (Split E a b d) none y) : y = some a ∨ y = some b := by
    obtain ⟨n,e⟩ := e
    simp [Split, AddEdge, Push] at e
    grind
  have real (i) : ∃ x, B i (some x) := by
    by_contra! hn
    have only (x) (hx : B i x) : x = none := by
      cases x with
      | none => rfl
      | some u => exact (hn u hx).elim
    have hit (j) (hj : i ≠ j) : B j (some a) ∨ B j (some b) := by
      obtain ⟨x,y,hx,hy,e⟩ := h.cross i j hj
      rw [only x hx] at e
      rcases near y e with rfl | rfl
      · exact .inl hy
      · exact .inr hy
    let S := Finset.univ.erase i
    have sz : 2 < S.card := by simp [S]; omega
    have pair : ∀ j ∈ S, B j (some a) ∨ B j (some b) :=
      fun j hj => hit j (Finset.mem_erase.mp hj).1.symm
    have small (x : V) : (S.filter fun j => B j (some x)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro j hj k hk
      exact h.sep j k _ (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
    have sub : S ⊆ (S.filter fun j => B j (some a)) ∪ (S.filter fun j => B j (some b)) := by
      intro j hj
      simp [hj, pair j hj]
    exact (not_le_of_gt sz) ((Finset.card_le_card sub).trans
      ((Finset.card_union_le ..).trans (Nat.add_le_add (small a) (small b))))
  have touch (i) (hi : B i none) : B i (some a) ∨ B i (some b) := by
    by_contra! hn
    obtain ⟨x,hx⟩ := real i
    have e := h.conn i (fun w => w = none) (by
      rintro _ _ n ((⟨u,v,e,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) | ⟨rfl,rfl,rfl⟩) hu hv
      · simp
      · exact (hn.1 hu).elim
      · exact (hn.2 hv).elim) none (some x) hi hx
    cases e.mp rfl
  apply fr (fun i x => B i (some x))
  constructor
  · exact real
  · exact fun i j x => h.sep i j (some x)
  · intro i P hp x y hx hy
    let R : Option V → Prop := fun w => match w with
      | some u => P u
      | none => if B i (some a) then P a else P b
    apply h.conn i R _ _ _ hx hy
    rintro _ _ n ((⟨u,v,e,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) | ⟨rfl,rfl,rfl⟩) hu hv
    · exact hp u v n (.inl e) hu hv
    · simp [R, hu]
    · by_cases ha : B i (some a)
      · simpa [R,ha] using hp a b (n+1) (.inr ⟨rfl,rfl,rfl⟩) ha hv
      · simp [R,ha]
  · have dir (i j) (ne : i ≠ j) (x y n) (hx : B i x) (hy : B j y)
        (e : Split E a b d x y n) :
        ∃ u v, B i (some u) ∧ B j (some v) ∧ AddEdge E a b (d+1) u v n ∨
          B i (some u) ∧ B j (some v) ∧ AddEdge E a b (d+1) u v (d+1) := by
      rcases e with ((⟨u,v,e,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) | ⟨rfl,rfl,rfl⟩)
      · exact ⟨u,v,.inl ⟨hx,hy,.inl e⟩⟩
      · exact ⟨a,b,.inr ⟨hx,(touch j hy).resolve_left (fun z => ne (h.sep _ _ _ hx z)),
          .inr ⟨rfl,rfl,rfl⟩⟩⟩
      · exact ⟨a,b,.inr ⟨(touch i hx).resolve_right (fun z => ne (h.sep _ _ _ z hy)),hy,
          .inr ⟨rfl,rfl,rfl⟩⟩⟩
    intro i j ne
    obtain ⟨x,y,hx,hy,n,e|e⟩ := h.cross i j ne
    · obtain ⟨u,v,⟨hu,hv,h'⟩|⟨hu,hv,h'⟩⟩ := dir i j ne x y n hx hy e
      all_goals exact ⟨u,v,hu,hv,_,.inl h'⟩
    · obtain ⟨u,v,⟨hu,hv,h'⟩|⟨hu,hv,h'⟩⟩ := dir j i ne.symm y x n hy hx e
      all_goals exact ⟨v,u,hv,hu,_,.inr h'⟩

lemma splitStep {E : Net V} {a b : V} {d : ℕ}
    (co : Joined (AddEdge E a b (d+1)) (fun _ => True)) :
    Joined (Split E a b d) (fun _ => True) ∧
    (Realizes t (Split E a b d) → Realizes t (AddEdge E a b (d+1))) := by
  have ea : Split E a b d (some a) none 1 := .inl (.inr ⟨rfl,rfl,rfl⟩)
  have eb : Split E a b d none (some b) d := .inr ⟨rfl,rfl,rfl⟩
  have old (x y n) (e : E x y n) : Split E a b d (some x) (some y) n :=
    .inl (.inl ⟨x,y,e,rfl,rfl⟩)
  constructor
  · intro P hp x y _ _
    have ha := hp _ _ _ ea trivial trivial
    have hb := hp _ _ _ eb trivial trivial
    have all (u) : P u ↔ P none := by
      cases u with
      | none => rfl
      | some v =>
        refine Iff.trans (co (fun w => P (some w)) ?_ v a trivial trivial) ha
        rintro s w n (e | ⟨rfl,rfl,rfl⟩) _ _
        · exact hp _ _ _ (old s w n e) trivial trivial
        · exact ha.trans hb
    exact (all x).trans (all y).symm
  · rintro ⟨m,Q,j,c,hf,up,lo⟩
    refine ⟨m,Q,j ∘ some,c,hf,?_,?_⟩
    · rintro x y n (e | ⟨rfl,rfl,rfl⟩)
      · exact up _ _ _ (old x y n e)
      · have h1 := up _ _ _ ea
        have h2 := up _ _ _ eb
        have tr := c.dist_triangle (u := j (some x)) (v := j none) (w := j (some y))
        simp only [Function.comp_apply]
        omega
    · intro f hf x y
      let g : Option V → ℝ := fun w => match w with
        | some v => f v
        | none => max (f a - 1) (f b - d)
      have bound := abs_le.mp (hf a b (d+1) (.inr ⟨rfl,rfl,rfl⟩))
      push_cast at bound
      apply lo g _ (some x) (some y)
      rintro _ _ n ((⟨u,v,e,rfl,rfl⟩ | ⟨rfl,rfl,hn⟩) | ⟨rfl,rfl,hn⟩)
      · exact hf _ _ n (.inl e)
      all_goals
        subst n
        dsimp [g]
        have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        norm_num only [Nat.cast_one, abs_le]
        rcases le_total (f a - 1) (f b - d) with hh | hh
        · rw [max_eq_right hh]; constructor <;> linarith
        · rw [max_eq_left hh]; constructor <;> linarith

lemma constant {Q : SimpleGraph V} (P : V → Prop)
    (h : ∀ x y, Q.Adj x y → (P x ↔ P y)) {x y} (r : Q.Reachable x y) : P x ↔ P y := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => rfl
  | cons e _ ih => exact (h _ _ e).trans ih

lemma reachIff {Q : SimpleGraph V} {x y z} (e : Q.Adj x y) :
    Q.Reachable z x ↔ Q.Reachable z y :=
  ⟨fun r => r.trans e.reachable, fun r => r.trans e.symm.reachable⟩

lemma unitCase [Finite V] [Nonempty V] (E : Net V)
    (unit : ∀ x y n, E x y n → n = 1) (fr : Free t E)
    (co : Joined E (fun _ => True)) : Realizes t E := by
  classical
  let := Fintype.ofFinite V
  let m := Fintype.card V
  let j : V ≃ Fin m := Fintype.equivFin _
  let Q : SimpleGraph (Fin m) := {
    Adj := fun u v => u ≠ v ∧ Link E (j.symm u) (j.symm v)
    symm := by
      constructor
      rintro u v ⟨h,n,e⟩
      exact ⟨h.symm,n,e.symm⟩
    loopless := by constructor; exact fun u h => h.1 rfl }
  have edge (x y n) (e : E x y n) (ne : j x ≠ j y) : Q.Adj (j x) (j y) :=
    ⟨ne,n,Or.inl (by simpa only [Equiv.symm_apply_apply] using e)⟩
  have conn : Q.Connected := by
    have : Nonempty (Fin m) := Nonempty.map j inferInstance
    refine ⟨?_⟩
    intro u v
    obtain ⟨x,rfl⟩ := j.surjective u
    obtain ⟨y,rfl⟩ := j.surjective v
    refine (co (fun w => Q.Reachable (j x) (j w)) ?_ x y trivial trivial).mp (.refl _)
    intro l r n e _ _
    by_cases he : j l = j r
    · rw [he]
    exact reachIff (edge _ _ n e he)
  refine ⟨m,Q,j,conn,?_,?_,?_⟩
  · rintro ⟨B,hn,hd,hc,he⟩
    apply fr (fun i x => j x ∈ B i)
    constructor
    · intro i
      obtain ⟨u,hu⟩ := hn i
      exact ⟨j.symm u, by simpa using hu⟩
    · intro i k x hi hk
      exact Classical.byContradiction fun ne => Finset.disjoint_left.mp (hd i k ne) hi hk
    · intro i P hp x y hx hy
      let S : Set (Fin m) := B i
      have r := (hc i).preconnected ⟨j x,hx⟩ ⟨j y,hy⟩
      have h := constant (Q := Q.induce S) (fun w => P (j.symm w.val)) (by
        intro u v huv
        obtain ⟨n,e|e⟩ := (show Q.Adj u.val v.val from huv).2
        · exact hp _ _ n e (by simp) (by simp)
        · exact (hp _ _ n e (by simp) (by simp)).symm) r
      simpa using h
    · intro i k ne
      obtain ⟨x,hx,y,hy,e⟩ := he i k ne
      exact ⟨j.symm x,j.symm y,by simpa using hx,by simpa using hy,e.2⟩
  · intro x y n e
    by_cases h : j x = j y
    · simp [h]
    rw [dist_eq_one_iff_adj.mpr (edge _ _ n e h),unit x y n e]
  · intro f hf x y
    have bound {u v} (p : Q.Walk u v) :
        |f (j.symm u) - f (j.symm v)| ≤ (p.length : ℝ) := by
      induction p with
      | nil => simp
      | @cons u v w e p ih =>
        have h : |f (j.symm u) - f (j.symm v)| ≤ 1 := by
          obtain ⟨n,h|h⟩ := e.2
          · simpa [unit _ _ _ h] using hf _ _ _ h
          · rw [abs_sub_comm]; simpa [unit _ _ _ h] using hf _ _ _ h
        rw [Walk.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
        exact (abs_sub_le _ _ _).trans (add_le_add h ih)
    obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist (j x) (j y)
    simpa [hp] using bound p

abbrev Tasks (V : Type) := List (V × V × ℕ)

def budget (L : Tasks V) := (L.map fun e => e.2.2 + 1).sum

def transport (j : V → W) (L : Tasks V) : Tasks W :=
  L.map fun e => (j e.1, j e.2.1, e.2.2)

lemma cost (j : V → W) (L : Tasks V) : budget (transport j L) = budget L := by
  simp [budget,transport,Function.comp_def]

def Covers (E : Net V) (L : Tasks V) :=
  ∀ x y n, E x y n → n = 1 ∨ (x,y,n) ∈ L

lemma pushCover {E : Net V} {L : Tasks V} (h : Covers E L) (j : V → W) :
    Covers (Push E j) (transport j L) := by
  rintro _ _ n ⟨x,y,e,rfl,rfl⟩
  exact (h x y n e).imp_right fun m => List.mem_map.mpr ⟨(x,y,n),m,rfl⟩

lemma realize (ht : 4 ≤ t) (N : ℕ) :
    ∀ {V : Type} [Finite V] [Nonempty V] (E : Net V) (L : Tasks V),
    budget L = N → Covers E L → Free t E → Joined E (fun _ => True) → Realizes t E := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V _ _ E L hN cov fr co
    cases L with
    | nil => exact unitCase E (fun x y n e => by simpa using cov x y n e) fr co
    | cons hd L =>
      obtain ⟨a,b,d⟩ := hd
      have hcost : d + 1 + budget L = N := hN
      by_cases he : E a b d
      · let F : Net V := fun x y n => E x y n ∧ (x,y,n) ≠ (a,b,d)
        have hF : Covers F L := by
          rintro x y n ⟨h,ne⟩
          exact (cov x y n h).imp_right fun m => (List.mem_cons.mp m).resolve_left ne
        have ee : E = AddEdge F a b d := by
          funext x y n
          simp only [AddEdge,F]
          grind
        rw [ee] at fr co ⊢
        cases d with
        | zero =>
          let f : V → V := fun x => if x = b then a else x
          let j : V → Set.range f := Set.rangeFactorization f
          have eq : j a = j b := Subtype.ext (by change f a = f b; simp [f])
          have ker (x y) (h : j x = j y) : x = y ∨ x = a ∧ y = b ∨ x = b ∧ y = a := by
            have : f x = f y := congrArg Subtype.val h
            unfold f at this
            split_ifs at this <;> grind
          have : Nonempty (Set.range f) := ⟨j a⟩
          obtain ⟨ff,cc,back⟩ := contract a b j Set.rangeFactorization_surjective eq ker fr co
          exact back (ih (budget L) (by omega) _ _ (cost j L) (pushCover hF j) ff cc)
        | succ d =>
          obtain ⟨cc,back⟩ := splitStep (t := t) co
          apply back
          refine ih (d+1+budget L) (by omega) _ ((none,some b,d)::transport some L)
            ?_ ?_ (splitFree ht fr) cc
          · change d+1+budget (transport some L) = _
            rw [cost]
          · rintro x y n ((e | ⟨_,_,hn⟩) | ⟨rfl,rfl,hn⟩)
            · exact (pushCover hF some _ _ _ e).imp_right (fun m => List.mem_cons_of_mem _ m)
            · exact .inl hn
            · exact .inr (by simp [hn])
      · apply ih (budget L) (by omega) E L rfl _ fr co
        intro x y n e
        refine (cov x y n e).imp_right fun m => (List.mem_cons.mp m).resolve_left ?_
        simp only [Prod.mk.injEq]
        grind

variable {n : ℕ}

def network (G : SimpleGraph (Fin n)) (z : Sym2 (Fin n) → ℕ) : Net (Fin n) :=
  fun x y d => G.Adj x y ∧ d = z s(x,y)

lemma excluded (G : SimpleGraph (Fin n)) (z : Sym2 (Fin n) → ℕ)
    (h : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G) : Free (max t 4) (network G z) := by
  classical
  intro B M
  let j : Fin t ↪ Fin (max t 4) := Fin.castLEEmb (le_max_left t 4)
  let S (i : Fin t) := Finset.univ.filter (B (j i))
  have mem (i x) : x ∈ S i ↔ B (j i) x := by simp [S]
  have hn (i) : (S i).Nonempty := by
    obtain ⟨x,hx⟩ := M.inhabited (j i)
    exact ⟨x,(mem i x).mpr hx⟩
  apply h
  refine ⟨S,hn,?_,?_,?_⟩
  · intro i k ne
    exact Finset.disjoint_left.mpr fun x hx hy => ne (j.injective
      (M.sep _ _ x ((mem i _).mp hx) ((mem k _).mp hy)))
  · intro i
    let A : Set (Fin n) := S i
    have : Nonempty A := by
      obtain ⟨x,hx⟩ := hn i
      exact ⟨⟨x,hx⟩⟩
    refine ⟨?_⟩
    intro u v
    let P (x : Fin n) := ∃ hx : x ∈ A, (G.induce A).Reachable u ⟨x,hx⟩
    have pe (x y d) (e : network G z x y d) (hx : B (j i) x) (hy : B (j i) y) :
        P x ↔ P y := by
      have a : x ∈ A := (mem i x).mpr hx
      have b : y ∈ A := (mem i y).mpr hy
      have r : (G.induce A).Adj ⟨x,a⟩ ⟨y,b⟩ := e.1
      constructor
      · rintro ⟨h,p⟩
        exact ⟨b, Reachable.trans p r.reachable⟩
      · rintro ⟨h,p⟩
        exact ⟨a, Reachable.trans p r.symm.reachable⟩
    obtain ⟨_,r⟩ := (M.conn (j i) P pe u.val v.val ((mem i _).mp u.property)
      ((mem i _).mp v.property)).mp ⟨u.property,.refl _⟩
    exact r
  · intro i k ne
    obtain ⟨x,y,hx,hy,d,e⟩ := M.cross (j i) (j k) (j.injective.ne ne)
    exact ⟨x,(mem i _).mpr hx,y,(mem k _).mpr hy,e.elim (fun e => e.1) (fun e => e.1.symm)⟩

-- Distance to a fixed vertex is a potential with the prescribed edge bounds.
lemma potential (G : SimpleGraph (Fin n)) (z : Sym2 (Fin n) → ℕ) (hc : G.Connected)
    (v : Fin n) :
    Lip (network G z) (fun x => weightedDist G (fun e => (z e : ℝ)) x v) := by
  let w := fun e => (z e : ℝ)
  have step (x y : Fin n) (h : G.Adj x y) :
      weightedDist G w x v - w s(x,y) ≤ weightedDist G w y v := by
    have : Nonempty (G.Walk y v) := hc y v
    apply le_ciInf
    intro p
    have l := OMA.R_wp_gnrs_conjecture_R1.walk_cost_le w
      (fun _ _ => Nat.cast_nonneg _) (Walk.cons h p)
    rw [Walk.edges_cons,List.map_cons,List.sum_cons] at l
    linarith
  rintro x y _ ⟨e,rfl⟩
  have a := step x y e
  have b := step y x e.symm
  rw [Sym2.eq_swap] at b
  change |weightedDist G w x v - weightedDist G w y v| ≤ w s(x,y)
  rw [abs_le]
  constructor <;> linarith

end IntegralPaths

open IntegralPaths in
theorem OMA.solution : OMA.R_wp_gnrs_conjecture_R1_H1_R1.H2 := by
  intro t n G hfree hc z
  classical
  have := hc.nonempty
  let E := network G z
  let L : Tasks (Fin n) := (Finset.univ : Finset (Fin n × Fin n)).toList.map
    fun p => (p.1,p.2,z s(p.1,p.2))
  have cov : Covers E L := by
    rintro x y _ ⟨_,rfl⟩
    exact .inr (List.mem_map.mpr ⟨(x,y),by simp,rfl⟩)
  have co : Joined E (fun _ => True) := by
    intro P hp x y _ _
    exact constant P (fun a b e => hp a b _ ⟨e,rfl⟩ trivial trivial) (hc x y)
  obtain ⟨m,Q,j,c,fr,up,lo⟩ := realize (le_max_right t 4) (budget L) E L rfl cov
    (excluded G z hfree) co
  refine ⟨m,Q,j,c,fr,?_⟩
  let w := fun e => (z e : ℝ)
  have upper {x y} (p : G.Walk x y) : (Q.dist (j x) (j y) : ℝ) ≤ (p.edges.map w).sum := by
    induction p with
    | nil => simp
    | @cons x y v e p ih =>
      rw [Walk.edges_cons,List.map_cons,List.sum_cons]
      have h : (Q.dist (j x) (j y) : ℝ) ≤ w s(x,y) := by
        unfold w
        exact_mod_cast up x y (z s(x,y)) ⟨e,rfl⟩
      exact le_trans (by exact_mod_cast c.dist_triangle (u := j x) (v := j y) (w := j v))
        (add_le_add h ih)
  intro x y
  have : Nonempty (G.Walk x y) := hc x y
  refine le_antisymm (le_ciInf fun p => upper p) ?_
  have h := lo _ (potential G z hc y) x y
  have hy := OMA.R_wp_gnrs_conjecture_R1.walk_cost_le w
    (fun _ _ => Nat.cast_nonneg _) (Walk.nil : G.Walk y y)
  simp only [Walk.edges_nil,List.map_nil,List.sum_nil] at hy
  change |weightedDist G w x y - weightedDist G w y y| ≤ _ at h
  change weightedDist G w x y ≤ _
  linarith [(abs_le.mp h).2]
