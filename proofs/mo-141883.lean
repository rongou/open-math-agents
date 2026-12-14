import OMAStatements.S_mo_141883
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace OMA.S_mo_141883_Proof

open SimpleGraph

private def NoBacktrack {V : Type} {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → Prop
  | _, _, .nil => True
  | _, _, .cons _ .nil => True
  | u, _, .cons _ (.cons (v := w) h₂ p) => u ≠ w ∧ NoBacktrack (.cons h₂ p)

private def firstVert {V : Type} {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → Option V
  | _, _, .nil => none
  | _, _, .cons (v := x) _ _ => some x

private def lastVert {V : Type} {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → Option V
  | _, _, .nil => none
  | u, _, .cons _ .nil => some u
  | _, _, .cons _ (.cons h p) => lastVert (.cons h p)

private lemma nb_cons_tail {V : Type} {G : SimpleGraph V} {u v w : V}
    {h : G.Adj u v} {p : G.Walk v w} (hp : NoBacktrack (.cons h p)) : NoBacktrack p := by
  cases p with
  | nil => trivial
  | cons h₂ q => exact hp.2

private lemma nb_append_left {V : Type} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) (hpq : NoBacktrack (p.append q)) : NoBacktrack p := by
  induction p with
  | nil => trivial
  | cons h₁ p' ih =>
    cases p' with
    | nil => trivial
    | cons h₂ p'' =>
      exact ⟨hpq.1, ih q hpq.2⟩

private lemma nb_append_right {V : Type} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) (hpq : NoBacktrack (p.append q)) : NoBacktrack q := by
  induction p with
  | nil => exact hpq
  | cons h₁ p' ih => exact ih q (nb_cons_tail hpq)

private lemma nb_append {V : Type} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) (hp : NoBacktrack p) (hq : NoBacktrack q)
    (hj : ∀ x, lastVert p = some x → firstVert q = some x → False) :
    NoBacktrack (p.append q) := by
  induction p with
  | nil => exact hq
  | cons h₁ p' ih =>
    cases p' with
    | nil =>
      cases q with
      | nil => trivial
      | cons h₂ q' =>
        refine ⟨?_, hq⟩
        intro heq
        exact hj _ rfl (by simp [firstVert, heq])
    | cons h₂ p'' =>
      exact ⟨hp.1, ih q hp.2 hq (fun x hx => hj x hx)⟩

private lemma lastVert_append_cons_nil {V : Type} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (h : G.Adj v w) :
    lastVert (p.append (.cons h .nil)) = some v := by
  induction p with
  | nil => rfl
  | cons h₁ p' ih =>
    cases p' with
    | nil => rfl
    | cons h₂ p'' => exact ih h

private lemma lastVert_reverse {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : lastVert p.reverse = firstVert p := by
  induction p with
  | nil => rfl
  | cons h₁ p' _ =>
    rw [Walk.reverse_cons]
    exact lastVert_append_cons_nil p'.reverse h₁.symm

private lemma nb_reverse {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : NoBacktrack p) : NoBacktrack p.reverse := by
  induction p with
  | nil => trivial
  | cons h₁ p' ih =>
    rw [Walk.reverse_cons]
    refine nb_append p'.reverse (.cons h₁.symm .nil) (ih (nb_cons_tail hp)) trivial ?_
    intro x hx₁ hx₂
    rw [lastVert_reverse] at hx₁
    cases p' with
    | nil => simp [firstVert] at hx₁
    | cons h₂ p'' =>
      simp only [firstVert, Option.some.injEq] at hx₁ hx₂
      exact hp.1 (hx₂.trans hx₁.symm)

private lemma exists_split_of_mem_edges {V : Type} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {e : Sym2 V} (he : e ∈ w.edges) :
    ∃ (a b : V) (p : G.Walk u a) (h : G.Adj a b) (q : G.Walk b v),
      w = p.append (.cons h q) ∧ s(a, b) = e := by
  induction w with
  | nil => simp at he
  | cons h₁ w' ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨_, _, .nil, h₁, w', rfl, rfl⟩
    · obtain ⟨a, b, p, h, q, rfl, hs⟩ := ih he'
      exact ⟨a, b, .cons h₁ p, h, q, rfl, hs⟩

private lemma exists_dup_edge {V : Type} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hnd : ¬ w.edges.Nodup) :
    ∃ (a₁ b₁ a₂ b₂ : V) (p₁ : G.Walk u a₁) (h₁ : G.Adj a₁ b₁)
      (p₂ : G.Walk b₁ a₂) (h₂ : G.Adj a₂ b₂) (p₃ : G.Walk b₂ v),
      w = p₁.append (.cons h₁ (p₂.append (.cons h₂ p₃))) ∧ s(a₁, b₁) = s(a₂, b₂) := by
  induction w with
  | nil => exact absurd List.nodup_nil hnd
  | @cons a b c h₁ w' ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    push Not at hnd
    by_cases hmem : s(a, b) ∈ w'.edges
    · obtain ⟨a₂, b₂, p₂, h₂, p₃, rfl, hs⟩ := exists_split_of_mem_edges w' hmem
      exact ⟨a, b, a₂, b₂, .nil, h₁, p₂, h₂, p₃, rfl, hs.symm⟩
    · obtain ⟨a₁, b₁, a₂, b₂, p₁, h₁', p₂, h₂, p₃, rfl, hs⟩ := ih (hnd hmem)
      exact ⟨a₁, b₁, a₂, b₂, .cons h₁ p₁, h₁', p₂, h₂, p₃, rfl, hs⟩

private lemma egirth_le_of_closed_nb {V : Type} {G : SimpleGraph V} :
    ∀ n {a : V} (w : G.Walk a a), w.length ≤ n → w ≠ .nil → NoBacktrack w →
      G.egirth ≤ w.length := by
  intro n
  induction n with
  | zero =>
    intro a w hlen hne _
    cases w with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro a w hlen hne hnb
    by_cases hnd : w.edges.Nodup
    · exact (Walk.IsCircuit.mk (Walk.IsTrail.mk hnd) hne).egirth_le_length
    · obtain ⟨a₁, b₁, a₂, b₂, p₁, h₁, p₂, h₂, p₃, hw, hs⟩ := exists_dup_edge w hnd
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hnb' : NoBacktrack (.cons h₁ p₂) :=
          nb_append_left (.cons h₁ p₂) (.cons h₂ p₃) (by
            have := nb_append_right p₁ (.cons h₁ (p₂.append (.cons h₂ p₃))) (hw ▸ hnb)
            simpa [Walk.cons_append] using this)
        have hlt : (Walk.cons h₁ p₂).length < w.length := by
          rw [hw]; simp; omega
        exact (ih (.cons h₁ p₂) (by omega) (by simp) hnb').trans (by exact_mod_cast hlt.le)
      · have hnb_sub := nb_append_right p₁ (.cons h₁ (p₂.append (.cons h₂ p₃))) (hw ▸ hnb)
        cases p₂ with
        | nil =>
          exact absurd rfl hnb_sub.1
        | cons h₃ p₂' =>
          have hnb' : NoBacktrack (.cons h₃ p₂') :=
            nb_append_left (.cons h₃ p₂') (.cons h₂ p₃) (nb_cons_tail hnb_sub)
          have hlt : (Walk.cons h₃ p₂').length < w.length := by
            rw [hw]; simp; omega
          exact (ih (.cons h₃ p₂') (by omega) (by simp) hnb').trans (by exact_mod_cast hlt.le)

private lemma egirth_le_of_ne_nb {V : Type} {G : SimpleGraph V} :
    ∀ n {a b : V} (w₁ w₂ : G.Walk a b),
      w₁.length + w₂.length ≤ n → NoBacktrack w₁ → NoBacktrack w₂ → w₁ ≠ w₂ →
      G.egirth ≤ (w₁.length + w₂.length : ℕ) := by
  intro n
  induction n with
  | zero =>
    intro a b w₁ w₂ hlen _ _ hne
    cases w₁ with
    | nil =>
      cases w₂ with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro a b w₁ w₂ hlen hnb₁ hnb₂ hne
    cases w₁ with
    | nil =>
      have hne₂ : w₂ ≠ .nil := fun h => hne h.symm
      simpa using egirth_le_of_closed_nb w₂.length w₂ le_rfl hne₂ hnb₂
    | cons h₁ p₁ =>
      cases w₂ with
      | nil =>
        simpa using egirth_le_of_closed_nb (Walk.cons h₁ p₁).length (.cons h₁ p₁) le_rfl (by simp) hnb₁
      | cons h₂ p₂ =>
        have hr₁ := nb_reverse (.cons h₁ p₁) hnb₁
        have hr₂ := nb_reverse (.cons h₂ p₂) hnb₂
        have hrne : (Walk.cons h₁ p₁).reverse ≠ (Walk.cons h₂ p₂).reverse := by
          intro h
          apply hne
          simpa using congrArg Walk.reverse h
        cases hrev₁ : (Walk.cons h₁ p₁).reverse with
        | nil =>
          have := congrArg Walk.length hrev₁
          simp at this
        | cons g₁ q₁ =>
          cases hrev₂ : (Walk.cons h₂ p₂).reverse with
          | nil =>
            have := congrArg Walk.length hrev₂
            simp at this
          | cons g₂ q₂ =>
            rename_i y₁ y₂
            by_cases hy : y₁ = y₂
            · subst hy
              have hqne : q₁ ≠ q₂ := by
                intro hq
                subst hq
                exact hrne (hrev₁.trans hrev₂.symm)
              have hl₁ : q₁.length + 1 = (Walk.cons h₁ p₁).length := by
                have := congrArg Walk.length hrev₁
                simpa using this.symm
              have hl₂ : q₂.length + 1 = (Walk.cons h₂ p₂).length := by
                have := congrArg Walk.length hrev₂
                simpa using this.symm
              have hres := ih q₁ q₂ (by omega) (nb_cons_tail (hrev₁ ▸ hr₁)) (nb_cons_tail (hrev₂ ▸ hr₂)) hqne
              exact hres.trans (by exact_mod_cast (by omega : q₁.length + q₂.length ≤ (Walk.cons h₁ p₁).length + (Walk.cons h₂ p₂).length))
            · have hnb_app : NoBacktrack ((Walk.cons h₁ p₁).append (Walk.cons h₂ p₂).reverse) := by
                refine nb_append (.cons h₁ p₁) (Walk.cons h₂ p₂).reverse hnb₁ hr₂ ?_
                intro x hx₁ hx₂
                have hlv : lastVert (.cons h₁ p₁) = firstVert (Walk.cons h₁ p₁).reverse := by
                  rw [← lastVert_reverse, Walk.reverse_reverse]
                rw [hlv, hrev₁] at hx₁
                rw [hrev₂] at hx₂
                simp only [firstVert, Option.some.injEq] at hx₁ hx₂
                exact hy (hx₁.trans hx₂.symm)
              have hres := egirth_le_of_closed_nb _ _ le_rfl (by simp) hnb_app
              rw [Walk.length_append, Walk.length_reverse] at hres
              exact hres

private abbrev NBW {V : Type} (G : SimpleGraph V) (v₀ : V) (d : ℕ) : Type :=
  { f : Fin (d + 1) → V //
    f 0 = v₀ ∧
    (∀ i : Fin d, G.Adj (f i.castSucc) (f i.succ)) ∧
    (∀ (i : ℕ) (hi : i + 2 ≤ d), f ⟨i, by omega⟩ ≠ f ⟨i + 2, by omega⟩) }

private abbrev NBW.init {V : Type} {G : SimpleGraph V} {v₀ : V} {d : ℕ}
    (w : NBW G v₀ (d + 1)) : NBW G v₀ d :=
  ⟨fun i => w.1 i.castSucc, w.2.1,
    fun i => w.2.2.1 i.castSucc,
    fun i hi => w.2.2.2 i (by omega)⟩

private def NBW.toWalk {V : Type} {G : SimpleGraph V} {v₀ : V} :
    ∀ {d : ℕ} (w : NBW G v₀ d), G.Walk v₀ (w.1 (Fin.last d))
  | 0, w => Walk.nil.copy rfl w.2.1.symm
  | d + 1, w => (NBW.toWalk (NBW.init w)).concat (w.2.2.1 (Fin.last d))

private lemma nb_copy {V : Type} {G : SimpleGraph V} {u v u' v' : V}
    (w : G.Walk u v) (hu : u = u') (hv : v = v') (h : NoBacktrack w) :
    NoBacktrack (w.copy hu hv) := by
  subst hu; subst hv; exact h

private lemma length_copy_eq {V : Type} {G : SimpleGraph V} {u v u' v' : V}
    (w : G.Walk u v) (hu : u = u') (hv : v = v') :
    (w.copy hu hv).length = w.length := by
  subst hu; subst hv; rfl

private lemma NBW.toWalk_length {V : Type} {G : SimpleGraph V} {v₀ : V} :
    ∀ {d : ℕ} (w : NBW G v₀ d), (NBW.toWalk w).length = d
  | 0, w => by rw [NBW.toWalk, length_copy_eq]; rfl
  | d + 1, w => by rw [NBW.toWalk, Walk.length_concat, NBW.toWalk_length (NBW.init w)]

private lemma NBW.lastVert_toWalk {V : Type} {G : SimpleGraph V} {v₀ : V} :
    ∀ {d : ℕ} (w : NBW G v₀ (d + 1)),
      lastVert (NBW.toWalk w) = some (w.1 (Fin.last d).castSucc)
  | d, w => by
    rw [NBW.toWalk, Walk.concat_eq_append]
    exact lastVert_append_cons_nil _ _

private lemma lastVert_copy_nil {V : Type} {G : SimpleGraph V} {u v : V} (h : u = v) :
    lastVert (Walk.nil.copy (G := G) rfl h) = none := by
  subst h; rfl

private lemma sig_eq_of_copy_eq {V : Type} {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk a c} (heq : b = c) (h : p.copy rfl heq = q) :
    (⟨b, p⟩ : (u : V) × G.Walk a u) = ⟨c, q⟩ := by
  subst heq
  exact congrArg (Sigma.mk b) h

private lemma NBW.nb_toWalk {V : Type} {G : SimpleGraph V} {v₀ : V} :
    ∀ {d : ℕ} (w : NBW G v₀ d), NoBacktrack (NBW.toWalk w)
  | 0, w => nb_copy Walk.nil rfl w.2.1.symm trivial
  | 1, w => by
    rw [NBW.toWalk, Walk.concat_eq_append]
    refine nb_append _ _ (nb_copy Walk.nil rfl w.2.1.symm trivial) trivial ?_
    intro x hx₁ _
    change lastVert (Walk.nil.copy (G := G) rfl w.2.1.symm) = some x at hx₁
    rw [lastVert_copy_nil] at hx₁
    simp at hx₁
  | d + 2, w => by
    rw [NBW.toWalk, Walk.concat_eq_append]
    refine nb_append _ _ (NBW.nb_toWalk (NBW.init w)) trivial ?_
    intro x hx₁ hx₂
    rw [NBW.lastVert_toWalk (NBW.init w)] at hx₁
    simp only [firstVert, Option.some.injEq] at hx₁ hx₂
    have hne := w.2.2.2 d (by omega)
    apply hne
    have h1 : w.1 ⟨d, by omega⟩ = x := hx₁
    have h2 : w.1 ⟨d + 2, by omega⟩ = x := by simpa [Fin.last] using hx₂
    exact h1.trans h2.symm

private lemma walk_concat_sig_inj {V : Type} {G : SimpleGraph V} {a b c b' c' : V}
    {p : G.Walk a b} {h : G.Adj b c} {p' : G.Walk a b'} {h' : G.Adj b' c'}
    (heq : (⟨c, p.concat h⟩ : (u : V) × G.Walk a u) = ⟨c', p'.concat h'⟩) :
    (⟨b, p⟩ : (u : V) × G.Walk a u) = ⟨b', p'⟩ := by
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp heq
  rw [heq_eq_eq] at h2
  have hrev := congrArg Walk.reverse h2
  simp only [Walk.reverse_concat] at hrev
  generalize hq : p.reverse = q at hrev
  generalize hq' : p'.reverse = q' at hrev
  cases hrev
  have hp : p = p' := by
    have := congrArg Walk.reverse (hq.trans hq'.symm)
    simpa using this
  rw [hp]

private lemma NBW.toWalk_inj {V : Type} {G : SimpleGraph V} {v₀ : V} :
    ∀ {d : ℕ} {w₁ w₂ : NBW G v₀ d},
      (⟨w₁.1 (Fin.last d), NBW.toWalk w₁⟩ : (u : V) × G.Walk v₀ u) =
      ⟨w₂.1 (Fin.last d), NBW.toWalk w₂⟩ → w₁ = w₂
  | 0, w₁, w₂, _ => by
    ext i
    fin_cases i
    exact w₁.2.1.trans w₂.2.1.symm
  | d + 1, w₁, w₂, heq => by
    have hlast : w₁.1 (Fin.last (d + 1)) = w₂.1 (Fin.last (d + 1)) := by
      simpa using congrArg Sigma.fst heq
    have hsig : (⟨(NBW.init w₁).1 (Fin.last d), NBW.toWalk (NBW.init w₁)⟩ : (u : V) × G.Walk v₀ u) =
        ⟨(NBW.init w₂).1 (Fin.last d), NBW.toWalk (NBW.init w₂)⟩ :=
      walk_concat_sig_inj heq
    have hinit := NBW.toWalk_inj hsig
    ext i
    refine Fin.lastCases hlast ?_ i
    intro j
    exact congrArg (fun w => w.1 j) hinit

private lemma card_NBW_zero {V : Type} [Fintype V] (G : SimpleGraph V) (v₀ : V)
    [Fintype (NBW G v₀ 0)] :
    Fintype.card (NBW G v₀ 0) = 1 := by
  let e : NBW G v₀ 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => v₀, rfl, fun i => Fin.elim0 i, fun i hi => by omega⟩
      left_inv := fun w => by ext i; fin_cases i; exact w.2.1.symm
      right_inv := fun () => rfl }
  exact Fintype.card_congr e

private lemma card_NBW_one {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) (k : ℕ) (hreg : G.IsRegularOfDegree k) [Fintype (NBW G v₀ 1)] :
    Fintype.card (NBW G v₀ 1) = k := by
  let e : NBW G v₀ 1 ≃ G.neighborFinset v₀ :=
    { toFun := fun w => ⟨w.1 1, (G.mem_neighborFinset v₀ (w.1 1)).2 (by simpa [w.2.1] using w.2.2.1 0)⟩
      invFun := fun y =>
        ⟨![v₀, y.1], rfl,
          fun i => by fin_cases i; exact (G.mem_neighborFinset v₀ y.1).1 y.2,
          fun i hi => by omega⟩
      left_inv := fun w => by
        ext i
        fin_cases i
        · exact w.2.1.symm
        · rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, G.card_neighborFinset_eq_degree, hreg.degree_eq v₀]

private lemma card_NBW_succ_succ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) (k : ℕ) (hreg : G.IsRegularOfDegree k) (d : ℕ)
    [Fintype (NBW G v₀ (d + 2))] [Fintype (NBW G v₀ (d + 1))] :
    Fintype.card (NBW G v₀ (d + 2)) = Fintype.card (NBW G v₀ (d + 1)) * (k - 1) := by
  classical
  let e : NBW G v₀ (d + 2) ≃
      Σ w : NBW G v₀ (d + 1),
        { y : V // y ∈ (G.neighborFinset (w.1 (Fin.last (d + 1)))).erase (w.1 (Fin.last d).castSucc) } :=
    { toFun := fun w =>
        ⟨NBW.init w, ⟨w.1 (Fin.last (d + 2)), Finset.mem_erase.2
          ⟨fun h => w.2.2.2 d (by omega) h.symm,
            (G.mem_neighborFinset _ _).2 (w.2.2.1 (Fin.last (d + 1)))⟩⟩⟩
      invFun := fun ⟨w, ⟨y, hy⟩⟩ =>
        ⟨Fin.snoc (α := fun _ => V) w.1 y,
          by
            change Fin.snoc (α := fun _ => V) w.1 y (0 : Fin (d + 2)).castSucc = v₀
            rw [Fin.snoc_castSucc]
            exact w.2.1,
          fun i => by
            refine Fin.lastCases ?_ ?_ i
            · change G.Adj (Fin.snoc (α := fun _ => V) w.1 y (Fin.last (d + 1)).castSucc)
                (Fin.snoc (α := fun _ => V) w.1 y (Fin.last (d + 2)))
              rw [Fin.snoc_castSucc, Fin.snoc_last]
              exact (G.mem_neighborFinset _ _).1 (Finset.mem_erase.1 hy).2
            · intro j
              change G.Adj (Fin.snoc (α := fun _ => V) w.1 y j.castSucc.castSucc)
                (Fin.snoc (α := fun _ => V) w.1 y j.succ.castSucc)
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact w.2.2.1 j,
          fun i hi => by
            by_cases hlt : i + 2 ≤ d + 1
            · have h1 : (⟨i, by omega⟩ : Fin (d + 3)) = (⟨i, by omega⟩ : Fin (d + 2)).castSucc := rfl
              have h2 : (⟨i + 2, by omega⟩ : Fin (d + 3)) = (⟨i + 2, by omega⟩ : Fin (d + 2)).castSucc := rfl
              rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact w.2.2.2 i hlt
            · have hi_eq : i = d := by omega
              subst i
              have h1 : (⟨d, by omega⟩ : Fin (d + 3)) = (Fin.last d).castSucc.castSucc := rfl
              have h2 : (⟨d + 2, by omega⟩ : Fin (d + 3)) = Fin.last (d + 2) := rfl
              rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
              exact Ne.symm (Finset.mem_erase.1 hy).1⟩
      left_inv := fun w => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j
          simp [Fin.snoc_castSucc]
      right_inv := fun ⟨w, ⟨y, hy⟩⟩ => by
        refine Sigma.ext (by ext i; simp [Fin.snoc_castSucc]) ?_
        dsimp only
        exact (Subtype.heq_iff_coe_eq fun z => by
          have : (Fin.snoc (α := fun _ => V) w.1 y (Fin.last (d + 1)).castSucc) = w.1 (Fin.last (d + 1)) :=
            Fin.snoc_castSucc _ _ _
          have : (Fin.snoc (α := fun _ => V) w.1 y (Fin.last d).castSucc.castSucc) = w.1 (Fin.last d).castSucc :=
            Fin.snoc_castSucc _ _ _
          simp [*]).2 (by simp [Fin.snoc_last]) }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfiber : ∀ w : NBW G v₀ (d + 1),
      Fintype.card { y : V // y ∈ (G.neighborFinset (w.1 (Fin.last (d + 1)))).erase (w.1 (Fin.last d).castSucc) } = k - 1 := by
    intro w
    have hadj : G.Adj (w.1 (Fin.last (d + 1))) (w.1 (Fin.last d).castSucc) :=
      (w.2.2.1 (Fin.last d)).symm
    rw [Fintype.card_coe, Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).2 hadj),
      G.card_neighborFinset_eq_degree, hreg.degree_eq]
  rw [Finset.sum_congr rfl fun w _ => hfiber w, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma card_NBW_succ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) (k : ℕ) (hreg : G.IsRegularOfDegree k) :
    ∀ (d : ℕ) [Fintype (NBW G v₀ (d + 1))],
      Fintype.card (NBW G v₀ (d + 1)) = k * (k - 1) ^ d := by
  intro d
  induction d with
  | zero =>
    intro _
    simpa using card_NBW_one G v₀ k hreg
  | succ d ih =>
    intro _
    classical
    rw [card_NBW_succ_succ G v₀ k hreg d, ih, pow_succ, mul_assoc]

end OMA.S_mo_141883_Proof

open OMA.S_mo_141883_Proof

theorem OMA.solution : type_of% @OMA.S_mo_141883.main := by
  classical
  intro V _ hne G _ k r hreg hg
  obtain ⟨v₀⟩ := hne
  let f : (Σ d : Fin (r + 1), NBW G v₀ d.1) → V := fun ⟨d, w⟩ => w.1 (Fin.last d.1)
  have hf : Function.Injective f := by
    rintro ⟨⟨d₁, hd₁⟩, w₁⟩ ⟨⟨d₂, hd₂⟩, w₂⟩ heq
    dsimp only [f] at heq
    by_contra hne_pair
    have hw_ne : (⟨w₁.1 (Fin.last d₁), NBW.toWalk w₁⟩ : (u : V) × G.Walk v₀ u) ≠
        ⟨w₂.1 (Fin.last d₂), NBW.toWalk w₂⟩ := by
      intro hsig
      have hlen : d₁ = d₂ := by
        have h1 : (NBW.toWalk w₁).length = d₁ := NBW.toWalk_length w₁
        have h2 : (NBW.toWalk w₂).length = d₂ := NBW.toWalk_length w₂
        have h3 := congrArg (fun p : (u : V) × G.Walk v₀ u => p.2.length) hsig
        dsimp only at h3
        omega
      subst hlen
      exact hne_pair (by simp [NBW.toWalk_inj hsig])
    have hw_eq : (NBW.toWalk w₁).copy rfl heq ≠ NBW.toWalk w₂ := by
      intro h
      exact hw_ne (sig_eq_of_copy_eq heq h)
    have hnb₁ : NoBacktrack ((NBW.toWalk w₁).copy rfl heq) :=
      nb_copy (NBW.toWalk w₁) rfl heq (NBW.nb_toWalk w₁)
    have hnb₂ : NoBacktrack (NBW.toWalk w₂) := NBW.nb_toWalk w₂
    have hle := egirth_le_of_ne_nb _ ((NBW.toWalk w₁).copy rfl heq) (NBW.toWalk w₂)
      le_rfl hnb₁ hnb₂ hw_eq
    have hlen_sum : ((NBW.toWalk w₁).copy rfl heq).length + (NBW.toWalk w₂).length ≤ 2 * r := by
      rw [length_copy_eq, NBW.toWalk_length, NBW.toWalk_length]; omega
    have hcontr : ((2 * r + 1 : ℕ) : ℕ∞) ≤ ((2 * r : ℕ) : ℕ∞) :=
      hg.trans (hle.trans (by exact_mod_cast hlen_sum))
    have : 2 * r + 1 ≤ 2 * r := by exact_mod_cast hcontr
    omega
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sigma, Fin.sum_univ_succ] at hcard
  have h0 : Fintype.card (NBW G v₀ (0 : Fin (r + 1)).1) = 1 := card_NBW_zero G v₀
  have hsum : (∑ x : Fin r, Fintype.card (NBW G v₀ x.succ.1)) =
      ∑ d ∈ Finset.range r, k * (k - 1) ^ d := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun x _ => card_NBW_succ G v₀ k hreg x.1
  omega
