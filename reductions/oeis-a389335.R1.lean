import OMAStatements.S_oeis_a389335

/-!
# An induction for three-colour cycle Ramsey numbers

A least failing length n would force shorter monochromatic cycles inside
EVERY image of the corresponding smaller host, with the colour allowed
to depend on the image. Every vertex off a monochromatic (n-1)-cycle
would have at most half of its vertices as neighbours in that colour.
We prove the latter by inserting the external vertex on a suitable edge.

The related cycleGraph formulation has a four-cycle base proof by
@lettucrisp in proofs/Erdos556.erdos_556.R1.H1.lean.
-/

namespace OMA.R_oeis_a389335_R1
open SimpleGraph SimpleGraph.Walk
open OMA.S_oeis_a389335

def H1 : Prop := ForcesMonoCycle 4 13

def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n →
    ∀ c : Sym2 (Fin (4 * n - 3)) → Fin 3,
      (∀ k : ℕ, 4 ≤ k → k < n → ∀ f : Fin (4 * k - 3) ↪ Fin (4 * n - 3),
        ∃ (i : Fin 3) (v : Fin (4 * n - 3))
          (w : (⊤ : SimpleGraph (Fin (4 * n - 3))).Walk v v),
          w.IsCycle ∧ w.length = k ∧ (∀ e ∈ w.edges, c e = i) ∧
          ∀ u ∈ w.support, u ∈ Set.range f) →
      (∀ (i : Fin 3) (v : Fin (4 * n - 3))
          (w : (⊤ : SimpleGraph (Fin (4 * n - 3))).Walk v v),
        w.IsCycle → w.length + 1 = n → (∀ e ∈ w.edges, c e = i) →
        ∀ x ∉ w.support,
          (∀ u v, s(u,v) ∈ w.edges → c s(x,u) = i → c s(x,v) ≠ i) ∧
          2 * w.support.tail.countP (fun u => decide (c s(x,u) = i)) ≤ w.length) →
      ∃ (i : Fin 3) (v : Fin (4 * n - 3))
          (w : (⊤ : SimpleGraph (Fin (4 * n - 3))).Walk v v),
        w.IsCycle ∧ w.length = n ∧ ∀ e ∈ w.edges, c e = i

section
variable {V : Type} {a b : V}

/-- Endpoints contribute half weight, so the estimate telescopes. -/
theorem independent_positions (p : (⊤ : SimpleGraph V).Walk a b)
    (mark : V → Bool)
    (h : ∀ u v, s(u,v) ∈ p.edges → mark u = true → mark v = true → False) :
    2 * p.support.tail.countP mark + (if mark a then 1 else 0) ≤
      p.length + (if mark b then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    have rem := ih (fun i j he => h i j (by simp [he]))
    have gap := h u v (by simp)
    have split : p.support = v :: p.support.tail := by
      cases p <;> rfl
    rw [support_cons,List.tail_cons,split,List.countP_cons,length_cons]
    cases hu : mark u <;> cases hv : mark v <;> simp [hu,hv] at gap rem ⊢ <;> omega

set_option maxHeartbeats 600000 in
theorem insert_path (p : (⊤ : SimpleGraph V).Walk a b) (hp : p.IsPath)
    (x : V) (hx : x ∉ p.support)
    (c : Sym2 V → Fin 3) (i : Fin 3)
    (mono : ∀ e ∈ p.edges, c e = i)
    (u v : V) (edge : s(u,v) ∈ p.edges) (hu : c s(x,u) = i) (hv : c s(x,v) = i) :
    ∃ q : (⊤ : SimpleGraph V).Walk a b,
      q.IsPath ∧ q.length = p.length + 1 ∧ (∀ e ∈ q.edges, c e = i) ∧
      (∀ t ∈ q.support, t = x ∨ t ∈ p.support) ∧
      ∀ e ∈ q.edges, x ∈ e ∨ e ∈ p.edges := by
  induction p with
  | nil => simp at edge
  | @cons a b z h p ih =>
    rw [cons_isPath_iff] at hp
    rw [support_cons,List.mem_cons,not_or] at hx
    rw [edges_cons,List.mem_cons] at edge
    have old : ∀ e ∈ p.edges, c e = i := fun e he => mono e (by simp [he])
    rcases edge with eq|hit
    · have colors : c s(x,a) = i ∧ c s(x,b) = i := by
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨hu,hv⟩
        · exact ⟨hv,hu⟩
      have ax : (⊤ : SimpleGraph V).Adj a x := (top_adj _ _).mpr (Ne.symm hx.1)
      have xb : (⊤ : SimpleGraph V).Adj x b :=
        (top_adj _ _).mpr (fun e => hx.2 (e.symm ▸ p.start_mem_support))
      have path : (cons ax (cons xb p)).IsPath := by
        apply (hp.1.cons hx.2).cons
        rw [support_cons,List.mem_cons,not_or]
        exact ⟨Ne.symm hx.1,hp.2⟩
      refine ⟨cons ax (cons xb p),path,by simp,?_,?_,?_⟩
      · intro e he
        simp only [edges_cons,List.mem_cons] at he
        rcases he with rfl|rfl|he
        · rw [Sym2.eq_swap]
          exact colors.1
        · exact colors.2
        · exact old e he
      · intro t ht
        simp only [support_cons,List.mem_cons] at ht ⊢
        exact ht.imp_right id |>.elim (fun h => Or.inr (Or.inl h))
          (fun h => h.imp_right Or.inr)
      · intro e he
        simp only [edges_cons,List.mem_cons] at he ⊢
        rcases he with rfl|rfl|he
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inr he)
    · obtain ⟨q,hq,len,col,sub,edges⟩ := ih hp.1 hx.2 old hit
      have fresh : a ∉ q.support := fun e =>
        (sub a e).elim (fun hax => hx.1 hax.symm) hp.2
      refine ⟨cons h q,hq.cons fresh,by simp [len],?_,?_,?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl|he
        · exact mono _ (by simp)
        · exact col e he
      · intro t ht
        simp only [support_cons,List.mem_cons] at ht ⊢
        rcases ht with ht|ht
        · exact Or.inr (Or.inl ht)
        · exact (sub t ht).imp_right Or.inr
      · intro e he
        simp only [edges_cons,List.mem_cons] at he ⊢
        rcases he with he|he
        · exact Or.inr (Or.inl he)
        · exact (edges e he).imp_right Or.inr

theorem insert_cycle (p : (⊤ : SimpleGraph V).Walk a a)
    (hp : p.IsCycle) (x : V) (hx : x ∉ p.support)
    (c : Sym2 V → Fin 3) (i : Fin 3)
    (mono : ∀ e ∈ p.edges, c e = i)
    (u v : V) (edge : s(u,v) ∈ p.edges) (hu : c s(x,u) = i) (hv : c s(x,v) = i) :
    ∃ q : (⊤ : SimpleGraph V).Walk a a,
      q.IsCycle ∧ q.length = p.length + 1 ∧ ∀ e ∈ q.edges, c e = i := by
  cases p with
  | nil => simp at edge
  | @cons _ b _ h p =>
    rw [cons_isCycle_iff] at hp
    rw [support_cons,List.mem_cons,not_or] at hx
    rw [edges_cons,List.mem_cons] at edge
    have old : ∀ e ∈ p.edges, c e = i := fun e he => mono e (by simp [he])
    rcases edge with eq|hit
    · have colors : c s(x,a) = i ∧ c s(x,b) = i := by
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨hu,hv⟩
        · exact ⟨hv,hu⟩
      have ax : (⊤ : SimpleGraph V).Adj a x := (top_adj _ _).mpr (Ne.symm hx.1)
      have xb : (⊤ : SimpleGraph V).Adj x b :=
        (top_adj _ _).mpr (fun e => hx.2 (e.symm ▸ p.start_mem_support))
      refine ⟨cons ax (cons xb p),?_,by simp,?_⟩
      · rw [cons_isCycle_iff]
        refine ⟨hp.1.cons hx.2,?_⟩
        rw [edges_cons,List.mem_cons,not_or]
        refine ⟨?_,fun he => hx.2 (p.snd_mem_support_of_mem_edges he)⟩
        intro he
        rcases Sym2.eq_iff.mp he with ⟨e,_⟩|⟨e,_⟩
        · exact hx.1 e.symm
        · exact (top_adj _ _).mp h e
      · intro e he
        simp only [edges_cons,List.mem_cons] at he
        rcases he with rfl|rfl|he
        · rw [Sym2.eq_swap]
          exact colors.1
        · exact colors.2
        · exact old e he
    · obtain ⟨q,hq,len,col,_,edges⟩ := insert_path p hp.1 x hx.2 c i old u v hit hu hv
      refine ⟨cons h q,?_,by simp [len],?_⟩
      · rw [cons_isCycle_iff]
        refine ⟨hq,fun he => ?_⟩
        rcases edges _ he with hm|hm
        · have xb : x ≠ b := fun e => hx.2 (e.symm ▸ p.start_mem_support)
          simp [hx.1,xb] at hm
        · exact hp.2 hm
      · intro e he
        rcases List.mem_cons.mp he with rfl|he
        · exact mono _ (by simp)
        · exact col e he

end

theorem on_image {m N k : ℕ} (h : ForcesMonoCycle k m)
    (c : Sym2 (Fin N) → Fin 3) (f : Fin m ↪ Fin N) :
    ∃ (i : Fin 3) (v : Fin N) (w : (⊤ : SimpleGraph (Fin N)).Walk v v),
      w.IsCycle ∧ w.length = k ∧ (∀ e ∈ w.edges, c e = i) ∧
      ∀ u ∈ w.support, u ∈ Set.range f := by
  let g : (⊤ : SimpleGraph (Fin m)) →g (⊤ : SimpleGraph (Fin N)) :=
    ⟨f,fun {a b} h => (top_adj _ _).mpr (fun eq => (top_adj _ _).mp h (f.injective eq))⟩
  obtain ⟨i,v,w,hc,hl,hm⟩ := h (fun e => c (Sym2.map f e))
  have hg : Function.Injective g := f.injective
  refine ⟨i,g v,w.map g,hc.map hg,by rw [length_map,hl],?_,?_⟩
  · intro e he
    rw [edges_map] at he
    obtain ⟨e',he',ee⟩ := List.mem_map.mp he
    rw [← ee]
    exact hm e' he'
  · intro u hu
    rw [Walk.support_map] at hu
    obtain ⟨u',_,eu⟩ := List.mem_map.mp hu
    exact ⟨u',eu⟩

theorem uniform (base : H1) (step : H2) (n : ℕ) (hn : 4 ≤ n) :
    ForcesMonoCycle n (4 * n - 3) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases four : n = 4
    · subst n
      exact base
    intro c
    have shorter (k : ℕ) (hk : 4 ≤ k) (kn : k < n)
        (f : Fin (4 * k - 3) ↪ Fin (4 * n - 3)) := on_image (ih k kn hk) c f
    by_contra fail
    apply fail
    apply step n (by omega) c shorter
    intro i v w cyc len mono x hx
    have no (u z) (e : s(u,z) ∈ w.edges) (hu : c s(x,u) = i) (hz : c s(x,z) = i) : False := by
      obtain ⟨q,hq,lq,mq⟩ := insert_cycle w cyc x hx c i mono u z e hu hz
      exact fail ⟨i,v,q,hq,lq.trans len,mq⟩
    refine ⟨no,?_⟩
    have h := independent_positions w (fun u => decide (c s(x,u) = i))
      (fun u z e hu hz => no u z e (of_decide_eq_true hu) (of_decide_eq_true hz))
    exact Nat.le_of_add_le_add_right h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389335.main := by
  intro base step n hn
  exact Nat.sInf_le (uniform base step n hn)

end OMA.R_oeis_a389335_R1
