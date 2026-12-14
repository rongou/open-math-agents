import OMAStatements.S_oeis_a356080
import Mathlib

open OMA.S_oeis_a356080
namespace OMA.Munn

def Admissible (p : List ℕ) : Prop :=
  p.head? = some 0 ∧ p.Nodup ∧ ∀ i : ℕ, (hi : i + 1 < p.length) →
    Nat.dist (p[i]'(by omega)) p[i+1] = i + 1

lemma valid_iff {p : List ℕ} : ValidPath p ↔ Admissible p := by
  unfold ValidPath Admissible
  constructor <;> rintro ⟨h, hn, hs⟩ <;> refine ⟨h, hn, fun i hi => ?_⟩
  · simpa only [List.getD_eq_getElem _ _ (by omega : i < p.length), List.getD_eq_getElem _ _ hi] using hs i hi
  · rw [List.getD_eq_getElem _ _ (by omega : i < p.length), List.getD_eq_getElem _ _ hi]
    exact hs i hi

lemma prefix_ok {p s : List ℕ} (hp : p ≠ []) (h : Admissible (p ++ s)) : Admissible p := by
  refine ⟨?_, (List.nodup_append.mp h.2.1).1, ?_⟩
  · simpa [List.head?_append_of_ne_nil _ hp] using h.1
  · intro i hi
    have e := h.2.2 i (by simp; omega)
    rwa [List.getElem_append_left (by omega : i < p.length), List.getElem_append_left hi] at e

def Record (p : List ℕ) (x : ℕ) : Prop :=
  Admissible p ∧ p.getLast? = some x ∧ ∀ y ∈ p, y ≤ x

def Reach (p : List ℕ) (x d : ℕ) : Prop :=
  ∃ t, Record (p ++ t) x ∧ (p ++ t).length = d

lemma trajectory {p : List ℕ} {x d n : ℕ} {f : ℕ → ℕ}
    (hp : Record p x) (hd : p.length = d) (hn : 0 < n)
    (h₀ : Nat.dist x (f 0) = d)
    (hs : ∀ i, i + 1 < n → Nat.dist (f i) (f (i + 1)) = d + i + 1)
    (hu : ∀ i j, i < n → j < n → f i = f j → i = j)
    (hf : ∀ i, i < n → f i ∉ p) (hb : ∀ i, i < n → f i ≤ f (n - 1))
    (hx : x ≤ f (n - 1)) :
    Record (p ++ List.ofFn (fun i : Fin n => f i.val)) (f (n - 1)) := by
  let r := List.ofFn (fun i : Fin n => f i.val)
  have len : r.length = n := List.length_ofFn
  have nz : 0 < d := by
    rw [← hd]
    apply List.length_pos_iff.mpr
    intro e
    simpa [e] using hp.2.1
  have old : p[d - 1]'(by omega) = x := by
    have h := hp.2.1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    simpa [hd] using h
  refine ⟨⟨by simp [List.head?_append, hp.1.1], ?_, ?_⟩, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨hp.1.2.1, List.nodup_ofFn.mpr ?_, ?_⟩
    · intro i j e
      exact Fin.ext (hu _ _ i.isLt j.isLt e)
    · intro a ha b hb' e
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb'
      exact hf _ i.isLt (e ▸ ha)
  · intro i hi
    have bound : i + 1 < d + n := by simpa [hd, len] using hi
    by_cases h : i + 1 < d
    · rw [List.getElem_append_left (by omega : i < p.length),
        List.getElem_append_left (by omega : i + 1 < p.length)]
      exact hp.1.2.2 _ _
    by_cases h' : i < d
    · have eq : i = d - 1 := by omega
      rw [List.getElem_append_left (by omega : i < p.length),
        List.getElem_append_right (by omega : p.length ≤ i + 1), List.getElem_ofFn]
      simp only [show i + 1 - p.length = 0 by omega]
      convert h₀ using 2 <;> try omega
      convert old using 2
    · rw [List.getElem_append_right (by omega : p.length ≤ i),
        List.getElem_append_right (by omega : p.length ≤ i + 1), List.getElem_ofFn,
        List.getElem_ofFn]
      simp only [hd, show i + 1 - d = i - d + 1 by omega]
      convert hs (i - d) (by omega) using 1
      omega
  · rw [List.getLast?_append_of_ne_nil _ (List.length_pos_iff.mp (by omega : 0 < r.length)),
      List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_ofFn]
    simp only [len]
  · intro y hy
    rcases List.mem_append.mp hy with ho | hr
    · exact (hp.2.2 y ho).trans hx
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact hb _ i.isLt

lemma last_mem {l : List ℕ} {a : ℕ} (h : l.getLast? = some a) : a ∈ l := by
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp

lemma cut {p t : List ℕ} {m z : ℕ} (h : Record (p ++ t) z) (hm : m ∈ t) (hz : m < z) :
    ∃ r, Suitable p m r := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  let r := a ++ [m]
  have e : p ++ (a ++ m :: b) = (p ++ r) ++ b := by simp [r, List.append_assoc]
  rw [e] at h
  have nr : p ++ r ≠ [] := by simp [r, ← List.append_assoc]
  have nb : b ≠ [] := by
    intro eq
    have : m = z := by simpa [eq, r, ← List.append_assoc] using h.2.1
    omega
  have last := h.2.1
  rw [List.getLast?_append_of_ne_nil _ nb] at last
  refine ⟨r, by simp [r], valid_iff.mpr (prefix_ok nr h.1), b, z, last, valid_iff.mpr h.1, ?_⟩
  obtain ⟨c, rfl⟩ := List.getLast?_eq_some_iff.mp last
  intro y hy
  have hy' : y ∈ (p ++ r) ++ c := by simpa using hy
  have hn : ((p ++ r) ++ c ++ [z]).Nodup := by simpa only [List.append_assoc] using h.1.2.1
  have hin : y ∈ (p ++ r) ++ (c ++ [z]) := by
    rw [← List.append_assoc]
    exact List.mem_append_left _ hy'
  exact lt_of_le_of_ne (h.2.2 _ hin)
    ((List.nodup_append.mp hn).2.2 _ hy' _ (by simp))

lemma pack {p s : List ℕ} {b : ℕ} (h : Admissible (p ++ s)) (last : s.getLast? = some b)
    (hb : ∀ x ∈ p, x < b) : ∃ z d, 0 < d ∧ Reach p z d := by
  have bm := List.mem_append_right p (last_mem last)
  have ne : (p ++ s).toFinset.Nonempty := ⟨b, List.mem_toFinset.mpr bm⟩
  let z := (p ++ s).toFinset.max' ne
  have mz : z ∈ p ++ s := List.mem_toFinset.mp (Finset.max'_mem _ _)
  have bound : ∀ x ∈ p ++ s, x ≤ z := fun x hx => Finset.le_max' _ _ (List.mem_toFinset.mpr hx)
  have zs : z ∈ s := by
    rcases List.mem_append.mp mz with hp | hs
    · exact False.elim ((Nat.not_lt_of_ge (bound b bm)) (hb z hp))
    · exact hs
  obtain ⟨a, c, es⟩ := List.append_of_mem zs
  let q := p ++ (a ++ [z])
  have hn : q ≠ [] := by simp [q, ← List.append_assoc]
  have he : p ++ s = q ++ c := by rw [es]; simp [q, List.append_assoc]
  refine ⟨z, q.length, List.length_pos_iff.mpr hn, a ++ [z], ⟨prefix_ok hn (he ▸ h), ?_, ?_⟩, rfl⟩
  · simp [← List.append_assoc]
  · intro x hx
    apply bound
    rw [he]
    exact List.mem_append_left _ hx

-- The growth and descent follow the construction of samyycX.
def zig (x d i : ℕ) : ℕ :=
  if i % 2 = 0 then x + d - i / 2 else x + 2*d + i / 2 + 1

lemma zig_properties {x d k : ℕ} (hk : k < d) :
    zig x d 0 = x + d ∧ zig x d (2*k+1) = x+2*d+k+1 ∧
    (∀ i < 2*k+2, x < zig x d i ∧ zig x d i ≤ x+2*d+k+1) ∧
    (∀ i, i+1 < 2*k+2 → Nat.dist (zig x d i) (zig x d (i+1)) = d+i+1) ∧
    (∀ i j, i < 2*k+2 → j < 2*k+2 → zig x d i = zig x d j → i = j) := by
  refine ⟨by simp [zig], ?_, ?_, ?_, ?_⟩
  · unfold zig
    split <;> omega
  · intro i hi
    unfold zig
    split <;> omega
  · intro i hi
    unfold zig Nat.dist
    split <;> split <;> omega
  · intro i j hi hj h
    unfold zig at h
    split at h <;> split at h <;> omega

lemma stretch {p : List ℕ} {x d k : ℕ} (h : Reach p x d) (hk : k < d) :
    Reach p (x+2*d+k+1) (d+2*k+2) := by
  obtain ⟨t,hp,hd⟩ := h
  obtain ⟨hstart,hend,hband,hstep,huniq⟩ := zig_properties (x := x) hk
  let n := 2*k+2
  let f := zig x d
  let r := List.ofFn (fun i : Fin n => f i.val)
  have he : f (n-1) = x+2*d+k+1 := by
    change zig x d (2*k+2-1) = _
    rwa [show 2*k+2-1 = 2*k+1 by omega]
  have hres := trajectory (n := n) (f := f) hp hd (by dsimp [n]; omega)
    (by dsimp [f]; rw [hstart]; simp [Nat.dist]) hstep huniq
    (fun i hi hm => (Nat.not_lt_of_ge (hp.2.2 _ hm)) (hband i hi).1)
    (fun i hi => by rw [he]; exact (hband i hi).2)
    (by rw [he]; omega)
  refine ⟨t ++ r, ?_, ?_⟩
  · simpa only [← List.append_assoc, he] using hres
  · simp [r, n, ← List.append_assoc, hd]
    omega

lemma calibrate {R : ℕ → ℕ → Prop} {x d : ℕ} (m : ℕ) (h : R x d) (hd : 0 < d)
    (step : ∀ v t k, R v t → k < t → R (v+2*t+k+1) (t+2*k+2)) :
    ∃ v t k, R v t ∧ v = m+1+27*k ∧ 17*k+20 ≤ t := by
  have grow (n : ℕ) : ∃ v t, R v t ∧ d+n ≤ t ∧ 2*v+3*d = 2*x+3*t := by
    induction n with
    | zero => exact ⟨x,d,h,by omega,by omega⟩
    | succ n ih =>
      obtain ⟨v,t,hv,ht,he⟩ := ih
      exact ⟨_, _, step v t (t-1) hv (by omega), by omega, by omega⟩
  obtain ⟨v,t,hv,ht,he⟩ := grow (100*(x+m+100))
  let a := v+3*t-(m+1)
  let j := t-1-a%27
  refine ⟨_, _, a/27, step v t j hv (by dsimp [j,a]; omega), ?_, ?_⟩ <;>
    dsimp [j,a] <;> omega

def cell (x d m j r : ℕ) : ℕ :=
  let B : ℤ := (x : ℤ) + d
  let T : ℤ := (d : ℤ) + 1
  let J : ℤ := j
  Int.toNat (B + match r with
    | 0 => -17*J
    | 1 => T-7*J
    | 2 => -17*J-1
    | 3 => T-7*J+1
    | 4 => 2*T+3*J+4
    | 5 => 3*T+13*J+8
    | 6 => 4*T+23*J+13
    | 7 => 3*T+13*J+7
    | 8 => 2*T+3*J
    | 9 => T-7*J-8
    | 10 => -17*J+1
    | 11 => T-7*J+3
    | 12 => 2*T+3*J+6
    | 13 => 3*T+13*J+10
    | 14 => 4*T+23*J+15
    | 15 => 5*T+33*J+21
    | _ => (m : ℤ)-B)

def block (k i : ℕ) := min k (i/10)
def slot (k i : ℕ) := if i ≤ 10*k then i%10 else if i = 10*k+1 then 16 else i-10*k+8
def dip (x d m k i : ℕ) := cell x d m (block k i) (slot k i)
def validCell (k j r : ℕ) : Prop :=
  (j < k ∧ r < 10) ∨ (j = k ∧ (r = 0 ∨ (10 ≤ r ∧ r ≤ 16)))

lemma in_cell {k i : ℕ} (hi : i ≤ 10*k+7) : validCell k (block k i) (slot k i) := by
  unfold validCell block slot
  rw [min_eq_right (by omega)]
  split_ifs <;> omega

set_option maxHeartbeats 6000000 in
lemma cell_unique {x d m k j l r s : ℕ} (hd : 17*k+20 ≤ d) (hx : x = m+1+27*k)
    (hj : validCell k j r) (hl : validCell k l s) (h : cell x d m j r = cell x d m l s) :
    j = l ∧ r = s := by
  unfold validCell at hj hl
  have hr : r ≤ 16 := by omega
  have hs : s ≤ 16 := by omega
  interval_cases r <;> interval_cases s <;> simp only [cell] at h <;> omega

lemma dip_unique {x d m k i j : ℕ} (hd : 17*k+20 ≤ d) (hx : x = m+1+27*k)
    (hi : i ≤ 10*k+7) (hj : j ≤ 10*k+7) (h : dip x d m k i = dip x d m k j) : i = j := by
  obtain ⟨h₁,h₂⟩ := cell_unique hd hx (in_cell hi) (in_cell hj) h
  unfold block at h₁
  rw [min_eq_right (by omega), min_eq_right (by omega)] at h₁
  unfold slot at h₂
  split_ifs at h₂ <;> omega

lemma dip_core (x d m : ℕ) {k j r : ℕ} (hj : j < k) (hr : r < 10) :
    dip x d m k (10*j+r) = cell x d m j r := by
  unfold dip block slot
  rw [if_pos (by omega)]
  congr 1 <;> omega

lemma dip_end (x d m k : ℕ) {r : ℕ} (hr : r ≤ 7) :
    dip x d m k (10*k+r) = cell x d m k (if r = 0 then 0 else if r = 1 then 16 else r+8) := by
  unfold dip block slot
  congr 1
  · omega
  · split_ifs <;> omega

lemma dip_target (x d m k : ℕ) : dip x d m k (10*k+1) = m := by
  rw [dip_end _ _ _ _ (by decide : 1 ≤ 7)]
  simp [cell]

lemma dip_start (x d m k : ℕ) : Nat.dist x (dip x d m k 0) = d := by
  simp [dip, block, slot, cell, Nat.dist]
  omega

lemma dip_high {x d m k i : ℕ} (hd : 17*k+20 ≤ d) (hi : i ≤ 10*k+7) (ht : i ≠ 10*k+1) :
    x < dip x d m k i := by
  have r : slot k i ≤ 15 := by unfold slot; split_ifs <;> omega
  have j : block k i ≤ k := by unfold block; omega
  unfold dip
  generalize slot k i = r' at r ⊢
  interval_cases r' <;> simp only [cell] <;> omega

lemma dip_max {x d m k i : ℕ} (hd : 17*k+20 ≤ d) (hx : x = m+1+27*k) (hi : i < 10*k+7) :
    dip x d m k i < dip x d m k (10*k+7) := by
  rw [dip_end _ _ _ _ (by decide : 7 ≤ 7)]
  change cell x d m (block k i) (slot k i) < cell x d m k 15
  have r : slot k i ≤ 14 ∨ slot k i = 16 := by unfold slot; split_ifs <;> omega
  have j : block k i ≤ k := by unfold block; omega
  generalize slot k i = r' at r ⊢
  rcases r with h | rfl
  · interval_cases r' <;> simp only [cell] <;> omega
  · simp only [cell]; omega

lemma dip_step {x d m k i : ℕ} (hd : 17*k+20 ≤ d) (hx : x = m+1+27*k) (hi : i < 10*k+7) :
    Nat.dist (dip x d m k i) (dip x d m k (i+1)) = d+i+1 := by
  by_cases h : i < 10*k
  · obtain ⟨j,r,hj,hr,rfl⟩ : ∃ j r : ℕ, j < k ∧ r < 10 ∧ i = 10*j+r :=
      ⟨i/10,i%10,by omega,by omega,by omega⟩
    rw [dip_core _ _ _ hj hr]
    by_cases e : r = 9
    · subst r
      rw [show 10*j+9+1=10*(j+1)+0 by omega]
      by_cases h' : j+1 = k
      · subst k
        rw [dip_end _ _ _ _ (by decide : 0 ≤ 7)]
        simp only [if_true, cell, Nat.dist]
        omega
      · rw [dip_core _ _ _ (by omega : j+1<k) (by decide : 0<10)]
        simp only [cell, Nat.dist]
        omega
    · rw [Nat.add_assoc, dip_core _ _ _ hj (by omega : r+1<10)]
      interval_cases r <;> simp only [cell, Nat.dist] <;> omega
  · obtain ⟨r,hr,rfl⟩ : ∃ r : ℕ, r < 7 ∧ i = 10*k+r := ⟨i-10*k,by omega,by omega⟩
    rw [dip_end _ _ _ _ (by omega : r≤7), Nat.add_assoc,
      dip_end _ _ _ _ (by omega : r+1≤7)]
    interval_cases r <;> simp [cell, Nat.dist] <;> omega

lemma finish {p : List ℕ} {x d m k : ℕ} (hp : Record p x) (hlen : p.length = d)
    (hm : m ∉ p) (hx : x = m+1+27*k) (hd : 17*k+20 ≤ d) :
    ∃ r z, Record (p ++ r) z ∧ m ∈ r ∧ m < z := by
  let n := 10*k+8
  let f := dip x d m k
  let r := List.ofFn (fun i : Fin n => f i.val)
  have eind : n-1 = 10*k+7 := by dsimp [n]
  have high : x < f (n-1) := by rw [eind]; exact dip_high hd (by omega) (by omega)
  have trace := trajectory (n := n) (f := f) hp hlen (by dsimp [n]; omega)
    (dip_start x d m k) (fun i hi => dip_step hd hx (by dsimp [n] at hi; omega))
    (fun i j hi hj he => dip_unique hd hx (by dsimp [n] at hi; omega) (by dsimp [n] at hj; omega) he)
    (fun i hi hm' => by
      by_cases e : i = 10*k+1
      · exact hm (by simpa only [e, f, dip_target] using hm')
      · exact (Nat.not_lt_of_ge (hp.2.2 _ hm')) (dip_high hd (by dsimp [n] at hi; omega) e))
    (fun i hi => by
      by_cases e : i = n-1
      · rw [e]
      · rw [eind]
        exact (dip_max hd hx (by omega)).le)
    high.le
  refine ⟨r, f (n-1), trace, List.mem_ofFn.mpr ?_, by omega⟩
  exact ⟨⟨10*k+1, by dsimp [n]; omega⟩, dip_target x d m k⟩

lemma advance {p : List ℕ} {m : ℕ} (h : ∃ r, Suitable p m r) :
    ∃ r, Suitable p m r ∧ ∀ t, Suitable p m t → ShortlexLE r t := by
  obtain ⟨r, hr, hmin⟩ := (List.Shortlex.wf Nat.lt_wfRel.wf).has_min {r | Suitable p m r} h
  refine ⟨r, hr, ?_⟩
  intro t ht
  rcases trichotomous_of (List.Shortlex (· < ·)) r t with hlt | rfl | hgt
  · rcases List.shortlex_def.mp hlt with hlen | ⟨hlen, hlex⟩
    · exact Or.inl hlen
    · exact Or.inr ⟨hlen, Or.inr hlex⟩
  · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · exact (hmin t ht hgt).elim

lemma least_missing (p : List ℕ) : ∃ m, IsLeast {m : ℕ | m ∉ p} m := by
  classical
  have e : ∃ m, m ∉ p := by
    let s := insert 0 p.toFinset
    have ne : s.Nonempty := ⟨0, by simp [s]⟩
    refine ⟨s.max' ne + 1, fun h => ?_⟩
    have le := Finset.le_max' s _ (by simp [s, h] : s.max' ne + 1 ∈ s)
    omega
  exact ⟨Nat.find e, Nat.find_spec e, fun j hj => Nat.find_min' e hj⟩

def Ready (p : List ℕ) : Prop := ∃ s b, s.getLast? = some b ∧ Admissible (p ++ s) ∧ ∀ x ∈ p, x < b

lemma extend {p : List ℕ} {m : ℕ} (h : Ready p) (hm : m ∉ p) : ∃ r, Suitable p m r := by
  obtain ⟨s,b,hs,hp,hb⟩ := h
  obtain ⟨x,d,hd,hr⟩ := pack hp hs hb
  obtain ⟨v,t,k,⟨r,hrec,hlen⟩,hv,hgap⟩ := calibrate m hr hd (fun _ _ _ => stretch)
  by_cases hit : m ∈ r
  · exact cut hrec hit (by omega)
  · obtain ⟨u,z,hz,visit,hmz⟩ := finish hrec hlen (fun h => (List.mem_append.mp h).elim hm hit) hv hgap
    rw [List.append_assoc] at hz
    exact cut hz (List.mem_append_right _ visit) hmz

end OMA.Munn

open OMA.Munn

theorem OMA.solution : type_of% @OMA.S_oeis_a356080.main := by
  classical
  let State := {p : List ℕ // Ready p}
  have hstart : Ready [0] := by
    refine ⟨[1], 1, rfl, ⟨rfl, by simp, ?_⟩, by simp⟩
    intro i hi
    have e : i = 0 := by change i + 1 < 2 at hi; omega
    subst i
    change Nat.dist 0 1 = 1
    decide
  have step (p : State) : ∃ q : State, ∃ (m : ℕ) (r : List ℕ),
      IsLeast {a : ℕ | a ∉ p.val} m ∧ Suitable p.val m r ∧
      (∀ t, Suitable p.val m t → ShortlexLE r t) ∧ q.val = p.val ++ r := by
    obtain ⟨m, hm⟩ := least_missing p.val
    obtain ⟨r, hr, hmin⟩ := advance (extend p.property hm.1)
    have hready : Ready (p.val ++ r) := by
      obtain ⟨_, _, s, b, hs, hv, hb⟩ := hr
      exact ⟨s, b, hs, valid_iff.mp hv, fun x hx => hb x (List.mem_append_left _ hx)⟩
    exact ⟨⟨p.val ++ r, hready⟩, m, r, hm, hr, hmin, rfl⟩
  let seq : ℕ → State := Nat.rec ⟨[0], hstart⟩ (fun _ p => (step p).choose)
  exact ⟨fun n => (seq n).val, rfl, fun n => (step (seq n)).choose_spec⟩
