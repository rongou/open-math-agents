import OMAStatements.S_mo_169045

open Finset OMA.S_mo_169045
open scoped BigOperators

namespace OMA.Mo169045

lemma greedy {V : Type*} (s : V → Finset V) (d : ℕ)
    (hd : ∀ v, (s v).card ≤ d) (hs : ∀ v u, u ∈ s v ↔ v ∈ s u) (t : Finset V) :
    ∃ c : V → Fin (d+1), ∀ v ∈ t, ∀ u ∈ t, v ≠ u → u ∈ s v → c v ≠ c u := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
  | @insert v t hv ih =>
    obtain ⟨c, hc⟩ := ih
    have hcard : ((s v).image c).card < (univ : Finset (Fin (d+1))).card := by
      simp only [card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans (hd v))
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hcard
    have hne : ∀ u ∈ s v, i ≠ c u := by
      intro u hu h
      exact hi (h ▸ mem_image_of_mem c hu)
    refine ⟨Function.update c v i, ?_⟩
    intro a ha b hb hab hba
    rcases mem_insert.mp ha with hav | ha
    · subst a
      simpa [Function.update_of_ne hab.symm] using hne b hba
    rcases mem_insert.mp hb with hbv | hb
    · subst b
      simpa [Function.update_of_ne hab] using (hne a ((hs a v).mp hba)).symm
    have han : a ≠ v := fun h => hv (h ▸ ha)
    have hbn : b ≠ v := fun h => hv (h ▸ hb)
    simpa [Function.update_of_ne han, Function.update_of_ne hbn] using hc a ha b hb hab hba

lemma colors {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c : V → ℕ, (∀ v, c v ≤ G.maxDegree + G.maxDegree * G.maxDegree) ∧
      ∀ v u, v ≠ u → (G.Adj v u ∨ ∃ w, G.Adj v w ∧ G.Adj w u) → c v ≠ c u := by
  classical
  let d := G.maxDegree
  let s : V → Finset V := fun v => G.neighborFinset v ∪ (G.neighborFinset v).biUnion (fun w => G.neighborFinset w)
  have hmem : ∀ v u, u ∈ s v ↔ G.Adj v u ∨ ∃ w, G.Adj v w ∧ G.Adj w u := by
    intro v u
    simp [s]
  have hdeg : ∀ v, (G.neighborFinset v).card ≤ d := by
    intro v
    simpa using G.degree_le_maxDegree v
  have hd : ∀ v, (s v).card ≤ d + d*d := by
    intro v
    refine (card_union_le _ _).trans (Nat.add_le_add (hdeg v) ?_)
    calc
      _ ≤ ∑ w ∈ G.neighborFinset v, (G.neighborFinset w).card := card_biUnion_le
      _ ≤ ∑ _w ∈ G.neighborFinset v, d := sum_le_sum fun w _ => hdeg w
      _ ≤ d*d := by simpa using Nat.mul_le_mul_right d (hdeg v)
  have hs : ∀ v u, u ∈ s v ↔ v ∈ s u := by
    have h : ∀ v u, u ∈ s v → v ∈ s u := by
      intro v u hu
      rw [hmem] at hu ⊢
      rcases hu with h | ⟨w, h₁, h₂⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨w, h₂.symm, h₁.symm⟩
    exact fun v u => ⟨h v u, h u v⟩
  obtain ⟨c, hc⟩ := greedy s (d+d*d) hd hs univ
  refine ⟨fun v => (c v).val, fun v => Nat.le_of_lt_succ (c v).isLt, ?_⟩
  intro v u hvu h hcol
  exact hc v (mem_univ _) u (mem_univ _) hvu ((hmem v u).mpr h) (Fin.ext hcol)

def edgeWeight {V : Type*} (w : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun a b => w a * w b, fun a b => Nat.mul_comm (w a) (w b)⟩

lemma incoming {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (toward : Sym2 (Fin n) → Fin n) (w : Fin n → ℕ) (v : Fin n) :
    inSum G (edgeWeight w) toward v =
      w v * ∑ a ∈ (G.neighborFinset v).filter (fun a => toward s(v, a) = v), w a := by
  unfold inSum
  rw [← sum_filter, mul_sum]
  apply sum_congr rfl
  intro a ha
  rfl

lemma split_digit {T r s a b : ℕ} (hr : r < T) (hs : s < T)
    (h : r + T*a = s + T*b) : r = s ∧ a = b := by
  have h₁ : r = s := by
    simpa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] using congrArg (· % T) h
  have h₂ : T*a = T*b := by omega
  exact ⟨h₁, Nat.eq_of_mul_eq_mul_left (by omega) h₂⟩

lemma products {T x y a b n m : ℕ}
    (ha : x*a < T) (hb : y*b < T) (hc : a+n*x < T) (hd : b+m*y < T)
    (hne : x ≠ y) (he : (T+x)*(T*n+a) = (T+y)*(T*m+b)) : n = m ∧ b = m*x := by
  have h : x*a + T*(a+n*x+T*n) = y*b + T*(b+m*y+T*m) := by
    convert he using 1 <;> ring
  obtain ⟨h₁, h'⟩ := split_digit ha hb h
  obtain ⟨h₂, h₃⟩ := split_digit hc hd h'
  subst n
  refine ⟨rfl, ?_⟩
  let X : ℤ := x
  let Y : ℤ := y
  let A : ℤ := a
  let B : ℤ := b
  let N : ℤ := m
  have e₁ : X*A = Y*B := by dsimp [X,Y,A,B]; exact_mod_cast h₁
  have e₂ : A+N*X = B+N*Y := by dsimp [X,Y,A,B,N]; exact_mod_cast h₂
  have e₃ : (X-Y)*(B-N*X) = 0 := calc
    _ = (X*A-Y*B)-X*(A+N*X-(B+N*Y)) := by ring
    _ = 0 := by rw [e₁, e₂]; ring
  have hxy : X-Y ≠ 0 := by
    intro hz
    have hh := sub_eq_zero.mp hz
    exact hne (by dsimp [X,Y] at hh; exact_mod_cast hh)
  have e₄ : B = N*X := sub_eq_zero.mp ((mul_eq_zero.mp e₃).resolve_left hxy)
  dsimp [B,N,X] at e₄
  exact_mod_cast e₄

lemma moments {V : Type*} (s : Finset V) (c : V → ℕ) {D M B x : ℕ}
    (hs : s.card ≤ D) (hc : ∀ v, c v ≤ M) (hx : x ≤ M) (hB : D*M^2 < B)
    (he : (∑ v ∈ s, ((c v)^2+B*c v)) = s.card*(x^2+B*x)) :
    ∀ v ∈ s, c v = x := by
  have hh₁ : (∑ v ∈ s, (c v)^2) < B := by
    apply lt_of_le_of_lt _ hB
    calc
      _ ≤ ∑ _v ∈ s, M^2 := sum_le_sum fun v _ => Nat.pow_le_pow_left (hc v) 2
      _ ≤ D*M^2 := by simpa using Nat.mul_le_mul_right (M^2) hs
  have hh₂ : s.card*x^2 < B := by
    apply lt_of_le_of_lt _ hB
    gcongr
  have he' : (∑ v ∈ s, (c v)^2) + B*(∑ v ∈ s, c v) = s.card*x^2+B*(s.card*x) := by
    rw [sum_add_distrib, ← mul_sum] at he
    convert he using 1
    ring
  obtain ⟨h₂, h₁⟩ := split_digit hh₁ hh₂ he'
  have e₁ : (∑ v ∈ s, (c v : ℤ)) = (s.card : ℤ)*x := by exact_mod_cast h₁
  have e₂ : (∑ v ∈ s, (c v : ℤ)^2) = (s.card : ℤ)*(x : ℤ)^2 := by exact_mod_cast h₂
  have e₃ : (∑ v ∈ s, ((c v : ℤ)-x)^2) = 0 := calc
    _ = ∑ v ∈ s, ((c v : ℤ)^2 - (2*(x : ℤ))*(c v : ℤ) + (x : ℤ)^2) := by
      apply sum_congr rfl
      intro v hv
      ring
    _ = 0 := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, e₁, e₂]
      simp only [sum_const, nsmul_eq_mul]
      ring
  intro v hv
  have hz : ((c v : ℤ)-x)^2 = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg ((c w : ℤ)-x))).mp e₃ v hv
  have hh : (c v : ℤ) = x := by nlinarith
  exact_mod_cast hh

def bigBase {R : Type*} [Semiring R] (d r : R) : R := d*r*r + (d*r+d*r) + 1

lemma unequal {V : Type*} (c : V → ℕ) (s t : Finset V) {v u : V} {d M B r : ℕ}
    (hc : ∀ z, c z ≤ M) (hB : d*M^2 < B) (hr : M^2+B*M ≤ r)
    (hs : s.card ≤ d) (ht : t.card ≤ d) (hne : c v ≠ c u)
    (hpos : s.Nonempty) (havoid : ∀ z ∈ t, c z ≠ c v) :
    let w : V → ℕ := fun z => bigBase d r + ((c z)^2+B*c z)
    w v*(∑ z ∈ s, w z) ≠ w u*(∑ z ∈ t, w z) := by
  dsimp only
  let T := bigBase d r
  let f : V → ℕ := fun z => (c z)^2+B*c z
  have hf : ∀ z, f z ≤ r := by
    intro z
    apply le_trans _ hr
    dsimp [f]
    gcongr <;> exact hc z
  have hsum : ∀ (l : Finset V), l.card ≤ d → (∑ z ∈ l, f z) ≤ d*r := by
    intro l hl
    calc
      _ ≤ ∑ _z ∈ l, r := sum_le_sum fun z _ => hf z
      _ ≤ d*r := by simpa using Nat.mul_le_mul_right r hl
  have hh : ∀ z (l : Finset V), l.card ≤ d →
      f z*(∑ k ∈ l, f k) < T ∧ (∑ k ∈ l, f k)+l.card*f z < T := by
    intro z l hl
    have hm : f z*(∑ k ∈ l, f k) ≤ d*r*r := by
      rw [mul_comm (f z)]
      exact Nat.mul_le_mul (hsum l hl) (hf z)
    have hn : l.card*f z ≤ d*r := Nat.mul_le_mul hl (hf z)
    have hp := hsum l hl
    dsimp [T, bigBase]
    omega
  have hw : ∀ (l : Finset V), (∑ z ∈ l, (T+f z)) = T*l.card + ∑ z ∈ l, f z := by
    intro l
    simp [sum_add_distrib, Nat.mul_comm]
  intro he
  change (T+f v)*(∑ z ∈ s, (T+f z)) = (T+f u)*(∑ z ∈ t, (T+f z)) at he
  rw [hw, hw] at he
  have hxy : f v ≠ f u := by
    have hm' : StrictMono (fun x : ℕ => x^2+B*x) := by
      intro a b hab
      have h₁ : a^2 < b^2 := by gcongr
      have h₂ := Nat.mul_le_mul_left B (Nat.le_of_lt hab)
      exact add_lt_add_of_lt_of_le h₁ h₂
    exact fun h => hne (hm'.injective h)
  obtain ⟨hcard, hsum'⟩ := products (hh v s hs).1 (hh u t ht).1 (hh v s hs).2 (hh u t ht).2 hxy he
  have htne : t.Nonempty := card_pos.mp (hcard ▸ card_pos.mpr hpos)
  obtain ⟨z, hz⟩ := htne
  exact havoid z hz (moments t c ht hc (hc v) hB hsum' z hz)

end OMA.Mo169045

open OMA.Mo169045

theorem OMA.solution : type_of% @OMA.S_mo_169045.main := by
  let X : Polynomial ℝ := Polynomial.X
  let M := X + X*X
  let B := X*M^2+1
  let R := M^2+B*M
  refine ⟨(bigBase X R + R)^2, ?_⟩
  intro n G inst
  classical
  let d := G.maxDegree
  let m := d+d*d
  let b := d*m^2+1
  let r := m^2+b*m
  let T := bigBase d r
  let k := (T+r)^2
  obtain ⟨c, hc, hcol⟩ := colors G
  let w : Fin n → ℕ := fun v => T + ((c v)^2+b*c v)
  have hb : d*m^2 < b := Nat.lt_succ_self _
  have hw : ∀ v, 1 ≤ w v ∧ w v ≤ T+r := by
    intro v
    constructor
    · dsimp [w, T, bigBase]
      omega
    · have hcv : c v ≤ m := hc v
      dsimp [w, r]
      gcongr
  have hk : (k : ℝ) = Polynomial.eval (d : ℝ) ((bigBase X R + R)^2) := by
    simp [X, M, B, R, k, T, r, b, m, bigBase]
  refine ⟨edgeWeight w, ?_, ?_⟩
  · intro toward hor v u hvu
    let S : Fin n → Finset (Fin n) := fun x =>
      (G.neighborFinset x).filter (fun a => toward s(x,a) = x)
    have hcard : ∀ x, (S x).card ≤ d := by
      intro x
      exact (card_le_card (filter_subset _ _)).trans (by simpa using G.degree_le_maxDegree x)
    have oneWay : ∀ v u, G.Adj v u → toward s(v,u) = v →
        w v * (∑ z ∈ S v, w z) ≠ w u * (∑ z ∈ S u, w z) := by
      intro v u hvu h
      have hu : u ∈ S v := mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr hvu, h⟩
      apply unequal c (S v) (S u) hc hb (le_refl r) (hcard v) (hcard u)
        (hcol v u hvu.ne (Or.inl hvu)) ⟨u, hu⟩
      intro z hz
      obtain ⟨huz, hzdir⟩ := mem_filter.mp hz
      have hzv : z ≠ v := by
        rintro rfl
        rw [Sym2.eq_swap, h] at hzdir
        exact hvu.ne hzdir
      exact hcol z v hzv (Or.inr ⟨u, ((G.mem_neighborFinset u z).mp huz).symm, hvu.symm⟩)
    intro he
    rw [incoming G toward w v, incoming G toward w u] at he
    change w v * (∑ z ∈ S v, w z) = w u * (∑ z ∈ S u, w z) at he
    rcases Sym2.mem_iff.mp (hor s(v,u) (G.mem_edgeSet.mpr hvu)) with h | h
    · exact oneWay v u hvu h he
    · exact oneWay u v hvu.symm (by rw [Sym2.eq_swap]; exact h) he.symm
  · intro e he
    obtain ⟨⟨v, u⟩, hvu⟩ := Sym2.mk_surjective e
    rw [← hvu]
    change 1 ≤ w v*w u ∧ (↑(w v*w u) : ℝ) ≤ _
    refine ⟨Nat.mul_le_mul (hw v).1 (hw u).1, ?_⟩
    rw [← hk]
    have h : w v*w u ≤ k := by
      simpa [k, pow_two] using Nat.mul_le_mul (hw v).2 (hw u).2
    exact_mod_cast h
