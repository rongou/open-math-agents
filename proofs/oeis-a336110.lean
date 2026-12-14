import OMAStatements.S_oeis_a336110

open OMA.S_oeis_a336110

namespace OMA.P_oeis_a336110

lemma mem_join {f g h : Forest} :
    h ∈ join f g ↔ ∃ l, h = .cons l f g ∧ 2 ≤ l ∧ l ≤ 2 + f.rootLabels := by
  simp only [join, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨2 + i, rfl, by omega, by omega⟩
  · rintro ⟨l, rfl, h1, h2⟩
    exact ⟨l - 2, by omega, by congr 1; omega⟩

lemma nodup_join (f g : Forest) : (join f g).Nodup := by
  unfold join
  refine List.Nodup.map ?_ List.nodup_range
  intro a b hab
  injection hab with h
  omega

lemma forests_nodup_and_mem :
    ∀ s, (forests s).Nodup ∧ ∀ f, f ∈ forests s ↔ f.Legal ∧ f.nodes = s := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    cases s with
    | zero =>
      refine ⟨by simp [forests], fun f => ?_⟩
      cases f <;> simp [forests, Forest.Legal, Forest.nodes]
    | succ n =>
      have hmem : ∀ f, f ∈ forests (n + 1) ↔ f.Legal ∧ f.nodes = n + 1 := by
        intro f
        rw [forests]
        simp only [List.mem_flatMap, List.mem_finRange, true_and, mem_join]
        constructor
        · rintro ⟨i, f1, hf1, f2, hf2, l, rfl, hl1, hl2⟩
          have hf1' := (ih i.val (by omega)).2 f1 |>.1 hf1
          have hf2' := (ih (n - i.val) (by omega)).2 f2 |>.1 hf2
          exact ⟨⟨hf1'.1, hf2'.1, hl1, hl2⟩, by simp [Forest.nodes, hf1'.2, hf2'.2]; omega⟩
        · rintro ⟨hleg, hnod⟩
          cases f with
          | empty => simp [Forest.nodes] at hnod
          | cons l f1 f2 =>
            rcases hleg with ⟨hf1l, hf2l, hl1, hl2⟩
            simp only [Forest.nodes] at hnod
            refine ⟨⟨f1.nodes, by omega⟩, f1, ?_, f2, ?_, l, rfl, hl1, hl2⟩
            · exact (ih f1.nodes (by omega)).2 f1 |>.2 ⟨hf1l, rfl⟩
            · exact (ih (n - f1.nodes) (by omega)).2 f2 |>.2 ⟨hf2l, by omega⟩
      refine ⟨?_, hmem⟩
      rw [forests]
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro i _
        rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro f1 _
          rw [List.nodup_flatMap]
          refine ⟨?_, ?_⟩
          · intro f2 _
            exact nodup_join f1 f2
          · refine ((ih (n - i.val) (by omega)).1).pairwise_of_forall_ne ?_
            intro g1 _ g2 _ hne x hx1 hx2
            rcases mem_join.1 hx1 with ⟨l1, rfl, _, _⟩
            rcases mem_join.1 hx2 with ⟨l2, heq, _, _⟩
            injection heq with _ _ hg
            exact hne hg
        · refine ((ih i.val (by omega)).1).pairwise_of_forall_ne ?_
          intro f1 _ f2 _ hne x hx1 hx2
          simp only [List.mem_flatMap, mem_join] at hx1 hx2
          rcases hx1 with ⟨g1, _, l1, rfl, _, _⟩
          rcases hx2 with ⟨g2, _, l2, heq, _, _⟩
          injection heq with _ hf _
          exact hne hf
      · refine (List.nodup_finRange (n + 1)).pairwise_of_forall_ne ?_
        intro i1 _ i2 _ hne x hx1 hx2
        simp only [List.mem_flatMap, mem_join] at hx1 hx2
        rcases hx1 with ⟨f1, hf1, g1, _, l1, rfl, _, _⟩
        rcases hx2 with ⟨f2, hf2, g2, _, l2, heq, _, _⟩
        injection heq with _ hf _
        subst hf
        have h1 := ((ih i1.val (by omega)).2 f1 |>.1 hf1).2
        have h2 := ((ih i2.val (by omega)).2 f1 |>.1 hf2).2
        exact hne (Fin.ext (by omega))

abbrev BivarPoly := Polynomial LabelPoly

noncomputable def zP : LabelPoly := Polynomial.X
noncomputable def zBPoly : BivarPoly := Polynomial.C zP
noncomputable def uBPoly : BivarPoly := Polynomial.X

noncomputable def bivarCoeff (n : ℕ) : BivarPoly :=
  ((forests n).map fun f =>
    Polynomial.C (zP ^ f.marked) * uBPoly ^ f.rootLabels).sum

noncomputable def bivarSeries : PowerSeries BivarPoly :=
  PowerSeries.mk bivarCoeff

noncomputable def F1Series : PowerSeries BivarPoly :=
  PowerSeries.map Polynomial.C forestSeries

noncomputable def qB : PowerSeries BivarPoly := PowerSeries.X
noncomputable def zB : PowerSeries BivarPoly := PowerSeries.C zBPoly
noncomputable def uB : PowerSeries BivarPoly := PowerSeries.C uBPoly

lemma one_sub_mul_sum_range_u (r : ℕ) :
    (1 - uBPoly) * ((List.range r).map fun k => uBPoly ^ (2 + k)).sum =
      uBPoly ^ 2 * (1 - uBPoly ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [mul_add, ih]
    ring

lemma list_sum_map_mul_left {R α : Type*} [Semiring R] (a : R) (l : List α) (f : α → R) :
    (l.map fun x => a * f x).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

lemma join_bivar_sum (f g : Forest) :
    (1 - uBPoly) *
      ((join f g).map fun h => Polynomial.C (zP ^ h.marked) * uBPoly ^ h.rootLabels).sum =
    uBPoly ^ 2 *
      (Polynomial.C (zP ^ f.marked) * (Polynomial.C (zP ^ g.marked) * uBPoly ^ g.rootLabels) +
        (zBPoly * (1 - uBPoly) - 1) *
          (Polynomial.C (zP ^ f.marked) * uBPoly ^ f.rootLabels) *
          (Polynomial.C (zP ^ g.marked) * uBPoly ^ g.rootLabels)) := by
  unfold join
  rw [List.map_map, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
  have hlt :
      ((List.range f.rootLabels).map
        ((fun h => Polynomial.C (zP ^ h.marked) * uBPoly ^ h.rootLabels) ∘
          fun i => Forest.cons (2 + i) f g)).sum =
      Polynomial.C (zP ^ f.marked) * (Polynomial.C (zP ^ g.marked) * uBPoly ^ g.rootLabels) *
        ((List.range f.rootLabels).map fun k => uBPoly ^ (2 + k)).sum := by
    rw [← list_sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    have hne : 2 + k ≠ 2 + f.rootLabels := by omega
    simp only [Function.comp_apply, Forest.marked, Forest.rootLabels, hne, ite_false, zero_add,
      pow_add, map_mul]
    ring
  rw [hlt, mul_add]
  have h1 :
      (1 - uBPoly) *
        (Polynomial.C (zP ^ f.marked) * (Polynomial.C (zP ^ g.marked) * uBPoly ^ g.rootLabels) *
          ((List.range f.rootLabels).map fun k => uBPoly ^ (2 + k)).sum) =
      Polynomial.C (zP ^ f.marked) * (Polynomial.C (zP ^ g.marked) * uBPoly ^ g.rootLabels) *
        (uBPoly ^ 2 * (1 - uBPoly ^ f.rootLabels)) := by
    rw [← one_sub_mul_sum_range_u f.rootLabels]
    ring
  rw [h1]
  simp only [Function.comp_apply, Forest.marked, Forest.rootLabels, ite_true, pow_add, pow_one,
    map_mul, zBPoly]
  ring

lemma list_sum_map_mul_right {R α : Type*} [Semiring R] (a : R) (l : List α) (f : α → R) :
    (l.map fun x => f x * a).sum = (l.map f).sum * a := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, add_mul]

lemma list_sum_map_add {R α : Type*} [Semiring R] (l : List α) (f g : α → R) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

lemma list_sum_flatMap {R α : Type*} [AddCommMonoid R] (l : List α) (f : α → List R) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

lemma list_sum_finRange {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.finRange n).map fun i => f i.val).sum = ∑ k ∈ Finset.range n, f k := by
  have h : (List.finRange n).map (fun i => f i.val) = (List.range n).map f := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [h]
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

lemma F1Series_coeff (n : ℕ) :
    PowerSeries.coeff n F1Series =
      ((forests n).map fun f => Polynomial.C (zP ^ f.marked)).sum := by
  simp only [F1Series, PowerSeries.coeff_map, forestSeries, PowerSeries.coeff_mk, zP]
  rw [map_list_sum, List.map_map]
  rfl

lemma catalytic_eq :
    (1 - uB) * bivarSeries =
      (1 - uB) + qB * uB ^ 2 * bivarSeries *
        (F1Series + (zB * (1 - uB) - 1) * bivarSeries) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    have h1 : (1 - uB : PowerSeries BivarPoly) = PowerSeries.C (1 - uBPoly) := by
      simp [uB]
    have hq : PowerSeries.coeff 0 (qB * uB ^ 2 * bivarSeries *
        (F1Series + (zB * (1 - uB) - 1) * bivarSeries)) = 0 := by
      rw [mul_assoc, mul_assoc]
      simp [qB, PowerSeries.coeff_zero_X_mul]
    rw [map_add, hq, add_zero, h1, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_C]
    simp [bivarSeries, bivarCoeff, forests, Forest.marked, Forest.rootLabels]
  | succ n =>
    have h1 : (1 - uB : PowerSeries BivarPoly) = PowerSeries.C (1 - uBPoly) := by
      simp [uB]
    have hC0 : PowerSeries.coeff (n + 1) (1 - uB) = 0 := by
      rw [h1, PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero n)]
    have hL : PowerSeries.coeff (n + 1) ((1 - uB) * bivarSeries) =
        (1 - uBPoly) * bivarCoeff (n + 1) := by
      rw [h1, PowerSeries.coeff_C_mul, bivarSeries, PowerSeries.coeff_mk]
    have hR : PowerSeries.coeff (n + 1)
        ((1 - uB) + qB * uB ^ 2 * bivarSeries *
          (F1Series + (zB * (1 - uB) - 1) * bivarSeries)) =
        uBPoly ^ 2 * (PowerSeries.coeff n (F1Series * bivarSeries) +
          (zBPoly * (1 - uBPoly) - 1) * PowerSeries.coeff n (bivarSeries * bivarSeries)) := by
      rw [map_add, hC0, zero_add]
      have hre : qB * uB ^ 2 * bivarSeries * (F1Series + (zB * (1 - uB) - 1) * bivarSeries) =
          qB * (PowerSeries.C (uBPoly ^ 2) *
            (F1Series * bivarSeries +
              PowerSeries.C (zBPoly * (1 - uBPoly) - 1) * (bivarSeries * bivarSeries))) := by
        simp only [uB, zB, map_pow, map_sub, map_mul, map_one]
        ring
      rw [hre, qB, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, map_add,
        PowerSeries.coeff_C_mul]
    rw [hL, hR]
    unfold bivarCoeff
    rw [forests]
    simp only [List.map_flatMap, list_sum_flatMap]
    rw [← list_sum_map_mul_left]
    have hstep :
        ((List.finRange (n + 1)).map fun i =>
          (1 - uBPoly) *
            ((forests i.val).map fun f =>
              ((forests (n - i.val)).map fun g =>
                ((join f g).map fun h =>
                  Polynomial.C (zP ^ h.marked) * uBPoly ^ h.rootLabels).sum).sum).sum).sum =
        ((List.finRange (n + 1)).map fun i =>
          uBPoly ^ 2 *
            (((forests i.val).map fun f => Polynomial.C (zP ^ f.marked)).sum * bivarCoeff (n - i.val) +
              (zBPoly * (1 - uBPoly) - 1) * (bivarCoeff i.val * bivarCoeff (n - i.val)))).sum := by
      congr 1
      apply List.map_congr_left
      intro i _
      rw [← list_sum_map_mul_left]
      have hf :
          ((forests i.val).map fun f =>
            (1 - uBPoly) *
              ((forests (n - i.val)).map fun g =>
                ((join f g).map fun h =>
                  Polynomial.C (zP ^ h.marked) * uBPoly ^ h.rootLabels).sum).sum).sum =
          ((forests i.val).map fun f =>
            uBPoly ^ 2 *
              (Polynomial.C (zP ^ f.marked) * bivarCoeff (n - i.val) +
                (zBPoly * (1 - uBPoly) - 1) *
                  (Polynomial.C (zP ^ f.marked) * uBPoly ^ f.rootLabels) *
                  bivarCoeff (n - i.val))).sum := by
        congr 1
        apply List.map_congr_left
        intro f _
        rw [← list_sum_map_mul_left]
        have hg :
            ((forests (n - i.val)).map fun g =>
              (1 - uBPoly) *
                ((join f g).map fun h =>
                  Polynomial.C (zP ^ h.marked) * uBPoly ^ h.rootLabels).sum).sum =
            ((forests (n - i.val)).map fun g =>
              uBPoly ^ 2 *
                (Polynomial.C (zP ^ f.marked) * (Polynomial.C (zP ^ g.marked) * uBPoly ^ g.rootLabels) +
                  (zBPoly * (1 - uBPoly) - 1) *
                    (Polynomial.C (zP ^ f.marked) * uBPoly ^ f.rootLabels) *
                    (Polynomial.C (zP ^ g.marked) * uBPoly ^ g.rootLabels))).sum := by
          congr 1
          apply List.map_congr_left
          intro g _
          exact join_bivar_sum f g
        rw [hg, list_sum_map_mul_left, list_sum_map_add, list_sum_map_mul_left,
          list_sum_map_mul_left]
        rfl
      rw [hf, list_sum_map_mul_left, list_sum_map_add, list_sum_map_mul_right,
        list_sum_map_mul_right, list_sum_map_mul_left]
      simp only [bivarCoeff]
      ring
    rw [hstep, list_sum_map_mul_left, list_sum_map_add, list_sum_map_mul_left]
    rw [list_sum_finRange (n + 1)
          (fun k => ((forests k).map fun f => Polynomial.C (zP ^ f.marked)).sum * bivarCoeff (n - k)),
        list_sum_finRange (n + 1) (fun k => bivarCoeff k * bivarCoeff (n - k))]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [F1Series_coeff, bivarSeries, PowerSeries.coeff_mk]

lemma antidiag_reassoc {M : Type*} [AddCommMonoid M] (N : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal p.2,
      F q.1 q.2 r.1 r.2 =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal p.2,
      F q.1 r.1 q.2 r.2 := by
  let S := (Finset.HasAntidiagonal.antidiagonal N).sigma fun p =>
    Finset.HasAntidiagonal.antidiagonal p.1 ×ˢ Finset.HasAntidiagonal.antidiagonal p.2
  have hrewrite : ∀ G : ℕ → ℕ → ℕ → ℕ → M,
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal p.2,
        G q.1 q.2 r.1 r.2 =
      ∑ x ∈ S, G x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 := by
    intro G
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_product]
  rw [hrewrite F, hrewrite (fun a b c d => F a c b d)]
  refine Finset.sum_bij
    (fun x _ => ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2))⟩)
    ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨⟨p1, p2⟩, ⟨⟨q1, q2⟩, ⟨r1, r2⟩⟩⟩
    simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    exact ⟨by omega, trivial, trivial⟩
  · intro x hx y hy hxy
    rcases x with ⟨⟨p1, p2⟩, ⟨⟨q1, q2⟩, ⟨r1, r2⟩⟩⟩
    rcases y with ⟨⟨p1', p2'⟩, ⟨⟨q1', q2'⟩, ⟨r1', r2'⟩⟩⟩
    simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at hxy
    rcases hxy with ⟨_, ⟨hq1, hr1⟩, ⟨hq2, hr2⟩⟩
    subst hq1; subst hr1; subst hq2; subst hr2
    have hp1 : p1 = p1' := by omega
    have hp2 : p2 = p2' := by omega
    subst hp1; subst hp2
    rfl
  · intro b hb
    rcases b with ⟨⟨p1, p2⟩, ⟨⟨q1, q2⟩, ⟨r1, r2⟩⟩⟩
    simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hb
    refine ⟨⟨(q1 + r1, q2 + r2), ((q1, r1), (q2, r2))⟩, ?_, ?_⟩
    · simp only [S, Finset.mem_sigma, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by omega, trivial, trivial⟩
    · simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, and_true]
      exact ⟨by omega, by omega⟩
  · intro x _
    rfl

noncomputable def evalSeriesHom (U : PowerSeries LabelPoly) :
    PowerSeries BivarPoly →+* PowerSeries LabelPoly where
  toFun S := PowerSeries.mk fun N =>
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
      PowerSeries.coeff p.2 (Polynomial.eval₂ PowerSeries.C U (PowerSeries.coeff p.1 S))
  map_one' := by
    apply PowerSeries.ext
    intro N
    simp only [PowerSeries.coeff_mk]
    rw [Finset.sum_eq_single (0, N)]
    · simp
    · intro p hp hne
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h0 : p.1 ≠ 0 := by
        intro h
        apply hne
        ext
        · exact h
        · omega
      simp [PowerSeries.coeff_one, h0]
    · intro h
      simp at h
  map_zero' := by
    apply PowerSeries.ext
    intro N
    simp
  map_add' S T := by
    apply PowerSeries.ext
    intro N
    simp [Finset.sum_add_distrib]
  map_mul' S T := by
    apply PowerSeries.ext
    intro N
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have hL :
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
          PowerSeries.coeff p.2
            (Polynomial.eval₂ PowerSeries.C U
              (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
                PowerSeries.coeff q.1 S * PowerSeries.coeff q.2 T)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal p.2,
          PowerSeries.coeff r.1 (Polynomial.eval₂ PowerSeries.C U (PowerSeries.coeff q.1 S)) *
          PowerSeries.coeff r.2 (Polynomial.eval₂ PowerSeries.C U (PowerSeries.coeff q.2 T)) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Polynomial.eval₂_finsetSum, map_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Polynomial.eval₂_mul, PowerSeries.coeff_mul]
    have hR :
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
          (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
            PowerSeries.coeff q.2 (Polynomial.eval₂ PowerSeries.C U (PowerSeries.coeff q.1 S))) *
          (∑ r ∈ Finset.HasAntidiagonal.antidiagonal p.2,
            PowerSeries.coeff r.2 (Polynomial.eval₂ PowerSeries.C U (PowerSeries.coeff r.1 T))) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal p.2,
          PowerSeries.coeff q.2 (Polynomial.eval₂ PowerSeries.C U (PowerSeries.coeff q.1 S)) *
          PowerSeries.coeff r.2 (Polynomial.eval₂ PowerSeries.C U (PowerSeries.coeff r.1 T)) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum]
    rw [hL, hR]
    exact antidiag_reassoc N (fun a b c d =>
      PowerSeries.coeff c (Polynomial.eval₂ PowerSeries.C U (PowerSeries.coeff a S)) *
      PowerSeries.coeff d (Polynomial.eval₂ PowerSeries.C U (PowerSeries.coeff b T)))

lemma evalSeriesHom_C (U : PowerSeries LabelPoly) (p : BivarPoly) :
    evalSeriesHom U (PowerSeries.C p) = Polynomial.eval₂ PowerSeries.C U p := by
  apply PowerSeries.ext
  intro N
  simp only [evalSeriesHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single (0, N)]
  · simp
  · intro q hq hne
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have h0 : q.1 ≠ 0 := by
      intro h
      apply hne
      ext
      · exact h
      · omega
    simp [PowerSeries.coeff_C_of_ne_zero h0]
  · intro h
    simp at h

lemma evalSeriesHom_X (U : PowerSeries LabelPoly) :
    evalSeriesHom U PowerSeries.X = PowerSeries.X := by
  apply PowerSeries.ext
  intro N
  simp only [evalSeriesHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  cases N with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero]
    simp
  | succ n =>
    rw [Finset.sum_eq_single (1, n)]
    · simp [PowerSeries.coeff_X]
    · intro q hq hne
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have h1 : q.1 ≠ 1 := by
        intro h
        apply hne
        ext
        · exact h
        · omega
      simp [PowerSeries.coeff_X, h1]
    · intro h
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at h
      omega

lemma evalSeriesHom_map_C (U : PowerSeries LabelPoly) (S : PowerSeries LabelPoly) :
    evalSeriesHom U (PowerSeries.map Polynomial.C S) = S := by
  apply PowerSeries.ext
  intro N
  simp only [evalSeriesHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single (N, 0)]
  · simp
  · intro q hq hne
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have h0 : q.2 ≠ 0 := by
      intro h
      apply hne
      ext
      · omega
      · exact h
    simp [PowerSeries.coeff_C_of_ne_zero h0]
  · intro h
    simp at h

lemma pow_coeff_congr {U V : PowerSeries LabelPoly} {k : ℕ}
    (hUV : ∀ j ≤ k, PowerSeries.coeff j U = PowerSeries.coeff j V) :
    ∀ n j, j ≤ k → PowerSeries.coeff j (U ^ n) = PowerSeries.coeff j (V ^ n) := by
  intro n
  induction n with
  | zero =>
    intro j _
    simp
  | succ n ih =>
    intro j hj
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [ih p.1 (by omega), hUV p.2 (by omega)]

lemma eval₂_coeff_congr {U V : PowerSeries LabelPoly} {k : ℕ}
    (hUV : ∀ j ≤ k, PowerSeries.coeff j U = PowerSeries.coeff j V) (p : BivarPoly) :
    ∀ j ≤ k,
      PowerSeries.coeff j (Polynomial.eval₂ PowerSeries.C U p) =
      PowerSeries.coeff j (Polynomial.eval₂ PowerSeries.C V p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro j hj
    rw [Polynomial.eval₂_add, Polynomial.eval₂_add, map_add, map_add, ihp j hj, ihq j hj]
  | monomial n a =>
    intro j hj
    rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, pow_coeff_congr hUV n j hj]

lemma evalSeries_coeff_congr {U V : PowerSeries LabelPoly} {k : ℕ}
    (hUV : ∀ j ≤ k, PowerSeries.coeff j U = PowerSeries.coeff j V)
    (S : PowerSeries BivarPoly) :
    PowerSeries.coeff k (evalSeriesHom U S) = PowerSeries.coeff k (evalSeriesHom V S) := by
  simp only [evalSeriesHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  exact eval₂_coeff_congr hUV (PowerSeries.coeff p.1 S) p.2 (by omega)

noncomputable def G_bivar : PowerSeries BivarPoly :=
  -(2 * uB ^ 2 * (zB * (1 - uB) - 1) * bivarSeries + uB ^ 2 * F1Series)

noncomputable def H_bivar : PowerSeries BivarPoly :=
  uB - 1 - qB * G_bivar

noncomputable def U_coeff : ℕ → LabelPoly
  | 0 => 1
  | k + 1 =>
    PowerSeries.coeff k
      (evalSeriesHom (PowerSeries.mk fun j => if _h : j ≤ k then U_coeff j else 0) G_bivar)
termination_by n => n
decreasing_by omega

noncomputable def U_root : PowerSeries LabelPoly := PowerSeries.mk U_coeff

lemma U_root_eq : U_root = 1 + PowerSeries.X * evalSeriesHom U_root G_bivar := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [U_root, U_coeff]
  | succ k =>
    simp only [U_root, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
      Nat.succ_ne_zero, ite_false, zero_add, PowerSeries.coeff_succ_X_mul]
    rw [U_coeff]
    refine evalSeries_coeff_congr ?_ G_bivar
    intro j hj
    simp [hj]

lemma evalSeriesHom_H_bivar : evalSeriesHom U_root H_bivar = 0 := by
  unfold H_bivar
  rw [map_sub, map_sub, map_mul, map_one, uB, evalSeriesHom_C, uBPoly, Polynomial.eval₂_X,
    qB, evalSeriesHom_X]
  linear_combination U_root_eq

noncomputable def ddu (S : PowerSeries BivarPoly) : PowerSeries BivarPoly :=
  PowerSeries.mk fun n => Polynomial.derivative (PowerSeries.coeff n S)

lemma ddu_add (S T : PowerSeries BivarPoly) : ddu (S + T) = ddu S + ddu T := by
  apply PowerSeries.ext
  intro n
  simp [ddu]

lemma ddu_sub (S T : PowerSeries BivarPoly) : ddu (S - T) = ddu S - ddu T := by
  apply PowerSeries.ext
  intro n
  simp [ddu]

lemma ddu_mul (S T : PowerSeries BivarPoly) : ddu (S * T) = ddu S * T + S * ddu T := by
  apply PowerSeries.ext
  intro n
  simp only [ddu, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_add, map_sum,
    Polynomial.derivative_mul]
  rw [Finset.sum_add_distrib]

lemma ddu_one : ddu 1 = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [ddu, PowerSeries.coeff_mk, map_zero, PowerSeries.coeff_one]
  split_ifs <;> simp

lemma ddu_uB : ddu uB = 1 := by
  apply PowerSeries.ext
  intro n
  simp only [ddu, uB, uBPoly, PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_one]
  split_ifs <;> simp

lemma ddu_map_C (S : PowerSeries LabelPoly) : ddu (PowerSeries.map Polynomial.C S) = 0 := by
  apply PowerSeries.ext
  intro n
  simp [ddu]

lemma ddu_ofNat (k : ℕ) : ddu (k : PowerSeries BivarPoly) = 0 := by
  induction k with
  | zero =>
    apply PowerSeries.ext
    intro n
    simp [ddu]
  | succ k ih =>
    rw [Nat.cast_succ, ddu_add, ih, ddu_one, add_zero]

noncomputable def qS : PowerSeries LabelPoly := PowerSeries.X
noncomputable def zS : PowerSeries LabelPoly := PowerSeries.C zP
noncomputable def d4S : PowerSeries LabelPoly := forestSeries ^ 2 * qS ^ 2 - 4 * qS * zS
noncomputable def d3S : PowerSeries LabelPoly := 2 * forestSeries * qS + 8 * qS * zS - 4 * qS
noncomputable def d2S : PowerSeries LabelPoly := -2 * forestSeries * qS - 4 * qS * zS + 4 * qS + 1

noncomputable def D_bivar : PowerSeries BivarPoly :=
  PowerSeries.map Polynomial.C d4S * uB ^ 4 +
  PowerSeries.map Polynomial.C d3S * uB ^ 3 +
  PowerSeries.map Polynomial.C d2S * uB ^ 2 - 2 * uB + 1

lemma map_C_qS : PowerSeries.map Polynomial.C qS = qB := by
  simp [qS, qB]

lemma map_C_zS : PowerSeries.map Polynomial.C zS = zB := by
  simp [zS, zB, zBPoly]

lemma H_bivar_sq : H_bivar ^ 2 = D_bivar := by
  have hcat := catalytic_eq
  unfold H_bivar G_bivar D_bivar d4S d3S d2S
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
    map_C_qS, map_C_zS]
  change (uB - 1 - qB * -(2 * uB ^ 2 * (zB * (1 - uB) - 1) * bivarSeries + uB ^ 2 * F1Series)) ^ 2 =
    (F1Series ^ 2 * qB ^ 2 - 4 * qB * zB) * uB ^ 4 +
    (2 * F1Series * qB + 8 * qB * zB - 4 * qB) * uB ^ 3 +
    (-2 * F1Series * qB - 4 * qB * zB + 4 * qB + 1) * uB ^ 2 - 2 * uB + 1
  linear_combination -4 * (qB * uB ^ 2 * (zB * (1 - uB) - 1)) * hcat

lemma ddu_D_bivar_eq :
    ddu D_bivar =
      4 * PowerSeries.map Polynomial.C d4S * uB ^ 3 +
      3 * PowerSeries.map Polynomial.C d3S * uB ^ 2 +
      2 * PowerSeries.map Polynomial.C d2S * uB - 2 := by
  unfold D_bivar
  have hu2 : ddu (uB ^ 2) = 2 * uB := by
    rw [sq, ddu_mul, ddu_uB]
    ring
  have hu3 : ddu (uB ^ 3) = 3 * uB ^ 2 := by
    rw [pow_succ, ddu_mul, hu2, ddu_uB]
    ring
  have hu4 : ddu (uB ^ 4) = 4 * uB ^ 3 := by
    rw [pow_succ, ddu_mul, hu3, ddu_uB]
    ring
  have h2 : ddu (2 : PowerSeries BivarPoly) = 0 := ddu_ofNat 2
  rw [ddu_add, ddu_sub, ddu_add, ddu_add, ddu_mul, ddu_mul, ddu_mul, ddu_mul,
    ddu_map_C, ddu_map_C, ddu_map_C, h2, ddu_uB, ddu_one, hu4, hu3, hu2]
  ring

lemma eval_D_zero :
    d4S * U_root ^ 4 + d3S * U_root ^ 3 + d2S * U_root ^ 2 - 2 * U_root + 1 = 0 := by
  have h := congrArg (evalSeriesHom U_root) H_bivar_sq
  rw [map_pow, evalSeriesHom_H_bivar, zero_pow (by norm_num)] at h
  unfold D_bivar at h
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    evalSeriesHom_map_C, uB, evalSeriesHom_C, uBPoly, Polynomial.eval₂_X] at h
  exact h.symm

lemma eval_Dp_zero :
    4 * d4S * U_root ^ 3 + 3 * d3S * U_root ^ 2 + 2 * d2S * U_root - 2 = 0 := by
  have h1 : ddu D_bivar = 2 * H_bivar * ddu H_bivar := by
    rw [← H_bivar_sq, sq, ddu_mul]
    ring
  have h2 := congrArg (evalSeriesHom U_root) (ddu_D_bivar_eq.symm.trans h1)
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat,
    evalSeriesHom_map_C, evalSeriesHom_H_bivar, mul_zero, zero_mul,
    uB, evalSeriesHom_C, uBPoly, Polynomial.eval₂_X] at h2
  exact h2

def quarticDisc {R : Type*} [CommRing R] (c4 c3 c2 : R) : R :=
  16 * c2 ^ 4 * c4 - 4 * c2 ^ 3 * c3 ^ 2 - 16 * c2 ^ 3 * c4 + 4 * c2 ^ 2 * c3 ^ 2 +
  160 * c2 ^ 2 * c3 * c4 - 128 * c2 ^ 2 * c4 ^ 2 - 36 * c2 * c3 ^ 3 +
  144 * c2 * c3 ^ 2 * c4 - 144 * c2 * c3 * c4 + 576 * c2 * c4 ^ 2 -
  27 * c3 ^ 4 + 32 * c3 ^ 3 - 24 * c3 ^ 2 * c4 + 384 * c3 * c4 ^ 2 +
  256 * c4 ^ 3 - 432 * c4 ^ 2

instance : CharZero (PowerSeries LabelPoly) :=
  ⟨fun a b hab => by
    have h0 := congrArg (PowerSeries.coeff 0) hab
    rw [← map_natCast PowerSeries.C, ← map_natCast PowerSeries.C,
      PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_C] at h0
    exact Nat.cast_injective h0⟩

lemma quartic_double_root_disc {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (c4 c3 c2 x : R)
    (hf : c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 - 2 * x + 1 = 0)
    (hfp : 4 * c4 * x ^ 3 + 3 * c3 * x ^ 2 + 2 * c2 * x - 2 = 0)
    (hc4 : c4 ≠ 0)
    (hb2 : 8 * c2 * c4 - 3 * c3 ^ 2 ≠ 0) :
    quarticDisc c4 c3 c2 = 0 := by
  set b2 := 8 * c2 * c4 - 3 * c3 ^ 2
  set b1 := -2 * c2 * c3 - 24 * c4
  set b0 := 2 * c3 + 16 * c4
  set l1 := 32 * c2 ^ 3 * c4 - 8 * c2 ^ 2 * c3 ^ 2 + 224 * c2 * c3 * c4 -
    128 * c2 * c4 ^ 2 - 48 * c3 ^ 3 + 48 * c3 ^ 2 * c4 + 576 * c4 ^ 2
  set l0 := -32 * c2 ^ 2 * c4 + 8 * c2 * c3 ^ 2 - 128 * c2 * c3 * c4 +
    36 * c3 ^ 3 - 48 * c3 * c4 - 384 * c4 ^ 2
  have hh1 : b2 * x ^ 2 + b1 * x + b0 = 0 := by
    linear_combination 16 * c4 * hf - (4 * c4 * x + c3) * hfp
  have hr1 : 4 * c4 * (l1 * x + l0) = 0 := by
    linear_combination b2 ^ 2 * hfp -
      (4 * c4 * b2 * x + (32 * c2 * c3 * c4 - 9 * c3 ^ 3 + 96 * c4 ^ 2)) * hh1
  have hl : l1 * x + l0 = 0 := by
    rcases mul_eq_zero.1 hr1 with h4 | hl
    · rcases mul_eq_zero.1 h4 with h4' | hc4'
      · norm_num at h4'
      · exact absurd hc4' hc4
    · exact hl
  have hres : 16 * b2 ^ 2 * quarticDisc c4 c3 c2 = 0 := by
    unfold quarticDisc
    linear_combination l1 ^ 2 * hh1 - (b2 * l1 * x - b2 * l0 + b1 * l1) * hl
  rcases mul_eq_zero.1 hres with h16b | hdisc
  · rcases mul_eq_zero.1 h16b with h16 | hb2sq
    · norm_num at h16
    · exact absurd (eq_zero_of_pow_eq_zero hb2sq) hb2
  · exact hdisc

def reducedPoly {R : Type*} [CommRing R] (q z c : R) : R :=
  -z * (c - 1) +
  q * (c ^ 2 * z ^ 2 - 10 * c ^ 2 * z + c ^ 2 + 8 * c * z ^ 2 + 30 * c * z - 2 * c -
    8 * z ^ 2 - 20 * z + 1) +
  q ^ 2 * (-8 * (-c ^ 3 * z ^ 2 + 4 * c ^ 3 * z - c ^ 3 + c ^ 2 * z ^ 3 + 5 * c ^ 2 * z ^ 2 -
    10 * c ^ 2 * z + 4 * c ^ 2 + 2 * c * z ^ 3 - 9 * c * z ^ 2 + 12 * c * z - 5 * c -
    2 * z ^ 3 + 6 * z ^ 2 - 6 * z + 2)) +
  q ^ 3 * (16 * c ^ 2 * (z - 1) ^ 2 * (c + z - 1) ^ 2)

lemma quarticDisc_D_eq {R : Type*} [CommRing R] (q z c : R) :
    quarticDisc (c ^ 2 * q ^ 2 - 4 * q * z) (2 * c * q + 8 * q * z - 4 * q)
      (-2 * c * q - 4 * q * z + 4 * q + 1) =
    256 * q ^ 3 * reducedPoly q z c := by
  unfold quarticDisc reducedPoly
  ring

lemma sourceQuartic_eq_reducedPoly {R : Type*} [CommRing R] (half q z c : R)
    (h2 : 2 * half = 1) :
    sourceQuartic (-z) (q * (1 - z) ^ 3) (-half * z + q * (1 - z) ^ 2 * c) =
      4 * q * (z - 1) ^ 6 * reducedPoly q z c := by
  unfold sourceQuartic reducedPoly
  set g := -half * z + q * (1 - z) ^ 2 * c
  have h2g : 2 * g = -z + 2 * q * (1 - z) ^ 2 * c := by
    dsimp only [g]
    linear_combination -z * h2
  have hrew :
      64 * g ^ 4 + 32 * (1 + (-z) ^ 2 - 4 * (q * (1 - z) ^ 3)) * g ^ 3 +
      4 * ((1 - (-z) ^ 2) ^ 2 + 8 * ((-z) ^ 2 - 4) * (q * (1 - z) ^ 3) +
        16 * (q * (1 - z) ^ 3) ^ 2) * g ^ 2 +
      2 * (-4 * (-z) ^ 2 * (1 + (-z) ^ 2) + 4 * ((-z) ^ 2 - 1) * (q * (1 - z) ^ 3) +
        80 * (q * (1 - z) ^ 3) ^ 2) * g -
      (-z) ^ 2 * (1 + (-z) ^ 2) ^ 2 -
      4 * (-z) ^ 2 * (3 * (-z) ^ 2 - 5) * (q * (1 - z) ^ 3) +
      4 * (1 - 12 * (-z) ^ 2) * (q * (1 - z) ^ 3) ^ 2 -
      64 * (q * (1 - z) ^ 3) ^ 3 =
      4 * (2 * g) ^ 4 + 4 * (1 + (-z) ^ 2 - 4 * (q * (1 - z) ^ 3)) * (2 * g) ^ 3 +
      ((1 - (-z) ^ 2) ^ 2 + 8 * ((-z) ^ 2 - 4) * (q * (1 - z) ^ 3) +
        16 * (q * (1 - z) ^ 3) ^ 2) * (2 * g) ^ 2 +
      (-4 * (-z) ^ 2 * (1 + (-z) ^ 2) + 4 * ((-z) ^ 2 - 1) * (q * (1 - z) ^ 3) +
        80 * (q * (1 - z) ^ 3) ^ 2) * (2 * g) -
      (-z) ^ 2 * (1 + (-z) ^ 2) ^ 2 -
      4 * (-z) ^ 2 * (3 * (-z) ^ 2 - 5) * (q * (1 - z) ^ 3) +
      4 * (1 - 12 * (-z) ^ 2) * (q * (1 - z) ^ 3) ^ 2 -
      64 * (q * (1 - z) ^ 3) ^ 3 := by
    ring
  rw [hrew, h2g]
  ring

lemma qS_ne_zero : qS ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.coeff 1) h
  simp [qS] at this

lemma zS_sub_one_ne_zero : zS - 1 ≠ 0 := by
  intro h
  have h0 := congrArg (fun S => (PowerSeries.coeff 0 S).coeff 1) h
  simp [zS, zP, Polynomial.coeff_one] at h0

lemma d4S_ne_zero : d4S ≠ 0 := by
  intro h
  have h1 := congrArg (fun S => (PowerSeries.coeff 1 S).coeff 1) h
  have h4 : (4 : PowerSeries LabelPoly) * zS = PowerSeries.C (4 * zP) := by
    rw [← map_ofNat PowerSeries.C 4, zS, ← map_mul]
  have hre : d4S = qS * (qS * forestSeries ^ 2 - PowerSeries.C (4 * zP)) := by
    rw [← h4]
    unfold d4S
    ring
  rw [hre, qS, PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_zero_X_mul,
    PowerSeries.coeff_zero_C, zero_sub, map_zero] at h1
  simp [zP] at h1

lemma b2S_ne_zero : 8 * d2S * d4S - 3 * d3S ^ 2 ≠ 0 := by
  intro h
  have h1 := congrArg (fun S => (PowerSeries.coeff 1 S).coeff 1) h
  have h32 : (32 : PowerSeries LabelPoly) * zS = PowerSeries.C (32 * zP) := by
    rw [← map_ofNat PowerSeries.C 32, zS, ← map_mul]
  have hre : 8 * d2S * d4S - 3 * d3S ^ 2 =
      qS * (-PowerSeries.C (32 * zP) + qS *
        (8 * forestSeries ^ 2 +
          8 * (-2 * forestSeries - 4 * zS + 4) * (forestSeries ^ 2 * qS - 4 * zS) -
          3 * (2 * forestSeries + 8 * zS - 4) ^ 2)) := by
    rw [← h32]
    unfold d2S d3S d4S
    ring
  rw [hre, qS, PowerSeries.coeff_succ_X_mul, map_add, map_neg, PowerSeries.coeff_zero_C,
    PowerSeries.coeff_zero_X_mul, add_zero, map_zero] at h1
  simp [zP] at h1

lemma isSignedSeries_forestSeries : IsSignedSeries forestSeries := by
  unfold IsSignedSeries
  have hdisc := quartic_double_root_disc d4S d3S d2S U_root
    eval_D_zero eval_Dp_zero d4S_ne_zero b2S_ne_zero
  have hdisc2 : 256 * qS ^ 3 * reducedPoly qS zS forestSeries = 0 := by
    rw [← quarticDisc_D_eq qS zS forestSeries]
    exact hdisc
  have hred : reducedPoly qS zS forestSeries = 0 := by
    rcases mul_eq_zero.1 hdisc2 with h256q | hred
    · rcases mul_eq_zero.1 h256q with h256 | hq3
      · norm_num at h256
      · exact absurd (eq_zero_of_pow_eq_zero hq3) qS_ne_zero
    · exact hred
  have hhalf : (2 : PowerSeries LabelPoly) * PowerSeries.C (Polynomial.C (1 / 2 : ℚ)) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat Polynomial.C 2, ← map_mul]
    norm_num
  change sourceQuartic (-zS) (qS * (1 - zS) ^ 3)
    (-PowerSeries.C (Polynomial.C (1 / 2 : ℚ)) * zS + qS * (1 - zS) ^ 2 * forestSeries) = 0
  rw [sourceQuartic_eq_reducedPoly _ qS zS forestSeries hhalf, hred, mul_zero]

lemma reducedPoly_sub {R : Type*} [CommRing R] (q z c1 c2 : R) :
    reducedPoly q z c1 - reducedPoly q z c2 =
      (c1 - c2) * (-z + q *
        ((c1 * z ^ 2 - 10 * c1 * z + c1 + c2 * z ^ 2 - 10 * c2 * z + c2 +
          8 * z ^ 2 + 30 * z - 2) +
        q * (-8 * (-c1 ^ 2 * z ^ 2 + 4 * c1 ^ 2 * z - c1 ^ 2 - c1 * c2 * z ^ 2 +
          4 * c1 * c2 * z - c1 * c2 + c1 * z ^ 3 + 5 * c1 * z ^ 2 - 10 * c1 * z + 4 * c1 -
          c2 ^ 2 * z ^ 2 + 4 * c2 ^ 2 * z - c2 ^ 2 + c2 * z ^ 3 + 5 * c2 * z ^ 2 -
          10 * c2 * z + 4 * c2 + 2 * z ^ 3 - 9 * z ^ 2 + 12 * z - 5)) +
        q ^ 2 * (16 * (z - 1) ^ 2 * (c1 + c2 + z - 1) *
          (c1 ^ 2 + c1 * z - c1 + c2 ^ 2 + c2 * z - c2)))) := by
  unfold reducedPoly
  ring

lemma isSignedSeries_unique (S : PowerSeries LabelPoly) (hS : IsSignedSeries S) :
    S = forestSeries := by
  have hhalf : (2 : PowerSeries LabelPoly) * PowerSeries.C (Polynomial.C (1 / 2 : ℚ)) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat Polynomial.C 2, ← map_mul]
    norm_num
  have hQ1 : 4 * qS * (zS - 1) ^ 6 * reducedPoly qS zS S = 0 := by
    rw [← sourceQuartic_eq_reducedPoly _ qS zS S hhalf]
    exact hS
  have hQ2 : 4 * qS * (zS - 1) ^ 6 * reducedPoly qS zS forestSeries = 0 := by
    rw [← sourceQuartic_eq_reducedPoly _ qS zS forestSeries hhalf]
    exact isSignedSeries_forestSeries
  have hnz : (4 : PowerSeries LabelPoly) * qS * (zS - 1) ^ 6 ≠ 0 := by
    intro h
    rcases mul_eq_zero.1 h with h4q | hz
    · rcases mul_eq_zero.1 h4q with h4 | hq
      · norm_num at h4
      · exact qS_ne_zero hq
    · exact zS_sub_one_ne_zero (eq_zero_of_pow_eq_zero hz)
  have hP1 : reducedPoly qS zS S = 0 := (mul_eq_zero.1 hQ1).resolve_left hnz
  have hP2 : reducedPoly qS zS forestSeries = 0 := (mul_eq_zero.1 hQ2).resolve_left hnz
  have hdiff : reducedPoly qS zS S - reducedPoly qS zS forestSeries = 0 := by
    rw [hP1, hP2, sub_self]
  rw [reducedPoly_sub] at hdiff
  rcases mul_eq_zero.1 hdiff with hsub | hW
  · exact sub_eq_zero.1 hsub
  · exfalso
    have h0 := congrArg (fun T => (PowerSeries.coeff 0 T).coeff 1) hW
    simp only [map_add, map_neg, qS, PowerSeries.coeff_zero_X_mul, add_zero, zS,
      PowerSeries.coeff_zero_C, map_zero, zP] at h0
    simp at h0

lemma list_sum_X_pow_coeff (l : List Forest) (n : ℕ) :
    ((l.map fun f => (Polynomial.X : LabelPoly) ^ f.marked).sum).coeff n =
      (l.countP (fun f => decide (f.marked = n)) : ℚ) := by
  induction l with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      List.countP_cons, ih]
    by_cases h : f.marked = n
    · simp [h, add_comm]
    · simp [h, Ne.symm h]

lemma treeCount_eq_countP (s n : ℕ) :
    treeCount s n = (forests s).countP (fun f => decide (f.marked = n)) := by
  unfold treeCount
  rw [List.countP_map]
  congr 1
  funext f
  simp only [Function.comp_apply, forcedRoot, Forest.marked, ite_true, add_zero]
  exact decide_eq_decide.2 (by omega)

lemma signedEntry_forestSeries (s n : ℕ) :
    signedEntry forestSeries s n = (-1 : ℚ) ^ (n - 1) * (treeCount s n : ℚ) := by
  unfold signedEntry forestSeries
  rw [PowerSeries.coeff_mk, list_sum_X_pow_coeff, treeCount_eq_countP]

end OMA.P_oeis_a336110

theorem OMA.solution : type_of% @OMA.S_oeis_a336110.main := by
  refine ⟨OMA.P_oeis_a336110.forests_nodup_and_mem,
    OMA.P_oeis_a336110.isSignedSeries_forestSeries, ?_⟩
  intro S hS
  have hEq := OMA.P_oeis_a336110.isSignedSeries_unique S hS
  refine ⟨hEq, ?_⟩
  intro s n _ _
  rw [hEq]
  exact OMA.P_oeis_a336110.signedEntry_forestSeries s n
