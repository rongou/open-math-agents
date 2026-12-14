import OMAStatements.S_opg_approximation_ratio_for_k_outerplanar_graphs

/-!
This reduction proves the treewidth-zero case by constructing a one-stack machine that
clears its input and writes the encoding of the empty routing in input length plus one steps.

H1 supplies an approximation at treewidth at most one. H2 treats the remaining instances
at each fixed bound. H3 isolates the polynomial-time task of selecting a feasible routing
at least as long as either feasible candidate. Taking the larger approximation factor
then gives a uniform algorithm for the entire bounded-treewidth class.
-/

namespace OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1

open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs

def H1 : Prop :=
  ∃ (C : ℕ) (route : RoutingInput → List (List ℕ)),
    0 < C ∧ Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodePaths route) ∧
      ∀ I : RoutingInput, HasTreewidthAtMost I 1 →
        Feasible I (route I) ∧
          ∀ paths : List (List ℕ), Feasible I paths →
            paths.length ≤ C * (route I).length

def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ (C : ℕ) (route : RoutingInput → List (List ℕ)),
    0 < C ∧ Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodePaths route) ∧
      ∀ I : RoutingInput, HasTreewidthAtMost I r → ¬ HasTreewidthAtMost I 1 →
        Feasible I (route I) ∧
          ∀ paths : List (List ℕ), Feasible I paths →
            paths.length ≤ C * (route I).length

def H3 : Prop :=
  ∀ (route₁ route₂ : RoutingInput → List (List ℕ)),
    Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodePaths route₁) →
    Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodePaths route₂) →
    ∃ route : RoutingInput → List (List ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodePaths route) ∧
        ∀ I : RoutingInput, Feasible I (route I) ∧
          (Feasible I (route₁ I) → (route₁ I).length ≤ (route I).length) ∧
          (Feasible I (route₂ I) → (route₂ I).length ≤ (route I).length)

lemma no_edges_of_treewidth_zero {I : RoutingInput} (htw : HasTreewidthAtMost I 0)
    (u v : Fin I.order) : ¬ I.graph.Adj u v := by
  intro hadj
  obtain ⟨m, T, bag, _, hcard, _, hedge, _⟩ := htw
  obtain ⟨t, hu, hv⟩ := hedge u v hadj
  have hle : (bag t).card ≤ 1 := hcard t
  have huv : u = v := Finset.card_le_one.mp hle u hu v hv
  exact I.graph.loopless.irrefl u (huv ▸ hadj)

lemma not_routesDemand_of_treewidth_zero {I : RoutingInput} (htw : HasTreewidthAtMost I 0)
    (path : List ℕ) : ¬ RoutesDemand I path := by
  rintro ⟨_, hsteps, d, hd_mem, hhead, hlast⟩
  have hne : d.1.val ≠ d.2.val := fun h => I.distinctTerminals d hd_mem (Fin.ext h)
  cases path with
  | nil => simp at hhead
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact hne (hhead.symm.trans hlast)
    | cons b tail =>
      have hzip : (a, b) ∈ (a :: b :: tail).zip (a :: b :: tail).tail := by simp
      obtain ⟨u, v, _, _, hadj⟩ := hsteps a b hzip
      exact no_edges_of_treewidth_zero htw u v hadj

lemma feasible_nil_of_treewidth_zero {I : RoutingInput} (htw : HasTreewidthAtMost I 0)
    {paths : List (List ℕ)} (hfeas : Feasible I paths) : paths = [] := by
  cases paths with
  | nil => rfl
  | cons p ps =>
    exact absurd (hfeas.1 p (by simp)) (not_routesDemand_of_treewidth_zero htw p)

lemma encodePaths_nil : encodePaths [] = [Computability.Γ'.comma] := by
  rfl

lemma const_nil_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodePaths (fun _ => [])) := by
  let tm : Turing.FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Alphabet
      Λ := Unit
      main := ()
      σ := Bool
      initialState := false
      m := fun _ =>
        Turing.TM2.Stmt.pop () (fun _ o => o.isSome)
          (Turing.TM2.Stmt.branch id
            (Turing.TM2.Stmt.goto (fun _ => ()))
            (Turing.TM2.Stmt.push () (fun _ => Computability.Γ'.comma) Turing.TM2.Stmt.halt)) }
  have hrun : ∀ (s : List Alphabet) (b : Bool),
      (flip Option.bind tm.step)^[s.length + 1]
        (some { l := some (), var := b, stk := fun _ => s }) =
      some (Turing.haltList tm [Computability.Γ'.comma]) := by
    intro s
    induction s with
    | nil =>
      intro b
      rfl
    | cons a rest ih =>
      intro b
      rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
      exact ih true
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Alphabet
    outputAlphabet := Equiv.refl Alphabet
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun I =>
      { steps := (encodeInput I).length + 1
        evals_in_steps := by
          have h := hrun (encodeInput I) false
          simpa [encodePaths_nil, Turing.initList, tm] using h
        steps_le_m := by simp }
  }⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs.main := by
  intro h1 h2 h3 r
  match r with
  | 0 =>
    refine ⟨1, fun _ => [], by omega, const_nil_polyTime, fun I htw => ?_⟩
    refine ⟨⟨fun p hp => by simp at hp, by simp⟩, fun paths hfeas => ?_⟩
    rw [feasible_nil_of_treewidth_zero htw hfeas]
    simp
  | 1 => exact h1
  | r' + 2 =>
    obtain ⟨C₁, route₁, hC₁, htime₁, hroute₁⟩ := h1
    obtain ⟨C₂, route₂, _, htime₂, hroute₂⟩ := h2 (r' + 2) (by omega)
    obtain ⟨route, htime, hselect⟩ := h3 route₁ route₂ htime₁ htime₂
    refine ⟨max C₁ C₂, route, lt_of_lt_of_le hC₁ (le_max_left _ _), htime, ?_⟩
    intro I htw
    obtain ⟨hfeasible, hselect₁, hselect₂⟩ := hselect I
    refine ⟨hfeasible, ?_⟩
    intro paths hpaths
    by_cases hwidth₁ : HasTreewidthAtMost I 1
    · obtain ⟨hfeasible₁, happrox₁⟩ := hroute₁ I hwidth₁
      calc
        paths.length ≤ C₁ * (route₁ I).length := happrox₁ paths hpaths
        _ ≤ C₁ * (route I).length := Nat.mul_le_mul_left _ (hselect₁ hfeasible₁)
        _ ≤ max C₁ C₂ * (route I).length := Nat.mul_le_mul_right _ (le_max_left _ _)
    · obtain ⟨hfeasible₂, happrox₂⟩ := hroute₂ I htw hwidth₁
      calc
        paths.length ≤ C₂ * (route₂ I).length := happrox₂ paths hpaths
        _ ≤ C₂ * (route I).length := Nat.mul_le_mul_left _ (hselect₂ hfeasible₂)
        _ ≤ max C₁ C₂ * (route I).length := Nat.mul_le_mul_right _ (le_max_right _ _)

end OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1
