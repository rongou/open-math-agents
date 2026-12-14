import OMAReductions.R_oeis_a036685_R1

-- Step oeis-a036685.R1.H1: hypothesis H1 of reduction oeis-a036685.R1
-- Credit: @Herteby
-- Method: the Grundy values g 0, ..., g 400 are stored one byte each in the number T. The kernel checks
-- (A) no option of heap n has value T[n], (B) every m < T[n] is the value of an option of heap n,
-- (C) T[n] = 0 exactly at the listed heaps. Strong induction then shows every Grundy function agrees with T.

namespace OMA.A036685H1

/-- `g 0, ..., g 400`, byte `i` holding `g i`. -/
def T : ℕ :=
  5946315199237543857355166111736075933841186420995852579436747196021527960823179457898746157551423764777657405498987714042573161901790517054184165372975732613455795451160434629375000181738815016952699227778426187290645597785642319043936389154670056059400196222809184239551441759979457482869760695620515518807324813615721789959005278162307776728860918485374760104746254914894581927185709055674142458578253263177004819710550842727174025805304418435165447534437621649989155158799748164324772184674306165210517869364385458465567140554735473673598171328205514220861699189125295381863838210145538485796648584415060416390789971770407845306315594887169004250893497490904588788895386224812714173797733299996169841104358779445792343392977077965648929330026601174378524500302736238007987967302414183905015209579907847313109716562081045402757487237590726427193608700491428808531628729028992655409829970051411775241245923340154872618818956298976035844839483914910532942451179520

/-- The Grundy value of heap `i` read from the table. -/
def tab (i : ℕ) : ℕ := (T >>> (8 * i)) % 256

theorem checkA : ∀ n < 401, ∀ a < n, 1 ≤ a → 2 * a < n → tab a ^^^ tab (n - a) ≠ tab n := by
  decide +kernel

theorem checkB : ∀ n < 401, ∀ m < tab n, ∃ a < n, 1 ≤ a ∧ 2 * a < n ∧ tab a ^^^ tab (n - a) = m := by
  decide +kernel

/-- The listed heaps. -/
def zeros : List ℕ :=
  [0, 1, 2, 4, 7, 10, 20, 23, 26, 50, 53, 270, 273, 276,
    282, 285, 288, 316, 334, 337, 340, 346, 359, 362, 365, 386, 389, 392,
    566, 630, 633, 636, 639, 673, 676, 682, 685, 923, 926, 929, 932, 1222]

theorem checkC : ∀ n < 401, (tab n = 0 ↔ n ∈ zeros) := by
  decide +kernel

theorem step (g : ℕ → ℕ) (hg : OMA.S_oeis_a036685.IsGrundyFunction g) (n : ℕ) (hn : n ≤ 400)
    (ih : ∀ a < n, g a = tab a) : g n = tab n := by
  have mem : tab n ∈ {m : ℕ | ∀ a b : ℕ, 1 ≤ a → a < b → a + b = n → (g a ^^^ g b) ≠ m} := by
    intro a b ha hab habn
    have hb : b = n - a := by omega
    rw [ih a (by omega), ih b (by omega), hb]
    exact checkA n (by omega) a (by omega) ha (by omega)
  rw [hg n]
  apply le_antisymm (Nat.sInf_le mem)
  by_contra hlt
  rw [not_le] at hlt
  have hS := Nat.sInf_mem ⟨_, mem⟩
  obtain ⟨a, han, ha, h2a, hval⟩ := checkB n (by omega) _ hlt
  apply hS a (n - a) ha (by omega) (by omega)
  rw [ih a han, ih (n - a) (by omega)]
  exact hval

theorem agree (g : ℕ → ℕ) (hg : OMA.S_oeis_a036685.IsGrundyFunction g) :
    ∀ n, n ≤ 400 → g n = tab n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => exact fun hn => step g hg n hn (fun a ha => ih a ha (by omega))

end OMA.A036685H1

theorem OMA.solution : OMA.R_oeis_a036685_R1.H1 := by
  intro g hg n hn
  rw [OMA.A036685H1.agree g hg n hn]
  rw [OMA.A036685H1.checkC n (by omega)]
  simp only [OMA.A036685H1.zeros, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
