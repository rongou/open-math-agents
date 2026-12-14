/-
SPDX-License-Identifier: Apache-2.0
Formal statement by mucoucah (upstream commit fa0ac648e3edf9221e5760ebf5bbf9d32bdc6de5).
Proof from @harryxo (PR #187225, commit ce771e4626fd28f74b25c405eb1a2e327fbafc8a).
Source: https://github.com/lefttosolve2/open-math-agents/blob/ce771e4626fd28f74b25c405eb1a2e327fbafc8a/proofs/mo-96576.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_96576
import Mathlib

-- Credit: @harryxo

namespace OMA.P_mo_96576

open OMA.S_mo_96576 SimpleGraph Finset
open scoped BigOperators

private abbrev V := Fin 7
private abbrev Graph := SimpleGraph V

private def edgeIndex (x y : V) : ℕ :=
  let i := min x.val y.val
  let j := max x.val y.val
  if x = y then 0 else (13 - i) * i / 2 + (j - i - 1)

private def ends : Fin 21 → V × V :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),
    (2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

private theorem edgeIndex_lt : ∀ x y : V, edgeIndex x y < 21 := by decide

private theorem ends_ok : ∀ e : Fin 21, (ends e).1 ≠ (ends e).2 ∧
    ∀ x y : V, x ≠ y → (edgeIndex x y = e ↔
      (x = (ends e).1 ∧ y = (ends e).2) ∨ (x = (ends e).2 ∧ y = (ends e).1)) := by decide

private def graph (m : ℕ) : Graph where
  Adj x y := x ≠ y ∧ m.testBit (edgeIndex x y) = true
  symm.symm x y h := ⟨h.1.symm, by
    simpa only [edgeIndex, eq_comm (a := y) (b := x), min_comm y.val x.val, max_comm y.val x.val] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

private instance (m : ℕ) : DecidableRel (graph m).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ m.testBit (edgeIndex x y) = true))

private theorem graph_zero : graph 0 = ⊥ := by
  ext x y
  change (_ ∧ Nat.testBit 0 _ = true) ↔ False
  simp

private theorem graph_or (a b : ℕ) : graph (a ||| b) = graph a ⊔ graph b := by
  ext x y
  change (_ ∧ Nat.testBit (a ||| b) _ = true) ↔
    (_ ∧ Nat.testBit a _ = true) ∨ (_ ∧ Nat.testBit b _ = true)
  simp only [Nat.testBit_or, Bool.or_eq_true]
  tauto

private theorem graph_disj {a b : ℕ} (h : a &&& b = 0) : Disjoint (graph a) (graph b) := by
  rw [SimpleGraph.disjoint_left]
  intro x y ha hb
  have e := congrArg (fun m : ℕ => m.testBit (edgeIndex x y)) h
  change _ ∧ _ = true at ha hb
  simp [Nat.testBit_and, ha.2, hb.2] at e

private theorem graph_single (e : Fin 21) :
    graph (2^(e:ℕ)) = SimpleGraph.edge (ends e).1 (ends e).2 := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp
  · change (x ≠ y ∧ Nat.testBit (2^(e:ℕ)) (edgeIndex x y) = true) ↔ _
    rw [SimpleGraph.edge_adj]
    simp only [Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := (e : ℕ)),
      ne_eq, hxy, not_false_eq_true, true_and, and_true, (ends_ok e).2 x y hxy]

private theorem graph_compl (a : ℕ) : (graph a)ᶜ = graph (2097151 ^^^ a) := by
  ext x y
  have h := edgeIndex_lt x y
  have hb : (2097151 : ℕ).testBit (edgeIndex x y) = true := by
    exact (show ∀ i : Fin 21, (2097151 : ℕ).testBit i = true by decide) ⟨_, h⟩
  change (x ≠ y ∧ ¬ (x ≠ y ∧ a.testBit (edgeIndex x y) = true)) ↔ _
  simp only [graph, Nat.testBit_xor, hb]
  cases a.testBit (edgeIndex x y) <;> simp

private def vertex (p : ℕ) (x : V) : V :=
  ⟨(p / (7 ^ x.val)) % 7, Nat.mod_lt _ (by decide)⟩

private theorem edgeIndex_comm (x y : V) : edgeIndex x y = edgeIndex y x := by
  simp only [edgeIndex, eq_comm (a := y) (b := x), min_comm y.val x.val, max_comm y.val x.val]

private def maps (p a b : ℕ) : Prop :=
  (List.ofFn (vertex p)).Nodup ∧
    ∀ e : Fin 21, a.testBit e =
      b.testBit (edgeIndex (vertex p (ends e).1) (vertex p (ends e).2))

private instance (p a b : ℕ) : Decidable (maps p a b) := by
  unfold maps
  infer_instance

private noncomputable def isoOfMaps {p a b : ℕ} (h : maps p a b) : graph a ≃g graph b := by
  have hi := List.nodup_ofFn.mp h.1
  refine ⟨Equiv.ofBijective (vertex p) (Finite.injective_iff_bijective.mp hi), ?_⟩
  intro x y
  change (vertex p x ≠ vertex p y ∧ b.testBit (edgeIndex (vertex p x) (vertex p y)) = true) ↔
    (x ≠ y ∧ a.testBit (edgeIndex x y) = true)
  by_cases hxy : x = y
  · subst y
    simp
  · let e : Fin 21 := ⟨edgeIndex x y, edgeIndex_lt x y⟩
    have hh := h.2 e
    have hp := ((ends_ok e).2 x y hxy).mp rfl
    rcases hp with hp | hp
    · rw [← hp.1, ← hp.2] at hh
      change a.testBit (edgeIndex x y) = _ at hh
      simp [hh, hxy, hi.ne hxy]
    · rw [← hp.2, ← hp.1, edgeIndex_comm (vertex p y) (vertex p x)] at hh
      change a.testBit (edgeIndex x y) = _ at hh
      simp [hh, hxy, hi.ne hxy]

private def TwoSplit (G H : Graph) : Prop :=
  ∃ A B C D : Graph, A ⊔ B = G ∧ C ⊔ D = H ∧
    Disjoint A B ∧ Disjoint C D ∧ Nonempty (A ≃g C) ∧ Nonempty (B ≃g D)

private structure SplitCert where
  a₀ : ℕ
  a₁ : ℕ
  b₀ : ℕ
  b₁ : ℕ
  p₀ : ℕ
  p₁ : ℕ

private def valid (a b : ℕ) (c : SplitCert) : Prop :=
  c.a₀ ||| c.a₁ = a ∧ c.b₀ ||| c.b₁ = b ∧
  c.a₀ &&& c.a₁ = 0 ∧ c.b₀ &&& c.b₁ = 0 ∧
  maps c.p₀ c.a₀ c.b₀ ∧ maps c.p₁ c.a₁ c.b₁

private instance (a b : ℕ) (c : SplitCert) : Decidable (valid a b c) := by
  unfold valid
  infer_instance

private def row (a : ℕ) : List ℕ → List SplitCert → Bool
  | [], cs => cs.isEmpty
  | b :: bs, cs => if a ≤ b then
      match cs with
      | [] => false
      | c :: cs' => decide (valid a b c) && row a bs cs'
    else row a bs cs

private theorem rowSound (a : ℕ) (bs : List ℕ) (cs : List SplitCert) (h : row a bs cs = true)
    (b : ℕ) (hb : b ∈ bs) (hab : a ≤ b) : TwoSplit (graph a) (graph b) := by
  induction bs generalizing cs with
  | nil => simp at hb
  | cons b' bs ih =>
    by_cases hle : a ≤ b'
    · cases cs with
      | nil => simp [row, hle] at h
      | cons c cs =>
        simp only [row, if_pos hle, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases List.mem_cons.mp hb with rfl | hb
        · rcases h.1 with ⟨ha,hb,hd₀,hd₁,h₀,h₁⟩
          exact ⟨graph c.a₀, graph c.a₁, graph c.b₀, graph c.b₁,
            (graph_or _ _).symm.trans (congrArg graph ha),
            (graph_or _ _).symm.trans (congrArg graph hb),
            graph_disj hd₀, graph_disj hd₁, ⟨isoOfMaps h₀⟩, ⟨isoOfMaps h₁⟩⟩
        · exact ih cs h.2 hb
    · simp only [row, if_neg hle] at h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (hle hab).elim
      · exact ih cs h hb

private def levels (k : ℕ) : List ℕ :=
  match k with
  | 0 => [0]
  | 1 => [1]
  | 2 => [3, 68]
  | 3 => [7, 67, 69, 76, 2320]
  | 4 => [15, 71, 77, 92, 198, 202, 216, 2248, 2321, 2352]
  | 5 => [31, 79, 93, 124, 199, 203, 206, 217, 218, 248, 2249, 2264, 2323, 2326, 2353, 2380, 2388, 2416, 2840, 2856, 39456]
  | 6 => [63, 95, 125, 207, 219, 222, 249, 250, 462, 470, 498, 2247, 2251, 2265, 2296, 2319, 2327, 2355, 2358, 2381, 2387, 2389, 2390, 2396, 2417, 2420, 2520, 2544, 2841, 2842, 2857, 2858, 2872, 6576, 6808, 6820, 6824, 39441, 39457, 39458, 42096]
  | 7 => [127, 223, 251, 254, 463, 471, 478, 499, 502, 2255, 2267, 2297, 2335, 2359, 2383, 2391, 2397, 2419, 2421, 2422, 2428, 2510, 2518, 2521, 2522, 2545, 2546, 2552, 2843, 2846, 2859, 2862, 2873, 2874, 2906, 2908, 2922, 2924, 2936, 3896, 6549, 6577, 6612, 6640, 6809, 6812, 6821, 6825, 6826, 6828, 6840, 7088, 39376, 39443, 39459, 39462, 39473, 39522, 39524, 39536, 40496, 41952, 42097, 42100, 44336]
  | _ => []

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem extension (k a : ℕ) (hk : k < 7) (ha : a ∈ levels k) (e : Fin 21)
    (he : a.testBit e = false) : ∃ b ∈ levels (k+1), Nonempty (graph (a ||| 2^(e:ℕ)) ≃g graph b) := by
  interval_cases k
  · simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at ha
    subst a
    let cert : Fin 21 → ℕ × ℕ := ![(1,297333),(1,297081),(1,295611),(1,287379),(1,244161),(1,42477),(1,297051),(1,295581),(1,287349),(1,244131),(1,42447),(1,295413),(1,287181),(1,243963),(1,42279),(1,286299),(1,243081),(1,41397),(1,238965),(1,37281),(1,22875)]
    have h : ∀ i : Fin 21, (0 : ℕ).testBit i = false →
        (cert i).1 ∈ levels 1 ∧ maps (cert i).2 (0 ||| 2^(i:ℕ)) (cert i).1 := by decide
    exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
  · simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at ha
    subst a
    let cert : Fin 21 → ℕ × ℕ := ![(0,0),(3,434301),(3,432831),(3,424599),(3,381381),(3,179697),(3,434289),(3,432819),(3,424587),(3,381369),(3,179685),(68,569193),(68,556845),(68,484815),(68,81447),(68,555963),(68,483933),(68,80565),(68,479817),(68,76449),(68,62043)]
    have h : ∀ i : Fin 21, (1 : ℕ).testBit i = false →
        (cert i).1 ∈ levels 2 ∧ maps (cert i).2 (1 ||| 2^(i:ℕ)) (cert i).1 := by decide
    exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
  · simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(7,569499),(7,559209),(7,501585),(7,199059),(67,434247),(69,570165),(69,563991),(69,535179),(69,434337),(69,570081),(69,563907),(69,535095),(69,434253),(76,692349),(76,620319),(76,216951),(76,612087),(76,208719),(76,165501)]
      have h : ∀ i : Fin 21, (3 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 3 ∧ maps (cert i).2 (3 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(69,569871),(69,569745),(0,0),(76,697725),(76,654507),(76,452823),(0,0),(69,569145),(76,696831),(76,653613),(76,451929),(69,569103),(76,696663),(76,653445),(76,451761),(76,696357),(76,653139),(76,451455),(2320,718365),(2320,113313),(2320,98907)]
      have h : ∀ i : Fin 21, (68 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 3 ∧ maps (cert i).2 (68 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
  · simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(0,0),(15,692349),(15,620319),(15,216951),(71,570129),(71,569541),(77,695121),(77,637497),(77,334971),(71,569499),(77,694995),(77,637371),(77,334845),(77,694407),(77,636783),(77,334257),(92,728763),(92,224553),(92,166929)]
      have h : ∀ i : Fin 21, (7 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 4 ∧ maps (cert i).2 (7 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(71,570129),(71,563955),(71,535143),(71,434301),(0,0),(71,570117),(71,563943),(71,535131),(71,434289),(71,570075),(71,563901),(71,535089),(71,434247),(2248,690525),(2248,604089),(2248,99879),(2248,599973),(2248,95763),(2248,81357)]
      have h : ∀ i : Fin 21, (67 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 4 ∧ maps (cert i).2 (67 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(71,570129),(0,0),(77,697767),(77,654549),(77,452865),(0,0),(71,569529),(77,697173),(77,653955),(77,452271),(198,569145),(202,699735),(202,670923),(202,570081),(202,698847),(202,670035),(202,569193),(2321,748329),(2321,344961),(2321,301743)]
      have h : ∀ i : Fin 21, (69 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 4 ∧ maps (cert i).2 (69 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(77,697767),(77,697725),(0,0),(0,0),(92,767697),(92,465171),(0,0),(202,697173),(202,695115),(216,779199),(216,577515),(202,697005),(202,694947),(216,778989),(216,577305),(2248,692205),(2321,799653),(2321,698811),(2321,791421),(2321,690579),(2352,199059)]
      have h : ∀ i : Fin 21, (76 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 4 ∧ maps (cert i).2 (76 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2321,785961),(2321,779661),(2321,778191),(2321,773991),(0,0),(2352,692349),(2321,750837),(2321,749367),(0,0),(2321,716343),(2352,620295),(0,0),(2321,740967),(2321,712143),(2352,611937),(2321,740085),(2321,711261),(2352,610173),(2321,709161),(2352,605931),(2352,591513)]
      have h : ∀ i : Fin 21, (2320 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 4 ∧ maps (cert i).2 (2320 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
  · simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(0,0),(0,0),(31,728763),(31,224553),(79,697725),(79,696843),(79,692727),(93,748335),(93,344967),(79,696759),(79,692643),(93,748167),(93,344799),(79,692349),(93,747285),(93,343917),(93,743169),(93,339801),(124,160125)]
      have h : ∀ i : Fin 21, (15 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 5 ∧ maps (cert i).2 (15 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(0,0),(79,697725),(79,654507),(79,452823),(0,0),(199,569871),(203,699819),(203,671007),(203,570165),(199,569745),(203,699735),(203,670923),(203,570081),(2249,698811),(2249,669999),(2249,569157),(2326,734139),(2326,229929),(2326,201117)]
      have h : ∀ i : Fin 21, (71 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 5 ∧ maps (cert i).2 (71 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(79,697725),(0,0),(0,0),(93,767739),(93,465213),(0,0),(203,697173),(203,695115),(217,779199),(217,577515),(206,699447),(206,695331),(218,767697),(218,465171),(2249,695115),(2323,785631),(2323,583947),(2323,777399),(2323,575715),(2353,299985)]
      have h : ∀ i : Fin 21, (77 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 5 ∧ maps (cert i).2 (77 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(93,767739),(93,767697),(0,0),(0,0),(0,0),(124,434301),(0,0),(218,785967),(218,779793),(218,750981),(248,316743),(218,785883),(218,779709),(218,750897),(248,316659),(2326,795837),(2326,752619),(2353,569499),(2326,748503),(2353,559209),(2353,501585)]
      have h : ∀ i : Fin 21, (92 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 5 ∧ maps (cert i).2 (92 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(199,569871),(0,0),(0,0),(206,699531),(206,670719),(206,569877),(0,0),(0,0),(206,699525),(206,670713),(206,569871),(199,569103),(206,699051),(206,670239),(206,569397),(206,698757),(206,669945),(206,569103),(2840,746793),(2840,343425),(2840,300207)]
      have h : ∀ i : Fin 21, (198 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 5 ∧ maps (cert i).2 (198 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(203,697761),(0,0),(206,699531),(0,0),(218,786261),(218,584577),(0,0),(0,0),(206,695409),(218,782139),(218,580455),(2249,699447),(2249,695313),(2323,798513),(2323,697671),(2380,690183),(2388,799653),(2388,698811),(2388,791409),(2388,690567),(2856,299979)]
      have h : ∀ i : Fin 21, (202 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 5 ∧ maps (cert i).2 (202 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(217,748329),(218,786261),(218,785967),(0,0),(0,0),(248,569877),(0,0),(0,0),(218,762735),(218,748329),(248,513423),(2264,785589),(2388,779787),(2388,750975),(2416,570129),(2388,779199),(2388,750387),(2416,569541),(2264,729123),(2416,525429),(2416,496617)]
      have h : ∀ i : Fin 21, (216 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 5 ∧ maps (cert i).2 (216 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2249,699531),(2249,699447),(2249,699153),(0,0),(2264,785589),(2264,583905),(0,0),(0,0),(2249,689931),(2326,793167),(2326,692325),(0,0),(2249,689847),(2326,793041),(2326,692199),(2249,689553),(2326,792453),(2326,691611),(2264,773589),(2264,571905),(39456,104109)]
      have h : ∀ i : Fin 21, (2248 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 5 ∧ maps (cert i).2 (2248 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(2323,798567),(2323,797685),(2326,795291),(0,0),(2353,699531),(2323,769743),(2323,768861),(0,0),(2326,752055),(2353,670713),(0,0),(2388,782055),(2388,767643),(2416,650337),(2388,780585),(2388,766173),(2416,648573),(2840,716343),(2856,790791),(2856,718743)]
      have h : ∀ i : Fin 21, (2321 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 5 ∧ maps (cert i).2 (2321 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2353,699531),(2353,695331),(2353,694449),(2353,692349),(0,0),(0,0),(2416,697725),(2416,696843),(0,0),(2856,670713),(2856,569871),(0,0),(2416,692643),(2856,662355),(2856,561513),(2416,692349),(2856,660591),(2856,559749),(2856,656349),(2856,555507),(39456,286353)]
      have h : ∀ i : Fin 21, (2352 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 5 ∧ maps (cert i).2 (2352 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
  · simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(0,0),(0,0),(0,0),(63,160125),(95,767697),(95,766521),(95,760347),(95,731535),(125,297339),(95,766395),(95,760221),(95,731409),(125,297129),(95,759633),(95,730821),(125,295953),(95,728763),(125,289779),(125,260967)]
      have h : ∀ i : Fin 21, (31 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (31 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(0,0),(0,0),(95,767697),(95,465171),(0,0),(207,699531),(207,695415),(219,767739),(219,465213),(207,699447),(207,695331),(219,767697),(219,465171),(2319,692979),(2327,785589),(2327,583905),(2327,777357),(2327,575673),(2358,199059)]
      have h : ∀ i : Fin 21, (79 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (79 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(95,767697),(0,0),(0,0),(0,0),(125,434343),(0,0),(219,785967),(219,779793),(219,750981),(249,316743),(222,785883),(222,779709),(222,750897),(250,434301),(2327,795963),(2327,752745),(2355,569541),(2327,748629),(2355,559251),(2355,501627)]
      have h : ∀ i : Fin 21, (93 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (93 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(125,434343),(125,434301),(0,0),(0,0),(0,0),(0,0),(0,0),(250,569877),(250,561645),(250,518427),(250,316743),(250,569793),(250,561561),(250,518343),(250,316659),(2358,694995),(2358,637371),(2358,334845),(2358,631197),(2358,328671),(2358,299859)]
      have h : ∀ i : Fin 21, (124 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (124 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(0,0),(207,699531),(207,670719),(207,569877),(0,0),(0,0),(207,699525),(207,670713),(207,569871),(2247,569103),(2251,699729),(2251,670917),(2251,570075),(2251,698847),(2251,670035),(2251,569193),(2841,748329),(2841,344961),(2841,301743)]
      have h : ∀ i : Fin 21, (199 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (199 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(207,699531),(0,0),(219,786261),(219,584577),(0,0),(0,0),(207,695409),(219,782139),(219,580455),(2251,699783),(2251,697713),(2387,798513),(2387,697671),(2381,695115),(2390,785631),(2390,583947),(2390,777387),(2390,575703),(2857,299979)]
      have h : ∀ i : Fin 21, (203 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (203 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(207,699531),(0,0),(0,0),(0,0),(222,785967),(222,584283),(0,0),(0,0),(462,695115),(470,800367),(470,699525),(2251,699153),(2381,699399),(2389,800241),(2389,699399),(2381,698811),(2389,799653),(2389,698811),(2842,762741),(2842,460215),(2872,301749)]
      have h : ∀ i : Fin 21, (206 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (206 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(219,786261),(219,785967),(0,0),(0,0),(249,569877),(0,0),(0,0),(219,762735),(219,748329),(249,513423),(2265,785967),(2389,779787),(2389,750975),(2417,452865),(2389,779199),(2389,750387),(2417,452277),(2265,748329),(2417,426987),(2417,398175)]
      have h : ∀ i : Fin 21, (217 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (217 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(219,786261),(0,0),(222,785967),(0,0),(0,0),(250,570171),(0,0),(0,0),(470,779787),(470,750975),(498,650427),(2265,785883),(2390,798609),(2390,769797),(2417,570129),(2396,800037),(2396,785631),(2420,569541),(2520,748623),(2858,460509),(2858,402885)]
      have h : ∀ i : Fin 21, (218 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (218 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(249,569877),(250,570171),(250,569877),(0,0),(0,0),(0,0),(0,0),(0,0),(498,426987),(498,398175),(498,297333),(2296,569499),(2420,697767),(2420,654549),(2420,452865),(2420,697179),(2420,653961),(2420,452277),(2544,513423),(2544,311739),(2544,297333)]
      have h : ∀ i : Fin 21, (248 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (248 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(2251,699783),(2251,699195),(0,0),(2265,785967),(2265,584283),(0,0),(0,0),(2319,692325),(2327,800367),(2327,699525),(0,0),(2381,697671),(2390,800577),(2390,699735),(2381,696495),(2390,799695),(2390,698853),(2520,790773),(2520,689931),(39458,217329)]
      have h : ∀ i : Fin 21, (2249 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (2249 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2265,785967),(2265,785883),(2265,785589),(0,0),(0,0),(2296,569499),(0,0),(0,0),(2520,800373),(2520,785967),(2544,569877),(0,0),(2520,800289),(2520,785883),(2544,569793),(2520,799995),(2520,785589),(2544,569499),(39441,709161),(39457,790791),(39457,718761)]
      have h : ∀ i : Fin 21, (2264 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (2264 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(2327,800373),(2327,796173),(0,0),(2355,697725),(2387,767643),(2389,786255),(0,0),(2390,769743),(2417,671007),(0,0),(2389,782055),(2390,767643),(2417,664749),(2396,793191),(2842,780927),(2858,696843),(2842,776685),(2858,692643),(6820,717279)]
      have h : ∀ i : Fin 21, (2323 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (2323 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2327,800373),(0,0),(0,0),(2327,793191),(0,0),(2358,692349),(2390,800667),(2390,800373),(0,0),(2520,785961),(2544,670713),(0,0),(2390,793485),(2841,779661),(2857,796125),(2390,793191),(2841,778191),(2857,794949),(2520,773991),(2544,656349),(39458,709557)]
      have h : ∀ i : Fin 21, (2326 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (2326 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(2355,697725),(2355,696843),(2358,694449),(0,0),(0,0),(2417,699825),(2417,699531),(0,0),(2857,670713),(2857,569871),(0,0),(2420,695331),(2858,782103),(2858,580419),(2420,694449),(2858,780927),(2858,579243),(2872,776391),(2872,574707),(39458,435171)]
      have h : ∀ i : Fin 21, (2353 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (2353 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2381,699525),(2381,695283),(0,0),(0,0),(2396,798567),(2396,697725),(0,0),(2381,694095),(0,0),(2396,797673),(2396,696831),(0,0),(2381,689853),(2396,793389),(2396,692547),(2381,689553),(2396,792495),(2396,691653),(2396,790395),(2396,689553),(42096,420657)]
      have h : ∀ i : Fin 21, (2380 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (2380 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2389,785961),(2390,800667),(0,0),(2396,798567),(0,0),(2420,699825),(0,0),(2390,785961),(0,0),(2396,768861),(2420,670713),(0,0),(2520,796173),(2842,782055),(2858,798519),(2842,766173),(2520,752055),(2858,768525),(6808,716007),(6824,791085),(6824,718743)]
      have h : ∀ i : Fin 21, (2388 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (2388 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2417,699825),(2417,697725),(2420,699825),(2420,697725),(0,0),(0,0),(0,0),(2544,699531),(0,0),(2858,671007),(2858,570165),(0,0),(2544,695331),(2858,664749),(2858,563907),(6576,692643),(6824,653955),(6824,452271),(6824,645555),(6824,443871),(39457,299793)]
      have h : ∀ i : Fin 21, (2416 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (2416 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2841,785961),(2842,786261),(2842,785967),(0,0),(0,0),(2872,785967),(2842,786255),(2842,785961),(0,0),(0,0),(2872,785961),(0,0),(2842,723861),(2842,709455),(6576,611937),(2842,723567),(2842,709161),(6576,610173),(2841,709161),(2872,723567),(2872,709161)]
      have h : ∀ i : Fin 21, (2840 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (2840 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2857,699525),(2858,800667),(2858,800373),(0,0),(2872,785967),(0,0),(2858,699819),(2858,699525),(0,0),(0,0),(2872,584277),(0,0),(6820,563901),(6824,664749),(6824,563901),(6820,562137),(6824,662985),(6824,562137),(39458,761733),(39458,459183),(42096,87681)]
      have h : ∀ i : Fin 21, (2856 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (2856 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(39457,695115),(39458,731409),(39458,730821),(39458,728763),(39457,594315),(0,0),(39458,227169),(39458,226581),(39458,224523),(0,0),(39457,90075),(0,0),(0,0),(39458,126369),(39458,25521),(0,0),(39458,125781),(39458,24933),(39458,123723),(39458,22875),(39457,22875)]
      have h : ∀ i : Fin 21, (39456 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 6 ∧ maps (cert i).2 (39456 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
  · simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(127,434301),(127,432831),(127,424599),(127,381381),(127,179697),(127,432663),(127,424431),(127,381213),(127,179529),(127,423549),(127,380331),(127,178647),(127,376215),(127,174531),(127,160125)]
      have h : ∀ i : Fin 21, (63 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (63 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(0,0),(0,0),(0,0),(127,434301),(0,0),(223,785967),(223,779793),(223,750981),(251,434343),(223,785883),(223,779709),(223,750897),(251,434301),(2335,793821),(2335,736197),(2359,569499),(2335,734139),(2359,559209),(2359,501585)]
      have h : ∀ i : Fin 21, (95 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (95 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(127,434301),(0,0),(0,0),(0,0),(0,0),(0,0),(251,569877),(251,561645),(251,518427),(251,316743),(254,569793),(254,561561),(254,518343),(254,316659),(2359,695121),(2359,637497),(2359,334971),(2359,631323),(2359,328797),(2359,299985)]
      have h : ∀ i : Fin 21, (125 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (125 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(0,0),(0,0),(223,785967),(223,584283),(0,0),(0,0),(463,695115),(471,800367),(471,699525),(2255,699153),(2383,699783),(2391,786219),(2391,584535),(2383,699195),(2391,785631),(2391,583947),(2843,762741),(2843,460215),(2873,301749)]
      have h : ∀ i : Fin 21, (207 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (207 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(223,785967),(0,0),(0,0),(251,570171),(0,0),(0,0),(471,779787),(471,750975),(499,650427),(2267,786219),(2391,798609),(2391,769797),(2419,570129),(2397,798021),(2397,769209),(2422,569541),(2521,748623),(2859,460509),(2859,402885)]
      have h : ∀ i : Fin 21, (219 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (219 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(223,785967),(0,0),(0,0),(0,0),(0,0),(254,569877),(0,0),(0,0),(478,795963),(478,752745),(502,569877),(2267,785589),(2397,800625),(2397,786219),(2421,570129),(2397,800037),(2397,785631),(2421,569541),(2846,748335),(2874,460215),(2874,402591)]
      have h : ∀ i : Fin 21, (222 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (222 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(251,570171),(251,569877),(0,0),(0,0),(0,0),(0,0),(0,0),(499,426987),(499,398175),(499,297333),(2297,569877),(2421,697767),(2421,654549),(2421,452865),(2421,697179),(2421,653961),(2421,452277),(2545,513423),(2545,311739),(2545,297333)]
      have h : ∀ i : Fin 21, (249 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (249 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(251,570171),(0,0),(254,569877),(0,0),(0,0),(0,0),(0,0),(0,0),(502,695415),(502,637791),(502,335265),(2297,569793),(2422,697767),(2422,654549),(2422,452865),(2428,699195),(2428,670383),(2428,569541),(2862,748629),(2862,345261),(2862,302043)]
      have h : ∀ i : Fin 21, (250 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (250 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(463,695115),(0,0),(0,0),(0,0),(478,795963),(478,695121),(0,0),(0,0),(0,0),(478,795957),(478,695115),(2510,699525),(2510,695409),(2906,767733),(2906,465207),(2510,695115),(2906,766851),(2906,464325),(2906,762735),(2906,460209),(3896,297333)]
      have h : ∀ i : Fin 21, (462 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (462 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(471,785961),(0,0),(0,0),(478,795963),(0,0),(502,699531),(0,0),(0,0),(0,0),(478,752739),(502,670713),(2518,785961),(2522,798609),(2522,769791),(2922,452859),(2522,798021),(2522,769203),(2922,452271),(2908,748329),(2936,460215),(2936,402585)]
      have h : ∀ i : Fin 21, (470 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (470 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(499,434337),(0,0),(502,699531),(502,695415),(0,0),(0,0),(0,0),(0,0),(0,0),(502,518421),(502,316737),(2546,699825),(2546,697767),(2546,535179),(2546,434337),(2552,695121),(2924,637491),(2924,334965),(2924,631317),(2924,328791),(2552,299979)]
      have h : ∀ i : Fin 21, (498 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (498 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(0,0),(2255,699153),(2255,670341),(2255,569499),(0,0),(0,0),(2255,699135),(2255,670323),(2255,569481),(0,0),(2255,699051),(2255,670239),(2255,569397),(2255,698757),(2255,669945),(2255,569103),(39376,718365),(39376,113313),(39376,98907)]
      have h : ∀ i : Fin 21, (2247 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2247 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(2255,699153),(0,0),(2267,786219),(2267,584535),(0,0),(0,0),(2383,697713),(2391,800661),(2391,699819),(0,0),(2383,697671),(2391,800577),(2391,699735),(2510,698811),(2518,799653),(2518,698811),(6612,791367),(6612,690525),(39462,217581)]
      have h : ∀ i : Fin 21, (2251 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2251 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(2267,786219),(2267,785631),(0,0),(0,0),(2297,569877),(0,0),(0,0),(2521,800373),(2521,785967),(2545,569877),(0,0),(2522,800625),(2522,786219),(2546,570129),(2522,800037),(2522,785631),(2546,569541),(39443,766509),(39459,692727),(39459,620697)]
      have h : ∀ i : Fin 21, (2265 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2265 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2297,569877),(2297,569793),(2297,569499),(0,0),(0,0),(0,0),(0,0),(0,0),(2552,699531),(2552,670719),(2552,569877),(0,0),(2552,699447),(2552,670635),(2552,569793),(2552,699153),(2552,670341),(2552,569499),(39473,735567),(39473,231357),(39473,216951)]
      have h : ∀ i : Fin 21, (2296 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2296 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(0,0),(0,0),(2335,793191),(2335,692349),(2383,697725),(2383,696843),(0,0),(2521,800367),(2521,699525),(0,0),(2383,692643),(2521,796125),(2521,695283),(2383,692349),(2521,794949),(2521,694107),(2521,790791),(2521,689949),(41952,106905)]
      have h : ∀ i : Fin 21, (2319 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2319 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(0,0),(2335,793191),(0,0),(2359,699531),(2391,800667),(2391,800373),(0,0),(2521,785961),(2545,670713),(0,0),(2397,796173),(2843,782103),(2859,697725),(2397,795291),(2843,780927),(2859,696843),(2846,776391),(2862,692349),(39522,719133)]
      have h : ∀ i : Fin 21, (2327 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2327 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(2359,699531),(2359,695331),(0,0),(0,0),(2419,697725),(2421,699531),(0,0),(2859,786261),(2859,584577),(0,0),(2421,695331),(2859,782103),(2859,580419),(2428,692349),(2874,780927),(2874,579243),(2874,776685),(2874,575001),(39522,434247)]
      have h : ∀ i : Fin 21, (2355 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2355 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2359,699531),(0,0),(0,0),(2359,692349),(0,0),(0,0),(2422,699825),(2422,699531),(0,0),(2862,785967),(2862,584283),(0,0),(2422,692643),(2873,779709),(2873,578025),(2422,692349),(2873,778533),(2873,576849),(2862,776391),(2862,574707),(41952,320601)]
      have h : ∀ i : Fin 21, (2358 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2358 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(2383,697725),(0,0),(0,0),(2397,800667),(2397,699825),(0,0),(2383,696831),(0,0),(2397,800367),(2397,699525),(0,0),(2510,695283),(2522,798519),(2522,697677),(2510,694095),(2522,797337),(2522,696495),(6549,790821),(6549,689979),(42097,435513)]
      have h : ∀ i : Fin 21, (2381 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2381 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(0,0),(2391,800667),(2391,798567),(0,0),(2419,697725),(0,0),(2391,786255),(0,0),(2391,769743),(2419,654495),(0,0),(2391,782055),(2391,767643),(2419,650337),(6549,796173),(6549,752937),(6821,569871),(6549,750837),(6821,561513),(6821,518283)]
      have h : ∀ i : Fin 21, (2387 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2387 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(2391,800667),(0,0),(2397,800667),(0,0),(2421,699825),(0,0),(2391,785961),(0,0),(2397,785961),(2421,670713),(0,0),(2522,798567),(2906,782055),(2922,798519),(2906,766173),(2522,768861),(2922,768525),(6812,735591),(6828,692979),(6828,620343)]
      have h : ∀ i : Fin 21, (2389 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2389 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2391,800667),(0,0),(0,0),(2397,798567),(0,0),(2422,699825),(0,0),(2518,785961),(0,0),(2522,786255),(2546,671007),(0,0),(2521,796173),(2843,782055),(2859,798519),(6549,800037),(6612,785619),(6821,799695),(6809,762861),(6826,692979),(39524,719379)]
      have h : ∀ i : Fin 21, (2390 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2390 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2397,800667),(2397,798567),(0,0),(0,0),(0,0),(2428,697725),(0,0),(2522,800373),(0,0),(2908,785961),(2924,800367),(0,0),(2522,796173),(2908,779661),(2924,796125),(6549,793485),(6809,797343),(6825,797343),(6809,791085),(6825,791085),(42100,535143)]
      have h : ∀ i : Fin 21, (2396 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2396 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(2419,697725),(2421,699825),(2422,697725),(0,0),(0,0),(0,0),(2545,699531),(0,0),(2859,671007),(2859,570165),(0,0),(2546,697725),(2922,664749),(2922,563907),(6577,697179),(6825,653955),(6825,452271),(6828,779709),(6828,578025),(39459,436347)]
      have h : ∀ i : Fin 21, (2417 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2417 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2421,699825),(2422,699825),(0,0),(2428,697725),(0,0),(0,0),(0,0),(2546,699531),(0,0),(2924,670713),(2924,569871),(0,0),(2552,695331),(2936,782103),(2936,580419),(6577,696843),(6826,785967),(6826,584283),(6840,793821),(6840,692979),(39536,435171)]
      have h : ∀ i : Fin 21, (2420 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2420 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2521,800373),(2522,800667),(2522,800373),(0,0),(0,0),(2552,699531),(0,0),(0,0),(0,0),(2846,785961),(2862,800367),(0,0),(6612,798567),(6809,782049),(6826,798519),(6612,797685),(6809,780579),(6826,797343),(39443,723945),(39459,791169),(39536,709539)]
      have h : ∀ i : Fin 21, (2520 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2520 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2545,699531),(2546,699825),(2546,699531),(2552,699531),(0,0),(0,0),(0,0),(0,0),(0,0),(2862,670713),(2862,569871),(0,0),(6640,697725),(6826,654543),(6826,452859),(6640,696843),(6826,653955),(6826,452271),(39536,793569),(39536,692727),(39473,300717)]
      have h : ∀ i : Fin 21, (2544 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2544 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(2843,786261),(2843,785967),(0,0),(0,0),(2873,785967),(2843,786255),(2843,785961),(0,0),(0,0),(2873,785961),(0,0),(6612,782049),(6612,767643),(6640,650337),(6612,780579),(6612,766173),(6640,648573),(39376,727773),(39462,773727),(39462,716103)]
      have h : ∀ i : Fin 21, (2841 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2841 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2843,786261),(0,0),(2846,785967),(0,0),(0,0),(2874,786261),(2906,786255),(2908,786255),(0,0),(0,0),(2936,786255),(0,0),(6549,743655),(6549,729249),(6577,650343),(6812,724209),(6812,709803),(7088,766179),(6612,729249),(6828,741303),(6828,712491)]
      have h : ∀ i : Fin 21, (2842 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2842 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(2859,800667),(2859,800373),(0,0),(2873,785967),(0,0),(2859,699819),(2859,699525),(0,0),(0,0),(2873,584277),(0,0),(6821,697761),(6826,767697),(6826,465159),(6821,697173),(6826,766521),(6826,463983),(39462,778533),(39462,576831),(42097,334965)]
      have h : ∀ i : Fin 21, (2857 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2857 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2859,800667),(0,0),(2862,800373),(0,0),(2874,786261),(0,0),(2922,699819),(2924,699819),(0,0),(0,0),(2936,584571),(0,0),(6821,664749),(6825,664749),(6826,563901),(6828,798021),(6840,766521),(7088,466677),(39459,762909),(39524,561501),(42100,736239)]
      have h : ∀ i : Fin 21, (2858 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2858 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(2873,785967),(2874,786261),(2874,785967),(0,0),(0,0),(0,0),(2936,786261),(2936,785967),(0,0),(0,0),(3896,569871),(0,0),(6828,782103),(6828,767697),(7088,650343),(6828,780927),(6828,766521),(7088,648579),(39462,747327),(42097,740769),(42097,711957)]
      have h : ∀ i : Fin 21, (2872 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (2872 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(6577,697767),(6577,697725),(6577,694407),(6577,692349),(0,0),(0,0),(6640,697725),(0,0),(0,0),(7088,798609),(7088,697767),(0,0),(0,0),(7088,798567),(7088,697725),(6640,692349),(7088,795249),(7088,694407),(7088,793191),(7088,692349),(40496,286353)]
      have h : ∀ i : Fin 21, (6576 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (6576 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(6809,798603),(6809,769707),(6812,727737),(0,0),(0,0),(6840,786219),(6809,767643),(0,0),(6812,723609),(0,0),(6840,782091),(0,0),(0,0),(6812,709161),(6840,767643),(6809,740121),(6809,711225),(6840,727737),(6809,709161),(6840,723609),(6840,709161)]
      have h : ∀ i : Fin 21, (6808 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (6808 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(6821,699819),(6821,670923),(0,0),(6828,800667),(6828,786219),(0,0),(6821,570075),(0,0),(6828,699819),(0,0),(6828,584523),(0,0),(0,0),(6828,670923),(6828,570075),(39522,697173),(39522,653787),(39522,452085),(42100,492495),(42100,189951),(42100,161055)]
      have h : ∀ i : Fin 21, (6820 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (6820 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(6825,697761),(6826,800667),(6828,800667),(0,0),(6840,786219),(0,0),(6826,697761),(0,0),(6828,697761),(0,0),(6840,580407),(0,0),(0,0),(7088,769755),(7088,465159),(39524,695115),(39536,769083),(42100,658191),(42100,555285),(39536,460359),(44336,87681)]
      have h : ∀ i : Fin 21, (6824 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (6824 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(39443,760461),(39443,758991),(39443,756933),(0,0),(39473,728763),(39443,760449),(39443,758979),(39443,756921),(0,0),(39473,728733),(0,0),(0,0),(39443,714579),(39473,743649),(0,0),(39443,713991),(39473,742179),(39443,711933),(39473,740121),(39473,711933)]
      have h : ∀ i : Fin 21, (39441 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (39441 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(0,0),(39459,798609),(39459,798021),(39459,795963),(39473,728763),(0,0),(39459,697761),(39459,697173),(39459,695115),(0,0),(39473,224523),(0,0),(0,0),(39536,731409),(39536,227169),(0,0),(39536,730821),(39536,226581),(39536,728763),(39536,224523),(40496,90075)]
      have h : ∀ i : Fin 21, (39457 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (39457 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(39459,798609),(0,0),(39462,733173),(39462,729057),(39459,731409),(0,0),(39522,697761),(39524,699819),(39524,697761),(0,0),(39536,697761),(0,0),(0,0),(39522,596961),(41952,243969),(0,0),(39524,599019),(42097,653151),(39524,596961),(42097,640803),(39536,596961)]
      have h : ∀ i : Fin 21, (39458 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (39458 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
    · let cert : Fin 21 → ℕ × ℕ := ![(42097,748329),(42097,344751),(42100,699783),(42100,697725),(0,0),(0,0),(0,0),(42100,615981),(42100,613923),(42097,244179),(0,0),(42100,212361),(42100,210303),(0,0),(42097,42285),(0,0),(42100,128547),(42100,27579),(42100,126489),(42100,25521),(42097,25521)]
      have h : ∀ i : Fin 21, (42096 : ℕ).testBit i = false →
          (cert i).1 ∈ levels 7 ∧ maps (cert i).2 (42096 ||| 2^(i:ℕ)) (cert i).1 := by decide
      exact ⟨(cert e).1, (h e he).1, ⟨isoOfMaps (h e he).2⟩⟩
private def dense : List ℕ := (levels 7).map fun x => 2097151 ^^^ x
private def certificates_0 : List SplitCert := [⟨0,2097024,0,2097024,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_0 : row 2097024 dense certificates_0 = true := by decide

private def certificates_1 : List SplitCert := [⟨2096896,32,2080640,16384,664797,800613⟩,⟨2096928,0,2096928,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_1 : row 2096928 dense certificates_1 = true := by decide

private def certificates_2 : List SplitCert := [⟨2096896,4,2080640,16384,664797,664785⟩,⟨4096,2092804,16384,2080544,671013,664797⟩,⟨0,2096900,0,2096900,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_2 : row 2096900 dense certificates_2 = true := by decide

private def certificates_3 : List SplitCert := [⟨2096896,1,2080640,16384,664797,663063⟩,⟨2096896,1,2096896,32,800667,663453⟩,⟨2096896,1,2096896,4,800667,800289⟩,⟨0,2096897,0,2096897,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_3 : row 2096897 dense certificates_3 = true := by decide

private def certificates_4 : List SplitCert := [⟨48,2096640,384,2096640,537237,800667⟩,⟨2095664,1024,2096416,512,584571,699825⟩,⟨2096,2094592,2308,2094592,251163,800667⟩,⟨48,2096640,257,2096640,486879,800667⟩,⟨0,2096688,0,2096688,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_4 : row 2096688 dense certificates_4 = true := by decide

private def certificates_5 : List SplitCert := [⟨40,2096640,384,2096640,580455,800667⟩,⟨2095656,1024,2095904,1024,699819,800667⟩,⟨32,2096648,256,2096644,584571,798609⟩,⟨40,2096640,257,2096640,573315,800667⟩,⟨2096168,512,2095664,1024,671013,699825⟩,⟨0,2096680,0,2096680,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_5 : row 2096680 dense certificates_5 = true := by decide

private def certificates_6 : List SplitCert := [⟨33,2096640,384,2096640,584151,800667⟩,⟨2096672,1,2096416,512,786261,781047⟩,⟨1572353,524320,1900292,196608,307251,435321⟩,⟨32,2096641,256,2096641,584571,800667⟩,⟨2096672,1,2095664,1024,699819,663405⟩,⟨2096672,1,2096168,512,786255,781047⟩,⟨2096673,0,2096673,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_6 : row 2096673 dense certificates_6 = true := by decide

private def certificates_7 : List SplitCert := [⟨12,2096640,384,2096640,800661,800667⟩,⟨4,2096648,1024,2095904,664833,671013⟩,⟨2095628,1024,2095876,1024,769791,800667⟩,⟨12,2096640,257,2096640,799695,800667⟩,⟨2072076,24576,1310256,786432,402759,798021⟩,⟨4,2096648,32,2096648,664839,800667⟩,⟨12,2096640,33,2096640,670383,800667⟩,⟨0,2096652,0,2096652,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_7 : row 2096652 dense certificates_7 = true := by decide

private def certificates_8 : List SplitCert := [⟨9,2096640,384,2096640,800241,800667⟩,⟨1,2096648,1024,2095904,663405,671013⟩,⟨1,2096648,256,2096644,797847,798609⟩,⟨2096641,8,2095873,1024,671013,671007⟩,⟨9,2096640,48,2096640,536193,800667⟩,⟨2096648,1,2095656,1024,786255,663405⟩,⟨2096641,8,2096641,32,800667,671013⟩,⟨1,2096648,4,2096648,800289,800667⟩,⟨2096649,0,2096649,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_8 : row 2096649 dense certificates_8 = true := by decide

private def certificates_9 : List SplitCert := [⟨48,2094848,2176,2094848,268425,800667⟩,⟨16,2094880,2048,2094880,769743,800667⟩,⟨1536,2093360,4352,2092548,268401,798603⟩,⟨304,2094592,2305,2094592,480117,800667⟩,⟨256,2094640,2048,2094640,798567,800667⟩,⟨512,2094384,2048,2094632,769755,786261⟩,⟨272,2094624,2049,2094624,760629,800667⟩,⟨1536,2093360,2052,2094600,251637,800661⟩,⟨1963808,131088,2094600,2049,583947,385119⟩,⟨2094896,0,2094896,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_9 : row 2094896 dense certificates_9 = true := by decide

private def certificates_10 : List SplitCert := [⟨36,2094848,2176,2094848,348687,800667⟩,⟨4,2094880,2048,2094880,800613,800667⟩,⟨32,2094852,2048,2094852,467217,800667⟩,⟨32,2094852,2048,2094849,467217,800037⟩,⟨768,2094116,8208,2088480,741063,782139⟩,⟨2086692,8192,2031144,65536,750849,800373⟩,⟨2029348,65536,2063905,32768,752073,786261⟩,⟨2078500,16384,2080268,16384,664749,800667⟩,⟨1963812,131072,2094601,2048,583947,466683⟩,⟨4,2094880,16,2094880,782145,800667⟩,⟨2094884,0,2094884,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_10 : row 2094884 dense certificates_10 = true := by decide

private def certificates_11 : List SplitCert := [⟨6,2094848,2176,2094848,800271,800667⟩,⟨4098,2090756,17408,2079520,661599,664797⟩,⟨2,2094852,2048,2094852,800025,800667⟩,⟨2,2094852,2048,2094849,800025,800037⟩,⟨262,2094592,2096,2094592,496923,800667⟩,⟨2093826,1028,2030120,66560,347019,779649⟩,⟨4100,2090754,2080,2094593,670917,800625⟩,⟨2093830,1024,1048076,1048576,312033,781095⟩,⟨4096,2090758,4096,2092553,800667,798567⟩,⟨6,2094848,48,2094848,528129,800667⟩,⟨2,2094852,32,2094852,663663,800667⟩,⟨0,2094854,0,2094854,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_11 : row 2094854 dense certificates_11 = true := by decide

private def certificates_12 : List SplitCert := [⟨2094784,32,1048448,1048576,536193,781065⟩,⟨64,2094752,4096,2092832,797685,798609⟩,⟨1024,2093792,262144,1834756,697053,460509⟩,⟨1832640,262176,1048320,1048577,525735,724239⟩,⟨576,2094240,8208,2088480,750177,782145⟩,⟨576,2094240,262152,1834528,797847,763035⟩,⟨13312,2081504,1056769,1039904,224913,779037⟩,⟨1088,2093728,65540,2031112,699399,578109⟩,⟨1537696,557120,1949192,147457,558369,452127⟩,⟨73728,2021088,262160,1832736,798519,769083⟩,⟨576,2094240,768,2094116,798021,800661⟩,⟨1536,2093280,768,2094086,671013,800661⟩,⟨0,2094816,0,2094816,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_12 : row 2094816 dense certificates_12 = true := by decide

private def certificates_13 : List SplitCert := [⟨2094784,8,1048448,1048576,536193,536163⟩,⟨64,2094728,16384,2080544,663327,670971⟩,⟨2062024,32768,1965828,131072,663159,671013⟩,⟨2062024,32768,1965825,131072,659211,671013⟩,⟨1898184,196608,1047088,1049600,533163,616875⟩,⟨12288,2082504,524320,1572360,656811,649047⟩,⟨1537736,557056,1572353,524320,441063,569199⟩,⟨576,2094216,65540,2031112,800241,750981⟩,⟨36864,2057928,4104,2092545,800241,793821⟩,⟨1947336,147456,1046288,1048608,432957,782055⟩,⟨1569480,525312,1046276,1048608,312039,786255⟩,⟨4160,2090632,4098,2090756,800661,798609⟩,⟨2094784,8,2094784,32,800667,671013⟩,⟨2094792,0,2094792,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_13 : row 2094792 dense certificates_13 = true := by decide

private def certificates_14 : List SplitCert := [⟨48,2094720,32896,2064128,503625,796257⟩,⟨16,2094752,4096,2092832,786207,798609⟩,⟨544,2094224,4608,2092292,670923,769797⟩,⟨1536,2093232,6144,2090753,537201,800025⟩,⟨128,2094640,2048,2094640,800625,800667⟩,⟨2078384,16384,2031144,65536,584199,699531⟩,⟨98304,1996464,6144,2090529,781263,799689⟩,⟨544,2094224,2560,2094092,654459,584571⟩,⟨544,2094224,8193,2088456,620979,782145⟩,⟨128,2094640,256,2094640,798609,800667⟩,⟨2078384,16384,2086692,8192,580365,699825⟩,⟨1536,2093232,4098,2090756,486879,800613⟩,⟨16,2094752,64,2094752,753033,800667⟩,⟨1570464,524304,1963656,131136,559251,748623⟩,⟨2094768,0,2094768,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_14 : row 2094768 dense certificates_14 = true := by decide

private def certificates_15 : List SplitCert := [⟨40,2094720,32896,2064128,575655,796257⟩,⟨32,2094728,16384,2080544,800613,670971⟩,⟨32,2094728,4096,2092804,584523,798609⟩,⟨1536,2093224,6144,2090753,537201,785619⟩,⟨8192,2086568,8192,2088496,800667,786219⟩,⟨2078376,16384,1965608,131072,569793,800373⟩,⟨2086536,8224,1572384,524289,653835,735753⟩,⟨2093736,1024,2080268,16384,563997,800625⟩,⟨1537704,557056,1949193,147456,558369,452277⟩,⟨2094632,128,1963824,131072,670635,662403⟩,⟨2090664,4096,2086692,8192,782145,786261⟩,⟨525312,1569448,262400,1832454,584577,460509⟩,⟨8,2094752,64,2094752,796251,800667⟩,⟨32,2094728,64,2094728,349665,800667⟩,⟨2029224,65536,1570480,524288,653835,697767⟩,⟨0,2094760,0,2094760,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_15 : row 2094760 dense certificates_15 = true := by decide

private def certificates_16 : List SplitCert := [⟨34,2094720,32896,2064128,584181,796257⟩,⟨2,2094752,4096,2092832,797673,798609⟩,⟨2094722,32,1965828,131072,662487,800271⟩,⟨2094722,32,1965825,131072,670635,800271⟩,⟨640,2094114,8208,2088480,749295,781257⟩,⟨2094626,128,2031144,65536,779199,779709⟩,⟨8192,2086562,8192,2088481,800667,786219⟩,⟨1024,2093730,65536,2031116,699447,578109⟩,⟨2078370,16384,1965577,131072,569793,800373⟩,⟨2094624,130,2062096,32800,699447,626517⟩,⟨2094626,128,2086692,8192,785631,782103⟩,⟨4128,2090626,4100,2090754,580365,798609⟩,⟨2,2094752,64,2094752,800661,800667⟩,⟨2094722,32,2062024,32768,795291,584181⟩,⟨2094626,128,2078384,16384,696831,664797⟩,⟨2,2094752,8,2094752,798021,800667⟩,⟨2094754,0,2094754,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_16 : row 2094754 dense certificates_16 = true := by decide

private def certificates_17 : List SplitCert := [⟨12,2094720,32896,2064128,799977,796257⟩,⟨4,2094728,16384,2080544,664785,670971⟩,⟨4,2094728,4096,2092804,798555,798609⟩,⟨32772,2061960,36864,2060033,798555,793569⟩,⟨520,2094212,8224,2088464,584523,782145⟩,⟨512,2094220,16384,2080296,699783,650433⟩,⟨1566348,528384,1539617,557056,324009,800373⟩,⟨2090636,4096,2080268,16384,537153,671013⟩,⟨516,2094216,8193,2088456,800037,767739⟩,⟨132,2094600,1536,2093360,526209,800661⟩,⟨2090636,4096,2078500,16384,664839,671013⟩,⟨2090632,4100,2093826,1028,662403,670971⟩,⟨640,2094092,1088,2093728,699531,786255⟩,⟨4,2094728,64,2094728,800367,800667⟩,⟨516,2094216,544,2094224,580455,786261⟩,⟨4,2094728,32,2094728,664839,800667⟩,⟨65536,2029196,524288,1570466,697767,653835⟩,⟨2094732,0,2094732,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_17 : row 2094732 dense certificates_17 = true := by decide

private def certificates_18 : List SplitCert := [⟨10,2094720,32896,2064128,800271,796257⟩,⟨2,2094728,16384,2080544,663315,670971⟩,⟨2094722,8,1965828,131072,662487,670617⟩,⟨2094722,8,1965825,131072,670635,670617⟩,⟨2061834,32896,1310256,786432,797577,402423⟩,⟨2093704,1026,2031112,65568,347613,778515⟩,⟨8192,2086538,16384,2080289,699825,670971⟩,⟨2094602,128,2080268,16384,534003,664797⟩,⟨4096,2090634,4096,2092553,800667,800625⟩,⟨2094600,130,1963808,131088,670635,508935⟩,⟨2094602,128,2078500,16384,670383,664797⟩,⟨4096,2090634,4096,2090758,800667,798609⟩,⟨1963656,131074,1570400,524416,334845,796251⟩,⟨2094722,8,2062024,32768,795291,800271⟩,⟨4098,2090632,1536,2093232,536163,798519⟩,⟨2,2094728,32,2094728,663663,800667⟩,⟨1963658,131072,1963682,131072,569499,800667⟩,⟨2,2094728,4,2094728,800373,800667⟩,⟨0,2094730,0,2094730,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_18 : row 2094730 dense certificates_18 = true := by decide

private def certificates_19 : List SplitCert := [⟨9,2094720,32896,2064128,800229,796257⟩,⟨1,2094728,16384,2080544,663063,670971⟩,⟨2094721,8,1965828,131072,670635,670617⟩,⟨2094721,8,1965825,131072,662487,670617⟩,⟨2070153,24576,1047088,1049600,533799,615993⟩,⟨8192,2086537,524288,1572392,697179,653835⟩,⟨136,2094593,2080,2094593,670971,800667⟩,⟨4096,2090633,32768,2063884,800373,800289⟩,⟨2094601,128,2094601,2048,800667,800625⟩,⟨73728,2021001,1049088,1045808,563955,536193⟩,⟨2094601,128,1963812,131072,670635,662403⟩,⟨4096,2090633,256,2094598,800625,798567⟩,⟨1963656,131073,1570400,524416,334845,796125⟩,⟨2094721,8,2062024,32768,793191,800271⟩,⟨4104,2090625,1536,2093232,524403,796125⟩,⟨1,2094728,32,2094728,663453,800667⟩,⟨2094721,8,2094722,32,798567,671013⟩,⟨1,2094728,4,2094728,800289,800667⟩,⟨2094721,8,2094722,8,798567,800667⟩,⟨0,2094729,0,2094729,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_19 : row 2094729 dense certificates_19 = true := by decide

private def certificates_20 : List SplitCert := [⟨3,2094720,32896,2064128,794937,796257⟩,⟨513,2094210,525312,1571616,663405,645141⟩,⟨2094721,2,1965828,131072,670635,660915⟩,⟨2094721,2,1965825,131072,662487,660915⟩,⟨515,2094208,8240,2088448,512085,782145⟩,⟨196608,1898115,1572864,523816,664839,399147⟩,⟨130,2094593,2080,2094593,660081,800667⟩,⟨65664,2029059,98304,1998348,795837,752073⟩,⟨512,2094211,262144,1834505,797895,763035⟩,⟨2090624,4099,1963776,131120,662487,512085⟩,⟨130,2094593,32800,2062084,626517,800289⟩,⟨128,2094595,4096,2090758,798567,800037⟩,⟨2074241,20482,1275616,819200,696651,752055⟩,⟨2094721,2,2062024,32768,793191,795273⟩,⟨129,2094594,1536,2093232,527889,800367⟩,⟨1114112,980611,1572864,521896,697767,399147⟩,⟨2094721,2,2094722,32,798567,663663⟩,⟨2061955,32768,2061964,32768,795291,800667⟩,⟨2094721,2,2094722,8,798567,798021⟩,⟨2094721,2,2094721,8,800667,798021⟩,⟨2094723,0,2094723,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_20 : row 2094723 dense certificates_20 = true := by decide

private def certificates_21 : List SplitCert := [⟨2093104,1537,1031040,1065984,533763,632535⟩,⟨12288,2082353,36864,2060064,763035,799899⟩,⟨24576,2070065,36864,2060036,402885,797847⟩,⟨2093105,1536,1964801,132096,662481,383271⟩,⟨1,2094640,2048,2094640,799899,800667⟩,⟨266240,1828401,36864,2059816,767739,791373⟩,⟨2093617,1024,2063905,32768,695409,584199⟩,⟨8240,2086401,98312,1998340,670575,752955⟩,⟨48,2094593,4104,2092545,251577,798609⟩,⟨1,2094640,256,2094640,797847,800667⟩,⟨2093617,1024,2029348,65536,584181,699447⟩,⟨786432,1308209,36864,2057990,398475,791085⟩,⟨2093616,1025,2057952,36864,692619,466167⟩,⟨48,2094593,36864,2057928,402735,793485⟩,⟨1,2094640,128,2094640,800241,800667⟩,⟨1963569,131072,2061992,32768,698811,584577⟩,⟨16,2094625,4096,2090658,786207,798567⟩,⟨24576,2070065,32772,2061960,486879,800241⟩,⟨24576,2070065,32776,2061954,369279,796125⟩,⟨24576,2070065,32776,2061953,369279,793389⟩,⟨8240,2086401,8705,2086018,99933,782103⟩,⟨0,2094641,0,2094641,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_21 : row 2094641 dense certificates_21 = true := by decide

private def certificates_22 : List SplitCert := [⟨2093096,1537,1031040,1065984,562575,632535⟩,⟨2094120,513,2029344,67584,800271,799899⟩,⟨40,2094593,34816,2062084,578007,800289⟩,⟨40,2094593,4352,2092545,340407,798609⟩,⟨1009193,1085440,521776,1574912,696651,402885⟩,⟨1,2094632,2048,2094632,799899,800667⟩,⟨2094121,512,2063905,32768,753033,785883⟩,⟨33,2094600,2052,2094600,349569,800667⟩,⟨2093609,1024,2094601,2048,786255,467229⟩,⟨1,2094632,512,2094384,781047,786261⟩,⟨2093609,1024,1963812,131072,699429,800289⟩,⟨20512,2074121,4864,2089990,584523,697725⟩,⟨2094120,513,2057952,36864,735837,768693⟩,⟨40,2094593,36864,2057928,460359,793485⟩,⟨2029097,65536,1570480,524288,653151,697767⟩,⟨2029097,65536,2029224,65536,799641,800667⟩,⟨8,2094625,4096,2090658,800613,798567⟩,⟨33,2094600,132,2094600,231969,800667⟩,⟨524296,1570337,73728,2021002,467217,575715⟩,⟨2093609,1024,2094601,128,786255,467271⟩,⟨1045033,1049600,1569411,525312,400821,786261⟩,⟨2094121,512,2093617,1024,671013,699825⟩,⟨2094633,0,2094633,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_22 : row 2094633 dense certificates_22 = true := by decide

private def certificates_23 : List SplitCert := [⟨1536,2093094,98304,1998720,670635,800271⟩,⟨512,2094118,262144,1834784,797895,763029⟩,⟨1024,2093606,262144,1834756,697053,763029⟩,⟨2028070,66560,1957633,139264,500733,800289⟩,⟨4098,2090532,10240,2086448,785571,798555⟩,⟨2094626,4,2031144,65536,779199,779691⟩,⟨1996326,98304,1801761,294912,746985,798609⟩,⟨2094598,32,1048076,1048576,528123,781065⟩,⟨544,2094086,1048577,1048072,733437,528123⟩,⟨2057766,36864,1537840,557056,697029,633675⟩,⟨1832486,262144,1832740,262144,763029,800667⟩,⟨2094598,32,2093830,1024,671013,800661⟩,⟨512,2094118,512,2094304,800667,800661⟩,⟨1024,2093606,512,2094280,699825,786255⟩,⟨2061862,32768,1570480,524288,692325,654549⟩,⟨2061862,32768,2029224,65536,779199,786261⟩,⟨2094626,4,2094626,128,800667,800661⟩,⟨524288,1570342,1048576,1046156,786261,427281⟩,⟨34,2094596,4098,2090632,584481,798567⟩,⟨32,2094598,4096,2090633,584523,798567⟩,⟨34,2094596,129,2094594,467181,800373⟩,⟨1766950,327680,1569329,525312,597123,699195⟩,⟨2061862,32768,2029097,65536,778191,786261⟩,⟨2094630,0,2094630,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_23 : row 2094630 dense certificates_23 = true := by decide

private def certificates_24 : List SplitCert := [⟨1537,2093092,98432,1998592,670587,800271⟩,⟨513,2094116,12288,2084640,797493,800613⟩,⟨2070053,24576,917252,1179648,513171,649257⟩,⟨36,2094593,4352,2092545,348639,798609⟩,⟨513,2094116,8208,2088480,750225,782139⟩,⟨2094628,1,2031144,65536,779787,778305⟩,⟨512,2094117,8192,2088481,800625,782139⟩,⟨1963553,131076,1555980,540672,648411,563943⟩,⟨32,2094597,4096,2092553,584523,798609⟩,⟨2090532,4097,1959728,135168,692961,619635⟩,⟨2094628,1,2086692,8192,786219,780705⟩,⟨32,2094597,4096,2090758,584523,800625⟩,⟨513,2094116,576,2094240,800571,800661⟩,⟨33,2094596,4160,2090632,584481,798567⟩,⟨2090533,4096,1570480,524288,692535,653961⟩,⟨4096,2090533,65536,2029224,785967,779661⟩,⟨4,2094625,4096,2090658,798555,798567⟩,⟨1037861,1056768,521868,1572864,397923,697179⟩,⟨2078245,16384,1963658,131072,662355,800373⟩,⟨2093605,1024,2093705,1024,671007,800667⟩,⟨32,2094597,128,2094595,467265,800373⟩,⟨4,2094625,16,2094625,782145,800667⟩,⟨2090533,4096,2029097,65536,779787,785967⟩,⟨2090533,4096,2061862,32768,800289,800373⟩,⟨2094629,0,2094629,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_24 : row 2094629 dense certificates_24 = true := by decide

private def certificates_25 : List SplitCert := [⟨1536,2093070,98304,1998720,670635,670617⟩,⟨2093574,1032,1833760,263168,460503,769017⟩,⟨512,2094094,262144,1834756,797895,402879⟩,⟨1963022,131584,1957633,139264,212613,800625⟩,⟨2061834,32772,1310256,786432,797577,402393⟩,⟨514,2094092,5120,2091560,696495,654549⟩,⟨1897998,196608,1310241,786432,401241,798609⟩,⟨2094602,4,2080268,16384,534003,664785⟩,⟨2093574,1032,1048072,1048577,427281,776685⟩,⟨2057742,36864,1308464,786432,797871,398475⟩,⟨2094602,4,2078500,16384,670383,664785⟩,⟨1046030,1048576,1046278,1048576,398469,800667⟩,⟨512,2094094,1024,2093792,699825,786255⟩,⟨512,2094094,512,2094280,800667,570165⟩,⟨514,2094092,544,2094224,579573,671007⟩,⟨2094602,4,2093736,1024,785961,664833⟩,⟨1963534,131072,1963682,131072,348687,800667⟩,⟨2094602,4,2090636,4096,797685,798555⟩,⟨1963534,131072,1963658,131072,315855,800667⟩,⟨8,2094598,4096,2090633,800613,798567⟩,⟨1963022,131584,1570433,524290,181743,753033⟩,⟨8196,2086410,8224,2086417,580365,786219⟩,⟨73728,2020878,524296,1570337,664749,735837⟩,⟨8,2094598,32,2094598,671013,800667⟩,⟨1963534,131072,2078245,16384,569541,800373⟩,⟨0,2094606,0,2094606,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_25 : row 2094606 dense certificates_25 = true := by decide

private def certificates_26 : List SplitCert := [⟨1537,2093068,98432,1998592,670587,670617⟩,⟨9,2094596,17408,2079520,661317,664839⟩,⟨9,2094596,6144,2090756,799899,800625⟩,⟨12,2094593,4352,2092545,795225,798609⟩,⟨2078216,16389,1539120,557568,334797,623991⟩,⟨8704,2085901,528384,1568296,663327,752595⟩,⟨520,2094085,9216,2087457,584481,782139⟩,⟨2094604,1,2080268,16384,535179,663063⟩,⟨8,2094597,4096,2092553,800613,798609⟩,⟨2057741,36864,1308464,786432,797829,398475⟩,⟨2094601,4,1963812,131072,670635,662385⟩,⟨8,2094597,4096,2090758,800613,800625⟩,⟨513,2094092,1088,2093728,699729,786255⟩,⟨9,2094596,4160,2090632,800571,798567⟩,⟨2078220,16385,2077872,16896,570081,780459⟩,⟨2094604,1,2093736,1024,786255,663405⟩,⟨2093581,1024,2078370,16384,467217,800625⟩,⟨2094604,1,2090636,4096,798567,797505⟩,⟨8,2094597,4096,2090634,800613,798567⟩,⟨2094601,4,2094601,128,800667,800661⟩,⟨8,2094597,128,2094595,798603,800373⟩,⟨12,2094593,48,2094593,537243,800667⟩,⟨2094601,4,2093609,1024,786255,664833⟩,⟨8192,2086413,16384,2078246,699825,670971⟩,⟨8,2094597,32,2094597,671013,800667⟩,⟨2090509,4096,2061838,32768,800289,800373⟩,⟨0,2094605,0,2094605,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_26 : row 2094605 dense certificates_26 = true := by decide

private def certificates_27 : List SplitCert := [⟨2094592,7,1031040,1065984,533799,522843⟩,⟨3,2094596,17408,2079520,662787,664839⟩,⟨6,2094593,34816,2062084,793803,800289⟩,⟨6,2094593,4352,2092545,797871,798609⟩,⟨2057734,36865,1308208,788480,793461,129579⟩,⟨513,2094086,525312,1571368,663405,645729⟩,⟨514,2094085,9216,2087457,578895,782139⟩,⟨2094598,1,1048076,1048576,528123,526209⟩,⟨2,2094597,4096,2092553,797673,798609⟩,⟨2057735,36864,1308464,786432,791067,398475⟩,⟨262145,1832454,263168,1831716,456915,763029⟩,⟨2,2094597,4096,2090758,797673,800625⟩,⟨513,2094086,1536,2093280,579339,800661⟩,⟨6,2094593,36864,2057928,793461,793485⟩,⟨3,2094596,1536,2093232,526149,800661⟩,⟨3,2094596,1536,2093224,526149,786255⟩,⟨2060807,33792,1816226,278528,457809,769755⟩,⟨262145,1832454,1048704,1046028,584151,528123⟩,⟨2,2094597,4096,2090634,797673,798567⟩,⟨1,2094598,4096,2090633,797505,798567⟩,⟨2,2094597,128,2094595,800367,800373⟩,⟨6,2094593,48,2094593,528129,800667⟩,⟨262656,1831943,525312,1569321,699825,645729⟩,⟨1,2094598,32,2094598,663453,800667⟩,⟨2,2094597,32,2094597,663663,800667⟩,⟨1,2094598,8,2094598,797895,800667⟩,⟨262144,1832455,1048576,1046029,584577,528123⟩,⟨0,2094599,0,2094599,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_27 : row 2094599 dense certificates_27 = true := by decide

private def certificates_28 : List SplitCert := [⟨36,2094272,98304,1998720,695313,800289⟩,⟨4,2094304,262144,1834784,762885,763035⟩,⟨2093280,1028,1048068,1048832,427287,762525⟩,⟨131104,1963204,786432,1310465,527931,466263⟩,⟨64,2094244,8192,2088496,780927,782145⟩,⟨1024,2093284,524288,1572392,797895,645723⟩,⟨2094212,96,1572384,524289,645729,797871⟩,⟨2093280,1028,1048068,1048584,427287,762573⟩,⟨1028,2093280,1048577,1048072,780801,528129⟩,⟨262144,1832164,262144,1832752,800667,763035⟩,⟨132,2094176,768,2094116,761499,800367⟩,⟨1946852,147456,521990,1572864,447363,763035⟩,⟨4,2094304,512,2094304,782139,800667⟩,⟨2094276,32,1963720,131072,695331,800271⟩,⟨2086116,8192,1570480,524288,614523,697179⟩,⟨2086116,8192,2029224,65536,752955,800373⟩,⟨2094180,128,2094242,512,800373,782145⟩,⟨2069732,24576,2057868,36864,731649,402885⟩,⟨540672,1553636,1114112,980618,670719,344799⟩,⟨1024,2093284,8192,2086537,699783,798555⟩,⟨655360,1438948,1114112,980611,671013,343917⟩,⟨12288,2082020,266240,1828401,795963,724635⟩,⟨2086116,8192,2029097,65536,752937,800373⟩,⟨2086116,8192,2061862,32768,779661,785967⟩,⟨2086116,8192,2090533,4096,782049,786261⟩,⟨2077924,16384,2061838,32768,779661,584283⟩,⟨2077924,16384,2090509,4096,782049,584577⟩,⟨1946852,147456,1308167,786432,466533,528129⟩,⟨2094308,0,2094308,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_28 : row 2094308 dense certificates_28 = true := by decide

private def certificates_29 : List SplitCert := [⟨33,2094272,98304,1998720,694263,800289⟩,⟨2094304,1,1834784,262144,763035,761499⟩,⟨4128,2090177,40960,2055940,699183,777357⟩,⟨2094273,32,1048321,1048576,528129,781065⟩,⟨65,2094240,8208,2088480,780801,782145⟩,⟨65,2094240,262152,1834528,761733,763035⟩,⟨2094177,128,1834529,262144,762741,762909⟩,⟨1963105,131200,1310220,786432,466263,762573⟩,⟨2093281,1024,1048073,1048576,528129,781095⟩,⟨36864,2057441,262656,1832240,769755,776685⟩,⟨262144,1832161,262144,1832740,800667,743841⟩,⟨2093153,1152,1898246,196608,583887,779709⟩,⟨2094304,1,1832672,262144,793485,761499⟩,⟨2094273,32,1570504,524288,692643,797871⟩,⟨65,2094240,528,2094240,781095,800667⟩,⟨4096,2090209,262144,1832616,769209,793485⟩,⟨64,2094241,8192,2086562,780927,798567⟩,⟨4128,2090177,65544,2029188,699387,796173⟩,⟨524288,1570017,1048576,1046154,786261,525735⟩,⟨2027745,66560,1963145,131584,517545,799995⟩,⟨2093153,1152,2074243,20480,697713,798567⟩,⟨192,2094113,528,2094113,780705,800667⟩,⟨49280,2045025,528896,1565737,654507,798015⟩,⟨1832161,262144,1832486,262144,774285,800667⟩,⟨64,2094241,512,2094117,781263,800661⟩,⟨524288,1570017,262144,1832462,699825,774285⟩,⟨2027745,66560,2060813,33792,637491,786261⟩,⟨2093281,1024,2093575,1024,699819,800667⟩,⟨1,2094304,4,2094304,800289,800667⟩,⟨0,2094305,0,2094305,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_29 : row 2094305 dense certificates_29 = true := by decide

private def certificates_30 : List SplitCert := [⟨20,2094272,98304,1998720,796155,800289⟩,⟨2094276,16,1048352,1048576,528129,579381⟩,⟨4,2094288,262144,1834756,762885,763035⟩,⟨2086096,8196,1957633,139264,501627,575703⟩,⟨2094212,80,1571888,524800,645723,458847⟩,⟨1024,2093268,524288,1572392,797895,444039⟩,⟨2094212,80,1572384,524289,645729,697029⟩,⟨128,2094164,65536,2031116,779709,779205⟩,⟨1028,2093264,1048577,1048072,780801,427287⟩,⟨1832132,262160,1046288,1048608,527835,584577⟩,⟨262144,1832148,524288,1570596,699825,645729⟩,⟨2020564,73728,915206,1179648,533799,578109⟩,⟨4,2094288,1024,2093792,664833,699825⟩,⟨2094276,16,1963720,131072,695331,699429⟩,⟨2094224,68,2078368,16400,697725,525723⟩,⟨2090196,4096,1963688,131072,662487,670719⟩,⟨2086100,8192,1963682,131072,633675,699531⟩,⟨2094228,64,2078348,16384,654507,663327⟩,⟨2086100,8192,1963658,131072,637707,699531⟩,⟨1024,2093268,8192,2086537,699783,697713⟩,⟨65536,2028756,65536,2029187,800667,752073⟩,⟨783572,1310720,1045041,1049600,479823,693021⟩,⟨4096,2090196,16384,2078249,671013,798555⟩,⟨16384,2077908,16384,2078246,800667,448743⟩,⟨2086100,8192,2078245,16384,782049,699825⟩,⟨2086100,8192,1963534,131072,577977,699531⟩,⟨16384,2077908,8192,2086413,699825,467217⟩,⟨16512,2077780,8193,2086406,699135,465207⟩,⟨1024,2093268,1024,2093284,800667,699825⟩,⟨1963220,131072,1963233,131072,694449,800667⟩,⟨2094292,0,2094292,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_30 : row 2094292 dense certificates_30 = true := by decide

private def certificates_31 : List SplitCert := [⟨17,2094272,98304,1998720,795105,800289⟩,⟨2028737,65552,917280,1179648,533505,578007⟩,⟨1,2094288,262144,1834756,761499,763035⟩,⟨2094273,16,1048321,1048576,528129,579381⟩,⟨20480,2073809,1056768,1039920,779205,577353⟩,⟨1025,2093264,525312,1571368,562563,444039⟩,⟨2093137,1152,1571361,525312,443451,562317⟩,⟨8256,2086033,98304,1998348,795249,785883⟩,⟨2093265,1024,1048073,1048576,427287,781095⟩,⟨147456,1946833,1310720,784176,645729,464163⟩,⟨1832129,262160,1046276,1048608,508935,584577⟩,⟨1832145,262144,1046278,1048576,525735,584577⟩,⟨1,2094288,1024,2093792,663405,699825⟩,⟨2094273,16,1570504,524288,692643,697029⟩,⟨540672,1553617,1114112,980656,670719,344799⟩,⟨2061521,32768,1570472,524288,692349,654549⟩,⟨2094161,128,2078370,16384,696843,664797⟩,⟨65,2094224,640,2094092,778179,584571⟩,⟨2094145,144,2078338,16392,696843,697713⟩,⟨8192,2086097,262144,1832585,798021,735861⟩,⟨8192,2086097,65536,2029187,800373,750981⟩,⟨4224,2090065,278528,1816113,386001,792507⟩,⟨525312,1568977,525312,1569321,800667,444039⟩,⟨524288,1570001,1048576,1046054,786261,572601⟩,⟨2094161,128,2093605,1024,800367,664839⟩,⟨1832145,262144,1046030,1048576,572601,584577⟩,⟨2094161,128,2093581,1024,569871,664839⟩,⟨2093265,1024,2093575,1024,800661,800667⟩,⟨1963217,131072,1963236,131072,694449,800667⟩,⟨2093265,1024,2093281,1024,699825,800667⟩,⟨8192,2086097,65536,2028756,800373,796173⟩,⟨0,2094289,0,2094289,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_31 : row 2094289 dense certificates_31 = true := by decide

private def certificates_32 : List SplitCert := [⟨6,2094272,98304,1998720,743823,800289⟩,⟨2094274,4,1048352,1048576,527835,527931⟩,⟨1963202,131076,524036,1572864,329469,645579⟩,⟨2020546,73732,915201,1181696,533799,575115⟩,⟨1024,2093254,1048576,1048112,781095,528129⟩,⟨64,2094214,524288,1572392,644133,645729⟩,⟨2093250,1028,1048096,1048577,527835,780801⟩,⟨68,2094210,65544,2031108,743823,779793⟩,⟨1995974,98304,1949193,147456,644049,645729⟩,⟨1832134,262144,1046320,1048576,528129,584577⟩,⟨1832130,262148,1046304,1048580,527835,584577⟩,⟨36864,2057414,262400,1832454,767697,793485⟩,⟨6,2094272,1056,2093760,663039,699825⟩,⟨2094274,4,1963720,131072,694449,662385⟩,⟨1045702,1048576,1046192,1048576,398475,800667⟩,⟨2028742,65536,1570472,524288,613935,697767⟩,⟨1045698,1048580,1046176,1048578,398181,800373⟩,⟨2028678,65600,1562252,532480,383427,457821⟩,⟨2028740,65538,1570440,524290,613935,697767⟩,⟨64,2094214,8192,2086537,780927,798567⟩,⟨4100,2090178,65538,2029185,785967,796173⟩,⟨1831110,263168,1046064,1048577,528129,724257⟩,⟨2024646,69632,1701417,393216,724335,349377⟩,⟨532480,1561798,1052672,1041958,786261,360081⟩,⟨532480,1561798,1052672,1041957,786261,357681⟩,⟨2094272,6,2093070,1536,584571,528123⟩,⟨1995974,98304,1962509,132096,576507,643335⟩,⟨1946822,147456,1308167,786432,231627,528129⟩,⟨64,2094214,1024,2093284,663663,800661⟩,⟨6,2094272,33,2094272,664797,800667⟩,⟨64,2094214,1024,2093268,663663,699819⟩,⟨2028742,65536,2061521,32768,778533,786261⟩,⟨0,2094278,0,2094278,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_32 : row 2094278 dense certificates_32 = true := by decide

private def certificates_33 : List SplitCert := [⟨5,2094272,98304,1998720,743655,800289⟩,⟨2094276,1,1048352,1048576,528129,526209⟩,⟨1045697,1048580,1015556,1081344,264033,796155⟩,⟨2094273,4,1048321,1048576,528129,527931⟩,⟨2093252,1025,1047088,1049600,527829,663405⟩,⟨12288,2081989,147456,1949224,645141,644931⟩,⟨64,2094213,16384,2080289,663327,664839⟩,⟨2086021,8256,1555980,540672,397923,663327⟩,⟨128,2094149,262144,1834505,762909,762741⟩,⟨1832132,262145,1570592,524304,645729,464163⟩,⟨262144,1832133,524288,1570596,699825,626535⟩,⟨2094085,192,1898246,196608,584199,508935⟩,⟨5,2094272,1056,2093760,663123,699825⟩,⟨2094276,1,1963720,131072,695331,660663⟩,⟨786432,1307845,1049088,1045680,736239,506535⟩,⟨540672,1553605,1179648,915112,785967,327999⟩,⟨4096,2090181,524288,1570466,653961,643335⟩,⟨4096,2090181,65536,2029196,785967,796173⟩,⟨2028741,65536,1570442,524288,613935,697767⟩,⟨2094209,68,2093697,1032,699825,645723⟩,⟨128,2094149,512,2094211,782145,800373⟩,⟨1044677,1049600,1045041,1049600,398175,800667⟩,⟨540672,1553605,540672,1553961,800667,457935⟩,⟨1815749,278528,1701414,393216,304767,800373⟩,⟨1831109,263168,1046049,1048580,528129,757821⟩,⟨1012933,1081344,1504782,589824,288009,786261⟩,⟨1815749,278528,2045453,49152,760461,782145⟩,⟨2077765,16512,1963015,131584,331143,779793⟩,⟨2094276,1,2094276,32,800667,663453⟩,⟨2077893,16384,1963233,131072,331149,800373⟩,⟨262144,1832133,262144,1832148,800667,776685⟩,⟨2094273,4,2094273,16,800667,782145⟩,⟨2094276,1,2094274,4,800373,800289⟩,⟨2094277,0,2094277,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_33 : row 2094277 dense certificates_33 = true := by decide

private def certificates_34 : List SplitCert := [⟨37,2094208,98432,1998592,695271,800289⟩,⟨5,2094240,12288,2084640,760461,800625⟩,⟨20480,2073765,36864,2060036,460509,762861⟩,⟨20480,2073765,36864,2060033,460509,734043⟩,⟨1,2094244,8192,2088496,780705,782145⟩,⟨5,2094240,262152,1834528,762885,763035⟩,⟨4,2094241,8192,2088481,782091,782145⟩,⟨2076837,17408,1310220,786432,349227,526491⟩,⟨786432,1307813,73728,2022921,400827,791373⟩,⟨2086052,8193,1959728,135168,616875,691665⟩,⟨5,2094240,768,2094116,762861,800661⟩,⟨2076833,17412,1897990,196864,349587,388263⟩,⟨5,2094240,576,2094240,782055,800667⟩,⟨2093093,1152,1537736,557056,692325,795837⟩,⟨2086052,8193,2078256,16512,650433,698811⟩,⟨2094244,1,2086568,8192,798567,780705⟩,⟨4,2094241,8192,2086562,782091,798567⟩,⟨20480,2073765,32772,2061960,573315,779661⟩,⟨16384,2077861,32768,2061962,584283,779661⟩,⟨783525,1310720,1962633,132096,596913,458115⟩,⟨1815717,278528,2090499,4224,743655,525609⟩,⟨1832101,262144,1570353,524288,645729,699825⟩,⟨2086052,8193,2029096,65537,752955,800373⟩,⟨2085925,8320,2029092,65538,752937,800367⟩,⟨4,2094241,512,2094117,782139,800661⟩,⟨1044645,1049600,1439246,655360,297051,785883⟩,⟨16385,2077860,4097,2090508,584577,782055⟩,⟨1815717,278528,2061829,32770,760461,506451⟩,⟨2094244,1,2094244,64,800667,800577⟩,⟨2094117,128,2094177,128,800367,800667⟩,⟨1044645,1049600,1037524,1056768,502941,699783⟩,⟨532480,1561765,4224,2090065,527961,626349⟩,⟨1963172,131073,2027718,66560,347025,778305⟩,⟨32,2094213,64,2094213,349665,800667⟩,⟨0,2094245,0,2094245,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_34 : row 2094245 dense certificates_34 = true := by decide

private def certificates_35 : List SplitCert := [⟨35,2094208,98432,1998592,694095,800289⟩,⟨3,2094240,12288,2084640,758991,800625⟩,⟨2093091,1152,1900292,196608,583887,779709⟩,⟨33,2094210,12288,2084609,696663,800625⟩,⟨3,2094240,8208,2088480,780771,782145⟩,⟨2094242,1,1834536,262144,763035,761499⟩,⟨2,2094241,8192,2088481,780915,782145⟩,⟨1963043,131200,1310220,786432,466239,762573⟩,⟨32,2094211,262144,1834505,697029,763035⟩,⟨131,2094112,784,2094112,761349,800667⟩,⟨2028706,65537,2025252,69632,733581,793389⟩,⟨2027683,66560,1955590,139264,500733,800289⟩,⟨3,2094240,576,2094240,780585,800667⟩,⟨33,2094210,12288,2082504,696663,797685⟩,⟨3,2094240,528,2094240,781065,800667⟩,⟨3,2094240,12288,2082472,758991,798555⟩,⟨2,2094241,8192,2086562,780915,798567⟩,⟨528384,1565859,327680,1767052,584283,774261⟩,⟨1045539,1048704,1955466,139264,500733,767697⟩,⟨262176,1832067,262272,1832457,643227,763035⟩,⟨32,2094211,512,2094211,699819,800667⟩,⟨1995939,98304,1439281,655360,606405,664839⟩,⟨1832099,262144,1832489,262144,763035,800667⟩,⟨2028579,65664,1996326,98304,785589,795837⟩,⟨2,2094241,512,2094117,781257,800661⟩,⟨1963043,131200,1897998,196608,583905,779037⟩,⟨147456,1946787,786432,1308173,528129,466557⟩,⟨2027683,66560,1963525,131074,632787,751731⟩,⟨2094242,1,2094180,128,800373,800241⟩,⟨2,2094241,64,2094241,800661,800667⟩,⟨524320,1569923,1114112,980180,670617,574707⟩,⟨524320,1569923,1056768,1037521,670959,460047⟩,⟨5248,2088995,12292,2081986,697677,769743⟩,⟨32,2094211,128,2094149,467265,800373⟩,⟨2,2094241,4,2094241,800373,800667⟩,⟨2094243,0,2094243,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_35 : row 2094243 dense certificates_35 = true := by decide

private def certificates_36 : List SplitCert := [⟨21,2094208,98432,1998592,796113,800289⟩,⟨2094100,129,1900320,196608,785865,508695⟩,⟨2069653,24576,917252,1179648,327951,649257⟩,⟨2093077,1152,1047297,1049600,426987,663159⟩,⟨263169,1831060,81936,2014752,460047,563991⟩,⟨2094228,1,1965608,131072,662487,660663⟩,⟨16,2094213,16384,2080289,699771,664839⟩,⟨2076821,17408,1555980,540672,297051,797685⟩,⟨2094101,128,1965577,131072,561639,662403⟩,⟨4097,2090132,9216,2085680,535509,580461⟩,⟨262160,1832069,557056,1537828,670617,626535⟩,⟨2077717,16512,1963270,131584,318699,779793⟩,⟨2069653,24576,1439456,655360,268257,534009⟩,⟨2093077,1152,1537736,557056,793167,795837⟩,⟨2077844,16385,2077872,16896,448749,780459⟩,⟨2094228,1,2078376,16384,697725,663063⟩,⟨2077845,16384,1963682,131072,577977,800373⟩,⟨2094228,1,2078348,16384,654507,663063⟩,⟨2077845,16384,1963658,131072,779649,800373⟩,⟨2094101,128,2093705,1024,570165,664839⟩,⟨1048580,1045649,81920,2012803,750879,503685⟩,⟨4112,2090117,8224,2086417,584577,782145⟩,⟨4096,2090133,16384,2078249,671013,664839⟩,⟨266240,1827989,528384,1566246,699825,643335⟩,⟨2077845,16384,2078245,16384,448743,800667⟩,⟨2077845,16384,1963534,131072,335163,800373⟩,⟨2094101,128,2093581,1024,671013,664839⟩,⟨1561749,532480,1570307,524292,340287,767649⟩,⟨73728,2020501,540672,1553636,697767,385905⟩,⟨1569925,524304,1045601,1048704,312039,769791⟩,⟨2077845,16384,2086100,8192,535095,699825⟩,⟨2094101,128,2094161,128,699525,800667⟩,⟨65537,2028692,4224,2090054,785835,769209⟩,⟨16,2094213,64,2094213,753033,800667⟩,⟨16,2094213,32,2094213,699825,800667⟩,⟨1045653,1048576,1045667,1048576,398475,800667⟩,⟨0,2094229,0,2094229,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_36 : row 2094229 dense certificates_36 = true := by decide

private def certificates_37 : List SplitCert := [⟨19,2094208,98432,1998592,794937,800289⟩,⟨2094098,129,1900320,196608,785571,508695⟩,⟨3,2094224,262400,1834500,761373,763035⟩,⟨17,2094210,12288,2084609,797505,800625⟩,⟨2028562,65665,1309232,787456,653181,376647⟩,⟨4098,2090129,528384,1568296,653613,694995⟩,⟨144,2094083,9216,2087457,580371,781257⟩,⟨1,2094226,65536,2031116,778305,779793⟩,⟨16,2094211,262144,1834505,797871,763035⟩,⟨2061330,32897,1881904,212992,558033,494289⟩,⟨2061458,32769,2012964,81920,776799,502533⟩,⟨2060435,33792,1955590,139264,659199,785883⟩,⟨3,2094224,1088,2093728,662985,699825⟩,⟨2093075,1152,1537736,557056,793461,795837⟩,⟨1536147,558080,1177264,917504,203037,750897⟩,⟨266240,1827987,1310720,784040,466683,757755⟩,⟨2094099,128,2078370,16384,797673,664797⟩,⟨1565843,528384,521868,1572864,640107,653961⟩,⟨1,2094226,512,2094218,781047,786261⟩,⟨2094099,128,2093705,1024,569871,664839⟩,⟨16,2094211,512,2094211,800661,800667⟩,⟨4224,2090003,278528,1816113,386001,691653⟩,⟨36864,2057363,528384,1566249,650433,694995⟩,⟨1565843,528384,1439270,655360,323991,569877⟩,⟨2061459,32768,1963557,131072,795273,671013⟩,⟨266240,1827987,266240,1828366,800667,760641⟩,⟨2061459,32768,1963533,131072,560757,671013⟩,⟨1963155,131072,1963527,131072,330261,800667⟩,⟨266240,1827987,540672,1553636,671013,439245⟩,⟨1963153,131074,2027745,66560,347025,778515⟩,⟨1,2094226,128,2094164,800241,800373⟩,⟨2094099,128,2094161,128,699819,800667⟩,⟨1930387,163840,1897670,196608,516531,786261⟩,⟨16,2094211,128,2094149,769791,800373⟩,⟨2061458,32769,2085029,9216,465999,535803⟩,⟨16,2094211,32,2094211,699825,800667⟩,⟨2094099,128,2094101,128,800373,800667⟩,⟨2094227,0,2094227,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_37 : row 2094227 dense certificates_37 = true := by decide

private def certificates_38 : List SplitCert := [⟨7,2094208,98432,1998592,741429,800289⟩,⟨2094212,3,1047840,1049088,528129,526125⟩,⟨2094209,6,1900292,196608,584199,508917⟩,⟨5,2094210,12288,2084609,760461,800625⟩,⟨2093190,1025,1047088,1049600,527835,663405⟩,⟨1,2094214,524288,1572392,643857,645729⟩,⟨2,2094213,16384,2080289,663315,664839⟩,⟨2086021,8194,1555980,540672,397923,663315⟩,⟨4,2094211,262144,1834505,762885,763035⟩,⟨262145,1832070,263168,1831728,456915,763029⟩,⟨1831047,263168,1013540,1081344,508917,781095⟩,⟨2094083,132,1898246,196608,583905,507687⟩,⟨129,2094086,1536,2093280,527889,800661⟩,⟨2093190,1025,1898184,196608,796155,778293⟩,⟨786432,1307783,1114112,980656,769797,506535⟩,⟨294912,1799303,1179648,915112,570171,506241⟩,⟨294912,1799303,1310720,784034,467271,774261⟩,⟨1037447,1056768,521868,1572864,598989,697179⟩,⟨2,2094213,8192,2086538,780915,798567⟩,⟨1,2094214,8192,2086537,780705,798567⟩,⟨4,2094211,512,2094211,782139,800667⟩,⟨1044615,1049600,1045041,1049600,398181,800667⟩,⟨1832071,262144,1046057,1048576,528123,584577⟩,⟨1037447,1056768,1439270,655360,268257,584283⟩,⟨2086023,8192,1963557,131072,633675,699531⟩,⟨36864,2057351,266240,1828366,767739,793485⟩,⟨2086023,8192,1963533,131072,637707,699531⟩,⟨2094087,128,2093575,1024,699825,664839⟩,⟨1,2094214,1024,2093284,663405,800661⟩,⟨2094087,128,2093281,1024,800661,664839⟩,⟨1,2094214,1024,2093268,663405,699819⟩,⟨2094087,128,2093265,1024,699819,664839⟩,⟨1,2094214,64,2094214,800577,800667⟩,⟨4,2094211,128,2094149,800661,800373⟩,⟨2,2094213,32,2094213,663663,800667⟩,⟨4,2094211,32,2094211,664839,800667⟩,⟨32768,2061447,65536,2028693,786261,779205⟩,⟨4,2094211,16,2094211,782145,800667⟩,⟨2094215,0,2094215,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_38 : row 2094215 dense certificates_38 = true := by decide

private def certificates_39 : List SplitCert := [⟨7,2093248,229376,1867648,254439,800289⟩,⟨1044550,1048705,1013536,1083392,263721,793725⟩,⟨1044487,1048768,1013508,1083392,264015,793821⟩,⟨4102,2089153,786944,1309953,391269,400827⟩,⟨1,2093254,1048576,1048112,526209,528129⟩,⟨12290,2080965,671744,1424936,663315,527577⟩,⟨2,2093253,1048576,1048097,526461,528129⟩,⟨36865,2056390,57344,2039308,124785,793863⟩,⟨2093125,130,1571849,524800,645141,388893⟩,⟨1044678,1048577,1013552,1081344,264033,795105⟩,⟨262146,1831109,589824,1505060,346335,626535⟩,⟨1962053,131202,1894150,200704,231399,723963⟩,⟨262147,1831108,1048768,1046048,583605,528129⟩,⟨2093063,192,1308360,786432,793461,391293⟩,⟨1044678,1048577,1042096,1052672,496923,797505⟩,⟨1962182,131073,1562280,532480,210567,760125⟩,⟨1044551,1048704,1042082,1052672,496617,798567⟩,⟨1962055,131200,1308300,786432,231333,762573⟩,⟨1962119,131136,1562250,532480,210555,760347⟩,⟨2093126,129,2070153,24576,797685,525495⟩,⟨1962053,131202,2037379,57344,467217,723621⟩,⟨1044679,1048576,1046065,1048576,398475,800667⟩,⟨262146,1831109,524800,1569833,464325,645723⟩,⟨913479,1179776,1435174,659456,165945,769755⟩,⟨1044551,1048704,1046049,1048580,398175,800661⟩,⟨36864,2056391,786432,1308174,398475,793485⟩,⟨4098,2089157,196608,1897997,519111,796155⟩,⟨2093063,192,2093063,1536,800667,528129⟩,⟨1962182,131073,1963172,131136,330267,800577⟩,⟨36864,2056391,1572864,521441,402885,723867⟩,⟨913607,1179648,521428,1572864,80109,798609⟩,⟨262150,1831105,263184,1831105,457581,800667⟩,⟨2093254,1,2093254,1024,800667,663405⟩,⟨2,2093253,1024,2093253,663657,800667⟩,⟨4096,2089159,131072,1963173,670719,662487⟩,⟨4102,2089153,17536,2076707,661599,664833⟩,⟨1962119,131136,1963141,131088,330261,779199⟩,⟨2093125,130,2093187,1040,800373,528129⟩,⟨2,2093253,1024,2093191,663657,800661⟩,⟨2093255,0,2093255,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_39 : row 2093255 dense certificates_39 = true := by decide

private def certificates_40 : List SplitCert := [⟨1066,2089536,100608,1996416,583551,699447⟩,⟨2090592,10,2023200,73728,785631,780771⟩,⟨34,2090568,36864,2060036,466239,798021⟩,⟨34,2090568,36864,2060033,466239,793863⟩,⟨2057770,32832,1570352,526336,696735,620991⟩,⟨2025002,65600,2027048,69632,785619,793569⟩,⟨1566306,524296,1539617,557056,689553,800271⟩,⟨1566306,524296,1555980,540672,441651,570117⟩,⟨24576,2066026,266240,1830409,637497,769035⟩,⟨66048,2024554,262656,1832240,798609,766509⟩,⟨2057826,32776,2086180,8704,778449,785961⟩,⟨540674,1549928,266752,1828102,692715,460383⟩,⟨576,2090026,8704,2086112,750225,782139⟩,⟨1893994,196608,1439432,655360,631557,535185⟩,⟨2057834,32768,1570480,524288,694047,654549⟩,⟨2057834,32768,2029224,65536,780585,786261⟩,⟨1024,2089578,524288,1570466,797895,696735⟩,⟨1024,2089578,65536,2029196,699447,785961⟩,⟨24576,2066026,266240,1828490,637497,768693⟩,⟨2090570,32,2061961,32768,793569,584181⟩,⟨2090570,32,2061955,32768,796173,584181⟩,⟨2090594,8,1963569,131072,691701,670617⟩,⟨2057834,32768,2029097,65536,774411,786261⟩,⟨2057834,32768,2061862,32768,797601,800667⟩,⟨2057834,32768,2090533,4096,793191,800373⟩,⟨81920,2008682,40960,2053646,671013,785487⟩,⟨1566314,524288,1963533,131072,656811,798609⟩,⟨1500778,589824,2060807,33792,622527,776811⟩,⟨2057834,32768,2086116,8192,758949,785967⟩,⟨2025066,65536,2028769,65536,742143,800667⟩,⟨1024,2089578,32768,2061524,584199,796251⟩,⟨1500778,589824,1963153,131136,691701,747327⟩,⟨1048640,1041962,532480,1561798,780927,401511⟩,⟨1024,2089578,4096,2090181,584535,769743⟩,⟨2090594,8,2086053,8192,758949,786207⟩,⟨8192,2082410,4096,2090147,786261,798519⟩,⟨544,2090058,65537,2028692,620931,785967⟩,⟨1566314,524288,2061459,32768,692643,580461⟩,⟨1566314,524288,2086023,8192,756891,695415⟩,⟨17408,2073194,4098,2089157,349371,769743⟩,⟨2090602,0,2090602,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_40 : row 2090602 dense certificates_40 = true := by decide

private def certificates_41 : List SplitCert := [⟨8206,2082368,100608,1996416,735591,800373⟩,⟨2089486,1088,786208,1310720,579381,761691⟩,⟨2089486,1088,524036,1572864,299391,644049⟩,⟨6,2090568,36864,2060033,793461,793863⟩,⟨2090508,66,1310256,786432,797871,389205⟩,⟨1566278,524296,917032,1179648,304851,670617⟩,⟨196608,1893966,1064960,1031713,633675,535683⟩,⟨2090508,66,2072076,24576,537237,523563⟩,⟨2057798,32776,2061833,34816,797685,798555⟩,⟨1565254,525320,907056,1187840,194103,785493⟩,⟨1040974,1049600,522020,1572864,299391,797895⟩,⟨2057798,32776,1962758,132096,659043,671007⟩,⟨33344,2057230,74752,2020064,535899,786255⟩,⟨9728,2080846,794624,1300168,797601,451929⟩,⟨2057798,32776,1308336,786432,790773,398277⟩,⟨66048,2024526,1179648,915112,578025,517539⟩,⟨66048,2024526,1310720,784034,443919,780771⟩,⟨2090566,8,2061964,32768,796257,800271⟩,⟨2,2090572,32768,2061962,795273,800373⟩,⟨2090566,8,2061961,32768,797685,800271⟩,⟨2090566,8,2061955,32768,800289,800271⟩,⟨6,2090568,24576,2070065,525723,800613⟩,⟨66048,2024526,540672,1553961,697725,653625⟩,⟨2056782,33792,1701414,393216,345999,752955⟩,⟨2090502,72,2090501,4128,800625,653625⟩,⟨2090510,64,2061838,32768,800373,795291⟩,⟨32768,2057806,32768,2061837,800667,797685⟩,⟨32768,2057806,4096,2090503,800373,795249⟩,⟨2090510,64,2077924,16384,769743,663327⟩,⟨2089550,1024,1963233,131072,349569,800289⟩,⟨2089550,1024,1963220,131072,569871,800289⟩,⟨1048640,1041934,278528,1815761,747327,620589⟩,⟨516,2090058,4224,2090054,786171,798609⟩,⟨2089550,1024,2077893,16384,769743,800625⟩,⟨2,2090572,16384,2077861,663315,769743⟩,⟨2074190,16384,1963171,131072,349569,800373⟩,⟨65536,2025038,65536,2028693,800667,780927⟩,⟨2074190,16384,2028691,65536,584199,699531⟩,⟨65536,2025038,32768,2061447,786261,797601⟩,⟨1435214,655360,1896647,196608,742143,436401⟩,⟨2090566,8,2090570,32,798609,671013⟩,⟨0,2090574,0,2090574,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_41 : row 2090574 dense certificates_41 = true := by decide

private def certificates_42 : List SplitCert := [⟨1545,2088994,100608,1996416,626343,800271⟩,⟨2065963,24576,917280,1179648,560475,649257⟩,⟨1025,2089514,266240,1830660,696663,769203⟩,⟨2065963,24576,917249,1179648,517287,649257⟩,⟨2057769,32770,1570352,526336,696651,620979⟩,⟨33792,2056747,526336,1570344,797895,696735⟩,⟨9,2090530,6144,2090529,799899,800625⟩,⟨66560,2023979,40960,2055692,670971,785571⟩,⟨2090505,34,2061833,34816,800373,583887⟩,⟨32768,2057771,262144,1832752,769797,797241⟩,⟨131072,1959467,524288,1570596,798609,696399⟩,⟨2090499,40,1947398,147456,670383,443211⟩,⟨1893931,196608,1569504,525312,653277,501627⟩,⟨1893931,196608,1569480,525312,648573,501627⟩,⟨2090537,2,1570480,524288,696651,644109⟩,⟨2090537,2,2029224,65536,785835,778515⟩,⟨512,2090027,262144,1832610,797895,768861⟩,⟨2090505,34,2057868,36864,797601,466239⟩,⟨524296,1566243,73728,2021002,467217,774075⟩,⟨2074155,16384,1963657,131072,670587,800373⟩,⟨1049600,1040939,1114112,980611,699447,503085⟩,⟨2090531,8,1570353,524288,691653,653811⟩,⟨2090537,2,2029097,65536,785961,778515⟩,⟨2090537,2,2061862,32768,796173,795273⟩,⟨2090537,2,2090533,4096,798609,797673⟩,⟨524296,1566243,73728,2020878,467217,575715⟩,⟨32,2090507,32768,2061837,584181,800373⟩,⟨32,2090507,4096,2090503,584523,798609⟩,⟨2090537,2,2086116,8192,767643,780915⟩,⟨2025003,65536,1832161,262144,758991,798609⟩,⟨131072,1959467,262144,1832148,697767,768525⟩,⟨2074155,16384,2061521,32768,796125,584283⟩,⟨2074155,16384,2028742,65536,750837,699531⟩,⟨131072,1959467,262144,1832133,697767,758991⟩,⟨2090531,8,1832101,262144,758991,769059⟩,⟨1828395,262144,1832099,262144,742185,800667⟩,⟨524296,1566243,262160,1832069,584577,756933⟩,⟨2082315,8224,1963153,131074,670587,752895⟩,⟨1566251,524288,1832071,262144,756933,699825⟩,⟨1048584,1041955,278528,1814727,752595,389241⟩,⟨2090537,2,2057834,32768,795249,795273⟩,⟨32,2090507,32768,2057806,584181,795291⟩,⟨0,2090539,0,2090539,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_42 : row 2090539 dense certificates_42 = true := by decide

private def certificates_43 : List SplitCert := [⟨2064909,25602,384896,1712128,615729,658185⟩,⟨2074125,16386,786208,1310720,579339,761709⟩,⟨2074125,16386,524036,1572864,299139,644109⟩,⟨1536,2088975,786432,1310465,797895,402879⟩,⟨2090508,3,1310256,786432,797871,389295⟩,⟨33284,2057227,788480,1308200,183867,797577⟩,⟨1435149,655362,1498657,598016,226419,613239⟩,⟨2090508,3,2072076,24576,537237,523749⟩,⟨2090499,12,2059785,36864,798021,797871⟩,⟨32772,2057739,786432,1308464,402393,797241⟩,⟨1304079,786432,522020,1572864,656613,671013⟩,⟨2090499,12,1947398,147456,670383,663417⟩,⟨33281,2057230,74752,2020064,535803,786255⟩,⟨33281,2057230,74752,2020040,535803,584571⟩,⟨66048,2024463,1114112,980656,561561,766659⟩,⟨33284,2057227,786560,1308200,301509,797577⟩,⟨2074119,16392,1816226,278528,457935,768765⟩,⟨2090501,10,2057868,36864,793485,797577⟩,⟨2090499,12,2057866,36864,797685,797871⟩,⟨2073615,16896,1562249,532480,231627,797685⟩,⟨2090501,10,2057859,36864,797685,797577⟩,⟨2090499,12,1308209,786432,792495,402735⟩,⟨33284,2057227,786433,1308200,385635,797577⟩,⟨2074125,16386,1962534,132096,569793,447567⟩,⟨197120,1893391,1576960,517669,344799,714537⟩,⟨2090509,2,2061838,32768,800289,795273⟩,⟨4,2090507,32768,2061837,796155,800373⟩,⟨2090503,8,2061831,32768,800373,800271⟩,⟨2090509,2,2077924,16384,769701,663315⟩,⟨2074119,16392,2027745,66560,584151,785865⟩,⟨2073615,16896,2027732,66560,637689,800289⟩,⟨2074127,16384,1963217,131072,569745,800373⟩,⟨2074127,16384,1963206,131072,752895,800373⟩,⟨1304079,786432,1946821,147456,656811,402885⟩,⟨1435149,655362,1012773,1081472,111207,396807⟩,⟨1566219,524292,1701027,393216,338817,748479⟩,⟨514,2089997,8320,2085909,799695,786261⟩,⟨2074119,16392,1963153,131074,561513,796257⟩,⟨2073615,16896,1963142,131073,349569,736227⟩,⟨1041923,1048588,1007815,1085440,389295,797871⟩,⟨2074119,16392,1500778,589824,340407,752055⟩,⟨2090509,2,2090510,64,800625,800661⟩,⟨4,2090507,32,2090507,664839,800667⟩,⟨2090511,0,2090511,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_43 : row 2090511 dense certificates_43 = true := by decide

private def certificates_44 : List SplitCert := [⟨8230,2082112,100608,1996416,620343,785967⟩,⟨6,2090336,266240,1830688,760533,769209⟩,⟨2089254,1088,917252,1179648,513423,660807⟩,⟨2089062,1280,917249,1179648,562575,663453⟩,⟨70,2090272,10256,2086432,776799,786261⟩,⟨66,2090276,12288,2084392,758853,769797⟩,⟨32770,2057572,40960,2055713,735591,800037⟩,⟨16386,2073956,98304,1998348,694383,779661⟩,⟨2065766,24576,1539593,557056,645555,769209⟩,⟨65540,2024802,262656,1832240,782139,766521⟩,⟨2057318,33024,1824548,270336,778419,769755⟩,⟨1533286,557056,915206,1179648,506535,671013⟩,⟨2089254,1088,1439456,655360,636807,559965⟩,⟨2089062,1280,1439432,655360,636807,562611⟩,⟨2057318,33024,1569456,525312,642735,654549⟩,⟨4,2090338,262144,1832616,762885,768873⟩,⟨2,2090340,65536,2029218,778515,785967⟩,⟨1056768,1033574,327680,1767052,569877,716787⟩,⟨24576,2065766,266240,1828490,637497,731649⟩,⟨32,2090310,262144,1832585,697029,768873⟩,⟨32,2090310,65536,2029187,699429,800289⟩,⟨1795430,294912,1569329,525312,642735,670383⟩,⟨1828198,262144,1832489,262144,760629,800667⟩,⟨2,2090340,8192,2086438,780915,782139⟩,⟨32768,2057574,262144,1832485,769797,766179⟩,⟨1533286,557056,914958,1179648,558201,671013⟩,⟨131072,1959270,262144,1832461,697767,766179⟩,⟨2073958,16384,1963527,131072,633543,800373⟩,⟨4,2090338,32768,2061540,796155,796257⟩,⟨4,2090338,4096,2090209,798555,769755⟩,⟨32,2090310,65536,2028756,699429,779793⟩,⟨32,2090310,8192,2086097,699771,767697⟩,⟨1828166,262176,2024646,69632,735567,662385⟩,⟨24576,2065766,32896,2061381,503685,785835⟩,⟨2090084,258,2085925,8320,769701,785289⟩,⟨1828198,262144,1832099,262144,793461,800667⟩,⟨2089254,1088,2069653,24576,465171,780927⟩,⟨131072,1959270,262144,1832083,697767,794907⟩,⟨2073702,16640,2085895,8320,769701,697767⟩,⟨16420,2073922,4102,2089153,349377,769755⟩,⟨4,2090338,512,2090090,782139,800661⟩,⟨655360,1434982,1056768,1033806,670719,576735⟩,⟨1828198,262144,1828395,262144,749379,800667⟩,⟨2073702,16640,2074119,16392,650343,800661⟩,⟨2090342,0,2090342,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_44 : row 2090342 dense certificates_44 = true := by decide

private def certificates_45 : List SplitCert := [⟨291,2090048,100608,1996416,691617,800289⟩,⟨3,2090336,266240,1830688,758979,769209⟩,⟨97,2090242,43008,2053892,691707,800037⟩,⟨1893731,196608,917249,1179648,573975,650433⟩,⟨2016611,73728,1441328,655360,619671,695415⟩,⟨2024802,65537,1832488,264192,768873,793725⟩,⟨1033571,1056768,1441313,655360,603207,584283⟩,⟨1959265,131074,1564172,532480,466263,760335⟩,⟨1088,2089251,270336,1826313,579117,766851⟩,⟨976226,1114113,1431344,663552,632793,574905⟩,⟨311296,1779043,590080,1504804,699195,758949⟩,⟨1697123,393216,1955590,139264,526107,795963⟩,⟨3,2090336,8704,2086112,780435,782145⟩,⟨1893731,196608,1439432,655360,648339,535185⟩,⟨3,2090336,65552,2029216,778419,785967⟩,⟨1,2090338,262144,1832616,761499,768873⟩,⟨1,2090338,262144,1832610,761499,797601⟩,⟨1959265,131074,1570316,524416,662817,796251⟩,⟨1959267,131072,1570442,524288,660465,798609⟩,⟨1008995,1081344,1963145,131584,494937,768873⟩,⟨1697123,393216,2078211,16512,624501,759675⟩,⟨1820003,270336,1439281,655360,644931,699531⟩,⟨2024802,65537,1832488,262145,768873,798609⟩,⟨2024801,65538,1832482,262148,768873,796257⟩,⟨64,2090275,65536,2029093,778533,785967⟩,⟨131136,1959203,81920,2012686,776475,583947⟩,⟨1008995,1081344,2060813,33792,596031,733593⟩,⟨1008995,1081344,2060807,33792,595935,733593⟩,⟨1,2090338,32768,2061540,795105,796257⟩,⟨1,2090338,4096,2090209,797505,769755⟩,⟨33792,2056547,532480,1561812,769083,446895⟩,⟨1008995,1081344,1963153,131136,612579,761733⟩,⟨992611,1097728,1893574,200704,288363,464331⟩,⟨1959267,131072,2028741,65536,758931,699825⟩,⟨256,2090083,32768,2061477,800289,800373⟩,⟨64,2090275,4096,2090147,797685,798609⟩,⟨1024,2089315,65536,2028693,699447,785961⟩,⟨1008995,1081344,1963153,131074,612579,761391⟩,⟨1024,2089315,32768,2061447,584199,796251⟩,⟨1058,2089281,4102,2089153,348663,798609⟩,⟨1,2090338,512,2090090,781047,800661⟩,⟨1024,2089315,65536,2025038,699447,795273⟩,⟨1,2090338,512,2090027,781047,786171⟩,⟨1008995,1081344,2074119,16392,591525,749379⟩,⟨1,2090338,4,2090338,800289,800667⟩,⟨2090339,0,2090339,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_45 : row 2090339 dense certificates_45 = true := by decide

private def certificates_46 : List SplitCert := [⟨282,2090048,100608,1996416,799641,800289⟩,⟨2089050,1280,917280,1179648,315855,663453⟩,⟨10,2090320,266240,1830660,768765,769209⟩,⟨2089050,1280,917249,1179648,661359,663453⟩,⟨65600,2024730,81920,2014768,574791,785619⟩,⟨264,2090066,147456,1949224,670245,663663⟩,⟨2073882,16448,1539617,557056,349203,795291⟩,⟨2073882,16448,1555980,540672,562575,562485⟩,⟨2065754,24576,1539593,557056,349203,769209⟩,⟨65552,2024778,1049088,1045808,563991,536025⟩,⟨66560,2023770,524800,1570084,797601,451593⟩,⟨270338,1819992,266752,1828102,793557,748503⟩,⟨1926490,163840,784096,1310720,225831,767739⟩,⟨1893722,196608,915144,1179648,329031,650433⟩,⟨1893722,196608,1046160,1048608,533331,600069⟩,⟨2,2090328,131072,1963688,660915,670719⟩,⟨8,2090322,524288,1570466,653811,696759⟩,⟨32768,2057562,1048576,1046156,537243,535683⟩,⟨24576,2065754,266240,1828490,637497,451761⟩,⟨2089306,1024,1963657,131072,800271,800289⟩,⟨2065754,24576,2077315,17408,535095,265797⟩,⟨910682,1179648,914993,1179648,198207,800667⟩,⟨2,2090328,16384,2078249,663315,800613⟩,⟨32768,2057562,524288,1570342,654549,696759⟩,⟨2073946,16384,1963557,131072,584151,800373⟩,⟨81920,2008410,40960,2053646,671013,670245⟩,⟨2073946,16384,1963533,131072,785823,800373⟩,⟨2073930,16400,2060807,33792,752907,785865⟩,⟨65536,2024794,524288,1570020,697767,797241⟩,⟨2073930,16400,2027745,66560,520401,800271⟩,⟨8,2090322,32768,2061524,800271,796257⟩,⟨2089306,1024,2061521,32768,349569,584199⟩,⟨2089306,1024,2028742,65536,578103,699447⟩,⟨8,2090322,4096,2090181,800613,769755⟩,⟨264,2090066,528384,1565861,648657,456465⟩,⟨262152,1828178,528384,1565859,699771,790773⟩,⟨2,2090328,4096,2090133,797673,467217⟩,⟨2073946,16384,2061459,32768,349569,584283⟩,⟨2073946,16384,2086023,8192,537153,699825⟩,⟨2089290,1040,1962182,131073,662487,736197⟩,⟨8,2090322,1024,2089578,671007,800661⟩,⟨327680,1762650,66048,2024526,797685,761691⟩,⟨2089306,1024,2074155,16384,584487,800625⟩,⟨2073930,16400,2074119,16392,769701,786261⟩,⟨262144,1828186,1048576,1041766,584577,778419⟩,⟨2073930,16400,1008995,1081344,165945,778515⟩,⟨0,2090330,0,2090330,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_46 : row 2090330 dense certificates_46 = true := by decide

private def certificates_47 : List SplitCert := [⟨2088966,1360,507648,1589376,661359,648411⟩,⟨2089046,1280,917280,1179648,311739,663453⟩,⟨2089238,1088,917252,1179648,311739,660807⟩,⟨2089046,1280,917249,1179648,663417,663453⟩,⟨2057298,33028,1474096,622592,691617,262785⟩,⟨66,2090260,20480,2076200,641211,697725⟩,⟨1828118,262208,1506849,589824,743775,346353⟩,⟨2090260,66,2076172,20480,654549,641211⟩,⟨1565974,524352,1961481,135168,559239,797685⟩,⟨2090004,322,1881904,212992,559209,499725⟩,⟨32772,2057554,524544,1570340,654543,694407⟩,⟨2089300,1026,1963270,131584,662481,778191⟩,⟨2089238,1088,1439456,655360,334281,559965⟩,⟨2089046,1280,1439432,655360,334281,562611⟩,⟨1549398,540928,1177264,917504,321567,749637⟩,⟨1048592,1041734,1572864,521896,697029,400239⟩,⟨2090262,64,1963682,131072,796155,660933⟩,⟨4,2090322,65536,2029196,779691,785967⟩,⟨2090262,64,1963658,131072,561639,660933⟩,⟨16,2090310,262144,1832585,797871,768873⟩,⟨16,2090310,65536,2029187,800271,800289⟩,⟨68,2090258,8224,2086417,525735,800625⟩,⟨2090068,258,1963049,131584,779649,518883⟩,⟨65792,2024534,81920,2012710,584199,780579⟩,⟨2090262,64,2078245,16384,699783,663327⟩,⟨2090262,64,1963534,131072,670719,660933⟩,⟨65536,2024790,262144,1832461,798609,768873⟩,⟨1565974,524352,1570307,524292,323991,800367⟩,⟨1048592,1041734,655360,1438948,584181,612087⟩,⟨1828118,262208,1045601,1048704,776361,584283⟩,⟨2090262,64,2086100,8192,467217,780927⟩,⟨16,2090310,8192,2086097,800613,767697⟩,⟨2089286,1040,1963142,131136,670719,752907⟩,⟨4,2090322,4096,2090181,798555,769755⟩,⟨1795414,294912,1044645,1049600,424587,569541⟩,⟨1828182,262144,1045667,1048576,776655,584577⟩,⟨2090262,64,2077845,16384,650343,663327⟩,⟨65536,2024790,262144,1832083,798609,797601⟩,⟨2073942,16384,2077831,16384,650343,800667⟩,⟨1795350,294976,1044547,1048708,307233,494937⟩,⟨4,2090322,1024,2089578,664833,800661⟩,⟨2073942,16384,2074190,16384,563991,800667⟩,⟨1048592,1041734,1049600,1040939,699819,518883⟩,⟨1040,2089286,9216,2081295,800571,537153⟩,⟨16,2090310,32,2090310,699825,800667⟩,⟨65600,2024726,33792,2056547,694449,752907⟩,⟨4,2090322,8,2090322,798609,800667⟩,⟨2090326,0,2090326,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_47 : row 2090326 dense certificates_47 = true := by decide

private def certificates_48 : List SplitCert := [⟨277,2090048,100608,1996416,793047,800289⟩,⟨2090305,20,917280,1179648,560553,560517⟩,⟨2090308,17,917252,1179648,517545,559803⟩,⟨24576,2065749,786432,1310465,798021,769017⟩,⟨147460,1942865,1058816,1037872,658857,464163⟩,⟨8208,2082117,540672,1556008,696831,630525⟩,⟨1959252,131073,1506849,589824,348663,743319⟩,⟨2090068,257,1555980,540672,645141,648657⟩,⟨1280,2089045,266240,1830409,694995,460503⟩,⟨540672,1549653,1310720,784176,653961,459999⟩,⟨2016597,73728,784164,1310720,749481,444045⟩,⟨2024773,65552,915206,1179648,500745,578007⟩,⟨2090308,17,1439456,655360,626535,660645⟩,⟨2090305,20,1439432,655360,612087,661359⟩,⟨147456,1942869,1114112,980656,662487,346809⟩,⟨2090321,4,1570472,524288,696759,645579⟩,⟨2090324,1,1963682,131072,699447,660663⟩,⟨1827925,262400,521868,1572864,438447,452151⟩,⟨2090324,1,1963658,131072,670719,660663⟩,⟨16,2090309,262144,1832585,797871,797601⟩,⟨16,2090309,65536,2029187,800271,785967⟩,⟨260,2090065,278528,1816113,385893,792507⟩,⟨2057557,32768,1046057,1048576,578775,537243⟩,⟨64,2090261,16384,2078246,663327,699783⟩,⟨2090324,1,2078245,16384,798555,663063⟩,⟨2090324,1,1963534,131072,561639,660663⟩,⟨65536,2024789,1048576,1046029,580461,578775⟩,⟨65536,2024789,262144,1832455,798609,768873⟩,⟨2073941,16384,1963236,131072,699399,800373⟩,⟨2082133,8192,1963233,131072,796113,699531⟩,⟨2082133,8192,1963220,131072,699399,699531⟩,⟨16,2090309,8192,2086097,800613,782145⟩,⟨2090321,4,2028742,65536,750897,779691⟩,⟨2082133,8192,2077893,16384,452769,699825⟩,⟨1959252,131073,1045541,1048704,578775,779661⟩,⟨1959252,131073,1045539,1048704,576423,779661⟩,⟨2090324,1,2077845,16384,452769,663063⟩,⟨2090069,256,2061459,32768,800373,800289⟩,⟨2090069,256,2086023,8192,467217,786219⟩,⟨2073937,16388,1962182,131073,633591,800037⟩,⟨2090069,256,1566314,524288,692349,653835⟩,⟨2082133,8192,2089550,1024,670971,699783⟩,⟨2090321,4,2074155,16384,800613,664785⟩,⟨2073941,16384,2074127,16384,563991,800667⟩,⟨16,2090309,32,2090310,699825,786219⟩,⟨2073685,16640,1008995,1081344,336669,749721⟩,⟨2090321,4,2089306,1024,670923,664833⟩,⟨2090324,1,2090262,64,697761,800577⟩,⟨0,2090325,0,2090325,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_48 : row 2090325 dense certificates_48 = true := by decide

private def certificates_49 : List SplitCert := [⟨275,2090048,100608,1996416,792459,800289⟩,⟨2090305,18,917280,1179648,560553,559929⟩,⟨2090320,3,1031940,1064960,534009,523683⟩,⟨2090305,18,917249,1179648,517545,559929⟩,⟨16386,2073937,1056768,1039920,780915,579411⟩,⟨257,2090066,147456,1949224,663063,663663⟩,⟨1958995,131328,1506849,589824,691617,752955⟩,⟨2090258,65,1555980,540672,447567,641307⟩,⟨2090003,320,1949193,147456,562815,663159⟩,⟨32770,2057553,263168,1831728,401559,797259⟩,⟨131074,1959249,524800,1570084,762735,696417⟩,⟨2090243,80,1955590,139264,569541,574101⟩,⟨196608,1893715,1049600,1045216,616875,535683⟩,⟨1893715,196608,521928,1572864,648339,664839⟩,⟨557056,1533267,1049088,1045680,785631,454365⟩,⟨2090321,2,1570472,524288,696759,644109⟩,⟨1,2090322,524288,1570466,643857,696759⟩,⟨1,2090322,65536,2029196,778305,785967⟩,⟨65536,2024787,1048576,1046154,580461,576423⟩,⟨2090321,2,1963657,131072,670719,660915⟩,⟨1025,2089298,98304,1996419,694257,695313⟩,⟨258,2090065,278528,1816113,384423,792507⟩,⟨132096,1958227,540672,1553961,798567,447567⟩,⟨524290,1566033,1052672,1041958,768861,458823⟩,⟨2090259,64,1963557,131072,699447,660933⟩,⟨65536,2024787,262144,1832462,798609,768873⟩,⟨2090259,64,1963533,131072,670719,660933⟩,⟨2089297,1026,2060807,33792,796251,794937⟩,⟨32768,2057555,524288,1570020,654549,758979⟩,⟨65536,2024787,524288,1570017,697767,758979⟩,⟨1,2090322,32768,2061524,795105,796257⟩,⟨2090321,2,2061521,32768,796257,795273⟩,⟨2090321,2,2028742,65536,750897,778515⟩,⟨2090307,16,2028741,65536,779793,800271⟩,⟨16384,2073939,131072,1963173,800373,699447⟩,⟨1828179,262144,1045667,1048576,742131,584577⟩,⟨1024,2089299,65536,2028693,699447,584277⟩,⟨2090259,64,2061459,32768,695409,795291⟩,⟨1024,2089299,32768,2061447,584199,695409⟩,⟨16384,2073939,4096,2089159,584577,769755⟩,⟨1,2090322,1024,2089578,663405,800661⟩,⟨1024,2089299,65536,2025038,699447,694431⟩,⟨2090321,2,2074155,16384,800613,663315⟩,⟨2089297,1026,2074119,16392,798555,797685⟩,⟨2089297,1026,2073702,16640,467181,797343⟩,⟨1024,2089299,1024,2089315,800667,699825⟩,⟨1,2090322,8,2090322,797895,800667⟩,⟨1,2090322,4,2090322,800289,800667⟩,⟨2,2090321,4,2090321,800373,800667⟩,⟨2090323,0,2090323,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_49 : row 2090323 dense certificates_49 = true := by decide

private def certificates_50 : List SplitCert := [⟨263,2090048,100608,1996416,710139,800289⟩,⟨2090305,6,917280,1179648,560553,508479⟩,⟨2090308,3,917252,1179648,517545,506883⟩,⟨2090305,6,917249,1179648,517545,508479⟩,⟨1029,2089282,1056800,1039888,75213,536361⟩,⟨1025,2089286,1572864,523816,643857,400239⟩,⟨1280,2089031,1064960,1031713,661395,527829⟩,⟨65,2090246,98304,1998348,742179,753039⟩,⟨131073,1959238,278528,1818121,759441,466347⟩,⟨1040710,1049601,456496,1638400,263739,778305⟩,⟨2024771,65540,1029924,1064960,500409,563943⟩,⟨2090243,68,1955590,139264,569541,489723⟩,⟨2090308,3,1439456,655360,626535,624483⟩,⟨2090305,6,1439432,655360,612087,625785⟩,⟨1025349,1064962,513712,1581056,193935,780915⟩,⟨262400,1827911,1179648,915112,569793,506535⟩,⟨262400,1827911,1310720,784034,466557,773967⟩,⟨1762631,327680,521868,1572864,357639,467271⟩,⟨2090307,4,1570442,524288,653625,645579⟩,⟨1,2090310,262144,1832585,761499,768873⟩,⟨1,2090310,65536,2029187,778305,800289⟩,⟨69,2090242,8240,2086401,525609,800625⟩,⟨262400,1827911,540672,1553961,670971,645141⟩,⟨1762631,327680,1439270,655360,615993,699825⟩,⟨1762631,327680,1037861,1056768,740073,569877⟩,⟨262148,1828163,81920,2012686,578007,526149⟩,⟨32768,2057543,262144,1832461,769797,795249⟩,⟨2090247,64,1963527,131072,670719,660933⟩,⟨786432,1303879,655360,1438948,537243,656643⟩,⟨524544,1565767,540672,1553633,570129,454407⟩,⟨1,2090310,65536,2028756,778305,779793⟩,⟨1,2090310,8192,2086097,780705,767697⟩,⟨2082055,8256,1897670,196608,335121,576765⟩,⟨2090307,4,2028741,65536,779793,779691⟩,⟨260,2090051,32800,2061445,637689,800373⟩,⟨40960,2049351,49152,2045091,699825,730137⟩,⟨256,2090055,65536,2028693,785883,779793⟩,⟨1959239,131072,1045651,1048576,579117,782145⟩,⟨2073927,16384,1963143,131072,699447,800373⟩,⟨2073923,16388,1962119,131136,633543,800367⟩,⟨262400,1827911,1049088,1041514,584577,709203⟩,⟨256,2090055,65536,2025038,785883,793233⟩,⟨786432,1303879,1049600,1040939,620991,525429⟩,⟨2024711,65600,1566219,524292,653961,695409⟩,⟨1,2090310,32,2090310,663453,800667⟩,⟨256,2090055,1024,2089315,671013,798603⟩,⟨262144,1828167,262144,1828186,800667,760347⟩,⟨1,2090310,16,2090310,781095,800667⟩,⟨1,2090310,16,2090309,781095,786219⟩,⟨256,2090055,1024,2089299,671013,697761⟩,⟨0,2090311,0,2090311,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_50 : row 2090311 dense certificates_50 = true := by decide

private def certificates_51 : List SplitCert := [⟨1093,2088970,229632,1867392,740121,796155⟩,⟨1025,2089038,1572864,524064,643857,400233⟩,⟨2089998,65,524036,1572864,400233,389253⟩,⟨1025,2089038,786432,1310465,761493,797871⟩,⟨8256,2081807,1056768,1039920,579243,750195⟩,⟨5,2090058,540672,1556008,642459,649257⟩,⟨2090051,12,1441313,655360,632793,632547⟩,⟨2090060,3,1310220,786432,402879,389295⟩,⟨66,2089997,24576,2072073,523563,537237⟩,⟨1040462,1049601,522016,1572880,400233,781095⟩,⟨1040463,1049600,522020,1572864,265779,797895⟩,⟨1000527,1089536,1009414,1085440,713991,436401⟩,⟨32833,2057230,74752,2020064,485529,786255⟩,⟨17409,2072654,794624,1300168,641199,653613⟩,⟨98304,1991759,1114112,980656,580461,758931⟩,⟨65540,2024523,1179648,915112,561543,518883⟩,⟨65540,2024523,1310720,784034,460359,778083⟩,⟨8194,2081869,196608,1898124,576735,520353⟩,⟨2090051,12,1537674,557056,696759,637347⟩,⟨2089991,72,1963145,131584,561639,518871⟩,⟨163840,1926223,1114112,980611,782145,516531⟩,⟨1762383,327680,914993,1179648,641283,584577⟩,⟨65540,2024523,540672,1553961,664785,649257⟩,⟨2057294,32769,1701414,393216,749367,267579⟩,⟨65600,2024463,1052672,1041957,458115,714537⟩,⟨1033295,1056768,1308174,786432,386073,781263⟩,⟨2089991,72,2060813,33792,695415,636483⟩,⟨2089991,72,2060807,33792,699531,636483⟩,⟨2089999,64,1963236,131072,752937,660933⟩,⟨2090062,1,1963233,131072,752937,660663⟩,⟨2090062,1,1963220,131072,670713,660663⟩,⟨2089999,64,1963217,131072,670713,660933⟩,⟨2089999,64,1963206,131072,349569,660933⟩,⟨2090062,1,2077893,16384,467217,663063⟩,⟨8192,2081871,131072,1963173,699531,752937⟩,⟨2090061,2,1963171,131072,752895,660915⟩,⟨4,2090059,65536,2028693,779691,785967⟩,⟨2090061,2,2028691,65536,785967,778515⟩,⟨2073679,16384,1963143,131072,349569,800373⟩,⟨8192,2081871,4096,2089159,786261,436347⟩,⟨1827919,262144,1042026,1048576,714579,584577⟩,⟨4,2090059,65536,2025038,779691,795291⟩,⟨2057295,32768,1041963,1048576,711261,537243⟩,⟨2089999,64,2074127,16384,699783,663327⟩,⟨2089991,72,2073702,16640,767643,653277⟩,⟨4,2090059,1024,2089315,664833,800661⟩,⟨1827919,262144,1041754,1048576,525723,584577⟩,⟨1565775,524288,1041750,1048576,424881,786261⟩,⟨2090062,1,2082133,8192,786219,780705⟩,⟨4,2090059,1024,2089299,664833,699819⟩,⟨2073679,16384,2073927,16384,452859,800667⟩,⟨2090063,0,2090063,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_51 : row 2090063 dense certificates_51 = true := by decide

private def certificates_52 : List SplitCert := [⟨1205799,851976,515456,1581568,455613,349665⟩,⟨515,2057260,268288,1828640,792507,797577⟩,⟨1057,2056718,1835008,261892,761499,302037⟩,⟨222763,1835012,847617,1249280,505569,798555⟩,⟨1459759,598016,1502768,593920,766281,664839⟩,⟨1026,2056749,526336,1570344,792507,697029⟩,⟨17924,2039851,1067009,1029664,766521,562575⟩,⟨9218,2048557,41472,2055180,518883,785865⟩,⟨1059,2056716,47104,2049545,574107,699195⟩,⟨1,2057774,262144,1832752,761499,797871⟩,⟨1721903,335872,2020644,74240,718659,797895⟩,⟨35,2057740,37120,2057734,465903,798021⟩,⟨513,2057262,73728,2021088,766299,786255⟩,⟨1271343,786432,1947336,147456,607275,402885⟩,⟨515,2057260,77824,2016944,758949,799893⟩,⟨1795627,262148,1832488,262272,775689,800661⟩,⟨515,2057260,73730,2021024,766299,786255⟩,⟨1538,2056237,69640,2025092,250323,799977⟩,⟨1205807,851968,1947272,147458,606057,106947⟩,⟨1140271,917504,1939081,155648,610173,795963⟩,⟨681511,1376264,1533443,561280,598989,781257⟩,⟨515,2057260,262161,1832480,781095,797871⟩,⟨1795627,262148,1832488,262145,775689,800037⟩,⟨513,2057262,262656,1831974,781047,769701⟩,⟨1730095,327680,2057765,36864,716343,781263⟩,⟨33,2057742,36864,2057742,466155,800667⟩,⟨747055,1310720,2057741,36864,712227,427287⟩,⟨33,2057742,36864,2057735,466155,797895⟩,⟨1,2057774,262144,1832164,761499,769743⟩,⟨9218,2048557,263169,1831136,697053,769701⟩,⟨1271343,786432,1832132,262160,741429,484821⟩,⟨484911,1572864,1946833,147456,489627,763035⟩,⟨1533487,524288,1832134,262144,758235,699825⟩,⟨1140271,917504,1044676,1049601,504885,710229⟩,⟨1730093,327682,1766564,327681,742185,800625⟩,⟨1795627,262148,1832098,262145,742185,800037⟩,⟨419375,1638400,1946769,147460,488409,761391⟩,⟨419375,1638400,1946769,147458,488409,746985⟩,⟨1026,2056749,262145,1832070,697053,769743⟩,⟨1394223,663552,913606,1179649,523749,735765⟩,⟨515,2057260,66112,2024490,766053,785283⟩,⟨546,2057229,41024,2049550,669951,800625⟩,⟨1,2057774,32768,2057771,795105,800289⟩,⟨1009199,1048576,2057743,32768,716637,537243⟩,⟨515,2057260,32774,2057568,785589,800367⟩,⟨1795627,262148,2024802,65537,746967,797685⟩,⟨1140271,917504,1892698,197632,629703,797685⟩,⟨419375,1638400,1549652,540674,374883,749379⟩,⟨1056,2056719,540672,1549653,797505,452775⟩,⟨1026,2056749,32770,2057553,583905,800367⟩,⟨419375,1638400,2016519,73792,477273,629727⟩,⟨544,2057231,32832,2057231,520341,800667⟩,⟨0,2057775,0,2057775,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_52 : row 2057775 dense certificates_52 = true := by decide

private def certificates_53 : List SplitCert := [⟨25664,2032044,491520,1605504,694407,795099⟩,⟨1036,2056672,788480,1308448,385893,797895⟩,⟨100,2057608,41216,2055684,454395,798567⟩,⟨1779116,278592,1045249,1051648,503547,645141⟩,⟨2049444,8264,1569328,527360,650391,662979⟩,⟨68,2057640,40960,2055720,724635,800625⟩,⟨136,2057572,40960,2055713,736101,800037⟩,⟨2041316,16392,1043980,1052672,460047,766509⟩,⟨1009068,1048640,1046025,1050624,503547,800037⟩,⟨12,2057696,262160,1832736,766029,797895⟩,⟨4,2057704,262144,1832740,762885,797895⟩,⟨2041324,16384,1046278,1048576,537153,781263⟩,⟨2033132,24576,1569504,525312,663405,500745⟩,⟨2033132,24576,1569480,525312,697005,500745⟩,⟨1787372,270336,1569456,525312,610929,699783⟩,⟨68,2057640,69632,2025128,724629,799995⟩,⟨746988,1310720,1947298,147456,597633,460509⟩,⟨96,2057612,1048704,1046028,778083,537153⟩,⟨96,2057612,1048704,1046026,778083,520353⟩,⟨96,2057612,69632,2025097,691701,799995⟩,⟨1779180,278528,1570307,524416,616731,760641⟩,⟨1730028,327680,1569329,525312,612987,699195⟩,⟨1730028,327680,1831977,262656,730623,800037⟩,⟨2049516,8192,1832486,262144,781095,798021⟩,⟨128,2057580,262144,1832485,762909,769701⟩,⟨2041324,16384,1046030,1048576,579411,781263⟩,⟨1024,2056684,1048576,1046029,781095,537147⟩,⟨1024,2056684,262144,1832455,697053,797871⟩,⟨1787372,270336,2020580,73728,793725,798609⟩,⟨4,2057704,262144,1832161,762885,760641⟩,⟨1009124,1048584,1815764,278528,397971,752595⟩,⟨2041324,16384,1832145,262144,797829,697179⟩,⟨1088,2056620,36864,2057414,466263,798015⟩,⟨1009124,1048584,1815749,278528,399147,752595⟩,⟨136,2057572,262148,1832097,752595,768873⟩,⟨136,2057572,262146,1832097,769059,768873⟩,⟨1779180,278528,1561749,532480,424431,795963⟩,⟨1779180,278528,1569811,524416,596229,760641⟩,⟨1009068,1048640,1831943,262272,713871,670719⟩,⟨1008748,1048960,1011783,1081472,301851,799995⟩,⟨68,2057640,33280,2057322,741441,796251⟩,⟨1009124,1048584,2056782,33792,598725,734121⟩,⟨2049516,8192,2025003,65536,751689,800373⟩,⟨1009100,1048608,1025551,1064960,499725,800613⟩,⟨128,2057580,32768,2057574,796173,796251⟩,⟨68,2057640,32769,2057570,796155,796257⟩,⟨96,2057612,32784,2057546,694449,800373⟩,⟨1779180,278528,1565974,524352,661395,743841⟩,⟨1024,2056684,65536,2024789,699447,785619⟩,⟨96,2057612,65538,2024785,699135,785631⟩,⟨1779180,278528,2024773,65538,762501,624093⟩,⟨1009124,1048584,2057294,32769,716367,525735⟩,⟨12,2057696,513,2057262,785289,800661⟩,⟨0,2057708,0,2057708,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_53 : row 2057708 dense certificates_53 = true := by decide

private def certificates_54 : List SplitCert := [⟨1795520,262172,245632,1851392,402885,447327⟩,⟨16576,2041116,282624,1814304,643335,467181⟩,⟨73792,1983900,794624,1302276,440307,452775⟩,⟨131096,1926596,279552,1817345,625785,451857⟩,⟨2057364,328,1474096,622592,692205,261981⟩,⟨16388,2041304,532480,1564200,760629,466509⟩,⟨1533400,524292,1015329,1081344,340095,752937⟩,⟨80,2057612,40960,2055692,792549,800625⟩,⟨2057420,272,1961481,135168,692979,699051⟩,⟨2057680,12,1046288,1048608,562611,533133⟩,⟨4,2057688,524288,1570596,645579,697053⟩,⟨2057676,16,1046278,1048576,579411,579381⟩,⟨24576,2033116,1049600,1045216,615993,562563⟩,⟨2057668,24,1569480,525312,654507,659007⟩,⟨147456,1910236,1114112,980656,662487,346125⟩,⟨73728,1983964,1310720,784040,444045,730623⟩,⟨1533400,524292,1042082,1052672,460047,769743⟩,⟨64,2057628,1048576,1046156,526491,537153⟩,⟨8192,2049500,1048576,1046154,579579,537153⟩,⟨16384,2041308,1048576,1046153,781263,436305⟩,⟨1779164,278528,1504899,589824,748437,798021⟩,⟨655360,1402332,1310720,783921,654549,226419⟩,⟨1533400,524292,1046049,1048584,575001,769797⟩,⟨64,2057628,524288,1570342,644133,697053⟩,⟨128,2057564,524288,1570341,645603,696759⟩,⟨8192,2049500,262144,1832462,798021,781095⟩,⟨1024,2056668,1048576,1046029,781095,436305⟩,⟨1024,2056668,262144,1832455,697053,697029⟩,⟨1009100,1048592,1946852,147456,620613,467217⟩,⟨8192,2049500,524288,1570017,697179,797829⟩,⟨4,2057688,262144,1832148,762885,769755⟩,⟨2057676,16,1832145,262144,768873,797871⟩,⟨1009100,1048592,1946822,147456,613263,467217⟩,⟨4,2057688,262144,1832133,762885,760641⟩,⟨1533148,524544,1044645,1049600,525735,671013⟩,⟨1114112,943580,147456,1946787,466683,620319⟩,⟨128,2057564,262144,1832085,762909,768873⟩,⟨65536,1992156,262144,1832083,798609,752073⟩,⟨1533404,524288,1045639,1048576,523335,786261⟩,⟨1533400,524292,1044551,1048704,506535,786255⟩,⟨65792,1991900,278528,1812074,466557,792507⟩,⟨1009116,1048576,1041998,1048576,520353,800667⟩,⟨4,2057688,131072,1959467,662385,800271⟩,⟨1009100,1048592,1025551,1064960,499725,699771⟩,⟨65536,1992156,131072,1959270,699825,785193⟩,⟨65792,1991900,263168,1827171,466263,741147⟩,⟨64,2057628,32768,2057562,795291,800373⟩,⟨128,2057564,32768,2057558,796173,795963⟩,⟨1024,2056668,65536,2024789,699447,583935⟩,⟨8192,2049500,65536,2024787,800373,752031⟩,⟨65536,1992156,32768,2057543,786261,728763⟩,⟨1009116,1048576,1041487,1048576,518883,800667⟩,⟨2057680,12,1271343,786432,713871,402735⟩,⟨1024,2056668,1024,2056684,800667,699825⟩,⟨2057692,0,2057692,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_54 : row 2057692 dense certificates_54 = true := by decide

private def certificates_55 : List SplitCert := [⟨1795520,262169,245632,1851392,402885,446949⟩,⟨8512,2049177,794624,1302304,401583,762843⟩,⟨8512,2049177,794624,1302276,401583,466509⟩,⟨524305,1533384,279552,1817345,632505,441567⟩,⟨1926609,131080,1015344,1081344,346269,750879⟩,⟨72,2057617,526336,1570344,619623,697053⟩,⟨1533385,524304,1015329,1081344,323295,785865⟩,⟨1992152,65537,1564172,532480,465921,457599⟩,⟨1795544,262145,1570313,526336,659043,699057⟩,⟨2057681,8,1046320,1048576,579411,536163⟩,⟨1,2057688,524288,1570596,643857,697053⟩,⟨1992136,65553,915202,1179652,577353,578007⟩,⟨2057672,17,1569504,525312,654507,663375⟩,⟨2057665,24,1947336,147456,620613,644895⟩,⟨1926617,131072,1046192,1048576,578775,782145⟩,⟨64,2057625,1048576,1046184,526491,579363⟩,⟨1533385,524304,1042082,1052672,443247,786207⟩,⟨80,2057609,69632,2025100,792543,799995⟩,⟨257,2057432,73728,2021002,780705,779793⟩,⟨17408,2040281,1114112,980617,660933,318657⟩,⟨746841,1310848,1431171,663552,158799,580419⟩,⟨1533401,524288,1046065,1048576,575001,786261⟩,⟨1795545,262144,1046057,1048576,555801,584577⟩,⟨16640,2041049,1052672,1041958,766521,455247⟩,⟨1533385,524304,1046049,1048580,558201,769797⟩,⟨257,2057432,73728,2020878,780705,584571⟩,⟨1088,2056601,266240,1828365,696759,696735⟩,⟨262400,1795289,262656,1831943,786261,760641⟩,⟨64,2057625,524288,1570020,644133,768681⟩,⟨8448,2049241,49152,2045153,699153,800571⟩,⟨1,2057688,262144,1832148,761499,769755⟩,⟨2057672,17,1832129,262160,760641,781065⟩,⟨16384,2041305,524288,1569990,798021,654459⟩,⟨1,2057688,262144,1832133,761499,760641⟩,⟨524352,1533337,135168,1959077,797685,692979⟩,⟨1795544,262145,1831075,263168,758241,456915⟩,⟨257,2057432,262160,1832069,766689,760641⟩,⟨1088,2056601,266240,1827987,696759,466335⟩,⟨1795545,262144,1832071,262144,743841,800667⟩,⟨1533401,524288,1044679,1048576,525735,786261⟩,⟨16640,2041049,1048640,1041962,779205,572553⟩,⟨746841,1310848,1525326,565248,592209,782103⟩,⟨1,2057688,131072,1959467,660663,800271⟩,⟨1009113,1048576,1566223,524288,713871,786261⟩,⟨1795544,262145,1827174,263168,750849,456915⟩,⟨1992152,65537,1959265,131074,799641,699783⟩,⟨64,2057625,65536,2024794,778533,785631⟩,⟨65,2057624,32772,2057554,795291,796257⟩,⟨1795545,262144,2057557,32768,731409,782145⟩,⟨64,2057625,32768,2057555,795291,796257⟩,⟨1795544,262145,2024774,65537,748503,798609⟩,⟨1009113,1048576,2057295,32768,594609,537243⟩,⟨2057681,8,1533487,524288,797871,653811⟩,⟨2057672,17,2033132,24576,777261,579021⟩,⟨1,2057688,4,2057688,800289,800667⟩,⟨0,2057689,0,2057689,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_55 : row 2057689 dense certificates_55 = true := by decide

private def certificates_56 : List SplitCert := [⟨1795520,262158,515456,1581568,466557,435321⟩,⟨16518,2041160,283648,1813280,640929,452151⟩,⟨1533384,524294,1013508,1083392,579411,736179⟩,⟨1533384,524294,1015297,1081600,340095,752595⟩,⟨222662,1835016,228912,1867776,381675,800271⟩,⟨74048,1983630,602112,1494568,217245,748437⟩,⟨8260,2049418,50176,2046497,623535,670635⟩,⟨1467850,589828,521740,1574912,518883,443895⟩,⟨16388,2041290,1052672,1043977,760335,464163⟩,⟨448,2057230,1310736,784160,402375,781065⟩,⟨2057666,12,1046276,1048608,576765,533133⟩,⟨2057670,8,1046278,1048576,575001,536163⟩,⟨2057666,12,1569504,525312,648921,648717⟩,⟨2057666,12,1569480,525312,653625,648717⟩,⟨1729990,327688,1307312,787456,605931,463839⟩,⟨66,2057612,525312,1569448,643791,654507⟩,⟨16514,2041164,82944,2011810,304557,569793⟩,⟨1467850,589828,521740,1572992,518883,441543⟩,⟨16388,2041290,1052672,1042058,760335,463869⟩,⟨16514,2041164,1053184,1041545,757947,463869⟩,⟨16388,2041290,1048704,1046019,779199,577353⟩,⟨8260,2049418,262688,1831953,427287,769755⟩,⟨8256,2049422,525312,1569321,663663,654507⟩,⟨1533382,524296,1046022,1048608,575001,671013⟩,⟨1795530,262148,1816101,278528,732573,460359⟩,⟨2057670,8,1046030,1048576,523335,536163⟩,⟨64,2057614,1048576,1046029,526491,537153⟩,⟨1533390,524288,1046023,1048576,575001,786261⟩,⟨746958,1310720,1946852,147456,595281,460509⟩,⟨66,2057612,786432,1307873,389205,730629⟩,⟨1729998,327680,1946836,147456,603513,697179⟩,⟨2057670,8,1832145,262144,767697,769059⟩,⟨66,2057612,36864,2057414,792549,798021⟩,⟨16396,2041282,525316,1568961,446949,654507⟩,⟨1402316,655362,1684645,409600,231891,730839⟩,⟨1459662,598016,1700995,393248,239655,699735⟩,⟨1795530,262148,1561749,532480,379689,465159⟩,⟨1467854,589824,1561747,532480,425607,800373⟩,⟨16388,2041290,524416,1569799,795957,654459⟩,⟨1533384,524294,1044487,1048768,523335,786255⟩,⟨1729742,327936,1517162,573440,649257,699447⟩,⟨1009094,1048584,1041934,1048640,506535,796251⟩,⟨2057666,12,1893931,196608,795273,520383⟩,⟨1024,2056654,1048576,1041935,781095,537153⟩,⟨1795530,262148,2056550,33792,716661,692961⟩,⟨9344,2048334,540673,1549666,500139,654543⟩,⟨1795522,262156,2056282,34048,596961,650427⟩,⟨1467854,589824,1500502,589824,262041,800667⟩,⟨64,2057614,65536,2024789,778533,785631⟩,⟨16388,2041290,589824,1500499,743823,333945⟩,⟨1467854,589824,1008967,1081344,197193,786261⟩,⟨1009094,1048584,1041423,1048640,518295,796251⟩,⟨1049600,1008078,1048608,1009167,800661,537153⟩,⟨64,2057614,1024,2056684,663663,800661⟩,⟨64,2057614,1024,2056668,663663,699819⟩,⟨8256,2049422,262400,1795289,798021,768873⟩,⟨0,2057678,0,2057678,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_56 : row 2057678 dense certificates_56 = true := by decide

private def certificates_57 : List SplitCert := [⟨2032797,24832,999296,1097728,503541,632121⟩,⟨2041237,16392,1015584,1081344,344751,749703⟩,⟨1525149,532480,1015556,1081344,456915,785967⟩,⟨1525149,532480,1015553,1081344,227103,785967⟩,⟨1533209,524420,1433136,663552,799893,611943⟩,⟨484757,1572872,458280,1638400,689853,785865⟩,⟨1532313,525316,1498657,598016,227439,614331⟩,⟨65553,1992076,106496,1990156,793047,800625⟩,⟨65553,1992076,77824,2018825,793389,766395⟩,⟨2057245,384,915248,1179648,660771,517335⟩,⟨2056349,1280,1029924,1064960,659007,661395⟩,⟨17,2057612,262400,1832454,797829,797895⟩,⟨2041245,16384,1046240,1048576,579363,781263⟩,⟨2041245,16384,1046216,1048576,781023,781263⟩,⟨1533333,524296,1029808,1064960,555801,670959⟩,⟨4,2057625,1048576,1046184,527931,579363⟩,⟨65536,1992093,1048576,1046178,580461,749481⟩,⟨1,2057628,1048576,1046156,526209,537153⟩,⟨16,2057613,1048576,1046154,579381,520353⟩,⟨12,2057617,73728,2021001,781065,786261⟩,⟨1009053,1048576,1046147,1048576,268257,800667⟩,⟨1402269,655360,1045041,1049600,92019,785631⟩,⟨132,2057497,147456,1947177,659955,671013⟩,⟨1,2057628,524288,1570342,643857,697053⟩,⟨1532317,525312,1045541,1049088,106761,671013⟩,⟨16,2057613,262144,1832462,797871,797895⟩,⟨65537,1992092,81920,2012685,574563,569157⟩,⟨1048592,1009037,1049088,1045511,800661,713865⟩,⟨4,2057625,524288,1570020,645579,768681⟩,⟨16,2057613,524288,1570017,697029,730629⟩,⟨4,2057625,524288,1570004,645579,654459⟩,⟨1048576,1009053,1048576,1045713,800667,612975⟩,⟨1533333,524296,980166,1114112,506535,785865⟩,⟨65536,1992093,524288,1569989,697767,385569⟩,⟨1532317,525312,1044645,1049600,64551,786261⟩,⟨484765,1572864,1044643,1049600,64551,793863⟩,⟨132,2057497,36864,2057365,793725,798609⟩,⟨1114112,943517,1048592,1045635,799695,268257⟩,⟨1402269,655360,1044615,1049600,66609,785631⟩,⟨393232,1664397,40962,2052293,517545,382491⟩,⟨144,2057485,81920,2008682,575577,785283⟩,⟨1009052,1048577,1041990,1048584,402711,797895⟩,⟨12,2057617,557056,1533483,637347,795225⟩,⟨144,2057485,65537,2024974,799977,800289⟩,⟨65537,1992092,131136,1959206,699735,785193⟩,⟨144,2057485,33792,2056547,695283,796251⟩,⟨1,2057628,32768,2057562,795105,800373⟩,⟨1532317,525312,1795414,294912,226581,584199⟩,⟨65537,1992092,131136,1959189,699735,698811⟩,⟨16,2057613,65536,2024787,800271,785631⟩,⟨1271197,786432,1959235,131076,261405,715023⟩,⟨1533325,524304,1565774,524289,741297,734181⟩,⟨1516949,540680,1140271,917504,244791,749607⟩,⟨17,2057612,1088,2056620,699735,800661⟩,⟨1,2057628,64,2057628,800577,800667⟩,⟨4,2057625,64,2057625,800367,800667⟩,⟨17,2057612,66,2057612,736227,800667⟩,⟨0,2057629,0,2057629,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_57 : row 2057629 dense certificates_57 = true := by decide

private def certificates_58 : List SplitCert := [⟨1844507,213120,442240,1654784,614967,660093⟩,⟨8195,2049432,282624,1814304,439623,769701⟩,⟨17410,2040217,794624,1302276,641283,301509⟩,⟨24584,2033043,279552,1817345,265437,452103⟩,⟨130,2057497,81920,2014768,489723,799899⟩,⟨8320,2049307,532480,1564200,458115,797493⟩,⟨1991835,65792,1015329,1081344,749271,347529⟩,⟨81920,1975707,393216,1703436,796257,778305⟩,⟨16400,2041227,278528,1818121,797577,435303⟩,⟨10,2057617,1049088,1045808,536163,579411⟩,⟨1991835,65792,1013540,1081344,777999,347529⟩,⟨2056602,1025,915206,1179648,661359,660663⟩,⟨24576,2033051,1049600,1045216,615993,648633⟩,⟨1861019,196608,521928,1572864,382083,664839⟩,⟨262400,1795227,1114112,980656,584199,774261⟩,⟨2,2057625,1048576,1046184,526461,579363⟩,⟨16384,2041243,1048576,1046178,781263,463773⟩,⟨1992075,65552,521868,1572864,382083,460359⟩,⟨9,2057618,73728,2021002,780687,786261⟩,⟨8192,2049435,1048576,1046153,579579,579363⟩,⟨1926539,131088,1504899,589824,636471,796155⟩,⟨1516955,540672,914993,1179648,206679,785967⟩,⟨2057371,256,1046057,1048576,780435,536193⟩,⟨8192,2049435,1048576,1046054,579579,765987⟩,⟨1,2057626,524288,1570341,643857,697053⟩,⟨9,2057618,73728,2020878,780687,579573⟩,⟨16,2057611,262144,1832461,797871,797895⟩,⟨272,2057355,40960,2053639,799899,798567⟩,⟨2,2057625,524288,1570020,644109,768681⟩,⟨24576,2033051,524320,1569985,483939,654459⟩,⟨2,2057625,524288,1570004,644109,654459⟩,⟨8192,2049435,524288,1570001,697179,654459⟩,⟨8448,2049179,532480,1561798,466347,457935⟩,⟨16384,2041243,524288,1569989,798021,654459⟩,⟨1992090,65537,1045541,1048704,780771,577977⟩,⟨1992090,65537,1045539,1048704,778419,577977⟩,⟨1,2057626,262144,1832085,761499,769755⟩,⟨16,2057611,262144,1832083,797871,769755⟩,⟨2057371,256,1832071,262144,466335,769083⟩,⟨1991835,65792,1044551,1048704,317523,580461⟩,⟨1533339,524288,1042026,1048576,343725,786261⟩,⟨262152,1795475,66048,2024526,769791,777399⟩,⟨2057371,256,1566251,524288,694995,653835⟩,⟨1048584,1009043,393216,1697295,769059,711273⟩,⟨16,2057611,131072,1959270,699429,751887⟩,⟨144,2057483,33792,2056547,695283,795957⟩,⟨2,2057625,65536,2024794,778515,785631⟩,⟨1,2057626,32768,2057558,795105,796257⟩,⟨1048576,1009051,1048576,1041749,800667,212019⟩,⟨2,2057625,32768,2057555,795273,796257⟩,⟨1048576,1009051,524288,1566023,786261,385569⟩,⟨1533339,524288,1827919,262144,346335,699825⟩,⟨1910169,147458,1140271,917504,250965,743139⟩,⟨1008027,1049600,484844,1572864,613731,797895⟩,⟨1,2057626,128,2057564,800241,800373⟩,⟨2,2057625,64,2057625,800661,800667⟩,⟨9217,2048410,16514,2041164,769755,699819⟩,⟨2,2057625,4,2057625,800373,800667⟩,⟨2057627,0,2057627,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_58 : row 2057627 dense certificates_58 = true := by decide

private def certificates_59 : List SplitCert := [⟨1073154,984461,491520,1605504,660771,643857⟩,⟨8198,2049417,282624,1814304,441639,780705⟩,⟨24577,2033038,395264,1701636,742095,752895⟩,⟨24577,2033038,279552,1817345,259641,467181⟩,⟨73856,1983759,1058816,1037872,558033,749481⟩,⟨1516935,540680,458280,1638400,454557,752055⟩,⟨1795469,262146,1506849,589824,731637,346335⟩,⟨2057347,268,515596,1581056,421149,384879⟩,⟨16388,2041227,278528,1818121,760533,435303⟩,⟨384,2057231,1310720,784176,402423,781065⟩,⟨2057603,12,915236,1179648,559965,517299⟩,⟨2057606,9,915206,1179648,557907,516585⟩,⟨16386,2041229,1049600,1045216,663657,579363⟩,⟨2033039,24576,521928,1572864,226419,663663⟩,⟨1787279,270336,1029808,1064960,625659,584577⟩,⟨131200,1926415,1572864,521896,645603,662787⟩,⟨1795463,262152,980642,1114112,757755,584181⟩,⟨2048399,9216,1013388,1081344,520341,778449⟩,⟨2,2057613,1048576,1046154,526461,520353⟩,⟨8192,2049423,1048576,1046153,579579,520353⟩,⟨16384,2041231,1048576,1046147,781263,520353⟩,⟨1729935,327680,1045041,1049600,612975,583947⟩,⟨2057603,12,1045033,1049600,579363,533469⟩,⟨8192,2049423,1048576,1046054,579579,713865⟩,⟨1795471,262144,1046053,1048576,711807,584577⟩,⟨2,2057613,262144,1832462,761709,797895⟩,⟨1,2057614,1048576,1046029,526209,537153⟩,⟨1,2057614,262144,1832455,761499,797895⟩,⟨131200,1926415,655360,1438948,561561,348225⟩,⟨2,2057613,524288,1570017,644109,730629⟩,⟨1795463,262152,1029332,1064960,455247,570117⟩,⟨16384,2041231,1048576,1045713,781263,562563⟩,⟨8320,2049295,532480,1561798,458115,452769⟩,⟨1795469,262146,1045637,1048640,383847,584571⟩,⟨65792,1991823,393216,1701029,349251,752055⟩,⟨1795469,262146,1045539,1048704,713865,584277⟩,⟨1795469,262146,1569925,524304,381453,464331⟩,⟨4,2057611,262144,1832083,762885,769755⟩,⟨1795471,262144,1045639,1048576,383847,584577⟩,⟨65792,1991823,278528,1814727,466557,466335⟩,⟨1795463,262152,1565290,525312,643335,671007⟩,⟨2056591,1024,1041998,1048576,537147,781095⟩,⟨2057359,256,1041963,1048576,712143,536193⟩,⟨2057359,256,1566223,524288,694995,653835⟩,⟨4,2057611,131072,1959270,662385,751887⟩,⟨130,2057485,33792,2056547,624123,796251⟩,⟨1795463,262152,1533274,557056,596373,699429⟩,⟨4,2057611,65536,2024790,779691,785631⟩,⟨1,2057614,65536,2024789,778305,785631⟩,⟨2,2057613,65536,2024787,778515,785631⟩,⟨131072,1926543,524288,1566023,798609,267921⟩,⟨2056591,1024,1041487,1048576,535677,781095⟩,⟨2057231,384,484911,1572864,108813,400029⟩,⟨1,2057614,1024,2056684,663405,800661⟩,⟨1,2057614,1024,2056668,663405,699819⟩,⟨2057359,256,1009113,1048576,227169,536193⟩,⟨1,2057614,64,2057614,800577,800667⟩,⟨2,2057613,16,2057613,781263,800667⟩,⟨131072,1926543,1048576,1009051,782145,94779⟩,⟨2057615,0,2057615,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_59 : row 2057615 dense certificates_59 = true := by decide

private def certificates_60 : List SplitCert := [⟨8271,2048384,495872,1601152,106173,795291⟩,⟨78,2056577,1591296,505632,131151,663159⟩,⟨1138895,917760,450308,1646592,607323,769755⟩,⟨1269839,786816,450305,1646592,388851,400029⟩,⟨67,2056588,1073152,1023536,523749,537243⟩,⟨1401035,655620,904744,1191936,106221,620169⟩,⟨1401231,655424,521761,1574912,108813,736239⟩,⟨1139023,917632,1291788,804864,70509,800289⟩,⟨1466575,590080,1433097,663552,723657,569793⟩,⟨8206,2048449,1311776,783120,422841,579411⟩,⟨1401295,655360,522020,1572864,106173,769797⟩,⟨483791,1572864,521990,1572864,104409,800667⟩,⟨352655,1704000,1422560,672256,25023,781263⟩,⟨8206,2048449,1458176,636616,193017,209895⟩,⟨1401039,655616,521392,1573376,219357,769797⟩,⟨1401039,655616,521384,1573376,219363,769797⟩,⟨1401231,655424,911010,1183744,110913,735945⟩,⟨1138895,917760,489092,1605640,506523,767733⟩,⟨1401231,655424,1496714,598016,80373,613263⟩,⟨1466575,590080,1012361,1082368,372075,671013⟩,⟨1466575,590080,996995,1097728,506535,670971⟩,⟨73738,1982917,1314848,779793,458847,780801⟩,⟨1269839,786816,865833,1228800,713655,637707⟩,⟨8194,2048461,1572864,521766,442425,663453⟩,⟨1401231,655424,521761,1572868,108813,753033⟩,⟨66,2056589,786432,1308174,389205,797895⟩,⟨1007823,1048832,1013261,1081344,372075,800289⟩,⟨483791,1572864,1308167,786432,474171,584577⟩,⟨483791,1572864,1946852,147456,23853,763035⟩,⟨1401295,655360,1946849,147456,25029,798021⟩,⟨1401231,655424,1692884,401408,60633,615657⟩,⟨8194,2048461,1572864,521425,442425,226419⟩,⟨483791,1572864,1946822,147456,32379,763035⟩,⟨6,2056649,147456,1946821,659007,664839⟩,⟨66,2056589,147456,1946789,658191,671013⟩,⟨1466575,590080,1012867,1081376,371793,671007⟩,⟨8196,2048459,393216,1701013,340407,752955⟩,⟨68,2056587,278528,1815699,372087,769755⟩,⟨8196,2048459,589824,1504391,340455,335133⟩,⟨66,2056589,36864,2056391,792549,798021⟩,⟨8194,2048461,1048608,1041994,562821,537153⟩,⟨1532367,524288,1041998,1048576,153597,786261⟩,⟨1401295,655360,910891,1179648,442365,786261⟩,⟨1008079,1048576,1041935,1048576,268257,800667⟩,⟨1466575,590080,517414,1572928,658713,636783⟩,⟨8324,2048331,140288,1950051,556809,570129⟩,⟨1466575,590080,992602,1097728,226581,670971⟩,⟨8196,2048459,1081344,1008982,340161,729057⟩,⟨1007823,1048832,1500501,589824,479583,785883⟩,⟨8196,2048459,532480,1557843,458103,654453⟩,⟨1532239,524416,1041479,1048832,523035,769797⟩,⟨2,2056653,1048576,1041487,526461,535683⟩,⟨1384655,672000,353831,1703944,562611,750975⟩,⟨483791,1572864,1009100,1048608,90399,791463⟩,⟨2,2056653,1048576,1009116,526461,733467⟩,⟨1401231,655424,484824,1572865,92163,769743⟩,⟨1008079,1048576,1009102,1048576,599019,800667⟩,⟨1401231,655424,1402253,655376,330261,750387⟩,⟨8196,2048459,1048577,1009050,579243,733467⟩,⟨2,2056653,1024,2056591,663657,800661⟩,⟨0,2056655,0,2056655,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_60 : row 2056655 dense certificates_60 = true := by decide

private def certificates_61 : List SplitCert := [⟨1792030,263169,999296,1097728,576831,663063⟩,⟨1792031,263168,1015584,1081344,641955,781095⟩,⟨1026,2054173,393216,1703684,742179,752937⟩,⟨1026,2054173,278528,1818369,758979,467265⟩,⟨6145,2049054,1050640,1046048,502077,781065⟩,⟨3074,2052125,278560,1818120,642075,653811⟩,⟨742431,1312768,1011233,1085440,595923,427287⟩,⟨16390,2038809,1146880,949772,743529,520383⟩,⟨990238,1064961,1015297,1081352,201147,526209⟩,⟨6145,2049054,263200,1831696,389295,697029⟩,⟨742431,1312768,1009444,1085440,598947,427287⟩,⟨1005583,1049616,1044998,1049856,713991,730629⟩,⟨2054175,1024,1046240,1048576,663417,781095⟩,⟨2054175,1024,1046216,1048576,226629,781095⟩,⟨1793055,262144,1046192,1048576,743433,584577⟩,⟨1792031,263168,1046176,1048584,625785,774285⟩,⟨1792031,263168,1046176,1048578,625785,741063⟩,⟨1006621,1048578,1013388,1081344,402735,795273⟩,⟨1006622,1048577,1046146,1048584,268425,797895⟩,⟨1006623,1048576,1046153,1048576,167535,800667⟩,⟨1006621,1048578,1013379,1081344,201147,795273⟩,⟨1791007,264192,1013297,1081344,776235,349671⟩,⟨2056,2053143,532480,1562153,385977,793377⟩,⟨1006623,1048576,1046054,1048576,596343,800667⟩,⟨6,2055193,525312,1569317,644895,654549⟩,⟨1006622,1048577,1569806,524800,714039,781047⟩,⟨6,2055193,262656,1831949,762543,767739⟩,⟨12,2055187,262656,1831943,766365,769797⟩,⟨744479,1310720,1044708,1049600,249567,693021⟩,⟨990238,1064961,1831105,263200,209775,730629⟩,⟨744479,1310720,1044692,1049600,251625,693021⟩,⟨1006623,1048576,1570001,524288,193065,786261⟩,⟨1793055,262144,1045702,1048576,441051,584577⟩,⟨744479,1310720,783557,1310720,245577,800667⟩,⟨742431,1312768,1692837,401408,390375,561645⟩,⟨482331,1572868,1012867,1081376,212613,791409⟩,⟨6,2055193,786432,1307797,391269,466167⟩,⟨482331,1572868,521361,1572866,163077,800373⟩,⟨482331,1572868,1004679,1089536,474015,695313⟩,⟨742431,1312768,520263,1572992,381999,699783⟩,⟨2056,2053143,1048640,1041962,536163,774261⟩,⟨1006621,1048578,1041990,1048584,318699,798021⟩,⟨744479,1310720,1943083,147456,54507,460509⟩,⟨16396,2038803,393220,1697291,636471,694257⟩,⟨482331,1572868,517414,1572928,506085,800367⟩,⟨18436,2036763,132097,1958242,95763,570075⟩,⟨1006621,1048578,1008986,1081344,615369,795273⟩,⟨6,2055193,98304,1992022,743823,796173⟩,⟨744479,1310720,1959249,131076,174543,758241⟩,⟨744479,1310720,1533267,557056,170259,782145⟩,⟨6,2055193,98304,1992007,743823,743841⟩,⟨2056,2053143,65600,2024463,785865,786261⟩,⟨1727519,327680,1402415,655360,660933,699825⟩,⟨1006607,1048592,2041292,16416,516855,349671⟩,⟨1006623,1048576,2041308,16384,128595,753039⟩,⟨1793055,262144,1926617,131072,624135,697767⟩,⟨1006607,1048592,1533382,524296,432819,786261⟩,⟨2054175,1024,2041245,16384,229143,800625⟩,⟨1006623,1048576,1926555,131072,165891,769797⟩,⟨1006623,1048576,2049423,8192,94737,637791⟩,⟨482331,1572868,1466575,590080,643251,575655⟩,⟨2055199,0,2055199,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_61 : row 2055199 dense certificates_61 = true := by decide

private def certificates_62 : List SplitCert := [⟨526,2054528,395392,1701632,99207,752955⟩,⟨2688,2052366,794624,1302304,458031,402585⟩,⟨2688,2052366,794624,1302276,458031,797577⟩,⟨16396,2038658,279552,1817345,644013,769755⟩,⟨2054540,514,1015344,1081344,318801,338775⟩,⟨130,2054924,532480,1564200,372087,452865⟩,⟨1006222,1048832,1015329,1081344,501567,800289⟩,⟨136,2054918,393216,1703436,268257,349671⟩,⟨2056,2052998,278528,1818121,386073,769755⟩,⟨2054540,514,1013552,1081344,520401,338775⟩,⟨1006222,1048832,1013540,1081344,299979,800289⟩,⟨1000334,1054720,1009414,1085440,436305,798021⟩,⟨12,2055042,1049600,1045216,533469,562821⟩,⟨12,2055042,1310720,784072,402393,730821⟩,⟨2054542,512,1046192,1048576,520479,579411⟩,⟨131076,1923978,1179648,915112,662385,329595⟩,⟨4,2055050,1048576,1046178,527931,537243⟩,⟨1792902,262152,521868,1572864,611121,452127⟩,⟨1792654,262400,1029770,1064960,625785,570129⟩,⟨130,2054924,81920,2012809,489723,800037⟩,⟨2056,2052998,81920,2012803,503673,699153⟩,⟨1006478,1048576,1046065,1048576,386073,800667⟩,⟨131076,1923978,540672,1553961,563943,465999⟩,⟨1792902,262152,1439270,655360,304557,670617⟩,⟨1792910,262144,1046053,1048576,367215,584577⟩,⟨1792654,262400,1439246,655360,338061,670635⟩,⟨1792902,262152,1553933,540672,455709,670959⟩,⟨1788814,266240,1439239,655360,304557,670719⟩,⟨2560,2052494,135168,1959140,692979,671007⟩,⟨12,2055042,524320,1569985,648381,797895⟩,⟨4,2055050,1048576,1045716,527931,579579⟩,⟨2560,2052494,49152,2045137,693021,768861⟩,⟨2,2055052,524288,1569990,644109,697179⟩,⟨4,2055050,524288,1569989,645579,797895⟩,⟨16512,2038542,135168,1959077,793863,570129⟩,⟨16516,2038538,49280,2044963,791085,569745⟩,⟨1792654,262400,1044629,1049600,594285,570171⟩,⟨1792902,262152,1565843,528384,743775,699771⟩,⟨1792910,262144,1045639,1048576,728733,584577⟩,⟨1006478,1048576,1044679,1048576,730791,800667⟩,⟨1530766,524288,1042026,1048576,81411,786261⟩,⟨131076,1923978,66048,2024526,465207,669999⟩,⟨2560,2052494,1048577,1041962,579021,537147⟩,⟨1002374,1052680,1435149,655362,186909,251625⟩,⟨1465226,589828,517476,1572866,637791,321549⟩,⟨16516,2038538,311296,1779043,724209,32175⟩,⟨1530766,524288,1041754,1048576,460215,786261⟩,⟨1792654,262400,1795414,294912,254439,800289⟩,⟨1792910,262144,1959253,131072,525429,697767⟩,⟨1792910,262144,1566035,524288,760557,699825⟩,⟨131076,1923978,262400,1827911,697761,636423⟩,⟨1530766,524288,1827919,262144,640851,699825⟩,⟨16386,2038668,17408,2040367,330261,583563⟩,⟨6144,2048910,17408,2040300,660933,699819⟩,⟨1792910,262144,1533404,524288,357387,699825⟩,⟨2,2055052,16384,2041305,663315,785619⟩,⟨6144,2048910,16448,2041230,670341,699825⟩,⟨4,2055050,65536,1992093,779691,502077⟩,⟨4,2055050,16384,2041243,664785,583809⟩,⟨1792910,262144,1795471,262144,439107,800667⟩,⟨69632,1985422,8196,2048459,797847,569403⟩,⟨2054542,512,1793055,262144,451497,797895⟩,⟨2055054,0,2055054,0,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_62 : row 2055054 dense certificates_62 = true := by decide

private def certificates_63 : List SplitCert := [⟨2052992,2059,442240,1654784,194103,128547⟩,⟨1530760,524291,913184,1183744,436401,492477⟩,⟨522,2054529,395264,1701636,216219,752955⟩,⟨522,2054529,279552,1817345,441867,467271⟩,⟨875402,1179649,1433136,663552,197883,776589⟩,⟨985995,1069056,458280,1638400,62151,781263⟩,⟨2038666,16385,1015329,1081344,520401,742185⟩,⟨83968,1971083,106496,1990156,520485,401049⟩,⟨136,2054915,278528,1818121,385905,452277⟩,⟨515,2054536,1049344,1045552,458823,537237⟩,⟨2038666,16385,1013540,1081344,318801,742185⟩,⟨520,2054531,278528,1816326,466155,736239⟩,⟨9,2055042,1049600,1045216,533721,562821⟩,⟨9,2055042,1310720,784072,401343,730821⟩,⟨2038665,16386,1029808,1064960,182163,663315⟩,⟨1114112,940939,1179648,915112,699825,363183⟩,⟨1,2055050,1048576,1046178,526209,537243⟩,⟨1006467,1048584,1013388,1081344,268443,800271⟩,⟨2036619,18432,1029770,1064960,766299,663663⟩,⟨1049088,1005963,1114112,980617,800289,363225⟩,⟨8,2055043,1048576,1046147,536163,537243⟩,⟨2036618,18433,1569825,524816,452823,173163⟩,⟨1114112,940939,540672,1553961,584283,163593⟩,⟨1907595,147456,1439270,655360,230661,796257⟩,⟨2038667,16384,1046053,1048576,318717,781263⟩,⟨2036619,18432,1439246,655360,432249,560763⟩,⟨1907595,147456,1553933,540672,314607,798609⟩,⟨1919883,135168,1955335,139264,432909,786261⟩,⟨262152,1792899,655360,1438948,670617,306957⟩,⟨9,2055042,524320,1569985,649011,797895⟩,⟨1,2055050,1048576,1045716,526209,579579⟩,⟨8,2055043,1048576,1045713,536163,579579⟩,⟨1049088,1005963,540672,1553606,584535,478743⟩,⟨1,2055050,524288,1569989,643857,797895⟩,⟨2036619,18432,1044645,1049600,663453,663327⟩,⟨2053003,2048,1045667,1048576,436359,528129⟩,⟨2053003,2048,1045653,1048576,781095,528129⟩,⟨2050955,4096,1045651,1048576,779037,536361⟩,⟨2038667,16384,1045639,1048576,663405,781263⟩,⟨2038666,16385,1044551,1048704,778989,778191⟩,⟨1006475,1048576,1042026,1048576,386085,800667⟩,⟨1114112,940939,66048,2024526,451941,384375⟩,⟨262152,1792899,1049600,1040939,570165,762525⟩,⟨1049088,1005963,66048,2024463,452865,384375⟩,⟨65536,1989515,1048576,1041766,580461,503685⟩,⟨2560,2052491,263168,1827171,460509,250323⟩,⟨65536,1989515,262144,1828186,798609,653199⟩,⟨2053003,2048,1828182,262144,451599,763035⟩,⟨2038667,16384,1959253,131072,348519,800373⟩,⟨2053003,2048,1828179,262144,165903,763035⟩,⟨2050955,4096,1959239,131072,695415,670719⟩,⟨1530763,524288,1565775,524288,560505,800667⟩,⟨2038664,16387,1140271,917504,338013,389295⟩,⟨1923467,131584,1008876,1048832,83511,782145⟩,⟨2038667,16384,1533404,524288,348705,798021⟩,⟨2038666,16385,1533385,524304,458115,761691⟩,⟨520,2054531,16388,2041290,697725,768873⟩,⟨8,2055043,1048576,1009053,536163,128613⟩,⟨1,2055050,16384,2041243,663063,583809⟩,⟨8,2055043,16384,2041231,670959,733581⟩,⟨1530251,524800,1532239,524416,758157,767739⟩,⟨2038665,16386,744479,1310720,506343,761709⟩,⟨2038667,16384,1792910,262144,42285,697179⟩,⟨0,2055051,0,2055051,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_63 : row 2055051 dense certificates_63 = true := by decide

private def certificates_64 : List SplitCert := [⟨69839,1982976,114048,1982976,113319,800667⟩,⟨344783,1708032,654112,1442816,87777,768873⟩,⟨348367,1704448,384772,1712128,106173,800625⟩,⟨142,2052673,795136,1301761,359217,460509⟩,⟨521,2052294,1130496,966192,511803,528129⟩,⟨479439,1573376,458280,1638400,31089,800289⟩,⟨742094,1310721,521761,1574912,364863,699057⟩,⟨131,2052684,1146880,949772,254397,347025⟩,⟨134,2052681,1060864,1035785,371709,464331⟩,⟨4288,2048527,1311744,783152,390663,579381⟩,⟨134,2052681,787456,1307428,388875,768447⟩,⟨741967,1310848,911110,1183744,709203,697725⟩,⟨348877,1703938,1422560,672256,54525,781257⟩,⟨344783,1708032,488136,1606656,65403,800037⟩,⟨479439,1573376,513712,1581056,45531,800625⟩,⟨6,2052809,1572864,521896,390879,648753⟩,⟨5,2052810,1179648,915106,508353,560763⟩,⟨348367,1704448,390788,1703944,104109,786255⟩,⟨5,2052810,1310720,784010,391053,766395⟩,⟨479951,1572864,521865,1572864,49479,800667⟩,⟨6,2052809,1114112,980611,508821,577521⟩,⟨16960,2035855,1130496,964145,295995,133935⟩,⟨142,2052673,542208,1552425,363033,663657⟩,⟨479951,1572864,914982,1179648,127173,798609⟩,⟨5,2052810,1064960,1029669,525153,463647⟩,⟨742094,1310721,1496590,598016,372045,442173⟩,⟨136,2052679,393216,1701389,268257,795291⟩,⟨130,2052685,278528,1816071,372075,769743⟩,⟨6,2052809,655360,1438948,625785,335181⟩,⟨5,2052810,540672,1553633,642459,452823⟩,⟨5,2052810,1179648,914644,508353,518427⟩,⟨6,2052809,1064960,1029329,525237,535185⟩,⟨987847,1064968,1893574,200704,24939,463983⟩,⟨1790159,262656,914629,1179648,133221,584199⟩,⟨742094,1310721,1700005,394240,611181,456915⟩,⟨479439,1573376,782499,1311744,606213,793485⟩,⟨520,2052295,1081344,1012885,346125,372087⟩,⟨1000143,1052672,1561747,532480,73821,786261⟩,⟨5,2052810,557056,1537159,626343,768765⟩,⟨520,2052295,40960,2052295,799893,800667⟩,⟨1790159,262656,910954,1179648,642543,584199⟩,⟨1659599,393216,1558094,532480,239391,796257⟩,⟨6,2052809,1049600,1040939,527589,774285⟩,⟨1004237,1048578,1500687,589824,506115,778515⟩,⟨6,2052809,1048608,1041734,527547,579243⟩,⟨5,2052810,132096,1958243,661317,751719⟩,⟨136,2052679,278528,1811802,385905,780915⟩,⟨1790671,262144,1041750,1048576,254439,584577⟩,⟨1004239,1048576,1041749,1048576,239733,800667⟩,⟨1790671,262144,1041747,1048576,640179,584577⟩,⟨1004239,1048576,1041735,1048576,596343,800667⟩,⟨1790671,262144,1565775,524288,70797,699825⟩,⟨4800,2048015,17952,2039823,516309,699825⟩,⟨134,2052681,132100,1925608,662343,785235⟩,⟨1000143,1052672,1794524,263168,508707,735945⟩,⟨1004237,1048578,1008857,1048832,535089,798015⟩,⟨130,2052685,16512,2041166,657693,800625⟩,⟨479439,1573376,484757,1572872,520383,786255⟩,⟨1004239,1048576,1009051,1048576,402735,800667⟩,⟨1004239,1048576,1533327,524288,506019,786261⟩,⟨1004175,1048640,1532239,524416,432483,785967⟩,⟨131,2052684,16390,2038809,660093,670041⟩,⟨1004175,1048640,1790862,264192,126489,670383⟩,⟨1790671,262144,1530763,524288,337401,699825⟩,⟨0,2052815,0,2052815,800667,800667⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem row_64 : row 2052815 dense certificates_64 = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem dense_split_le (a b : ℕ) (ha : a ∈ dense) (hb : b ∈ dense)
    (hab : a ≤ b) : TwoSplit (graph a) (graph b) := by
  change a ∈ [2097024, 2096928, 2096900, 2096897, 2096688, 2096680, 2096673, 2096652, 2096649, 2094896, 2094884, 2094854, 2094816, 2094792, 2094768, 2094760, 2094754, 2094732, 2094730, 2094729, 2094723, 2094641, 2094633, 2094630, 2094629, 2094606, 2094605, 2094599, 2094308, 2094305, 2094292, 2094289, 2094278, 2094277, 2094245, 2094243, 2094229, 2094227, 2094215, 2093255, 2090602, 2090574, 2090539, 2090511, 2090342, 2090339, 2090330, 2090326, 2090325, 2090323, 2090311, 2090063, 2057775, 2057708, 2057692, 2057689, 2057678, 2057629, 2057627, 2057615, 2056655, 2055199, 2055054, 2055051, 2052815] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowSound 2097024 dense certificates_0 row_0 b hb hab
  · exact rowSound 2096928 dense certificates_1 row_1 b hb hab
  · exact rowSound 2096900 dense certificates_2 row_2 b hb hab
  · exact rowSound 2096897 dense certificates_3 row_3 b hb hab
  · exact rowSound 2096688 dense certificates_4 row_4 b hb hab
  · exact rowSound 2096680 dense certificates_5 row_5 b hb hab
  · exact rowSound 2096673 dense certificates_6 row_6 b hb hab
  · exact rowSound 2096652 dense certificates_7 row_7 b hb hab
  · exact rowSound 2096649 dense certificates_8 row_8 b hb hab
  · exact rowSound 2094896 dense certificates_9 row_9 b hb hab
  · exact rowSound 2094884 dense certificates_10 row_10 b hb hab
  · exact rowSound 2094854 dense certificates_11 row_11 b hb hab
  · exact rowSound 2094816 dense certificates_12 row_12 b hb hab
  · exact rowSound 2094792 dense certificates_13 row_13 b hb hab
  · exact rowSound 2094768 dense certificates_14 row_14 b hb hab
  · exact rowSound 2094760 dense certificates_15 row_15 b hb hab
  · exact rowSound 2094754 dense certificates_16 row_16 b hb hab
  · exact rowSound 2094732 dense certificates_17 row_17 b hb hab
  · exact rowSound 2094730 dense certificates_18 row_18 b hb hab
  · exact rowSound 2094729 dense certificates_19 row_19 b hb hab
  · exact rowSound 2094723 dense certificates_20 row_20 b hb hab
  · exact rowSound 2094641 dense certificates_21 row_21 b hb hab
  · exact rowSound 2094633 dense certificates_22 row_22 b hb hab
  · exact rowSound 2094630 dense certificates_23 row_23 b hb hab
  · exact rowSound 2094629 dense certificates_24 row_24 b hb hab
  · exact rowSound 2094606 dense certificates_25 row_25 b hb hab
  · exact rowSound 2094605 dense certificates_26 row_26 b hb hab
  · exact rowSound 2094599 dense certificates_27 row_27 b hb hab
  · exact rowSound 2094308 dense certificates_28 row_28 b hb hab
  · exact rowSound 2094305 dense certificates_29 row_29 b hb hab
  · exact rowSound 2094292 dense certificates_30 row_30 b hb hab
  · exact rowSound 2094289 dense certificates_31 row_31 b hb hab
  · exact rowSound 2094278 dense certificates_32 row_32 b hb hab
  · exact rowSound 2094277 dense certificates_33 row_33 b hb hab
  · exact rowSound 2094245 dense certificates_34 row_34 b hb hab
  · exact rowSound 2094243 dense certificates_35 row_35 b hb hab
  · exact rowSound 2094229 dense certificates_36 row_36 b hb hab
  · exact rowSound 2094227 dense certificates_37 row_37 b hb hab
  · exact rowSound 2094215 dense certificates_38 row_38 b hb hab
  · exact rowSound 2093255 dense certificates_39 row_39 b hb hab
  · exact rowSound 2090602 dense certificates_40 row_40 b hb hab
  · exact rowSound 2090574 dense certificates_41 row_41 b hb hab
  · exact rowSound 2090539 dense certificates_42 row_42 b hb hab
  · exact rowSound 2090511 dense certificates_43 row_43 b hb hab
  · exact rowSound 2090342 dense certificates_44 row_44 b hb hab
  · exact rowSound 2090339 dense certificates_45 row_45 b hb hab
  · exact rowSound 2090330 dense certificates_46 row_46 b hb hab
  · exact rowSound 2090326 dense certificates_47 row_47 b hb hab
  · exact rowSound 2090325 dense certificates_48 row_48 b hb hab
  · exact rowSound 2090323 dense certificates_49 row_49 b hb hab
  · exact rowSound 2090311 dense certificates_50 row_50 b hb hab
  · exact rowSound 2090063 dense certificates_51 row_51 b hb hab
  · exact rowSound 2057775 dense certificates_52 row_52 b hb hab
  · exact rowSound 2057708 dense certificates_53 row_53 b hb hab
  · exact rowSound 2057692 dense certificates_54 row_54 b hb hab
  · exact rowSound 2057689 dense certificates_55 row_55 b hb hab
  · exact rowSound 2057678 dense certificates_56 row_56 b hb hab
  · exact rowSound 2057629 dense certificates_57 row_57 b hb hab
  · exact rowSound 2057627 dense certificates_58 row_58 b hb hab
  · exact rowSound 2057615 dense certificates_59 row_59 b hb hab
  · exact rowSound 2056655 dense certificates_60 row_60 b hb hab
  · exact rowSound 2055199 dense certificates_61 row_61 b hb hab
  · exact rowSound 2055054 dense certificates_62 row_62 b hb hab
  · exact rowSound 2055051 dense certificates_63 row_63 b hb hab
  · exact rowSound 2052815 dense certificates_64 row_64 b hb hab

private theorem dense_split (a b : ℕ) (ha : a ∈ dense) (hb : b ∈ dense) :
    TwoSplit (graph a) (graph b) := by
  rcases le_total a b with hab | hba
  · exact dense_split_le a b ha hb hab
  · obtain ⟨A,B,C,D,h₀,h₁,hd₀,hd₁,⟨e⟩,⟨f⟩⟩ := dense_split_le b a hb ha hba
    exact ⟨C,D,A,B,h₁,h₀,hd₁,hd₀,⟨e.symm⟩,⟨f.symm⟩⟩

private noncomputable def edgeCount (G : Graph) : ℕ := G.edgeSet.ncard

private theorem edgeCount_eq (G : Graph) [Fintype G.edgeSet] :
    edgeCount G = G.edgeFinset.card := Set.ncard_eq_toFinset_card' G.edgeSet

private theorem edgeCount_disj {G H : Graph} (h : Disjoint G H) :
    edgeCount (G ⊔ H) = edgeCount G + edgeCount H := by
  classical
  simp only [edgeCount_eq, SimpleGraph.edgeFinset_sup]
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_coe.mp (by simpa using SimpleGraph.disjoint_edgeSet.mpr h)

private theorem smaller_edge (G : Graph) (hc : 0 < edgeCount G) :
    ∃ (K : Graph) (x y : V), x ≠ y ∧ ¬ K.Adj x y ∧ G = K ⊔ SimpleGraph.edge x y ∧
      edgeCount G = edgeCount K + 1 := by
  classical
  have hnon : G.edgeFinset.Nonempty := Finset.card_pos.mp ((edgeCount_eq G) ▸ hc)
  obtain ⟨s, hs⟩ := hnon
  obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective s
  have hadj : G.Adj x y := by simpa using hs
  let E := SimpleGraph.edge x y
  let K := G \ E
  have hE : E ≤ G := (SimpleGraph.edge_le_iff (G := G) (v := x) (w := y)).mpr (.inr hadj)
  have hcomp : K ⊔ E = G := sdiff_sup_cancel hE
  have hd : Disjoint K E := disjoint_sdiff_self_left
  have hEcard : edgeCount E = 1 := by
    simp [edgeCount, E, SimpleGraph.edgeSet_edge_of_ne hadj.ne]
  refine ⟨K, x, y, hadj.ne, ?_, hcomp.symm, ?_⟩
  · intro hk
    exact (SimpleGraph.disjoint_edge (G := K) (u := x) (v := y)).mp hd hk
  · rw [← hcomp, edgeCount_disj hd, hEcard]

private theorem sparse_cover (k : ℕ) (hk : k ≤ 7) (G : Graph) (hc : edgeCount G = k) :
    ∃ a ∈ levels k, Nonempty (G ≃g graph a) := by
  classical
  induction k generalizing G with
  | zero =>
    have hg : G = ⊥ := by
      apply SimpleGraph.edgeFinset_inj.mp
      rw [SimpleGraph.edgeFinset_bot, ← Finset.card_eq_zero, ← edgeCount_eq, hc]
    subst G
    refine ⟨0, by simp [levels], ?_⟩
    rw [graph_zero]
    exact ⟨SimpleGraph.Iso.refl⟩
  | succ k ih =>
    obtain ⟨K, x, y, hxy, hK, hG, hcK⟩ := smaller_edge G (by omega)
    obtain ⟨a, ha, ⟨φ⟩⟩ := ih (by omega) K (by omega)
    let e : Fin 21 := ⟨edgeIndex (φ x) (φ y), edgeIndex_lt _ _⟩
    have hne : φ x ≠ φ y := φ.injective.ne hxy
    have hn : ¬ (graph a).Adj (φ x) (φ y) := fun h => hK (φ.map_rel_iff.mp h)
    have hbit : a.testBit e = false := by
      change ¬ (φ x ≠ φ y ∧ a.testBit e = true) at hn
      simpa [hne] using hn
    obtain ⟨b, hb, ⟨ψ⟩⟩ := extension k a (by omega) ha e hbit
    have hp : (φ x = (ends e).1 ∧ φ y = (ends e).2) ∨
        (φ x = (ends e).2 ∧ φ y = (ends e).1) :=
      ((ends_ok e).2 _ _ hne).mp rfl
    have heq : SimpleGraph.edge (φ x) (φ y) = SimpleGraph.edge (ends e).1 (ends e).2 := by
      rcases hp with h | h
      · rw [h.1, h.2]
      · rw [h.1, h.2, SimpleGraph.edge_comm]
    have χ : G ≃g graph (a ||| 2^(e:ℕ)) := by
      refine ⟨φ.toEquiv, ?_⟩
      intro u v
      rw [graph_or, graph_single, ← heq, hG]
      change ((graph a).Adj (φ u) (φ v) ∨ (SimpleGraph.edge (φ x) (φ y)).Adj (φ u) (φ v)) ↔
        (_ ∨ (SimpleGraph.edge x y).Adj u v)
      rw [φ.map_rel_iff]
      simp only [SimpleGraph.edge_adj, φ.injective.eq_iff, ne_eq]
    exact ⟨b, hb, ⟨χ.trans ψ⟩⟩

private theorem dense_cover (G : Graph) (hc : edgeCount G = 14) :
    ∃ a ∈ dense, Nonempty (G ≃g graph a) := by
  classical
  have halls : edgeCount (⊤ : Graph) = 21 := by
    rw [edgeCount_eq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  have hs := edgeCount_disj (G := G) (H := Gᶜ) disjoint_compl_right
  rw [sup_compl_eq_top, halls, hc] at hs
  obtain ⟨a, ha, ⟨φ⟩⟩ := sparse_cover 7 (by decide) Gᶜ (by omega)
  have e : G ≃g (graph a)ᶜ := by
    refine ⟨φ.toEquiv, ?_⟩
    intro x y
    change (φ x ≠ φ y ∧ ¬ (graph a).Adj (φ x) (φ y)) ↔ _
    rw [φ.map_rel_iff]
    simp only [SimpleGraph.compl_adj, ne_eq, φ.injective.eq_iff]
    have hn := fun h : G.Adj x y => h.ne
    tauto
  rw [graph_compl] at e
  exact ⟨2097151 ^^^ a, List.mem_map.mpr ⟨a, ha, rfl⟩, ⟨e⟩⟩

private theorem transport {G H G' H' : Graph} (g : G ≃g G') (h : H ≃g H')
    (hs : TwoSplit G' H') : TwoSplit G H := by
  obtain ⟨A,B,C,D,ha,hb,hd₀,hd₁,⟨p⟩,⟨q⟩⟩ := hs
  have pull (A B G G' : Graph) (e : G ≃g G') (he : A ⊔ B = G') :
      A.comap e ⊔ B.comap e = G := by
    ext x y
    change (A ⊔ B).Adj (e x) (e y) ↔ G.Adj x y
    rw [he, e.map_rel_iff]
  have disj (A B : Graph) (e : V → V) (hd : Disjoint A B) :
      Disjoint (A.comap e) (B.comap e) := by
    rw [SimpleGraph.disjoint_left] at hd ⊢
    exact fun x y => hd (e x) (e y)
  have congr (A C : Graph) (p : A ≃g C) (e f : V ≃ V) :
      A.comap e ≃g C.comap f := by
    refine ⟨(e.trans p.toEquiv).trans f.symm, ?_⟩
    intro x y
    simp [p.map_rel_iff]
  exact ⟨A.comap g, B.comap g, C.comap h, D.comap h,
    pull _ _ _ _ g ha, pull _ _ _ _ h hb, disj _ _ _ hd₀, disj _ _ _ hd₁,
    ⟨congr _ _ p g.toEquiv h.toEquiv⟩, ⟨congr _ _ q g.toEquiv h.toEquiv⟩⟩

private theorem sup0 (a : Fin 0 → Graph) : (⨆ i, a i) = ⊥ := by
  ext x y
  rw [SimpleGraph.iSup_adj]
  exact ⟨fun ⟨i,_⟩ => Fin.elim0 i, False.elim⟩

private theorem sup1 (a : Fin 1 → Graph) : (⨆ i, a i) = a 0 := by
  ext x y
  rw [SimpleGraph.iSup_adj]
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    exact hi
  · exact fun h => ⟨0,h⟩

private theorem sup2 (a : Fin 2 → Graph) : (⨆ i, a i) = a 0 ⊔ a 1 := by
  ext x y
  rw [SimpleGraph.iSup_adj]
  change (∃ i, (a i).Adj x y) ↔ (a 0).Adj x y ∨ (a 1).Adj x y
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact .inl hi
    · exact .inr hi
  · rintro (h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

private theorem two_of_equidecomp {G H : Graph} {r : ℕ} (hr : r ≤ 2)
    (h : Equidecomp r G H) : TwoSplit G H := by
  obtain ⟨A,B,hA,hB,hAd,hBd,hI⟩ := h
  interval_cases r
  · have hg : G = ⊥ := by simpa only [sup0] using hA.symm
    have hh : H = ⊥ := by simpa only [sup0] using hB.symm
    rw [hg, hh]
    exact ⟨⊥,⊥,⊥,⊥,by simp,by simp,by simp,by simp,
      ⟨SimpleGraph.Iso.refl⟩,⟨SimpleGraph.Iso.refl⟩⟩
  · exact ⟨A 0,⊥,B 0,⊥,by simpa [sup1] using hA,
      by simpa [sup1] using hB,by simp,by simp,hI 0,⟨SimpleGraph.Iso.refl⟩⟩
  · exact ⟨A 0,A 1,B 0,B 1,by simpa [sup2] using hA,
      by simpa [sup2] using hB,hAd (by decide : (0 : Fin 2) ≠ 1),
      hBd (by decide : (0 : Fin 2) ≠ 1),hI 0,hI 1⟩

private theorem equidecomp_of_two {G H : Graph} (h : TwoSplit G H) : Equidecomp 2 G H := by
  obtain ⟨A,B,C,D,ha,hb,hd₀,hd₁,h₀,h₁⟩ := h
  refine ⟨![A,B],![C,D], ?_, ?_, ?_, ?_, ?_⟩
  · simpa [sup2] using ha
  · simpa [sup2] using hb
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hd₀.symm]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hd₁.symm]
  · intro i
    fin_cases i <;> assumption

private theorem upper14 : f 7 14 ≤ 2 := by
  classical
  apply csSup_le'
  rintro n ⟨G,H,hG,hH,rfl⟩
  obtain ⟨a,ha,⟨g⟩⟩ := dense_cover G hG
  obtain ⟨b,hb,⟨h⟩⟩ := dense_cover H hH
  exact csInf_le (OrderBot.bddBelow _) (equidecomp_of_two (transport g h (dense_split a b ha hb)))

private def odds (G : Graph) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun x => Odd (G.degree x)

private theorem odds_iso {G H : Graph} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : (odds G).card = (odds H).card := by
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    simp only [odds, mem_filter, mem_univ, true_and] at hx ⊢
    rwa [e.degree_eq]
  · exact fun _ _ _ _ h => e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply _⟩
    simp only [odds, mem_filter, mem_univ, true_and] at hy ⊢
    rwa [e.symm.degree_eq]

private theorem degree_add {A B : Graph} [DecidableRel A.Adj] [DecidableRel B.Adj]
    [DecidableRel (A ⊔ B).Adj] (hd : Disjoint A B) (x : V) :
    (A ⊔ B).degree x = A.degree x + B.degree x := by
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_sup_of_disjoint x hd,
    Finset.card_disjUnion]

private theorem no_two_of_parity {G H : Graph} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : ∀ x, G.degree x = 0 ∨ Odd (G.degree x))
    (hcard : (odds G).card = 6) (hH : ∀ x, Even (H.degree x)) : ¬ TwoSplit G H := by
  classical
  rintro ⟨A,B,C,D,rfl,rfl,hd₀,hd₁,⟨p⟩,⟨q⟩⟩
  have ha : ∀ x, (A ⊔ B).degree x = 0 ∨ Odd ((A ⊔ B).degree x) := hG
  have hh : ∀ x, Even ((C ⊔ D).degree x) := hH
  have hab : odds (A ⊔ B) = odds A ∪ odds B := by
    ext x
    have h := ha x
    rw [degree_add hd₀] at h
    simp only [odds, Finset.mem_union, mem_filter, mem_univ, true_and, degree_add hd₀]
    simp only [Nat.odd_iff] at h ⊢
    omega
  have hdab : Disjoint (odds A) (odds B) := by
    rw [Finset.disjoint_left]
    intro x
    have h := ha x
    rw [degree_add hd₀] at h
    simp only [odds, mem_filter, mem_univ, true_and, Nat.odd_iff]
    simp only [Nat.odd_iff] at h
    omega
  have hcd : odds C = odds D := by
    ext x
    have h := hh x
    rw [degree_add hd₁] at h
    simp only [odds, mem_filter, mem_univ, true_and, Nat.odd_iff]
    simp only [Nat.even_iff] at h
    omega
  have hp := odds_iso p
  have hq := odds_iso q
  have he : Even (odds A).card := A.even_card_odd_degree_vertices
  have hc : (odds (A ⊔ B)).card = 6 := hcard
  rw [hab, Finset.card_union_of_disjoint hdab] at hc
  rw [hcd] at hp
  rw [Nat.even_iff] at he
  omega

private theorem lower_bound {G H : Graph} {m : ℕ} (hg : edgeCount G = m) (hh : edgeCount H = m)
    (he : ∃ r, Equidecomp r G H) (hn : ¬ TwoSplit G H) : 3 ≤ f 7 m := by
  classical
  have hb : BddAbove {e : ℕ | ∃ A B : Graph,
      edgeCount A = m ∧ edgeCount B = m ∧ eps A B = e} := by
    apply Set.Finite.bddAbove
    refine (Set.finite_range fun ab : Graph × Graph => eps ab.1 ab.2).subset ?_
    rintro z ⟨A,B,_,_,rfl⟩
    exact ⟨(A,B),rfl⟩
  apply le_trans ?_ (le_csSup hb ⟨G,H,hg,hh,rfl⟩)
  by_contra! hl
  have hm : Equidecomp (eps G H) G H := Nat.sInf_mem he
  exact hn (two_of_equidecomp (by omega) hm)

private theorem verified_pieces {r : ℕ} (a b : ℕ) (l m π : Fin r → ℕ)
    (hu : ∀ x y, (graph a).Adj x y ↔ ∃ i : Fin r, (graph (l i)).Adj x y)
    (hv : ∀ x y, (graph b).Adj x y ↔ ∃ i : Fin r, (graph (m i)).Adj x y)
    (hd₀ : ∀ i j : Fin r, i ≠ j → l i &&& l j = 0)
    (hd₁ : ∀ i j : Fin r, i ≠ j → m i &&& m j = 0)
    (hp : ∀ i, maps (π i) (l i) (m i)) :
    Equidecomp r (graph a) (graph b) := by
  refine ⟨fun i => graph (l i), fun i => graph (m i), ?_, ?_,
    fun i j h => graph_disj (hd₀ i j h), fun i j h => graph_disj (hd₁ i j h),
    fun i => ⟨isoOfMaps (hp i)⟩⟩
  · ext x y
    simpa only [SimpleGraph.iSup_adj] using (hu x y).symm
  · ext x y
    simpa only [SimpleGraph.iSup_adj] using (hv x y).symm

private theorem final_bounds (h₃ : 3 ≤ f 7 3) (h₁₅ : 3 ≤ f 7 15) :
    ¬ ∃ k : ℕ, k ≤ (7 : ℕ).choose 2 ∧
      MonotoneOn (f 7) (Set.Icc 0 k) ∧ AntitoneOn (f 7) (Set.Icc k ((7 : ℕ).choose 2)) := by
  rintro ⟨k,hk,hm,ha⟩
  have c : (7 : ℕ).choose 2 = 21 := by decide
  have hu := upper14
  by_cases h : 14 ≤ k
  · have hi := hm (show 3 ∈ Set.Icc 0 k from ⟨by decide, by omega⟩)
      (show 14 ∈ Set.Icc 0 k from ⟨by decide, h⟩) (by decide)
    omega
  · have hi := ha (show 14 ∈ Set.Icc k ((7 : ℕ).choose 2) from ⟨by omega, by decide⟩)
      (show 15 ∈ Set.Icc k ((7 : ℕ).choose 2) from ⟨by omega, by decide⟩) (by decide)
    omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lower3 : 3 ≤ f 7 3 := by
  have hg : edgeCount (graph 2320) = 3 := by rw [edgeCount_eq]; decide
  have hh : edgeCount (graph 67) = 3 := by rw [edgeCount_eq]; decide
  refine lower_bound hg hh ⟨3, ?_⟩ (no_two_of_parity (by decide) (by decide) (by decide))
  exact verified_pieces 2320 67 ![16, 256, 2048] ![1, 2, 64] ![736239, 796251, 800289]
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem lower15 : 3 ≤ f 7 15 := by
  have hg : edgeCount (graph 375775) = 15 := by rw [edgeCount_eq]; decide
  have hh : edgeCount (graph 259903) = 15 := by rw [edgeCount_eq]; decide
  refine lower_bound hg hh ⟨15, ?_⟩ (no_two_of_parity (by decide) (by decide) (by decide))
  exact verified_pieces 375775 259903 ![1, 2, 4, 8, 16, 64, 128, 256, 512, 2048, 4096, 8192, 32768, 65536, 262144] ![1, 2, 4, 8, 16, 32, 256, 512, 1024, 4096, 8192, 16384, 32768, 65536, 131072] ![800667, 800667, 800667, 800667, 800667, 663657, 798609, 786261, 699825, 798609, 786261, 699825, 800667, 800667, 697767]
    (by decide) (by decide) (by decide) (by decide) (by decide)

end OMA.P_mo_96576

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96576.main) := by
  intro h
  exact OMA.P_mo_96576.final_bounds OMA.P_mo_96576.lower3 OMA.P_mo_96576.lower15 (h 7)
