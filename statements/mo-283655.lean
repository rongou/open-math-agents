import Mathlib.GroupTheory.PresentedGroup

/-!
# Splitting of the Fundamental Group of a Polygon of Groups (MO-283655)

Formalization of the splitting of the fundamental group of a polygon of groups
($n$-gon with $n \ge 4$) along an internal cutting segment connecting two
non-adjacent edges so that at least two vertices lie on each side (Dani Wise,
*The Residual Finiteness of Negatively Curved Polygons of Finite Groups*;
Gersten–Stallings / Bridson–Haefliger):

1. **General Amalgamated Free Product Embedding & Normal Form**:
   For any groups $A, B, C$ and injective homomorphisms $f_A : C \to^* A$ and
   $f_B : C \to^* B$, the canonical inclusions $\iota_A : A \to^* A *_C B$ and
   $\iota_B : B \to^* A *_C B$ are injective, satisfy the exact intersection
   property $\mathrm{im}(\iota_A) \cap \mathrm{im}(\iota_B) = \mathrm{im}(\iota_A \circ f_A)$,
   and map every nonempty alternating word with letters in
   $(A \setminus \mathrm{im}(f_A))$ and $(B \setminus \mathrm{im}(f_B))$ to a
   nontrivial element.
2. **Polygon-of-Groups Splitting Theorem ($n \ge 4$, $2 \le r \le n - 2$)**:
   For any $n$-gon of groups $\mathcal{P}$ satisfying the local vertex
   intersection condition $\mathrm{im}(\beta_i) \cap \mathrm{im}(\alpha_{i+1}) =
   \mathrm{im}(\beta_i \circ \gamma_i)$ (which holds for every non-positively
   curved Gersten–Stallings polygon of groups) and any cut along edges $p$ and
   $q = p + r \pmod n$ leaving $r \ge 2$ vertices on one side and $n - r \ge 2$
   vertices on the other, the boundary amalgam $C = E_p *_F E_q$ injects into
   both half-polygon arc groups $\Pi(\mathcal{L})$ and $\Pi(\mathcal{R})$, the
   fundamental group $\pi_1(\mathcal{P})$ splits canonically as
   $$\pi_1(\mathcal{P}) \simeq^* \Pi(\mathcal{L}) *_{E_p *_F E_q} \Pi(\mathcal{R}),$$
   and $\Pi(\mathcal{L})$, $\Pi(\mathcal{R})$, $E_p *_F E_q$, and every vertex
   group $G_i$ inject into $\pi_1(\mathcal{P})$.
3. **Sharpness of the $\ge 2$-Vertices-per-Side Condition**:
   When a side contains only $1$ vertex ($r = 1$), the vertex intersection
   condition $\mathrm{im}(\beta) \cap \mathrm{im}(\alpha) = \mathrm{im}(\gamma)$
   does not suffice for $E_L *_F E_R \to G_0$ to be injective.
-/

namespace OMA.S_mo_283655

/-- Cyclic successor on `Fin n`. -/
def finNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)⟩

/-- Cyclic shift by `k` steps on `Fin n`. -/
def finShift {n : ℕ} (p : Fin n) (k : ℕ) : Fin n :=
  ⟨(p.1 + k) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le p.1) p.2)⟩

/-- Defining relations for the amalgamated free product $A *_C B$. -/
def amalgRels (A B C : Type) [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) : Set (FreeGroup (A ⊕ B)) :=
  { r |
    (∃ a₁ a₂ : A,
      r = FreeGroup.of (.inl a₁) * FreeGroup.of (.inl a₂) *
          (FreeGroup.of (.inl (a₁ * a₂)))⁻¹) ∨
    (∃ b₁ b₂ : B,
      r = FreeGroup.of (.inr b₁) * FreeGroup.of (.inr b₂) *
          (FreeGroup.of (.inr (b₁ * b₂)))⁻¹) ∨
    (∃ c : C,
      r = FreeGroup.of (.inl (fA c)) * (FreeGroup.of (.inr (fB c)))⁻¹) }

/-- The amalgamated free product $A *_C B$. -/
abbrev AmalgProd (A B C : Type) [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) : Type :=
  PresentedGroup (amalgRels A B C fA fB)

/-- Alternating word predicate: consecutive letters come from opposite sides
and every letter lies outside the amalgamated subgroup. -/
def IsAlternating {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) : List (A ⊕ B) → Prop
  | [] => True
  | [.inl a] => ∀ c : C, fA c ≠ a
  | [.inr b] => ∀ c : C, fB c ≠ b
  | .inl a :: .inr b :: rest =>
      (∀ c : C, fA c ≠ a) ∧ IsAlternating fA fB (.inr b :: rest)
  | .inr b :: .inl a :: rest =>
      (∀ c : C, fB c ≠ b) ∧ IsAlternating fA fB (.inl a :: rest)
  | .inl _ :: .inl _ :: _ => False
  | .inr _ :: .inr _ :: _ => False

/-- Evaluation of a list of letters in `A ⊕ B` inside `AmalgProd A B C fA fB`. -/
def evalAmalgWord {A B C : Type} [Group A] [Group B] [Group C]
    (fA : C →* A) (fB : C →* B) (w : List (A ⊕ B)) : AmalgProd A B C fA fB :=
  (w.map (PresentedGroup.of (rels := amalgRels A B C fA fB))).prod

/-- An $n$-gon of groups with face group `F`, edge groups `E i`, vertex groups
`G i`, injective structure homomorphisms, face-edge-vertex commutativity, and
the local vertex intersection condition
$\mathrm{im}(\beta_i) \cap \mathrm{im}(\alpha_{i+1}) = \mathrm{im}(\beta_i \circ \gamma_i)$. -/
structure PolygonOfGroups (n : ℕ) (F : Type) [Group F]
    (E : Fin n → Type) [∀ i, Group (E i)]
    (G : Fin n → Type) [∀ i, Group (G i)] where
  γ : ∀ i : Fin n, F →* E i
  γ_inj : ∀ i, Function.Injective (γ i)
  α : ∀ i : Fin n, E i →* G i
  α_inj : ∀ i, Function.Injective (α i)
  β : ∀ i : Fin n, E i →* G (finNext i)
  β_inj : ∀ i, Function.Injective (β i)
  comm : ∀ (i : Fin n) (x : F), β i (γ i x) = α (finNext i) (γ (finNext i) x)
  inter : ∀ (i : Fin n) (a : E i) (b : E (finNext i)),
    β i a = α (finNext i) b → ∃ x : F, γ i x = a ∧ γ (finNext i) x = b

/-- Defining relations for the fundamental group (colimit) of a polygon of groups. -/
def polygonRels {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) : Set (FreeGroup (Σ i : Fin n, G i)) :=
  { r |
    (∃ (i : Fin n) (g₁ g₂ : G i),
      r = FreeGroup.of ⟨i, g₁⟩ * FreeGroup.of ⟨i, g₂⟩ *
          (FreeGroup.of ⟨i, g₁ * g₂⟩)⁻¹) ∨
    (∃ (i : Fin n) (e : E i),
      r = FreeGroup.of ⟨i, P.α i e⟩ * (FreeGroup.of ⟨finNext i, P.β i e⟩)⁻¹) }

/-- Fundamental group $\pi_1(\mathcal{P})$ of an $n$-gon of groups. -/
abbrev PolygonFundGroup {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) : Type :=
  PresentedGroup (polygonRels P)

/-- Defining relations for the fundamental group of a linear arc of `r` vertices
starting at vertex `finShift p 1` and ending at vertex `finShift p r`. -/
def arcRels {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ) :
    Set (FreeGroup (Σ j : Fin r, G (finShift p (j.1 + 1)))) :=
  { w |
    (∃ (j : Fin r) (g₁ g₂ : G (finShift p (j.1 + 1))),
      w = FreeGroup.of ⟨j, g₁⟩ * FreeGroup.of ⟨j, g₂⟩ *
          (FreeGroup.of ⟨j, g₁ * g₂⟩)⁻¹) ∨
    (∃ (j : Fin r) (hj : j.1 + 1 < r) (e : E (finShift p (j.1 + 1))),
      w = FreeGroup.of ⟨j, P.α (finShift p (j.1 + 1)) e⟩ *
          (FreeGroup.of ⟨⟨j.1 + 1, hj⟩,
            cast (congrArg G (by
              ext
              simp only [finNext, finShift]
              rw [Nat.mod_add_mod, Nat.add_assoc]))
              (P.β (finShift p (j.1 + 1)) e)⟩)⁻¹) }

/-- Fundamental group of the half-polygon arc of `r` vertices following edge `p`. -/
abbrev ArcFundGroup {n : ℕ} {F : Type} [Group F]
    {E : Fin n → Type} [∀ i, Group (E i)]
    {G : Fin n → Type} [∀ i, Group (G i)]
    (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ) : Type :=
  PresentedGroup (arcRels P p r)

/-- Main theorem for MO-283655:
1. General amalgamated free product embedding, exact intersection, and
   nontriviality of alternating words.
2. Splitting of the fundamental group of an $n$-gon of groups ($n \ge 4$) along
   an internal cutting segment leaving $r \ge 2$ and $n - r \ge 2$ vertices on
   the two sides: $\pi_1(\mathcal{P}) \simeq^* \Pi(\mathcal{L}) *_{E_p *_F E_q} \Pi(\mathcal{R})$
   with injective boundary amalgam, half-polygon, and vertex-group inclusions.
3. Sharpness of the $\ge 2$-vertices-per-side condition at $r = 1$. -/
theorem main :
    (∀ (A B C : Type) [Group A] [Group B] [Group C]
      (fA : C →* A) (fB : C →* B),
      Function.Injective fA → Function.Injective fB →
      ∃ (ιA : A →* AmalgProd A B C fA fB) (ιB : B →* AmalgProd A B C fA fB),
        (∀ a : A, ιA a = PresentedGroup.of (.inl a)) ∧
        (∀ b : B, ιB b = PresentedGroup.of (.inr b)) ∧
        Function.Injective ιA ∧
        Function.Injective ιB ∧
        (∀ (a : A) (b : B), ιA a = ιB b → ∃ c : C, fA c = a ∧ fB c = b) ∧
        (∀ w : List (A ⊕ B), w ≠ [] → IsAlternating fA fB w →
          evalAmalgWord fA fB w ≠ 1)) ∧
    (∀ (n : ℕ) (F : Type) [Group F]
      (E : Fin n → Type) [∀ i, Group (E i)]
      (G : Fin n → Type) [∀ i, Group (G i)]
      (P : PolygonOfGroups n F E G) (p : Fin n) (r : ℕ)
      (hn : 4 ≤ n) (hr1 : 2 ≤ r) (hr2 : r + 2 ≤ n),
      let q := finShift p r
      let C := AmalgProd (E p) (E q) F (P.γ p) (P.γ q)
      let L := ArcFundGroup P p r
      let R := ArcFundGroup P q (n - r)
      ∃ (ιL : C →* L) (ιR : C →* R)
        (toPolyL : L →* PolygonFundGroup P) (toPolyR : R →* PolygonFundGroup P)
        (e : PolygonFundGroup P ≃* AmalgProd L R C ιL ιR),
        (∀ a : E p,
          ιL (PresentedGroup.of (.inl a)) =
            PresentedGroup.of ⟨⟨0, by omega⟩, P.β p a⟩) ∧
        (∀ b : E q,
          ιL (PresentedGroup.of (.inr b)) =
            PresentedGroup.of ⟨⟨r - 1, by omega⟩,
              cast (congrArg G (by
                ext
                simp only [q, finShift]
                have : r - 1 + 1 = r := by omega
                rw [this])) (P.α q b)⟩) ∧
        (∀ a : E p,
          ιR (PresentedGroup.of (.inl a)) =
            PresentedGroup.of ⟨⟨n - r - 1, by omega⟩,
              cast (congrArg G (by
                ext
                simp only [q, finShift]
                rw [Nat.mod_add_mod, Nat.add_assoc]
                have : r + (n - r - 1 + 1) = n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt p.2])) (P.α p a)⟩) ∧
        (∀ b : E q,
          ιR (PresentedGroup.of (.inr b)) =
            PresentedGroup.of ⟨⟨0, by omega⟩, P.β q b⟩) ∧
        Function.Injective ιL ∧
        Function.Injective ιR ∧
        Function.Injective toPolyL ∧
        Function.Injective toPolyR ∧
        (∀ x : L, e (toPolyL x) = PresentedGroup.of (.inl x)) ∧
        (∀ y : R, e (toPolyR y) = PresentedGroup.of (.inr y)) ∧
        (∀ (i : Fin n),
          Function.Injective (fun g : G i =>
            PresentedGroup.of (rels := polygonRels P) ⟨i, g⟩))) ∧
    (∃ (G₀ EL ER F : Type) (_ : Group G₀) (_ : Group EL) (_ : Group ER) (_ : Group F)
      (γL : F →* EL) (γR : F →* ER) (βL : EL →* G₀) (αR : ER →* G₀)
      (ψ : AmalgProd EL ER F γL γR →* G₀),
      Function.Injective γL ∧ Function.Injective γR ∧
      Function.Injective βL ∧ Function.Injective αR ∧
      (∀ x : F, βL (γL x) = αR (γR x)) ∧
      (∀ (a : EL) (b : ER), βL a = αR b → ∃ x : F, γL x = a ∧ γR x = b) ∧
      (∀ a : EL, ψ (PresentedGroup.of (.inl a)) = βL a) ∧
      (∀ b : ER, ψ (PresentedGroup.of (.inr b)) = αR b) ∧
      ¬ Function.Injective ψ) := by
  sorry

end OMA.S_mo_283655
