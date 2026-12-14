import Mathlib

/-!
# Homogeneity of finite simple groups

Source: https://mathoverflow.net/questions/433449
Credit: @sebastianbachmaier

The whole post (MathOverflow 433449, from the public data dump; the page had no answer when its
answer count was read through the public API on 30 November 2026) reads:
  According to A complete classification of finite homogeneous groups, the finite simple groups
  $G$ which are homogeneous (meaning every isomorphism between subgroups extends to an
  automorphism of $G$) are precisely all of the Abelian cases plus the two smallest non-Abelian
  cases.
  Out of the remaining groups, I wondered which came closest, in the sense of the fraction of all
  isomorphisms between the group's subgroups that extend to automorphisms of it. I have termed
  this the group's homogeneity.
  Question: is there a highest possible value the homogeneity of a finite simple group can take
  on while remaining less than one? If so, which group or groups achieve it?

What is stated: the affirmative answer to the first question: among the values less than 1 of
the homogeneity of finite simple groups there is a largest one, that is, some finite simple group
G₀ with homogeneity less than 1 has homogeneity at least that of every finite simple group with
homogeneity less than 1.

What is not stated: the follow-up question, which group or groups achieve the largest value.

Reading choices:
* The isomorphisms between the group's subgroups are the triples (H, K, φ) with H and K
  subgroups of G and φ a group isomorphism from H onto K. All ordered pairs (H, K) are counted,
  H = K and the trivial subgroup included, and each isomorphism once. Such a φ extends to an
  automorphism of G if some automorphism α of G satisfies α(h) = φ(h) for all h in H.
* The homogeneity of a finite group G is the number of such triples whose isomorphism extends,
  divided by the number of all such triples, a rational number in (0, 1] (the identity of the
  trivial subgroup always extends).
* Finite simple groups include the cyclic groups of prime order; they have homogeneity 1 and are
  excluded by the condition 'less than one'. Groups are taken in `Type`.

Not known to me whether the answer is yes or no.
-/

namespace OMA.S_mo_433449

/-- The isomorphisms between subgroups of `G`: triples `(H, K, φ)` with `φ : H ≃* K`. -/
abbrev SubIso (G : Type) [Group G] : Type :=
  Σ (H : Subgroup G) (K : Subgroup G), H ≃* K

/-- The isomorphism `t = (H, K, φ)` extends to an automorphism of `G`. -/
def Extends {G : Type} [Group G] (t : SubIso G) : Prop :=
  ∃ α : G ≃* G, ∀ h : t.1, α (h : G) = (t.2.2 h : G)

/-- The homogeneity of `G`: the fraction of all isomorphisms between subgroups of `G` that extend
to automorphisms of `G`. -/
noncomputable def homogeneity (G : Type) [Group G] : ℚ :=
  (Nat.card {t : SubIso G // Extends t} : ℚ) / (Nat.card (SubIso G) : ℚ)

/-- Among the values less than `1` of the homogeneity of finite simple groups there is a largest
one. -/
theorem main :
    ∃ (G₀ : Type) (_ : Group G₀), Finite G₀ ∧ IsSimpleGroup G₀ ∧ homogeneity G₀ < 1 ∧
      ∀ (G : Type) [Group G], Finite G → IsSimpleGroup G → homogeneity G < 1 →
        homogeneity G ≤ homogeneity G₀ := by
  sorry

end OMA.S_mo_433449
