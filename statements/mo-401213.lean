import Mathlib

/-!
# A signed column interpretation of the Weyl dimension numerator

Source: https://mathoverflow.net/questions/401213
Credit: @strickvl

Use the Weyl product in the question. At rank r=n-1 the exponent for the
variable of column height i (1-based) is i(n-i)+1. A support records distinct
nonempty proper columns in tableau order. Its positive multiplicities give a
semistandard tableau. At each color choose an auxiliary subset of the unused
slots. Its cardinality determines both the exponent and the sign.
The first conclusion proves that the Weyl dimensions are integers, hence the
integer-valued coefficient used in the formal series is exact.
-/

namespace OMA.S_mo_401213

namespace FlagWeyl
noncomputable section
open Finset

abbrev Interval (r : ℕ) := {p : Fin r × Fin r // p.1 ≤ p.2}

def cells {r : ℕ} (I : Interval r) := Icc I.val.1 I.val.2

def weyl {r : ℕ} (m : Fin r → ℕ) : ℚ :=
  ∏ I : Interval r, ((∑ i ∈ cells I, (m i : ℚ)) + (cells I).card) / (cells I).card

end
end FlagWeyl

namespace FlagColumns
noncomputable section


abbrev Column (n : ℕ) := {s : Finset (Fin n) // 0 < s.card ∧ s.card < n}

abbrev Fixed (n i : ℕ) := Fin i ↪o Fin n

def entries {n : ℕ} (c : Column n) : Fixed n c.val.card :=
  c.val.orderEmbOfFin rfl

def Before {n : ℕ} (a b : Column n) : Prop :=
  ∃ h : b.val.card ≤ a.val.card, ∀ j : Fin b.val.card,
    entries a (Fin.castLE h j) ≤ entries b j

def color {n : ℕ} (a : Column n) : Fin (n-1) :=
  ⟨a.val.card-1,by have h := a.property; omega⟩

noncomputable def supports (n : ℕ) : Finset (Finset (Column n)) := by
  classical
  exact Finset.univ.powerset.filter fun C =>
    ∀ a ∈ C, ∀ b ∈ C, Before a b ∨ Before b a

end
end FlagColumns

namespace FlagChains
noncomputable section
open Finset
variable {α ι : Type*} [DecidableEq ι] [Fintype ι]

def fiber (color : α → ι) (C : Finset α) (i : ι) := C.filter (fun a => color a = i)

def profile (color : α → ι) (C : Finset α) (i : ι) := (fiber color C i).card

def Repeats (β : Type*) [Fintype β] (m : ℕ) := {f : β → ℕ // (∑ j, (f j + 1)) = m}

abbrev Multichain (S : Finset (Finset α)) (color : α → ι) (m : ι → ℕ) :=
  (C : ↥S) × ((i : ι) → Repeats (↥(fiber color C.val i)) (m i))

end
end FlagChains

namespace FlagAnswer
noncomputable section
open Finset FlagColumns

def power {r : ℕ} (i : Fin r) := (i.val+1)*(r-i.val)+1

def series (r : ℕ) : MvPowerSeries (Fin r) ℤ :=
  fun d => ⌊FlagWeyl.weyl (fun i => d i)⌋

def cleared (r : ℕ) : MvPowerSeries (Fin r) ℤ :=
  (∏ i : Fin r, (1-MvPowerSeries.X i)^power i) * series r

end
end FlagAnswer

open Finset FlagColumns

theorem main :
    (∀ (r : ℕ) (m : Fin r → ℕ), (Nat.card (FlagChains.Multichain
      (supports (r+1)) color m) : ℚ) = FlagWeyl.weyl m) ∧
    (∀ (r : ℕ) (d : Fin r →₀ ℕ), (FlagAnswer.cleared r).coeff d =
      ∑ C ∈ supports (r+1),
        ∑ A : (i : Fin r) → Finset (Fin (FlagAnswer.power i - FlagChains.profile color C i)),
          if (∀ i, d i = FlagChains.profile color C i + (A i).card) then
            (-1:ℤ)^(∑ i, (A i).card) else 0) := by
  sorry

end OMA.S_mo_401213
