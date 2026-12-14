import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9

-- Reduction Green14.W_3_15.R2.H2.R2.H2.R9.H4.R9 of step Green14.W_3_15.R2.H2.R2.H2.R9.H4
-- Credit: @wqty123

/-!
# Reduction Green14.W_3_15.R2.H2.R2.H2.R9.H4.R9

Balanced finite-case decomposition of a W(3,15) cell-cube propagation subtree.
Each child is itself a compact cube proposition; leaves are small enough for lane-parallel kernel certificates.
Generated mechanically.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H4_R9

def H1 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=true→c 106=false→c 118=false→c 94=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H2 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=true→c 106=false→c 118=false→c 94=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H3 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=true→c 106=false→c 118=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H4 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=true→c 106=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9.H4 := by
  intro h1 h2 h3 h4 c l0 l1 l2 l3 noRed noBlue
  cases hp106 : c 106
  · cases hp118 : c 118
    · cases hp94 : c 94
      · exact h1 c l0 l1 l2 l3 hp106 hp118 hp94 noRed noBlue
      · exact h2 c l0 l1 l2 l3 hp106 hp118 hp94 noRed noBlue
    · exact h3 c l0 l1 l2 l3 hp106 hp118 noRed noBlue
  · exact h4 c l0 l1 l2 l3 hp106 noRed noBlue

end OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H4_R9
