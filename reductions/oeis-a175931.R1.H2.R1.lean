import OMAReductions.R_oeis_a175931_R1
import Mathlib

/-
  Every m with 4090 ≤ m ≤ 4239 has two distinct u < m/2 with 6u ± 1 and 6(m - u) ± 1 all prime.
  The leftover is every m > 4239.
-/

namespace OMA.R_oeis_a175931_R1_H2_R1

private theorem exists_4090 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4090 ∧ 2*v < 4090 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4090-u)-1).Prime ∧ (6*(4090-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4090-v)-1).Prime ∧ (6*(4090-v)+1).Prime :=
  ⟨72, 247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4091 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4091 ∧ 2*v < 4091 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4091-u)-1).Prime ∧ (6*(4091-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4091-v)-1).Prime ∧ (6*(4091-v)+1).Prime :=
  ⟨143, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4092 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4092 ∧ 2*v < 4092 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4092-u)-1).Prime ∧ (6*(4092-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4092-v)-1).Prime ∧ (6*(4092-v)+1).Prime :=
  ⟨30, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4093 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4093 ∧ 2*v < 4093 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4093-u)-1).Prime ∧ (6*(4093-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4093-v)-1).Prime ∧ (6*(4093-v)+1).Prime :=
  ⟨23, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4094 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4094 ∧ 2*v < 4094 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4094-u)-1).Prime ∧ (6*(4094-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4094-v)-1).Prime ∧ (6*(4094-v)+1).Prime :=
  ⟨32, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4095 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4095 ∧ 2*v < 4095 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4095-u)-1).Prime ∧ (6*(4095-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4095-v)-1).Prime ∧ (6*(4095-v)+1).Prime :=
  ⟨25, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4096 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4096 ∧ 2*v < 4096 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4096-u)-1).Prime ∧ (6*(4096-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4096-v)-1).Prime ∧ (6*(4096-v)+1).Prime :=
  ⟨313, 543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4097 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4097 ∧ 2*v < 4097 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4097-u)-1).Prime ∧ (6*(4097-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4097-v)-1).Prime ∧ (6*(4097-v)+1).Prime :=
  ⟨170, 215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4098 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4098 ∧ 2*v < 4098 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4098-u)-1).Prime ∧ (6*(4098-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4098-v)-1).Prime ∧ (6*(4098-v)+1).Prime :=
  ⟨175, 325, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4099 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4099 ∧ 2*v < 4099 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4099-u)-1).Prime ∧ (6*(4099-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4099-v)-1).Prime ∧ (6*(4099-v)+1).Prime :=
  ⟨172, 217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4100 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4100 ∧ 2*v < 4100 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4100-u)-1).Prime ∧ (6*(4100-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4100-v)-1).Prime ∧ (6*(4100-v)+1).Prime :=
  ⟨30, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4101 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4101 ∧ 2*v < 4101 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4101-u)-1).Prime ∧ (6*(4101-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4101-v)-1).Prime ∧ (6*(4101-v)+1).Prime :=
  ⟨373, 688, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4102 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4102 ∧ 2*v < 4102 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4102-u)-1).Prime ∧ (6*(4102-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4102-v)-1).Prime ∧ (6*(4102-v)+1).Prime :=
  ⟨32, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4103 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4103 ∧ 2*v < 4103 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4103-u)-1).Prime ∧ (6*(4103-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4103-v)-1).Prime ∧ (6*(4103-v)+1).Prime :=
  ⟨33, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4104 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4104 ∧ 2*v < 4104 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4104-u)-1).Prime ∧ (6*(4104-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4104-v)-1).Prime ∧ (6*(4104-v)+1).Prime :=
  ⟨147, 177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4105 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4105 ∧ 2*v < 4105 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4105-u)-1).Prime ∧ (6*(4105-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4105-v)-1).Prime ∧ (6*(4105-v)+1).Prime :=
  ⟨87, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4106 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4106 ∧ 2*v < 4106 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4106-u)-1).Prime ∧ (6*(4106-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4106-v)-1).Prime ∧ (6*(4106-v)+1).Prime :=
  ⟨268, 333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4107 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4107 ∧ 2*v < 4107 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4107-u)-1).Prime ∧ (6*(4107-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4107-v)-1).Prime ∧ (6*(4107-v)+1).Prime :=
  ⟨45, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4108 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4108 ∧ 2*v < 4108 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4108-u)-1).Prime ∧ (6*(4108-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4108-v)-1).Prime ∧ (6*(4108-v)+1).Prime :=
  ⟨38, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4109 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4109 ∧ 2*v < 4109 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4109-u)-1).Prime ∧ (6*(4109-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4109-v)-1).Prime ∧ (6*(4109-v)+1).Prime :=
  ⟨47, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4110 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4110 ∧ 2*v < 4110 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4110-u)-1).Prime ∧ (6*(4110-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4110-v)-1).Prime ∧ (6*(4110-v)+1).Prime :=
  ⟨40, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4111 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4111 ∧ 2*v < 4111 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4111-u)-1).Prime ∧ (6*(4111-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4111-v)-1).Prime ∧ (6*(4111-v)+1).Prime :=
  ⟨268, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4112 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4112 ∧ 2*v < 4112 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4112-u)-1).Prime ∧ (6*(4112-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4112-v)-1).Prime ∧ (6*(4112-v)+1).Prime :=
  ⟨217, 322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4113 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4113 ∧ 2*v < 4113 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4113-u)-1).Prime ∧ (6*(4113-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4113-v)-1).Prime ∧ (6*(4113-v)+1).Prime :=
  ⟨95, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4114 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4114 ∧ 2*v < 4114 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4114-u)-1).Prime ∧ (6*(4114-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4114-v)-1).Prime ∧ (6*(4114-v)+1).Prime :=
  ⟨52, 247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4115 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4115 ∧ 2*v < 4115 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4115-u)-1).Prime ∧ (6*(4115-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4115-v)-1).Prime ∧ (6*(4115-v)+1).Prime :=
  ⟨45, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4116 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4116 ∧ 2*v < 4116 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4116-u)-1).Prime ∧ (6*(4116-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4116-v)-1).Prime ∧ (6*(4116-v)+1).Prime :=
  ⟨278, 333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4117 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4117 ∧ 2*v < 4117 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4117-u)-1).Prime ∧ (6*(4117-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4117-v)-1).Prime ∧ (6*(4117-v)+1).Prime :=
  ⟨47, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4118 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4118 ∧ 2*v < 4118 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4118-u)-1).Prime ∧ (6*(4118-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4118-v)-1).Prime ∧ (6*(4118-v)+1).Prime :=
  ⟨100, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4119 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4119 ∧ 2*v < 4119 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4119-u)-1).Prime ∧ (6*(4119-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4119-v)-1).Prime ∧ (6*(4119-v)+1).Prime :=
  ⟨147, 192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4120 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4120 ∧ 2*v < 4120 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4120-u)-1).Prime ∧ (6*(4120-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4120-v)-1).Prime ∧ (6*(4120-v)+1).Prime :=
  ⟨58, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4121 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4121 ∧ 2*v < 4121 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4121-u)-1).Prime ∧ (6*(4121-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4121-v)-1).Prime ∧ (6*(4121-v)+1).Prime :=
  ⟨103, 278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4122 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4122 ∧ 2*v < 4122 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4122-u)-1).Prime ∧ (6*(4122-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4122-v)-1).Prime ∧ (6*(4122-v)+1).Prime :=
  ⟨52, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4123 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4123 ∧ 2*v < 4123 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4123-u)-1).Prime ∧ (6*(4123-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4123-v)-1).Prime ∧ (6*(4123-v)+1).Prime :=
  ⟨138, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4124 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4124 ∧ 2*v < 4124 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4124-u)-1).Prime ∧ (6*(4124-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4124-v)-1).Prime ∧ (6*(4124-v)+1).Prime :=
  ⟨242, 542, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4125 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4125 ∧ 2*v < 4125 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4125-u)-1).Prime ∧ (6*(4125-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4125-v)-1).Prime ∧ (6*(4125-v)+1).Prime :=
  ⟨95, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4126 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4126 ∧ 2*v < 4126 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4126-u)-1).Prime ∧ (6*(4126-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4126-v)-1).Prime ∧ (6*(4126-v)+1).Prime :=
  ⟨283, 528, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4127 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4127 ∧ 2*v < 4127 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4127-u)-1).Prime ∧ (6*(4127-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4127-v)-1).Prime ∧ (6*(4127-v)+1).Prime :=
  ⟨170, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4128 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4128 ∧ 2*v < 4128 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4128-u)-1).Prime ∧ (6*(4128-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4128-v)-1).Prime ∧ (6*(4128-v)+1).Prime :=
  ⟨58, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4129 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4129 ∧ 2*v < 4129 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4129-u)-1).Prime ∧ (6*(4129-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4129-v)-1).Prime ∧ (6*(4129-v)+1).Prime :=
  ⟨172, 247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4130 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4130 ∧ 2*v < 4130 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4130-u)-1).Prime ∧ (6*(4130-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4130-v)-1).Prime ∧ (6*(4130-v)+1).Prime :=
  ⟨100, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4131 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4131 ∧ 2*v < 4131 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4131-u)-1).Prime ∧ (6*(4131-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4131-v)-1).Prime ∧ (6*(4131-v)+1).Prime :=
  ⟨348, 578, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4132 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4132 ∧ 2*v < 4132 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4132-u)-1).Prime ∧ (6*(4132-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4132-v)-1).Prime ∧ (6*(4132-v)+1).Prime :=
  ⟨70, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4133 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4133 ∧ 2*v < 4133 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4133-u)-1).Prime ∧ (6*(4133-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4133-v)-1).Prime ∧ (6*(4133-v)+1).Prime :=
  ⟨103, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4134 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4134 ∧ 2*v < 4134 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4134-u)-1).Prime ∧ (6*(4134-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4134-v)-1).Prime ∧ (6*(4134-v)+1).Prime :=
  ⟨72, 177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4135 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4135 ∧ 2*v < 4135 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4135-u)-1).Prime ∧ (6*(4135-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4135-v)-1).Prime ∧ (6*(4135-v)+1).Prime :=
  ⟨268, 325, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4136 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4136 ∧ 2*v < 4136 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4136-u)-1).Prime ∧ (6*(4136-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4136-v)-1).Prime ∧ (6*(4136-v)+1).Prime :=
  ⟨213, 298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4137 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4137 ∧ 2*v < 4137 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4137-u)-1).Prime ∧ (6*(4137-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4137-v)-1).Prime ∧ (6*(4137-v)+1).Prime :=
  ⟨107, 192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4138 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4138 ∧ 2*v < 4138 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4138-u)-1).Prime ∧ (6*(4138-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4138-v)-1).Prime ∧ (6*(4138-v)+1).Prime :=
  ⟨215, 298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4139 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4139 ∧ 2*v < 4139 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4139-u)-1).Prime ∧ (6*(4139-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4139-v)-1).Prime ∧ (6*(4139-v)+1).Prime :=
  ⟨77, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4140 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4140 ∧ 2*v < 4140 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4140-u)-1).Prime ∧ (6*(4140-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4140-v)-1).Prime ∧ (6*(4140-v)+1).Prime :=
  ⟨70, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4141 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4141 ∧ 2*v < 4141 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4141-u)-1).Prime ∧ (6*(4141-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4141-v)-1).Prime ∧ (6*(4141-v)+1).Prime :=
  ⟨298, 448, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4142 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4142 ∧ 2*v < 4142 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4142-u)-1).Prime ∧ (6*(4142-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4142-v)-1).Prime ∧ (6*(4142-v)+1).Prime :=
  ⟨72, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4143 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4143 ∧ 2*v < 4143 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4143-u)-1).Prime ∧ (6*(4143-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4143-v)-1).Prime ∧ (6*(4143-v)+1).Prime :=
  ⟨205, 220, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4144 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4144 ∧ 2*v < 4144 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4144-u)-1).Prime ∧ (6*(4144-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4144-v)-1).Prime ∧ (6*(4144-v)+1).Prime :=
  ⟨172, 217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4145 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4145 ∧ 2*v < 4145 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4145-u)-1).Prime ∧ (6*(4145-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4145-v)-1).Prime ∧ (6*(4145-v)+1).Prime :=
  ⟨278, 355, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4146 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4146 ∧ 2*v < 4146 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4146-u)-1).Prime ∧ (6*(4146-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4146-v)-1).Prime ∧ (6*(4146-v)+1).Prime :=
  ⟨373, 593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4147 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4147 ∧ 2*v < 4147 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4147-u)-1).Prime ∧ (6*(4147-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4147-v)-1).Prime ∧ (6*(4147-v)+1).Prime :=
  ⟨77, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4148 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4148 ∧ 2*v < 4148 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4148-u)-1).Prime ∧ (6*(4148-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4148-v)-1).Prime ∧ (6*(4148-v)+1).Prime :=
  ⟨338, 378, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4149 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4149 ∧ 2*v < 4149 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4149-u)-1).Prime ∧ (6*(4149-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4149-v)-1).Prime ∧ (6*(4149-v)+1).Prime :=
  ⟨87, 177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4150 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4150 ∧ 2*v < 4150 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4150-u)-1).Prime ∧ (6*(4150-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4150-v)-1).Prime ∧ (6*(4150-v)+1).Prime :=
  ⟨205, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4151 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4151 ∧ 2*v < 4151 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4151-u)-1).Prime ∧ (6*(4151-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4151-v)-1).Prime ∧ (6*(4151-v)+1).Prime :=
  ⟨213, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4152 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4152 ∧ 2*v < 4152 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4152-u)-1).Prime ∧ (6*(4152-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4152-v)-1).Prime ∧ (6*(4152-v)+1).Prime :=
  ⟨270, 312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4153 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4153 ∧ 2*v < 4153 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4153-u)-1).Prime ∧ (6*(4153-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4153-v)-1).Prime ∧ (6*(4153-v)+1).Prime :=
  ⟨135, 205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4154 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4154 ∧ 2*v < 4154 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4154-u)-1).Prime ∧ (6*(4154-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4154-v)-1).Prime ∧ (6*(4154-v)+1).Prime :=
  ⟨1, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4155 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4155 ∧ 2*v < 4155 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4155-u)-1).Prime ∧ (6*(4155-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4155-v)-1).Prime ∧ (6*(4155-v)+1).Prime :=
  ⟨2, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4156 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4156 ∧ 2*v < 4156 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4156-u)-1).Prime ∧ (6*(4156-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4156-v)-1).Prime ∧ (6*(4156-v)+1).Prime :=
  ⟨3, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4157 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4157 ∧ 2*v < 4157 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4157-u)-1).Prime ∧ (6*(4157-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4157-v)-1).Prime ∧ (6*(4157-v)+1).Prime :=
  ⟨87, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4158 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4158 ∧ 2*v < 4158 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4158-u)-1).Prime ∧ (6*(4158-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4158-v)-1).Prime ∧ (6*(4158-v)+1).Prime :=
  ⟨5, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4159 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4159 ∧ 2*v < 4159 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4159-u)-1).Prime ∧ (6*(4159-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4159-v)-1).Prime ∧ (6*(4159-v)+1).Prime :=
  ⟨397, 577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4160 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4160 ∧ 2*v < 4160 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4160-u)-1).Prime ∧ (6*(4160-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4160-v)-1).Prime ∧ (6*(4160-v)+1).Prime :=
  ⟨7, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4161 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4161 ∧ 2*v < 4161 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4161-u)-1).Prime ∧ (6*(4161-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4161-v)-1).Prime ∧ (6*(4161-v)+1).Prime :=
  ⟨143, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4162 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4162 ∧ 2*v < 4162 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4162-u)-1).Prime ∧ (6*(4162-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4162-v)-1).Prime ∧ (6*(4162-v)+1).Prime :=
  ⟨100, 177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4163 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4163 ∧ 2*v < 4163 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4163-u)-1).Prime ∧ (6*(4163-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4163-v)-1).Prime ∧ (6*(4163-v)+1).Prime :=
  ⟨10, 215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4164 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4164 ∧ 2*v < 4164 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4164-u)-1).Prime ∧ (6*(4164-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4164-v)-1).Prime ∧ (6*(4164-v)+1).Prime :=
  ⟨1, 192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4165 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4165 ∧ 2*v < 4165 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4165-u)-1).Prime ∧ (6*(4165-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4165-v)-1).Prime ∧ (6*(4165-v)+1).Prime :=
  ⟨2, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4166 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4166 ∧ 2*v < 4166 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4166-u)-1).Prime ∧ (6*(4166-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4166-v)-1).Prime ∧ (6*(4166-v)+1).Prime :=
  ⟨3, 543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4167 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4167 ∧ 2*v < 4167 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4167-u)-1).Prime ∧ (6*(4167-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4167-v)-1).Prime ∧ (6*(4167-v)+1).Prime :=
  ⟨137, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4168 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4168 ∧ 2*v < 4168 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4168-u)-1).Prime ∧ (6*(4168-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4168-v)-1).Prime ∧ (6*(4168-v)+1).Prime :=
  ⟨5, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4169 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4169 ∧ 2*v < 4169 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4169-u)-1).Prime ∧ (6*(4169-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4169-v)-1).Prime ∧ (6*(4169-v)+1).Prime :=
  ⟨107, 242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4170 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4170 ∧ 2*v < 4170 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4170-u)-1).Prime ∧ (6*(4170-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4170-v)-1).Prime ∧ (6*(4170-v)+1).Prime :=
  ⟨7, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4171 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4171 ∧ 2*v < 4171 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4171-u)-1).Prime ∧ (6*(4171-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4171-v)-1).Prime ∧ (6*(4171-v)+1).Prime :=
  ⟨18, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4172 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4172 ∧ 2*v < 4172 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4172-u)-1).Prime ∧ (6*(4172-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4172-v)-1).Prime ∧ (6*(4172-v)+1).Prime :=
  ⟨110, 215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4173 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4173 ∧ 2*v < 4173 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4173-u)-1).Prime ∧ (6*(4173-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4173-v)-1).Prime ∧ (6*(4173-v)+1).Prime :=
  ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4174 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4174 ∧ 2*v < 4174 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4174-u)-1).Prime ∧ (6*(4174-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4174-v)-1).Prime ∧ (6*(4174-v)+1).Prime :=
  ⟨2, 217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4175 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4175 ∧ 2*v < 4175 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4175-u)-1).Prime ∧ (6*(4175-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4175-v)-1).Prime ∧ (6*(4175-v)+1).Prime :=
  ⟨3, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4176 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4176 ∧ 2*v < 4176 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4176-u)-1).Prime ∧ (6*(4176-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4176-v)-1).Prime ∧ (6*(4176-v)+1).Prime :=
  ⟨23, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4177 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4177 ∧ 2*v < 4177 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4177-u)-1).Prime ∧ (6*(4177-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4177-v)-1).Prime ∧ (6*(4177-v)+1).Prime :=
  ⟨5, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4178 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4178 ∧ 2*v < 4178 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4178-u)-1).Prime ∧ (6*(4178-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4178-v)-1).Prime ∧ (6*(4178-v)+1).Prime :=
  ⟨25, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4179 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4179 ∧ 2*v < 4179 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4179-u)-1).Prime ∧ (6*(4179-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4179-v)-1).Prime ∧ (6*(4179-v)+1).Prime :=
  ⟨7, 312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4180 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4180 ∧ 2*v < 4180 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4180-u)-1).Prime ∧ (6*(4180-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4180-v)-1).Prime ∧ (6*(4180-v)+1).Prime :=
  ⟨17, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4181 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4181 ∧ 2*v < 4181 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4181-u)-1).Prime ∧ (6*(4181-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4181-v)-1).Prime ∧ (6*(4181-v)+1).Prime :=
  ⟨18, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4182 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4182 ∧ 2*v < 4182 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4182-u)-1).Prime ∧ (6*(4182-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4182-v)-1).Prime ∧ (6*(4182-v)+1).Prime :=
  ⟨10, 287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4183 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4183 ∧ 2*v < 4183 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4183-u)-1).Prime ∧ (6*(4183-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4183-v)-1).Prime ∧ (6*(4183-v)+1).Prime :=
  ⟨30, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4184 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4184 ∧ 2*v < 4184 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4184-u)-1).Prime ∧ (6*(4184-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4184-v)-1).Prime ∧ (6*(4184-v)+1).Prime :=
  ⟨12, 357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4185 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4185 ∧ 2*v < 4185 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4185-u)-1).Prime ∧ (6*(4185-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4185-v)-1).Prime ∧ (6*(4185-v)+1).Prime :=
  ⟨32, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4186 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4186 ∧ 2*v < 4186 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4186-u)-1).Prime ∧ (6*(4186-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4186-v)-1).Prime ∧ (6*(4186-v)+1).Prime :=
  ⟨23, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4187 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4187 ∧ 2*v < 4187 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4187-u)-1).Prime ∧ (6*(4187-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4187-v)-1).Prime ∧ (6*(4187-v)+1).Prime :=
  ⟨215, 242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4188 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4188 ∧ 2*v < 4188 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4188-u)-1).Prime ∧ (6*(4188-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4188-v)-1).Prime ∧ (6*(4188-v)+1).Prime :=
  ⟨25, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4189 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4189 ∧ 2*v < 4189 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4189-u)-1).Prime ∧ (6*(4189-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4189-v)-1).Prime ∧ (6*(4189-v)+1).Prime :=
  ⟨17, 217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4190 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4190 ∧ 2*v < 4190 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4190-u)-1).Prime ∧ (6*(4190-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4190-v)-1).Prime ∧ (6*(4190-v)+1).Prime :=
  ⟨18, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4191 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4191 ∧ 2*v < 4191 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4191-u)-1).Prime ∧ (6*(4191-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4191-v)-1).Prime ∧ (6*(4191-v)+1).Prime :=
  ⟨38, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4192 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4192 ∧ 2*v < 4192 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4192-u)-1).Prime ∧ (6*(4192-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4192-v)-1).Prime ∧ (6*(4192-v)+1).Prime :=
  ⟨220, 247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4193 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4193 ∧ 2*v < 4193 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4193-u)-1).Prime ∧ (6*(4193-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4193-v)-1).Prime ∧ (6*(4193-v)+1).Prime :=
  ⟨30, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4194 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4194 ∧ 2*v < 4194 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4194-u)-1).Prime ∧ (6*(4194-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4194-v)-1).Prime ∧ (6*(4194-v)+1).Prime :=
  ⟨312, 432, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4195 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4195 ∧ 2*v < 4195 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4195-u)-1).Prime ∧ (6*(4195-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4195-v)-1).Prime ∧ (6*(4195-v)+1).Prime :=
  ⟨23, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4196 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4196 ∧ 2*v < 4196 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4196-u)-1).Prime ∧ (6*(4196-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4196-v)-1).Prime ∧ (6*(4196-v)+1).Prime :=
  ⟨1, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4197 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4197 ∧ 2*v < 4197 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4197-u)-1).Prime ∧ (6*(4197-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4197-v)-1).Prime ∧ (6*(4197-v)+1).Prime :=
  ⟨2, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4198 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4198 ∧ 2*v < 4198 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4198-u)-1).Prime ∧ (6*(4198-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4198-v)-1).Prime ∧ (6*(4198-v)+1).Prime :=
  ⟨3, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4199 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4199 ∧ 2*v < 4199 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4199-u)-1).Prime ∧ (6*(4199-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4199-v)-1).Prime ∧ (6*(4199-v)+1).Prime :=
  ⟨137, 242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4200 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4200 ∧ 2*v < 4200 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4200-u)-1).Prime ∧ (6*(4200-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4200-v)-1).Prime ∧ (6*(4200-v)+1).Prime :=
  ⟨5, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4201 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4201 ∧ 2*v < 4201 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4201-u)-1).Prime ∧ (6*(4201-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4201-v)-1).Prime ∧ (6*(4201-v)+1).Prime :=
  ⟨38, 278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4202 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4202 ∧ 2*v < 4202 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4202-u)-1).Prime ∧ (6*(4202-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4202-v)-1).Prime ∧ (6*(4202-v)+1).Prime :=
  ⟨7, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4203 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4203 ∧ 2*v < 4203 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4203-u)-1).Prime ∧ (6*(4203-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4203-v)-1).Prime ∧ (6*(4203-v)+1).Prime :=
  ⟨40, 693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4204 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4204 ∧ 2*v < 4204 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4204-u)-1).Prime ∧ (6*(4204-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4204-v)-1).Prime ∧ (6*(4204-v)+1).Prime :=
  ⟨32, 247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4205 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4205 ∧ 2*v < 4205 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4205-u)-1).Prime ∧ (6*(4205-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4205-v)-1).Prime ∧ (6*(4205-v)+1).Prime :=
  ⟨10, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4206 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4206 ∧ 2*v < 4206 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4206-u)-1).Prime ∧ (6*(4206-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4206-v)-1).Prime ∧ (6*(4206-v)+1).Prime :=
  ⟨268, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4207 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4207 ∧ 2*v < 4207 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4207-u)-1).Prime ∧ (6*(4207-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4207-v)-1).Prime ∧ (6*(4207-v)+1).Prime :=
  ⟨12, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4208 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4208 ∧ 2*v < 4208 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4208-u)-1).Prime ∧ (6*(4208-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4208-v)-1).Prime ∧ (6*(4208-v)+1).Prime :=
  ⟨45, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4209 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4209 ∧ 2*v < 4209 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4209-u)-1).Prime ∧ (6*(4209-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4209-v)-1).Prime ∧ (6*(4209-v)+1).Prime :=
  ⟨147, 452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4210 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4210 ∧ 2*v < 4210 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4210-u)-1).Prime ∧ (6*(4210-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4210-v)-1).Prime ∧ (6*(4210-v)+1).Prime :=
  ⟨38, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4211 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4211 ∧ 2*v < 4211 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4211-u)-1).Prime ∧ (6*(4211-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4211-v)-1).Prime ∧ (6*(4211-v)+1).Prime :=
  ⟨58, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4212 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4212 ∧ 2*v < 4212 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4212-u)-1).Prime ∧ (6*(4212-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4212-v)-1).Prime ∧ (6*(4212-v)+1).Prime :=
  ⟨17, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4213 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4213 ∧ 2*v < 4213 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4213-u)-1).Prime ∧ (6*(4213-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4213-v)-1).Prime ∧ (6*(4213-v)+1).Prime :=
  ⟨18, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4214 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4214 ∧ 2*v < 4214 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4214-u)-1).Prime ∧ (6*(4214-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4214-v)-1).Prime ∧ (6*(4214-v)+1).Prime :=
  ⟨242, 287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4215 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4215 ∧ 2*v < 4215 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4215-u)-1).Prime ∧ (6*(4215-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4215-v)-1).Prime ∧ (6*(4215-v)+1).Prime :=
  ⟨52, 270, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4216 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4216 ∧ 2*v < 4216 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4216-u)-1).Prime ∧ (6*(4216-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4216-v)-1).Prime ∧ (6*(4216-v)+1).Prime :=
  ⟨268, 278, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4217 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4217 ∧ 2*v < 4217 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4217-u)-1).Prime ∧ (6*(4217-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4217-v)-1).Prime ∧ (6*(4217-v)+1).Prime :=
  ⟨45, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4218 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4218 ∧ 2*v < 4218 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4218-u)-1).Prime ∧ (6*(4218-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4218-v)-1).Prime ∧ (6*(4218-v)+1).Prime :=
  ⟨1, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4219 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4219 ∧ 2*v < 4219 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4219-u)-1).Prime ∧ (6*(4219-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4219-v)-1).Prime ∧ (6*(4219-v)+1).Prime :=
  ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4220 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4220 ∧ 2*v < 4220 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4220-u)-1).Prime ∧ (6*(4220-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4220-v)-1).Prime ∧ (6*(4220-v)+1).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4221 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4221 ∧ 2*v < 4221 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4221-u)-1).Prime ∧ (6*(4221-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4221-v)-1).Prime ∧ (6*(4221-v)+1).Prime :=
  ⟨3, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4222 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4222 ∧ 2*v < 4222 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4222-u)-1).Prime ∧ (6*(4222-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4222-v)-1).Prime ∧ (6*(4222-v)+1).Prime :=
  ⟨5, 192, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4223 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4223 ∧ 2*v < 4223 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4223-u)-1).Prime ∧ (6*(4223-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4223-v)-1).Prime ∧ (6*(4223-v)+1).Prime :=
  ⟨5, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4224 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4224 ∧ 2*v < 4224 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4224-u)-1).Prime ∧ (6*(4224-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4224-v)-1).Prime ∧ (6*(4224-v)+1).Prime :=
  ⟨7, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4225 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4225 ∧ 2*v < 4225 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4225-u)-1).Prime ∧ (6*(4225-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4225-v)-1).Prime ∧ (6*(4225-v)+1).Prime :=
  ⟨7, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4226 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4226 ∧ 2*v < 4226 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4226-u)-1).Prime ∧ (6*(4226-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4226-v)-1).Prime ∧ (6*(4226-v)+1).Prime :=
  ⟨278, 443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4227 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4227 ∧ 2*v < 4227 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4227-u)-1).Prime ∧ (6*(4227-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4227-v)-1).Prime ∧ (6*(4227-v)+1).Prime :=
  ⟨10, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4228 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4228 ∧ 2*v < 4228 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4228-u)-1).Prime ∧ (6*(4228-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4228-v)-1).Prime ∧ (6*(4228-v)+1).Prime :=
  ⟨10, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4229 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4229 ∧ 2*v < 4229 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4229-u)-1).Prime ∧ (6*(4229-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4229-v)-1).Prime ∧ (6*(4229-v)+1).Prime :=
  ⟨12, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4230 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4230 ∧ 2*v < 4230 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4230-u)-1).Prime ∧ (6*(4230-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4230-v)-1).Prime ∧ (6*(4230-v)+1).Prime :=
  ⟨12, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4231 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4231 ∧ 2*v < 4231 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4231-u)-1).Prime ∧ (6*(4231-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4231-v)-1).Prime ∧ (6*(4231-v)+1).Prime :=
  ⟨213, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4232 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4232 ∧ 2*v < 4232 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4232-u)-1).Prime ∧ (6*(4232-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4232-v)-1).Prime ∧ (6*(4232-v)+1).Prime :=
  ⟨170, 247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4233 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4233 ∧ 2*v < 4233 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4233-u)-1).Prime ∧ (6*(4233-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4233-v)-1).Prime ∧ (6*(4233-v)+1).Prime :=
  ⟨38, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4234 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4234 ∧ 2*v < 4234 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4234-u)-1).Prime ∧ (6*(4234-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4234-v)-1).Prime ∧ (6*(4234-v)+1).Prime :=
  ⟨17, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4235 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4235 ∧ 2*v < 4235 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4235-u)-1).Prime ∧ (6*(4235-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4235-v)-1).Prime ∧ (6*(4235-v)+1).Prime :=
  ⟨17, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4236 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4236 ∧ 2*v < 4236 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4236-u)-1).Prime ∧ (6*(4236-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4236-v)-1).Prime ∧ (6*(4236-v)+1).Prime :=
  ⟨1, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4237 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4237 ∧ 2*v < 4237 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4237-u)-1).Prime ∧ (6*(4237-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4237-v)-1).Prime ∧ (6*(4237-v)+1).Prime :=
  ⟨2, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4238 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4238 ∧ 2*v < 4238 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4238-u)-1).Prime ∧ (6*(4238-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4238-v)-1).Prime ∧ (6*(4238-v)+1).Prime :=
  ⟨3, 220, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4239 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4239 ∧ 2*v < 4239 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4239-u)-1).Prime ∧ (6*(4239-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4239-v)-1).Prime ∧ (6*(4239-v)+1).Prime :=
  ⟨177, 312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_4090_4109 (m : ℕ) (hlo : 4090 ≤ m) (hhi : m ≤ 4109) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4090
  · exact exists_4091
  · exact exists_4092
  · exact exists_4093
  · exact exists_4094
  · exact exists_4095
  · exact exists_4096
  · exact exists_4097
  · exact exists_4098
  · exact exists_4099
  · exact exists_4100
  · exact exists_4101
  · exact exists_4102
  · exact exists_4103
  · exact exists_4104
  · exact exists_4105
  · exact exists_4106
  · exact exists_4107
  · exact exists_4108
  · exact exists_4109
private theorem exists_block_4110_4129 (m : ℕ) (hlo : 4110 ≤ m) (hhi : m ≤ 4129) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4110
  · exact exists_4111
  · exact exists_4112
  · exact exists_4113
  · exact exists_4114
  · exact exists_4115
  · exact exists_4116
  · exact exists_4117
  · exact exists_4118
  · exact exists_4119
  · exact exists_4120
  · exact exists_4121
  · exact exists_4122
  · exact exists_4123
  · exact exists_4124
  · exact exists_4125
  · exact exists_4126
  · exact exists_4127
  · exact exists_4128
  · exact exists_4129
private theorem exists_block_4130_4149 (m : ℕ) (hlo : 4130 ≤ m) (hhi : m ≤ 4149) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4130
  · exact exists_4131
  · exact exists_4132
  · exact exists_4133
  · exact exists_4134
  · exact exists_4135
  · exact exists_4136
  · exact exists_4137
  · exact exists_4138
  · exact exists_4139
  · exact exists_4140
  · exact exists_4141
  · exact exists_4142
  · exact exists_4143
  · exact exists_4144
  · exact exists_4145
  · exact exists_4146
  · exact exists_4147
  · exact exists_4148
  · exact exists_4149
private theorem exists_block_4150_4169 (m : ℕ) (hlo : 4150 ≤ m) (hhi : m ≤ 4169) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4150
  · exact exists_4151
  · exact exists_4152
  · exact exists_4153
  · exact exists_4154
  · exact exists_4155
  · exact exists_4156
  · exact exists_4157
  · exact exists_4158
  · exact exists_4159
  · exact exists_4160
  · exact exists_4161
  · exact exists_4162
  · exact exists_4163
  · exact exists_4164
  · exact exists_4165
  · exact exists_4166
  · exact exists_4167
  · exact exists_4168
  · exact exists_4169
private theorem exists_block_4170_4189 (m : ℕ) (hlo : 4170 ≤ m) (hhi : m ≤ 4189) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4170
  · exact exists_4171
  · exact exists_4172
  · exact exists_4173
  · exact exists_4174
  · exact exists_4175
  · exact exists_4176
  · exact exists_4177
  · exact exists_4178
  · exact exists_4179
  · exact exists_4180
  · exact exists_4181
  · exact exists_4182
  · exact exists_4183
  · exact exists_4184
  · exact exists_4185
  · exact exists_4186
  · exact exists_4187
  · exact exists_4188
  · exact exists_4189
private theorem exists_block_4190_4209 (m : ℕ) (hlo : 4190 ≤ m) (hhi : m ≤ 4209) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4190
  · exact exists_4191
  · exact exists_4192
  · exact exists_4193
  · exact exists_4194
  · exact exists_4195
  · exact exists_4196
  · exact exists_4197
  · exact exists_4198
  · exact exists_4199
  · exact exists_4200
  · exact exists_4201
  · exact exists_4202
  · exact exists_4203
  · exact exists_4204
  · exact exists_4205
  · exact exists_4206
  · exact exists_4207
  · exact exists_4208
  · exact exists_4209
private theorem exists_block_4210_4229 (m : ℕ) (hlo : 4210 ≤ m) (hhi : m ≤ 4229) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4210
  · exact exists_4211
  · exact exists_4212
  · exact exists_4213
  · exact exists_4214
  · exact exists_4215
  · exact exists_4216
  · exact exists_4217
  · exact exists_4218
  · exact exists_4219
  · exact exists_4220
  · exact exists_4221
  · exact exists_4222
  · exact exists_4223
  · exact exists_4224
  · exact exists_4225
  · exact exists_4226
  · exact exists_4227
  · exact exists_4228
  · exact exists_4229
private theorem exists_block_4230_4239 (m : ℕ) (hlo : 4230 ≤ m) (hhi : m ≤ 4239) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4230
  · exact exists_4231
  · exact exists_4232
  · exact exists_4233
  · exact exists_4234
  · exact exists_4235
  · exact exists_4236
  · exact exists_4237
  · exact exists_4238
  · exact exists_4239

private theorem exists_of_range (m : ℕ) (hn : 4089 < m) (hN : m ≤ 4239) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  rcases Nat.lt_or_ge m 4110 with h4110 | h4110
  · exact exists_block_4090_4109 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h4110)
  rcases Nat.lt_or_ge m 4130 with h4130 | h4130
  · exact exists_block_4110_4129 m h4110 (Nat.lt_succ_iff.mp h4130)
  rcases Nat.lt_or_ge m 4150 with h4150 | h4150
  · exact exists_block_4130_4149 m h4130 (Nat.lt_succ_iff.mp h4150)
  rcases Nat.lt_or_ge m 4170 with h4170 | h4170
  · exact exists_block_4150_4169 m h4150 (Nat.lt_succ_iff.mp h4170)
  rcases Nat.lt_or_ge m 4190 with h4190 | h4190
  · exact exists_block_4170_4189 m h4170 (Nat.lt_succ_iff.mp h4190)
  rcases Nat.lt_or_ge m 4210 with h4210 | h4210
  · exact exists_block_4190_4209 m h4190 (Nat.lt_succ_iff.mp h4210)
  rcases Nat.lt_or_ge m 4230 with h4230 | h4230
  · exact exists_block_4210_4229 m h4210 (Nat.lt_succ_iff.mp h4230)
  exact exists_block_4230_4239 m h4230 hN

def H1 : Prop :=
  ∀ m : ℕ, 4090 ≤ m → m ≤ 4239 → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 4239 < m → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a175931_R1.H2 := by
  intro h1 h2 m hl
  rcases Nat.lt_or_ge 4239 m with h | h
  · exact h2 m h
  · exact h1 m hl h

end OMA.R_oeis_a175931_R1_H2_R1
